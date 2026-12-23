import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Frame.Adapted
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.FrameCentred
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.FrameChange.LeftChange

/-!
# Independence of the frame

Two frames of a diagram differ by a diffeomorphism that fixes the basepoint and carries the two
systems of the first to those of the second.  Where the disc of the model is round, this
diffeomorphism can be corrected off the systems so that it fixes the disc; it is then the map of a
symmetry.  Between the two frames the value of a generator passes through four changes by
symmetries, two of which only move points off the stems, so that each system on the way is in the
position of a degree.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.HasRoundDisc`: the disc is
  round at the basepoint.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.HasValue.eq_of_circles`: the
  value in two positions.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.HasDegree.unique`: **the degree of a torsion
  generator is one number.** -/

open Set Function Metric Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

namespace GradingModel

variable {n : ℕ}

/-- The disc of the model is a round one in the chart at the basepoint. -/
def HasRoundDisc (M : GradingModel n) : Prop :=
  ∃ r R : ℝ, 0 < r ∧ r < R ∧
    closedBall (chartAt ℂ M.base M.base) R ⊆ (chartAt ℂ M.base).target ∧
    M.disc = (chartAt ℂ M.base).symm '' closedBall (chartAt ℂ M.base M.base) r

variable {M : GradingModel n}

/-- A closed set off a round disc is off a larger one. -/
theorem HasRoundDisc.exists_disjoint (h : M.HasRoundDisc) {C : Set M.Surface} (hC : IsClosed C)
    (hd : Disjoint M.disc C) :
    ∃ r R : ℝ, 0 < r ∧ r < R ∧
      closedBall (chartAt ℂ M.base M.base) R ⊆ (chartAt ℂ M.base).target ∧
      M.disc = (chartAt ℂ M.base).symm '' closedBall (chartAt ℂ M.base M.base) r ∧
      Disjoint C ((chartAt ℂ M.base).symm '' closedBall (chartAt ℂ M.base M.base) R) := by
  obtain ⟨r, R, hr, hrR, htgt, hdisc⟩ := h
  set κ := chartAt ℂ M.base
  set w := κ M.base
  have hK : IsCompact (closedBall w R ∩ κ.symm ⁻¹' C) :=
    (isCompact_closedBall w R).of_isClosed_subset
      ((κ.continuousOn_symm.mono htgt).preimage_isClosed_of_isClosed isClosed_closedBall hC)
      inter_subset_left
  have hdis : Disjoint (closedBall w r) (closedBall w R ∩ κ.symm ⁻¹' C) :=
    disjoint_left.2 fun y hy hy' => disjoint_left.1 hd (hdisc ▸ mem_image_of_mem _ hy) hy'.2
  obtain ⟨δ, hδ, hdisj⟩ := hdis.exists_cthickenings (isCompact_closedBall w r) hK.isClosed
  refine ⟨r, min (r + δ) R, hr, lt_min (by linarith) hrR,
    (closedBall_subset_closedBall (min_le_right _ _)).trans htgt, hdisc, disjoint_left.2 ?_⟩
  rintro _ hx ⟨y, hy, rfl⟩
  have hy' : y ∈ cthickening δ (closedBall w r) := by
    rw [cthickening_closedBall hδ.le hr.le, add_comm]
    exact closedBall_subset_closedBall (min_le_left _ _) hy
  exact disjoint_left.1 hdisj hy' (self_subset_cthickening _
    ⟨closedBall_subset_closedBall (min_le_right _ _) hy, hx⟩)

/-- The standard circles are closed. -/
theorem isClosed_iUnion_circle : IsClosed (⋃ i, range (M.circle i)) :=
  M.isPointedSystem_circle.isClosed_iUnion

/-- The disc is off the standard circles. -/
theorem disjoint_disc_circles : Disjoint M.disc (⋃ i, range (M.circle i)) :=
  disjoint_iUnion_right.2 fun i => (M.disc_off i).1

/-- A round disc lies in a larger one off the standard circles. -/
theorem HasRoundDisc.exists_round (h : M.HasRoundDisc) :
    ∃ r R : ℝ, M.IsRound r R := by
  obtain ⟨r, R, hr, hrR, htgt, hdisc, hoff⟩ :=
    h.exists_disjoint isClosed_iUnion_circle disjoint_disc_circles
  exact ⟨r, R, hr, hrR, htgt, hdisc.le, fun i =>
    hoff.mono_left (subset_iUnion_of_subset i subset_rfl)⟩

/-- **Finitely many points are moved off the stems** by a diffeomorphism that fixes the disc and
the standard circles. -/
theorem exists_clearing {F : Set M.Surface} (hF : F.Finite)
    (hFA : ∀ x ∈ F, x ∉ M.disc ∧ x ∉ ⋃ i, range (M.circle i)) :
    ∃ k ∈ M.fixedGroup, (∀ i u, k (M.circle i u) = M.circle i u) ∧
      ∀ x ∈ F, ∀ i, k.symm x ∉ range (M.stem i) := by
  have := hF.to_subtype
  obtain ⟨k, hk, hkA, hkT⟩ := exists_nudge (A := M.disc ∪ ⋃ i, range (M.circle i))
    (M.disc_closed.union isClosed_iUnion_circle) M.interior_iUnion_stem
    (x := fun x : F => (x : M.Surface)) Subtype.val_injective
    fun x => not_or.2 (hFA x x.2)
  exact ⟨k, ⟨fun x _ => hk x, fun x hx => hkA x (Or.inl hx)⟩,
    fun i u => hkA _ (Or.inr (mem_iUnion.2 ⟨i, mem_range_self u⟩)),
    fun x hx i h => hkT ⟨x, hx⟩ (mem_iUnion.2 ⟨i, h⟩)⟩

/-- The inverse of a symmetry is the map of one. -/
theorem Symmetry.exists_symm (k : Symmetry M) : ∃ k' : Symmetry M, k'.map = k.map.symm :=
  exists_symmetry (symm_mem_fixedGroup k.mem) fun j => by
    obtain ⟨i, rfl⟩ := k.perm.surjective j
    exact ⟨i, by rw [← Symmetry.image_range_circle k i, ← image_comp]; simp⟩

/-- **The values in two positions** that a diffeomorphism fixing the basepoint carries into one
another are equal, where the disc is round. -/
theorem HasValue.eq_of_circles
    (hA : IsTetherAction (Symmetry.readingHom M) Symmetry.tetherVector Symmetry.symmetryNumber)
    (hround : M.HasRoundDisc) {s s' g : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface}
    (hs : M.IsGeneral s) (hs' : M.IsGeneral s')
    (hg : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g x : ℂ →L[ℝ] ℂ).det) (hgz : g M.base = M.base)
    (hgc : ∀ i, ∃ j, g '' range (M.circle i) = range (M.circle j))
    (hgs : ∀ i, ∃ j, g '' range (M.movedCircle s i) = range (M.movedCircle s' j))
    {p p' : Fin n → M.Surface}
    (hp : SymmetricProductSpace.mk (g ∘ p) = SymmetricProductSpace.mk p') {q q' : ℚ}
    (hv : M.HasValue s (SymmetricProductSpace.mk p) q)
    (hv' : M.HasValue s' (SymmetricProductSpace.mk p') q')
    (hc : M.IsCentredAt s (SymmetricProductSpace.mk p)) : q = q' := by
  set CC := ⋃ i, range (M.circle i)
  have hP : ∀ i, M.basePoint i ∈ CC := fun i => mem_iUnion.2 ⟨i, mem_range_self _⟩
  have hPd : ∀ i, M.basePoint i ∉ M.disc := fun i h =>
    disjoint_left.1 disjoint_disc_circles h (hP i)
  have hfix : ∀ {f : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface}, f ∈ M.fixedGroup →
      ∀ {x}, f x ∈ M.disc → x ∈ M.disc := fun {f} hf {x} hx => by
    have e : f x = x := f.injective (hf.2 hx)
    rwa [e] at hx
  have hdisj : ∀ {f : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface}, f ∈ M.fixedGroup →
      Disjoint M.disc (f '' CC) := fun {f} hf => disjoint_left.2 fun x hx ⟨y, hy, hyx⟩ =>
    disjoint_left.1 disjoint_disc_circles (hfix hf (hyx ▸ hx)) hy
  have hclosed : ∀ f : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface, IsClosed (f '' CC) :=
    fun f => f.toHomeomorph.isClosedMap _ isClosed_iUnion_circle
  have hmoved : ∀ (f : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface) i,
      range (M.movedCircle f i) = f '' range (M.circle i) := fun f i => range_comp f (M.circle i)
  -- the change, corrected so that it fixes the disc
  set A := CC ∪ s '' CC
  have hgA : g '' A ⊆ CC ∪ s' '' CC := by
    rintro _ ⟨x, hx | ⟨y, hy, rfl⟩, rfl⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      obtain ⟨j, hj⟩ := hgc i
      exact Or.inl (mem_iUnion.2 ⟨j, hj ▸ mem_image_of_mem g hi⟩)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
      obtain ⟨j, hj⟩ := hgs i
      rw [hmoved, hmoved] at hj
      obtain ⟨z, hz, hzy⟩ := hj.le (mem_image_of_mem g (mem_image_of_mem s hi))
      exact Or.inr ⟨z, mem_iUnion.2 ⟨j, hz⟩, hzy⟩
  obtain ⟨r, R, hr, hrR, htgt, hdisc, hoff⟩ := hround.exists_disjoint
    (C := A ∪ (CC ∪ s' '' CC))
    ((isClosed_iUnion_circle.union (hclosed s)).union (isClosed_iUnion_circle.union (hclosed s')))
    (disjoint_union_right.2 ⟨disjoint_union_right.2 ⟨disjoint_disc_circles, hdisj hs.mem⟩,
      disjoint_union_right.2 ⟨disjoint_disc_circles, hdisj hs'.mem⟩⟩)
  obtain ⟨h, hh, hhA, -, hhD⟩ := exists_fix_closedBall g hg hgz (A := A)
    (g.toHomeomorph.isClosedMap _ (isClosed_iUnion_circle.union (hclosed s))) hr hrR htgt
    (hoff.mono_left (union_subset_union_right _ hgA))
  have hhm : h ∈ M.fixedGroup := ⟨fun x _ => hh x, fun x hx => hhD x (hdisc ▸ hx)⟩
  have hhc : ∀ i, ∃ j, h '' range (M.circle i) = range (M.circle j) := fun i => by
    obtain ⟨j, hj⟩ := hgc i
    exact ⟨j, (EqOn.image_eq fun x hx => hhA x (Or.inl (mem_iUnion.2 ⟨i, hx⟩))).trans hj⟩
  obtain ⟨a, rfl⟩ := exists_symmetry hhm hhc
  have haCC : ∀ x, a.map x ∈ CC → x ∈ CC := fun x hx => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    obtain ⟨i, rfl⟩ := a.perm.surjective j
    rw [← Symmetry.image_range_circle a i] at hj
    obtain ⟨y, hy, hyx⟩ := hj
    exact a.map.injective hyx ▸ mem_iUnion.2 ⟨i, hy⟩
  have has : ∀ i, ∃ j, a.map '' range (M.movedCircle s i) = range (M.movedCircle s' j) :=
    fun i => by
    obtain ⟨j, hj⟩ := hgs i
    refine ⟨j, (EqOn.image_eq fun x hx => hhA x (Or.inr ?_)).trans hj⟩
    rw [hmoved] at hx
    exact image_mono (subset_iUnion (fun l => range (M.circle l)) i) hx
  have haP : ∀ i, a.map (s (M.basePoint i)) ∉ CC := fun i hx => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (haCC _ hx)
    exact hs.moved_off i j (Or.inl hj)
  have haP' : ∀ i, ∀ x ∈ CC, a.map (s x) ≠ M.basePoint i := fun i x hx e => by
    obtain ⟨l, hl⟩ := mem_iUnion.1 hx
    obtain ⟨j, hj⟩ := has l
    refine hs'.base_off i j (Or.inl (hj ▸ ⟨s x, ?_, e⟩))
    rw [hmoved]
    exact mem_image_of_mem s hl
  -- points of the first position off the stems
  obtain ⟨j, hjm, hjc, hjT⟩ := exists_clearing (M := M)
    (F := range (fun i => s.symm (M.basePoint i)) ∪
      range fun i => s.symm (a.map.symm (M.basePoint i))) ((finite_range _).union (finite_range _))
    (by
      rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> refine ⟨fun h => ?_, fun h => ?_⟩
      · exact hPd i (hfix (symm_mem_fixedGroup hs.mem) h)
      · obtain ⟨l, u, hu⟩ := mem_iUnion.1 h
        exact hs.base_off i l (Or.inl ⟨u, (congrArg s hu).trans (s.apply_symm_apply _)⟩)
      · exact hPd i (hfix (symm_mem_fixedGroup a.mem) (hfix (symm_mem_fixedGroup hs.mem) h))
      · exact haP' i _ h (by simp))
  obtain ⟨kj, hkj⟩ := exists_symmetry hjm fun i =>
    ⟨i, (EqOn.image_eq (s := range (M.circle i)) (f₂ := id) fun _ ⟨u, hu⟩ => hu ▸ hjc i u).trans
      (image_id _)⟩
  have hjP : ∀ i, j (M.basePoint i) = M.basePoint i := fun i => hjc i _
  have hs₁ : M.IsGeneral (kj.map.trans s) := by
    rw [hkj]
    have he : M.movedCircle (j.trans s) = M.movedCircle s :=
      funext fun i => funext fun u => congrArg s (hjc i u)
    refine ⟨trans_mem_fixedGroup hs.mem hjm, he ▸ hs.transverse, fun i l => ?_, fun i l => ?_⟩
    · rintro (h | ⟨t, ht⟩)
      · exact hs.base_off i l (Or.inl (he ▸ h))
      · refine hjT _ (Or.inl ⟨i, rfl⟩) l ⟨t, ?_⟩
        simp [← ht]
    · show s (j (M.basePoint i)) ∉ _
      rw [hjP]
      exact hs.moved_off i l
  have hv₁ := hv.trans_symmetry hA hs hs₁ hc
  have hc₁ := hc.trans_symmetry hs hs₁
  -- the second position off the stems
  obtain ⟨m₀, hmm₀, hmc₀, hmT⟩ := exists_clearing (M := M)
    (F := range (fun i => a.map (s (M.basePoint i))) ∪ range fun i => s' (M.basePoint i))
    ((finite_range _).union (finite_range _)) (by
      rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> refine ⟨fun h => ?_, fun h => ?_⟩
      · exact hPd i (hfix hs.mem (hfix a.mem h))
      · exact haP i h
      · exact hPd i (hfix hs'.mem h)
      · obtain ⟨l, hl⟩ := mem_iUnion.1 h
        exact hs'.moved_off i l (Or.inl hl))
  set m := m₀.symm
  have hmc : ∀ i u, m (M.circle i u) = M.circle i u := fun i u => by
    conv_lhs => rw [← hmc₀ i u]
    exact m₀.symm_apply_apply _
  have hmm : m ∈ M.fixedGroup := symm_mem_fixedGroup hmm₀
  have hmCC : ∀ x ∈ CC, m x = x := fun x hx => by
    obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hx
    exact hmc i u
  have hmCC' : ∀ x, m x ∈ CC → x ∈ CC := fun x hx => by
    have := m.injective (hmCC _ hx)
    rwa [← this]
  have hmi : ∀ i, m '' range (M.circle i) = range (M.circle i) := fun i =>
    (EqOn.image_eq fun x hx => hmCC x (mem_iUnion.2 ⟨i, hx⟩)).trans (image_id _)
  obtain ⟨b, hb⟩ := exists_symmetry (trans_mem_fixedGroup hmm a.mem) fun i =>
    ⟨a.perm i, by
      show (⇑m ∘ ⇑a.map) '' _ = _
      rw [image_comp, Symmetry.image_range_circle, hmi]⟩
  obtain ⟨km, hkm⟩ := exists_symmetry hmm fun i => ⟨i, hmi i⟩
  set s₂ := (kj.map.trans s).trans b.map
  set s₃ := s'.trans km.map with hs₃
  have hs₂apply : ∀ x, s₂ x = m (a.map (s (j x))) := fun x => by
    show b.map (s (kj.map x)) = _
    rw [hb, hkj]
    rfl
  have hs₂c : ∀ i, range (M.movedCircle s₂ i) = m '' (a.map '' range (M.movedCircle s i)) :=
    fun i => by
      rw [hmoved, hmoved, ← image_comp, ← image_comp]
      exact EqOn.image_eq fun x ⟨u, hu⟩ => (hs₂apply x).trans (by rw [← hu, hjc]; rfl)
  have hs₃c : ∀ i, range (M.movedCircle s₃ i) = m '' range (M.movedCircle s' i) := fun i => by
    rw [hmoved, hmoved, ← image_comp, hs₃, hkm]
    rfl
  have hcirc : ∀ i, ∃ l, range (M.movedCircle s₂ i) = range (M.movedCircle s₃ l) := fun i => by
    obtain ⟨l, hl⟩ := has i
    exact ⟨l, by rw [hs₂c, hs₃c, hl]⟩
  have hemb : ∀ f : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface,
      ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (M.movedCircle f i) := fun f i =>
    (M.circle_attaching.1 i).diffeomorph_comp f
  have hs₃g : M.IsGeneral s₃ := by
    refine ⟨trans_mem_fixedGroup km.mem hs'.mem, ?_, fun i l => ?_, fun i l => ?_⟩
    · have h := GradingAgreement.isTransversePair_diffeomorph_comp m
        (fun k => (M.circle_attaching.1 k).contMDiff) (fun k => (hemb s' k).contMDiff)
        hs'.transverse
      rw [show (fun k => ⇑m ∘ M.circle k) = M.circle from
        funext fun k => funext fun u => hmc k u] at h
      rw [hs₃, hkm]
      exact h
    · rw [hs₃c]
      rintro (⟨y, hy, hyP⟩ | ⟨t, ht⟩)
      · exact hs'.base_off i l (Or.inl ((m.injective (hyP.trans (hmCC _ (hP i)).symm)) ▸ hy))
      · exact hs'.base_off i l (Or.inr ⟨t, m.injective (Eq.trans (by rw [← ht, hs₃, hkm]; rfl)
          (hmCC _ (hP i)).symm)⟩)
    · show km.map (s' (M.basePoint i)) ∉ _
      rw [hkm]
      rintro (h | h)
      · obtain ⟨u, hu⟩ := mem_iUnion.1 (hmCC' _ (mem_iUnion.2 ⟨l, h⟩))
        exact hs'.moved_off i u (Or.inl hu)
      · exact hmT _ (Or.inr ⟨i, rfl⟩) l h
  have hs₂g : M.IsGeneral s₂ := by
    refine ⟨trans_mem_fixedGroup b.mem hs₁.mem, ?_, fun i l => ?_, fun i l => ?_⟩
    · choose ρ hρ using hcirc
      have hρi : Injective ρ := fun i i' e => by
        by_contra hii
        refine disjoint_left.1 ((M.isCurveFamily_movedCircle s₂).disjoint hii)
          (mem_range_self 1) ?_
        have he : range (M.movedCircle s₂ i) = range (M.movedCircle s₂ i') := by
          rw [hρ i, hρ i', e]
        exact (show M.movedCircle s₂ i 1 ∈ range (M.movedCircle s₂ i') from he ▸ mem_range_self _)
      have hz : s₃ M.base = M.base := hs₃g.mem.2 (mem_of_mem_nhds M.disc_mem)
      have hb' : IsPointedSystem M.base (M.movedCircle s₃) :=
        hz ▸ M.isPointedSystem_circle.diffeomorph_comp s₃
      exact isTransversePair_of_ranges (e := Diffeomorph.refl 𝓘(ℝ, ℂ) M.Surface ∞)
        M.isPointedSystem_circle
        (hb'.comp_perm (Equiv.ofBijective ρ (Finite.injective_iff_bijective.1 hρi)))
        (fun k l => SmallTranslate.crosses_of_isTransversePair hs₃g.transverse k (ρ l))
        (fun _ => rfl) hρ
    · rintro (h | ⟨t, ht⟩)
      · obtain ⟨l', hl'⟩ := hcirc l
        exact hs₃g.base_off i l' (Or.inl (hl' ▸ h))
      · refine hjT _ (Or.inr ⟨i, rfl⟩) l ⟨t, ?_⟩
        have e := m.injective (((hs₂apply _).symm.trans ht).trans (hmCC _ (hP i)).symm)
        simp [← e]
    · rw [hs₂apply, hjP]
      rintro (h | h)
      · exact haP i (hmCC' _ (mem_iUnion.2 ⟨l, h⟩))
      · exact hmT _ (Or.inl ⟨i, rfl⟩) l h
  obtain ⟨hv₂, hc₂⟩ := hv₁.symmetry_trans hA hs₁ b hs₂g hc₁
  -- the two positions have the same circles
  obtain ⟨k₀, hk₀⟩ := exists_symmetry
    (trans_mem_fixedGroup (symm_mem_fixedGroup hs₃g.mem) hs₂g.mem) fun i => by
      obtain ⟨l, hl⟩ := hcirc i
      refine ⟨l, ?_⟩
      show (⇑s₃.symm ∘ ⇑s₂) '' _ = _
      rw [image_comp, ← hmoved, hl, hmoved, ← image_comp]
      simp
  obtain ⟨k, hk⟩ := k₀.exists_symm
  have hks : k.map.trans s₂ = s₃ := by
    rw [hk, hk₀]
    exact Diffeomorph.ext fun x => s₂.apply_symm_apply _
  have hv₃ := hv₂.trans_symmetry (k := k) hA hs₂g (hks.symm ▸ hs₃g) hc₂
  have hc₃ := hc₂.trans_symmetry (k := k) hs₂g (hks.symm ▸ hs₃g)
  rw [hks] at hv₃ hc₃
  -- back to the second position
  obtain ⟨km', hkm'⟩ := km.exists_symm
  have hback : s₃.trans km'.map = s' := by
    rw [hs₃, hkm']
    exact Diffeomorph.ext fun x => km.map.symm_apply_apply _
  have hv₄ := (hv₃.symmetry_trans hA hs₃g km' (hback.symm ▸ hs') hc₃).1
  obtain ⟨θ, -, -, hθ, -, -, -⟩ := hv
  obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 hθ
  have hpA : ∀ i, p i ∈ A := fun i =>
    Or.inl (mem_iUnion.2 ⟨_, _, (congrFun hσ i).symm⟩)
  rw [hback, show (⇑km'.map ∘ ⇑b.map ∘ p) = g ∘ p from funext fun i => by
    show km'.map (b.map (p i)) = g (p i)
    rw [hkm', hb, hkm]
    exact (m.symm_apply_apply _).trans (hhA _ (hpA i)), hp] at hv₄
  exact hv₄.unique hs' hv'|>.symm

end GradingModel

/-- **The degree of a torsion generator is one number**: its values in any two frames agree, where
the disc of the model is round and its symmetries act on tethers. -/
theorem HasDegree.unique {Ms : GradingModels} {E : PointedDiagram} {x : E.Generator}
    (hA : IsTetherAction (GradingModel.Symmetry.readingHom (Ms E.d E.d_pos))
      GradingModel.Symmetry.tetherVector GradingModel.Symmetry.symmetryNumber)
    (hround : (Ms E.d E.d_pos).HasRoundDisc) (hx : IsTorsionAt E x) {q q' : ℚ}
    (h : HasDegree Ms E x q) (h' : HasDegree Ms E x q') : q = q' := by
  obtain ⟨e, s, p, hf, hp, hv⟩ := h
  obtain ⟨e', s', p', hf', hp', hv'⟩ := h'
  have hz : e' (Ms E.d E.d_pos).base = e (Ms E.d E.d_pos).base :=
    singleton_eq_singleton_iff.1 (hf'.base_eq.symm.trans hf.base_eq)
  have key : ∀ {c c' : Fin E.d → Circle → (Ms E.d E.d_pos).Surface} {L : Set (Set E.Surface)},
      range (fun i => range (e ∘ c i)) = L → range (fun i => range (e' ∘ c' i)) = L →
        ∀ i, ∃ l, e.trans e'.symm '' range (c i) = range (c' l) := fun {c c' L} h₁ h₂ i => by
    obtain ⟨l, hl⟩ := (h₁.trans h₂.symm).le (mem_range_self i)
    refine ⟨l, ?_⟩
    show (⇑e'.symm ∘ ⇑e) '' _ = _
    rw [image_comp, ← range_comp e, ← hl]
    simp only [range_comp, ← image_comp]
    simp
  refine GradingModel.HasValue.eq_of_circles hA hround hf.general hf'.general
    (g := e.trans e'.symm) ?_ ?_ (key hf.lower_eq hf'.lower_eq) (key hf.upper_eq hf'.upper_eq) ?_ hv
    hv' (hf.isCentredAt hp hx)
  · exact det_trans_pos (fun a => hf.preserves a (mem_univ a))
      (BP.det_mfderiv_symm_pos e' fun a => hf'.preserves a (mem_univ a))
  · show e'.symm (e (Ms E.d E.d_pos).base) = (Ms E.d E.d_pos).base
    rw [← hz, e'.symm_apply_apply]
  · obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (hp.trans hp'.symm)
    refine (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨σ, funext fun i => ?_⟩
    have := congrArg e'.symm (congrFun hσ i)
    simpa using this

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

end
