import Canon.Lemmas.FloerAnalysis.HS.SlideCrossings
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Isotopy.Proofs.Winding

/-!
# Segments of an isotopy

Two admitted pairs of isotopic systems on the surface of a stage are joined through admitted
pairs by two diffeotopies of the surface and three moves of the second system, each off a guard:
the first diffeotopy carries the second system to its end, the wound second system has guards
that the moving first system avoids, and the second diffeotopy carries that one.

## Main definitions

* `FloerTheory.IsIsotopyRelation o f s A R`: relations that follow diffeotopies and guarded moves.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.IsGuard.map`: guards follow diffeotopies.
* `FurtherProofs.DInvariant.FloerTheory.IsIsotopyRelation.of_isotopic`: admitted pairs of isotopic
  systems are related. -/

open Set Function Topology Canon HeegaardFloer

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory

open FurtherProofs.DInvariant

open _root_.FloerAnalysis _root_.FloerAnalysis.MOV _root_.FloerAnalysis.Isotopy
  _root_.FloerAnalysis.SpinAdmissible

open HeegaardFloer.CurveFamily

variable {M : Canon.ClosedOrientedManifold 3} {A : Stage M}
  {o : _root_.Manifold.Orientation (𝓡 3) M.carrier} {f : Flavour}
  {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}
  {a b a' b' : Fin A.diagram.d → Circle → A.diagram.Surface} {Q : Set A.diagram.Surface}

/-- The diffeomorphisms `Φ t` of the surface are smooth in `t` with their inverses, begin at the
identity and fix the basepoint. -/
structure IsBasedDiffeotopy (A : Stage M)
    (Φ : ℝ → A.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ A.diagram.Surface) : Prop where
  /-- They are smooth in the time. -/
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
    fun p : ℝ × A.diagram.Surface => Φ p.1 p.2
  /-- So are the inverses. -/
  contMDiff_symm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
    fun p : ℝ × A.diagram.Surface => (Φ p.1).symm p.2
  /-- They begin at the identity. -/
  map_zero : ∀ x, Φ 0 x = x
  /-- They fix the basepoint. -/
  map_w : ∀ t m, Φ t (A.diagram.w m) = A.diagram.w m

/-- The diffeomorphism `φ` carries the circles of `a` to those of `a'`. -/
def Carries {n : ℕ} (φ : A.diagram.Surface → A.diagram.Surface)
    (a a' : Fin n → Circle → A.diagram.Surface) : Prop :=
  range (fun i => φ '' range (a i)) = range (range ∘ a')

/-- The union of carried circles. -/
theorem Carries.circleSet_eq {n : ℕ} {φ : A.diagram.Surface → A.diagram.Surface}
    {a a' : Fin n → Circle → A.diagram.Surface} (h : Carries φ a a') :
    Manifold3.circleSet a' = φ '' Manifold3.circleSet a := by
  rw [Manifold3.circleSet, Manifold3.circleSet, image_iUnion, ← sUnion_range, ← sUnion_range,
    show (fun i => range (a' i)) = range ∘ a' from rfl, ← h]

/-- Composed circles are carried. -/
theorem carries_comp {n : ℕ} (φ : A.diagram.Surface → A.diagram.Surface)
    (a : Fin n → Circle → A.diagram.Surface) : Carries φ a fun i => φ ∘ a i :=
  congrArg range (funext fun i => (range_comp φ (a i)).symm)

/-- **Guards follow diffeotopies.** -/
theorem IsGuard.map {Φ : ℝ → A.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ A.diagram.Surface}
    (hΦ : IsBasedDiffeotopy A Φ) (hQ : IsGuard o f s A a b Q) (ha : Carries (Φ 1) a a')
    (hb : Carries (Φ 1) b b') : IsGuard o f s A a' b' (Φ 1 '' Q) := by
  obtain ⟨hQd, F, G, h, hFu, hGu, hh, hwit⟩ := hQ
  refine ⟨?_, F.comap (Φ 1).symm.toHomeomorph, G.comap (Φ 1).symm.toHomeomorph, h, ?_, ?_, ?_,
    ?_⟩
  · rw [ha.circleSet_eq, hb.circleSet_eq, ← image_union]
    exact disjoint_image_of_injective (Φ 1).injective hQd
  · rw [ha.circleSet_eq, ← hFu]
    show (⋃ i, (Φ 1).symm ⁻¹' F.curve i) = _
    rw [← preimage_iUnion]
    exact ((Φ 1).toEquiv.image_eq_preimage_symm _).symm
  · rw [hb.circleSet_eq, ← hGu]
    show (⋃ i, (Φ 1).symm ⁻¹' G.curve i) = _
    rw [← preimage_iUnion]
    exact ((Φ 1).toEquiv.image_eq_preimage_symm _).symm
  · refine hh.congr fun v => exists_combo_comap_eq (F := F)
      (e := fun t : unitInterval => (Φ (t : ℝ)).symm.toHomeomorph)
      (hΦ.contMDiff_symm.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
      (fun z => ?_) v
    exact (Φ (0 : ℝ)).toEquiv.symm_apply_eq.2 (hΦ.map_zero z).symm
  · intro v u L hL hv
    have hval : ∀ x, liftValue F G v u (L.comp ⟨Φ 1, (Φ 1).continuous⟩) x =
        liftValue (F.comap (Φ 1).symm.toHomeomorph) (G.comap (Φ 1).symm.toHomeomorph) v u L
          (Φ 1 x) := fun x => by
      simp [liftValue, CutFamily.combo_comap]
    have hL' : IsPeriodicLift F G (range A.diagram.w) v u (L.comp ⟨Φ 1, (Φ 1).continuous⟩) := by
      refine ⟨fun x => ?_, ?_⟩
      · have := hL.1 (Φ 1 x)
        simpa [CutFamily.combo_comap] using this
      · rintro _ ⟨m, rfl⟩
        rw [hval, hΦ.map_w]
        exact hL.2 _ ⟨m, rfl⟩
    obtain ⟨hs, hw⟩ := hwit v u _ hL' hv
    refine ⟨fun hf n hn => ?_, fun hf h0 => ?_⟩
    · obtain ⟨q, hq, hlt⟩ := hs hf n hn
      exact ⟨Φ 1 q, mem_image_of_mem _ hq, by rwa [← hval]⟩
    · obtain ⟨⟨q, hq, hlt⟩, q', hq', hlt'⟩ := hw hf h0
      exact ⟨⟨Φ 1 q, mem_image_of_mem _ hq, by rwa [← hval]⟩,
        Φ 1 q', mem_image_of_mem _ hq', by rwa [← hval]⟩

/-- A relation of pairs on the surface of a stage follows diffeotopies that fix the basepoint and
guarded moves of the second system, and is transitive through admitted pairs. -/
structure IsIsotopyRelation (o : _root_.Manifold.Orientation (𝓡 3) M.carrier) (f : Flavour)
    (s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier) (A : Stage M)
    (R : (Fin A.diagram.d → Circle → A.diagram.Surface) →
      (Fin A.diagram.d → Circle → A.diagram.Surface) →
      (Fin A.diagram.d → Circle → A.diagram.Surface) →
      (Fin A.diagram.d → Circle → A.diagram.Surface) → Prop) : Prop where
  /-- It is transitive through admitted pairs. -/
  trans : ∀ a₁ b₁ a₂ b₂ a₃ b₃ (g₁ : A.IsSystemPair a₁ b₁) (g₂ : A.IsSystemPair a₂ b₂)
    (g₃ : A.IsSystemPair a₃ b₃), g₁.stage.IsAdmissibleFor o f s →
    g₂.stage.IsAdmissibleFor o f s → g₃.stage.IsAdmissibleFor o f s →
    R a₁ b₁ a₂ b₂ → R a₂ b₂ a₃ b₃ → R a₁ b₁ a₃ b₃
  /-- It follows diffeotopies. -/
  diffeotopy : ∀ a b a' b' (g : A.IsSystemPair a b) (g' : A.IsSystemPair a' b')
    (Φ : ℝ → A.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ A.diagram.Surface),
    g.stage.IsAdmissibleFor o f s → g'.stage.IsAdmissibleFor o f s → IsBasedDiffeotopy A Φ →
    Carries (Φ 1) a a' → Carries (Φ 1) b b' → R a b a' b'
  /-- It follows guarded moves. -/
  move : ∀ a b b' (_ : A.IsSystemPair a b) (_ : A.IsSystemPair a b') (Q : Set A.diagram.Surface),
    Q.Finite → IsGuard o f s A a b Q →
    IsSmoothCircleIsotopy (range A.diagram.w ∪ Q) b b' → R a b a b'

/-- The diffeotopy of an isotopy off a closed set with the basepoint, and the system it carries
another one to. -/
theorem exists_isBasedDiffeotopy {S : Set A.diagram.Surface} (hS : IsClosed S)
    (hwS : range A.diagram.w ⊆ S) {n : ℕ} {γ γ' : Fin n → Circle → A.diagram.Surface}
    (h : IsSmoothCircleIsotopy S γ γ') :
    ∃ Φ, IsBasedDiffeotopy A Φ ∧ (∀ t, ∀ x ∈ S, Φ t x = x) ∧ Carries (Φ 1) γ γ' := by
  obtain ⟨Φ, hΦ, hΦ', hid, hfix, hcarry⟩ :=
    BP.exists_diffeotopy_of_isSmoothCircleIsotopy hS isCompact_univ (subset_univ _) h
  exact ⟨Φ, ⟨hΦ, hΦ', hid, fun t m => hfix t _ (hwS (mem_range_self m))⟩, hfix, hcarry⟩

/-- A system carried by a diffeotopy that fixes a set is isotopic to it off the set. -/
theorem isotopy_comp {Φ : ℝ → A.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ A.diagram.Surface}
    (hΦ : IsBasedDiffeotopy A Φ) {S : Set A.diagram.Surface} (hfix : ∀ t, ∀ x ∈ S, Φ t x = x)
    (ha : IsSystem S a) :
    IsSystem S (fun i => Φ 1 ∘ a i) ∧ IsSmoothCircleIsotopy S a fun i => Φ 1 ∘ a i := by
  refine ⟨((image_congr fun x hx => hfix 1 x hx).trans (image_id' S)) ▸ ha.map (Φ 1),
    fun i p => Φ p.1 (a i p.2), fun i => hΦ.contMDiff.comp
      (contMDiff_fst.prodMk ((ha.isSmoothEmbedding i).contMDiff.comp contMDiff_snd)), ?_, rfl,
    fun t _ => ⟨fun i => ⟨(ha.isSmoothEmbedding i).diffeomorph_comp (Φ t), ?_⟩,
      fun i j hij => ?_⟩⟩
  · simp only [hΦ.map_zero]
    rfl
  · refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ hu
    exact disjoint_left.1 (ha.disjoint_avoid i) (mem_range_self u)
      ((Φ t).injective (hfix t _ hu) ▸ hu)
  · refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    exact disjoint_left.1 (ha.disjoint hij) ⟨u, rfl⟩ ⟨v, (Φ t).injective hv⟩

/-- A carried pair with the second circles named anew is a pair. -/
theorem isSystemPair_comp {Φ : ℝ → A.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ A.diagram.Surface}
    (hΦ : IsBasedDiffeotopy A Φ) (g : A.IsSystemPair a b)
    (hb' : IsSystem (range A.diagram.w) b') (hB : A.BoundsIn A.sideᶜ b')
    (hb : Carries (Φ 1) b b') : A.IsSystemPair (fun i => Φ 1 ∘ a i) b' := by
  obtain ⟨hsys, hiso⟩ := isotopy_comp hΦ
    (fun t x hx => by obtain ⟨m, rfl⟩ := hx; exact hΦ.map_w t m) g.lower
  refine ⟨rfl, hsys, hb', fun i j u t hut => ?_,
    g.lower_bounds.of_isotopy (fun x _ => (A.map_mem x).1) hiso, hB⟩
  obtain ⟨k, hk⟩ : range (b' j) ∈ range fun k => Φ 1 '' range (b k) :=
    hb.symm.le (mem_range_self j)
  exact HS.transverse_of_range_eq (hsys.isSmoothEmbedding i)
    ((g.upper.isSmoothEmbedding k).diffeomorph_comp (Φ 1)) (hb'.isSmoothEmbedding j)
    (hk.symm.trans (range_comp _ _).symm)
    (fun u t => crosses_comp (Φ 1) (fun i => (g.lower.isSmoothEmbedding i).contMDiff)
      (fun i => (g.upper.isSmoothEmbedding i).contMDiff) g.crosses i k u t) hut

/-- A system avoiding a second set as well. -/
theorem isSystem_union {S T : Set A.diagram.Surface} (ha : IsSystem S a)
    (hT : Disjoint T (Manifold3.circleSet a)) : IsSystem (S ∪ T) a :=
  ⟨ha.isSmoothEmbedding, ha.disjoint, fun i => disjoint_union_right.2 ⟨ha.disjoint_avoid i,
    (hT.mono_right (subset_iUnion (fun i => range (a i)) i)).symm⟩, ha.isPreconnected_compl⟩

/-- **Admitted pairs of isotopic systems are related** by every relation that follows
diffeotopies and guarded moves. -/
theorem IsIsotopyRelation.of_isotopic [ConnectedSpace M.carrier]
    {R : (Fin A.diagram.d → Circle → A.diagram.Surface) →
      (Fin A.diagram.d → Circle → A.diagram.Surface) →
      (Fin A.diagram.d → Circle → A.diagram.Surface) →
      (Fin A.diagram.d → Circle → A.diagram.Surface) → Prop}
    (hR : IsIsotopyRelation o f s A R) {a₀ b₀ a₁ b₁ : Fin A.diagram.d → Circle → A.diagram.Surface}
    (g₀ : A.IsSystemPair a₀ b₀) (g₁ : A.IsSystemPair a₁ b₁)
    (hg₀ : g₀.stage.IsAdmissibleFor o f s) (hg₁ : g₁.stage.IsAdmissibleFor o f s)
    (Ha : IsSmoothCircleIsotopy (range A.diagram.w) a₀ a₁)
    (Hb : IsSmoothCircleIsotopy (range A.diagram.w) b₀ b₁) : R a₀ b₀ a₁ b₁ := by
  have hside : IsSide A.side := hg₀.1
  obtain ⟨Q₀, hQ₀f, hQ₀⟩ := exists_isGuard g₀ hg₀
  obtain ⟨Q₁, hQ₁f, hQ₁⟩ := exists_isGuard g₁ hg₁
  have hwf := finite_range A.diagram.w
  -- the second system is carried to its end
  obtain ⟨Φ, hΦ, -, hcarry⟩ := exists_isBasedDiffeotopy hwf.isClosed subset_rfl Hb
  have gp := isSystemPair_comp hΦ g₀ g₁.upper g₁.upper_bounds hcarry
  have hQp := hQ₀.map hΦ (carries_comp _ a₀) hcarry
  have hgp := hQp.isAdmissibleFor gp hside
  have Hp : IsSmoothCircleIsotopy (range A.diagram.w) (fun i => Φ 1 ∘ a₀ i) a₁ :=
    isSmoothCircleIsotopy_trans (isSmoothCircleIsotopy_symm (isotopy_comp hΦ
      (fun t x hx => by obtain ⟨m, rfl⟩ := hx; exact hΦ.map_w t m) g₀.lower).2) Ha
  obtain ⟨U, hU, hwU, Hp'⟩ := exists_isOpen_isotopy Hp
  -- wound second system, with guards which the first avoids
  have hd : Disjoint (Φ 1 '' Q₀ ∪ Q₁) (Manifold3.circleSet b₁) :=
    disjoint_union_left.2 ⟨(disjoint_union_right.1 hQp.1).2, (disjoint_union_right.1 hQ₁.1).2⟩
  obtain ⟨c, T, hc, hiso, hTf, hTU, hT⟩ := exists_isGuard_winding hside f o s
    (hwf.union ((hQ₀f.image _).union hQ₁f)) subset_union_left (isSystem_union g₁.upper hd)
    g₁.upper_bounds (α := fun k : Bool => if k then (fun i => Φ 1 ∘ a₀ i) else a₁)
    (fun k => by cases k <;> simp [gp.lower, g₁.lower])
    (fun k => by cases k <;> simp [gp.lower_bounds, g₁.lower_bounds]) hU hwU
    (fun k => by
      cases k
      · exact disjoint_of_isotopy Hp'
      · exact disjoint_of_isotopy (isSmoothCircleIsotopy_symm Hp'))
  obtain ⟨gpc, hTp⟩ : A.IsSystemPair (fun i => Φ 1 ∘ a₀ i) c ∧
      IsGuard o f s A (fun i => Φ 1 ∘ a₀ i) c T := by simpa using hT true
  obtain ⟨g₁c, hT₁⟩ : A.IsSystemPair a₁ c ∧ IsGuard o f s A a₁ c T := by simpa using hT false
  have hgpc := hTp.isAdmissibleFor gpc hside
  have hg₁c := hT₁.isAdmissibleFor g₁c hside
  -- the first system is carried to its end
  obtain ⟨Ψ, hΨ, hΨfix, hcarry'⟩ := exists_isBasedDiffeotopy (hwf.union hTf).isClosed
    subset_union_left (isSmoothCircleIsotopy_mono Hp' (union_subset hwU hTU))
  obtain ⟨hd₁, hisoc⟩ := isotopy_comp hΨ hΨfix
    (isSystem_union gpc.upper (disjoint_union_right.1 hTp.1).2)
  have gq : A.IsSystemPair a₁ (fun i => Ψ 1 ∘ c i) :=
    { card_eq := rfl
      lower := g₁.lower
      upper := hd₁.mono subset_union_left
      crosses := fun i j u t hut => by
        obtain ⟨k, hk⟩ : range (a₁ i) ∈ range fun k => Ψ 1 '' range (Φ 1 ∘ a₀ k) :=
          hcarry'.symm.le (mem_range_self i)
        exact crosses_symm (fun j' i' t' u' => HS.transverse_of_range_eq
          (hd₁.isSmoothEmbedding j')
          ((gp.lower.isSmoothEmbedding k).diffeomorph_comp (Ψ 1)) (g₁.lower.isSmoothEmbedding i)
          (hk.symm.trans (range_comp _ _).symm)
          (fun t u => crosses_comp (Ψ 1) (fun i => (gpc.upper.isSmoothEmbedding i).contMDiff)
            (fun i => (gp.lower.isSmoothEmbedding i).contMDiff) (crosses_symm gpc.crosses) j' k
            t u) : Crosses (fun j => Ψ 1 ∘ c j) (fun _ => a₁ i)) i j u t hut
      lower_bounds := g₁.lower_bounds
      upper_bounds := gpc.upper_bounds.of_isotopy (fun x _ => (A.map_mem x).2) hisoc }
  have hTq := hT₁.move hTf hisoc
  have hgq := hTq.isAdmissibleFor gq hside
  -- the five steps
  have s₁ : R a₀ b₀ (fun i => Φ 1 ∘ a₀ i) b₁ := hR.diffeotopy _ _ _ _ g₀ gp Φ hg₀ hgp hΦ
    (carries_comp _ a₀) hcarry
  have s₂ : R (fun i => Φ 1 ∘ a₀ i) b₁ (fun i => Φ 1 ∘ a₀ i) c :=
    hR.move _ _ _ gp gpc _ (hQ₀f.image _) hQp
      (isSmoothCircleIsotopy_mono hiso (union_subset_union_right _ subset_union_left))
  have s₃ : R (fun i => Φ 1 ∘ a₀ i) c a₁ (fun i => Ψ 1 ∘ c i) :=
    hR.diffeotopy _ _ _ _ gpc gq Ψ hgpc hgq hΨ hcarry' (carries_comp _ c)
  have s₄ : R a₁ (fun i => Ψ 1 ∘ c i) a₁ c :=
    hR.move _ _ _ gq g₁c T hTf hTq (isSmoothCircleIsotopy_symm hisoc)
  have hiso₁ := isSmoothCircleIsotopy_mono hiso
    (union_subset_union_right (range A.diagram.w) subset_union_right)
  have s₅ : R a₁ c a₁ b₁ := hR.move _ _ _ g₁c g₁ Q₁ hQ₁f (hQ₁.move hQ₁f hiso₁)
    (isSmoothCircleIsotopy_symm hiso₁)
  exact hR.trans _ _ _ _ _ _ g₀ gq g₁ hg₀ hgq hg₁
    (hR.trans _ _ _ _ _ _ g₀ gpc gq hg₀ hgpc hgq
      (hR.trans _ _ _ _ _ _ g₀ gp gpc hg₀ hgp hgpc s₁ s₂) s₃)
    (hR.trans _ _ _ _ _ _ gq g₁c g₁ hgq hg₁c hg₁ s₄ s₅)

end FurtherProofs.DInvariant.FloerTheory

end
