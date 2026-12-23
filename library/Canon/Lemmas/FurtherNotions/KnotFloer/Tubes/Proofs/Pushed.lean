/-
The lower circles pushed over the feet of the tubes.
-/
import Canon.Lemmas.FloerAnalysis.Diag.ComplexOrientation
import Canon.Lemmas.FloerAnalysis.MOV.DiagramsJoined
import Canon.Lemmas.FloerAnalysis.SURG.PositiveJacobian
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.FurtherNotions.KnotFloer.Tubes.Proofs.PushMeridian
import Canon.Lemmas.FurtherNotions.KnotFloer.Tubes.Turn

/-!
# The pushed circles

The diagram of a link has a piece of a torus at every component, with the meridian among its lower
circles and the two points of the link on either side of it.  On the surface with tubes between
these points the meridians are pushed over the points of the second kind.

## Main result

* `FurtherNotions.KnotFloer.exists_pushed`: the push; the pushed circles are joined to the old ones by
  isotopies and handleslides, and homologous to them up to the other circles.
-/

open Set Function Filter FloerAnalysis
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherNotions.KnotFloer

variable {l : ℕ} {P : Link.LinkPointed l} {ε : ℝ} {G : Fin l → ℝ × ℝ → P.D.Surface}
  {E : PointedDiagram} {f : OpenPartialHomeomorph P.D.Surface E.Surface}
  {R : Set (P.D.Surface × P.D.Surface)}

/-- **The circles are pushed over the points `z`**, and joined to the old ones.  A pushed circle is
the old one, or a map to the circle with equal values on both has non-zero degree on it alone. -/
theorem exists_pushed (hε : 0 < ε) (hε' : ε < 1)
    (hG : ∀ c, IsTorusPiece P.D (P.w c) (P.z c) ε (G c))
    (hd : Pairwise fun c c' => Disjoint (G c '' cross ε) (G c' '' cross ε)) (hf : IsPlumbing f R)
    (hR : ∀ r ∈ R, r.1 ∈ range P.w ∧ r.2 ∈ range P.z)
    (hs : (⋃ i, range (P.D.lower i)) ∪ (⋃ j, range (P.D.upper j)) ⊆ f.source) (hk : E.k = 1)
    (hlo : (range fun i => range (E.lower i)) = (range fun i => range (f ∘ P.D.lower i)))
    (hw : range E.w = f '' (range P.w \ Prod.fst '' R)) :
    ∃ φ : P.D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ P.D.Surface, IsOrientationPreservingOn φ univ ∧
      (∀ x, φ x ≠ x → ∃ c, x ∈ G c '' (Ioo (-(ε / 2)) ε ×ˢ Ioo (-(ε / 2)) (ε / 2))) ∧
      (∀ c, φ (P.z c) ∈ G c '' (Ioo (-(ε / 2)) 0 ×ˢ {0})) ∧
      MOV.SystemsJoined (range E.w) E.lower (pushed f φ E.lower) ∧
      ∀ i, pushed f φ E.lower i = E.lower i ∨ ∃ u : C(E.Surface, Circle),
        (∀ j t, u (pushed f φ E.lower j t) = u (E.lower j t)) ∧ ∀ j,
          Circle.degree (u.comp ⟨E.lower j, (E.lower_isSmoothEmbedding j).isEmbedding.continuous⟩) ≠
            0 ↔ j = i := by
  classical
  have hπ := Real.pi_gt_three
  -- the pieces are numbered
  have hnum : ∀ {c c' x}, x ∈ G c '' cross ε → x ∈ G c' '' cross ε → c = c' := by
    intro c c' x h h'
    by_contra hne
    exact disjoint_left.1 (hd hne) h h'
  have hwc : ((-(ε / 2), 0) : ℝ × ℝ) ∈ cross ε := mem_cross_of_snd hε hε' (by simpa using hε)
  have hzc : ((ε / 2, 0) : ℝ × ℝ) ∈ cross ε := mem_cross_of_snd hε hε' (by simpa using hε)
  have hwN : ∀ c, P.w c ∈ G c '' cross ε := fun c => (hG c).w_eq ▸ mem_image_of_mem _ hwc
  have hzN : ∀ c, P.z c ∈ G c '' cross ε := fun c => (hG c).z_eq ▸ mem_image_of_mem _ hzc
  have hfeet : ∀ c, ∀ x ∈ G c '' cross ε, x ∉ f.source → x = P.w c ∨ x = P.z c := by
    intro c x hx hxs
    rw [hf.source_eq, notMem_compl_iff] at hxs
    rcases hxs with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · obtain ⟨c', hc'⟩ := (hR r hr).1
      exact Or.inl (hnum hx (hc' ▸ hwN c') ▸ hc'.symm)
    · obtain ⟨c', hc'⟩ := (hR r hr).2
      exact Or.inr (hnum hx (hc' ▸ hzN c') ▸ hc'.symm)
  -- the basepoint
  obtain ⟨x₀, ⟨⟨c₀, rfl⟩, hx₀R⟩, hE⟩ : ∃ x₀ ∈ range P.w \ Prod.fst '' R, range E.w = {f x₀} := by
    have : Unique (Fin E.k) := hk ▸ inferInstanceAs (Unique (Fin 1))
    obtain ⟨x₀, hx₀, h⟩ := hw ▸ mem_range_self (f := E.w) default
    exact ⟨x₀, hx₀, by rw [range_unique, h]⟩
  have hx₀ : P.w c₀ ∈ f.source := by
    rw [hf.source_eq]
    rintro (h | ⟨r, hr, h⟩)
    · exact hx₀R h
    · obtain ⟨c', hc'⟩ := (hR r hr).2
      have hcc : c₀ = c' := hnum (hwN c₀) (h ▸ hc' ▸ hzN c')
      subst hcc
      have := (hG c₀).fst_eq hε hε' ((hG c₀).w_eq.symm.trans (h.symm.trans (hc'.symm.trans
        (hG c₀).z_eq))) hwc (abs_lt.2 ⟨by simp only; linarith, by simp only; linarith⟩)
        (abs_le.2 ⟨by simp only; linarith, by simp only; linarith⟩)
      simp only at this
      linarith
  have hx₀w : ∀ c, P.w c₀ ∈ G c '' cross ε → P.w c₀ = P.w c := fun c h => by
    rw [hnum (hwN c₀) h]
  -- the lower circles on the old surface
  set q : Fin E.d → Circle → P.D.Surface := fun i => f.symm ∘ E.lower i with hq
  have hls : ∀ j, range (P.D.lower j) ⊆ f.source := fun j =>
    (subset_iUnion (fun i => range (P.D.lower i)) j).trans (subset_union_left.trans hs)
  have hlo' : ∀ i, ∃ j, range (E.lower i) = f '' range (P.D.lower j) := fun i => by
    obtain ⟨j, hj⟩ := hlo ▸ mem_range_self (f := fun i => range (E.lower i)) i
    exact ⟨j, hj.symm.trans (range_comp _ _)⟩
  have hqr : ∀ i j, range (E.lower i) = f '' range (P.D.lower j) →
      range (q i) = range (P.D.lower j) := fun i j h => by
    rw [hq, range_comp, h]
    exact f.symm_image_image_of_subset_source (hls j)
  have ht : ∀ i t, E.lower i t ∈ f.target := fun i t => by
    obtain ⟨j, hj⟩ := hlo' i
    obtain ⟨x, hx, e⟩ := hj.subset (mem_range_self t)
    exact e ▸ f.map_source (hls j hx)
  have hfq : ∀ i t, f (q i t) = E.lower i t := fun i t => f.right_inv (ht i t)
  have hqs : ∀ i t, q i t ∈ f.source := fun i t => f.map_target (ht i t)
  have hqe : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (q i) := fun i =>
    MOV.isSmoothEmbedding_comp_of_source (φ := f.symm) hf.contMDiffOn_symm
      hf.isOrientationPreservingOn_symm (E.lower_isSmoothEmbedding i) (ht i)
  -- one of them is the meridian of each piece
  have hκ : ∀ c, ∃ κ, range (q κ) = range (fun t => G c (0, t)) ∧
      ∀ i, i ≠ κ → Disjoint (range (q i)) (G c '' cross ε) := by
    intro c
    obtain ⟨k, hk1, hk2⟩ := (hG c).exists_lower
    obtain ⟨κ, hκ⟩ := hlo.symm ▸ mem_range_self (f := fun i => range (f ∘ P.D.lower i)) k
    have hκ' : range (E.lower κ) = f '' range (P.D.lower k) := hκ.trans (range_comp _ _)
    refine ⟨κ, (hqr κ k hκ').trans hk1, fun i hi => ?_⟩
    obtain ⟨j, hj⟩ := hlo' i
    rw [hqr i j hj]
    refine hk2 j fun hjk => ?_
    subst hjk
    obtain ⟨x, hx⟩ := range_nonempty (E.lower i)
    exact disjoint_left.1 (E.lower_disjoint hi) hx (hκ'.symm ▸ hj ▸ hx)
  choose κ hκr hκd using hκ
  have hS : Surface.IsOfType E.Surface E.d 0 0 := by
    have h1 : E.d = E.genus := by
      have := E.d_add_one
      omega
    exact h1 ▸ E.isOfType
  have hbox : ∀ c, IsOpen (G c '' pushBox ε) := fun c =>
    (hG c).isOpen_image (isOpen_Ioo.prod isOpen_Ioo) (pushBox_subset_cross hε hε')
  have hboxc : ∀ c, IsPreconnected (G c '' pushBox ε) := fun c =>
    ((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected.image _
      ((hG c).contMDiffOn.continuousOn.mono (pushBox_subset_cross hε hε'))
  have hbN : ∀ {c}, G c '' pushBox ε ⊆ G c '' cross ε := fun {c} =>
    image_mono (pushBox_subset_cross hε hε')
  have hleft : ((-(ε / 4), 0) : ℝ × ℝ) ∈ pushBox ε :=
    ⟨⟨by simp only; linarith, by simp only; linarith⟩, by simp only; linarith,
      by simp only; linarith⟩
  have hzb : ∀ c, P.z c ∈ G c '' pushBox ε := fun c => (hG c).z_eq ▸ mem_image_of_mem _
    ⟨⟨by simp only; linarith, by simp only; linarith⟩, by simp only; linarith,
      by simp only; linarith⟩
  have hleft' : ((-(ε / 4), 0) : ℝ × ℝ) ∈ Ioo (-(ε / 2)) 0 ×ˢ ({0} : Set ℝ) :=
    ⟨⟨by simp only; linarith, by simp only; linarith⟩, mem_singleton _⟩
  -- the pushes, one piece after the other
  have main : ∀ s : Finset (Fin l), ∃ φ : P.D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ P.D.Surface,
      (∀ o : Manifold.Orientation 𝓘(ℝ, ℂ) P.D.Surface, o.Preserves o φ) ∧
      (∀ x, φ x ≠ x → ∃ c ∈ s, x ∈ G c '' pushBox ε) ∧
      (∀ c ∈ s, φ (P.z c) ∈ G c '' (Ioo (-(ε / 2)) 0 ×ˢ {0})) ∧
      (∀ i t, φ.symm (q i t) ∈ f.source) ∧
      MOV.IsSystem {f (P.w c₀)} (fun i => f ∘ φ.symm ∘ q i) ∧
      MOV.SystemsJoined {f (P.w c₀)} E.lower fun i => f ∘ φ.symm ∘ q i := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have e : (fun i => f ∘ (Diffeomorph.refl 𝓘(ℝ, ℂ) P.D.Surface ∞).symm ∘ q i) = E.lower :=
        funext fun i => funext fun t => hfq i t
      refine ⟨Diffeomorph.refl _ _ _, fun o x => o.preservesAt_id x, fun x hx => absurd rfl hx,
        fun c hc => absurd hc (Finset.notMem_empty c), hqs, ?_, ?_⟩
      · rw [e, ← hE, ← union_empty (range E.w)]
        exact MOV.isSystem_lower hk fun i => disjoint_empty _
      · rw [e]
        exact .refl _ _
    | insert a s ha ih =>
      obtain ⟨φ, hφo, hφ, hφz, hφs, hφS, hφJ⟩ := ih
      obtain ⟨ψ, hψ, hψfix, hψo, -⟩ := Manifold.exists_diffeomorph_apply_eq_of_isPreconnected
        (I := 𝓘(ℝ, ℂ)) (hbox a) (hboxc a) (fun _ _ => BoundarylessManifold.isInteriorPoint)
        (hzb a) (mem_image_of_mem _ hleft)
      have hφa : ∀ {x}, x ∈ G a '' cross ε → φ x = x := fun {x} hx => by
        by_contra hne
        obtain ⟨c, hc, hxc⟩ := hφ x hne
        exact ha (hnum hx (hbN hxc) ▸ hc)
      have hφa' : ∀ {x}, x ∈ G a '' cross ε → φ.symm x = x := fun {x} hx => by
        conv_lhs => rw [← hφa hx]
        exact φ.symm_apply_apply x
      have hψ' : ∀ x, ψ x ≠ x → x ∈ G a '' pushBox ε := fun x hx => by
        by_contra h
        exact hx (hψfix x h)
      obtain ⟨h1, h2, h3⟩ := (hG a).systemsJoined_push hε hε' hf (hfeet a) hS hx₀ (hx₀w a)
        (fun i => (hqe i).diffeomorph_comp φ.symm) hφs hφS (k := κ a) (by
          rw [range_comp, hκr a]
          have h : EqOn φ.symm id (range fun t => G a (0, t)) := by
            rintro _ ⟨t, rfl⟩
            exact hφa' ⟨_, mem_cross_of_fst hε hε' (by simpa using hε), rfl⟩
          rw [h.image_eq, image_id]) (fun i hi => by
          refine disjoint_left.2 ?_
          rintro _ ⟨t, rfl⟩ h
          have h' := hφa h
          rw [comp_apply, φ.apply_symm_apply] at h'
          exact disjoint_left.1 (hκd a i hi) ⟨t, rfl⟩ (h' ▸ h)) ψ hψ'
        (hψ ▸ mem_image_of_mem _ hleft')
      refine ⟨ψ.trans φ, fun o => (hφo o).comp (hψo o) (φ.contMDiff.mdifferentiable (by simp))
        (ψ.contMDiff.mdifferentiable (by simp)), fun x hx => ?_, fun c hc => ?_, h1, h2,
        hφJ.trans h3⟩
      · by_cases hψx : ψ x = x
        · obtain ⟨c, hc, h⟩ := hφ x fun h => hx ((congrArg φ hψx).trans h)
          exact ⟨c, Finset.mem_insert_of_mem hc, h⟩
        · exact ⟨a, Finset.mem_insert_self a s, hψ' x hψx⟩
      · show φ (ψ (P.z c)) ∈ _
        rcases Finset.mem_insert.1 hc with rfl | hc
        · rw [hψ, hφa (hbN (mem_image_of_mem _ hleft))]
          exact mem_image_of_mem _ hleft'
        · rw [hψfix _ fun h => ha (hnum (hbN h) (hzN c) ▸ hc)]
          exact hφz c hc
  obtain ⟨φ, hφo, hφ, hφz, hφs, -, hφJ⟩ := main Finset.univ
  refine ⟨φ, fun x _ => ?_, fun x hx => ?_, fun c => hφz c (Finset.mem_univ c), hE ▸ hφJ,
    fun i => ?_⟩
  · obtain ⟨o, ho⟩ := Diag.exists_complexPositive_orientation P.D.Surface
    exact Surgery.det_mfderiv_pos_of_preserves ho ho (hφo o x)
  · obtain ⟨c, -, hc⟩ := hφ x hx
    exact ⟨c, hc⟩
  have hfix : ∀ {x}, φ x = x → φ.symm x = x := fun {x} hx => by
    conv_lhs => rw [← hx]
    exact φ.symm_apply_apply x
  by_cases hi : ∀ c, i ≠ κ c
  · refine Or.inl (funext fun t => ?_)
    show f (φ.symm (q i t)) = E.lower i t
    rw [hfix, hfq]
    by_contra hne
    obtain ⟨c, -, hc⟩ := hφ _ hne
    exact disjoint_left.1 (hκd c i (hi c)) ⟨t, rfl⟩ (hbN hc)
  push Not at hi
  obtain ⟨c, rfl⟩ := hi
  refine Or.inr ?_
  -- one turn across the annulus along the parallel
  set Q : Set (ℝ × ℝ) := univ ×ˢ Ioo (ε / 2) ε with hQ
  have hQc : Q ⊆ cross ε := fun p hp => mem_cross_of_snd hε hε'
    (abs_lt.2 ⟨by linarith [hp.2.1], hp.2.2⟩)
  have hsnd : ∀ {p p' : ℝ × ℝ}, p ∈ Q → p' ∈ cross ε → |p'.2| ≤ π → G c p = G c p' →
      p.2 = p'.2 := by
    intro p p' hp hp' h' h
    obtain ⟨h1, h2⟩ := abs_le.1 h'
    exact eq_of_circleExp_eq (((hG c).eq_iff _ (hQc hp) _ hp').1 h).2
      (abs_lt.2 ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩)
  have hQs : ∀ {p}, p ∈ Q → G c p ∈ f.source := fun {p} hp => by
    by_contra h
    rcases hfeet c _ ⟨p, hQc hp, rfl⟩ h with h | h
    · have := hsnd hp hwc (by simpa using Real.pi_pos.le) (h.trans (hG c).w_eq)
      simp only at this
      linarith [hp.2.1]
    · have := hsnd hp hzc (by simpa using Real.pi_pos.le) (h.trans (hG c).z_eq)
      simp only at this
      linarith [hp.2.1]
  obtain ⟨u, T, hT, hT0, hT1, huQ, hu1⟩ := exists_turn (H := f ∘ G c) (a := ε / 2) (b := ε)
    (by linarith)
    (f.continuousOn.comp ((hG c).contMDiffOn.continuousOn.mono hQc) fun p hp => hQs hp)
    (fun O hO hOo => by
      rw [image_comp]
      exact f.isOpen_image_of_subset_source ((hG c).isOpen_image hOo (hO.trans hQc))
        (image_subset_iff.2 fun p hp => hQs (hO hp)))
    (fun t ht s => congrArg f (((hG c).eq_iff _ (hQc ⟨trivial, ht⟩) _ (hQc ⟨trivial, ht⟩)).2
      ⟨Circle.periodic_exp s, rfl⟩))
    (fun p hp p' hp' h => hsnd hp (hQc hp')
      (abs_le.2 ⟨by linarith [hp'.2.1], by linarith [hp'.2.2]⟩) (f.injOn (hQs hp) (hQs hp') h))
  have hone : ∀ {x}, x ∈ f.source → (∃ c', x ∈ G c' '' pushBox ε) → u (f x) = 1 := by
    rintro x hx ⟨c', hc'⟩
    refine hu1 _ ?_
    rintro ⟨p, hp, e⟩
    have h := f.injOn (hQs hp) hx e
    obtain rfl : c = c' := hnum ⟨p, hQc hp, h⟩ (hbN hc')
    obtain ⟨p', hp', rfl⟩ := hc'
    have := hsnd hp (pushBox_subset_cross hε hε' hp')
      (abs_le.2 ⟨by linarith [hp'.2.1], by linarith [hp'.2.2]⟩) h
    linarith [hp.2.1, hp'.2.2]
  have h0s : ∀ t, ∃ v, q (κ c) v = G c (0, t) := fun t => (hκr c).symm.subset ⟨t, rfl⟩
  have h0c : ∀ t, ((0, t) : ℝ × ℝ) ∈ cross ε := fun t =>
    mem_cross_of_fst hε hε' (by simpa using hε)
  have h0f : ∀ t, G c (0, t) ∈ f.source := fun t => by
    obtain ⟨v, hv⟩ := h0s t
    exact hv ▸ hqs _ v
  have habs : |(0 : ℝ)| < ε := by simpa using hε
  have hper := (hG c).periodic_meridian hε hε' habs
  refine ⟨u, fun j t => ?_, fun j => ⟨fun h => ?_, ?_⟩⟩
  · show u (f (φ.symm (q j t))) = u (E.lower j t)
    rw [← hfq j t]
    by_cases h : φ (q j t) = q j t
    · rw [hfix h]
    · have h' : φ (φ.symm (q j t)) ≠ φ.symm (q j t) := fun h' =>
        h ((congrArg φ ((φ.apply_symm_apply (q j t)).symm.trans h')).trans (φ.apply_symm_apply _))
      obtain ⟨c₁, -, hc₁⟩ := hφ _ h
      obtain ⟨c₂, -, hc₂⟩ := hφ _ h'
      rw [hone (hqs j t) ⟨c₁, hc₁⟩, hone (hφs j t) ⟨c₂, hc₂⟩]
  · by_contra hj
    refine h ((congrArg Circle.degree (ContinuousMap.ext fun t => ?_)).trans
      (Circle.degree_const 1))
    show u (E.lower j t) = 1
    refine hu1 _ ?_
    rintro ⟨p, hp, e⟩
    have h := f.injOn (hQs hp) (hqs j t) (e.trans (hfq j t).symm)
    exact disjoint_left.1 (hκd c j hj) ⟨t, rfl⟩ ⟨p, hQc hp, h⟩
  · rintro rfl
    refine degree_ne_zero_of_turn (E.lower_isSmoothEmbedding _).isEmbedding
      (m := fun z => f (Manifold.circleDescent (fun t => G c (0, t)) z))
      (f.continuousOn.comp_continuous
        ((hG c).isSmoothEmbedding_meridian hε hε' habs).isEmbedding.continuous fun z => h0f _)
      ?_ hT ?_ fun t ht => ?_
    · rintro _ ⟨z, rfl⟩
      obtain ⟨v, hv⟩ := h0s (Complex.arg z)
      exact ⟨v, (hfq _ v).symm.trans (congrArg f hv)⟩
    · rw [hT1 π (by linarith), hT0 (-π) (by linarith), zero_add]
    · rw [Manifold.circleDescent_exp hper]
      by_cases h : t ∈ Ioo (ε / 2) ε
      · exact huQ (0, t) ⟨trivial, h⟩
      · have hout : f (G c (0, t)) ∉ (f ∘ G c) '' Q := fun ⟨p, hp, e⟩ => by
          have e' : p.2 = t := hsnd hp (h0c t) (abs_le.2 ht) (f.injOn (hQs hp) (h0f t) e)
          exact h (e' ▸ hp.2)
        rw [hu1 _ hout]
        rcases le_or_gt t (ε / 2) with h1 | h1
        · rw [hT0 t h1, Circle.exp_zero]
        · rw [hT1 t (not_lt.1 fun h2 => h ⟨h1, h2⟩), Circle.exp_two_pi]

end FurtherNotions.KnotFloer
