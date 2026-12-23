/-
Periodic domains of diagrams of knots with several pairs of basepoints.
-/
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerAnalysis.Diag.AdmissiblePullback
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Diag.Proofs.PeriodicHomology

/-!
# Periodic domains of diagrams of knots with several pairs of basepoints

On a manifold whose maps to the circle have logarithms, such as a rational homology sphere, a
periodic domain is, up to a factor, the difference `a - c` of a function `a` that is constant on
the components of the surface off the lower circles and a function `c` constant on those off the
upper circles.  As every component holds one point of each kind of basepoint, the sum of the
domain over the points `z` is the sum over the points `w`; and as the knot runs through all the
basepoints along arcs of the two kinds of components, a domain that vanishes at all of them is
zero.

## Main results

* `FloerAnalysis.Diag.sum_eq_zero_of_forall_isNull`: the sum over the points `z` vanishes.
* `FloerAnalysis.Diag.eq_zero_of_isKnotDiagram`: only zero vanishes at all basepoints.
* `FloerAnalysis.Diag.isNull_sphere_three`: the three-sphere is such a manifold.
* `FloerAnalysis.Diag.sum_eq_zero_of_isKnotDiagramOf`,
  `FloerAnalysis.Diag.eq_zero_of_isKnotDiagramOf`: the same on the surface of a pointed diagram.
-/

open Set Function Topology Metric
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Diag

open _root_.FloerAnalysis _root_.FloerAnalysis.Diag
open _root_.Bruschlinsky FurtherProofs.RationalSurgery.Bruschlinsky

variable {M : Type*} [TopologicalSpace M]

/-- A real logarithm off `A` on the surface differs from one on the whole manifold by a number
that is constant on preconnected parts of the surface off `A`. -/
theorem exists_sub_const_on_preconnected {S A : Set M} (Θ : C(M, Circle)) {F : ↥S → ℝ}
    (hF : ContinuousOn F {x | (x : M) ∉ A})
    (hΘF : ∀ x : ↥S, (x : M) ∉ A → Θ x = Circle.exp (F x)) {L : C(M, ℝ)}
    (hL : ∀ x, Θ x = Circle.exp (L x)) :
    ∃ a : M → ℝ, (∀ x : ↥S, a x = F x - L x) ∧
      ∀ T : Set M, IsPreconnected T → T ⊆ S \ A → ∀ x ∈ T, ∀ y ∈ T, a x = a y := by
  classical
  refine ⟨fun y => if hy : y ∈ S then F ⟨y, hy⟩ - L y else 0, fun x => dif_pos x.2,
    fun T hT hTS x hx y hy => ?_⟩
  have hT' : IsPreconnected (Subtype.val ⁻¹' T : Set ↥S) := by
    refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    rwa [image_preimage_eq_of_subset (fun z hz => Subtype.range_coe.symm ▸ (hTS hz).1)]
  obtain ⟨r, -, hr⟩ := exists_sub_eq_of_isPreconnected hT' (F := F) (G := fun z : ↥S => L z)
    (hF.mono fun z hz => (hTS hz).2) (by fun_prop) fun z hz => by
      rw [← hΘF z (hTS hz).2, ← hL]
  simp only [dif_pos (hTS hx).1, dif_pos (hTS hy).1]
  rw [hr ⟨x, (hTS hx).1⟩ hx, hr ⟨y, (hTS hy).1⟩ hy]

/-- If all maps to the circle have logarithms, a periodic domain of a pointed diagram is, up to a
factor, the difference of a function constant on preconnected parts of the surface off the lower
circles and one off the upper circles. -/
theorem exists_potentials [T2Space M] (hM : ∀ u : C(M, Circle), IsNull u) {g k : ℕ}
    {H₁ H₂ : Set M} {α β : Fin (g + k - 1) → Circle → M} {w : Fin k → M}
    (h : Manifold3.IsPointedHeegaardDiagram g k H₁ H₂ α β w) {b : Set M} {φ : M → ℤ}
    (hφ : Manifold3.IsPeriodicDomain (H₁ ∩ H₂) (Manifold3.circleSet α) (Manifold3.circleSet β)
      b φ) :
    ∃ (r : ℝ) (a c : M → ℝ), r ≠ 0 ∧
      (∀ T : Set M, IsPreconnected T → T ⊆ (H₁ ∩ H₂) \ Manifold3.circleSet α →
        ∀ x ∈ T, ∀ y ∈ T, a x = a y) ∧
      (∀ T : Set M, IsPreconnected T → T ⊆ (H₁ ∩ H₂) \ Manifold3.circleSet β →
        ∀ x ∈ T, ∀ y ∈ T, c x = c y) ∧
      ∀ y ∈ (H₁ ∩ H₂) \ (Manifold3.circleSet α ∪ Manifold3.circleSet β),
        r * φ y = a y - c y := by
  obtain ⟨N, Θ, F, G, hN, hF, hG, hΘF, hΘG, hFG⟩ := exists_circleMap_manifold h hφ
  obtain ⟨L, hL⟩ := hM Θ
  obtain ⟨a, ha, ha'⟩ := exists_sub_const_on_preconnected Θ (F := fun x => 2 * π * (N * F x))
    (by fun_prop) hΘF hL
  obtain ⟨c, hc, hc'⟩ := exists_sub_const_on_preconnected Θ (F := fun x => 2 * π * (N * G x))
    (by fun_prop) hΘG hL
  refine ⟨2 * π * N, a, c, by simp [Real.pi_ne_zero, hN], ha', hc', fun y hy => ?_⟩
  rw [ha ⟨y, hy.1⟩, hc ⟨y, hy.1⟩, ← hFG ⟨y, hy.1⟩ hy.2]
  ring

/-- If all maps to the circle have logarithms and the circles form a pointed diagram with either
of two families of basepoints, the sum over one family of a periodic domain that vanishes on the
other vanishes. -/
theorem sum_eq_zero_of_forall_isNull [T2Space M] (hM : ∀ u : C(M, Circle), IsNull u) {g k : ℕ}
    {H₁ H₂ : Set M} {α β : Fin (g + k - 1) → Circle → M} {w z : Fin k → M}
    (h : Manifold3.IsPointedHeegaardDiagram g k H₁ H₂ α β w)
    (h' : Manifold3.IsPointedHeegaardDiagram g k H₁ H₂ α β z) {b : Set M} (hb : range w ⊆ b)
    {φ : M → ℤ} (hφ : Manifold3.IsPeriodicDomain (H₁ ∩ H₂) (Manifold3.circleSet α)
      (Manifold3.circleSet β) b φ) :
    ∑ i, φ (z i) = 0 := by
  obtain ⟨r, a, c, hr, ha, hc, hac⟩ := exists_potentials hM h hφ
  -- both families have one point in each component, so any constant function has equal sums
  have key : ∀ (C : Set M) (f : M → ℝ),
      (∀ T : Set M, IsPreconnected T → T ⊆ (H₁ ∩ H₂) \ C → ∀ x ∈ T, ∀ y ∈ T, f x = f y) →
      (∀ i, w i ∈ (H₁ ∩ H₂) \ C) → (∀ i, z i ∈ (H₁ ∩ H₂) \ C) →
      (∀ x ∈ (H₁ ∩ H₂) \ C, ∃! i, w i ∈ connectedComponentIn ((H₁ ∩ H₂) \ C) x) →
      (∀ x ∈ (H₁ ∩ H₂) \ C, ∃! i, z i ∈ connectedComponentIn ((H₁ ∩ H₂) \ C) x) →
      ∑ i, f (z i) = ∑ i, f (w i) := by
    intro C f hf hwC hzC hw hz
    choose π' hπ' using fun i => (hw _ (hzC i)).exists
    have hinj : Injective π' := fun i i' hii => by
      refine (hz _ (hwC (π' i))).unique ?_ ?_
      · rw [← connectedComponentIn_eq (hπ' i)]
        exact mem_connectedComponentIn (hzC i)
      · rw [hii, ← connectedComponentIn_eq (hπ' i')]
        exact mem_connectedComponentIn (hzC i')
    exact Fintype.sum_bijective π' (Finite.injective_iff_bijective.1 hinj) _ _ fun i =>
      hf _ isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) _
        (mem_connectedComponentIn (hzC i)) _ (hπ' i)
  have hA := key _ a ha (fun i => ⟨(h.basepoint_mem i).1, fun hi =>
    (h.basepoint_mem i).2 (.inl hi)⟩)
    (fun i => ⟨(h'.basepoint_mem i).1, fun hi => (h'.basepoint_mem i).2 (.inl hi)⟩)
    h.lower_component h'.lower_component
  have hB := key _ c hc (fun i => ⟨(h.basepoint_mem i).1, fun hi =>
    (h.basepoint_mem i).2 (.inr hi)⟩)
    (fun i => ⟨(h'.basepoint_mem i).1, fun hi => (h'.basepoint_mem i).2 (.inr hi)⟩)
    h.upper_component h'.upper_component
  have hsum : r * ((∑ i, φ (z i) : ℤ) : ℝ) = r * ((∑ i, φ (w i) : ℤ) : ℝ) := by
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_congr rfl fun i _ => hac _ (h'.basepoint_mem i),
      Finset.sum_congr rfl fun i _ => hac _ (h.basepoint_mem i), Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, hA, hB]
  rw [Int.cast_inj.1 (mul_left_cancel₀ hr hsum)]
  exact Finset.sum_eq_zero fun i _ => hφ.2.1 _ (hb (mem_range_self i))

/-- The surface points of a disc of a knot diagram see one value of a function that is constant
on preconnected parts of the surface off the circles. -/
theorem eq_at_arc_end {S A P P' : Set M} {D : closedBall (0 : ℂ) 1 → M} (hD : Continuous D)
    (hS : ∀ x, x ∈ S ↔ x ∈ P ∧ x ∈ P') (hr : range D ⊆ P \ A)
    (hP' : ∀ x : closedBall (0 : ℂ) 1, D x ∈ P' ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im) {a : M → ℝ}
    (ha : ∀ T : Set M, IsPreconnected T → T ⊆ S \ A → ∀ x ∈ T, ∀ y ∈ T, a x = a y)
    {p : M} (hp : p ∈ range D) (hpS : p ∈ S) :
    a p = a (D ⟨1, by simp⟩) := by
  obtain ⟨x, rfl⟩ := hp
  refine ha _ ((isPreconnected_halfCircle (σ := 1) (Or.inl rfl)).image D hD.continuousOn) ?_ _
    (mem_image_of_mem D ?_) _ (mem_image_of_mem D ?_)
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨(hS _).2 ⟨(hr (mem_range_self y)).1, (hP' y).2 ⟨hy.1, one_mul (y : ℂ).im ▸ hy.2⟩⟩,
      (hr (mem_range_self y)).2⟩
  · obtain ⟨h1, h2⟩ := (hP' x).1 ((hS _).1 hpS).2
    exact ⟨h1, by rwa [one_mul]⟩
  · exact ⟨by simp, by simp⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]

/-- In a diagram of a knot, on a manifold whose maps to the circle have logarithms, only the zero
periodic domain vanishes at all basepoints of both kinds. -/
theorem eq_zero_of_isKnotDiagram [T2Space M] (hM : ∀ u : C(M, Circle), IsNull u) {g k : ℕ}
    {H₁ H₂ : Set M} {α β : Fin (g + k - 1) → Circle → M} {w z : Fin k → M}
    {K : Knot.Link I M 1} (h : Manifold3.IsKnotDiagram g k H₁ H₂ α β w z K) {b : Set M}
    {φ : M → ℤ} (hφ : Manifold3.IsPeriodicDomain (H₁ ∩ H₂) (Manifold3.circleSet α)
      (Manifold3.circleSet β) b φ)
    (hw : ∀ i, φ (w i) = 0) (hz : ∀ i, φ (z i) = 0) :
    ∀ y ∈ (H₁ ∩ H₂) \ (Manifold3.circleSet α ∪ Manifold3.circleSet β), φ y = 0 := by
  obtain ⟨hp, hp'⟩ := h.isPointed
  obtain ⟨r, a, c, hr, ha, hc, hac⟩ := exists_potentials hM hp hφ
  obtain ⟨D, hD, hDd, hD', -, hDK⟩ := h.lower_arcs
  obtain ⟨D', hE, hEd, hE', -, hEK⟩ := h.upper_arcs
  have hpts : ∀ p ∈ range w ∪ range z, a p = c p ∧ p ∈ K.carrier ∧ p ∈ H₁ ∩ H₂ := by
    intro p hp₀
    have hK : p ∈ K.carrier ∩ (H₁ ∩ H₂) := h.carrier_inter.symm ▸ hp₀
    have hmem : p ∈ (H₁ ∩ H₂) \ (Manifold3.circleSet α ∪ Manifold3.circleSet β) ∧ φ p = 0 := by
      rcases hp₀ with ⟨i, rfl⟩ | ⟨i, rfl⟩
      exacts [⟨hp.basepoint_mem i, hw i⟩, ⟨hp'.basepoint_mem i, hz i⟩]
    refine ⟨sub_eq_zero.1 ?_, hK⟩
    rw [← hac p hmem.1, hmem.2, Int.cast_zero, mul_zero]
  let e₁ : closedBall (0 : ℂ) 1 := ⟨1, by simp⟩
  set κ := a (w ⟨0, hp.basepoint_pos⟩) with hκ
  -- the discs with the value of the first basepoint and the others
  let V : Set M := (⋃ i ∈ {i | a (D i e₁) = κ}, range (D i)) ∪
    ⋃ i ∈ {i | c (D' i e₁) = κ}, range (D' i)
  let V' : Set M := (⋃ i ∈ {i | a (D i e₁) ≠ κ}, range (D i)) ∪
    ⋃ i ∈ {i | c (D' i e₁) ≠ κ}, range (D' i)
  have hcl : ∀ {ι : Type} [Finite ι] {f : ι → closedBall (0 : ℂ) 1 → M} (s : Set ι),
      (∀ i, Continuous (f i)) → IsClosed (⋃ i ∈ s, range (f i)) := fun {ι} _ {f} s hf =>
    s.toFinite.isClosed_biUnion fun i _ => (isCompact_range (hf i)).isClosed
  have hVc : IsClosed V := (hcl _ fun i => (hD i).1.continuous).union
    (hcl _ fun i => (hE i).1.continuous)
  have hV'c : IsClosed V' := (hcl _ fun i => (hD i).1.continuous).union
    (hcl _ fun i => (hE i).1.continuous)
  have hcov : K.carrier ⊆ V ∪ V' := fun x hx => by
    rcases (hp.isHeegaardSplitting.union_eq_univ.symm ▸ mem_univ x : x ∈ H₁ ∪ H₂) with h₁ | h₂
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hDK ⟨hx, h₁⟩)
      exact (em (a (D i e₁) = κ)).imp (fun e => Or.inl (mem_iUnion₂.2 ⟨i, e, hi⟩))
        fun e => Or.inl (mem_iUnion₂.2 ⟨i, e, hi⟩)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hEK ⟨hx, h₂⟩)
      exact (em (c (D' i e₁) = κ)).imp (fun e => Or.inr (mem_iUnion₂.2 ⟨i, e, hi⟩))
        fun e => Or.inr (mem_iUnion₂.2 ⟨i, e, hi⟩)
  have hlo : ∀ i p, p ∈ range (D i) → p ∈ H₁ ∩ H₂ → a p = a (D i e₁) := fun i p hp hS =>
    eq_at_arc_end (hD i).1.continuous (fun _ => Iff.rfl) (hD i).2 (hD' i) ha hp hS
  have hup : ∀ i p, p ∈ range (D' i) → p ∈ H₁ ∩ H₂ → c p = c (D' i e₁) := fun i p hp hS =>
    eq_at_arc_end (hE i).1.continuous (fun _ => and_comm) (hE i).2 (hE' i) hc hp hS
  have hdisj : ¬(K.carrier ∩ (V ∩ V')).Nonempty := by
    rintro ⟨x, hxK, hxV, hxV'⟩
    have hmix : ∀ {i j}, x ∈ range (D i) → x ∈ range (D' j) → a (D i e₁) = c (D' j e₁) := by
      intro i j hi hj
      have hS : x ∈ H₁ ∩ H₂ := ⟨((hD i).2 hi).1, ((hE j).2 hj).1⟩
      rw [← hlo i x hi hS, ← hup j x hj hS]
      exact (hpts x (h.carrier_inter ▸ ⟨hxK, hS⟩)).1
    rcases hxV with hxV | hxV <;> rcases hxV' with hxV' | hxV' <;>
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hxV <;> obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hxV'
    · exact hj (by_contra fun hne => disjoint_left.1 (hDd fun e : i = j => hne (e ▸ hi)) hxi hxj)
    · exact hj ((hmix hxi hxj).symm.trans hi)
    · exact hj ((hmix hxj hxi).trans hi)
    · exact hj (by_contra fun hne => disjoint_left.1 (hEd fun e : i = j => hne (e ▸ hi)) hxi hxj)
  have hKconn : IsPreconnected K.carrier := by
    rw [Knot.Link.carrier, show (⋃ i, range (K i)) = range (K 0) from
      ext fun x => by simp [Fin.exists_fin_one]]
    exact isPreconnected_range (K.contMDiff 0).continuous
  have hsub : ∀ x ∈ K.carrier, x ∉ V' := by
    intro x hxK hxV'
    refine hdisj (isPreconnected_closed_iff.1 hKconn V V' hVc hV'c hcov ?_ ⟨x, hxK, hxV'⟩)
    obtain ⟨-, hwK, hwS⟩ := hpts _ (Or.inl (mem_range_self ⟨0, hp.basepoint_pos⟩))
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hDK ⟨hwK, hwS.1⟩)
    exact ⟨_, hwK, Or.inl (mem_iUnion₂.2 ⟨i, (hlo i _ hi hwS).symm, hi⟩)⟩
  have hval : ∀ p ∈ range w ∪ range z, a p = κ := fun p hp₀ => by
    obtain ⟨-, hpK, hpS⟩ := hpts p hp₀
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hDK ⟨hpK, hpS.1⟩)
    rw [hlo i p hi hpS]
    exact by_contra fun hne => hsub p hpK (Or.inl (mem_iUnion₂.2 ⟨i, hne, hi⟩))
  intro y hy
  have hyA : y ∈ (H₁ ∩ H₂) \ Manifold3.circleSet α := ⟨hy.1, fun h' => hy.2 (Or.inl h')⟩
  have hyB : y ∈ (H₁ ∩ H₂) \ Manifold3.circleSet β := ⟨hy.1, fun h' => hy.2 (Or.inr h')⟩
  obtain ⟨i, hi⟩ := (hp.lower_component y hyA).exists
  obtain ⟨j, hj⟩ := (hp.upper_component y hyB).exists
  have hya : a y = κ := (ha _ isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
    _ (mem_connectedComponentIn hyA) _ hi).trans (hval _ (Or.inl (mem_range_self i)))
  have hyc : c y = κ := (hc _ isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
    _ (mem_connectedComponentIn hyB) _ hj).trans
    ((hpts _ (Or.inl (mem_range_self j))).1.symm.trans (hval _ (Or.inl (mem_range_self j))))
  have h0 := hac y hy
  rw [hya, hyc, sub_self] at h0
  simpa [hr] using h0

/-- Every map of the three-sphere to the circle has a logarithm. -/
theorem isNull_sphere_three (u : C(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Circle)) :
    IsNull u := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  obtain ⟨x⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := inferInstance
  exact isNull_of_finite_abelianization x u

/-! ### Pointed diagrams -/

variable {D : PointedDiagram} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {z : Fin D.k → D.Surface} {K : Knot.Link (𝓡 3) Y 1}

/-- The image in the manifold of a periodic domain of a diagram of a knot. -/
private theorem exists_image_domain (h : D.IsKnotDiagramOf o z K) {b : Set D.Surface}
    {φ : D.Surface → ℤ} (hφ : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower)
      (Manifold3.circleSet D.upper) b φ) :
    ∃ (H₁ H₂ : Set Y) (α β : Fin (D.genus + D.k - 1) → Circle → Y) (ι : D.Surface → Y)
      (ψ : Y → ℤ), IsEmbedding ι ∧ (∀ x, ψ (ι x) = φ x) ∧
      (∀ x, x ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper →
        ι x ∈ (H₁ ∩ H₂) \ (Manifold3.circleSet α ∪ Manifold3.circleSet β)) ∧
      Manifold3.IsKnotDiagram D.genus D.k H₁ H₂ α β (ι ∘ D.w) (ι ∘ z) K ∧
      Manifold3.IsPeriodicDomain (H₁ ∩ H₂) (Manifold3.circleSet α) (Manifold3.circleSet β)
        (ι '' b) ψ := by
  obtain ⟨H₁, H₂, ι, hC, hK⟩ := h
  have hι := hC.complexStructure.isEmbedding
  have hcs : ∀ γ : Fin D.d → Circle → D.Surface,
      Manifold3.circleSet (fun i => ι ∘ γ (Fin.cast D.genus_add_k_sub_one i)) =
        ι '' Manifold3.circleSet γ := fun γ => by
    rw [← Manifold3.circleSet_comp]
    exact (finCongr D.genus_add_k_sub_one).surjective.iUnion_comp fun i => range (ι ∘ γ i)
  refine ⟨H₁, H₂, _, _, ι, extend ι φ 0, hι, hι.injective.extend_apply φ 0, fun x hx => ?_, hK, ?_⟩
  · rw [hcs, hcs, ← image_union, ← hC.complexStructure.range_eq]
    exact ⟨mem_range_self x, by rwa [hι.injective.mem_set_image]⟩
  · rw [hcs, hcs, ← hC.complexStructure.range_eq, ← image_univ]
    exact isPeriodicDomain_image hι
      (by rwa [show extend ι φ 0 ∘ ι = φ from funext (hι.injective.extend_apply φ 0)])

/-- In a pointed diagram of a knot in a manifold whose maps to the circle have logarithms the sum
over the points `z` of a periodic domain vanishes. -/
theorem sum_eq_zero_of_isKnotDiagramOf (hY : ∀ u : C(Y, Circle), IsNull u)
    (h : D.IsKnotDiagramOf o z K) {φ : D.Surface → ℤ}
    (hφ : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower)
      (Manifold3.circleSet D.upper) (range D.w) φ) :
    ∑ i, φ (z i) = 0 := by
  obtain ⟨_, _, _, _, ι, ψ, -, hψ, -, hK, hψ'⟩ := exists_image_domain h hφ
  rw [← Finset.sum_congr rfl fun i _ => hψ (z i)]
  exact sum_eq_zero_of_forall_isNull hY hK.isPointed.1 hK.isPointed.2 (range_comp ι D.w).subset hψ'

/-- In a pointed diagram of a knot in a manifold whose maps to the circle have logarithms only the
zero periodic domain vanishes at all basepoints of both kinds. -/
theorem eq_zero_of_isKnotDiagramOf (hY : ∀ u : C(Y, Circle), IsNull u)
    (h : D.IsKnotDiagramOf o z K) {φ : D.Surface → ℤ}
    (hφ : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower)
      (Manifold3.circleSet D.upper) (range D.w) φ)
    (hz : ∀ i, φ (z i) = 0) :
    ∀ y ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper, φ y = 0 := by
  obtain ⟨_, _, _, _, ι, ψ, -, hψ, hmem, hK, hψ'⟩ := exists_image_domain h hφ
  intro y hy
  rw [← hψ y]
  exact eq_zero_of_isKnotDiagram hY hK hψ' (fun i => (hψ _).trans (hφ.2.1 _ (mem_range_self i)))
    (fun i => (hψ _).trans (hz i)) _ (hmem y hy)

end FurtherProofs.RationalSurgery.FloerAnalysis.Diag

end
