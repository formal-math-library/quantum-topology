/-
The lower circles of the surgery triangle.
-/
import Canon.Lemmas.FloerAnalysis.SURG.TriangleFingers
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.FillingDiagram

/-!
# Lower circles with fingers

The lower circles of all fillings can be given fingers towards a basepoint and be moved, fixing
the basepoint and the tips, until they miss given points and cross given circles transversally.

## Main results

* `FloerAnalysis.Surgery.SurfaceCollar.exists_fingers_of_lowerCircles`: given circles, fixing a
  closed set.
* `FloerAnalysis.Surgery.SurfaceCollar.exists_lowerCircles_fingers`: fixing the basepoint.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis.Diag
open HeegaardFloer (velocity)

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery
open FurtherProofs.RationalSurgery

/-- An isotopy of homeomorphisms of an embedded surface carries circles that bound singular discs
to such circles. -/
theorem boundsSingularDisc_isotopy {S M : Type*} [TopologicalSpace S] [TopologicalSpace M]
    {ι : S → M} (hι : Topology.IsEmbedding ι) {H : Set M} (hH : ∀ x, ι x ∈ H)
    {e : unitInterval → S ≃ₜ S} (he : Continuous fun p : unitInterval × S => e p.1 p.2)
    (he0 : ∀ x, e 0 x = x) {c : Circle → S} (hc : Topology.IsEmbedding c)
    (hd : Bridge.BoundsSingularDisc H (ι '' range c)) :
    Bridge.BoundsSingularDisc H (ι '' (e 1 '' range c)) := by
  have h := Bridge.BoundsSingularDisc.of_homotopy hι hH
    (Φ := fun r x => e (Set.projIcc 0 1 zero_le_one r) x)
    (he.comp (((continuous_projIcc (h := zero_le_one' ℝ)).comp continuous_fst).prodMk
      continuous_snd))
    (fun x => by rw [projIcc_left, show e ⟨0, _⟩ = e 0 from rfl, he0])
    (by simp only [projIcc_right]; exact (e 1).isEmbedding) hc rfl hd
  simp only [projIcc_right] at h
  exact h

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {t : ℕ} {T : Knot.Tube K}
  {φ : Fin t → E3 → Y} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S]

/-- **Fingers of given lower circles.**  Disjoint circles that do not separate and bound singular
discs of the exterior are moved by an isotopy that fixes a closed set `Z` off them, which has the
basepoint on its frontier and does not separate their complement, to such circles that also miss
given points, cross given circles transversally and have fingers from the basepoint. -/
theorem SurfaceCollar.exists_fingers_of_lowerCircles (h : SurfaceCollar oY T φ oX C)
    (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X) {c₀ : Fin (t + 1) → Circle → S}
    (hc₀ : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c₀ k))
    (hd₀ : Pairwise fun k k' => Disjoint (range (c₀ k)) (range (c₀ k')))
    (hcon₀ : IsConnected (⋃ k, range (c₀ k))ᶜ)
    (hD₀ : ∀ k, Bridge.BoundsSingularDisc (tunnelExterior T φ) ((level C ∘ Φ) '' range (c₀ k)))
    {base : S} {Z : Set S} (hZ : IsClosed Z) (hbZ : base ∈ Z) (hbc : base ∈ closure Zᶜ)
    (hZc : Disjoint Z (circleSet c₀)) (hcZ : IsPreconnected ((circleSet c₀)ᶜ \ Z))
    {U : Set S} (hU : IsOpen U) (hbU : base ∈ U) {κ : Type*} [Finite κ] {b : κ → Circle → S}
    (hb : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b j)) {P : Set S} (hP : P.Finite) :
    ∃ α : Fin (t + 1) → Circle → S, (∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (α k)) ∧
      (Pairwise fun k k' => Disjoint (range (α k)) (range (α k'))) ∧
      IsConnected (⋃ k, range (α k))ᶜ ∧
      (∀ k, Bridge.BoundsSingularDisc (tunnelExterior T φ) ((level C ∘ Φ) '' range (α k))) ∧
      (∀ k, Disjoint (range (α k)) Z) ∧ (∀ k, Disjoint (range (α k)) P) ∧
      (∀ k j u v, α k u = b j v → (conj (velocity (α k) u) * velocity (b j) v).im ≠ 0) ∧
      ∃ T' : Set S, T'.Finite ∧ T' ⊆ U ∧ HasFingers α base U T' := by
  have : CompactSpace S := Φ.symm.toHomeomorph.compactSpace
  have : T2Space S := Φ.symm.toHomeomorph.t2Space
  have hι : Topology.IsEmbedding (level C ∘ Φ) :=
    (((contMDiff_level h.isLocalDiffeomorph).continuous.comp Φ.continuous).isClosedEmbedding
      fun x y e => Φ.injective (congrArg Prod.fst (h.injective e))).isEmbedding
  have hιH : ∀ x, (level C ∘ Φ) x ∈ tunnelExterior T φ := fun x =>
    (h.mem_exterior_iff _ 0).2 le_rfl
  -- fingers
  obtain ⟨A, T', hT', hT'U, -, hfing⟩ :=
    exists_hasFingers_of_isClosed hc₀ hd₀ hcon₀.isPreconnected hZ hbZ hbc hZc hcZ hU hbU
  set e₁ : unitInterval → S ≃ₜ S := fun τ => (A.map (τ : ℝ)).toHomeomorph with he₁
  have he₁c : Continuous fun p : unitInterval × S => e₁ p.1 p.2 :=
    A.contMDiff_map.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  set c₁ : Fin (t + 1) → Circle → S := fun k u => A.map 1 (c₀ k u) with hc₁d
  have hr₁ : ∀ k, range (c₁ k) = e₁ 1 '' range (c₀ k) := fun k => range_comp (A.map 1) (c₀ k)
  have hc₁ : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c₁ k) := fun k => by
    obtain ⟨h1, h2, h3⟩ := (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).1 (hc₀ k)
    refine (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
      ⟨(A.map 1).contMDiff.comp h1, (A.map 1).injective.comp h2, fun x => ?_⟩
    rw [show c₁ k = A.map 1 ∘ c₀ k from rfl, mfderiv_comp x
      ((A.map 1).contMDiff.mdifferentiable (by simp) _) (h1.mdifferentiable (by simp) _)]
    refine Injective.comp (g := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (A.map 1) (c₀ k x)) ?_ (h3 x)
    rw [← (A.map 1).mfderivToContinuousLinearEquiv_coe (by simp)]
    exact ((A.map 1).mfderivToContinuousLinearEquiv (by simp) (c₀ k x)).injective
  obtain ⟨G, hG, hpath⟩ := hfing
  -- the tips are off the circles
  set T₁ : Set S := T' \ circleSet c₁ with hT₁d
  have hT₁ : HasFingers c₁ base U T₁ := ⟨G, hG, fun i s hs => by
    obtain ⟨y, hy, hyU, hyG, hrest⟩ := hpath i s hs
    refine ⟨y, ⟨hy, fun hm => hyG ?_⟩, hyU, hyG, hrest⟩
    show y ∈ ⋃ i, G.curve i
    rw [iUnion_congr hG]
    exact hm⟩
  have hKc : ∀ k, Disjoint (range (c₁ k)) (Z ∪ T₁) := fun k => by
    rw [Set.disjoint_left]
    rintro x hx (hxZ | hxT)
    · obtain ⟨u, hu⟩ := hx
      refine disjoint_left.1 hZc hxZ (mem_iUnion.2 ⟨k, u, (A.map 1).injective ?_⟩)
      exact hu.trans (A.map_eq_self 1 x hxZ).symm
    · exact hxT.2 (mem_iUnion.2 ⟨k, hx⟩)
  -- general position
  have : Finite P := hP.to_subtype
  obtain ⟨c, e, hc, hcd, hcK, -, htr, he, he0, hefix, he1⟩ := MOV.exists_transverse_translate hc₁
    (fun k k' hne => by
      show Disjoint (range (c₁ k)) (range (c₁ k'))
      rw [hr₁, hr₁]
      exact (disjoint_image_iff (e₁ 1).injective).2 (hd₀ hne))
    (K := Z ∪ T₁) (hZ.union (hT'.subset sdiff_subset).isClosed) hKc
    (b := Sum.elim b fun p : P => fun _ => (p : S))
    (fun x => by rcases x with j | p; exacts [(hb j).contMDiff, contMDiff_const])
  refine ⟨c, hc, hcd, ?_, fun k => ?_, fun k => (hcK k).mono_right subset_union_left,
    fun k => ?_, fun k j u v e' => htr k (Sum.inl j) u v e', T₁, hT'.subset sdiff_subset,
    sdiff_subset.trans hT'U, hT₁.move he he0
      (fun τ x hx => hefix τ x (hx.elim (fun e => Or.inl (e ▸ hbZ)) Or.inr))
      fun k => (he1 k).symm⟩
  · rw [show (⋃ k, range (c k))ᶜ = ((e₁ 1).trans (e 1)) '' (⋃ k, range (c₀ k))ᶜ by
      rw [image_compl_eq (Homeomorph.bijective _), image_iUnion]
      simp only [← he1, hr₁, image_image]
      rfl]
    exact hcon₀.image _ (Homeomorph.continuous _).continuousOn
  · rw [← he1 k]
    refine boundsSingularDisc_isotopy hι hιH he he0 (hc₁ k).isEmbedding ?_
    rw [hr₁ k]
    exact boundsSingularDisc_isotopy hι hιH he₁c (fun x => A.map_zero x) (hc₀ k).isEmbedding
      (hD₀ k)
  · rw [Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ hp
    refine htr k (Sum.inr ⟨_, hp⟩) u 1 rfl ?_
    simp [velocity_const]

/-- **Lower circles with fingers.**  Disjoint circles that do not separate, bound singular discs
of the exterior, miss the basepoint and given points, cross given circles transversally and have
fingers from the basepoint inside a given neighbourhood of it. -/
theorem SurfaceCollar.exists_lowerCircles_fingers (h : SurfaceCollar oY T φ oX C)
    (hφ : IsTunnelCharts T.closedTube φ)
    (hH : IsSmoothHandlebody (t + 1) (tunnelExterior T φ)) (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X) {base : S}
    {U : Set S} (hU : IsOpen U) (hbU : base ∈ U) {κ : Type*} [Finite κ] {b : κ → Circle → S}
    (hb : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b j)) {P : Set S} (hP : P.Finite) :
    ∃ α : Fin (t + 1) → Circle → S, (∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (α k)) ∧
      (Pairwise fun k k' => Disjoint (range (α k)) (range (α k'))) ∧
      IsConnected (⋃ k, range (α k))ᶜ ∧
      (∀ k, Bridge.BoundsSingularDisc (tunnelExterior T φ) ((level C ∘ Φ) '' range (α k))) ∧
      (∀ k, base ∉ range (α k)) ∧ (∀ k, Disjoint (range (α k)) P) ∧
      (∀ k j u v, α k u = b j v → (conj (velocity (α k) u) * velocity (b j) v).im ≠ 0) ∧
      ∃ T' : Set S, T'.Finite ∧ T' ⊆ U ∧ HasFingers α base U T' := by
  have : CompactSpace S := Φ.symm.toHomeomorph.compactSpace
  have : T2Space S := Φ.symm.toHomeomorph.t2Space
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  -- meridians off the basepoint
  obtain ⟨a, ha, had, hac, haD, haP, -, -⟩ := h.exists_lowerCircles hφ hH Φ
    (b := fun e : Empty => e.elim) (fun e => e.elim) (P := {Φ base}) (finite_singleton _)
  set c₀ : Fin (t + 1) → Circle → S := fun k => Φ.symm ∘ a k with hc₀d
  have hc₀ : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c₀ k) := fun k =>
    isSmoothEmbedding_diffeomorph_comp Φ.symm (ha k)
  have hd₀ : Pairwise fun k k' => Disjoint (range (c₀ k)) (range (c₀ k')) := fun k k' hne => by
    simpa only [hc₀d, range_comp] using
      (disjoint_image_iff (f := ⇑Φ.symm) Φ.symm.injective).2 (had hne)
  have hcon₀ : IsConnected (⋃ k, range (c₀ k))ᶜ := by
    rw [show (⋃ k, range (c₀ k))ᶜ = Φ.symm '' (⋃ k, range (a k))ᶜ by
      rw [image_compl_eq (f := ⇑Φ.symm) Φ.symm.bijective, image_iUnion]
      simp only [hc₀d, range_comp]]
    exact hac.image _ Φ.symm.continuous.continuousOn
  have hD₀ : ∀ k, Bridge.BoundsSingularDisc (tunnelExterior T φ)
      ((level C ∘ Φ) '' range (c₀ k)) := fun k => by
    rw [show (level C ∘ Φ) '' range (c₀ k) = level C '' range (a k) by
      simp only [← range_comp, hc₀d, comp_def, Φ.apply_symm_apply]]
    exact haD k
  have hb₀ : base ∉ circleSet c₀ := fun hm => by
    obtain ⟨k, u, hu⟩ := mem_iUnion.1 hm
    refine disjoint_left.1 (haP k) (mem_range_self u) ?_
    rw [mem_singleton_iff, ← hu, hc₀d]
    exact (Φ.apply_symm_apply _).symm
  obtain ⟨α, hα, hαd, hαc, hαD, hαZ, hαP, hαt, hfing⟩ :=
    h.exists_fingers_of_lowerCircles Φ hc₀ hd₀ hcon₀ hD₀ (Z := {base}) isClosed_singleton rfl
      (Isotopy.dense_compl_of_finite 𝓘(ℝ, ℂ) (finite_singleton base) base)
      (disjoint_singleton_left.2 hb₀)
      (Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ))
        (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat)
        (isClosed_iUnion_of_finite fun k =>
          (isCompact_range (hc₀ k).isEmbedding.continuous).isClosed).isOpen_compl
        hcon₀.isPreconnected (fun _ _ => BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℂ)))
        (finite_singleton base))
      hU hbU hb hP
  exact ⟨α, hα, hαd, hαc, hαD, fun k => disjoint_singleton_right.1 (hαZ k), hαP, hαt, hfing⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

end
