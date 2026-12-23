/-
Excision for monopole Floer homology.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.CrossConstant
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Pairs
import Canon.Lemmas.FurtherProofs.MonopoleKnot.ChernValue
import Canon.Lemmas.FurtherProofs.MonopoleKnot.ExcisionAlgebra
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.ExactSuitable
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.Suitable
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.Wall
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.FlatConnection
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Laws
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Proofs.ChernValueExists
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Reduction.Groups
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Reduction.Proofs.CrossingHomology
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Reduction.SliceFamilies
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Reduction.TubeDatum

/-!
# Excision

Two closed three-manifolds are cut along a surface of genus at least two each and glued crosswise.
In the top degree of the surface the monopole Floer groups of the new manifold are those of the
tensor product of the complexes of the old ones.  The degrees for a second surface, which crosses
the cuts, add up.

## Main results

* `FurtherProofs.MonopoleKnot.exists_floerData_of_degree`: data exist for each frame.
* `FurtherProofs.MonopoleKnot.Values.excision`: the groups in the largest degrees for the second
  surface.
-/

open scoped Manifold ContDiff Polynomial TensorProduct DirectSum
open Set Manifold SeibergWitten MonopoleFloer
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot InstantonKnot.Join

/-- **Data exist** for each frame and each field with a first Chern class that is not torsion. -/
theorem exists_floerData_of_degree {K : FramedSlice} {o : Manifold.Orientation (𝓡 3) K.Slice}
    (ho : K.metric.IsOriented o) {θ : K.Slice → ℂ} (hθ : IsCircleMap θ)
    {v : (y : K.Slice) → TangentSpace (𝓡 3) y}
    (hv : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun y => (⟨y, v y⟩ : TangentBundle (𝓡 3) K.Slice))) (h0 : ∀ y, v y ≠ 0)
    (h : IsTuraevClass.degree o K.isLocalFrameOn θ v ≠ 0) : ∃ D : K.FloerData, D.field = v := by
  borelize K.Slice
  obtain ⟨ξ, hξ, hs⟩ := exists_exact_isSuitable ⟨hv, h0⟩ (zero_mem_restrictedPerturbations ⟨hv, h0⟩
    (not_hasFlatConnection K.isLocalFrameOn (FramedSlice.orientation_toBasisAt ho) hv h0
      hθ.contMDiff hθ.norm_eq_one h))
  obtain ⟨D, hD, -⟩ := exists_floerData_of_exact (FramedSlice.orientation_toBasisAt ho) hv h0
    hθ.contMDiff hθ.norm_eq_one h hξ (isNondegenerate_of_isSuitable ⟨hv, h0⟩ hξ (hs 0)).1
  exact ⟨D, hD⟩

variable {M : FramedSlice} {o : Manifold.Orientation (𝓡 3) M.Slice}

/-- Data of all spin-c structures with one value on a surface exist. -/
theorem exists_isSliceFamily (h : M.metric.IsOriented o) {η : M.Slice → ℂ} (hη : IsCircleMap η)
    {k : ℤ} (hk : k ≠ 0) :
    ∃ F : {s : Manifold.VectorFieldClass (𝓡 3) M.Slice // HasChernValue o s η k} → M.FloerData,
      IsSliceFamily o η (k / 2) F ∧
        ∀ s, ∃ hu, Manifold.VectorFieldClass.mk (F s).field hu = s.1 := by
  have ho := FramedSlice.orientation_toBasisAt h
  have h1 (s : {s : Manifold.VectorFieldClass (𝓡 3) M.Slice // HasChernValue o s η k}) :
      ∃ D : M.FloerData, ∃ hu, Manifold.VectorFieldClass.mk D.field hu = s.1 := by
    obtain ⟨u, hu, hus, hs⟩ := exists_contMDiff_mk_eq M.isLocalFrameOn s.1
    have h2 := hasChernValue_eq_degree s.2 M.isLocalFrameOn ho hu hs hus
    obtain ⟨D, rfl⟩ := exists_floerData_of_degree h hη hus hu.2.1 fun h3 => hk (by
      rw [h3, mul_zero] at h2
      exact_mod_cast h2)
    exact ⟨D, hu, hs⟩
  choose F hu hs using h1
  refine ⟨F, ⟨fun x y hxy => Subtype.ext ?_, fun x => ?_, fun w hw h0 h2 => ?_⟩,
    fun s => ⟨hu s, hs s⟩⟩
  · rw [← hs x, ← hs y]
    exact Quotient.sound hxy
  · rw [eq_div_iff two_ne_zero, mul_comm]
    exact (hasChernValue_eq_degree x.2 M.isLocalFrameOn ho (hu x) (hs x)
      (F x).contMDiff_field).symm
  · have hw' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) w :=
      ⟨hw.continuous, h0, fun x hx => by
        simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx⟩
    let x : {s : Manifold.VectorFieldClass (𝓡 3) M.Slice // HasChernValue o s η k} :=
      ⟨.mk w hw', M.frame, M.isLocalFrameOn, w, hw', ho, rfl, hw, hη.contMDiff, hη.norm_eq_one, by
        rw [h2]
        ring⟩
    exact ⟨x, Quotient.exact (hs x).symm⟩

variable {M₁ M₂ : FramedSlice} {o₁ : Manifold.Orientation (𝓡 3) M₁.Slice}
  {o₂ : Manifold.Orientation (𝓡 3) M₂.Slice}

/-- The homologies in one degree add up to the sum of the groups. -/
theorem Values.nonempty_directSum_addEquiv (V : Values) (hU : CutLaw) (h : M.metric.IsOriented o)
    {η θ : M.Slice → ℂ} {k : ℤ} (hk : k ≠ 0)
    {F : {s : Manifold.VectorFieldClass (𝓡 3) M.Slice // HasChernValue o s η k} → M.FloerData}
    (hF : ∀ s, ∃ hu, Manifold.VectorFieldClass.mk (F s).field hu = s.1)
    {p : {s : Manifold.VectorFieldClass (𝓡 3) M.Slice // HasChernValue o s η k} → ℤ}
    (hp : ∀ s, HasChernValue o s.1 θ (p s)) {a : ℤ} {B : ModuleCat.{0} ℤ}
    (hB : IsHomologySum o (structuresWith o η θ k a) B) :
    Nonempty ((⨁ s : {s // p s = a}, Homology (boundary fun _ : Fin 1 => F s)) ≃+ B) := by
  obtain ⟨A, hA, ⟨f⟩⟩ := hB
  let e : {s // p s = a} ≃ structuresWith o η θ k a :=
    ⟨fun s => ⟨s.1.1, s.1.2, (congrArg (HasChernValue o s.1.1 θ) s.2).mp (hp s.1)⟩,
      fun s => ⟨⟨s.1, s.2.1⟩, hasChernValue_unique (hp _) s.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  have h1 (s : {s // p s = a}) :
      Nonempty (Homology (boundary fun _ : Fin 1 => F s) ≃+ A (e s)) := by
    obtain ⟨hu, hs⟩ := hF s
    obtain ⟨g⟩ := V.nonempty_addEquiv hk (e s).2.1 (hA (e s))
      (hs ▸ (F s).toSliceDatum.isOver_refl (FramedSlice.orientation_toBasisAt h) hu) hU
    exact ⟨g.symm⟩
  exact ⟨(DFinsupp.mapRange.addEquiv fun s => (h1 s).some).trans
    ((DirectSum.equivCongrLeft (β := fun s => A (e s)) e).trans f.toAddEquiv)⟩

/-- Excision for framed slices. -/
private theorem excision_framed (V : Values) (hU : CutLaw) {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {g : ℕ}
    (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g)
    (h₁ : M₁.metric.IsOriented o₁) (h₂ : M₂.metric.IsOriented o₂) (h : M.metric.IsOriented o)
    {u₁ : S × ℝ → M₁.Slice} {u₂ : S × ℝ → M₂.Slice} {v₁ v₂ : S × ℝ → M.Slice}
    {Ψ : M₁.Slice ⊕ M₂.Slice ≃ M.Slice} (hΨ : IsCrossGluing o₁ o₂ o u₁ u₂ v₁ v₂ Ψ)
    {η₁ θ₁ : M₁.Slice → ℂ} {η₂ θ₂ : M₂.Slice → ℂ} {η θ : M.Slice → ℂ}
    (hu₁ : IsDual η₁ u₁) (hu₂ : IsDual η₂ u₂) (hv : IsDual η v₁)
    (hη₁ : IsCircleMap η₁) (hη₂ : IsCircleMap η₂) (hη : IsCircleMap η)
    (hθ₁ : IsCircleMap θ₁) (hθ₂ : IsCircleMap θ₂) (hθ : IsCircleMap θ)
    (hθl : ∀ y ∉ range fun p => u₁ (p, 0), θ (Ψ (.inl y)) = θ₁ y)
    (hθr : ∀ y ∉ range fun p => u₂ (p, 0), θ (Ψ (.inr y)) = θ₂ y) {a b : ℤ}
    (ha : ∀ a', a < a' → ∀ s ∈ structuresWith o₁ η₁ θ₁ (2 * g - 2) a', ∀ A : ModuleCat.{0} ℤ[X],
      IsCheckHomology o₁ s A → Subsingleton A)
    (hb : ∀ b', b < b' → ∀ s ∈ structuresWith o₂ η₂ θ₂ (2 * g - 2) b', ∀ A : ModuleCat.{0} ℤ[X],
      IsCheckHomology o₂ s A → Subsingleton A) {V₁ V₂ V' : ModuleCat.{0} ℤ}
    (hV₁ : IsHomologySum o₁ (structuresWith o₁ η₁ θ₁ (2 * g - 2) a) V₁)
    (hV₂ : IsHomologySum o₂ (structuresWith o₂ η₂ θ₂ (2 * g - 2) b) V₂)
    (hV : IsHomologySum o (structuresWith o η θ (2 * g - 2) (a + b)) V') :
    (Nonempty (V₂ ≃ₗ[ℤ] ℤ) → Nonempty (V' ≃ₗ[ℤ] V₁)) ∧
      (Nonempty (V' ≃ₗ[ℤ] ℤ) → Nonempty (V₁ ≃ₗ[ℤ] ℤ)) ∧
      (Nontrivial (ℂ ⊗[ℤ] V') → Nontrivial (ℂ ⊗[ℤ] V₁)) := by
  classical
  have := hS.compactSpace
  have := hS.t2Space
  have := hS.connectedSpace
  have hk : (2 * g - 2 : ℤ) ≠ 0 := by omega
  obtain ⟨oS, hX⟩ := hΨ.exists_isCrossing
  obtain ⟨K, D, hD⟩ := exists_isTubeDatum oS hS hg
  obtain ⟨F₁, hF₁, hs₁⟩ := exists_isSliceFamily h₁ hη₁ hk
  obtain ⟨F₂, hF₂, hs₂⟩ := exists_isSliceFamily h₂ hη₂ hk
  obtain ⟨F, hF, hs⟩ := exists_isSliceFamily h hη hk
  choose p hp using fun i : {s // HasChernValue o₁ s η₁ (2 * g - 2)} =>
    exists_hasChernValue o₁ i.1 hθ₁
  choose q hq using fun i : {s // HasChernValue o₂ s η₂ (2 * g - 2)} =>
    exists_hasChernValue o₂ i.1 hθ₂
  choose r hr using fun i : {s // HasChernValue o s η (2 * g - 2)} =>
    exists_hasChernValue o i.1 hθ
  have hN : ∀ i, (Fin.cons (α := fun _ => FramedSlice) M₁ (fun _ : Fin 1 => M₂) i).metric.IsOriented
      (pairOrientation o₁ o₂ i) := Fin.cases h₁ fun _ => h₂
  obtain ⟨J, W, hW, E, hE⟩ := V.exists_addEquiv_of_isCrossing hX (isDivision_sum h₁ h₂)
    (isDivision_single h) hN (fun _ => h) hD (hF₁.prod hF₂ h₁ h₂ hη₁ hη₂ hu₁ hu₂)
    (hF.isTopFamily h hΨ hη hv)
  obtain ⟨κ, z, hκ, hκ', hz, hκ₁, hκ₂, hκ₃⟩ := hΨ.exists_constant_along hθ₁ hθ₂ hθ hθl hθr far
  have hsub {M' : FramedSlice} {o' : Manifold.Orientation (𝓡 3) M'.Slice}
      (ho : M'.metric.IsOriented o') {η θ : M'.Slice → ℂ} {a : ℤ}
      (h0 : ∀ a', a < a' → ∀ s ∈ structuresWith o' η θ (2 * g - 2) a', ∀ A : ModuleCat.{0} ℤ[X],
        IsCheckHomology o' s A → Subsingleton A)
      {s : {s // HasChernValue o' s η (2 * g - 2)}} {D : M'.FloerData}
      (hD : ∃ hu, Manifold.VectorFieldClass.mk D.field hu = s.1) {a' : ℤ}
      (h1 : HasChernValue o' s.1 θ a') (h2 : a < a') :
      Subsingleton (Homology (boundary fun _ : Fin 1 => D)) := by
    obtain ⟨hu, hD⟩ := hD
    obtain ⟨A, hA⟩ := exists_isCheckHomology o' hk s.2
    have := h0 a' h2 s.1 ⟨s.2, h1⟩ A hA
    obtain ⟨e⟩ := V.nonempty_addEquiv hk s.2 hA
      (hD ▸ D.toSliceDatum.isOver_refl (FramedSlice.orientation_toBasisAt ho) hu) hU
    exact e.symm.injective.subsingleton
  refine excision_of_addEquiv (A := fun i => Chains fun _ : Fin 1 => F₁ i)
    (B := fun i => Chains fun _ : Fin 1 => F₂ i) (C := fun i => Chains fun _ : Fin 1 => F i)
    (P := fun x => Chains (consData (F₁ x.1) fun _ : Fin 1 => F₂ x.2))
    (d := fun i => boundary fun _ : Fin 1 => F₁ i) (ε := fun i => degreeInvolution (F₁ i))
    (e := fun i => boundary fun _ : Fin 1 => F₂ i) (f := fun i => boundary fun _ : Fin 1 => F i)
    (D' := fun x => boundary (consData (F₁ x.1) fun _ : Fin 1 => F₂ x.2))
    (fun i j => exists_tensor_equiv_chains (F₁ i) (F₂ j)) (fun i => V.boundary_comp_boundary _)
    (fun i => degreeInvolution_mul_self _) (fun i => V.boundary_mul_degreeInvolution _)
    (fun i => V.boundary_comp_boundary _) (p := p) (q := q) (r := r)
    (fun i hi => hsub h₁ ha (hs₁ i) (hp i) hi) (fun i hi => hsub h₂ hb (hs₂ i) (hq i) hi) E
    (fun x y k hxk => ?_) (V.nonempty_directSum_addEquiv hU h₁ hk hs₁ hp hV₁)
    (V.nonempty_directSum_addEquiv hU h₂ hk hs₂ hq hV₂)
    (V.nonempty_directSum_addEquiv hU h hk hs hr hV)
  -- the values on the surface which crosses the cuts
  obtain ⟨T⟩ := hE x y k (by convert hxk)
  have h3 := hW.sum_degree_eq hX hN (fun _ => h) T.incoming T.outgoing hκ (p := z)
    fun b s x hx => by
      cases b
      exacts [(hz s x hx).2, (hz s x hx).1]
  rw [Fin.sum_univ_two, Fin.sum_univ_one] at h3
  have hdeg {M' : FramedSlice} {o' : Manifold.Orientation (𝓡 3) M'.Slice}
      (ho : M'.metric.IsOriented o') {θ κ : M'.Slice → ℂ} (hθ : IsCircleMap θ) (hκ : IsCircleMap κ)
      (hθκ : SameClassOn univ θ κ) {s : Manifold.VectorFieldClass (𝓡 3) M'.Slice}
      {D : M'.FloerData} (hD : ∃ hu, Manifold.VectorFieldClass.mk D.field hu = s) {a' : ℤ}
      (h1 : HasChernValue o' s θ a') :
      (a' : ℝ) = 2 * IsTuraevClass.degree o' M'.isLocalFrameOn κ D.field := by
    obtain ⟨hu, hD⟩ := hD
    rw [← FramedSlice.degree_congr ho D.contMDiff_field D.field_ne_zero hθ hκ hθκ]
    exact hasChernValue_eq_degree h1 _ (FramedSlice.orientation_toBasisAt ho) hu hD
      D.contMDiff_field
  have h4 := hdeg h₁ hθ₁ ⟨hκ.contMDiff.comp .inl, fun y => hκ.norm_eq_one _⟩ hκ₁ (hs₁ x.1) (hp x.1)
  have h5 := hdeg h₂ hθ₂ ⟨hκ.contMDiff.comp .inr, fun y => hκ.norm_eq_one _⟩ hκ₂ (hs₂ x.2) (hq x.2)
  have h6 := hdeg h hθ hκ' hκ₃ (hs k) (hr k)
  have h7 : (p x.1 + q x.2 : ℝ) = r k := (congrArg₂ (· + ·) h4 h5).trans
    ((mul_add _ _ _).symm.trans ((congrArg (2 * ·) h3).trans h6.symm))
  exact_mod_cast h7

/-- **Excision.** -/
theorem Values.excision (V : Values) (hU : CutLaw) {S Y₁ Y₂ Z : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    [TopologicalSpace Y₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₁] [IsManifold (𝓡 3) ∞ Y₁]
    [T2Space Y₁] [CompactSpace Y₁] [ConnectedSpace Y₁]
    [TopologicalSpace Y₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₂] [IsManifold (𝓡 3) ∞ Y₂]
    [T2Space Y₂] [CompactSpace Y₂] [ConnectedSpace Y₂]
    [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z]
    [T2Space Z] [CompactSpace Z] [ConnectedSpace Z]
    {o₁ : Manifold.Orientation (𝓡 3) Y₁} {o₂ : Manifold.Orientation (𝓡 3) Y₂}
    {o : Manifold.Orientation (𝓡 3) Z} {u₁ : S × ℝ → Y₁} {u₂ : S × ℝ → Y₂} {v₁ v₂ : S × ℝ → Z}
    {Ψ : Y₁ ⊕ Y₂ ≃ Z} {g : ℕ} (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g)
    (hΨ : IsCrossGluing o₁ o₂ o u₁ u₂ v₁ v₂ Ψ) {η₁ θ₁ : Y₁ → ℂ} {η₂ θ₂ : Y₂ → ℂ} {η θ : Z → ℂ}
    (hu₁ : IsDual η₁ u₁) (hu₂ : IsDual η₂ u₂) (hv : IsDual η v₁)
    (hη₁ : IsCircleMap η₁) (hη₂ : IsCircleMap η₂) (hη : IsCircleMap η) (hθ₁ : IsCircleMap θ₁)
    (hθ₂ : IsCircleMap θ₂) (hθ : IsCircleMap θ)
    (hl : ∀ y ∉ range fun p => u₁ (p, 0), θ (Ψ (.inl y)) = θ₁ y)
    (hr : ∀ y ∉ range fun p => u₂ (p, 0), θ (Ψ (.inr y)) = θ₂ y) {a b : ℤ}
    (ha : ∀ a', a < a' → ∀ s ∈ structuresWith o₁ η₁ θ₁ (2 * g - 2) a', ∀ A : ModuleCat.{0} ℤ[X],
      IsCheckHomology o₁ s A → Subsingleton A)
    (hb : ∀ b', b < b' → ∀ s ∈ structuresWith o₂ η₂ θ₂ (2 * g - 2) b', ∀ A : ModuleCat.{0} ℤ[X],
      IsCheckHomology o₂ s A → Subsingleton A) {V₁ V₂ V' : ModuleCat.{0} ℤ}
    (hV₁ : IsHomologySum o₁ (structuresWith o₁ η₁ θ₁ (2 * g - 2) a) V₁)
    (hV₂ : IsHomologySum o₂ (structuresWith o₂ η₂ θ₂ (2 * g - 2) b) V₂)
    (hV : IsHomologySum o (structuresWith o η θ (2 * g - 2) (a + b)) V') :
    (Nonempty (V₂ ≃ₗ[ℤ] ℤ) → Nonempty (V' ≃ₗ[ℤ] V₁)) ∧
      (Nonempty (V' ≃ₗ[ℤ] ℤ) → Nonempty (V₁ ≃ₗ[ℤ] ℤ)) ∧
      (Nontrivial (ℂ ⊗[ℤ] V') → Nontrivial (ℂ ⊗[ℤ] V₁)) := by
  obtain ⟨e₁⟩ := SurgeryFrame.nonempty_orientedFrame o₁
  obtain ⟨e₂⟩ := SurgeryFrame.nonempty_orientedFrame o₂
  obtain ⟨e⟩ := SurgeryFrame.nonempty_orientedFrame o
  exact excision_framed (M₁ := ⟨Y₁, e₁.toFun, e₁.isFrame⟩) (M₂ := ⟨Y₂, e₂.toFun, e₂.isFrame⟩)
    (M := ⟨Z, e.toFun, e.isFrame⟩) V hU hS hg
    (FramedSlice.isOriented_of_orientation_eq e₁.positive)
    (FramedSlice.isOriented_of_orientation_eq e₂.positive)
    (FramedSlice.isOriented_of_orientation_eq e.positive) hΨ hu₁ hu₂ hv hη₁ hη₂ hη hθ₁ hθ₂ hθ hl hr
    ha hb hV₁ hV₂ hV

end FurtherProofs.MonopoleKnot
