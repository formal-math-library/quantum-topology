import Canon.Lemmas.FurtherTheory.DijkgraafWitten.EdgeColouring
import Canon.Lemmas.FurtherTheory.TuraevViro.GradedLines
import Canon.Lemmas.FurtherTheory.TuraevViro.SumColourings
import Canon.Lemmas.GroupCohomology.SignCocycle

/-!
# Colourings by graded lines as flat colourings

For the vector spaces graded by a finite group, with the associator twisted by a 3-cocycle, a
colouring of a triangulation by lines is a flat colouring, and its tetrahedra have the weights of
Dijkgraaf–Witten theory.

* `FurtherTheory.invertedCocycle`: the cocycle of the graded vector spaces for a given one.
* `FurtherTheory.GradedLines.flatColouringEquiv`: a colouring by lines is a flat colouring.
* `FurtherTheory.prod_tetrahedronWeight`: the weights of the tetrahedra.
-/

open CategoryTheory MonoidalCategory DefectTQFT FiniteGauge PreAbstractSimplicialComplex TensorCat
open groupCohomology FurtherTheory.StateSumBases

universe w v

noncomputable section

namespace FurtherTheory

section Cocycle

variable {G : Type*} [Group G]

/-- The cocycle `α(z⁻¹, y⁻¹, x⁻¹)` of a `3`-cocycle `α`, with values in the units of `ℂ`. -/
def invertedCocycle (α : G → G → G → Circle) (hα : IsMulCocycle₃B α) : mulCocycles₃ G ℂˣ :=
  mulCocycles₃.ofCircle (fun x y z => α z⁻¹ y⁻¹ x⁻¹) fun a b c d => by
    have h := hα d⁻¹ c⁻¹ b⁻¹ a⁻¹
    simp only [mul_inv_rev] at h ⊢
    rw [mul_comm, h]
    ac_rfl

end Cocycle

/-- The edges of an ordered triangle are those of its simplex. -/
theorem edge_triangleSimplex {Z : Type} [TopologicalSpace Z] {T : TriangulationB Z}
    (t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    (triangleSimplex t).edge 0 1 (by decide) = T.ordEdgeEquiv t.edge2 ∧
      (triangleSimplex t).edge 1 2 (by decide) = T.ordEdgeEquiv t.edge0 ∧
      (triangleSimplex t).edge 0 2 (by decide) = T.ordEdgeEquiv t.edge1 := by
  have h : ∀ i, (triangleSimplex t).vertex i = ![t.1.1, t.1.2.1, t.1.2.2] i :=
    (triangleSimplex t).vertex_eq_of_strictMono _ (by
      intro i j hij
      have h1 := t.2.1
      have h2 := t.2.2.1
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | exact h1 | exact h2 |
        exact h1.trans h2) fun i => by
      fin_cases i <;> simp [triangleSimplex, OrdTriangle.verts]
  refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩ <;>
    · change ({(triangleSimplex t).vertex _, (triangleSimplex t).vertex _} : Finset _) = _
      rw [h, h]
      rfl

namespace GradedLines

variable {k : Type w} [Field k] {G : Type v} [Group G] (κ : groupCohomology.mulCocycles₃ G kˣ)
  {n : ℕ} (f : Fin n ≃ G) [Finite G] {Z : Type} [TopologicalSpace Z] (T : TriangulationB Z)

/-- A colouring by lines is a flat colouring by the inverses of the degrees. -/
def flatColouringEquiv :
    Colouring k (family κ f) T.complex.toPreAbstractSimplicialComplex (fun _ => Finset.univ) ≃
      T.FlatColouring G where
  toFun c := ⟨fun s => (degree c (T.ordEdgeEquiv.symm s))⁻¹, fun s => by
    obtain ⟨t, rfl⟩ := triangleSimplex_surjective s
    obtain ⟨h₁, h₀, h₂⟩ := edge_triangleSimplex t
    beta_reduce
    rw [h₀, h₁, h₂, Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      ← mul_inv_rev, degree_mul]⟩
  invFun g := ⟨fun e => ⟨f.symm (g (T.ordEdgeEquiv e))⁻¹, Finset.mem_univ _⟩, fun t => ⟨0, by
    classical
    obtain ⟨h₁, h₀, h₂⟩ := edge_triangleSimplex t
    have h := g.2 (triangleSimplex t)
    rw [h₀, h₁, h₂] at h
    refine Nat.lt_of_lt_of_eq Nat.zero_lt_one ((finrank_state κ f _ _ _).trans (if_pos ?_)).symm
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← mul_inv_rev, h]⟩⟩
  left_inv c := colouring_ext fun e => by
    refine (f.apply_symm_apply _).trans ?_
    rw [inv_inv, Equiv.symm_apply_apply]
  right_inv g := TriangulationB.FlatColouring.ext' fun s => by
    refine (congrArg (·⁻¹) (f.apply_symm_apply _)).trans ?_
    rw [inv_inv, Equiv.apply_symm_apply]

/-- The flat colouring of a restriction. -/
theorem restrictFlat_flatColouringEquiv {Z₀ : Type} [TopologicalSpace Z₀] {T₀ : TriangulationB Z₀}
    {T} {j : C(Z₀, Z)} {ι : Fin T₀.numVertices → Fin T.numVertices}
    (h : IsSubtriangulation T₀ T j ι)
    (c : Colouring k (family κ f) T.complex.toPreAbstractSimplicialComplex fun _ => Finset.univ) :
    restrictFlat h (flatColouringEquiv κ f T c) =
      flatColouringEquiv κ f T₀ (restrictEnd h.isEnd c) :=
  TriangulationB.FlatColouring.ext' fun s => by
    obtain ⟨e, rfl⟩ := T₀.ordEdgeEquiv.surjective s
    change (degree c (T.ordEdgeEquiv.symm (h.simplex (T₀.ordEdgeEquiv e))))⁻¹ =
      (degree (restrictEnd h.isEnd c) (T₀.ordEdgeEquiv.symm (T₀.ordEdgeEquiv e)))⁻¹
    rw [← ordEdgeEquiv_endEdge, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rfl

variable {κ f} in
/-- A colouring and a restriction have one colour at an edge. -/
theorem flatColouringEquiv_eq_of_restricts {Z₀ : Type} [TopologicalSpace Z₀]
    {T₀ : TriangulationB Z₀} {T} {j : C(Z₀, Z)} {ι : Fin T₀.numVertices → Fin T.numVertices}
    (h : IsSubtriangulation T₀ T j ι)
    {c : Colouring k (family κ f) T.complex.toPreAbstractSimplicialComplex fun _ => Finset.univ}
    {a : Colouring k (family κ f) T₀.complex.toPreAbstractSimplicialComplex fun _ => Finset.univ}
    (hr : Restricts ι c a) (e : T₀.Simplex 1) (e' : T.Simplex 1) (he : e'.1 = e.1.image ι) :
    flatColouringEquiv κ f T c e' = flatColouringEquiv κ f T₀ a e := by
  rw [← (restricts_iff_restrictEnd_eq h.isEnd _ _).1 hr, ← restrictFlat_flatColouringEquiv κ f h]
  exact congrArg _ (Subtype.ext he)

end GradedLines

open GradedLines

variable {G : Type} [Group G] [Finite G] {α : G → G → G → Circle} (hα : IsMulCocycle₃B α) {n : ℕ}
  (f : Fin n ≃ G) {b : TriangleBases ℂ (VecG ℂ (invertedCocycle α hα))}

variable {hα f} in
/-- The product of the weights of the tetrahedra is the action of the flat colouring. -/
theorem prod_tetrahedronWeight (hb : IsStandard (invertedCocycle α hα) f b) {Z : Type}
    [TopologicalSpace Z] {T : TriangulationB Z} (ε : T.Simplex 3 → ℤˣ)
    (c : Colouring ℂ (family (invertedCocycle α hα) f) T.complex.toPreAbstractSimplicialComplex
      fun _ => Finset.univ) :
    ∏ᶠ σ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
      (StateSum.categoryModel ℂ (VecG ℂ (invertedCocycle α hα))).tetrahedronWeight b
        (T.signedOrderings fun s => -ε s) (fun e => family (invertedCocycle α hα) f (c.1 e).1)
        c.2 σ =
      (colouringPhase α ε (flatColouringEquiv (invertedCocycle α hα) f T c) : ℂ) := by
  classical
  let _ : Fintype T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron :=
    Fintype.ofEquiv _ T.ordTetrahedronEquiv.symm
  rw [finprod_eq_prod_of_fintype, colouringPhase]
  refine (Fintype.prod_equiv T.ordTetrahedronEquiv _ _ fun σ => ?_).trans
    (map_prod Circle.coeHom _ _).symm
  refine (hb.tetrahedronWeight_eq _ c σ).trans ?_
  rw [T.edge_ordTetrahedronEquiv σ 0 1 (by decide) σ.face3.edge2 rfl,
    T.edge_ordTetrahedronEquiv σ 1 2 (by decide) σ.face3.edge0 rfl,
    T.edge_ordTetrahedronEquiv σ 2 3 (by decide) σ.face0.edge0 rfl]
  have hc : ∀ e, flatColouringEquiv (invertedCocycle α hα) f T c (T.ordEdgeEquiv e) =
      (degree c e)⁻¹ := fun e =>
    congrArg (fun e => (degree c e)⁻¹) (T.ordEdgeEquiv.symm_apply_apply e)
  rw [hc, hc, hc]
  rcases Int.units_eq_one_or (ε (T.ordTetrahedronEquiv σ)) with hε | hε
  · rw [if_neg fun h => by
      rw [(toFun_mem_signedOrderings_neg ε σ).1 h] at hε
      exact absurd hε (by decide), hε, Units.val_one, zpow_one, zpow_one]
    rfl
  · rw [if_pos ((toFun_mem_signedOrderings_neg ε σ).2 hε), hε, Units.val_neg, Units.val_one]
    exact congrArg Units.val (map_zpow Circle.toUnits _ _).symm

end FurtherTheory

end
