/-
The rotations of disjoint ideal triangles on their balanced Fock–Goncharov algebra.
-/
import Canon.Lemmas.FurtherTheory.TriangleFrame.Converse
import Canon.Lemmas.FurtherTheorems.SLnNaturality.Relabel
import Canon.FurtherTheorems.SLnQuantumTrace

/-!
# Turning disjoint triangles

When no two sides are glued, a rotation of all triangles permutes the small vertices of the surface,
and so it acts on the Fock–Goncharov torus and on its balanced part.

## Main definitions

* `FurtherTheorems.SLnQuantumTrace.turnTorus`: the action on the torus.
* `FurtherTheorems.SLnQuantumTrace.turnBalanced`: the action on the balanced algebra.

## Main results

* `FurtherTheorems.SLnQuantumTrace.matrixK_turn`: the matrix `K` is invariant under rotations.
-/

open Surface Skein FurtherNotions.TriangleTrace
open FurtherTheorems.SLnNaturality (turn turn_apply vertexEquiv faceForm_vertexEquiv)
open SLnTriangle (smallVertex_surjective faceExponent faceExponent_apply faceExponent_injective
  faceForm_faceExponent)

noncomputable section

namespace FurtherTheorems.SLnQuantumTrace

variable {n : ℕ}

/-- The matrix `K` is invariant under the rotations of the triangle. -/
theorem matrixK_turn (r : Fin 3) (v b : SmallVertex n) :
    matrixK (fun m => (turn r v).1 m) (turn r b) = matrixK (fun m => v.1 m) b := by
  obtain ⟨m, h1, h2⟩ := FurtherTheory.TriangleFrame.exists_rotation v b
  obtain ⟨k, rfl⟩ : ∃ k, m = k + r := ⟨m - r, (sub_add_cancel m r).symm⟩
  have hk (c : Fin 3) : k + r + c = k + c + r := add_right_comm k r c
  have hv (v : SmallVertex n) : (v.1 0 : ℕ) + v.1 (0 + 2) + v.1 (0 + 1) = n := by
    have := FurtherTheory.TriangleFrame.coord_sum 0 v
    omega
  rw [hk] at h2
  rw [matrixK_eq (a := 0) (hv v) b (k + r) h1 (by rwa [hk]),
    matrixK_eq (a := 0) (hv (turn r v)) (turn r b) k h1 h2]
  simp only [turn_apply, hk]

/-- The balanced exponents of a triangle are invariant under its rotations. -/
theorem comp_turn_mem (r : Fin 3) {k : SmallVertex n → ℤ} (hk : k ∈ triangleBalancedExponents n) :
    (fun b => k (turn r b)) ∈ triangleBalancedExponents n := by
  let T : (SmallVertex n → ℤ) →+ (SmallVertex n → ℤ) :=
    AddMonoidHom.mk' (fun k b => k (turn r b)) fun _ _ => rfl
  refine ((AddSubgroup.closure_le ((triangleBalancedExponents n).comap T)).2 ?_) hk
  rintro _ (⟨i, rfl⟩ | h)
  · exact AddSubgroup.subset_closure (.inl ⟨i + r, rfl⟩)
  · exact AddSubgroup.subset_closure (.inr fun b => h (turn r b))

variable {D : Type*} [TopologicalSpace D] {F E : Type*} {τ : IdealTriangulation D F E}

/-- The exponents of the surface when all triangles are turned by `r`. -/
def turnExponent (r : Fin 3) : (τ.smallVertices n → ℤ) →+ (τ.smallVertices n → ℤ) :=
  AddMonoidHom.mk' (fun k v => k (τ.smallVertex (smallVertex_surjective τ v).choose.1
    (turn r (smallVertex_surjective τ v).choose.2))) fun _ _ => rfl

variable (hinj : Function.Injective fun p : F × Fin 3 => τ.side p.1 p.2)

include hinj in
/-- The value of a turned exponent at a small vertex of a face. -/
theorem turnExponent_apply (r : Fin 3) (k : τ.smallVertices n → ℤ) (f : F) (b : SmallVertex n) :
    turnExponent r k (τ.smallVertex f b) = k (τ.smallVertex f (turn r b)) := by
  obtain ⟨h, h'⟩ := (FurtherTheory.TriangleFrame.smallVertex_eq_iff hinj).1
    (smallVertex_surjective τ (τ.smallVertex f b)).choose_spec
  show k (τ.smallVertex _ (turn r _)) = _
  rw [h, h']

include hinj in
/-- Turning a function of the small vertices of one face. -/
theorem turnExponent_triangleExponent [Fintype F] (r : Fin 3) (f : F) (k : SmallVertex n → ℤ) :
    turnExponent r (triangleExponent τ f k) = triangleExponent τ f fun b => k (turn r b) := by
  classical
  refine faceExponent_injective τ (funext fun ⟨g, b⟩ => ?_)
  rw [faceExponent_apply, faceExponent_apply, turnExponent_apply hinj]
  simp only [triangleExponent, FurtherTheory.TriangleFrame.smallVertex_eq_iff hinj]
  by_cases h : f = g <;> simp [h]

variable [Fintype F] {R : Type*} [CommRing R] (w : Rˣ)

/-- **The rotations of all triangles act on the Fock–Goncharov torus.** -/
def turnTorus (r : Fin 3) : FockGoncharovTorus R w τ n →ₐ[R] FockGoncharovTorus R w τ n :=
  QuantumTorus.map (turnExponent r) fun a b => by
    have h (k : τ.smallVertices n → ℤ) : faceExponent n τ (turnExponent r k) =
        fun p => faceExponent n τ k ((vertexEquiv (Equiv.refl F) fun _ => r).symm p) :=
      funext fun p => turnExponent_apply hinj r k p.1 p.2
    rw [← faceForm_faceExponent, h, h, faceForm_vertexEquiv, faceForm_faceExponent]

/-- The rotation permutes the monomials. -/
theorem turnTorus_e (r : Fin 3) (k : τ.smallVertices n → ℤ) :
    turnTorus (R := R) hinj w r (QuantumTorus.e w (τ.nForm n) k) =
      QuantumTorus.e w (τ.nForm n) (turnExponent r k) :=
  QuantumTorus.map_e _ _ k

/-- Rotations compose. -/
theorem turnTorus_turnTorus (r s : Fin 3) (x : FockGoncharovTorus R w τ n) :
    turnTorus hinj w r (turnTorus hinj w s x) = turnTorus hinj w (r + s) x := by
  refine DFunLike.congr_fun (f := (turnTorus hinj w r).comp (turnTorus hinj w s))
    (QuantumTorus.algHom_ext fun k => ?_) x
  rw [AlgHom.comp_apply, turnTorus_e, turnTorus_e, turnTorus_e]
  refine congrArg _ (faceExponent_injective τ (funext fun ⟨g, b⟩ => ?_))
  rw [faceExponent_apply, faceExponent_apply, turnExponent_apply hinj, turnExponent_apply hinj,
    turnExponent_apply hinj]
  exact congrArg (fun b => k (τ.smallVertex g b))
    (Subtype.ext (funext fun m => by simp only [turn_apply, add_comm r s, add_assoc]))

/-- Turning by `0` changes nothing. -/
theorem turnTorus_zero (x : FockGoncharovTorus R w τ n) : turnTorus hinj w 0 x = x := by
  refine DFunLike.congr_fun (g := AlgHom.id R _) (QuantumTorus.algHom_ext fun k => ?_) x
  rw [turnTorus_e]
  refine congrArg _ (faceExponent_injective τ (funext fun ⟨g, b⟩ => ?_))
  rw [faceExponent_apply, faceExponent_apply, turnExponent_apply hinj]
  exact congrArg (fun b => k (τ.smallVertex g b))
    (Subtype.ext (funext fun m => by simp only [turn_apply, add_zero]))

/-- The rotations preserve the balanced algebra. -/
theorem turnTorus_mem_balanced (r : Fin 3) {x : FockGoncharovTorus R w τ n}
    (hx : x ∈ balanced w τ n) : turnTorus hinj w r x ∈ balanced w τ n := by
  refine Submodule.span_induction (p := fun x _ => turnTorus hinj w r x ∈ balanced w τ n)
    ?_ (by simp) (fun _ _ _ _ h h' => by simpa using add_mem h h')
    (fun c _ _ h => by simpa using Subalgebra.smul_mem _ h c) hx
  rintro _ ⟨k, hk, rfl⟩
  rw [turnTorus_e]
  refine QuantumTorus.e_mem_latticeSubalgebra fun f => ?_
  simpa only [turnExponent_apply hinj] using comp_turn_mem r (hk f)

/-- **The rotations of all triangles act on the balanced Fock–Goncharov algebra.** -/
def turnBalanced (r : Fin 3) : balanced (R := R) w τ n ≃ₐ[R] balanced w τ n :=
  AlgEquiv.ofAlgHom
    (((turnTorus hinj w r).comp (balanced w τ n).val).codRestrict _ fun x =>
      turnTorus_mem_balanced hinj w r x.2)
    (((turnTorus hinj w (-r)).comp (balanced w τ n).val).codRestrict _ fun x =>
      turnTorus_mem_balanced hinj w (-r) x.2)
    (AlgHom.ext fun x => Subtype.ext (by
      show turnTorus hinj w r (turnTorus hinj w (-r) x.1) = x.1
      rw [turnTorus_turnTorus, add_neg_cancel, turnTorus_zero]))
    (AlgHom.ext fun x => Subtype.ext (by
      show turnTorus hinj w (-r) (turnTorus hinj w r x.1) = x.1
      rw [turnTorus_turnTorus, neg_add_cancel, turnTorus_zero]))

/-- The balanced algebra is turned like the torus. -/
theorem coe_turnBalanced (r : Fin 3) (x : balanced (R := R) w τ n) :
    (turnBalanced hinj w r x : FockGoncharovTorus R w τ n) = turnTorus hinj w r x := rfl

/-- The row of a vertex in the matrix `K` becomes that of the turned vertex. -/
theorem turnTorus_matrixK (r : Fin 3) (f : F) (v : SmallVertex n) :
    turnTorus (R := R) hinj w (-r)
        (QuantumTorus.e w (τ.nForm n) (triangleExponent τ f (matrixK fun m => v.1 m))) =
      QuantumTorus.e w (τ.nForm n) (triangleExponent τ f (matrixK fun m => v.1 (m + r))) := by
  rw [turnTorus_e, turnExponent_triangleExponent hinj]
  refine congrArg _ (congrArg _ (funext fun b => ?_))
  rw [← matrixK_turn r v (turn (-r) b)]
  exact congrArg _ (Subtype.ext (funext fun m => by simp [turn_apply, add_assoc]))

end FurtherTheorems.SLnQuantumTrace
