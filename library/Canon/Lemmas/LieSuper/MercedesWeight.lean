import Canon.LieSuper.ClosedWeightSystem
import Canon.LieSuper.DiagramTensor
import Canon.Lemmas.Jacobi.MercedesInjective
import Canon.Lemmas.Jacobi.VogelRing
import Canon.Lemmas.LieSuper.RationalScalars

/-!
# The weight system of a representation on the Mercedes-Benz diagram

The Mercedes-Benz diagram `t₁` is the tripod with its three legs on the Wilson loop, and the
vertex action of an element `u` of `Λ` on it is `u` itself, a combination of graphs with three
legs, attached to the loop (`Jacobi.mercedesAct_eq_attachLoop`). The weight system of a
representation of a metrized Lie superalgebra on a combination of connected graphs with three
legs attached to the loop is computed from the tensor of the combination: the matrices of the
representation are applied to the three factors and the supertrace of the product is taken. Hence
a scalar by which the vertex action of `u` multiplies the tensors of connected diagrams multiplies
the value of every weight system on `t₁`.

## Main definitions

* `LieSuperalgebraB.closeThree`: the linear form on the coordinates of a tensor with three
  factors that applies the matrices of a representation and takes the supertrace of the product.

## Main results

* `LieSuperalgebraB.weightSystem_of`: the weight system of a representation on the class of a
  closed diagram, in the coordinates of a homogeneous basis.
* `LieSuperalgebraB.weightSystem_attachLoop`: the weight system on a combination of connected
  graphs with three legs attached to the loop (`Jacobi.attachLoop`), from its tensor.
* `LieSuperalgebraB.weightSystem_mercedesAct_of_forall`: a scalar by which `u` multiplies the
  tensors of connected diagrams multiplies the weight systems on `t₁`.
-/

namespace LieSuperalgebraB

open Jacobi Jacobi.Diagram TangleDiagram Matrix

section WeightSystem

variable {K : Type*} [Field K] [CharZero K] {L : Type*} [AddCommGroup L] [Module K L]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} {ε : κ → ZMod 2}
  {ρ : L →ₗ[K] Matrix κ κ K}

omit [CharZero K] in
/-- The homomorphism of algebras `U(ρ)` of a representation `ρ` restricts to `ρ` on
`g`: it sends the image in `U(g)` of an element `x` of `g` to the matrix `ρ x`. Two
homomorphisms of algebras on `U(g)` that agree on `g` are equal, so this determines `U(ρ)`. -/
theorem envelopingMap_ι (hρ : g.IsRepresentation ε ρ) (x : L) :
    hρ.envelopingMap (LieSuper.UniversalEnveloping.ι g x) = ρ x :=
  LieSuper.UniversalEnveloping.lift_ι _ _ x

/-- The value of the weight system of a representation on the class of a closed diagram: the
supertrace of the image under `U(ρ)` of the value of the universal weight system. -/
theorem weightSystem_of_eq_supertrace [FiniteDimensional K L] (k : Type*) [CommRing k]
    [Algebra k K] (hρ : g.IsRepresentation ε ρ) (D : TangleDiagram Unit) :
    g.weightSystem k B ε ρ (TangleSpace.of k _ D) =
      Matrix.supertrace ε (hρ.envelopingMap (g.closedUniversalWeightSystem B
          (TangleSpace.of _ _ D))) := by
  unfold weightSystem
  rw [dif_pos ⟨hρ, ‹_›⟩]
  exact TangleSpace.lift_of _ _ _ _ _ _ D

/-- For a metrized Lie superalgebra over a field with a homogeneous basis and a
representation, the weight system is computed in coordinates: its value on the class of a diagram
is the sum over the labellings of the legs of the coefficient of the tensor of the diagram times
the supertrace of the product of the matrices along the Wilson loop, for every homogeneous basis
and every numbering of the trivalent vertices. -/
theorem weightSystem_of (k : Type*) [CommRing k] [Algebra k K] (h : g.IsMetrized B)
    (b : g.HomogeneousBasis ι) (hρ : g.IsRepresentation ε ρ) (D : TangleDiagram Unit) {n : ℕ}
    (e : D.V ≃ Fin n) :
    g.weightSystem k B ε ρ (TangleSpace.of k _ D) = g.closedValue B b ε ρ
      (D.graph.map (Equiv.sumCongr (Equiv.prodCongr e (Equiv.refl (Fin 3))) D.legIndex)) := by
  have : FiniteDimensional K L := Module.Finite.of_basis b.basis
  rw [weightSystem_of_eq_supertrace k hρ D]
  exact supertrace_algHom_closedUniversalWeightSystem h b ε hρ.envelopingMap
    (envelopingMap_ι hρ) D e

end WeightSystem

section Mercedes

variable {K : Type*} [Field K] [Algebra ℚ K] {L : Type*} [AddCommGroup L] [Module K L]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} {ε : κ → ZMod 2}
  {ρ : L →ₗ[K] Matrix κ κ K}

/-- The linear form on the coordinates of a tensor with three factors that applies the matrices
of `ρ` to the factors and takes the supertrace of the product. -/
noncomputable def closeThree (b : Module.Basis ι K L) (ε : κ → ZMod 2)
    (ρ : L →ₗ[K] Matrix κ κ K) : ((Fin 3 → ι) → K) →ₗ[K] K :=
  ∑ a : Fin 3 → ι, Matrix.supertrace ε (List.ofFn fun i => ρ (b (a i))).prod •
    (LinearMap.proj a : ((Fin 3 → ι) → K) →ₗ[K] K)

omit [Algebra ℚ K] [DecidableEq ι] in
/-- The value of the linear form `closeThree`. -/
theorem closeThree_apply (b : Module.Basis ι K L) (f : (Fin 3 → ι) → K) :
    closeThree b ε ρ f =
      ∑ a : Fin 3 → ι, f a * Matrix.supertrace ε (List.ofFn fun i => ρ (b (a i))).prod := by
  simp [closeThree, LinearMap.sum_apply, mul_comm]

/-- The weight system on a graph with three legs, all of whose trivalent vertices are
joined to legs, attached to the Wilson loop with the legs in the order `0, 1, 2`: the sum over the
labellings of the legs of the coefficient of the tensor of the graph times the supertrace of the
product of the three matrices. -/
theorem weightSystem_attachLoop_of (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)
    (hρ : g.IsRepresentation ε ρ) {n : ℕ} (E : Diagram (Fin n) (Fin 3)) (hl : E.LegLinked) :
    g.weightSystem ℚ B ε ρ (attachLoop ℚ (Space.of ℚ n E)) = g.closedValue B b ε ρ E := by
  have e1 : attachLoop ℚ (Space.of ℚ n E) = TangleSpace.of ℚ (fun _ : Unit => SiteKind.circle)
      (mercedesDiagram.withGraph E hl) := by
    rw [← Diagram.cls_fin (R := ℚ) n E]
    exact TangleSpace.ofGraph_cls (fun _ : Unit => SiteKind.circle) mercedesDiagram E hl
  rw [e1, weightSystem_of ℚ h b hρ _ (Equiv.refl (Fin n))]
  refine congrArg (g.closedValue B b ε ρ (n := n) (m := 3)) ?_
  set D' : TangleDiagram Unit := mercedesDiagram.withGraph E hl with hD'
  have hs : ∀ l : Fin 3, D'.legIndex.symm l = l := by
    intro l
    fin_cases l <;> rfl
  have hx : ∀ x : Fin 3, D'.legIndex x = x := fun x =>
    (D'.legIndex.symm_apply_eq.mp (hs x)).symm
  have he : ∀ y : HalfEdge (Fin n) (Fin 3),
      (Equiv.sumCongr (Equiv.prodCongr (Equiv.refl (Fin n)) (Equiv.refl (Fin 3))) D'.legIndex) y =
        y := by
    rintro (⟨v, i⟩ | l)
    · rfl
    · exact congrArg Sum.inr (hx l)
  have he' : ∀ y : HalfEdge (Fin n) (Fin 3),
      (Equiv.sumCongr (Equiv.prodCongr (Equiv.refl (Fin n)) (Equiv.refl (Fin 3)))
        D'.legIndex).symm y = y := fun y => (Equiv.symm_apply_eq _).mpr (he y).symm
  refine Diagram.ext fun x => ?_
  rw [Diagram.map_pair]
  exact (he _).trans (congrArg E.pair (he' x))

/-- The weight system on a combination of connected graphs with three legs, attached to the
Wilson loop: the matrices of the representation are applied to the three factors of its tensor
and the supertrace of the product is taken. -/
theorem weightSystem_attachLoop (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)
    (hρ : g.IsRepresentation ε ρ) {x : Space ℚ (Fin 3)} (hx : x ∈ connSubmodule ℚ (Fin 3)) :
    g.weightSystem ℚ B ε ρ (attachLoop ℚ x) =
      closeThree b.basis ε ρ (g.diagramTensor ℚ B b 3 x) := by
  have key : Set.EqOn ((g.weightSystem ℚ B ε ρ).comp (attachLoop ℚ))
      (((closeThree b.basis ε ρ).restrictScalars ℚ).comp (g.diagramTensor ℚ B b 3))
      (connSubmodule ℚ (Fin 3)) := by
    refine LinearMap.eqOn_span ?_
    rintro x ⟨n', D', hD', rfl⟩
    show g.weightSystem ℚ B ε ρ (attachLoop ℚ (Space.of ℚ n' D')) =
      closeThree b.basis ε ρ (g.diagramTensor ℚ B b 3 (Space.of ℚ n' D'))
    have hT : g.diagramTensor ℚ B b 3 (Space.of ℚ n' D') = g.tensorCoeff B b D' := by
      unfold diagramTensor
      rw [dif_pos h]
      exact Space.lift_of _ _ _ _ n' D'
    rw [hT, closeThree_apply]
    exact weightSystem_attachLoop_of h b hρ D' fun v => ⟨(0 : Fin 3), hD'.2 _ _⟩
  exact key hx

/-- The vertex action of `Λ` multiplies the weight systems by the same scalar as the
tensors: if the vertex action of `u` multiplies the tensors of all connected diagrams with a
trivalent vertex by `c`, in the coordinates of a homogeneous basis, then the weight system of
every representation takes on `u · t₁` the value `c` times its value on the Mercedes-Benz
diagram `t₁`. -/
theorem weightSystem_mercedesAct_of_forall (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)
    (hρ : g.IsRepresentation ε ρ) {u : Lambda}
    {c : K} (hc : ∀ (m n : ℕ) (D : Diagram (Fin n) (Fin m)), D.Connected → 0 < n →
      g.diagramTensor ℚ B b m (Lambda.act (Fin m) u (Space.of ℚ n D)) =
        c • g.diagramTensor ℚ B b m (Space.of ℚ n D)) :
    g.weightSystem ℚ B ε ρ (mercedesAct u) = c * g.weightSystem ℚ B ε ρ (mercedesAct 1) := by
  have h1 : g.diagramTensor ℚ B b 3 (Lambda.val u) =
      c • g.diagramTensor ℚ B b 3 (Lambda.val 1) := by
    have h2 := hc 3 1 Diagram.tripod Diagram.tripod_connected one_pos
    rwa [← Diagram.cls_fin (R := ℚ), Lambda.act_tripod, ← Lambda.val_one] at h2
  rw [mercedesAct_eq_attachLoop, mercedesAct_eq_attachLoop,
    weightSystem_attachLoop h b hρ (Lambda.val_mem_conn u),
    weightSystem_attachLoop h b hρ (Lambda.val_mem_conn 1), h1, map_smul, smul_eq_mul]

end Mercedes

end LieSuperalgebraB
