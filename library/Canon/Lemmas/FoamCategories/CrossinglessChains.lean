/-
Chains and homology of drawn diagrams without crossings.
-/
import Canon.LinkPoly.FoamEvaluation.Homology
import Canon.Lemmas.LinkPoly.FoamEvaluation.EmptyWebPart
import Canon.Lemmas.LinkPoly.FoamEvaluation.ExampleDiagrams
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackColouring
import Canon.Lemmas.LinkPoly.FoamEvaluation.StateSpaceGrading

/-!
# Diagrams without crossings

Their complexes have no differential and lie in homological degree `0`.  The empty diagram has a
unit chain, which survives at zero with every ring of coefficients; a circle coloured above `N`
has no chains.

## Main results

* `FoamCat.Crossingless.nontrivial_empty`: the homology of the empty diagram is not zero.
* `FoamCat.Crossingless.circle_chain_subsingleton`: the circle coloured above `N`.
-/

namespace FoamCat.Crossingless

set_option maxSynthPendingDepth 3

open GlFoam GlFoam.DrawnDiagram GlFoam.Witness CategoryTheory TensorProduct

variable (N : ℕ) (k : Type) [CommRing k]

/-- Without differentials the homology in a bidegree is the part of that bidegree. -/
theorem bigradedHomology_zero {k : Type} [CommRing k] {C : ℤ → Type} [∀ i, AddCommGroup (C i)]
    [∀ i, Module k (C i)] (P : ∀ i, ℤ → Submodule k (C i)) (i j : ℤ) :
    Nonempty (BigradedHomology (fun i i' => (0 : C i →ₗ[k] C i')) P i j ≃ₗ[k] P i j) := by
  have hB : ((P (i - 1) j).map (0 : C (i - 1) →ₗ[k] C i)).comap
      (P i j ⊓ LinearMap.ker (0 : C i →ₗ[k] C (i + 1))).subtype = ⊥ := by
    rw [Submodule.map_zero, Submodule.comap_bot, Submodule.ker_subtype]
  exact ⟨(Submodule.quotEquivOfEqBot _ hB).trans
    (LinearEquiv.ofEq _ _ (by rw [LinearMap.ker_zero, inf_top_eq]))⟩

/-- Every resolution of the empty diagram is the empty web. -/
theorem emptyDiagram_resolution (r : emptyDiagram.State) :
    emptyDiagram.resolution r = PlaneWeb.empty :=
  have : IsEmpty (Fin (emptyDiagram.numEdges + emptyDiagram.numCrossings * 8)) :=
    ⟨fun i => i.elim0⟩
  PlaneWeb.eq_empty (Finset.card_eq_zero.2 (Finset.eq_empty_of_isEmpty (emptyDiagram.present r)))

/-- The state space of the empty web has a class of degree `0` and a functional with value `1`
on it. -/
theorem exists_unit_class {Γ : PlaneWeb} (h : Γ = PlaneWeb.empty) :
    ∃ x, x ∈ StateSpace.part N k Γ 0 ∧
      ∃ φ : StateSpace N k Γ →ₗ[SymPoly N k] SymPoly N k, φ x = 1 := by
  subst h
  refine ⟨StateSpace.foamClass N k emptyBetween, ?_, StateSpace.emptyPairing N k,
    StateSpace.emptyPairing_empty N k⟩
  refine Submodule.subset_span ⟨1, 0, emptyBetween, MvPolynomial.isHomogeneous_one _ _,
    (by rintro ⟨t⟩; exact t.elim0), ?_, one_smul _ _⟩
  have : IsEmpty (Triangulation.Facet emptyBetween.vertex) :=
    ⟨by rintro ⟨t⟩; exact t.elim0⟩
  have : IsEmpty (Fin emptyBetween.numTriangles) := ⟨fun t => t.elim0⟩
  simp [DecoratedFoam.degree, Foam.degree, Triangulation.points, finsum_of_isEmpty,
    Finset.univ_eq_empty]

/-- The empty diagram has a chain of degree `0` with value `1` under a functional. -/
theorem exists_unit_chain :
    ∃ x, x ∈ emptyDiagram.chainPart N k 0 0 ∧
      ∃ φ : emptyDiagram.Chain N k 0 →ₗ[SymPoly N k] SymPoly N k, φ x = 1 := by
  choose x hx φ hφ using fun r : {r : emptyDiagram.State // emptyDiagram.stateDegree r = 0} =>
    exists_unit_class N k (emptyDiagram_resolution r.1)
  refine ⟨x, fun r _ => ?_, (φ ⟨fun c => c.elim0, ?_⟩).comp (LinearMap.proj _), hφ _⟩
  · have : emptyDiagram.stateShift N r.1 = 0 := by simp [stateShift]
    simpa [this] using hx r
  · simp [stateDegree]

/-- The differential of a diagram without crossings is zero. -/
theorem differential_of_crossingless (D : DrawnDiagram) (h : D.numCrossings = 0) (i i' : ℤ) :
    D.differential N k i i' = 0 := by
  classical
  have : IsEmpty (Fin D.numCrossings) := ⟨fun c => absurd c.isLt (by omega)⟩
  refine LinearMap.ext fun x => funext fun r' => ?_
  simp only [differential, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [transition, Finset.univ_eq_empty, Finset.sum_empty, LinearMap.zero_apply]

/-- A diagram without crossings has no chains in degrees other than zero. -/
theorem chain_subsingleton (D : DrawnDiagram) (h : D.numCrossings = 0) {i : ℤ} (hi : i ≠ 0) :
    Subsingleton (D.Chain N k i) := by
  have : IsEmpty (Fin D.numCrossings) := ⟨fun c => absurd c.isLt (by omega)⟩
  have : IsEmpty {r : D.State // D.stateDegree r = i} :=
    ⟨fun r => hi (r.2.symm.trans (by simp [stateDegree, Finset.univ_eq_empty]))⟩
  infer_instance

set_option maxHeartbeats 400000 in
/-- The differential at zero of a diagram without crossings is zero. -/
theorem specialDifferential_of_crossingless (D : DrawnDiagram) (L : Type) [CommRing L]
    [Algebra k L] (h : D.numCrossings = 0) (i i' : ℤ) :
    D.specialDifferential N k L i i' = 0 := by
  have e : (D.reducedDifferential N k i i').restrictScalars k = 0 := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    show Submodule.Quotient.mk (D.differential N k i i' x) = 0
    rw [differential_of_crossingless N k D h]
    rfl
  refine LinearMap.ext fun y => ?_
  induction y using TensorProduct.induction_on with
  | zero => exact map_zero _
  | tmul a b =>
    show a ⊗ₜ[k] ((D.reducedDifferential N k i i').restrictScalars k) b = 0
    rw [e, LinearMap.zero_apply, TensorProduct.tmul_zero]
  | add a b ha hb => exact (map_add _ a b).trans ((congrArg₂ (· + ·) ha hb).trans (add_zero _))

/-- A web with a segment thicker than `N` has the state space zero. -/
theorem subsingleton_stateSpace {Γ : PlaneWeb} (e : Fin Γ.numEdges) (h : N < Γ.thickness e) :
    Subsingleton (StateSpace N k Γ) := by
  refine Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun u hu => ?_)
  clear hu
  rw [LinearMap.mem_ker]
  refine LinearMap.ext fun v => ?_
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v v' hv hv' => rw [map_add, hv, hv', map_add]
  | single G b =>
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u u' hu hu' => rw [map_add, LinearMap.add_apply, hu, hu']; simp
    | single F a =>
      have hF := FoamBetween.isClosed_stack F G
      have : IsEmpty (Colouring N (F.stack G).toFoam) := ⟨fun c => by
        have hc := (F.card_topPigments (F.lowerColouring G c) e).symm.le.trans
          (Finset.card_le_univ _)
        rw [Fintype.card_fin] at hc
        omega⟩
      have h0 : (F.stack G).toDecoratedFoam.integralValue N = 0 := by
        refine DecoratedFoam.integralValue_eq _ N hF 0 ?_
        rw [DecoratedFoam.evaluation, Finset.univ_eq_empty, Finset.sum_empty]
        exact map_zero _
      have h1 : (F.stack G).toDecoratedFoam.polynomialValue N k = 0 := by
        refine Subtype.ext ?_
        show MvPolynomial.map (Int.castRingHom k)
          ((F.stack G).toDecoratedFoam.integralValue N).1 = 0
        rw [h0]
        exact map_zero _
      simp [foamPairing, h1]

/-- A diagram without crossings with all colours above `N` has no chains. -/
theorem chain_subsingleton_of_colour (D : DrawnDiagram) (h : D.numCrossings = 0)
    (e₀ : Fin D.numEdges) (hc : ∀ e, N < D.colour e) (i : ℤ) :
    Subsingleton (D.Chain N k i) := by
  have hp : ∀ e, D.IsPlain e := fun e c => absurd c.isLt (by omega)
  have : ∀ r : {r : D.State // D.stateDegree r = i},
      Subsingleton (StateSpace N k (D.resolution r.1)) := by
    intro r
    have hne : ∀ e, D.colour e ≠ 0 := fun e => (D.colour_pos e).ne'
    have hpos : 0 < (D.present r.1).card := Finset.card_pos.2
      ⟨D.pieceNumber (Sum.inl e₀), by simp [present, pieceThickness, hp, hne]⟩
    refine subsingleton_stateSpace N k (Γ := D.resolution r.1) ⟨0, hpos⟩ ?_
    show N < D.pieceThickness r.1 (D.pieceAt r.1 ⟨0, hpos⟩)
    rcases D.pieceAt r.1 ⟨0, hpos⟩ with e | x
    · simpa [pieceThickness, hp] using hc e
    · exact absurd x.1.isLt (by omega)
  exact ⟨fun x y => funext fun r => (this r).elim _ _⟩

/-- The chains of a circle of a colour above `N` are zero. -/
theorem circle_chain_subsingleton (i : ℤ) :
    Subsingleton (Chain (circleDiagram (N + 1) N.succ_pos) N k i) :=
  chain_subsingleton_of_colour N k _ rfl (0 : Fin 3) (fun _ => N.lt_succ_self) i

/-- An element with the value `1` under an additive map to `ℤ` stays nonzero in every nontrivial
ring of coefficients. -/
theorem one_tmul_ne_zero (k : Type) [CommRing k] [Nontrivial k] {M : Type} [AddCommGroup M]
    (ψ : M →+ ℤ) {m : M} (h : ψ m = 1) : (1 : k) ⊗ₜ[ℤ] m ≠ 0 := fun e => by
  let F : k ⊗[ℤ] M →+ k := TensorProduct.liftAddHom
    { toFun := fun c => (AddMonoidHom.mulLeft c).comp ((Int.castAddHom k).comp ψ)
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp [add_mul] }
    fun r c y => by
      simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.coe_comp, Function.comp_apply,
        AddMonoidHom.coe_mulLeft, Int.coe_castAddHom]
      conv_rhs => rw [map_zsmul, smul_eq_mul, Int.cast_mul]
      rw [zsmul_eq_mul, mul_left_comm c, mul_assoc]
  have h' := congrArg F e
  rw [map_zero] at h'
  have : F ((1 : k) ⊗ₜ[ℤ] m) = 1 := by simp [F, h]
  exact one_ne_zero (this.symm.trans h')

/-- The unit chain of the empty diagram keeps the value `1` at zero. -/
theorem exists_unit_functional (N : ℕ) :
    ∃ x ∈ emptyDiagram.chainPart N ℤ 0 0, ∃ ψ : emptyDiagram.ReducedChain N ℤ 0 →+ ℤ,
      ψ (Submodule.Quotient.mk x) = 1 := by
  obtain ⟨x, hx, φ, hφ⟩ := exists_unit_chain N ℤ
  let χ : SymPoly N ℤ →+* ℤ := (MvPolynomial.constantCoeff (R := ℤ) (σ := Fin N)).comp
      (MvPolynomial.symmetricSubalgebra (Fin N) ℤ).val.toRingHom
  refine ⟨x, hx, QuotientAddGroup.lift _ (χ.toAddMonoidHom.comp φ.toAddMonoidHom) ?_, ?_⟩
  · intro z hz
    refine Submodule.smul_induction_on (p := fun y => χ (φ y) = 0) hz (fun a ha y _ => ?_)
      fun y z hy hz => ?_
    · rw [map_smul, smul_eq_mul, map_mul, show χ a = 0 from ha, zero_mul]
    · rw [map_add, map_add, hy, hz, add_zero]
  · show χ (φ x) = 1
    rw [hφ, map_one]

/-- Without crossings the homology at zero is the chains of the bidegree. -/
theorem nonempty_homology_crossingless (D : DrawnDiagram) (h : D.numCrossings = 0) (i j : ℤ) :
    Nonempty ((D.specialHomology N ℤ k i j : Type) ≃ₗ[k] D.specialPart N ℤ k i j) := by
  have hd : D.specialDifferential N ℤ k = fun a b => 0 := funext fun a => funext fun b =>
    specialDifferential_of_crossingless N ℤ D k h a b
  show Nonempty (BigradedHomology (D.specialDifferential N ℤ k) (D.specialPart N ℤ k) i j ≃ₗ[k] _)
  rw [hd]
  exact bigradedHomology_zero _ i j

/-- The empty diagram has homology at zero in the bidegree `(0, 0)`. -/
theorem nontrivial_empty [Nontrivial k] :
    Nontrivial ((emptyDiagram.specialHomology N ℤ k 0 0 : Type)) := by
  obtain ⟨x, hx, ψ, hψ⟩ := exists_unit_functional N
  obtain ⟨e⟩ := nonempty_homology_crossingless N k emptyDiagram rfl 0 0
  have : Nontrivial (emptyDiagram.specialPart N ℤ k 0 0) :=
    nontrivial_of_ne ⟨(1 : k) ⊗ₜ[ℤ] Submodule.Quotient.mk x,
      Submodule.tmul_mem_baseChange_of_mem _ ⟨x, hx, rfl⟩⟩ 0 fun h =>
    one_tmul_ne_zero k ψ hψ (congrArg Subtype.val h)
  exact e.toEquiv.nontrivial

end FoamCat.Crossingless
