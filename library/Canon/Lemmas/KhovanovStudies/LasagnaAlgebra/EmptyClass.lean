/-
The class of the empty diagram.
-/
import Canon.Lemmas.FoamCategories.Lasagna.EmptyMovie
import Canon.Lemmas.LinkPoly.FoamEvaluation.IntegralLattice
import Canon.Lemmas.LinkPoly.FoamEvaluation.IntegralSplitting
import Canon.Lemmas.FurtherProofs.SplitProduct.SideMap

/-!
# The class of the empty diagram

The classes of foams into the empty web are multiples of that of the empty foam, so the homology
of the empty diagram is spanned by one class, in bidegree `(0, 0)`, and this class is a unit of
the product of diagrams side by side.

## Main definitions and results

* `KhovanovStudies.LasagnaAlgebra.exists_eq_smul_emptyFoam`: the state space of the empty web.
* `KhovanovStudies.LasagnaAlgebra.emptyUnit`: the class, with `emptyUnit_mem_part`,
  `emptyUnit_ne_zero`, `exists_eq_smul_emptyUnit`.
* `KhovanovStudies.LasagnaAlgebra.splitMul_emptyUnit`: **it is a unit.**
-/

open GlFoam GlFoam.Witness FoamCat
open FurtherProofs.SplitProduct (cycles classOf classOf_induction splitMul splitMul_eq
  specialChain_induction exists_confined_sum mk_smul tmul_mk_single)
open scoped TensorProduct DirectSum

noncomputable section

namespace KhovanovStudies.LasagnaAlgebra

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ}

open FoamBetween in
/-- Values of foams through the empty web factor through the empty foam. -/
theorem polynomialValue_emptyWeb (F G : FoamBetween PlaneWeb.empty PlaneWeb.empty) :
    (F.stack G).toDecoratedFoam.polynomialValue N ℤ =
      (F.stack emptyBetween).toDecoratedFoam.polynomialValue N ℤ *
        (emptyBetween.stack G).toDecoratedFoam.polynomialValue N ℤ := by
  have hinj : Function.Injective
      (algebraMap (SymPoly N ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))) :=
    (IsFractionRing.injective (MvPolynomial (Fin N) ℤ) _).comp Subtype.val_injective
  have one : (emptyBetween.stack emptyBetween).toDecoratedFoam.polynomialValue N ℤ = 1 :=
    (StateSpace.emptyPairing_foamClass N ℤ emptyBetween).symm.trans
      (StateSpace.emptyPairing_empty N ℤ)
  refine hinj ?_
  have h := congrArg (algebraMap (SymPoly N ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))) one
  rw [map_one, algebraMap_polynomialValue_int] at h
  rw [map_mul, algebraMap_polynomialValue_int, algebraMap_polynomialValue_int,
    algebraMap_polynomialValue_int]
  have : IsEmpty (Fin PlaneWeb.empty.numEdges) := Fin.isEmpty
  let γ : Fin PlaneWeb.empty.numEdges → Finset (Fin N) := fun e => isEmptyElim e
  simp only [dotProduct, Fintype.sum_subsingleton _ γ] at h ⊢
  linear_combination (-(colourVector N F γ * colourCovector N G γ)) * h

/-- **The state space of the empty web is spanned by the class of the empty foam.** -/
theorem exists_eq_smul_emptyFoam (x : StateSpace N ℤ PlaneWeb.empty) :
    ∃ p : SymPoly N ℤ, x = p • StateSpace.foamClass N ℤ emptyBetween := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction u using Finsupp.induction_linear with
  | zero => exact ⟨0, by rw [zero_smul, Submodule.Quotient.mk_zero]⟩
  | add u v hu hv =>
    obtain ⟨p, hp⟩ := hu
    obtain ⟨q, hq⟩ := hv
    exact ⟨p + q, by rw [add_smul, ← hp, ← hq, Submodule.Quotient.mk_add]⟩
  | single F b =>
    refine ⟨b * (F.stack emptyBetween).toDecoratedFoam.polynomialValue N ℤ, ?_⟩
    rw [StateSpace.foamClass, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
      LinearMap.mem_ker]
    refine Finsupp.lhom_ext fun G c => ?_
    simp [foamPairing, polynomialValue_emptyWeb F G]
    ring

/-- The foam without triangles into a web that is the empty one. -/
def emptyFoamInto {Γ : PlaneWeb} (h : Γ = PlaneWeb.empty) : FoamBetween PlaneWeb.empty Γ :=
  h ▸ emptyBetween

/-- It has no triangle, its class has degree zero and spans, and a functional sends it to one. -/
theorem emptyFoamInto_spec {Γ : PlaneWeb} (h : Γ = PlaneWeb.empty) :
    (emptyFoamInto h).numTriangles = 0 ∧
      StateSpace.foamClass N ℤ (emptyFoamInto h) ∈ StateSpace.part N ℤ Γ 0 ∧
      ∃ φ : StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] SymPoly N ℤ,
        φ (StateSpace.foamClass N ℤ (emptyFoamInto h)) = 1 ∧
        (∀ x, x = φ x • StateSpace.foamClass N ℤ (emptyFoamInto h)) ∧
        ∀ {j : ℤ}, j ≠ 0 → ∀ x ∈ StateSpace.part N ℤ Γ j,
          MvPolynomial.constantCoeff (φ x).1 = 0 := by
  subst h
  refine ⟨rfl, ?_, StateSpace.emptyPairing N ℤ, StateSpace.emptyPairing_empty N ℤ, fun x => ?_,
    fun {j} hj x hx => ?_⟩
  · have h1 := (StateSpace.ofPolynomial_mem_part_iff N ℤ (Γ := PlaneWeb.empty) rfl (p := 1)
      (one_ne_zero) (d := 0) (MvPolynomial.isHomogeneous_one _ _) (j := 0)).2 (by simp)
    simp only [StateSpace.ofPolynomial, one_smul] at h1
    exact h1
  · obtain ⟨p, rfl⟩ := exists_eq_smul_emptyFoam x
    show _ = StateSpace.emptyPairing N ℤ _ • StateSpace.foamClass N ℤ emptyBetween
    rw [map_smul, StateSpace.emptyPairing_empty, smul_eq_mul, mul_one]
  · rw [MvPolynomial.constantCoeff_eq]
    by_contra hne
    have := StateSpace.two_mul_degree_emptyPairing N ℤ hx 0 (MvPolynomial.mem_support_iff.2 hne)
    exact hj (by simpa using this.symm)

/-- The one state of the empty diagram, in homological degree zero. -/
def emptyState : {r : emptyDiagram.State // emptyDiagram.stateDegree r = 0} :=
  ⟨fun c => c.elim0, by simp [DrawnDiagram.stateDegree]⟩

/-- The empty foam into the resolution of the one state. -/
def emptyStateFoam : FoamBetween PlaneWeb.empty (emptyDiagram.resolution emptyState.1) :=
  emptyFoamInto (Crossingless.emptyDiagram_resolution _)

variable (N) in
/-- **The integral chains of the empty diagram in degree zero.**  There is a functional `φ` on the
state space of the one resolution such that every chain is, modulo the symmetric polynomials without
constant term, the constant term of its value under `φ` times the class of the empty foam.  On the
homogeneous elements of degrees other than zero the constant term of `φ` vanishes. -/
theorem exists_mk_eq_smul_single :
    ∃ φ : StateSpace N ℤ (emptyDiagram.resolution emptyState.1) →ₗ[SymPoly N ℤ] SymPoly N ℤ,
      (∀ {j : ℤ}, j ≠ 0 → ∀ x ∈ StateSpace.part N ℤ (emptyDiagram.resolution emptyState.1) j,
        MvPolynomial.constantCoeff (φ x).1 = 0) ∧
      ∀ x : emptyDiagram.Chain N ℤ 0,
        (Submodule.Quotient.mk x : emptyDiagram.ReducedChain N ℤ 0) =
          MvPolynomial.constantCoeff (φ (x emptyState)).1 • Submodule.Quotient.mk
            (Pi.single emptyState (StateSpace.foamClass N ℤ emptyStateFoam)) := by
  classical
  obtain ⟨-, -, φ, -, hspan, hdeg⟩ :=
    emptyFoamInto_spec (N := N) (Crossingless.emptyDiagram_resolution emptyState.1)
  refine ⟨φ, hdeg, fun x => ?_⟩
  rw [← mk_smul]
  refine congrArg _ (funext fun r => ?_)
  obtain rfl : r = emptyState := Subtype.ext ((EmptyMovie.state_facts r.1).2 _)
  rw [Pi.smul_apply, Pi.single_eq_same]
  exact hspan _

variable (N) (k : Type) [CommRing k]

set_option maxHeartbeats 400000 in
-- chains are functions on the one state of the empty diagram
/-- The chains of the empty diagram in degree zero are the multiples of that of the empty foam,
and vanish in the quantum degrees other than zero. -/
theorem emptyChains :
    (∀ x : emptyDiagram.SpecialChain N ℤ k 0,
      ∃ a : k, x = a • foamChain N k emptyState emptyStateFoam) ∧
      ∀ j : ℤ, j ≠ 0 → emptyDiagram.specialPart N ℤ k 0 j = ⊥ := by
  obtain ⟨φ, hdeg, hx⟩ := exists_mk_eq_smul_single N
  refine ⟨fun x => ?_, fun j hj => ?_⟩
  · induction x using specialChain_induction with
    | zero => exact ⟨0, (zero_smul _ _).symm⟩
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, (add_smul _ _ _).symm⟩
    | tmul a x =>
      exact ⟨MvPolynomial.constantCoeff (φ (x emptyState)).1 • a, by
        rw [hx x, TensorProduct.tmul_smul, tmul_mk_single, smul_assoc]⟩
  · rw [DrawnDiagram.specialPart]
    refine (congrArg (Submodule.baseChange k) ((Submodule.eq_bot_iff _).2 ?_)).trans
      (Submodule.baseChange_bot k)
    rintro _ ⟨x, hxj, rfl⟩
    have h0 : MvPolynomial.constantCoeff (φ (x emptyState)).1 = 0 :=
      hdeg (j := j - emptyDiagram.stateShift N emptyState.1)
        (by simpa [DrawnDiagram.stateShift] using hj) _ (hxj emptyState (Set.mem_univ _))
    exact (hx x).trans (by rw [h0, zero_smul])

/-- The cycle of the empty foam. -/
def emptyCycle : cycles k emptyDiagram N 0 0 :=
  ⟨foamChain N k emptyState emptyStateFoam, foamChain_mem_specialPart _ _ (by
      rw [show (0 : ℤ) - emptyDiagram.stateShift N emptyState.1 = 0 by
        simp [DrawnDiagram.stateShift]]
      exact (emptyFoamInto_spec (N := N) (Crossingless.emptyDiagram_resolution emptyState.1)).2.1),
    LinearMap.congr_fun (Crossingless.specialDifferential_of_crossingless N ℤ emptyDiagram k rfl
      0 (0 + 1)) (foamChain N k emptyState emptyStateFoam)⟩

/-- **The class of the empty foam**, a class of the empty diagram. -/
def emptyUnit : KhR N k emptyDiagram :=
  classOf k (emptyCycle N k)

/-- It has bidegree `(0, 0)`. -/
theorem emptyUnit_mem_part : emptyUnit N k ∈ KhR.part N k emptyDiagram (0, 0) :=
  ⟨_, rfl⟩

/-- **It is not zero.** -/
theorem emptyUnit_ne_zero [Nontrivial k] : emptyUnit N k ≠ 0 := by
  classical
  obtain ⟨-, -, φ, hφ, -, -⟩ :=
    emptyFoamInto_spec (N := N) (Crossingless.emptyDiagram_resolution emptyState.1)
  intro h
  have h1 : (Submodule.Quotient.mk (emptyCycle N k) :
      (emptyDiagram.specialHomology N ℤ k 0 0 : Type)) = 0 :=
    KhR.of_injective 0 0 (h.trans (map_zero _).symm)
  obtain ⟨w, -, hw⟩ := (Submodule.Quotient.mk_eq_zero _).1 h1
  rw [Crossingless.specialDifferential_of_crossingless N ℤ emptyDiagram k rfl,
    LinearMap.zero_apply] at hw
  exact foamChain_ne_zero emptyState emptyStateFoam φ hφ hw.symm

omit N k in
/-- The class of a multiple of a cycle. -/
theorem classOf_smul {N : ℕ} {k : Type} [CommRing k] {D : DrawnDiagram} {i j : ℤ} (a : k)
    (c : cycles k D N i j) : classOf k (a • c) = a • classOf k c :=
  (congrArg (KhR.of N k D i j) (Submodule.Quotient.mk_smul _ a c)).trans (map_smul _ a _)

/-- **It spans.** -/
theorem exists_eq_smul_emptyUnit (z : KhR N k emptyDiagram) : ∃ a : k, z = a • emptyUnit N k := by
  induction z using classOf_induction with
  | zero => exact ⟨0, (zero_smul _ _).symm⟩
  | add z z' h h' =>
    obtain ⟨a, rfl⟩ := h
    obtain ⟨b, rfl⟩ := h'
    exact ⟨a + b, (add_smul _ _ _).symm⟩
  | single i j c =>
    have key : ∀ c : cycles k emptyDiagram N i j, c.1 = 0 → ∃ a : k,
        classOf k c = a • emptyUnit N k := fun c hc => ⟨0, by
      rw [zero_smul, show c = (0 : k) • c by rw [zero_smul]; exact Subtype.ext hc, classOf_smul,
        zero_smul]⟩
    by_cases hi : i = 0
    · subst hi
      by_cases hj : j = 0
      · subst hj
        obtain ⟨a, ha⟩ := (emptyChains N k).1 c.1
        exact ⟨a, (congrArg (classOf k) (Subtype.ext ha : c = a • emptyCycle N k)).trans
          (classOf_smul a _)⟩
      · exact key c ((Submodule.mem_bot k).1 ((emptyChains N k).2 j hj ▸ c.2.1))
    · have := Crossingless.chain_subsingleton N ℤ emptyDiagram rfl hi
      refine key c ?_
      generalize c.1 = x
      induction x using specialChain_induction with
      | zero => rfl
      | add x y hx hy => rw [hx, hy, add_zero]
      | tmul a x => rw [Subsingleton.elim x 0, Submodule.Quotient.mk_zero, TensorProduct.tmul_zero]

variable {N k}

/-- A cycle, with its foams, at equal bidegrees. -/
theorem exists_cycle_at {D : DrawnDiagram} {i j i₁ j₁ : ℤ} (hi : i = i₁) (hj : j = j₁)
    (c : cycles k D N i j) {n : ℕ} {b : Fin n → k}
    {r : Fin n → {r : D.State // D.stateDegree r = i}}
    {G : ∀ v, FoamBetween PlaneWeb.empty (D.resolution (r v).1)}
    (h : c.1 = ∑ v, b v • foamChain N k (r v) (G v)) :
    ∃ c₁ : cycles k D N i₁ j₁, classOf k c₁ = classOf k c ∧
      c₁.1 = ∑ v, b v • foamChain N k (i := i₁) ⟨(r v).1, (r v).2.trans hi⟩ (G v) := by
  subst hi hj
  exact ⟨c, rfl, h⟩

/-- A foam without triangles put beside another gives that one. -/
theorem isFoamUnion_left {Γ Γ' : PlaneWeb} {F : FoamBetween PlaneWeb.empty Γ}
    (hF : F.numTriangles = 0) (G : FoamBetween PlaneWeb.empty Γ') : IsFoamUnion F G G := by
  have : IsEmpty (Fin F.numTriangles) := hF ▸ Fin.isEmpty
  exact ⟨Equiv.emptySum _ _, fun s => isEmptyElim s, fun s => ⟨rfl, rfl, rfl⟩⟩

/-- A diagram right of the axis is the empty diagram beside itself. -/
theorem isSideBySide_empty {D : DrawnDiagram} (hD : ∀ e, 0 < (D.tail e).1) :
    IsSideBySide emptyDiagram D D := by
  refine ⟨fun e => e.elim0, hD, zero_add _, Equiv.emptySum _ _, fun x => ?_, fun x c hc => ?_⟩
  · rcases x with e | e
    · exact e.elim0
    · exact ⟨rfl, rfl⟩
  · rcases x with e | e
    · exact e.elim0
    · obtain rfl : c = e := Fin.ext (hc.trans (zero_add _))
      exact ⟨rfl, rfl⟩

/-- **The class of the empty foam is a unit of the product of diagrams side by side.** -/
theorem splitMul_emptyUnit {D : DrawnDiagram} (hD : D.IsUncoloured)
    (hs : IsSideBySide emptyDiagram D D) (y : KhR N k D) :
    splitMul N k hs (emptyUnit N k) y = y := by
  induction y using classOf_induction with
  | zero => rw [map_zero]
  | add y y' h h' => rw [map_add, h, h']
  | single i j c =>
    obtain ⟨B⟩ := FurtherProofs.SplitProduct.exists_beside hs (fun e => e.elim0) hD hD
    obtain ⟨n, b, r', G, -, ey⟩ := exists_confined_sum (N := N) k (σ := 1) (by norm_num)
      (fun r' e => (B.webUnion (fun c => c.elim0) r').pos_right e) c.1
    obtain ⟨c₁, hc₁, ey₁⟩ := exists_cycle_at (zero_add i).symm (zero_add j).symm c ey
    rw [← hc₁]
    refine splitMul_eq N k hs (fun e => e.elim0) hD hD ?_
    refine ⟨0, 0, i, j, emptyCycle N k, c, c₁, 1, n, fun _ => 1, b, fun _ => emptyState,
      r', fun _ v => ⟨(r' v).1, (r' v).2.trans (zero_add i).symm⟩, fun _ => emptyStateFoam, G,
      fun _ v => G v, fun _ v => ⟨fun x q hq => ?_, isFoamUnion_left
        (emptyFoamInto_spec (N := 0) (Crossingless.emptyDiagram_resolution emptyState.1)).1 (G v)⟩,
      ?_, ey, ?_, rfl, hc₁, rfl⟩
    · rcases x with e | e
      · exact e.elim0
      · obtain rfl : q = e := Fin.ext (hq.trans (zero_add _))
        rfl
    · rw [Fin.sum_univ_one, one_smul]
      rfl
    · simp only [Fin.sum_univ_one, one_mul]
      exact ey₁

end KhovanovStudies.LasagnaAlgebra

end
