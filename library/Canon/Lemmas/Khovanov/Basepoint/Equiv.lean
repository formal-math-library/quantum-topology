/-
Khovanov homology with the actions of marked arcs: matrices and equivalences.
-/
import Canon.Khovanov.BasepointAction
import Canon.Lemmas.Homology.EquivariantEquiv
import Canon.Lemmas.Khovanov.Incidence
import Canon.Lemmas.Khovanov.WeightedMatch
import Canon.Lemmas.Khovanov.CircleWeight

/-!
# Equivalences of Khovanov homology that intertwine marked arcs

On the generators of the cube of circles Khovanov's differential and multiplication by `x` at an
arc are matrices.  The second one is the weighted relabelling operator for the weight that is `1`
on the arc and `0` elsewhere, so that the matchings of the Reidemeister moves, which respect
weights of circles, apply to it.

## Main definitions and results

* `KhovanovB.khovanovMatrix`, `KhovanovB.markMatrix`: the two matrices.
* `KhovanovB.BasepointEquiv R D D' rel`: the homologies are equivalent so that related arcs act
  alike; `refl`, `symm`, `trans`, `mono`.
* `KhovanovB.BasepointEquiv.exists_linearEquiv`: the isomorphism of the total homologies.
-/

namespace KhovanovB

open Diagram CubeCommutes Cancellation
open ReidemeisterII (Gen)

variable (R : Type*) [CommRing R]

/-- Khovanov's differential of a code as a matrix on the generators of its cube of circles. -/
def khovanovMatrix (D : PD) : Matrix (Gen D.Circle) (Gen D.Circle) R :=
  Matrix.of fun x y => (CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
    (fun c => D.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff x y : R)

/-- The weights of circles of the arc `a`: the circle through `a` has weight `1`. -/
def markWeight (D : PD) (a : D.Edge) (s : D.State) : D.Circle s → ℤ :=
  CircleWeight.circleWeight (D.circleOf s) (Pi.single a 1)

/-- Multiplication by `x` at the arc `a` as a matrix on the generators of the cube of circles. -/
noncomputable def markMatrix (D : PD) (a : D.Edge) : Matrix (Gen D.Circle) (Gen D.Circle) R :=
  Matrix.of fun x y => (WeightedCube.lowerEntry (markWeight D a) x y : R)

variable {R} {D D' D'' : PD}

/-- The circle through the marked arc is the only circle with weight. -/
theorem markWeight_eq (a : D.Edge) (s : D.State) (C : D.Circle s) :
    markWeight D a s C = if D.circleOf s a = C then 1 else 0 := by
  unfold markWeight CircleWeight.circleWeight
  rw [Finset.sum_eq_single a (fun z _ hz => by simp [hz])
    fun h => absurd (Finset.mem_univ a) h, Pi.single_eq_same]

/-- An entry of multiplication by `x` at an arc. -/
theorem lowerEntry_markWeight (a : D.Edge) (x y : Gen D.Circle) :
    WeightedCube.lowerEntry (markWeight D a) x y =
      if x.2 (D.circleOf x.1 a) = false ∧
        y = ⟨x.1, Function.update x.2 (D.circleOf x.1 a) true⟩ then 1 else 0 := by
  classical
  unfold WeightedCube.lowerEntry
  rw [Finset.sum_eq_single (D.circleOf x.1 a)
    (fun C _ hC => by rw [markWeight_eq, if_neg (Ne.symm hC), ite_self])
    fun h => absurd (Finset.mem_univ _) h, markWeight_eq, if_pos rfl]
  convert rfl

/-- The differential on enhanced states, read on the generators of the cube. -/
theorem differential_equivSigma (f : Gen D.Circle → R) :
    differential R D (fun x => f (EnhancedState.equivSigma D x)) = fun y =>
      Matrix.vecMul f (khovanovMatrix R D) (EnhancedState.equivSigma D y) := by
  funext y
  rw [differential_apply, Matrix.vecMul, dotProduct]
  refine Fintype.sum_equiv (EnhancedState.equivSigma D) _ _ fun x => ?_
  rw [incidence_eq_planarCube D.isPlanar]
  rfl

/-- Multiplication by `x` at an arc on enhanced states, read on the generators of the cube. -/
theorem basepointMap_equivSigma (a : D.Edge) (f : Gen D.Circle → R) :
    basepointMap R D a (fun x => f (EnhancedState.equivSigma D x)) = fun y =>
      Matrix.vecMul f (markMatrix R D a) (EnhancedState.equivSigma D y) := by
  classical
  funext y
  obtain ⟨t, g⟩ := y
  rw [basepointMap_apply, Matrix.vecMul, dotProduct]
  dsimp only [EnhancedState.equivSigma, Equiv.coe_fn_mk]
  simp only [markMatrix, Matrix.of_apply, lowerEntry_markWeight]
  rw [Finset.sum_eq_single
    (⟨t, Function.update g (D.circleOf t a) false⟩ : Gen D.Circle) ?_
    fun h => absurd (Finset.mem_univ _) h]
  · by_cases hy : g (D.circleOf t a) = true
    · rw [if_pos hy, if_pos]
      · simp
      · exact ⟨Function.update_self .., by
          rw [Function.update_idem, ← hy, Function.update_eq_self]⟩
    · rw [if_neg hy, if_neg, Int.cast_zero, mul_zero]
      rintro ⟨-, hg⟩
      refine hy ?_
      have := eq_of_heq (Sigma.mk.inj hg).2
      rw [this, Function.update_self]
  · rintro ⟨s, l⟩ - hne
    rw [if_neg, Int.cast_zero, mul_zero]
    rintro ⟨hl, hg⟩
    obtain ⟨rfl, hg'⟩ := Sigma.mk.inj hg
    obtain rfl := eq_of_heq hg'
    refine hne ?_
    simp only at hl ⊢
    rw [Function.update_idem, ← hl, Function.update_eq_self]

/-- Multiplication by `x` at an arc commutes with the differential. -/
theorem markMatrix_comm (a : D.Edge) :
    markMatrix R D a * khovanovMatrix R D = khovanovMatrix R D * markMatrix R D a := by
  refine Matrix.ext_iff_vecMul.2 fun f => ?_
  rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
  have h := differential_basepointMap R D a fun x => f (EnhancedState.equivSigma D x)
  rw [basepointMap_equivSigma, differential_equivSigma, differential_equivSigma,
    basepointMap_equivSigma] at h
  funext z
  obtain ⟨y, rfl⟩ := (EnhancedState.equivSigma D).surjective z
  exact congrFun h y

/-- Multiplication by `x` at an arc respects Khovanov homology. -/
theorem respectsHomology_markMatrix (a : D.Edge) :
    RespectsHomology (khovanovMatrix R D).vecMulLinear (markMatrix R D a).vecMulLinear :=
  respectsHomology_of_comm 1 (fun x => by
    rw [one_smul]
    show Matrix.vecMul (Matrix.vecMul x _) _ = Matrix.vecMul (Matrix.vecMul x _) _
    rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, markMatrix_comm]) isUnit_one

variable (R) in
/-- The Khovanov homologies of `D` and `D'` are equivalent by chain maps that intertwine the
actions of any two related arcs. -/
def BasepointEquiv (D D' : PD) (rel : D.Edge → D'.Edge → Prop) : Prop :=
  HomologyEquivOver (khovanovMatrix R D).vecMulLinear (fun _ => ())
    (fun j : {p : D.Edge × D'.Edge // rel p.1 p.2} => (markMatrix R D j.1.1).vecMulLinear)
    (khovanovMatrix R D').vecMulLinear (fun _ => ())
    fun j => (markMatrix R D' j.1.2).vecMulLinear

namespace BasepointEquiv

variable {rel : D.Edge → D'.Edge → Prop} {rel' : D'.Edge → D''.Edge → Prop}

/-- Fewer pairs of arcs are intertwined as well. -/
theorem mono (h : BasepointEquiv R D D' rel) {rel₁ : D.Edge → D'.Edge → Prop}
    (hle : ∀ a b, rel₁ a b → rel a b) : BasepointEquiv R D D' rel₁ := by
  obtain ⟨f, g, hf, hg, hgf, hfg, hF, hG, hj⟩ := h
  exact ⟨f, g, hf, hg, hgf, hfg, hF, hG, fun j => hj ⟨j.1, hle _ _ j.2⟩⟩

/-- Every code is equivalent to itself, equal arcs acting alike. -/
theorem refl (R : Type*) [CommRing R] (D : PD) : BasepointEquiv R D D (· = ·) :=
  ⟨LinearMap.id, LinearMap.id, fun _ => rfl, fun _ => rfl, fun z _ => by simp,
    fun z _ => by simp, fun _ _ h => h, fun _ _ h => h, fun j z _ => by simp [j.2]⟩

/-- The relation is symmetric. -/
theorem symm (h : BasepointEquiv R D D' rel) : BasepointEquiv R D' D fun b a => rel a b := by
  have key := HomologyEquivOver.symm h (fun j => respectsHomology_markMatrix j.1.1)
    fun j => respectsHomology_markMatrix j.1.2
  obtain ⟨f, g, hf, hg, hgf, hfg, hF, hG, hj⟩ := key
  exact ⟨f, g, hf, hg, hgf, hfg, hF, hG, fun j => hj ⟨(j.1.2, j.1.1), j.2⟩⟩

/-- The relation is transitive, through the arcs of the middle code. -/
theorem trans (h : BasepointEquiv R D D' rel) (h' : BasepointEquiv R D' D'' rel') :
    BasepointEquiv R D D'' fun a c => ∃ b, rel a b ∧ rel' b c := by
  obtain ⟨f, g, hf, hg, hgf, hfg, hF, hG, hj⟩ := h
  obtain ⟨f', g', hf', hg', hgf', hfg', hF', hG', hj'⟩ := h'
  have h₁ : HomologyEquivOver (khovanovMatrix R D).vecMulLinear (fun _ => ())
      (fun j : {p : D.Edge × D''.Edge // ∃ b, rel p.1 b ∧ rel' b p.2} =>
        (markMatrix R D j.1.1).vecMulLinear)
      (khovanovMatrix R D').vecMulLinear (fun _ => ())
      fun j => (markMatrix R D' j.2.choose).vecMulLinear :=
    ⟨f, g, hf, hg, hgf, hfg, hF, hG, fun j => hj ⟨(j.1.1, j.2.choose), j.2.choose_spec.1⟩⟩
  exact h₁.trans ⟨f', g', hf', hg', hgf', hfg', hF', hG',
    fun j => hj' ⟨(j.2.choose, j.1.2), j.2.choose_spec.2⟩⟩

/-- The chains on the enhanced states are the functions on the generators of the cube. -/
def chainsEquiv (R : Type*) [CommRing R] (D : PD) :
    (EnhancedState D → R) ≃ₗ[R] (Gen D.Circle → R) :=
  LinearEquiv.funCongrLeft R R (EnhancedState.equivSigma D).symm

/-- The differentials agree under the identification of the chains. -/
theorem chainsEquiv_differential (f : EnhancedState D → R) :
    chainsEquiv R D (differential R D f) =
      (khovanovMatrix R D).vecMulLinear (chainsEquiv R D f) := by
  funext z
  have h := congrFun (differential_equivSigma (R := R) (chainsEquiv R D f))
    ((EnhancedState.equivSigma D).symm z)
  simp only [chainsEquiv, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
    Equiv.symm_apply_apply, Equiv.apply_symm_apply] at h ⊢
  exact h

/-- Multiplications by `x` agree under the identification of the chains. -/
theorem chainsEquiv_basepointMap (a : D.Edge) (f : EnhancedState D → R) :
    chainsEquiv R D (basepointMap R D a f) =
      (markMatrix R D a).vecMulLinear (chainsEquiv R D f) := by
  funext z
  have h := congrFun (basepointMap_equivSigma (R := R) a (chainsEquiv R D f))
    ((EnhancedState.equivSigma D).symm z)
  simp only [chainsEquiv, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
    Equiv.symm_apply_apply, Equiv.apply_symm_apply] at h ⊢
  exact h

/-- **The isomorphism of total homologies** intertwines the actions of related arcs. -/
theorem exists_linearEquiv (h : BasepointEquiv R D D' rel) :
    ∃ Φ : TotalHomology R D ≃ₗ[R] TotalHomology R D', ∀ a b, rel a b → ∀ z,
      Φ (basepointAction R D a z) = basepointAction R D' b (Φ z) := by
  obtain ⟨f, g, hf, hg, hgf, hfg, -, -, hj⟩ := h
  let φ := chainsEquiv R D
  let φ' := chainsEquiv R D'
  let F : (EnhancedState D → R) →ₗ[R] (EnhancedState D' → R) :=
    φ'.symm.toLinearMap ∘ₗ f ∘ₗ φ.toLinearMap
  let G : (EnhancedState D' → R) →ₗ[R] (EnhancedState D → R) :=
    φ.symm.toLinearMap ∘ₗ g ∘ₗ φ'.toLinearMap
  have hd : ∀ x, φ (differential R D x) = (khovanovMatrix R D).vecMulLinear (φ x) :=
    chainsEquiv_differential
  have hd' : ∀ x, φ' (differential R D' x) = (khovanovMatrix R D').vecMulLinear (φ' x) :=
    chainsEquiv_differential
  have hF : ∀ x, F (differential R D x) = differential R D' (F x) := fun x => φ'.injective <| by
    simp only [F, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, hd,
      hd', hf]
  have hG : ∀ x, G (differential R D' x) = differential R D (G x) := fun x => φ.injective <| by
    simp only [G, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, hd,
      hd', hg]
  refine ⟨homologyEquiv (differential R D) (differential R D) (differential R D')
    (differential R D') F G (fun x hx => by rw [← hF, hx, map_zero])
    (fun a => LinearMap.mem_range.2 ⟨F a, (hF a).symm⟩)
    (fun y hy => by rw [← hG, hy, map_zero])
    (fun a => LinearMap.mem_range.2 ⟨G a, (hG a).symm⟩)
    (fun x hx => ?_) (fun x hx => ?_), fun a b hab z => ?_⟩
  · obtain ⟨u, hu⟩ := hgf (φ x) (by rw [← hd, hx, map_zero])
    refine ⟨φ.symm u, φ.injective ?_⟩
    simp only [G, F, LinearMap.comp_apply, LinearEquiv.coe_coe, map_sub, hd,
      LinearEquiv.apply_symm_apply, hu]
  · obtain ⟨u, hu⟩ := hfg (φ' x) (by rw [← hd', hx, map_zero])
    refine ⟨φ'.symm u, φ'.injective ?_⟩
    simp only [G, F, LinearMap.comp_apply, LinearEquiv.coe_coe, map_sub, hd',
      LinearEquiv.apply_symm_apply, hu]
  · obtain ⟨⟨w, hw⟩, rfl⟩ := TotalHomology.mk_surjective R D z
    show (Submodule.Quotient.mk ⟨F (basepointMap R D a w), _⟩ : TotalHomology R D') =
      Submodule.Quotient.mk ⟨basepointMap R D' b (F w), _⟩
    refine (Submodule.Quotient.eq _).2 ?_
    show F (basepointMap R D a w) - basepointMap R D' b (F w) ∈
      LinearMap.range (differential R D')
    obtain ⟨u, hu⟩ := hj ⟨(a, b), hab⟩ (φ w) (by rw [← hd, LinearMap.mem_ker.1 hw, map_zero])
    refine ⟨φ'.symm u, φ'.injective ?_⟩
    simp only [F, LinearMap.comp_apply, LinearEquiv.coe_coe, map_sub, hd',
      LinearEquiv.apply_symm_apply, φ, φ', chainsEquiv_basepointMap, hu]

end BasepointEquiv

end KhovanovB
