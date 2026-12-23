/-
Modules over the twisted quantum double from sector data.
-/
import Canon.Lemmas.Links.TwistedDouble.InducedCriterion
import Canon.Lemmas.Links.TwistedDouble.LineRep
import Canon.Lemmas.TensorCat.MignardSchauenburg.Sector
import Canon.Published.TwistedDouble.CenterModule

/-!
# Modules over the twisted quantum double from sector data

A sector datum consists of a graded basis, with degrees in a finite group `G`, and a representation
`N` of `G` by matrices that moves degrees by conjugation. For every 3-cocycle `ω` inflated from a
cyclic quotient it gives an object of the Drinfeld centre of `Vec_G^ω`, and so a module over the
twisted quantum double `D^ω G`. This file describes the module as an induced module.

## Main definitions

* `Published.TwistedDouble.sectorIsoLine`: if the degrees are the conjugates of the degree `g` of a
  basis vector `i₀`, which no other has, then the module is induced from the projective
  representation of dimension one of the centralizer of `g` in which `c` acts as a root of unity
  times `N c i₀ i₀`.
* `Published.TwistedDouble.sectorIsoUnit`: if all degrees are `1`, then the module is induced from
  `N`.
-/

open CategoryTheory groupCohomology RepresentationTheory TwistedQuantumDouble
open TensorCat.MignardSchauenburg

noncomputable section

namespace Published.TwistedDouble

section Center

variable {k : Type} [Field k] {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {ω : mulCocycles₃ G kˣ} (hω : IsNormalizedMulCocycle₃ fun a b c => ω.1 a b c)
  (X : TensorCat.DrinfeldCenter (TensorCat.VecG k ω))

/-- The projection to the component of degree `g` of the module of a central object keeps the values
at the basis vectors of degree `g`. -/
theorem proj_centerModule (g : G) (v : (space X).ι → k) (i : (space X).ι) :
    (centerModule hω X).proj g v i = if (space X).deg i = g then v i else 0 := by
  refine (centerModule_op hω X g 1 v i).trans ?_
  rw [exchange_one_eq_one hω, Matrix.one_mulVec]

variable {X}

/-- The component of degree `g` of the module of a central object consists of the functions that
vanish at the basis vectors of other degrees. -/
theorem mem_component_centerModule {g : G} {v : (space X).ι → k} :
    v ∈ component (centerModule hω X) g ↔ ∀ i, (space X).deg i ≠ g → v i = 0 := by
  refine (mem_component (X := centerModule hω X)).trans
    ⟨fun h i hi => ?_, fun h => funext fun i => ?_⟩
  · exact (congrFun h i).symm.trans ((proj_centerModule hω X g v i).trans (if_neg hi))
  · refine (proj_centerModule hω X g v i).trans ?_
    split_ifs with hi
    · rfl
    · exact (h i hi).symm

/-- The degrees of the nonzero components of the module of a central object are the degrees of its
basis vectors. -/
theorem exists_deg_eq_of_component_ne_bot {g : G} (h : component (centerModule hω X) g ≠ ⊥) :
    ∃ i, (space X).deg i = g := by
  obtain ⟨v, hv, h0⟩ := (Submodule.ne_bot_iff _).1 h
  by_contra! hg
  exact h0 (funext fun i => (mem_component_centerModule hω).1 hv i (hg i))

end Center

variable {p : ℕ} [NeZero p] {G : Type} [Group G] {π : G →* Multiplicative (ZMod p)} (S : Sector π)
  {u : ℕ}

/-- The half-braiding of the central object of a sector datum with the line of degree `x` is given
by the matrix of `x`, times a root of unity. -/
theorem exchange_sector (x : G) (i j : S.ι) :
    exchange (S.obj u) x i j = (Sector.phase u S.k x π : ℂ) * S.N x i j :=
  S.centerLineMat_obj u x i j

variable [Fintype G] [DecidableEq G]
  (hω : IsNormalizedMulCocycle₃ fun a b c => (inflCocycle π u).1 a b c)

/-- The action of a basis element of the twisted quantum double on the module of a sector datum. -/
theorem op_sector (g x : G) (v : S.ι → ℂ) (i : S.ι) :
    (centerModule hω (S.obj u)).op g x v i =
      if S.deg i = g then (Sector.phase u S.k x π : ℂ) * ∑ j, S.N x i j * v j else 0 := by
  refine (centerModule_op hω (S.obj u) g x v i).trans (if_congr Iff.rfl ?_ rfl)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (congrArg (· * v j) (exchange_sector S x i j)).trans (mul_assoc _ _ _)

section Line

variable {S} {i₀ : S.ι} (h₀ : ∀ i, S.deg i = S.deg i₀ → i = i₀)
  {μ : Subgroup.centralizer {S.deg i₀} → ℂˣ}
  (hμ : ∀ c, (μ c : ℂ) = (Sector.phase u S.k (c : G) π : ℂ) * S.N c i₀ i₀)

include h₀ in
omit [NeZero p] [Fintype G] [DecidableEq G] in
/-- If no other basis vector has the degree of `i₀`, then the matrix of an element of the
centralizer of this degree has no entry off the diagonal in the row of `i₀`. -/
theorem N_eq_zero_of_ne (c : Subgroup.centralizer {S.deg i₀}) {j : S.ι} (hj : j ≠ i₀) :
    S.N c i₀ j = 0 :=
  S.N_deg c i₀ j fun h => hj (h₀ j (mul_left_cancel
    (h.symm.trans (Subgroup.mem_centralizer_singleton_iff.1 c.2).symm)))

include h₀ in
omit [NeZero p] [Fintype G] [DecidableEq G] in
/-- The action of an element of the centralizer, at the basis vector `i₀`. -/
theorem sum_N_mul (c : Subgroup.centralizer {S.deg i₀}) (v : S.ι → ℂ) :
    ∑ j, S.N c i₀ j * v j = S.N c i₀ i₀ * v i₀ :=
  Finset.sum_eq_single i₀ (fun _ _ hj => mul_eq_zero_of_left (N_eq_zero_of_ne h₀ c hj) _)
    fun h => absurd (Finset.mem_univ _) h

include h₀ hμ in
omit [Fintype G] [DecidableEq G] in
/-- The scalars of the only basis vector of a degree multiply with the 2-cocycle of the degree. -/
theorem mul_eq_stabilizerCocycle_mul (x y : Subgroup.centralizer {S.deg i₀}) :
    μ x * μ y = stabilizerCocycle (onTriples (inflCocycle π u)) (S.deg i₀) x y * μ (x * y) := by
  have hE (c : Subgroup.centralizer {S.deg i₀}) : exchange (S.obj u) c i₀ i₀ = μ c :=
    (exchange_sector S c i₀ i₀).trans (hμ c).symm
  have hx (j : S.ι) (hj : j ≠ i₀) : exchange (S.obj u) x i₀ j = 0 :=
    (exchange_sector S x i₀ j).trans (mul_eq_zero_of_right _ (N_eq_zero_of_ne h₀ x hj))
  have h := (theta_mul_exchange (S.obj u) x y i₀ i₀).trans (Finset.sum_eq_single i₀
    (fun j _ hj => mul_eq_zero_of_left (hx j hj) _) fun h => absurd (Finset.mem_univ _) h)
  rw [hE, hE, ← Subgroup.coe_mul, hE] at h
  rw [← theta_eq_stabilizerCocycle]
  exact Units.ext (h.symm.trans (Units.val_mul _ _).symm)

include h₀ in
/-- If no other basis vector has the degree of `i₀`, then the component of this degree has dimension
one: a vector is determined by its value at `i₀`. -/
def componentEquiv : component (centerModule hω (S.obj u)) (S.deg i₀) ≃ₗ[ℂ] ℂ where
  toFun v := (v.1 : S.ι → ℂ) i₀
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ⟨(Pi.single i₀ c : S.ι → ℂ), (mem_component_centerModule hω).2 fun i hi =>
    Pi.single_eq_of_ne (M := fun _ : S.ι => ℂ) (fun h => hi (congrArg S.deg h)) c⟩
  left_inv v := Subtype.ext (funext fun i : S.ι => by
    by_cases hi : i = i₀
    · rw [hi]
      exact Pi.single_eq_same (M := fun _ : S.ι => ℂ) i₀ _
    · exact (Pi.single_eq_of_ne (M := fun _ : S.ι => ℂ) hi _).trans
        ((mem_component_centerModule hω).1 v.2 i fun h => hi (h₀ i h)).symm)
  right_inv c := Pi.single_eq_same (M := fun _ : S.ι => ℂ) i₀ c

/-- If no other basis vector has the degree of `i₀`, then the component of this degree is a
projective representation of dimension one. -/
def stabilizerRepIsoLineRep :
    stabilizerRep (centerModule hω (S.obj u)) (S.deg i₀) ≅
      lineRep μ (mul_eq_stabilizerCocycle_mul h₀ hμ) :=
  projIsoMk (X := stabilizerRep (centerModule hω (S.obj u)) (S.deg i₀))
    (componentEquiv hω h₀) fun c v => by
      refine (op_sector S hω (S.deg i₀) c v.1 i₀).trans ((if_pos rfl).trans ?_)
      refine (congrArg (_ * ·) (sum_N_mul h₀ c v.1)).trans ((mul_assoc _ _ _).symm.trans ?_)
      exact congrArg (· * (v.1 : S.ι → ℂ) i₀) (hμ c).symm

/-- If the degrees of a sector datum are the conjugates of the degree of `i₀`, which no other basis
vector has, then its module is induced from a projective representation of dimension one of the
centralizer of this degree. -/
def sectorIsoLine (hdeg : ∀ i, IsConj (S.deg i₀) (S.deg i)) :
    centerModule hω (S.obj u) ≅
      inducedModule (S.deg i₀) (lineRep μ (mul_eq_stabilizerCocycle_mul h₀ hμ)) hω :=
  isoInduced _ (fun a ha => by
    obtain ⟨i, rfl⟩ := exists_deg_eq_of_component_ne_bot hω ha
    exact hdeg i) (stabilizerRepIsoLineRep hω h₀ hμ)

end Line

section DegreeOne

omit [Fintype G] [DecidableEq G] in
/-- The 2-cocycle of the identity is trivial. -/
theorem stabilizerCocycle_one {k : Type*} [CommRing k] {ω : G × G × G → kˣ}
    (hω : IsNormalizedMulCocycle₃ fun a b c => ω (a, b, c)) (x y : Subgroup.centralizer {(1 : G)}) :
    stabilizerCocycle ω 1 x y = 1 := by
  rw [stabilizerCocycle, omega_one_left hω, omega_one_mid hω, omega_one_right hω, inv_one, one_mul,
    one_mul]

/-- The representation of a sector datum as a projective representation of the centralizer of the
identity. -/
def unitRep : TwistedFDRep.Obj.{0, 0, 0} ℂ (Subgroup.centralizer {(1 : G)})
    (stabilizerCocycle (onTriples (inflCocycle π u)) 1) :=
  .mk (S.ι → ℂ) (fun c =>
    { val := Matrix.mulVecLin (S.N c)
      inv := Matrix.mulVecLin (S.N (c : G)⁻¹)
      val_inv := by
        rw [Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, ← map_mul, mul_inv_cancel, map_one,
          Matrix.mulVecLin_one]
        rfl
      inv_val := by
        rw [Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, ← map_mul, inv_mul_cancel, map_one,
          Matrix.mulVecLin_one]
        rfl })
    fun c d => by
      rw [stabilizerCocycle_one hω, Units.val_one, one_smul]
      change Matrix.mulVecLin (S.N c) ∘ₗ Matrix.mulVecLin (S.N d) = Matrix.mulVecLin (S.N (c * d))
      rw [← Matrix.mulVecLin_mul, ← map_mul]

variable {S} (h₁ : ∀ i, S.deg i = 1)

include h₁ in
/-- If all degrees of a sector datum are `1`, then the component of degree `1` of its module is its
representation. -/
def stabilizerRepIsoUnitRep :
    stabilizerRep (centerModule hω (S.obj u)) 1 ≅ unitRep S hω :=
  projIsoMk (X := stabilizerRep (centerModule hω (S.obj u)) 1)
    (LinearEquiv.ofTop (component (centerModule hω (S.obj u)) 1) (eq_top_iff.2 fun _ _ =>
      (mem_component_centerModule hω).2 fun i hi => absurd (h₁ i) hi)) fun c v => by
        refine funext fun i : S.ι => (op_sector S hω 1 c v.1 i).trans ((if_pos (h₁ i)).trans ?_)
        have hk : S.k = 0 := by rw [← S.map_deg i, h₁, map_one]; rfl
        rw [hk, Sector.phase_zero, Units.val_one, one_mul]
        rfl

/-- If all degrees of a sector datum are `1`, then its module is induced from its representation, as
a projective representation of the centralizer of `1`. -/
def sectorIsoUnit : centerModule hω (S.obj u) ≅ inducedModule 1 (unitRep S hω) hω :=
  isoInduced _ (fun a ha => by
    obtain ⟨i, hi⟩ := exists_deg_eq_of_component_ne_bot hω ha
    exact isConj_iff.2 ⟨1, by rw [one_mul, inv_one, mul_one]; exact (h₁ i).symm.trans hi⟩)
    (stabilizerRepIsoUnitRep hω h₁)

end DegreeOne

end Published.TwistedDouble
