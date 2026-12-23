/-
The Fock–Rosly bracket is given by the bivector of the derivatives along the gauge action.
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.RingTheory.Derivation.Basic
import Canon.Lemmas.FockRosly.HandleBivector

/-!
# The bivector of the Fock–Rosly bracket

`Combinatorics.CiliatedGraph.IsFockRoslyBracket` prescribes the brackets of matrix entries. For a
linear algebraic group `G` this file proves that these are the brackets of the Fock–Rosly bivector
for all functions of graph connections. The fields of the bivector are the derivatives of functions
along the action of the gauge group `f ↦ f (h(target)⁻¹ U h(source))` at one half-edge.

## Main results

* `Combinatorics.CiliatedGraph.exists_velocity`: the velocity of an edge that moves at one end is a
  derivation of `O(G^E)`.
* `Combinatorics.CiliatedGraph.isFockRoslyBracket_iff_bivector`: the bracket is the bivector's.
-/

open TensorProduct Combinatorics LinearAlgebraicGroup Function
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace Combinatorics.CiliatedGraph

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)} {E : Type*}

/-- A regular function on `GL n ℂ`, as a function of one factor of `G^E`. -/
def factorHom (G : Subgroup (GL n ℂ)) (e : E) :
    regularFunctions n ℂ →ₐ[ℂ] powerRegularFunctions G E :=
  AlgHom.codRestrict (AlgHom.pi fun g : E → G =>
    (Pi.evalAlgHom ℂ (fun _ : GL n ℂ => ℂ) (g e)).comp (regularFunctions n ℂ).val)
      _ fun p => Algebra.subset_adjoin ⟨(e, p), rfl⟩

/-- Derivations of `O(G^E)` with the same values on matrix entries are equal. -/
theorem derivation_ext {D D' : Derivation ℂ (powerRegularFunctions G E) (powerRegularFunctions G E)}
    (h : ∀ e i j, D (entryFun G e i j) = D' (entryFun G e i j)) : D = D' := by
  refine Derivation.ext_of_adjoin_eq_top _ Algebra.adjoin_adjoin_coe_preimage ?_
  rintro a ⟨⟨e, p⟩, ha⟩
  obtain rfl : factorHom G e p = a := Subtype.ext ha
  let T : Set (regularFunctions n ℂ) := Subtype.val ⁻¹'
    (Set.range (fun (p : n × n) (g : GL n ℂ) => (g : Matrix n n ℂ) p.1 p.2) ∪
      {fun g : GL n ℂ => ((g : Matrix n n ℂ).det)⁻¹})
  have hT : Algebra.adjoin ℂ T = ⊤ := Algebra.adjoin_adjoin_coe_preimage
  have hp : factorHom G e p ∈ Algebra.adjoin ℂ (factorHom G e '' T) := by
    rw [← AlgHom.map_adjoin, hT]
    exact ⟨p, Algebra.mem_top, rfl⟩
  refine Derivation.eqOn_adjoin ?_ hp
  rintro _ ⟨⟨q, hq⟩, ⟨⟨i, j⟩, rfl⟩ | rfl, rfl⟩
  · exact h e i j
  · let d : powerRegularFunctions G E :=
      ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) • ∏ i, entryFun G e (σ i) i
    let W : Subalgebra ℂ (powerRegularFunctions G E) :=
      Algebra.adjoin ℂ (Set.range fun q : n × n => entryFun G e q.1 q.2)
    have hm : d ∈ W := sum_mem fun σ _ => W.smul_mem (prod_mem fun i _ =>
      Algebra.subset_adjoin ⟨(σ i, i), rfl⟩) _
    have hd : D d = D' d := Derivation.eqOn_adjoin (by rintro _ ⟨q, rfl⟩; exact h e q.1 q.2) hm
    have hvd : factorHom G e ⟨_, hq⟩ * d = 1 := Subtype.ext (funext fun g => by
      have e₁ : d.1 g = ((g e : GL n ℂ) : Matrix n n ℂ).det := by
        simp [d, Matrix.det_apply', entryFun, Finset.sum_apply, Finset.prod_apply]
      change (((g e : GL n ℂ) : Matrix n n ℂ).det)⁻¹ * d.1 g = 1
      rw [e₁]
      exact inv_mul_cancel₀ ((Matrix.isUnit_iff_isUnit_det _).mp (g e : GL n ℂ).isUnit).ne_zero)
    rw [D.leibniz_of_mul_eq_one hvd, D'.leibniz_of_mul_eq_one hvd, hd]

/-- The element `k` moves the element `u` of an edge at one of its ends: to `u k` at the source, for
`false`, and to `k⁻¹ u` at the target, for `true`. -/
def moveEnd {K : Type*} [Group K] (b : Bool) (k u : K) : K := if b then k⁻¹ * u else u * k

theorem coe_moveEnd (b : Bool) (k u : G) :
    ((moveEnd b k u : G) : GL n ℂ) = moveEnd b (k : GL n ℂ) (u : GL n ℂ) := by
  cases b <;> simp [moveEnd]

theorem moveEnd_one {K : Type*} [Group K] (b : Bool) (u : K) : moveEnd b 1 u = u := by
  cases b <;> simp [moveEnd]

/-- The matrix entries move with the velocity `endField`. -/
theorem hasDerivAt_moveEnd (b : Bool) {X : lieAlgebra G} {γ : ℝ → GL n ℂ}
    (hγ : ∀ t, (γ t : Matrix n n ℂ) = NormedSpace.exp (t • (X : Matrix n n ℂ))) (u : GL n ℂ)
    (i j : n) : HasDerivAt (fun t => ((moveEnd b (γ t) u : GL n ℂ) : Matrix n n ℂ) i j)
      (endField G b (u : Matrix n n ℂ) i j X) 0 := by
  have key : ∀ (Y L R : Matrix n n ℂ), HasDerivAt
      (fun t : ℝ => (L * NormedSpace.exp (t • Y) * R) i j) ((L * Y * R) i j) 0 := fun Y L R => by
    have h := ((hasDerivAt_exp_smul_const Y (0 : ℝ)).const_mul L).mul_const R
    rw [zero_smul, NormedSpace.exp_zero, one_mul] at h
    exact ((Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) h)
  cases b
  · have h := key X u 1
    simpa [moveEnd, hγ, endField] using h
  · have h := key (-X) 1 u
    have e : ∀ t, (((γ t)⁻¹ : GL n ℂ) : Matrix n n ℂ) = NormedSpace.exp (t • -(X : Matrix n n ℂ)) :=
      fun t => by
        rw [Matrix.coe_units_inv, hγ, smul_neg, Matrix.exp_neg]
    simpa [moveEnd, e, endField] using h

/-- The regular functions with regular derivatives along a family of curves. -/
def smoothAlong (c : GL n ℂ → ℝ → GL n ℂ) (h₀ : ∀ u, c u 0 = u) :
    Subalgebra ℂ (GL n ℂ → ℂ) where
  carrier := {p | p ∈ regularFunctions n ℂ ∧
    ∃ q ∈ regularFunctions n ℂ, ∀ u, HasDerivAt (fun t => p (c u t)) (q u) 0}
  algebraMap_mem' z := ⟨algebraMap_mem _ z, 0, zero_mem _, fun u => hasDerivAt_const 0 z⟩
  add_mem' := fun ⟨hp, q, hq, h⟩ ⟨hp', q', hq', h'⟩ =>
    ⟨add_mem hp hp', q + q', add_mem hq hq', fun u => (h u).add (h' u)⟩
  mul_mem' := fun {p p'} ⟨hp, q, hq, h⟩ ⟨hp', q', hq', h'⟩ =>
    ⟨mul_mem hp hp', q * p' + p * q', add_mem (mul_mem hq hp') (mul_mem hp hq'), fun u => by
      simpa only [h₀] using! (h u).mul (h' u)⟩

/-- A regular function on `GL n ℂ` has regular derivatives along a family of curves if the matrix
entries have. -/
theorem regularFunctions_le_smoothAlong (c : GL n ℂ → ℝ → GL n ℂ) (h₀ : ∀ u, c u 0 = u)
    (hc : ∀ i j, ∃ q ∈ regularFunctions n ℂ, ∀ u,
      HasDerivAt (fun t => ((c u t : GL n ℂ) : Matrix n n ℂ) i j) (q u) 0) :
    regularFunctions n ℂ ≤ smoothAlong c h₀ := by
  have hentry : ∀ i j, (fun g : GL n ℂ => (g : Matrix n n ℂ) i j) ∈ smoothAlong c h₀ := fun i j =>
    ⟨Algebra.subset_adjoin (Or.inl ⟨(i, j), rfl⟩), hc i j⟩
  have hdet : (fun g : GL n ℂ => (g : Matrix n n ℂ).det) ∈ smoothAlong c h₀ := by
    have e : (fun g : GL n ℂ => (g : Matrix n n ℂ).det) = ∑ σ : Equiv.Perm n,
        ((Equiv.Perm.sign σ : ℤ) : ℂ) • ∏ i, fun g : GL n ℂ => (g : Matrix n n ℂ) (σ i) i := by
      funext g
      simp [Matrix.det_apply', Finset.sum_apply, Finset.prod_apply]
    rw [e]
    exact sum_mem fun σ _ => Subalgebra.smul_mem _ (prod_mem fun i _ => hentry _ _) _
  refine Algebra.adjoin_le ?_
  rintro p (⟨⟨i, j⟩, rfl⟩ | rfl)
  · exact hentry i j
  · have hv : (fun g : GL n ℂ => ((g : Matrix n n ℂ).det)⁻¹) ∈ regularFunctions n ℂ :=
      Algebra.subset_adjoin (Or.inr rfl)
    obtain ⟨-, q, hq, h⟩ := hdet
    refine ⟨hv, fun u => -q u * ((u : Matrix n n ℂ).det)⁻¹ * ((u : Matrix n n ℂ).det)⁻¹,
      mul_mem (mul_mem (neg_mem hq) hv) hv, fun u => ?_⟩
    have hu : ((c u 0 : GL n ℂ) : Matrix n n ℂ).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).mp (c u 0 : GL n ℂ).isUnit).ne_zero
    refine (HasDerivAt.inv (h u) hu).congr_deriv ?_
    simp only [h₀]
    field_simp

/-- The velocity of a matrix entry is a regular function. -/
theorem endField_mem (b : Bool) (i j : n) (X : lieAlgebra G) :
    (fun u : GL n ℂ => endField G b (u : Matrix n n ℂ) i j X) ∈ regularFunctions n ℂ := by
  have h : ∀ k l, (fun u : GL n ℂ => (u : Matrix n n ℂ) k l) ∈ regularFunctions n ℂ :=
    fun k l => Algebra.subset_adjoin (Or.inl ⟨(k, l), rfl⟩)
  cases b
  · have e : (fun u : GL n ℂ => endField G false (u : Matrix n n ℂ) i j X) =
        ∑ k, (X : Matrix n n ℂ) k j • fun u : GL n ℂ => (u : Matrix n n ℂ) i k := by
      funext u
      simp [endField, Matrix.mul_apply, mul_comm]
    rw [e]
    exact sum_mem fun k _ => Subalgebra.smul_mem _ (h i k) _
  · have e : (fun u : GL n ℂ => endField G true (u : Matrix n n ℂ) i j X) =
        -∑ k, (X : Matrix n n ℂ) i k • fun u : GL n ℂ => (u : Matrix n n ℂ) k j := by
      funext u
      simp [endField, Matrix.mul_apply]
    rw [e]
    exact neg_mem (sum_mem fun k _ => Subalgebra.smul_mem _ (h k j) _)

/-- A one-parameter group of `G` that moves one edge at one of its ends has a derivation of `O(G^E)`
for its velocity. -/
theorem exists_velocity [DecidableEq E] (e : E) (b : Bool) {X : lieAlgebra G} {γ : ℝ → G}
    (hγ : ∀ t, ((γ t : GL n ℂ) : Matrix n n ℂ) = NormedSpace.exp (t • (X : Matrix n n ℂ))) :
    ∃ D : Derivation ℂ (powerRegularFunctions G E) (powerRegularFunctions G E),
      ∀ a g, HasDerivAt (fun t => a.1 (update g e (moveEnd b (γ t) (g e)))) ((D a).1 g) 0 := by
  have h₀ : γ 0 = 1 := Subtype.ext (Units.ext (by simpa using hγ 0))
  have hex : ∀ a : powerRegularFunctions G E, ∃ a' : powerRegularFunctions G E,
      ∀ g, HasDerivAt (fun t => a.1 (update g e (moveEnd b (γ t) (g e)))) (a'.1 g) 0 := by
    rintro ⟨a, ha⟩
    induction ha using Algebra.adjoin_induction with
    | algebraMap z => exact ⟨0, fun g => hasDerivAt_const 0 z⟩
    | add p p' hp hp' h h' =>
      obtain ⟨q, h⟩ := h
      obtain ⟨q', h'⟩ := h'
      exact ⟨q + q', fun g => (h g).add (h' g)⟩
    | mul p p' hp hp' h h' =>
      obtain ⟨q, h⟩ := h
      obtain ⟨q', h'⟩ := h'
      refine ⟨q * ⟨p', hp'⟩ + ⟨p, hp⟩ * q', fun g => ?_⟩
      simpa only [h₀, moveEnd_one, update_eq_self] using! (h g).mul (h' g)
    | mem a ha =>
      obtain ⟨⟨e', p⟩, rfl⟩ := ha
      by_cases he : e' = e
      · subst he
        obtain ⟨-, q, hq, h⟩ := regularFunctions_le_smoothAlong
          (fun u t => moveEnd b (γ t : GL n ℂ) u)
          (fun u => by simp [h₀, moveEnd_one]) (fun i j => ⟨_, endField_mem b i j X,
            fun u => hasDerivAt_moveEnd b hγ u i j⟩) p.2
        refine ⟨⟨fun g => q (g e'), Algebra.subset_adjoin ⟨(e', ⟨q, hq⟩), rfl⟩⟩, fun g => ?_⟩
        simpa only [update_self, coe_moveEnd] using h (g e')
      · exact ⟨0, fun g => by simpa [he] using hasDerivAt_const (0 : ℝ) _⟩
  choose D hD using hex
  have hu : ∀ {a : powerRegularFunctions G E} {a' : powerRegularFunctions G E},
      (∀ g, HasDerivAt (fun t => a.1 (update g e (moveEnd b (γ t) (g e)))) (a'.1 g) 0) → D a = a' :=
    fun h => Subtype.ext (funext fun g => (hD _ g).unique (h g))
  refine ⟨Derivation.mk'
    { toFun := D
      map_add' := fun a a' => hu fun g => (hD a g).add (hD a' g)
      map_smul' := fun z a => hu fun g => (hD a g).const_mul z } fun a a' => hu fun g => ?_, hD⟩
  refine ((hD a g).mul (hD a' g)).congr_deriv ?_
  change (D a).1 g * a'.1 (update g e (moveEnd b (γ 0) (g e))) +
    a.1 (update g e (moveEnd b (γ 0) (g e))) * (D a').1 g = a.1 g * (D a').1 g + a'.1 g * (D a).1 g
  rw [h₀, moveEnd_one, update_eq_self]
  ring

/-- A linear algebraic group contains the one-parameter groups of its Lie algebra. -/
theorem exists_oneParameterGroup (hG : IsClosed[zariskiTopology n ℂ] (G : Set (GL n ℂ)))
    (X : lieAlgebra G) : ∃ γ : ℝ → G, ∀ t,
      ((γ t : GL n ℂ) : Matrix n n ℂ) = NormedSpace.exp (t • (X : Matrix n n ℂ)) := by
  obtain ⟨S, hS⟩ := (AlgebraicSet.isClosed_iff (regularFunctions n ℂ) _).1 hG
  obtain ⟨h₁, h₂⟩ := (FurtherNotions.tangentLieAlgebra G).2 S fun g => Set.ext_iff.1 hS g
  have hX : (X : Matrix n n ℂ) ∈ Gauge.lieAlgebra (matrices G) := by
    rw [h₂, ← h₁]
    exact X.2
  choose γ hγ hγ' using hX
  exact ⟨fun t => ⟨γ t, hγ t⟩, hγ'⟩

section Tensor

variable {L A : Type*} [AddCommGroup L] [Module ℂ L] [CommRing A] [Algebra ℂ A]

theorem tensorValue_sum_tmul {ι : Type*} [Fintype ι] (α β : L →ₗ[ℂ] ℂ) (x : ι → L)
    (c : ι → ι → ℂ) :
    tensorValue α β (∑ a, ∑ b, c a b • x a ⊗ₜ x b) = ∑ a, ∑ b, c a b • (α (x a) * β (x b)) := by
  simp only [map_sum, map_smul, tensorValue_tmul]

theorem tensorValue_zero_left (β : L →ₗ[ℂ] ℂ) : tensorValue 0 β = 0 :=
  TensorProduct.ext' fun x y => by simp [tensorValue_tmul]

theorem tensorValue_zero_right (α : L →ₗ[ℂ] ℂ) : tensorValue α 0 = 0 :=
  TensorProduct.ext' fun x y => by simp [tensorValue_tmul]

/-- The value of a tensor is bilinear in the two forms. -/
theorem tensorValue_sum {I J : Type*} (s : Finset I) (t : Finset J) (α : I → L →ₗ[ℂ] ℂ)
    (β : J → L →ₗ[ℂ] ℂ) (r : L ⊗[ℂ] L) :
    tensorValue (∑ i ∈ s, α i) (∑ j ∈ t, β j) r = ∑ i ∈ s, ∑ j ∈ t, tensorValue (α i) (β j) r := by
  induction r with
  | zero => simp
  | tmul x y => simp [tensorValue_tmul, Finset.sum_mul_sum]
  | add x y hx hy => simp only [map_add, hx, hy, Finset.sum_add_distrib]

theorem derivation_sum_apply {I : Type*} (s : Finset I) (D : I → Derivation ℂ A A) (a : A) :
    (∑ i ∈ s, D i) a = ∑ i ∈ s, D i a := by
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  rfl

end Tensor

section Coupling

variable {V H : Type*} [Finite V] [Fintype H] (Γ : CiliatedGraph V H)

theorem not_before_self (h : H) : ¬ Γ.Before h h := fun ⟨_, h'⟩ =>
  @lt_irrefl _ (Γ.order (Γ.vert h)).toPreorder _ h'

theorem not_before_of_before {h h' : H} (hh : Γ.Before h h') : ¬ Γ.Before h' h := by
  rintro ⟨e', l'⟩
  obtain ⟨e, l⟩ := hh
  have key : ∀ (v : V) (hv : Γ.vert h = v) (hv' : Γ.vert h' = v),
      (Γ.order (Γ.vert h)).lt ⟨h', e'⟩ ⟨h, rfl⟩ → (Γ.order v).lt ⟨h', hv'⟩ ⟨h, hv⟩ := by
    rintro _ rfl _ l
    exact l
  exact @lt_asymm _ (Γ.order (Γ.vert h')).toPreorder _ _ l (key _ e rfl l')

open Classical in
/-- The coupling tensors add up to the bivector. -/
theorem sum_tensorValue_coupling (r : lieAlgebra G ⊗[ℂ] lieAlgebra G)
    (φ ψ : H → lieAlgebra G →ₗ[ℂ] ℂ) :
    ∑ h, ∑ h', tensorValue (φ h) (ψ h') (coupling Γ G r h h') =
      (∑ h, ∑ h' with Γ.Before h h', (tensorValue (φ h) (ψ h') r - tensorValue (ψ h) (φ h') r)) +
        (2 : ℂ)⁻¹ • ∑ h, (tensorValue (φ h) (ψ h) r - tensorValue (ψ h) (φ h) r) := by
  have key : ∀ h h', tensorValue (φ h) (ψ h') (coupling Γ G r h h') =
      (if Γ.Before h h' then tensorValue (φ h) (ψ h') r else 0) -
        (if Γ.Before h' h then tensorValue (ψ h') (φ h) r else 0) +
        if h = h' then (2 : ℂ)⁻¹ • (tensorValue (φ h) (ψ h) r - tensorValue (ψ h) (φ h) r)
          else 0 := by
    intro h h'
    rw [coupling]
    by_cases e : h = h'
    · subst e
      simp only [if_true, if_neg (Γ.not_before_self h), map_smul, map_sub, tensorValue_comm,
        sub_zero, zero_add]
    · rw [if_neg e, if_neg e, add_zero]
      by_cases h₁ : Γ.Before h h'
      · rw [if_pos h₁, if_pos h₁, if_neg (Γ.not_before_of_before h₁), sub_zero]
      · rw [if_neg h₁, if_neg h₁, zero_sub]
        by_cases h₂ : Γ.Before h' h
        · rw [if_pos h₂, if_pos h₂, map_neg, tensorValue_comm]
        · rw [if_neg h₂, if_neg h₂, map_zero, neg_zero]
  simp only [key, Finset.sum_filter, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.smul_sum, smul_sub]
  rw [Finset.sum_comm (f := fun h h' => if Γ.Before h' h then tensorValue (ψ h') (φ h) r else 0)]

end Coupling

section Fields

/-- The velocity of the matrix entries of all edges when one edge moves. -/
theorem velocity_entryFun [DecidableEq E] {e : E} {b : Bool} {X : lieAlgebra G} {γ : ℝ → G}
    (hγ : ∀ t, ((γ t : GL n ℂ) : Matrix n n ℂ) = NormedSpace.exp (t • (X : Matrix n n ℂ)))
    {e' : E} {i j : n} {g : E → G} {z : ℂ}
    (hz : HasDerivAt (fun t => (entryFun G e' i j).1 (update g e (moveEnd b (γ t) (g e)))) z 0) :
    z = if e' = e then endField G b ((g e : GL n ℂ) : Matrix n n ℂ) i j X else 0 := by
  refine hz.unique ?_
  split_ifs with he
  · subst he
    simpa only [entryFun, update_self, coe_moveEnd] using hasDerivAt_moveEnd b hγ (g e') i j
  · simpa [entryFun, he] using hasDerivAt_const (0 : ℝ) _

/-- The Lie algebra acts by derivations of `O(G^E)` at each end of each edge. -/
theorem exists_endAction [DecidableEq E] (hG : IsClosed[zariskiTopology n ℂ] (G : Set (GL n ℂ)))
    (e : E) (b : Bool) :
    ∃ ξ : lieAlgebra G →ₗ[ℂ] Derivation ℂ (powerRegularFunctions G E) (powerRegularFunctions G E),
      ∀ (X : lieAlgebra G) (γ : ℝ → G),
        (∀ t, ((γ t : GL n ℂ) : Matrix n n ℂ) = NormedSpace.exp (t • (X : Matrix n n ℂ))) →
          ∀ f g, HasDerivAt (fun t => f.1 (update g e (moveEnd b (γ t) (g e))))
            ((ξ X f).1 g) 0 := by
  choose γ hγ using exists_oneParameterGroup hG
  choose D hD using fun X => exists_velocity e b (hγ X)
  have hent : ∀ X e' i j, D X (entryFun G e' i j) = if e' = e then
      ⟨fun g => endField G b ((g e : GL n ℂ) : Matrix n n ℂ) i j X,
        Algebra.subset_adjoin ⟨(e, ⟨_, endField_mem b i j X⟩), rfl⟩⟩ else 0 := fun X e' i j =>
    Subtype.ext (funext fun g => (velocity_entryFun (hγ X) (hD X _ g)).trans (by split_ifs <;> rfl))
  refine ⟨{ toFun := D, map_add' := fun X Y => derivation_ext fun e' i j => ?_,
            map_smul' := fun z X => derivation_ext fun e' i j => ?_ }, fun X γ' hγ' a g => ?_⟩
  · rw [Derivation.add_apply, hent, hent, hent]
    split_ifs
    · exact Subtype.ext (funext fun g => map_add _ X Y)
    · rw [add_zero]
  · rw [RingHom.id_apply, Derivation.smul_apply, hent, hent]
    split_ifs
    · exact Subtype.ext (funext fun g => map_smul _ z X)
    · rw [smul_zero]
  · have e : γ' = γ X := funext fun t => Subtype.ext (Units.ext ((hγ' t).trans (hγ X t).symm))
    rw [e]
    exact hD X a g

variable {V H ι : Type*} [Finite V] [Fintype H] [Fintype ι] (Γ : CiliatedGraph V H) {S : Set H}

open Classical in
/-- The Lie algebra acts by derivations of `O(G^E)` at each half-edge. -/
theorem exists_fields (hG : IsClosed[zariskiTopology n ℂ] (G : Set (GL n ℂ)))
    (hS : Γ.IsOrientation S) : ∃ ξ : H → lieAlgebra G →ₗ[ℂ]
      Derivation ℂ (powerRegularFunctions G S) (powerRegularFunctions G S),
      ∀ (e : S) (X : lieAlgebra G) (γ : ℝ → G),
        (∀ t, ((γ t : GL n ℂ) : Matrix n n ℂ) = NormedSpace.exp (t • (X : Matrix n n ℂ))) →
          ∀ f g, HasDerivAt (fun t => f.1 (update g e (g e * γ t))) ((ξ e X f).1 g) 0 ∧
            HasDerivAt (fun t => f.1 (update g e ((γ t)⁻¹ * g e))) ((ξ (Γ.flip e) X f).1 g) 0 := by
  choose δ hδ using fun (e : S) (b : Bool) => exists_endAction hG e b
  have hflip : ∀ e : S, Γ.flip e ∉ S := fun e => (hS e).1 e.2
  have hmem : ∀ h ∉ S, Γ.flip h ∈ S := fun h hh => by_contra fun h' => hh ((hS h).2 h')
  refine ⟨fun h => if hh : h ∈ S then δ ⟨h, hh⟩ false else δ ⟨Γ.flip h, hmem h hh⟩ true,
    fun e X γ hγ f g => ⟨?_, ?_⟩⟩
  · simpa only [dif_pos e.2] using! hδ e false X γ hγ f g
  · have he : (⟨Γ.flip (Γ.flip e), hmem _ (hflip e)⟩ : S) = e := Subtype.ext (Γ.flip_flip e)
    simpa only [dif_neg (hflip e), he] using! hδ e true X γ hγ f g

open Classical in
/-- The derivatives of the matrix entries at all half-edges. -/
theorem field_entryFun (hG : IsClosed[zariskiTopology n ℂ] (G : Set (GL n ℂ)))
    (hS : Γ.IsOrientation S) {ξ : H → lieAlgebra G →ₗ[ℂ]
      Derivation ℂ (powerRegularFunctions G S) (powerRegularFunctions G S)}
    (hξ : ∀ (e : S) (X : lieAlgebra G) (γ : ℝ → G),
      (∀ t, ((γ t : GL n ℂ) : Matrix n n ℂ) = NormedSpace.exp (t • (X : Matrix n n ℂ))) →
        ∀ f g, HasDerivAt (fun t => f.1 (update g e (g e * γ t))) ((ξ e X f).1 g) 0 ∧
          HasDerivAt (fun t => f.1 (update g e ((γ t)⁻¹ * g e))) ((ξ (Γ.flip e) X f).1 g) 0)
    (h : H) (X : lieAlgebra G) (e : S) (i j : n) (g : S → G) :
    (ξ h X (entryFun G e i j)).1 g = ∑ b : Bool, if h = Γ.edgeEnd e b then
      endField G b ((g e : GL n ℂ) : Matrix n n ℂ) i j X else 0 := by
  obtain ⟨γ, hγ⟩ := exists_oneParameterGroup hG X
  rw [Fintype.sum_bool]
  by_cases hh : h ∈ S
  · have h₁ := velocity_entryFun (b := false) hγ (hξ ⟨h, hh⟩ X γ hγ (entryFun G e i j) g).1
    have h₂ : h ≠ Γ.edgeEnd e true := fun h' => (hS h).1 hh (by simp [h', edgeEnd, Γ.flip_flip])
    have h₃ : e = ⟨h, hh⟩ ↔ h = Γ.edgeEnd e false := by
      simp [edgeEnd, Subtype.ext_iff, eq_comm]
    rw [h₁, if_neg h₂, zero_add]
    simp only [h₃]
    split_ifs with h₄
    · rw [← h₃.2 h₄]
    · rfl
  · have hh' : Γ.flip h ∈ S := by_contra fun h' => hh ((hS h).2 h')
    have h₁ := velocity_entryFun (b := true) hγ
      (hξ ⟨Γ.flip h, hh'⟩ X γ hγ (entryFun G e i j) g).2
    have h₂ : h ≠ Γ.edgeEnd e false := fun h' => hh (by simp [edgeEnd, h'])
    have h₃ : e = ⟨Γ.flip h, hh'⟩ ↔ h = Γ.edgeEnd e true := by
      refine Subtype.ext_iff.trans ⟨fun h' => ?_, fun h' => ?_⟩
      · exact (Γ.flip_flip h).symm.trans (congrArg Γ.flip h').symm
      · exact ((congrArg Γ.flip h').trans (Γ.flip_flip e)).symm
    simp only [Γ.flip_flip] at h₁
    rw [h₁, if_neg h₂, add_zero]
    simp only [h₃]
    split_ifs with h₄
    · rw [← h₃.2 h₄]
    · rfl

open Classical in
/-- **The Fock–Rosly bracket is given by its bivector.** For a linear algebraic group `G` and a
classical r-matrix `r = r^ab x_a ⊗ x_b`, a Poisson structure on `O(G^E)` is the Fock–Rosly bracket
exactly if the bracket of any two functions is that of the bivector
`∑_(h < h') r^ab ξ^h_a ∧ ξ^h'_b + ½ ∑_h r^ab ξ^h_a ∧ ξ^h_b`, for the fields `ξ^h` that differentiate
functions of graph connections along the action of the Lie algebra at the half-edge `h`. -/
theorem isFockRoslyBracket_iff_bivector (hG : IsClosed[zariskiTopology n ℂ] (G : Set (GL n ℂ)))
    (hS : Γ.IsOrientation S) (x : ι → lieAlgebra G) (c : ι → ι → ℂ)
    {r : lieAlgebra G ⊗[ℂ] lieAlgebra G} (hc : r = ∑ a, ∑ b, c a b • x a ⊗ₜ x b)
    (hr : LieAlgebra.IsClassicalYangBaxter ℂ r ∧
      ∀ y : lieAlgebra G, ⁅y, r + TensorProduct.comm ℂ _ _ r⁆ = 0)
    (P : PoissonAlgebra ℂ (powerRegularFunctions G S)) :
    Γ.IsFockRoslyBracket G S r P ↔ ∃ ξ : H → lieAlgebra G →ₗ[ℂ]
      Derivation ℂ (powerRegularFunctions G S) (powerRegularFunctions G S),
      (∀ (e : S) (X : lieAlgebra G) (γ : ℝ → G),
        (∀ t, ((γ t : GL n ℂ) : Matrix n n ℂ) = NormedSpace.exp (t • (X : Matrix n n ℂ))) →
          ∀ f g, HasDerivAt (fun t => f.1 (update g e (g e * γ t))) ((ξ e X f).1 g) 0 ∧
            HasDerivAt (fun t => f.1 (update g e ((γ t)⁻¹ * g e))) ((ξ (Γ.flip e) X f).1 g) 0) ∧
      ∀ f f', P.bracket f f' =
        (∑ h, ∑ h' with Γ.Before h h', ∑ a, ∑ b,
          c a b • (ξ h (x a) f * ξ h' (x b) f' - ξ h (x a) f' * ξ h' (x b) f)) +
        (2 : ℂ)⁻¹ • ∑ h, ∑ a, ∑ b,
          c a b • (ξ h (x a) f * ξ h (x b) f' - ξ h (x a) f' * ξ h (x b) f) := by
  -- the brackets of matrix entries
  have key : ∀ {ξ : H → lieAlgebra G →ₗ[ℂ]
      Derivation ℂ (powerRegularFunctions G S) (powerRegularFunctions G S)},
      (∀ (e : S) (X : lieAlgebra G) (γ : ℝ → G),
        (∀ t, ((γ t : GL n ℂ) : Matrix n n ℂ) = NormedSpace.exp (t • (X : Matrix n n ℂ))) →
          ∀ f g, HasDerivAt (fun t => f.1 (update g e (g e * γ t))) ((ξ e X f).1 g) 0 ∧
            HasDerivAt (fun t => f.1 (update g e ((γ t)⁻¹ * g e))) ((ξ (Γ.flip e) X f).1 g) 0) →
      ∀ (e e' : S) (i j k l : n) (g : S → G),
        ((∑ h, ∑ h' with Γ.Before h h', ∑ a, ∑ b, c a b • (ξ h (x a) (entryFun G e i j) *
            ξ h' (x b) (entryFun G e' k l) - ξ h (x a) (entryFun G e' k l) *
              ξ h' (x b) (entryFun G e i j))) +
          (2 : ℂ)⁻¹ • ∑ h, ∑ a, ∑ b, c a b • (ξ h (x a) (entryFun G e i j) *
            ξ h (x b) (entryFun G e' k l) - ξ h (x a) (entryFun G e' k l) *
              ξ h (x b) (entryFun G e i j))).1 g =
        ∑ a : Bool, ∑ b : Bool, tensorValue (endField G a ((g e : GL n ℂ) : Matrix n n ℂ) i j)
          (endField G b ((g e' : GL n ℂ) : Matrix n n ℂ) k l)
            (coupling Γ G r (Γ.edgeEnd e.1 a) (Γ.edgeEnd e'.1 b)) := by
    intro ξ hξ e e' i j k l g
    let ev : powerRegularFunctions G S →ₐ[ℂ] ℂ :=
      (Pi.evalAlgHom ℂ (fun _ : S → G => ℂ) g).comp (powerRegularFunctions G S).val
    let φ : S → n → n → H → lieAlgebra G →ₗ[ℂ] ℂ := fun e i j h => ∑ b : Bool,
      if h = Γ.edgeEnd e b then endField G b ((g e : GL n ℂ) : Matrix n n ℂ) i j else 0
    have hφ : ∀ e i j h X, ev (ξ h X (entryFun G e i j)) = φ e i j h X := fun e i j h X =>
      (Γ.field_entryFun hG hS hξ h X e i j g).trans (by
        rw [LinearMap.sum_apply]
        exact Finset.sum_congr rfl fun b _ => by split_ifs <;> rfl)
    have hr' : ∀ α β α' β' : lieAlgebra G →ₗ[ℂ] ℂ,
        ∑ a, ∑ b, c a b • (α (x a) * β (x b) - α' (x a) * β' (x b)) =
          tensorValue α β r - tensorValue α' β' r := fun α β α' β' => by
      simp only [hc, tensorValue_sum_tmul, smul_sub, Finset.sum_sub_distrib]
    have hev : ∀ a : powerRegularFunctions G S, a.1 g = ev a := fun _ => rfl
    simp only [hev, map_add, map_smul, map_sum, map_sub, map_mul, hφ, hr']
    rw [← sum_tensorValue_coupling Γ r]
    have hsum : ∀ h h', tensorValue (φ e i j h) (φ e' k l h') (coupling Γ G r h h') =
        ∑ a : Bool, ∑ b : Bool, if h = Γ.edgeEnd e a then if h' = Γ.edgeEnd e' b then
          tensorValue (endField G a ((g e : GL n ℂ) : Matrix n n ℂ) i j)
            (endField G b ((g e' : GL n ℂ) : Matrix n n ℂ) k l) (coupling Γ G r h h') else 0
              else 0 := fun h h' => (tensorValue_sum _ _ _ _ _).trans
      (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        split_ifs <;> simp [tensorValue_zero_left, tensorValue_zero_right])
    simp only [hsum]
    rw [Finset.sum_congr rfl fun h _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_congr rfl fun h _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp
  constructor
  · intro hP
    obtain ⟨ξ, hξ⟩ := Γ.exists_fields hG hS
    refine ⟨ξ, hξ, ?_⟩
    -- the bivector gives a skew bracket that is a derivation in its second argument
    let B : powerRegularFunctions G S →
        Derivation ℂ (powerRegularFunctions G S) (powerRegularFunctions G S) := fun f =>
      (∑ h, ∑ h' with Γ.Before h h', ∑ a, ∑ b,
        c a b • (ξ h (x a) f • ξ h' (x b) - ξ h' (x b) f • ξ h (x a))) +
      (2 : ℂ)⁻¹ • ∑ h, ∑ a, ∑ b, c a b • (ξ h (x a) f • ξ h (x b) - ξ h (x b) f • ξ h (x a))
    have hB : ∀ f f', B f f' = (∑ h, ∑ h' with Γ.Before h h', ∑ a, ∑ b,
          c a b • (ξ h (x a) f * ξ h' (x b) f' - ξ h (x a) f' * ξ h' (x b) f)) +
        (2 : ℂ)⁻¹ • ∑ h, ∑ a, ∑ b,
          c a b • (ξ h (x a) f * ξ h (x b) f' - ξ h (x a) f' * ξ h (x b) f) := fun f f' => by
      simp only [B, Derivation.add_apply, Derivation.smul_apply, derivation_sum_apply,
        Derivation.sub_apply, smul_eq_mul, fun h y h' y' => mul_comm (ξ h y f') (ξ h' y' f)]
    have hskew : ∀ f f', B f f' = -B f' f := fun f f' => by
      simp only [hB, neg_add, ← smul_neg, ← Finset.sum_neg_distrib, neg_sub]
    have hP₀ : ∀ f f', P.bracket f f' = -P.bracket f' f := fun f f' => by
      have h := P.bracket_self (f + f')
      simp only [map_add, LinearMap.add_apply, P.bracket_self, zero_add, add_zero] at h
      exact eq_neg_of_add_eq_zero_right h
    have hext : ∀ f, (∀ e i j, P.bracket f (entryFun G e i j) = B f (entryFun G e i j)) →
        ∀ f', P.bracket f f' = B f f' := fun f h f' => Derivation.congr_fun
      (derivation_ext (D := Derivation.mk' (P.bracket f) fun a b => by
        rw [P.leibniz, smul_eq_mul, smul_eq_mul]; ring) h) f'
    have hent : ∀ e i j f', P.bracket (entryFun G e i j) f' = B (entryFun G e i j) f' :=
      fun e i j => hext _ fun e' k l => Subtype.ext (funext fun g =>
        (hP.2.2 e e' i j k l g).trans (by rw [hB]; exact (key hξ e e' i j k l g).symm))
    exact fun f f' => (hext f (fun e i j => by rw [hP₀, hskew, hent]) f').trans (hB f f')
  · rintro ⟨ξ, hξ, h⟩
    exact ⟨hS, hr, fun e e' i j k l g => by rw [h]; exact key hξ e e' i j k l g⟩

end Fields

end Combinatorics.CiliatedGraph
