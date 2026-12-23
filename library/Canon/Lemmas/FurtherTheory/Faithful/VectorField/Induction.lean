/-
Holomorphic vector fields that vanish along a torus.
-/
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Along
import Mathlib.Analysis.Analytic.IteratedFDeriv

/-!
# Zeros along a torus

Let `F` be a holomorphic map from a complex vector space to a complex manifold `M` that is periodic
up to holomorphic automorphisms of `M`, and let `X` be a holomorphic vector field, invariant under
these automorphisms, that vanishes to the order `l` along `F`.  On vector fields along `F` that are
periodic up to constants its leading term is such a field again.  If it is zero at one point, and if
such fields are zero as soon as they have a zero there, then `X` vanishes to the order `l + 1`.

## Main definitions

* `FurtherTheory.Faithful.PeriodicFamily`: the map with vector fields along it;
* `FurtherTheory.Faithful.PeriodicFamily.IsQuasiPeriodic`: fields that are periodic up to constants.

## Main result

* `FurtherTheory.Faithful.PeriodicFamily.hasZeroOfOrder_succ`
-/

open Filter Function Module Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The multiple of a tangent vector by a complex number. -/
def complexMul (J : M → E → E) (m : M) (c : ℂ) (v : E) : E :=
  c.re • v + c.im • J m v

/-- A holomorphic map `toFun` from a complex vector space, with vector fields `vector x` along it,
that are periodic up to holomorphic automorphisms `map b` and constants `phase x b`. -/
structure PeriodicFamily (J : M → E → E) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    (ι : Type*) [TopologicalSpace ι] (Λ : Type*) where
  /-- The map. -/
  toFun : V → M
  /-- The vector fields along the map. -/
  vector : ι → V → E
  /-- The periods. -/
  period : Λ → V
  /-- The automorphism that belongs to a period. -/
  map : Λ → M ≃ₜ M
  /-- The constants. -/
  phase : ι → Λ → ℂ
  isHolomorphicInto : IsHolomorphicInto I J toFun
  isHolomorphicAlong : ∀ x, IsHolomorphicAlong I J toFun (vector x)
  continuous_vector : ∀ a, Continuous fun x => vector x a
  isHolomorphicSelfMap : ∀ b, IsHolomorphicSelfMap I J (map b)
  isHolomorphicSelfMap_symm : ∀ b, IsHolomorphicSelfMap I J (map b).symm
  apply_add : ∀ a b, toFun (a + period b) = map b (toFun a)
  vector_add : ∀ x a b, vector x (a + period b) =
    complexMul J (map b (toFun a)) (phase x b) (dSelf I (map b) (toFun a) (vector x a))
  /-- The vector fields and the tangent vectors of the map span the tangent spaces. -/
  dComplex_eq_zero : ∀ a (f : M → ℂ), (∀ᶠ x in 𝓝 (toFun a), IsHolomorphicFunctionAt I J f x) →
    (∀ x, dComplex I f (toFun a) (vector x a) = 0) →
    (∀ w, dComplex I f (toFun a) (mfderiv 𝓘(ℝ, V) I toFun a w) = 0) → dComplex I f (toFun a) = 0

variable {I} {J : M → E → E} {m : M} {X : M → E} {l : ℕ}

/-- Coordinates of the complex multiples of a tangent vector. -/
theorem IsHolomorphicChart.vectorIn_complexMul {N : ℕ} {z : OpenPartialHomeomorph M (Fin N → ℂ)}
    (hz : IsHolomorphicChart I J z) (hm : m ∈ z.source) (c : ℂ) (v : E) :
    vectorIn I z m (complexMul J m c v) = c • vectorIn I z m v := by
  rw [complexMul, vectorIn_add, vectorIn_smul, vectorIn_smul, hz.vectorIn_apply hm]
  ext a
  simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  nth_rw 3 [← Complex.re_add_im c]
  ring

section

variable (hX : IsHolomorphicField I J X) (h : HasZeroOfOrder I J X l m)

include hX h

/-- Leading terms of complex multiples. -/
theorem HasZeroOfOrder.leadingTerm_complexMul (c : Fin l → ℂ) (v : Fin l → E) :
    leadingTerm I J X l m (fun i => complexMul J m (c i) (v i)) =
      complexMul J m (∏ i, c i) (leadingTerm I J X l m v) := by
  obtain ⟨N, z, hz, hm, -⟩ := id h
  refine hz.vectorIn_injective hm ?_
  rw [h.vectorIn_leadingTerm hX hz hm, hz.vectorIn_complexMul hm, h.vectorIn_leadingTerm hX hz hm,
    ← ContinuousMultilinearMap.map_smul_univ]
  simp only [hz.vectorIn_complexMul hm]

/-- Leading terms are symmetric. -/
theorem HasZeroOfOrder.leadingTerm_comp_perm (v : Fin l → E) (e : Equiv.Perm (Fin l)) :
    leadingTerm I J X l m (v ∘ e) = leadingTerm I J X l m v := by
  obtain ⟨N, z, hz, hm, -⟩ := id h
  refine hz.vectorIn_injective hm ?_
  rw [h.vectorIn_leadingTerm hX hz hm, h.vectorIn_leadingTerm hX hz hm]
  exact (hX.analyticAt hz hm).contDiffAt.iteratedFDeriv_comp_perm (fun i => vectorIn I z m (v i)) e

end

/-- A holomorphic map from a complex vector space is differentiable. -/
theorem IsHolomorphicInto.mdifferentiableAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {F : V → M} (hF : IsHolomorphicInto I J F) {a : V} {N : ℕ}
    {z : OpenPartialHomeomorph M (Fin N → ℂ)} (hz : IsHolomorphicChart I J z)
    (hm : F a ∈ z.source) : MDifferentiableAt 𝓘(ℝ, V) I F a := by
  have h1 : DifferentiableAt ℝ (fun b => z (F b)) a := (differentiableAt_pi.2 fun i =>
    hF.2 _ a (hz.eventually hm i)).restrictScalars ℝ
  refine (((hz.contMDiffAt_symm hm).mdifferentiableAt (by simp)).comp a
    h1.mdifferentiableAt).congr_of_eventuallyEq ?_
  filter_upwards [hF.1.continuousAt.eventually (z.open_source.mem_nhds hm)] with b hb
  exact (z.left_inv hb).symm

namespace PeriodicFamily

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {ι : Type*} [TopologicalSpace ι]
  {Λ : Type*} (P : PeriodicFamily I J V ι Λ)

/-- The vector field `τ` along the map is periodic up to the constants `c`. -/
def IsQuasiPeriodic (c : Λ → ℂ) (τ : V → E) : Prop :=
  ∀ a b, τ (a + P.period b) =
    complexMul J (P.map b (P.toFun a)) (c b) (dSelf I (P.map b) (P.toFun a) (τ a))

variable {P}

/-- **Zeros along a torus.** A holomorphic vector field that vanishes to the order `l` along the map
vanishes to the order `l + 1` if its leading term is zero at one point, and if the quasi-periodic
vector fields with the constants of most `l`-tuples are zero as soon as they are zero there. -/
theorem hasZeroOfOrder_succ (hX : IsHolomorphicField I J X)
    (hTX : ∀ b m, dSelf I (P.map b) m (X m) = X (P.map b m))
    (h : ∀ a, HasZeroOfOrder I J X l (P.toFun a)) {a₀ : V}
    (h0 : ∀ v, leadingTerm I J X l (P.toFun a₀) v = 0)
    (hP : Dense {x : Fin l → ι | ∀ τ, IsHolomorphicAlong I J P.toFun τ →
      P.IsQuasiPeriodic (fun b => ∏ i, P.phase (x i) b) τ → τ a₀ = 0 → ∀ a, τ a = 0}) (a : V) :
    HasZeroOfOrder I J X (l + 1) (P.toFun a) := by
  have h1 : ∀ x : Fin l → ι, leadingTerm I J X l (P.toFun a) (fun i => P.vector (x i) a) = 0 := by
    refine fun x => ((h a).isClosed_leadingTerm_eq_zero hX
      (P.continuous_vector a)).closure_subset_iff.2 (fun x hx => ?_) (hP x)
    refine hx (fun a => leadingTerm I J X l (P.toFun a) fun i => P.vector (x i) a)
      (isHolomorphicAlong_leadingTerm hX P.isHolomorphicInto h fun i => P.isHolomorphicAlong _)
      (fun a b => ?_) (h0 _) a
    have h2 := leadingTerm_selfMap hX (P.isHolomorphicSelfMap b) (P.isHolomorphicSelfMap_symm b)
      (hTX b) (h a)
    simp only [P.vector_add]
    rw [P.apply_add, h2.1.leadingTerm_complexMul hX, h2.2]
  obtain ⟨N, z, hz, hm, -⟩ := h a
  refine (h a).succ hX (σ := Sum.elim (fun x => P.vector x a)
    fun w => (mfderiv 𝓘(ℝ, V) I P.toFun a w : E)) (fun f hf h0 => P.dComplex_eq_zero a f hf
      (fun x => h0 (Sum.inl x)) fun w => h0 (Sum.inr w)) fun y => ?_
  by_cases hy : ∃ i w, y i = Sum.inr w
  · obtain ⟨i, w, hi⟩ := hy
    obtain _ | l := l
    · exact i.elim0
    rw [← (h a).leadingTerm_comp_perm hX _ (Equiv.swap 0 i)]
    refine leadingTerm_eq_zero_of_family hX (P.isHolomorphicInto.mdifferentiableAt hz hm)
      (.of_forall h) (w := w) ?_
    rw [Function.comp_apply, Equiv.swap_apply_left, hi]
    rfl
  · have h2 : ∀ i, ∃ x, y i = Sum.inl x := fun i => by
      rcases e : y i with x | w
      · exact ⟨x, rfl⟩
      · exact (hy ⟨i, w, e⟩).elim
    choose x hx using h2
    simp only [hx]
    exact h1 x

end PeriodicFamily

end FurtherTheory.Faithful

end
