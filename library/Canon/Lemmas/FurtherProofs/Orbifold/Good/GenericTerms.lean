/-
Properties of generic perturbations of the Chern-Simons function over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceCoefficients
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Coefficients

/-!
# Generic perturbations

Series of countably many terms are added to a perturbation of the Chern-Simons function.  A property
is generic if it holds for small coefficients off a set of the first category, provided that the
coefficients decay fast enough.  Then it holds for some series, and so do finitely many generic
properties together.

## Main definition

* `FurtherProofs.Orbifold.SliceTerm.IsGeneric`: generic properties of perturbations.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.isGeneric_forall`: finitely many properties.
* `FurtherProofs.Orbifold.SliceTerm.IsGeneric.exists`: generic properties hold.
-/

open scoped NNReal Topology
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold.SliceTerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {S : SliceTerm F} {R : ℕ → SliceTerm F} {p : SliceTerm F → Prop}

variable (S R p) in
/-- **Generic perturbations** `S + W c` have the property `p`: the series `W c` of the terms `R i`
with the coefficients `c i * s i` do so for all small `c` off a set of the first category, if the
factors `s i` decay fast enough. -/
def IsGeneric : Prop :=
  ∃ B : ℕ → ℝ≥0, ∀ s : ℕ → ℝ≥0, (∀ i, 0 < s i) → (Summable fun i => s i * B i) →
    ∀ W : lp (fun _ : ℕ => ℝ) 1 → SliceTerm F, (∀ c, (W c).IsSmoothTerm) →
      (∀ c, IsSeries R (fun i => c i * s i) (W c)) →
        ∃ δ > 0, ∃ Z, IsMeagre Z ∧ ∀ c ∉ Z, ‖c‖ < δ → p (S + W c)

/-- **Finitely many generic properties** are generic together. -/
theorem isGeneric_forall {ι : Type*} [Finite ι] {p : ι → SliceTerm F → Prop}
    (h : ∀ i, S.IsGeneric R (p i)) : S.IsGeneric R fun W => ∀ i, p i W := by
  have := Fintype.ofFinite ι
  choose B hB using h
  refine ⟨fun j => ∑ i, B i j, fun s hs hsB W hW hWR => ?_⟩
  choose δ hδ Z hZ h using fun i => hB i s hs (NNReal.summable_of_le (fun j => mul_le_mul' le_rfl
    (Finset.single_le_sum (f := fun i => B i j) (fun _ _ => zero_le) (Finset.mem_univ i))) hsB)
      W hW hWR
  obtain ⟨ε, hε, hεδ⟩ : ∃ ε > 0, ∀ i, ε < δ i :=
    ((eventually_all.2 fun i => (nhdsWithin_le_nhds (eventually_lt_nhds (hδ i)) :
      ∀ᶠ ε in 𝓝[>] 0, ε < δ i)).and self_mem_nhdsWithin).exists.imp fun ε h => h.symm
  exact ⟨ε, hε, ⋃ i, Z i, isMeagre_iUnion hZ, fun c hc hcε i =>
    h i c (fun h => hc (mem_iUnion.2 ⟨i, h⟩)) (hcε.trans (hεδ i))⟩

theorem IsGeneric.mono {q : SliceTerm F → Prop} (h : S.IsGeneric R p) (hpq : ∀ W, p W → q W) :
    S.IsGeneric R q := by
  obtain ⟨B, h⟩ := h
  refine ⟨B, fun s hs hsB W hW hWR => ?_⟩
  obtain ⟨δ, hδ, Z, hZ, h⟩ := h s hs hsB W hW hWR
  exact ⟨δ, hδ, Z, hZ, fun c hc hcδ => hpq _ (h c hc hcδ)⟩

theorem IsGeneric.and {q : SliceTerm F → Prop} (hp : S.IsGeneric R p) (hq : S.IsGeneric R q) :
    S.IsGeneric R fun W => p W ∧ q W :=
  (isGeneric_forall (p := fun b : Bool => cond b p q) (by rintro (_ | _); exacts [hq, hp])).mono
    fun _ h => ⟨h true, h false⟩

/-- **A generic property holds** for perturbations with coefficients that decay as fast as one
likes. -/
theorem IsGeneric.exists (h : S.IsGeneric R p) (hR : ∀ i, (R i).IsSmoothTerm)
    (B : ℕ → ℝ≥0) : ∃ (c : ℕ → ℝ) (W : SliceTerm F), (Summable fun i => ‖c i‖₊ * B i) ∧
      W.IsSmoothTerm ∧ IsSeries R c W ∧ p (S + W) := by
  obtain ⟨B', hB'⟩ := h
  obtain ⟨w, M, hw, hwB, h⟩ := exists_forall_tsum hR (B' + B)
  obtain ⟨W, hW⟩ := exists_forall_isSeries_mul fun c hc => by
    obtain ⟨W, hW, -, -, h⟩ := h c fun i => NNReal.coe_le_coe.1 (hc i)
    exact ⟨W, hW, fun hA => (h _ hA).1, fun x hA => (h _ hA).2.1 x,
      fun x hA ha => (h _ hA).2.2 _ ha x⟩
  obtain ⟨δ, hδ, Z, hZ, h⟩ := hB' w hw (NNReal.summable_of_le
    (fun i => mul_le_mul' le_rfl le_self_add) hwB) W (fun c => (hW c).1) fun c => (hW c).2
  obtain ⟨c, hc, hcZ⟩ := (dense_of_mem_residual hZ).inter_open_nonempty _
    (Metric.isOpen_ball (x := (0 : lp (fun _ : ℕ => ℝ) 1)) (ε := δ)) (Metric.nonempty_ball.2 hδ)
  refine ⟨fun i => c i * w i, W c, NNReal.summable_of_le (fun i => ?_) (hwB.mul_left ‖c‖₊),
    (hW c).1, (hW c).2, h c hcZ (mem_ball_zero_iff.1 hc)⟩
  rw [nnnorm_mul, NNReal.nnnorm_eq, mul_assoc]
  exact mul_le_mul' (lp.norm_apply_le_norm one_ne_zero c i) (mul_le_mul' le_rfl le_add_self)

end FurtherProofs.Orbifold.SliceTerm
