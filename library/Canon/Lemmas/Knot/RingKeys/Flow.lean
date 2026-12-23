/-
Ambient isotopies from flows upstairs, and flows of the unit interval that fix both ends.
-/
import Canon.Lemmas.Knot.AmbientIsotopic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.TietzeExtension

/-!
# Flows upstairs and ambient isotopies

* `Knot.ambientIsotopic_image_of_flow`: a flow of a compact space that respects the fibres of a
  continuous surjection onto a Hausdorff space moves the images of sets by ambient isotopies.
* `Knot.intervalFlow`: the flow `(L, r) ↦ r ^ exp L` of the unit interval, which fixes both ends
  and is transitive between them.
-/

open Set Topology

noncomputable section

namespace Knot

/-- A flow `Φ` of a compact space that respects the fibres of a continuous surjection `q` moves
`q '' S` by an ambient isotopy onto `q '' S'`, if its map of time one carries `S` onto `S'`. -/
theorem ambientIsotopic_image_of_flow {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] {q : X → Y} (hq : Continuous q)
    (hs : Function.Surjective q) {Φ : ℝ × X → X} (hΦ : Continuous Φ) (h0 : ∀ x, Φ (0, x) = x)
    (hinv : ∀ t x, Φ (-t, Φ (t, x)) = x)
    (hresp : ∀ t x y, q x = q y → q (Φ (t, x)) = q (Φ (t, y))) {S S' : Set X}
    (hS : ∀ x, Φ (1, x) ∈ S' ↔ x ∈ S) :
    AmbientIsotopic (q '' S) (q '' S') := by
  have hquot : IsQuotientMap (Prod.map (id : unitInterval → unitInterval) q) :=
    IsQuotientMap.of_surjective_continuous (Function.surjective_id.prodMap hs)
      (continuous_id.prodMap hq)
  let G : ℝ → Y → Y := fun t y => q (Φ (t, Function.surjInv hs y))
  have hG : ∀ t x, G t (q x) = q (Φ (t, x)) := fun t x =>
    hresp t _ _ (Function.surjInv_eq hs (q x))
  have hGneg : ∀ t y, G (-t) (G t y) = y := by
    intro t y
    obtain ⟨x, rfl⟩ := hs y
    rw [hG t x, hG (-t) (Φ (t, x)), hinv]
  have hc : Continuous fun p : unitInterval × Y => G p.1 p.2 := by
    rw [hquot.continuous_iff]
    have he : ((fun p : unitInterval × Y => G p.1 p.2) ∘ Prod.map id q) =
        fun p : unitInterval × X => q (Φ ((p.1 : ℝ), p.2)) := funext fun p => hG _ _
    rw [he]
    fun_prop
  have hquot' : IsQuotientMap q := IsQuotientMap.of_surjective_continuous hs hq
  have hct : ∀ t, Continuous (G t) := by
    intro t
    rw [hquot'.continuous_iff]
    have he : G t ∘ q = fun x => q (Φ (t, x)) := funext fun x => hG _ _
    rw [he]
    fun_prop
  let h : unitInterval → Y ≃ₜ Y := fun t =>
    { toFun := G (t : ℝ)
      invFun := G (-(t : ℝ))
      left_inv := hGneg _
      right_inv := fun y => by simpa using hGneg (-(t : ℝ)) y
      continuous_toFun := hct _
      continuous_invFun := hct _ }
  refine ⟨h, hc, Homeomorph.ext fun y => ?_, ?_⟩
  · show G ((0 : unitInterval) : ℝ) y = y
    obtain ⟨x, rfl⟩ := hs y
    rw [hG, Icc.coe_zero, h0]
  · show G ((1 : unitInterval) : ℝ) '' (q '' S) = q '' S'
    ext y
    simp only [mem_image, Icc.coe_one]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨Φ (1, x), (hS x).2 hx, (hG 1 x).symm⟩
    · rintro ⟨x, hx, rfl⟩
      have hback : Φ (1, Φ (-1, x)) = x := by simpa using hinv (-1) x
      refine ⟨q (Φ (-1, x)), ⟨_, (hS _).1 (by rwa [hback]), rfl⟩, ?_⟩
      rw [hG, hback]

/-- The flow `(L, r) ↦ r ^ exp L` of the unit interval. -/
def intervalFlow (L : ℝ) (r : unitInterval) : unitInterval :=
  ⟨(r : ℝ) ^ Real.exp L, Real.rpow_nonneg r.2.1 _,
    Real.rpow_le_one r.2.1 r.2.2 (Real.exp_pos L).le⟩

/-- The flow on the interval is continuous in time and point. -/
theorem continuous_intervalFlow :
    Continuous fun p : ℝ × unitInterval => intervalFlow p.1 p.2 := by
  refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun p => ?_) _
  exact ContinuousAt.rpow (continuous_subtype_val.comp continuous_snd).continuousAt
    (Real.continuous_exp.comp continuous_fst).continuousAt (Or.inr (Real.exp_pos _))

/-- The flow at time zero is the identity. -/
theorem intervalFlow_zero (r : unitInterval) : intervalFlow 0 r = r :=
  Subtype.ext (by simp [intervalFlow])

/-- The flow backwards undoes the flow. -/
theorem intervalFlow_neg (L : ℝ) (r : unitInterval) :
    intervalFlow (-L) (intervalFlow L r) = r := by
  refine Subtype.ext ?_
  simp only [intervalFlow]
  rw [← Real.rpow_mul r.2.1, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Real.rpow_one]

/-- Only the left end flows to the left end. -/
@[simp] theorem intervalFlow_eq_zero_iff {L : ℝ} {r : unitInterval} :
    intervalFlow L r = 0 ↔ r = 0 := by
  constructor
  · intro h
    rw [← intervalFlow_neg L r, h]
    exact Subtype.ext (Real.zero_rpow (Real.exp_pos _).ne')
  · rintro rfl
    exact Subtype.ext (Real.zero_rpow (Real.exp_pos _).ne')

/-- Only the right end flows to the right end. -/
@[simp] theorem intervalFlow_eq_one_iff {L : ℝ} {r : unitInterval} :
    intervalFlow L r = 1 ↔ r = 1 := by
  constructor
  · intro h
    rw [← intervalFlow_neg L r, h]
    exact Subtype.ext (Real.one_rpow _)
  · rintro rfl
    exact Subtype.ext (Real.one_rpow _)

/-- The flow moves any inner point to any other. -/
theorem exists_intervalFlow_eq {r r' : unitInterval} (hr : r ≠ 0) (hr1 : r ≠ 1) (hr' : r' ≠ 0)
    (hr1' : r' ≠ 1) : ∃ L, intervalFlow L r = r' := by
  have key : ∀ {s : unitInterval}, s ≠ 0 → s ≠ 1 → (0 : ℝ) < s ∧ Real.log (s : ℝ) < 0 :=
    fun {s} h0 h1 => by
      have hpos : (0 : ℝ) < s := lt_of_le_of_ne s.2.1 fun h => h0 (Subtype.ext h.symm)
      exact ⟨hpos, Real.log_neg hpos (lt_of_le_of_ne s.2.2 fun h => h1 (Subtype.ext h))⟩
  obtain ⟨hp, hl⟩ := key hr hr1
  obtain ⟨hp', hl'⟩ := key hr' hr1'
  refine ⟨Real.log (Real.log (r' : ℝ) / Real.log (r : ℝ)), Subtype.ext ?_⟩
  simp only [intervalFlow]
  rw [Real.exp_log (div_pos_of_neg_of_neg hl' hl),
    Real.rpow_def_of_pos hp, mul_div_cancel₀ _ hl.ne, Real.exp_log hp']

/-- A continuous real function with prescribed values at finitely many points. -/
theorem exists_continuousMap_eq {α ι : Type*} [TopologicalSpace α] [NormalSpace α] [T1Space α]
    [Finite ι] {x : ι → α} (hx : Function.Injective x) (v : ι → ℝ) :
    ∃ f : C(α, ℝ), ∀ i, f (x i) = v i := by
  have hfin : (range x).Finite := finite_range x
  have : DiscreteTopology (range x) := hfin.isDiscrete.to_subtype
  obtain ⟨f, hf⟩ := ContinuousMap.exists_restrict_eq hfin.isClosed
    (⟨fun y => v ((Equiv.ofInjective x hx).symm y), continuous_of_discreteTopology⟩ :
      C(range x, ℝ))
  refine ⟨f, fun i => ?_⟩
  have h := congrArg (fun g : C(range x, ℝ) => g ⟨x i, mem_range_self i⟩) hf
  simpa [Equiv.ofInjective_symm_apply] using h

end Knot
