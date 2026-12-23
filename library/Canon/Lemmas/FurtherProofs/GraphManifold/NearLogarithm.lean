/-
Logarithms along maps of plane domains that jump a little.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafPlaneLift
import Canon.Lemmas.Topology.LogPieces
import Mathlib.Analysis.Complex.CoveringMap

/-!
# Logarithms along maps that jump a little

Let `φ` be a map of a simply connected space to the plane, not necessarily continuous, whose values
nearby are joined by short paths.  If `v - z` has a logarithm on the points near each value, then
`φ - z` has a logarithm which grows as along these paths.  So a set covered by small pieces around
values of `φ` has a logarithm of `v - z` if the pieces that meet are joined through the domain.

## Main results

* `exists_log_along`: the logarithm of `φ - z`.
* `exists_log_of_isNear`: the logarithm of `v - z` on a set around the values of `φ`.
-/

open Set Filter Topology Complex

noncomputable section

namespace FurtherProofs.GraphManifold

variable {Y : Type*} [PseudoMetricSpace Y] {q : ℂ → Y} {r s : ℝ} {a b w z : ℂ}

/-- The points near a given point form a connected set. -/
theorem isPreconnected_setOf_isNear {X : Type*} [TopologicalSpace X] (p : X → Y) (r : ℝ) (a : X) :
    IsPreconnected {b | IsNear p r a b} := by
  refine isPreconnected_of_forall a fun b ⟨δ, hδ⟩ => ⟨range δ, ?_, ⟨0, δ.source⟩, ⟨1, δ.target⟩,
    isPreconnected_range δ.continuous⟩
  rintro _ ⟨t, rfl⟩
  exact .of_path hδ t

/-- Along a short path a logarithm grows as the path of logarithms does. -/
theorem IsNear.log_sub_log {L : ℂ → ℂ} (h : IsNear (fun u => q (exp u + z)) r a b)
    (hL : ContinuousOn L {v | IsNear q r (exp a + z) v})
    (hLe : ∀ v, IsNear q r (exp a + z) v → exp (L v) = v - z) :
    L (exp b + z) - L (exp a + z) = b - a := by
  obtain ⟨δ, hδ⟩ := h
  have hc : Continuous fun u => exp u + z := by fun_prop
  have hn : ∀ t, IsNear q r (exp a + z) (exp (δ t) + z) := fun t =>
    .of_path (δ := δ.map hc) (by simpa using hδ) t
  have h1 := log_sub_log_eq_of_isPreconnected (ℓ₁ := fun t => L (exp (δ t) + z)) (ℓ₂ := δ)
    isPreconnected_univ (hL.comp (by fun_prop) fun t _ => hn t) δ.continuous.continuousOn
    (fun t _ => by rw [hLe _ (hn t), add_sub_cancel_right]) (mem_univ 0) (mem_univ 1)
  simpa using h1

/-- A short path which avoids `z`, as a path in the plane without the origin. -/
theorem IsNear.sub (h : IsNear q r w b) (hz : ¬ IsNear q r w z) :
    ∃ (hw : w - z ≠ 0) (hb : b - z ≠ 0),
      IsNear (fun u : {u : ℂ // u ≠ 0} => q (u + z)) r ⟨w - z, hw⟩ ⟨b - z, hb⟩ := by
  obtain ⟨δ, hδ⟩ := h
  have hn : ∀ t, δ t - z ≠ 0 := fun t h0 => hz (sub_eq_zero.1 h0 ▸ .of_path hδ t)
  refine ⟨by simpa using hn 0, by simpa using hn 1,
    ⟨⟨fun t => ⟨δ t - z, hn t⟩, by fun_prop⟩, by simp, by simp⟩, ?_⟩
  simpa using hδ

/-- **Logarithms along maps that jump a little.**  Let `φ` be a map, not necessarily continuous, of
a simply connected space to the plane whose values nearby are joined by short paths, and suppose
that `v - z` has a logarithm on the points near each value.  Then `φ - z` has a logarithm whose
values nearby are joined by paths of logarithms of short paths. -/
theorem exists_log_along {B : Type*} [TopologicalSpace B] [SimplyConnectedSpace B]
    [LocallyPathConnectedSpace B] {φ : B → ℂ} (hφ : ∀ a, ∀ᶠ b in 𝓝 a, IsNear q s (φ a) (φ b))
    (hlog : ∀ a, ∃ L : ℂ → ℂ, ContinuousOn L {v | IsNear q (3 * s) (φ a) v} ∧
      ∀ v, IsNear q (3 * s) (φ a) v → exp (L v) = v - z) :
    ∃ Λ : B → ℂ, (∀ b, exp (Λ b) = φ b - z) ∧
      ∀ a, ∀ᶠ b in 𝓝 a, IsNear (fun u => q (exp u + z)) s (Λ a) (Λ b) := by
  obtain ⟨a₀⟩ : Nonempty B := inferInstance
  have hs : 0 < s := (hφ a₀).self_of_nhds.pos
  have hz : ∀ a, ¬ IsNear q (3 * s) (φ a) z := fun a h => by
    obtain ⟨L, -, hL⟩ := hlog a
    exact exp_ne_zero _ ((hL z h).trans (sub_self z))
  have h0 : ∀ a, φ a - z ≠ 0 := fun a h =>
    hz a (sub_eq_zero.1 h ▸ .refl q (by linarith) _)
  obtain ⟨Λ, -, hΛ, hnear⟩ := exists_lift_of_isNear (π := fun u : {u : ℂ // u ≠ 0} => q (u + z))
    (φ := fun b => (⟨φ b - z, h0 b⟩ : {u : ℂ // u ≠ 0})) (ε := s) (a₀ := a₀)
    (c₀ := log (φ a₀ - z)) isCoveringMap_exp
    (fun a => (hφ a).mono fun b hb => (hb.sub fun h => hz a (h.mono (by linarith))).2.2)
    (fun t a b ha hb hab => by
      obtain ⟨L, hL, hLe⟩ := hlog t
      have ha' : exp a + z = φ t := eq_sub_iff_add_eq.1 (congrArg Subtype.val ha)
      have hb' : exp b + z = φ t := eq_sub_iff_add_eq.1 (congrArg Subtype.val hb)
      have := IsNear.log_sub_log hab (L := L) (by rwa [ha']) (by rwa [ha'])
      rw [ha', hb', sub_self] at this
      exact (sub_eq_zero.1 this.symm).symm) (Subtype.ext (exp_log (h0 a₀)))
  exact ⟨Λ, fun b => congrArg Subtype.val (hΛ b), hnear⟩

/-- **Logarithms around the values of a map that jumps a little.**  Let `φ` be such a map on a
simply connected plane domain with values away from `z`, and let small open pieces `R i` around
points near values of `φ` cover the set `K`.  If two pieces that meet belong to points of the domain
which are joined by a path with values near the first one, then `v - z` has a logarithm on `K`. -/
theorem exists_log_of_isNear (hq : Continuous q) {s ρ : ℝ} {z : ℂ}
    (hlog : ∀ w, ¬ IsNear q ρ w z → ∃ L : ℂ → ℂ, ContinuousOn L {v | IsNear q (8 * s) w v} ∧
      ∀ v, IsNear q (8 * s) w v → Complex.exp (L v) = v - z)
    {D : Set ℂ} (hD : IsOpen D) [SimplyConnectedSpace D] {φ : ℂ → ℂ}
    (hφ : ∀ a ∈ D, ∀ᶠ b in 𝓝 a, IsNear q s (φ a) (φ b)) (hz : ∀ a ∈ D, ¬ IsNear q ρ (φ a) z)
    {ι : Type*} {x x' : ι → ℂ} (hx : ∀ i, x i ∈ D) (hx' : ∀ i, IsNear q s (φ (x i)) (x' i))
    {R : ι → Set ℂ} (hR : ∀ i, IsOpen (R i)) (hRx : ∀ i, ∀ v ∈ R i, IsNear q s (x' i) v)
    {K : Set ℂ} (hK : K ⊆ ⋃ i, R i) (hadj : ∀ i j, (R i ∩ R j).Nonempty →
      ∃ δ : Path (x i) (x j), ∀ t, δ t ∈ D ∧ IsNear q s (φ (x i)) (φ (δ t))) :
    ∃ L : ℂ → ℂ, ContinuousOn L K ∧ ∀ v ∈ K, Complex.exp (L v) = v - z := by
  have := hD.locallyPathConnectedSpace
  obtain ⟨a₀⟩ : Nonempty D := inferInstance
  have hs : 0 < s := (hφ a₀ a₀.2).self_of_nhds.pos
  -- the logarithm of `φ - z` on the domain
  obtain ⟨Λ, hΛ, hnear⟩ := exists_log_along (B := D) (q := q) (s := s) (z := z) (φ := fun a => φ a)
    (fun a => continuous_subtype_val.continuousAt.eventually (hφ a a.2)) fun a => by
      obtain ⟨L, hL, hLe⟩ := hlog _ (hz a a.2)
      have hsub : {v | IsNear q (3 * s) (φ a) v} ⊆ {v | IsNear q (8 * s) (φ a) v} :=
        fun v hv => IsNear.mono hv (by linarith)
      exact ⟨L, hL.mono hsub, fun v hv => hLe v (hsub hv)⟩
  -- logarithms near the values `φ (x i)` which continue it
  have hM : ∀ i, ∃ M : ℂ → ℂ, ContinuousOn M {v | IsNear q (8 * s) (φ (x i)) v} ∧
      (∀ v, IsNear q (8 * s) (φ (x i)) v → exp (M v) = v - z) ∧ M (φ (x i)) = Λ ⟨x i, hx i⟩ := by
    intro i
    obtain ⟨L, hL, hLe⟩ := hlog _ (hz _ (hx i))
    refine ⟨fun v => L v + (Λ ⟨x i, hx i⟩ - L (φ (x i))), hL.add continuousOn_const,
      fun v hv => ?_, add_sub_cancel _ _⟩
    have hne : φ (x i) - z ≠ 0 := hΛ ⟨x i, hx i⟩ ▸ exp_ne_zero _
    rw [exp_add, exp_sub, hΛ, hLe v hv, hLe _ (.refl q (by linarith) _), div_self hne, mul_one]
  choose M hMc hMe hM₀ using hM
  have hsub : ∀ {i w r}, IsNear q (8 * s - r) (φ (x i)) w →
      {v | IsNear q r w v} ⊆ {v | IsNear q (8 * s) (φ (x i)) v} :=
    fun h v hv => (h.trans hv).mono (by linarith)
  -- neighbouring ones agree
  have hagree : ∀ i j, ∀ v ∈ R i, v ∈ R j → M i v = M j v := by
    intro i j v hi hj
    obtain ⟨δ, hδ⟩ := hadj i j ⟨v, hi, hj⟩
    have hloc : IsLocallyConstant fun t => M i (φ (δ t)) - Λ ⟨δ t, (hδ t).1⟩ := by
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
      have hc : Continuous fun t => (⟨δ t, (hδ t).1⟩ : D) := by fun_prop
      filter_upwards [hc.continuousAt.eventually (hnear ⟨δ t, (hδ t).1⟩)] with t' ht'
      have h1 : exp (Λ ⟨δ t, (hδ t).1⟩) + z = φ (δ t) := by rw [hΛ, sub_add_cancel]
      have h2 : exp (Λ ⟨δ t', (hδ t').1⟩) + z = φ (δ t') := by rw [hΛ, sub_add_cancel]
      have h3 := hsub (i := i) (r := s) ((hδ t).2.mono (by linarith))
      have := IsNear.log_sub_log ht' (L := M i) (by rw [h1]; exact (hMc i).mono h3)
        (by rw [h1]; exact fun v hv => hMe i v (h3 hv))
      rw [h1, h2] at this
      linear_combination this
    have h1 := hloc.apply_eq_of_preconnectedSpace 1 0
    simp only [Path.source, Path.target, hM₀, sub_self] at h1
    have hij : IsNear q s (φ (x i)) (φ (x j)) := by simpa using (hδ 1).2
    have h3 := hsub (i := i) (r := 3 * s) (hij.mono (by linarith))
    have h4 := hsub (i := j) (r := 3 * s) (.refl q (by linarith) _)
    have := log_sub_log_eq_of_isPreconnected (isPreconnected_setOf_isNear q (3 * s) (φ (x j)))
      ((hMc i).mono h3) ((hMc j).mono h4)
      (fun v hv => (hMe i v (h3 hv)).trans (hMe j v (h4 hv)).symm) (.refl q (by linarith) _)
      (((hx' j).trans (hRx j v hj)).mono (by linarith))
    linear_combination this + h1 - hM₀ j
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, fun v hv => by simpa using hK hv, fun v hv => by simpa using hK hv⟩
  have hK' : ∀ v ∈ K, ∃ i, v ∈ R i := fun v hv => mem_iUnion.1 (hK hv)
  choose! i hi using hK'
  have hv' : ∀ v ∈ K, IsNear q (8 * s) (φ (x (i v))) v := fun v hv =>
    ((hx' _).trans (hRx _ v (hi v hv))).mono (by linarith)
  refine ⟨fun v => M (i v) v, fun v hv => ?_, fun v hv => hMe _ _ (hv' v hv)⟩
  refine ((hMc (i v)).continuousAt ((isOpen_setOf_isNear hq _ _).mem_nhds
    (hv' v hv))).continuousWithinAt.congr_of_eventuallyEq ?_ rfl
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((hR _).mem_nhds (hi v hv))]
    with w hw hw'
  exact hagree _ _ w (hi w hw) hw'

end FurtherProofs.GraphManifold
