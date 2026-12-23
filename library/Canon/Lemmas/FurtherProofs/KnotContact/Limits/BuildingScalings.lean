/-
The scalings at which the discs of a building are seen, and their sizes.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.OnePuncture
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.FixedEnds

/-!
# Scalings and sizes for buildings of counted discs

Near a building some discs are seen at scalings that keep the target, and others where covectors are
short or long.  There the target leads to that of the lower or of the upper data.

## Main results

* `KnotContact.Compactness.Target.leadsTo_of_le`, `KnotContact.Compactness.Target.leadsTo_of_ge`:
  where covectors are short or long.
* `KnotContact.DiscKind.IsRealised.isSizedDisc`: the sizes of the discs of a kind.
-/

open Set Filter Topology

noncomputable section

namespace KnotContact

namespace Compactness.Target

variable {T T' : Target} (hT' : ∀ c : ℝ, 0 < c → (T'.scale c).IsSame T') {S : ℝ → Set ℝˣ}
include hT'

/-- Where covectors are short, scalings lead to an invariant target that agrees with `T` there. -/
theorem leadsTo_of_le {r : ℝ} (hr : 0 < r) (h : ∀ z ∈ punctured, ‖z.2‖ ≤ r → T.acs z = T'.acs z ∧
    T.weight z = T'.weight z) (hS : ∀ ε > 0, ∀ c ∈ S ε, ε⁻¹ < (c : ℝ)) : T.LeadsTo S T' := by
  intro ε c hε hε' hc
  have h1 (n) : 0 < (c n : ℝ) := (inv_pos.2 (hε n)).trans (hS _ (hε n) _ (hc n))
  refine ⟨h1, tendstoTarget_of_mem (A := {z | z ∈ punctured ∧ ‖z.2‖ ≤ r}) (T := fun _ => T)
    (fun _ => ⟨fun z hz => (h z hz.1 hz.2).1, fun z hz => (h z hz.1 hz.2).2⟩) (fun _ => .refl _)
    (fun n => hT' _ (inv_pos.2 (h1 n))) fun x hx => ?_⟩
  have hO : IsOpen {y : Phase | ‖y.2‖ < ‖x.2‖ + 1} := isOpen_lt (by fun_prop) continuous_const
  refine ⟨_, (isOpen_punctured.inter hO).mem_nhds ⟨hx, lt_add_one ‖x.2‖⟩, ?_⟩
  have h2 : Tendsto (fun n => ε n * (‖x.2‖ + 1)) atTop (𝓝 0) := by simpa using hε'.mul_const _
  filter_upwards [h2.eventually_le_const hr] with n hn y hy
  refine ⟨smul_ne_zero (inv_ne_zero (h1 n).ne') hy.1, le_trans ?_ hn⟩
  rw [scaleFibre, norm_smul, Real.norm_of_nonneg (inv_pos.2 (h1 n)).le]
  exact mul_le_mul (inv_lt_of_inv_lt₀ (hε n) (hS _ (hε n) _ (hc n))).le hy.2.le (norm_nonneg _)
    (hε n).le

/-- Where covectors are long, scalings lead to an invariant target that agrees with `T` there. -/
theorem leadsTo_of_ge {r : ℝ} (h : ∀ z ∈ punctured, r ≤ ‖z.2‖ → T.acs z = T'.acs z ∧
    T.weight z = T'.weight z) (hS : ∀ ε > 0, ∀ c ∈ S ε, 0 < (c : ℝ) ∧ (c : ℝ) < ε) :
    T.LeadsTo S T' := by
  intro ε c hε hε' hc
  have h1 (n) := hS _ (hε n) _ (hc n)
  refine ⟨fun n => (h1 n).1, tendstoTarget_of_mem (A := {z | z ∈ punctured ∧ r ≤ ‖z.2‖})
    (T := fun _ => T) (fun _ => ⟨fun z hz => (h z hz.1 hz.2).1, fun z hz => (h z hz.1 hz.2).2⟩)
    (fun _ => .refl _) (fun n => hT' _ (inv_pos.2 (h1 n).1)) fun x hx => ?_⟩
  have h2 : 0 < ‖x.2‖ / 2 := half_pos (norm_pos_iff.2 hx)
  have hO : IsOpen {y : Phase | ‖x.2‖ / 2 < ‖y.2‖} := isOpen_lt continuous_const (by fun_prop)
  refine ⟨_, hO.mem_nhds (half_lt_self (norm_pos_iff.2 hx)), ?_⟩
  have h3 := (tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.2 ⟨hε', .of_forall hε⟩)).atTop_mul_const h2
  filter_upwards [h3.eventually_ge_atTop r] with n hn y hy
  have h4 : 0 < ‖y.2‖ := h2.trans hy
  refine ⟨smul_ne_zero (inv_ne_zero (h1 n).1.ne') (norm_pos_iff.1 h4), hn.trans ?_⟩
  rw [scaleFibre, norm_smul, Real.norm_of_nonneg (inv_pos.2 (h1 n).1).le]
  exact mul_le_mul (inv_anti₀ (h1 n).1 (h1 n).2.le) hy.le h2.le (inv_pos.2 (h1 n).1).le

end Compactness.Target

open Compactness

namespace DiscKind

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {ι : Type} {𝒯 : Set Target}
  {T : Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {F : ι → S.FramedChord} {κ : ℤ →+ ℤ}
  {X Y : Type} {𝒟 : DiscKind X Y} {back : HalfMap → HalfMap} {x : X → ι} {y : Y → ι}

/-- **The size of a disc** of a kind that is no cylinder. -/
theorem IsRealised.isSizedDisc (h𝒟 : 𝒟.IsRealised back T L R V F κ x y) (h : IsSetting 𝒯 L R V)
    (hT : T ∈ 𝒯) (D : 𝒟.Disc) (hne : 𝒟.arity D = 1 → ∀ i, y (𝒟.chord D i) ≠ x (𝒟.top D)) :
    IsSizedDisc 𝒯 T L R V (back (𝒟.map D))
      (V.size (x (𝒟.top D)) - ∑ i, V.size (y (𝒟.chord D i))) := by
  obtain ⟨-, u, hu, hdisc, -⟩ := h𝒟.exists_isEndDisc D
  refine ⟨hT, hdisc.size_pos h hT fun hk => ?_, _, _, _, _, u, hdisc, rfl, hu⟩
  rw [Fintype.card_fin] at hk
  exact hdisc.sum_action_lt h hT hk (hne hk)

end DiscKind

end KnotContact

end
