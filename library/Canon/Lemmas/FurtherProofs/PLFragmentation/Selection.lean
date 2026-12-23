/-
Selections among finitely many affine maps, read in coordinates, and the fixed points of
piecewise linear families of contractions of the line.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Selections among affine maps and piecewise linear fixed points

A continuous map between subsets of vector spaces is piecewise linear when at every point its
value is the value of one of finitely many affine maps.  Here the second condition is read in
coordinates `ι : X → V`, so that it applies to subsets of `V`, to products of such subsets, and to
maps defined on them.

* `PLFamily.IsSelection ι f`: at every point `x` the value `f x` is `a (ι x)` for a member `a` of
  one finite set of affine maps.
* `PLFamily.lipschitzWith_of_selection`: a continuous function of one real variable that is
  a selection among finitely many affine functions is Lipschitz; the largest slope is a constant.
* `PLFamily.exists_fixedPoint`: in a continuous family of functions `ℝ → ℝ`, over any
  parameter space, that is a selection among finitely many affine maps with slopes smaller than
  one, every member has one fixed point, and this point is again a continuous selection of the
  parameter.
-/

open Set Filter Topology NNReal

namespace PLFamily

section Selection

variable {X Y U V W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

/-- The map `f : X → W` is a selection among finitely many affine maps `V → W` of the coordinate
`ι : X → V`. -/
def IsSelection (ι : X → V) (f : X → W) : Prop :=
  ∃ A : Finset (V →ᵃ[ℝ] W), ∀ x, ∃ a ∈ A, f x = a (ι x)

/-- An affine map of the coordinate is a selection. -/
theorem isSelection_affine (ι : X → V) (a : V →ᵃ[ℝ] W) : IsSelection ι fun x => a (ι x) :=
  ⟨{a}, fun _ => ⟨a, Finset.mem_singleton_self a, rfl⟩⟩

/-- A map that agrees with a selection is a selection. -/
theorem IsSelection.congr {ι : X → V} {f g : X → W} (hf : IsSelection ι f) (h : ∀ x, g x = f x) :
    IsSelection ι g := by
  rwa [funext h]

/-- A constant map is a selection. -/
theorem isSelection_const (ι : X → V) (c : W) : IsSelection ι fun _ => c :=
  isSelection_affine ι (AffineMap.const ℝ V c)

/-- Selections compose. -/
theorem IsSelection.comp {ι : X → V} {κ : Y → W} {g : Y → U} {f : X → Y} (hg : IsSelection κ g)
    (hf : IsSelection ι fun x => κ (f x)) : IsSelection ι fun x => g (f x) := by
  classical
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hg
  refine ⟨Finset.image₂ (fun b a => b.comp a) B A, fun x => ?_⟩
  obtain ⟨a, ha, hfa⟩ := hA x
  obtain ⟨b, hb, hgb⟩ := hB (f x)
  exact ⟨b.comp a, Finset.mem_image₂_of_mem hb ha, hgb.trans (congrArg b hfa)⟩

/-- A selection followed by an affine map is a selection. -/
theorem IsSelection.affine_comp {ι : X → V} {f : X → W} (hf : IsSelection ι f) (b : W →ᵃ[ℝ] U) :
    IsSelection ι fun x => b (f x) :=
  (isSelection_affine (id : W → W) b).comp hf

/-- The pair of two selections is a selection. -/
theorem IsSelection.prodMk {ι : X → V} {f : X → W} {g : X → U} (hf : IsSelection ι f)
    (hg : IsSelection ι g) : IsSelection ι fun x => (f x, g x) := by
  classical
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hg
  refine ⟨Finset.image₂ (fun a b => a.prod b) A B, fun x => ?_⟩
  obtain ⟨a, ha, hfa⟩ := hA x
  obtain ⟨b, hb, hgb⟩ := hB x
  exact ⟨a.prod b, Finset.mem_image₂_of_mem ha hb, by simp [hfa, hgb]⟩

/-- The difference of two selections is a selection. -/
theorem IsSelection.sub {ι : X → V} {f g : X → W} (hf : IsSelection ι f) (hg : IsSelection ι g) :
    IsSelection ι fun x => f x - g x :=
  (hf.prodMk hg).affine_comp (LinearMap.fst ℝ W W - LinearMap.snd ℝ W W).toAffineMap

/-- A map that takes at every point the value of one of two selections is a selection. -/
theorem IsSelection.of_or {ι : X → V} {f g h : X → W} (hf : IsSelection ι f)
    (hg : IsSelection ι g) (hh : ∀ x, h x = f x ∨ h x = g x) : IsSelection ι h := by
  classical
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hg
  refine ⟨A ∪ B, fun x => ?_⟩
  rcases hh x with hx | hx
  · obtain ⟨a, ha, hfa⟩ := hA x
    exact ⟨a, Finset.mem_union_left B ha, hx.trans hfa⟩
  · obtain ⟨b, hb, hgb⟩ := hB x
    exact ⟨b, Finset.mem_union_right A hb, hx.trans hgb⟩

/-- The maximum of two real selections is a selection. -/
theorem IsSelection.max {ι : X → V} {f g : X → ℝ} (hf : IsSelection ι f) (hg : IsSelection ι g) :
    IsSelection ι fun x => max (f x) (g x) :=
  hf.of_or hg fun x => max_choice (f x) (g x)

/-- The minimum of two real selections is a selection. -/
theorem IsSelection.min {ι : X → V} {f g : X → ℝ} (hf : IsSelection ι f) (hg : IsSelection ι g) :
    IsSelection ι fun x => min (f x) (g x) :=
  hf.of_or hg fun x => min_choice (f x) (g x)

end Selection

section Line

/-- A continuous selection among affine functions with slopes at most `L` grows at most with slope
`L`. -/
theorem le_add_of_selection {φ : ℝ → ℝ} (hφ : Continuous φ) {A : Finset (ℝ × ℝ)}
    (hA : ∀ s, ∃ a ∈ A, φ s = a.1 * s + a.2) {L : ℝ} (hL : ∀ a ∈ A, a.1 ≤ L) {x y : ℝ}
    (hxy : x ≤ y) : φ y ≤ φ x + L * (y - x) := by
  refine image_le_of_liminf_slope_right_le_deriv_boundary (a := x) (b := y)
    (B := fun z => φ x + L * (z - x)) (B' := fun _ => L) hφ.continuousOn (by simp)
    (by fun_prop) (fun z _ => ?_) (fun z _ r hr => ?_) (right_mem_Icc.2 hxy)
  · simpa using (((hasDerivAt_id z).sub_const x).const_mul L).const_add (φ x) |>.hasDerivWithinAt
  · have hev : ∀ᶠ w in 𝓝[>] z, ∀ a ∈ A, φ w = a.1 * w + a.2 → φ z = a.1 * z + a.2 := by
      rw [Filter.eventually_all_finset]
      intro a _
      by_cases haz : φ z = a.1 * z + a.2
      · exact Eventually.of_forall fun _ _ => haz
      · have hne : ∀ᶠ w in 𝓝 z, φ w ≠ a.1 * w + a.2 :=
          (isOpen_ne_fun hφ (by fun_prop : Continuous fun w => a.1 * w + a.2)).mem_nhds haz
        exact (hne.filter_mono nhdsWithin_le_nhds).mono fun w hw h => absurd h hw
    refine (hev.and self_mem_nhdsWithin).frequently.mono fun w hw => ?_
    obtain ⟨a, ha, hwa⟩ := hA w
    have hz := hw.1 a ha hwa
    have hwz : (0 : ℝ) < w - z := sub_pos.2 hw.2
    rw [slope_def_field, hwa, hz, show a.1 * w + a.2 - (a.1 * z + a.2) = a.1 * (w - z) by ring,
      mul_div_assoc, div_self hwz.ne', mul_one]
    exact (hL a ha).trans_lt hr

/-- A continuous function of one real variable that is a selection among finitely many affine
functions is Lipschitz, and a bound of the slopes is a constant. -/
theorem lipschitzWith_of_selection {φ : ℝ → ℝ} (hφ : Continuous φ) {A : Finset (ℝ × ℝ)}
    (hA : ∀ s, ∃ a ∈ A, φ s = a.1 * s + a.2) {L : ℝ≥0} (hL : ∀ a ∈ A, |a.1| ≤ L) :
    LipschitzWith L φ := by
  classical
  refine LipschitzWith.of_le_add_mul L fun x y => ?_
  rcases le_total y x with hyx | hxy
  · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hyx)]
    exact le_add_of_selection hφ hA (fun a ha => (le_abs_self _).trans (hL a ha)) hyx
  · have hA' : ∀ s, ∃ a ∈ A.image (fun a => -a), -φ s = a.1 * s + a.2 := fun s => by
      obtain ⟨a, ha, hsa⟩ := hA s
      exact ⟨-a, Finset.mem_image_of_mem _ ha, by rw [hsa]; simp; ring⟩
    have h := le_add_of_selection hφ.neg hA' (L := L) (fun a ha => by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
      exact (neg_le_abs b.1).trans (hL b hb)) hxy
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hxy)]
    simp only [Pi.neg_apply] at h
    linarith

end Line

section FixedPoint

variable {Z E : Type*} [TopologicalSpace Z] [AddCommGroup E] [Module ℝ E]

/-- **Piecewise linear fixed points.**  Let `φ` be a continuous family of functions `ℝ → ℝ` over a
space `Z` with coordinate `ι : Z → E`, and suppose that `φ` is a selection among finitely many
affine maps whose slopes in the direction of `ℝ` are at most `K < 1`.  Then every member of
the family has exactly one fixed point, and this point is a continuous selection of the
parameter. -/
theorem exists_fixedPoint {ι : Z → E} {φ : ℝ × Z → ℝ} (hφ : Continuous φ)
    {A : Finset (ℝ × E →ᵃ[ℝ] ℝ)} (hA : ∀ p : ℝ × Z, ∃ a ∈ A, φ p = a (p.1, ι p.2)) {K : ℝ≥0}
    (hK : K < 1) (hAK : ∀ a ∈ A, |a.linear (1, 0)| ≤ K) :
    ∃ τ : Z → ℝ, Continuous τ ∧ IsSelection ι τ ∧ ∀ s z, φ (s, z) = s ↔ s = τ z := by
  classical
  have hsplit : ∀ (a : ℝ × E →ᵃ[ℝ] ℝ) (s : ℝ) (e : E),
      a (s, e) = a.linear (1, 0) * s + a (0, e) := fun a s e => by
    have h := a.map_vadd (0, e) (s • ((1 : ℝ), (0 : E)))
    rw [map_smul] at h
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, smul_zero, vadd_eq_add, Prod.mk_add_mk,
      add_zero, zero_add] at h
    rw [h, mul_comm]
  have hcontr : ∀ z, ContractingWith K fun s => φ (s, z) := fun z => by
    refine ⟨hK, lipschitzWith_of_selection (A := A.image fun a => (a.linear (1, 0), a (0, ι z)))
      (by fun_prop) (fun s => ?_) fun a ha => ?_⟩
    · obtain ⟨a, ha, hsa⟩ := hA (s, z)
      exact ⟨_, Finset.mem_image_of_mem _ ha, by rw [hsa]; exact hsplit a s (ι z)⟩
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
      exact hAK b hb
  have hfix : ∀ z, φ (ContractingWith.fixedPoint _ (hcontr z), z) =
      ContractingWith.fixedPoint _ (hcontr z) := fun z =>
    ContractingWith.fixedPoint_isFixedPt (hcontr z)
  refine ⟨fun z => ContractingWith.fixedPoint _ (hcontr z), ?_, ?_, fun s z =>
    ⟨fun h => ContractingWith.fixedPoint_unique (hcontr z) h, fun h => h ▸ hfix z⟩⟩
  · rw [continuous_iff_continuousAt]
    intro z
    set s := ContractingWith.fixedPoint _ (hcontr z) with hs
    have hle : ∀ z', dist (ContractingWith.fixedPoint _ (hcontr z')) s ≤
        dist s (φ (s, z')) / (1 - K) := fun z' => by
      rw [dist_comm]
      exact ContractingWith.dist_fixedPoint_le (hcontr z') s
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) hle ?_)
    have hlim : Tendsto (fun z' => dist s (φ (s, z')) / (1 - K)) (𝓝 z)
        (𝓝 (dist s (φ (s, z)) / (1 - K))) :=
      (by fun_prop : Continuous fun z' => dist s (φ (s, z')) / (1 - (K : ℝ))).tendsto z
    rwa [hs, hfix z, dist_self, zero_div] at hlim
  · refine ⟨A.image fun a => (1 - a.linear (1, 0))⁻¹ •
      a.comp (LinearMap.inr ℝ ℝ E).toAffineMap, fun z => ?_⟩
    obtain ⟨a, ha, hza⟩ := hA (ContractingWith.fixedPoint _ (hcontr z), z)
    refine ⟨_, Finset.mem_image_of_mem _ ha, ?_⟩
    have h1 : (0 : ℝ) < 1 - a.linear (1, 0) :=
      sub_pos.2 (((le_abs_self _).trans (hAK a ha)).trans_lt hK)
    have h2 := (hfix z).symm.trans (hza.trans (hsplit _ _ _))
    simp only [AffineMap.coe_smul, Pi.smul_apply, AffineMap.coe_comp, Function.comp_apply,
      LinearMap.coe_toAffineMap, LinearMap.inr_apply, smul_eq_mul]
    rw [eq_inv_mul_iff_mul_eq₀ h1.ne', sub_mul, one_mul, sub_eq_iff_eq_add']
    exact h2

end FixedPoint

end PLFamily
