/-
The double of a space along a subset, with a collar, as a double mapping cylinder.
-/
import Canon.Lemmas.TopManifold.CollarDouble.Basic
import Canon.Topology.Homotopy.DoubleMappingCylinder
import Mathlib.Topology.MetricSpace.Sequences

/-!
# The double with a collar

The proofs form the double of a space `X` along a subset `Y`, with a collar, as the subspace
`X × {-1, 1} ∪ Y × [-1, 1]` of `X × ℝ`.  For closed `Y`, for instance the boundary of a manifold
`X`, it is the official double mapping cylinder of the inclusion of `Y` into `X` with itself.

## Main results

* `Published2.Links.CollarDouble.exists_homeomorph`
* `Published2.Links.CollarDouble.isClosed_of_homeomorph`: closed subsets are needed.
-/

open Set Function Topology Filter unitInterval DoubleMappingCylinder

namespace Published2.Links.CollarDouble

variable {X : Type*} [TopologicalSpace X] {Y : Set X}

/-- The inclusion of `Y` into `X`. -/
abbrev incl (Y : Set X) : C(Y, X) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The cylinder over `Y` and the two copies of `X`, as parts of `X × ℝ`. -/
def place (Y : Set X) : Y × I ⊕ X ⊕ X → X × ℝ :=
  Sum.elim (fun p => (p.1, 2 * (p.2 : ℝ) - 1)) (Sum.elim (fun x => (x, -1)) fun x => (x, 1))

omit [TopologicalSpace X] in
/-- The double consists of these parts. -/
theorem range_place : range (place Y) = TopManifold.collarDouble Y := by
  ext ⟨x, s⟩
  constructor
  · rintro ⟨⟨y, t⟩ | x | x, h⟩ <;> rw [← h]
    · exact .inr ⟨y.2, (abs_le.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩ :
        |2 * (t : ℝ) - 1| ≤ 1)⟩
    · exact .inl ((abs_neg _).trans abs_one)
    · exact .inl abs_one
  · rintro (h | ⟨hx, hs⟩)
    · rcases eq_or_eq_neg_of_abs_eq h with h | h
      · exact ⟨.inr (.inr x), Prod.ext rfl h.symm⟩
      · exact ⟨.inr (.inl x), Prod.ext rfl h.symm⟩
    · have h := abs_le.1 hs
      exact ⟨.inl (⟨x, hx⟩, ⟨(s + 1) / 2, by linarith, by linarith⟩), Prod.ext rfl (by
        show 2 * ((s + 1) / 2) - 1 = s
        ring)⟩

/-- The parts meet where they are glued in the double mapping cylinder. -/
theorem mk_eq_of_place_eq {p q : Y × I ⊕ X ⊕ X} (h : place Y p = place Y q) :
    Quot.mk (Glue (incl Y) (incl Y)) p = Quot.mk _ q := by
  have h0 : ∀ (y : Y) (t : I) (x : X), place Y (.inl (y, t)) = (x, -1) →
      Quot.mk (Glue (incl Y) (incl Y)) (.inl (y, t)) = Quot.mk _ (.inr (.inl x)) := by
    rintro y t x h
    obtain ⟨rfl, ht⟩ := Prod.ext_iff.1 h
    obtain rfl : t = 0 := Subtype.ext (by
      change 2 * (t : ℝ) - 1 = -1 at ht
      show (t : ℝ) = 0
      linarith)
    exact Quot.sound (.inl ⟨y, rfl, rfl⟩)
  have h1 : ∀ (y : Y) (t : I) (x : X), place Y (.inl (y, t)) = (x, 1) →
      Quot.mk (Glue (incl Y) (incl Y)) (.inl (y, t)) = Quot.mk _ (.inr (.inr x)) := by
    rintro y t x h
    obtain ⟨rfl, ht⟩ := Prod.ext_iff.1 h
    obtain rfl : t = 1 := Subtype.ext (by
      change 2 * (t : ℝ) - 1 = 1 at ht
      show (t : ℝ) = 1
      linarith)
    exact Quot.sound (.inr ⟨y, rfl, rfl⟩)
  rcases p with ⟨y, t⟩ | x | x <;> rcases q with ⟨y', t'⟩ | x' | x'
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain rfl : y = y' := Subtype.ext h1
    obtain rfl : t = t' := Subtype.ext (by
      change 2 * (t : ℝ) - 1 = 2 * (t' : ℝ) - 1 at h2
      linarith)
    rfl
  · exact h0 y t x' h
  · exact h1 y t x' h
  · exact (h0 y' t' x h.symm).symm
  · rw [show x = x' from congrArg Prod.fst h]
  · exact absurd (congrArg Prod.snd h) (by norm_num [place])
  · exact (h1 y' t' x h.symm).symm
  · exact absurd (congrArg Prod.snd h) (by norm_num [place])
  · rw [show x = x' from congrArg Prod.fst h]

/-- **The double with a collar** along a closed subset `Y` of `X` is the official double mapping
cylinder of the inclusion of `Y` and itself.  The two copies of `X` lie at the heights `-1` and `1`,
and the cylinder over `Y` lies between them. -/
theorem exists_homeomorph (hY : IsClosed Y) :
    ∃ e : DoubleMappingCylinder (incl Y) (incl Y) ≃ₜ TopManifold.collarDouble Y,
      (∀ x, (e (inl _ _ x) : X × ℝ) = (x, -1)) ∧ (∀ x, (e (inr _ _ x) : X × ℝ) = (x, 1)) ∧
      ∀ p, (e (cyl _ _ p) : X × ℝ) = (p.1.1, 2 * (p.2 : ℝ) - 1) := by
  have hcyl : IsClosedEmbedding fun p : Y × I => (p.1.1, 2 * (p.2 : ℝ) - 1) :=
    hY.isClosedEmbedding_subtypeVal.prodMap (g := fun t : I => 2 * (t : ℝ) - 1)
      ((by fun_prop : Continuous fun t : I => 2 * (t : ℝ) - 1).isClosedEmbedding
        fun s t h => Subtype.ext (by simpa using h))
  have hc : Continuous (place Y) := hcyl.continuous.sumElim (by fun_prop)
  have hcl : ∀ c : ℝ, IsClosedMap fun x : X => (x, c) := fun c C hC => by
    rw [← prod_singleton]
    exact hC.prod isClosed_singleton
  have hclosed : IsClosedMap (place Y) :=
    isClosedMap_sumElim.2 ⟨hcyl.isClosedMap, isClosedMap_sumElim.2 ⟨hcl _, hcl _⟩⟩
  have hF : ∀ p q, Glue (incl Y) (incl Y) p q → place Y p = place Y q := by
    rintro p q (⟨y, rfl, rfl⟩ | ⟨y, rfl, rfl⟩) <;> exact Prod.ext rfl (by norm_num [place])
  let F : DoubleMappingCylinder (incl Y) (incl Y) → TopManifold.collarDouble Y :=
    Quot.lift (fun p => ⟨place Y p, range_place.subset ⟨p, rfl⟩⟩)
      fun p q h => Subtype.ext (hF p q h)
  have hFc : Continuous F := continuous_quot_lift _ (hc.subtype_mk _)
  have hFi : Bijective F := by
    constructor
    · rintro ⟨p⟩ ⟨q⟩ h
      exact mk_eq_of_place_eq (congrArg Subtype.val h)
    · rintro ⟨z, hz⟩
      obtain ⟨p, rfl⟩ := range_place.superset hz
      exact ⟨Quot.mk _ p, rfl⟩
  have hFcl : IsClosedMap F := fun C hC => by
    have : F '' C = Subtype.val ⁻¹' (place Y '' (Quot.mk _ ⁻¹' C)) := by
      ext z
      constructor
      · rintro ⟨⟨p⟩, hp, rfl⟩
        exact ⟨p, hp, rfl⟩
      · rintro ⟨p, hp, h⟩
        exact ⟨Quot.mk _ p, hp, Subtype.ext h⟩
    rw [this]
    exact (hclosed _ (hC.preimage continuous_quot_mk)).preimage continuous_subtype_val
  exact ⟨(Equiv.ofBijective F hFi).toHomeomorphOfContinuousClosed hFc hFcl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl⟩

/-- **Only closed subsets** of a metric space have this property: at a point of the closure that is
not in `Y` the cylinder comes arbitrarily close to the first copy of `X` in `X × ℝ`, but not in the
double mapping cylinder. -/
theorem isClosed_of_homeomorph {X : Type*} [MetricSpace X] {Y : Set X}
    (e : DoubleMappingCylinder (incl Y) (incl Y) ≃ₜ TopManifold.collarDouble Y)
    (h0 : ∀ x, (e (inl _ _ x) : X × ℝ) = (x, -1))
    (h : ∀ p, (e (cyl _ _ p) : X × ℝ) = (p.1.1, 2 * (p.2 : ℝ) - 1)) : IsClosed Y := by
  refine isClosed_of_closure_subset fun x hx => by_contra fun hxY => ?_
  obtain ⟨y, hy, hlim⟩ := mem_closure_iff_seq_limit.1 hx
  let d : Y → ℝ := fun y => min 1 (dist y.1 x)
  have hd (y : Y) : 0 < d y := lt_min one_pos (dist_pos.2 fun h => hxY (h ▸ y.2))
  have hdc : Continuous d := by fun_prop
  -- a function that is zero on the first copy and one on the cylinder over the graph of `d`
  let φ : DoubleMappingCylinder (incl Y) (incl Y) → ℝ :=
    Quot.lift (Sum.elim (fun p => min 1 ((p.2 : ℝ) / d p.1)) (Sum.elim 0 1)) (by
      rintro p q (⟨y, rfl, rfl⟩ | ⟨y, rfl, rfl⟩)
      · simp
      · simpa using (one_le_inv₀ (hd y)).2 (min_le_left _ _))
  have hφ : Continuous φ := continuous_quot_lift _ (Continuous.sumElim
    (continuous_const.min ((by fun_prop : Continuous fun p : Y × I => (p.2 : ℝ)).div
      (hdc.comp continuous_fst) fun p => (hd p.1).ne')) (by fun_prop))
  let q : ℕ → DoubleMappingCylinder (incl Y) (incl Y) := fun n =>
    cyl _ _ (⟨y n, hy n⟩, ⟨d ⟨y n, hy n⟩, (hd _).le, min_le_left _ _⟩)
  have hq : Tendsto q atTop (𝓝 (inl _ _ x)) := by
    rw [e.isInducing.tendsto_nhds_iff, tendsto_subtype_rng, h0]
    simp only [Function.comp_def, q, h]
    refine hlim.prodMk_nhds ?_
    have hdl : Tendsto (fun n => min 1 (dist (y n) x)) atTop (𝓝 (min 1 0)) :=
      tendsto_const_nhds.min (tendsto_iff_dist_tendsto_zero.1 hlim)
    simpa using (hdl.const_mul 2).sub_const 1
  have h1 : ∀ n, φ (q n) = 1 := fun n => by
    change min 1 (d _ / d _) = (1 : ℝ)
    rw [div_self (hd _).ne', min_self]
  have := tendsto_nhds_unique ((hφ.tendsto _).comp hq)
    (tendsto_const_nhds.congr fun n => (h1 n).symm)
  exact zero_ne_one this

end Published2.Links.CollarDouble
