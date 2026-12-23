/-
Values of a homomorphism from a fundamental group to a commutative group on arbitrary paths,
the loops of a member of an open cover by two sets that die in the whole space, and the
fundamental group of a space with one point removed.
-/
import Canon.Lemmas.FundamentalGroup.VanKampen
import Canon.Lemmas.FundamentalGroup.Generation
import Canon.Lemmas.FundamentalGroup.BasePoint
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Contractible

/-!
# Values on paths of a homomorphism to a commutative group

A homomorphism `φ` from the fundamental group of a space at `x₀` to a commutative group extends,
after a choice of paths from `x₀` to every point, to a function on all paths of the space
(`FundamentalGroup.pathValue`).  It is multiplicative under concatenation and invariant under
homotopy, so it satisfies the square relation `FundamentalGroup.pathValue_square`: along the
boundary of a map of the unit square the values on the lower and the right edge multiply to the
same element as the values on the left and the upper edge.

The file also records two consequences of covering a space `X` by two open sets `U` and `V`:

* `isPathConnected_of_isOpen_union_of_inter`: if `X` and `U ∩ V` are path-connected, then so
  is `U`.
* `FundamentalGroup.map_eq_one_of_isOpen_union`: if `U`, `V` and `U ∩ V` are path-connected and
  two homomorphisms from the fundamental groups of `U` and `V` to a group agree on the loops of
  `U ∩ V`, then the first is trivial on every class of `U` that dies in `X`.  This is read off
  from the Seifert-van Kampen theorem `FundamentalGroup.existsUnique_monoidHom_of_isOpen_union`.

The last part applies the Seifert-van Kampen theorem to a point with a simply connected
neighbourhood whose punctured version is still simply connected:

* `Metric.isSimplyConnected_ball_diff_singleton`: a punctured ball of a normed space whose unit
  sphere is simply connected is simply connected.
* `FundamentalGroup.map_subtypeVal_bijective_of_compl_singleton`,
  `FundamentalGroup.map_subtypeVal_bijective_of_isOpenEmbedding`: removing such a point from a
  path-connected space does not change the fundamental group.
* `FundamentalGroup.map_bijective_of_range_eq_compl_singleton`: the form for complements of a
  closed set in a space and in its one-point compactification, for instance in `ℝ³` and in the
  3-sphere.
-/

open Set unitInterval Topology Metric

section PathConnected

variable {X : Type*} [TopologicalSpace X]

/-- If a path-connected space is the union of two open sets `U` and `V` whose intersection is
path-connected, then `U` is path-connected. -/
theorem isPathConnected_of_isOpen_union_of_inter [PathConnectedSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) (hW : IsPathConnected (U ∩ V)) :
    IsPathConnected U := by
  obtain ⟨x, hxU, hxV⟩ := hW.nonempty
  refine ⟨x, hxU, fun {y} hy => ?_⟩
  let δ : Path x y := PathConnectedSpace.somePath x y
  by_cases hC : ∀ t, δ t ∈ U
  · exact ⟨δ, hC⟩
  -- the last time at which the path is outside `U`
  have hCne : {t : I | δ t ∉ U}.Nonempty := by
    push Not at hC
    exact hC
  have hCcl : IsClosed {t : I | δ t ∉ U} := (hU.preimage δ.continuous).isClosed_compl
  obtain ⟨t₁, ht₁, hmax⟩ := hCcl.isCompact.exists_isGreatest hCne
  have ht₁V : δ t₁ ∈ V := by
    have : δ t₁ ∈ U ∪ V := by rw [hUV]; trivial
    exact this.resolve_left ht₁
  have ht₁1 : t₁ < 1 := by
    refine lt_of_le_of_ne (unitInterval.le_one t₁) fun h => ht₁ ?_
    rw [h, δ.target]
    exact hy
  obtain ⟨u, hu, hIco⟩ := exists_Ico_subset_of_mem_nhds
    ((hV.preimage δ.continuous).mem_nhds ht₁V) ⟨1, ht₁1⟩
  obtain ⟨t₂, h12, h2u⟩ := exists_between hu
  have hafter : ∀ s : I, t₁ < s → δ s ∈ U := by
    intro s hs
    by_contra hsU
    exact absurd (hmax hsU) (not_le.2 hs)
  have ht₂V : δ t₂ ∈ V := hIco ⟨h12.le, h2u⟩
  have ht₂U : δ t₂ ∈ U := hafter t₂ h12
  have hj1 : JoinedIn U x (δ t₂) :=
    (hW.joinedIn x ⟨hxU, hxV⟩ (δ t₂) ⟨ht₂U, ht₂V⟩).mono inter_subset_left
  have hj2 : JoinedIn U (δ t₂) (δ 1) := by
    refine ⟨δ.subpath t₂ 1, fun s => ?_⟩
    have hs : δ.subpath t₂ 1 s ∈ range (δ.subpath t₂ 1) := mem_range_self s
    rw [Path.range_subpath_of_le _ _ _ (unitInterval.le_one t₂)] at hs
    obtain ⟨r, hr, hr'⟩ := hs
    rw [← hr']
    exact hafter r (lt_of_lt_of_le h12 hr.1)
  rw [δ.target] at hj2
  exact hj1.trans hj2

end PathConnected

namespace FundamentalGroup

variable {X : Type*} [TopologicalSpace X]

/-- Let `X` be the union of two open sets `U` and `V` such that `U`, `V` and `U ∩ V` are
path-connected, and let `x₀` be a point of `U ∩ V`.  Let `f` and `g` be homomorphisms from the
fundamental groups of `U` and of `V` at `x₀` to a group that take the same value on every loop
in `U ∩ V`.  Then `f` takes the value `1` on every class of `U` whose image in the fundamental
group of `X` is trivial. -/
theorem map_eq_one_of_isOpen_union {H : Type*} [Group H] {U V : Set X} {x₀ : X} (hU : IsOpen U)
    (hV : IsOpen V) (hUV : U ∪ V = univ) (hUc : IsPathConnected U) (hVc : IsPathConnected V)
    (hUVc : IsPathConnected (U ∩ V)) (hx₀U : x₀ ∈ U) (hx₀V : x₀ ∈ V)
    (f : FundamentalGroup U ⟨x₀, hx₀U⟩ →* H) (g : FundamentalGroup V ⟨x₀, hx₀V⟩ →* H)
    (hfg : ∀ γ : Path (⟨x₀, hx₀U, hx₀V⟩ : ↥(U ∩ V)) ⟨x₀, hx₀U, hx₀V⟩,
      f (fromPath (Path.Homotopic.Quotient.mk (γ.map (continuous_inclusion inter_subset_left)))) =
        g (fromPath
          (Path.Homotopic.Quotient.mk (γ.map (continuous_inclusion inter_subset_right)))))
    (c : FundamentalGroup U ⟨x₀, hx₀U⟩)
    (hc : FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨x₀, hx₀U⟩ c = 1) :
    f c = 1 := by
  obtain ⟨h, ⟨h1, -⟩, -⟩ := existsUnique_monoidHom_of_isOpen_union hU hV hUV hUc hVc hUVc
    hx₀U hx₀V f g (fun c => by
      obtain ⟨q, rfl⟩ : ∃ q, fromPath q = c := ⟨toPath c, rfl⟩
      induction q using Quotient.inductionOn with
      | _ γ => exact hfg γ)
  have h2 : f c = h (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨x₀, hx₀U⟩ c) := by
    rw [← h1]
    rfl
  rw [h2, hc, map_one]

/-- The value on a path `p` from `a` to `b` of a homomorphism `φ` from the fundamental group at
`x₀` to a commutative group, relative to chosen paths `η y` from `x₀` to every point `y`: the
value of `φ` on the loop that runs along `η a`, then along `p`, then back along `η b`. -/
noncomputable def pathValue {S : Type*} [TopologicalSpace S] {A : Type*} [CommGroup A] {x₀ : S}
    (φ : FundamentalGroup S x₀ →* A) (η : ∀ y : S, Path x₀ y) {a b : S} (p : Path a b) : A :=
  φ (fromPath (Path.Homotopic.Quotient.mk ((η a).trans (p.trans (η b).symm))))

section PathValue

variable {S : Type*} [TopologicalSpace S] {A : Type*} [CommGroup A] {x₀ : S}
  (φ : FundamentalGroup S x₀ →* A) (η : ∀ y : S, Path x₀ y)

/-- The value of a homomorphism to a commutative group on paths is multiplicative under
concatenation. -/
theorem pathValue_trans {a b d : S} (p : Path a b) (q : Path b d) :
    pathValue φ η (p.trans q) = pathValue φ η p * pathValue φ η q := by
  have hmul : fromPath ((Path.Homotopic.Quotient.mk ((η a).trans (p.trans (η b).symm))).trans
        (Path.Homotopic.Quotient.mk ((η b).trans (q.trans (η d).symm)))) =
      fromPath (Path.Homotopic.Quotient.mk ((η b).trans (q.trans (η d).symm))) *
        fromPath (Path.Homotopic.Quotient.mk ((η a).trans (p.trans (η b).symm))) := rfl
  rw [pathValue, Path.Homotopic.Quotient.eq.2 (Path.Homotopic.conj_trans (η a) (η b) (η d) p q),
    Path.Homotopic.Quotient.mk_trans, hmul, map_mul, mul_comm]
  rfl

/-- The value of a homomorphism to a commutative group on paths is invariant under homotopy. -/
theorem pathValue_congr {a b : S} {p q : Path a b} (h : p.Homotopic q) :
    pathValue φ η p = pathValue φ η q := by
  have key : Path.Homotopic.Quotient.mk ((η a).trans (p.trans (η b).symm)) =
      Path.Homotopic.Quotient.mk ((η a).trans (q.trans (η b).symm)) :=
    Path.Homotopic.Quotient.eq.2
      ((Path.Homotopic.refl _).hcomp (h.hcomp (Path.Homotopic.refl _)))
  rw [pathValue, key]
  rfl

/-- On a loop at the base point, the value of a homomorphism to a commutative group on paths is
its value on the class of the loop. -/
theorem pathValue_loop (γ : Path x₀ x₀) :
    pathValue φ η γ = φ (fromPath (Path.Homotopic.Quotient.mk γ)) := by
  have hmul : fromPath (Path.Homotopic.Quotient.mk ((η x₀).trans (γ.trans (η x₀).symm))) =
      (fromPath (Path.Homotopic.Quotient.mk (η x₀)))⁻¹ *
        fromPath (Path.Homotopic.Quotient.mk γ) * fromPath (Path.Homotopic.Quotient.mk (η x₀)) :=
    rfl
  rw [pathValue, hmul, map_mul, map_mul, map_inv, mul_comm, mul_inv_cancel_left]

/-- The value of a homomorphism to a commutative group on a path depends only on the path as a
function. -/
theorem pathValue_congr_fun {a b a' b' : S} (p : Path a b) (q : Path a' b')
    (h : ∀ t, p t = q t) : pathValue φ η p = pathValue φ η q :=
  VanKampen.congr_of_forall_eq (fun _ _ p => pathValue φ η p) p q h

/-- The value of a homomorphism to a commutative group on a constant path is `1`. -/
theorem pathValue_of_forall_eq {a b y : S} (p : Path a b) (h : ∀ t, p t = y) :
    pathValue φ η p = 1 := by
  rw [pathValue_congr_fun φ η p (Path.refl y) h]
  have h1 := pathValue_trans φ η (Path.refl y) (Path.refl y)
  rw [Path.refl_trans_refl] at h1
  exact mul_eq_left.1 h1.symm

/-- **Square relation.**  Let `G` be a map of the unit square into a space, and let `pb`, `pr`,
`pl`, `pt` be paths that run along the images of the lower edge `s ↦ (s, 0)`, the right edge
`s ↦ (1, s)`, the left edge `s ↦ (0, s)` and the upper edge `s ↦ (s, 1)`.  For a homomorphism
from the fundamental group to a commutative group, the values on `pb` and `pr` multiply to the
same element as the values on `pl` and `pt`. -/
theorem pathValue_square (G : C(I × I, S)) {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : S} (pb : Path a₁ b₁)
    (pr : Path a₂ b₂) (pl : Path a₃ b₃) (pt : Path a₄ b₄) (hb : ∀ s, pb s = G (s, 0))
    (hr : ∀ s, pr s = G (1, s)) (hl : ∀ s, pl s = G (0, s)) (ht : ∀ s, pt s = G (s, 1)) :
    pathValue φ η pb * pathValue φ η pr = pathValue φ η pl * pathValue φ η pt := by
  have := unitInterval.simplyConnectedSpace_prod
  let eb : Path ((0 : I), (0 : I)) (1, 0) := (unitInterval.straightPath 0 1).prod (Path.refl 0)
  let er : Path ((1 : I), (0 : I)) (1, 1) := (Path.refl 1).prod (unitInterval.straightPath 0 1)
  let el : Path ((0 : I), (0 : I)) (0, 1) := (Path.refl 0).prod (unitInterval.straightPath 0 1)
  let et : Path ((0 : I), (1 : I)) (1, 1) := (unitInterval.straightPath 0 1).prod (Path.refl 1)
  have e1 : pathValue φ η pb = pathValue φ η (eb.map G.continuous) :=
    pathValue_congr_fun φ η _ _ fun s => by
      rw [hb]
      change G (s, 0) = G (Icc.convexComb 0 1 s, 0)
      rw [Icc.convexComb_zero_one]
  have e2 : pathValue φ η pr = pathValue φ η (er.map G.continuous) :=
    pathValue_congr_fun φ η _ _ fun s => by
      rw [hr]
      change G (1, s) = G (1, Icc.convexComb 0 1 s)
      rw [Icc.convexComb_zero_one]
  have e3 : pathValue φ η pl = pathValue φ η (el.map G.continuous) :=
    pathValue_congr_fun φ η _ _ fun s => by
      rw [hl]
      change G (0, s) = G (0, Icc.convexComb 0 1 s)
      rw [Icc.convexComb_zero_one]
  have e4 : pathValue φ η pt = pathValue φ η (et.map G.continuous) :=
    pathValue_congr_fun φ η _ _ fun s => by
      rw [ht]
      change G (s, 1) = G (Icc.convexComb 0 1 s, 1)
      rw [Icc.convexComb_zero_one]
  rw [e1, e2, e3, e4, ← pathValue_trans, ← pathValue_trans, ← Path.map_trans, ← Path.map_trans]
  exact pathValue_congr φ η ((SimplyConnectedSpace.paths_homotopic _ _).map G)

end PathValue

end FundamentalGroup

namespace Metric

/-- A punctured ball of a real normed space whose unit sphere is simply connected is simply
connected: it deforms radially onto a sphere. -/
theorem isSimplyConnected_ball_diff_singleton {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [SimplyConnectedSpace (sphere (0 : E) 1)] {r : ℝ} (hr : 0 < r) :
    IsSimplyConnected (ball (0 : E) r \ {0}) := by
  have hmem : ∀ y : ↥(ball (0 : E) r \ {0}), 0 < ‖(y : E)‖ ∧ ‖(y : E)‖ < r := fun y =>
    ⟨norm_pos_iff.2 y.2.2, mem_ball_zero_iff.1 y.2.1⟩
  have hcn : Continuous fun y : ↥(ball (0 : E) r \ {0}) => ‖(y : E)‖⁻¹ :=
    (continuous_norm.comp continuous_subtype_val).inv₀ fun y => (hmem y).1.ne'
  have hf : ∀ y : ↥(ball (0 : E) r \ {0}), ‖(y : E)‖⁻¹ • (y : E) ∈ sphere (0 : E) 1 := by
    intro y
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (hmem y).1.ne']
  have hg : ∀ s : sphere (0 : E) 1, (r / 2) • (s : E) ∈ ball (0 : E) r \ {0} := by
    intro s
    have hs : ‖(s : E)‖ = 1 := norm_eq_of_mem_sphere s
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, hs, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
      linarith
    · rw [mem_singleton_iff, smul_eq_zero, not_or]
      exact ⟨(half_pos hr).ne', fun h => by rw [h] at hs; simp at hs⟩
  let f : C(↥(ball (0 : E) r \ {0}), sphere (0 : E) 1) :=
    ⟨fun y => ⟨‖(y : E)‖⁻¹ • (y : E), hf y⟩,
      (hcn.smul continuous_subtype_val).subtype_mk hf⟩
  let g : C(sphere (0 : E) 1, ↥(ball (0 : E) r \ {0})) :=
    ⟨fun s => ⟨(r / 2) • (s : E), hg s⟩,
      (continuous_subtype_val.const_smul (r / 2)).subtype_mk hg⟩
  have hc : ∀ (t : I) (y : ↥(ball (0 : E) r \ {0})),
      0 < (1 - (t : ℝ)) * (r / 2) + t * ‖(y : E)‖ ∧
        (1 - (t : ℝ)) * (r / 2) + t * ‖(y : E)‖ < r := by
    intro t y
    obtain ⟨h1, h2⟩ := hmem y
    have ht0 := t.2.1
    have ht1 := t.2.2
    constructor
    · nlinarith [mul_nonneg ht0 h1.le, mul_nonneg (sub_nonneg.2 ht1) (half_pos hr).le]
    · nlinarith [mul_nonneg ht0 (sub_nonneg.2 h2.le), mul_nonneg (sub_nonneg.2 ht1) hr.le]
  have hnorm : ∀ (t : I) (y : ↥(ball (0 : E) r \ {0})),
      ‖((1 - (t : ℝ)) * (r / 2) * ‖(y : E)‖⁻¹ + t) • (y : E)‖ =
        (1 - (t : ℝ)) * (r / 2) + t * ‖(y : E)‖ := by
    intro t y
    obtain ⟨h1, h2⟩ := hmem y
    have ht0 := t.2.1
    have ht1 := t.2.2
    have hpos : 0 ≤ (1 - (t : ℝ)) * (r / 2) * ‖(y : E)‖⁻¹ + t :=
      add_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.2 ht1) (half_pos hr).le)
        (inv_nonneg.2 h1.le)) ht0
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos]
    field_simp
  have hF : ∀ p : I × ↥(ball (0 : E) r \ {0}),
      ((1 - (p.1 : ℝ)) * (r / 2) * ‖(p.2 : E)‖⁻¹ + p.1) • (p.2 : E) ∈ ball (0 : E) r \ {0} := by
    intro p
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, hnorm]
      exact (hc p.1 p.2).2
    · rw [mem_singleton_iff, ← norm_eq_zero, hnorm]
      exact (hc p.1 p.2).1.ne'
  have hFc : Continuous fun p : I × ↥(ball (0 : E) r \ {0}) =>
      ((1 - (p.1 : ℝ)) * (r / 2) * ‖(p.2 : E)‖⁻¹ + p.1) • (p.2 : E) := by
    refine Continuous.smul ?_ (continuous_subtype_val.comp continuous_snd)
    exact (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      continuous_const).mul (hcn.comp continuous_snd)).add
      (continuous_subtype_val.comp continuous_fst)
  let F : C(I × ↥(ball (0 : E) r \ {0}), ↥(ball (0 : E) r \ {0})) :=
    ⟨fun p => ⟨((1 - (p.1 : ℝ)) * (r / 2) * ‖(p.2 : E)‖⁻¹ + p.1) • (p.2 : E), hF p⟩,
      hFc.subtype_mk hF⟩
  have hl : (g.comp f).Homotopic (ContinuousMap.id _) := by
    refine ⟨⟨F, fun y => ?_, fun y => ?_⟩⟩
    · apply Subtype.ext
      change ((1 - ((0 : I) : ℝ)) * (r / 2) * ‖(y : E)‖⁻¹ + ((0 : I) : ℝ)) • (y : E) =
        (r / 2) • ‖(y : E)‖⁻¹ • (y : E)
      rw [smul_smul]
      simp
    · apply Subtype.ext
      change ((1 - ((1 : I) : ℝ)) * (r / 2) * ‖(y : E)‖⁻¹ + ((1 : I) : ℝ)) • (y : E) = (y : E)
      simp
  have hrr : f.comp g = ContinuousMap.id _ := by
    ext s
    have hs : ‖(s : E)‖ = 1 := norm_eq_of_mem_sphere s
    change ‖(r / 2) • (s : E)‖⁻¹ • (r / 2) • (s : E) = (s : E)
    rw [norm_smul, hs, Real.norm_eq_abs, abs_of_pos (half_pos hr), mul_one, smul_smul,
      inv_mul_cancel₀ (half_pos hr).ne', one_smul]
  have e : ContinuousMap.HomotopyEquiv ↥(ball (0 : E) r \ {0}) (sphere (0 : E) 1) :=
    ⟨f, g, hl, by rw [hrr]⟩
  exact e.simplyConnectedSpace

end Metric

namespace FundamentalGroup

variable {X : Type*} [TopologicalSpace X]

/-- Let `X` be the union of two open sets `U` and `V` such that `U`, `V` and `U ∩ V` are
path-connected, and let `x₀` be a point of `U ∩ V`.  A homomorphism from the fundamental group
of `U` at `x₀` to a group that takes the value `1` on every loop in `U ∩ V` extends to a
homomorphism from the fundamental group of `X`. -/
theorem exists_monoidHom_comp_map_eq_of_isOpen_union {H : Type*} [Group H] {U V : Set X}
    {x₀ : X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) (hUc : IsPathConnected U)
    (hVc : IsPathConnected V) (hUVc : IsPathConnected (U ∩ V)) (hx₀U : x₀ ∈ U) (hx₀V : x₀ ∈ V)
    (f : FundamentalGroup U ⟨x₀, hx₀U⟩ →* H)
    (hf : ∀ γ : Path (⟨x₀, hx₀U, hx₀V⟩ : ↥(U ∩ V)) ⟨x₀, hx₀U, hx₀V⟩,
      f (fromPath
        (Path.Homotopic.Quotient.mk (γ.map (continuous_inclusion inter_subset_left)))) = 1) :
    ∃ h : FundamentalGroup X x₀ →* H,
      h.comp (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨x₀, hx₀U⟩) = f := by
  obtain ⟨h, ⟨h1, -⟩, -⟩ := existsUnique_monoidHom_of_isOpen_union hU hV hUV hUc hVc hUVc
    hx₀U hx₀V f 1 (fun c => by
      obtain ⟨q, rfl⟩ : ∃ q, fromPath q = c := ⟨toPath c, rfl⟩
      induction q using Quotient.inductionOn with
      | _ γ => exact hf γ)
  exact ⟨h, h1⟩

/-- **Removing a point does not change the fundamental group.**  Let `N` be a closed point of a
space `X` with an open neighbourhood `V` such that `V` and `V \ {N}` are simply connected (for
instance a Euclidean ball of dimension at least three around `N`), and let `X` be
path-connected.  Then the inclusion of `X \ {N}` in `X` induces an isomorphism of fundamental
groups at every base point. -/
theorem map_subtypeVal_bijective_of_compl_singleton [PathConnectedSpace X] {N : X}
    (hN : IsClosed ({N} : Set X)) {V : Set X} (hV : IsOpen V) (hNV : N ∈ V)
    (hVs : IsSimplyConnected V) (hVN : IsSimplyConnected (V \ {N})) (x : ↥({N}ᶜ : Set X)) :
    Function.Bijective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥({N}ᶜ : Set X), X)) x) := by
  have hUo : IsOpen ({N}ᶜ : Set X) := hN.isOpen_compl
  have hUV : ({N}ᶜ : Set X) ∪ V = univ := by
    ext y
    simp only [mem_union, mem_compl_iff, mem_singleton_iff, mem_univ, iff_true]
    by_cases hy : y = N
    · right; rw [hy]; exact hNV
    · left; exact hy
  have hI : ({N}ᶜ : Set X) ∩ V = V \ {N} := by rw [inter_comm]; rfl
  have hIs : IsSimplyConnected (({N}ᶜ : Set X) ∩ V) := by rw [hI]; exact hVN
  have hIc : IsPathConnected (({N}ᶜ : Set X) ∩ V) := hIs.isPathConnected
  have hU : IsPathConnected ({N}ᶜ : Set X) :=
    isPathConnected_of_isOpen_union_of_inter hUo hV hUV hIc
  obtain ⟨x₀, hx₀U, hx₀V⟩ := hIc.nonempty
  -- bijectivity at a base point of the punctured neighbourhood
  have key : Function.Bijective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥({N}ᶜ : Set X), X)) ⟨x₀, hx₀U⟩) := by
    constructor
    · obtain ⟨h, hh⟩ := exists_monoidHom_comp_map_eq_of_isOpen_union hUo hV hUV hU
        hVs.isPathConnected hIc hx₀U hx₀V (MonoidHom.id _) (fun γ => by
          have : SimplyConnectedSpace ↥(({N}ᶜ : Set X) ∩ V) := hIs
          have hγ : γ.Homotopic (Path.refl _) := SimplyConnectedSpace.paths_homotopic _ _
          have h2 := hγ.map ⟨_, continuous_inclusion inter_subset_left⟩
          exact congrArg fromPath (Path.Homotopic.Quotient.eq.2 h2))
      intro a b hab
      have e : ∀ c, h (FundamentalGroup.map
          (⟨Subtype.val, continuous_subtype_val⟩ : C(↥({N}ᶜ : Set X), X)) ⟨x₀, hx₀U⟩ c) = c :=
        fun c => DFunLike.congr_fun hh c
      have h3 := congrArg h hab
      rwa [e, e] at h3
    · intro c
      induction c using Quotient.inductionOn with
      | _ l =>
        obtain ⟨q, hq, hlq⟩ := Path.exists_homotopic_forall_mem_of_isOpen_union hUo hV hUV hU
          hVs hIc ⟨hx₀U, hx₀V⟩ l
        refine ⟨fromPath (Path.Homotopic.Quotient.mk (q.subtypeMk hq)), ?_⟩
        exact (Path.Homotopic.Quotient.eq.2 hlq).symm
  -- change of base point
  have : PathConnectedSpace ↥({N}ᶜ : Set X) := isPathConnected_iff_pathConnectedSpace.1 hU
  let p : Path x ⟨x₀, hx₀U⟩ := PathConnectedSpace.somePath x ⟨x₀, hx₀U⟩
  have hcomm := map_fundamentalGroupMulEquivOfPath
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥({N}ᶜ : Set X), X)) p
  have hfun : ⇑(FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥({N}ᶜ : Set X), X)) x) =
      (fundamentalGroupMulEquivOfPath (p.map continuous_subtype_val)).symm ∘
        (FundamentalGroup.map
          (⟨Subtype.val, continuous_subtype_val⟩ : C(↥({N}ᶜ : Set X), X)) ⟨x₀, hx₀U⟩) ∘
        (fundamentalGroupMulEquivOfPath p) := by
    funext g
    rw [Function.comp_apply, Function.comp_apply, hcomm g]
    exact (MulEquiv.symm_apply_apply _ _).symm
  rw [hfun]
  exact (MulEquiv.bijective _).comp (key.comp (MulEquiv.bijective _))

/-- **Removing a point with a Euclidean neighbourhood.**  Let `j` be an open embedding of a
real normed space `E` whose unit sphere is simply connected (for instance of dimension at least
three) in a space `S` whose points are closed, and let `O` be an open path-connected subset
of `S` that contains `j 0`.  Then the inclusion of `O \ {j 0}` in `O` induces an isomorphism of
fundamental groups at every base point. -/
theorem map_subtypeVal_bijective_of_isOpenEmbedding {S E : Type*} [TopologicalSpace S]
    [T1Space S] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SimplyConnectedSpace (sphere (0 : E) 1)] {j : E → S} (hj : IsOpenEmbedding j) {O : Set S}
    (hO : IsOpen O) (h0 : j 0 ∈ O) [PathConnectedSpace ↥O]
    (x : ↥({⟨j 0, h0⟩}ᶜ : Set ↥O)) :
    Function.Bijective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥({⟨j 0, h0⟩}ᶜ : Set ↥O), ↥O)) x) := by
  -- a ball around the origin that `j` sends into `O`
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 (hO.preimage hj.continuous) 0 h0
  let g : ↥(ball (0 : E) r) → ↥O := fun y => ⟨j y, hrO y.2⟩
  have hg : IsOpenEmbedding g := by
    refine IsOpenEmbedding.of_comp g hO.isOpenEmbedding_subtypeVal ?_
    exact hj.comp isOpen_ball.isOpenEmbedding_subtypeVal
  have hcenter : (0 : E) ∈ ball (0 : E) r := mem_ball_self hr
  have hV1 : IsSimplyConnected (range g) := by
    have : ContractibleSpace ↥(ball (0 : E) r) :=
      (convex_ball (0 : E) r).contractibleSpace ⟨0, hcenter⟩
    exact hg.isEmbedding.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
  have hV2 : IsSimplyConnected (range g \ {⟨j 0, h0⟩}) := by
    have himg : range g \ {⟨j 0, h0⟩} = g '' ({⟨0, hcenter⟩}ᶜ) := by
      ext y
      constructor
      · rintro ⟨⟨z, rfl⟩, hz⟩
        refine ⟨z, fun hz0 => hz ?_, rfl⟩
        rw [mem_singleton_iff] at hz0
        rw [hz0]
        rfl
      · rintro ⟨z, hz, rfl⟩
        refine ⟨mem_range_self z, fun hz0 => hz ?_⟩
        exact hg.injective hz0
    have hpre : (Subtype.val : ↥(ball (0 : E) r) → E) '' ({⟨0, hcenter⟩}ᶜ) =
        ball (0 : E) r \ {0} := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z.2, fun hz0 => hz (Subtype.ext hz0)⟩
      · rintro ⟨hy, hy0⟩
        exact ⟨⟨y, hy⟩, fun h => hy0 (congrArg Subtype.val h), rfl⟩
    rw [himg, hg.isEmbedding.isSimplyConnected_image,
      ← IsEmbedding.subtypeVal.isSimplyConnected_image, hpre]
    exact Metric.isSimplyConnected_ball_diff_singleton hr
  exact map_subtypeVal_bijective_of_compl_singleton isClosed_singleton hg.isOpen_range
    ⟨⟨0, hcenter⟩, rfl⟩ hV1 hV2 x

/-- **The fundamental group of a complement in a one-point compactification.**  Let `e` embed a
space `E'` in a space `S` with closed points so that exactly one point is missed, and let that
point be `j 0` for an open embedding `j` in `S` of a real normed space whose unit sphere is
simply connected (for instance `E' = ℝ³` in the 3-sphere).  Let `A` be a closed subset of `S`
that misses `j 0` and has path-connected complement, and let `C` be its preimage in `E'`.  Then
the map from the complement of `C` to the complement of `A` given by `e` induces an isomorphism
of fundamental groups at every base point. -/
theorem map_bijective_of_range_eq_compl_singleton {S E' E : Type*} [TopologicalSpace S]
    [T1Space S] [TopologicalSpace E'] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SimplyConnectedSpace (sphere (0 : E) 1)] {e : E' → S} (he : IsEmbedding e) {j : E → S}
    (hj : IsOpenEmbedding j) (hN : range e = {j 0}ᶜ) {C : Set E'} {A : Set S} (hA : IsClosed A)
    (hjA : j 0 ∉ A) (hAC : ∀ y, e y ∈ A ↔ y ∈ C) [PathConnectedSpace ↥Aᶜ] (ι : C(↥Cᶜ, ↥Aᶜ))
    (hι : ∀ y, (ι y : S) = e y) (y : ↥Cᶜ) : Function.Bijective (FundamentalGroup.map ι y) := by
  have hemb : IsEmbedding ι := by
    refine IsEmbedding.of_comp ι.continuous continuous_subtype_val ?_
    have : (Subtype.val : ↥Aᶜ → S) ∘ ι = e ∘ (Subtype.val : ↥Cᶜ → E') := funext hι
    rw [this]
    exact he.comp IsEmbedding.subtypeVal
  have hrange : range ι = ({⟨j 0, hjA⟩}ᶜ : Set ↥Aᶜ) := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩ hz
      have h1 : e z ∈ range e := mem_range_self (z : E')
      rw [hN] at h1
      apply h1
      rw [mem_singleton_iff] at hz ⊢
      rw [← hι z, hz]
    · intro hx
      have h1 : (x : S) ∈ range e := by
        rw [hN]
        intro h
        exact hx (Subtype.ext h)
      obtain ⟨z, hz⟩ := h1
      have hzC : z ∈ Cᶜ := by
        intro hzC
        apply x.2
        rw [← hz]
        exact (hAC z).2 hzC
      refine ⟨⟨z, hzC⟩, Subtype.ext ?_⟩
      rw [hι, hz]
  let Ψ : ↥Cᶜ ≃ₜ ↥({⟨j 0, hjA⟩}ᶜ : Set ↥Aᶜ) :=
    hemb.toHomeomorph.trans (Homeomorph.setCongr hrange)
  have hcomp : ι = (⟨Subtype.val, continuous_subtype_val⟩ :
      C(↥({⟨j 0, hjA⟩}ᶜ : Set ↥Aᶜ), ↥Aᶜ)).comp (Ψ : C(↥Cᶜ, ↥({⟨j 0, hjA⟩}ᶜ : Set ↥Aᶜ))) := by
    ext z
    rfl
  have hcongr : ∀ f g : C(↥Cᶜ, ↥Aᶜ), f = g → Function.Bijective (FundamentalGroup.map g y) →
      Function.Bijective (FundamentalGroup.map f y) := by
    rintro f g rfl h
    exact h
  refine hcongr _ _ hcomp ?_
  have hfun : ⇑(FundamentalGroup.map ((⟨Subtype.val, continuous_subtype_val⟩ :
      C(↥({⟨j 0, hjA⟩}ᶜ : Set ↥Aᶜ), ↥Aᶜ)).comp
        (Ψ : C(↥Cᶜ, ↥({⟨j 0, hjA⟩}ᶜ : Set ↥Aᶜ)))) y) =
      ⇑(FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥({⟨j 0, hjA⟩}ᶜ : Set ↥Aᶜ), ↥Aᶜ)) (Ψ y)) ∘
        ⇑(FundamentalGroup.map (Ψ : C(↥Cᶜ, ↥({⟨j 0, hjA⟩}ᶜ : Set ↥Aᶜ))) y) :=
    funext fun p => map_comp_apply _ _ y p
  rw [hfun]
  exact (map_subtypeVal_bijective_of_isOpenEmbedding hj hA.isOpen_compl hjA (Ψ y)).comp
    (map_homeomorph_bijective Ψ y)

end FundamentalGroup
