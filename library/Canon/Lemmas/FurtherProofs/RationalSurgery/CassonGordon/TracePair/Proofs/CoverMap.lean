/-
The cover surface over a surgery.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.TracePair.Proofs.CoverSurface

/-!
# The cover surface over a surgery

A 3-manifold read on a belt as the exterior and a solid torus, glued by the monomials of the slope
`p / q`, is the quotient of the cover surface by the roots of unity.

## Main definitions and results

* `Knot.CassonGordon.Belt.Coordinates`, `Knot.CassonGordon.Belt.Coordinates.coverMap`.
* `Knot.CassonGordon.Belt.Coordinates.isQuotientCoveringMap_coverMap`.
-/

open Set Function Topology Metric Manifold
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.Knot.CassonGordon

open _root_.Knot.CassonGordon
open FurtherProofs.RationalSurgery

/-- The rotation `(z, b) ↦ (z b ^ (-r), b)` of the plane times the circle. -/
def shearDiffeomorph (r : ℤ) :
    (ℂ × Circle) ≃ₘ⟮𝓘(ℝ, ℂ).prod (𝓡 1), 𝓘(ℝ, ℂ).prod (𝓡 1)⟯ (ℂ × Circle) where
  toFun x := (x.1 * ((x.2 ^ (-r) : Circle) : ℂ), x.2)
  invFun x := (x.1 * ((x.2 ^ r : Circle) : ℂ), x.2)
  left_inv x := Prod.ext (by
    show x.1 * ((x.2 ^ (-r) : Circle) : ℂ) * ((x.2 ^ r : Circle) : ℂ) = x.1
    rw [mul_assoc, ← Circle.coe_mul, ← zpow_add, neg_add_cancel, zpow_zero, Circle.coe_one,
      mul_one]) rfl
  right_inv x := Prod.ext (by
    show x.1 * ((x.2 ^ r : Circle) : ℂ) * ((x.2 ^ (-r) : Circle) : ℂ) = x.1
    rw [mul_assoc, ← Circle.coe_mul, ← zpow_add, add_neg_cancel, zpow_zero, Circle.coe_one,
      mul_one]) rfl
  contMDiff_toFun := ((ContDiff.contMDiff (f := fun x : ℂ × ℂ => x.1 * x.2)
    (contDiff_fst.mul contDiff_snd)).comp (contMDiff_fst.prodMk_space
      (Manifold.contMDiff_circle_coe.comp
        ((Torus.contMDiff_circle_zpow (-r)).comp contMDiff_snd)))).prodMk contMDiff_snd
  contMDiff_invFun := ((ContDiff.contMDiff (f := fun x : ℂ × ℂ => x.1 * x.2)
    (contDiff_fst.mul contDiff_snd)).comp (contMDiff_fst.prodMk_space
      (Manifold.contMDiff_circle_coe.comp
        ((Torus.contMDiff_circle_zpow r).comp contMDiff_snd)))).prodMk contMDiff_snd

/-- Every point of the circle has a root of every positive degree. -/
theorem exists_pow_eq_circle {p : ℕ} (hp : p ≠ 0) (u : Circle) : ∃ z : Circle, z ^ p = u := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective u
  refine ⟨Circle.exp (t / p), ?_⟩
  rw [← zpow_natCast, circleExp_zpow, Int.cast_natCast,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hp)]

namespace Belt

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The coordinates on a belt of the surgery of slope `p / q`: the exterior, the new solid torus
and the monomials which glue them. -/
structure Coordinates (β : Belt N) (p : ℕ) (q : ℤ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] where
  /-- The exterior in the manifold. -/
  outer : ↥β.exterior → M
  /-- The solid torus in the manifold. -/
  solid : ℂ × Circle → M
  /-- The coefficient completing `p`. -/
  r : ℤ
  /-- The coefficient completing `q`. -/
  s : ℤ
  /-- The coefficients complete the slope to a basis. -/
  det : s * (p : ℤ) - q * r = 1
  /-- The exterior is openly embedded. -/
  isOpenEmbedding_outer : IsOpenEmbedding outer
  /-- The exterior is embedded by a local diffeomorphism. -/
  isLocalDiffeomorph_outer : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ outer
  /-- The solid torus is openly embedded. -/
  isOpenEmbedding_solid : IsOpenEmbedding solid
  /-- The solid torus is embedded by a local diffeomorphism. -/
  isLocalDiffeomorph_solid : IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) (𝓡 3) ∞ solid
  /-- The core misses the exterior. -/
  core_notMem : ∀ u, solid (0, u) ∉ range outer
  /-- The exterior and the core cover. -/
  cover : range outer ∪ (range fun u => solid (0, u)) = univ
  /-- The gluing by monomials. -/
  glue : ∀ (m : ℝ) (hm : 0 < m), m ≤ 1 → ∀ b δ : Circle,
    outer ⟨β.map ((hyperbolicRadius m : ℂ) * ((b ^ s * δ ^ q : Circle) : ℂ),
        b ^ r * δ ^ (p : ℤ)), (β.map_mem_exterior_iff _).2 (by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (hyperbolicRadius_pos m).le]
        exact one_lt_hyperbolicRadius hm)⟩ = solid ((m : ℂ) * (δ : ℂ), b)

namespace Coordinates

variable [IsManifold (𝓡 3) ∞ N] {β : Belt N} {p : ℕ} [NeZero p] {q : ℤ} {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (D : β.Coordinates p q M)

include D in
omit [IsManifold (𝓡 3) ∞ N] [NeZero p] in
/-- The twist is invertible modulo `p`. -/
theorem isUnit_cast : IsUnit ((q : ℤ) : ZMod p) :=
  IsUnit.of_mul_eq_one ((-D.r : ℤ) : ZMod p) (by
    have h := congrArg (Int.cast (R := ZMod p)) D.det
    push_cast [ZMod.natCast_self] at h ⊢
    linear_combination h)

/-- The map of the solid torus of the cover surface. -/
def tubeMap (y : ↥(β.tubePart p)) : M :=
  D.solid (((β.tubeCoord p y).1 * (((β.tubeCoord p y).2 ^ (-D.r) : Circle) : ℂ)),
    (β.tubeCoord p y).2 ^ p)

/-- The map of the cover of the exterior. -/
def exteriorMap (y : ↥(β.coverExterior p)) : M := D.outer ⟨y.1.proj, y.2⟩

/-- The maps agree on the gluing. -/
theorem tubeMap_eq_exteriorMap {y : ↥(β.tubePart p)} (hy : y ∈ β.puncturedTube p) :
    D.tubeMap y = D.exteriorMap (β.turnMap p q y) := by
  set w := (β.tubeCoord p y).1
  set b := (β.tubeCoord p y).2
  set z := Complex.circleArg w
  have hw : 0 < ‖w‖ := norm_pos_iff.2 hy
  have h := D.glue ‖w‖ hw (β.tubeCoord_spec p y).1.le (b ^ p) (z * b ^ (-D.r))
  symm
  refine Eq.trans (congrArg D.outer (Subtype.ext ?_)) (h.trans ?_)
  · show (β.lift p (β.turnCoord p q y)).proj = _
    rw [Belt.proj_lift, β.turnCoord_of_ne p q hy]
    refine congrArg β.map (Prod.ext ?_ ?_)
    · show (hyperbolicRadius ‖w‖ : ℂ) * ((b * z ^ q : Circle) : ℂ) = _
      refine congrArg (fun c : Circle => (hyperbolicRadius ‖w‖ : ℂ) * (c : ℂ)) ?_
      rw [mul_zpow, ← zpow_mul, ← mul_left_comm, ← zpow_natCast b p, ← zpow_mul, ← zpow_add,
        mul_comm, show (p : ℤ) * D.s + -D.r * q = 1 by linear_combination D.det, zpow_one]
    · show z ^ p = (b ^ p) ^ D.r * (z * b ^ (-D.r)) ^ (p : ℤ)
      rw [mul_zpow, ← zpow_natCast b p, ← zpow_mul, ← zpow_mul, mul_left_comm, ← zpow_add,
        show (p : ℤ) * D.r + -D.r * (p : ℤ) = 0 by ring, zpow_zero, mul_one, zpow_natCast]
  · refine congrArg D.solid (Prod.ext ?_ rfl)
    show (‖w‖ : ℂ) * ((z * b ^ (-D.r) : Circle) : ℂ) = w * ((b ^ (-D.r) : Circle) : ℂ)
    rw [Circle.coe_mul, ← mul_assoc, Complex.norm_mul_circleArg]

/-- **The map of the cover surface.** -/
def coverMap : β.Surface p q → M := (β.turning p q).desc D.tubeMap D.exteriorMap

/-- The map on the solid torus. -/
theorem coverMap_inl (y : ↥(β.tubePart p)) :
    D.coverMap ((β.turning p q).inl y) = D.tubeMap y := rfl

/-- The map on the cover of the exterior. -/
theorem coverMap_inr (y : ↥(β.coverExterior p)) :
    D.coverMap ((β.turning p q).inr y) = D.exteriorMap y :=
  (β.turning p q).desc_inr (fun z hz => by
    rw [β.turning_U p q] at hz
    rw [β.turning_σ p q]
    exact D.tubeMap_eq_exteriorMap hz) y

/-- The map is a local diffeomorphism. -/
theorem isLocalDiffeomorph_coverMap : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ D.coverMap := by
  intro x
  have hS := β.isSmooth_turning p q
  obtain ⟨y | y, rfl⟩ := (β.turning p q).surjective_proj x
  · refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (j := (β.turning p q).inl)
      (OpenGluing.isLocalDiffeomorphAt_inl hS y) (j' := D.tubeMap) ?_
      (Filter.Eventually.of_forall D.coverMap_inl)
    exact IsLocalDiffeomorphAt.comp (𝓡 3) M (g := D.solid)
      (IsLocalDiffeomorphAt.comp (𝓘(ℝ, ℂ).prod (𝓡 1)) _
        (g := Prod.map (id : ℂ → ℂ) fun z : Circle => z ^ p)
        (IsLocalDiffeomorphAt.comp (𝓘(ℝ, ℂ).prod (𝓡 1)) _ (g := shearDiffeomorph D.r)
          (β.isLocalDiffeomorph_tubeCoord p y) ((shearDiffeomorph D.r).isLocalDiffeomorph _))
        (((Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph _).prodMap
          (isLocalDiffeomorphAt_pow (NeZero.pos p) _)))
      (D.isLocalDiffeomorph_solid _)
  · refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (j := (β.turning p q).inr)
      (OpenGluing.isLocalDiffeomorphAt_inr hS y) (j' := D.exteriorMap) ?_
      (Filter.Eventually.of_forall D.coverMap_inr)
    refine IsLocalDiffeomorphAt.comp (𝓡 3) M (g := D.outer)
      (f := fun y : ↥(β.coverExterior p) => (⟨y.1.proj, y.2⟩ : ↥β.exterior)) ?_
      (D.isLocalDiffeomorph_outer _)
    exact Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
      (Manifold.isLocalDiffeomorph_subtype_val β.exterior _)
      (IsLocalDiffeomorphAt.comp (𝓡 3) N (g := RootSpace.proj)
        (Manifold.isLocalDiffeomorph_subtype_val (β.coverExterior p) y)
        (RootSpace.isLocalDiffeomorph_proj _))
      ((RootSpace.continuous_proj.comp continuous_subtype_val).subtype_mk _).continuousAt

/-- The map forgets the action. -/
theorem coverMap_smul (g : Multiplicative (ZMod p)) (x : β.Surface p q) :
    D.coverMap (g • x) = D.coverMap x := by
  obtain ⟨y | y, rfl⟩ := (β.turning p q).surjective_proj x
  · show D.coverMap (g • (β.turning p q).inl y) = D.coverMap ((β.turning p q).inl y)
    rw [Belt.smul_inl_turning, coverMap_inl, coverMap_inl, tubeMap, tubeMap,
      Belt.tubeCoord_tubeRot]
    set ζ := ZMod.toCircle g.toAdd with hζ
    have hp : ζ ^ (p : ℤ) = 1 := by rw [zpow_natCast, hζ, RootSpace.toCircle_pow]
    refine congrArg D.solid (Prod.ext ?_ ?_)
    · show (ζ : ℂ) * (β.tubeCoord p y).1 * _ = _
      rw [mul_comm (ζ : ℂ), mul_assoc, ← Circle.coe_mul]
      refine congrArg (fun c : Circle => (β.tubeCoord p y).1 * (c : ℂ)) ?_
      rw [mul_zpow, ← zpow_mul, ← mul_assoc, ← zpow_one_add,
        show 1 + -q * -D.r = (p : ℤ) * D.s by linear_combination -D.det, zpow_mul, hp, one_zpow,
        one_mul]
    · show (ζ ^ (-q) * (β.tubeCoord p y).2) ^ p = _
      rw [mul_pow, ← zpow_natCast (ζ ^ (-q)), ← zpow_mul, mul_comm, mul_comm (-q), zpow_mul, hp,
        one_zpow, mul_one]
  · show D.coverMap (g • (β.turning p q).inr y) = D.coverMap ((β.turning p q).inr y)
    rw [Belt.smul_inr_turning, coverMap_inr, coverMap_inr]
    rfl

/-- Points of the cover of the exterior with one image are in one orbit. -/
theorem exists_smul_inr_eq {y y' : ↥(β.coverExterior p)}
    (h : D.exteriorMap y = D.exteriorMap y') :
    ∃ g : Multiplicative (ZMod p),
      g • (β.turning p q).inr y = (β.turning p q).inr y' := by
  obtain ⟨g, hg⟩ := RootSpace.exists_smul_eq_of_proj_eq
    (congrArg Subtype.val (D.isOpenEmbedding_outer.injective h))
  exact ⟨g, by rw [Belt.smul_inr_turning, Subtype.ext (a1 := g • y) (a2 := y') hg]⟩

/-- A point of the solid torus over the exterior is a turned point. -/
theorem exists_inl_eq_inr {y : ↥(β.tubePart p)} (h : D.tubeMap y ∈ range D.outer) :
    ∃ y', (β.turning p q).inr y' = (β.turning p q).inl y := by
  have hy : y ∈ β.puncturedTube p := fun h0 =>
    D.core_notMem ((β.tubeCoord p y).2 ^ p) (by
      rwa [tubeMap, show (β.tubeCoord p y).1 = 0 from h0, zero_mul] at h)
  refine ⟨β.turnMap p q y, ?_⟩
  rw [← β.turning_σ p q]
  exact (β.turning p q).inr_σ ((β.turning_U p q).ge hy)

/-- Points of the solid torus with one image are in one orbit. -/
theorem exists_smul_inl_eq {y y' : ↥(β.tubePart p)} (h : D.tubeMap y = D.tubeMap y') :
    ∃ g : Multiplicative (ZMod p),
      g • (β.turning p q).inl y = (β.turning p q).inl y' := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (D.isOpenEmbedding_solid.injective h)
  set b := (β.tubeCoord p y).2
  set b' := (β.tubeCoord p y').2
  set η := b' * b⁻¹ with hη
  have h2' : b ^ p = b' ^ p := h2
  have hηp : η ^ (p : ℤ) = 1 := by
    rw [zpow_natCast, hη, mul_pow, inv_pow, h2', mul_inv_cancel]
  obtain ⟨g, hg⟩ := exists_char_eq (G := Multiplicative (ZMod p))
    (ZMod.toCircle (N := p)).toMonoidHom
    (fun _ _ h => Multiplicative.toAdd.injective (ZMod.injective_toCircle h))
    (ζ := η ^ D.r) (by
      rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card, ← zpow_natCast,
        ← zpow_mul, mul_comm, zpow_mul, hηp, one_zpow])
  have hg' : ZMod.toCircle g.toAdd = η ^ D.r := hg
  have hb : η * b = b' := by rw [hη, inv_mul_cancel_right]
  clear_value η
  have he : η ^ D.r * b' ^ (-D.r) = b ^ (-D.r) := by
    rw [← hb, mul_zpow, ← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]
  refine ⟨g, ?_⟩
  rw [Belt.smul_inl_turning]
  refine congrArg (β.turning p q).inl (β.tubeCoord_injective p ?_)
  rw [Belt.tubeCoord_tubeRot, hg']
  refine Prod.ext ?_ ?_
  · have hc : ((b' ^ (-D.r) : Circle) : ℂ) ≠ 0 := Circle.coe_ne_zero _
    refine mul_right_cancel₀ hc ?_
    refine Eq.trans ?_ h1
    rw [mul_comm ((η ^ D.r : Circle) : ℂ), mul_assoc, ← Circle.coe_mul, he]
  · show (η ^ D.r) ^ (-q) * b = b'
    rw [← zpow_mul, show D.r * -q = 1 + (p : ℤ) * -D.s by linear_combination D.det, zpow_add,
      zpow_one, zpow_mul, hηp, one_zpow, mul_one, hb]

/-- Points with one image are in one orbit. -/
theorem exists_smul_eq_of_coverMap_eq {x x' : β.Surface p q}
    (h : D.coverMap x = D.coverMap x') : ∃ g : Multiplicative (ZMod p), g • x = x' := by
  have key : ∀ {y : ↥(β.tubePart p)} {y' : ↥(β.coverExterior p)},
      D.coverMap ((β.turning p q).inl y) = D.coverMap ((β.turning p q).inr y') →
        ∃ g : Multiplicative (ZMod p),
          g • (β.turning p q).inl y = (β.turning p q).inr y' := by
    intro y y' h
    rw [coverMap_inl, coverMap_inr] at h
    obtain ⟨z, hz⟩ := D.exists_inl_eq_inr (y := y) ⟨_, h.symm⟩
    rw [← hz]
    refine D.exists_smul_inr_eq ?_
    rw [← D.coverMap_inr z, hz, coverMap_inl, h]
  obtain ⟨y | y, rfl⟩ := (β.turning p q).surjective_proj x <;>
    obtain ⟨y' | y', rfl⟩ := (β.turning p q).surjective_proj x'
  · exact D.exists_smul_inl_eq h
  · exact key h
  · obtain ⟨g, hg⟩ := key h.symm
    refine ⟨g⁻¹, ?_⟩
    show g⁻¹ • (β.turning p q).inr y = (β.turning p q).inl y'
    rw [← hg, inv_smul_smul]
  · change D.coverMap ((β.turning p q).inr y) = D.coverMap ((β.turning p q).inr y') at h
    rw [coverMap_inr, coverMap_inr] at h
    exact D.exists_smul_inr_eq h

/-- The map is onto. -/
theorem surjective_coverMap : Surjective D.coverMap := fun x => by
  rcases D.cover.ge (mem_univ x) with ⟨y, rfl⟩ | ⟨u, rfl⟩
  · obtain ⟨z, hz⟩ := exists_pow_eq_circle (NeZero.ne p) (β.angle y.1)
    exact ⟨(β.turning p q).inr ⟨RootSpace.mk y.1 z hz, y.2⟩, D.coverMap_inr _⟩
  · obtain ⟨b, hb⟩ := exists_pow_eq_circle (NeZero.ne p) u
    refine ⟨(β.turning p q).inl (β.tubePoint p (0, b) (by norm_num)), ?_⟩
    rw [coverMap_inl, tubeMap, Belt.tubeCoord_tubePoint]
    simp [hb]

/-- **The surgered manifold is the quotient of the cover surface.** -/
theorem isQuotientCoveringMap_coverMap [CompactSpace N] :
    IsQuotientCoveringMap D.coverMap (Multiplicative (ZMod p)) := by
  have hl := D.isLocalDiffeomorph_coverMap.isLocalHomeomorph
  have hq := D.isUnit_cast
  have : IsCancelSMul (Multiplicative (ZMod p)) (β.Surface p q) :=
    isCancelSMul_iff_eq_one_of_smul_eq.2 fun g x h => β.eq_one_of_smul_eq_surface p q hq h
  have : ProperlyDiscontinuousSMul (Multiplicative (ZMod p)) (β.Surface p q) :=
    ⟨fun _ _ => Set.toFinite _⟩
  refine (hl.isOpenMap.isQuotientMap hl.continuous
    D.surjective_coverMap).isQuotientCoveringMap_of_properlyDiscontinuousSMul
      fun {x x'} => ⟨fun h => ?_, ?_⟩
  · obtain ⟨g, hg⟩ := D.exists_smul_eq_of_coverMap_eq h.symm
    exact ⟨g, hg⟩
  · rintro ⟨g, rfl⟩
    exact D.coverMap_smul g x'

end Coordinates

end Belt

end FurtherProofs.RationalSurgery.Knot.CassonGordon
