/-
A coupon with ribbons of both directions in the connecting manifold of the disc.
-/
import Canon.Lemmas.FurtherTheory.DefectTQFT.FRS.ConnectingGraph

/-!
# A coupon in the flat disc

From the two bases of the upright square of the flat disc straight ribbons run to the circle, in
either direction.  With them every morphism `U ⊗ Vᘁ ⟶ W ⊗ Yᘁ ⊗ Z` colours a coupon in the
connecting manifold of the disc.

## Main definitions

* `FurtherTheory.FlatCoupon.leg`: the straight curve between a base of the square and the circle.
* `FurtherTheory.FlatCoupon.draft φ`: the coupon coloured by `φ`, with its five ribbons.
* `FurtherTheory.FlatCoupon.network D φ`: the same in the connecting manifold of `D`.
-/

open CategoryTheory MonoidalCategory Set DefectTQFT DefectTQFT.FRS DefectTQFT.FlatDisc
open RibbonGraphB (level outward unitSquare)
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace FurtherTheory.FlatCoupon

/-- Half the chord of the unit circle at the height `x / 4`. -/
def chord (x : ℝ) : ℝ := √(1 - (x / 4) ^ 2)

theorem chord_sq {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : chord x ^ 2 + (x / 4) ^ 2 = 1 := by
  rw [chord, Real.sq_sqrt (by nlinarith [hx.1, hx.2])]
  ring

theorem quarter_lt_chord {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 1 / 4 < chord x :=
  Real.lt_sqrt_of_sq_lt (by nlinarith [hx.1, hx.2])

/-- The length of the leg at the place `x` of the top or bottom base. -/
def reach (top : Bool) (x : ℝ) : ℝ := chord x - level top / 4

theorem reach_pos (top : Bool) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < reach top x := by
  have := quarter_lt_chord hx
  cases top <;> simp [reach, level] <;> linarith

/-- How far the parameter `s` is from the square, if the end `e` is there. -/
def part (e : Bool) (s : ℝ) : ℝ := level e - outward e * s

theorem part_mem {e : Bool} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : part e s ∈ Icc (0 : ℝ) 1 := by
  cases e <;> simpa [part, level, outward, and_comm] using hs

theorem part_injective (e : Bool) : Function.Injective (part e) := fun s s' h => by
  cases e <;> simpa [part, level, outward] using h

theorem part_eq_zero {e : Bool} {s : ℝ} : part e s = 0 ↔ s = level e := by
  cases e <;> simp [part, level, outward, sub_eq_zero, @eq_comm ℝ 1]

theorem part_eq_one {e : Bool} {s : ℝ} : part e s = 1 ↔ s = level (!e) := by
  cases e <;> simp [part, level, outward]

/-- The leg in coordinates. -/
def legMap (top e : Bool) (x s : ℝ) : ℝ × ℝ :=
  (outward top * (level top / 4 + part e s * reach top x), x / 4)

/-- The straight curve between the base `top` of the upright square, at the place `x`, and the
circle, with its end `e` at the square. -/
def leg (top e : Bool) (x s : ℝ) : Carrier := flatPt (legMap top e x s)

theorem sq_legMap (top e : Bool) (x s : ℝ) : (legMap top e x s).1 ^ 2 =
    (level top / 4 + part e s * reach top x) ^ 2 := by
  have h : outward top ^ 2 = 1 := by cases top <;> simp [outward]
  rw [legMap, mul_pow, h, one_mul]

variable {top e : Bool} {x s : ℝ}

theorem bounds (hx : x ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    0 ≤ level top / 4 + part e s * reach top x ∧
      level top / 4 + part e s * reach top x ≤ chord x := by
  have h1 := reach_pos top hx
  have h2 := part_mem (e := e) hs
  have h3 : 0 ≤ level top := by cases top <;> simp [level]
  refine ⟨by have := mul_nonneg h2.1 h1.le; positivity, ?_⟩
  have := mul_le_of_le_one_left h1.le h2.2
  unfold reach at this ⊢
  linarith

theorem mapsTo_legMap (hx : x ∈ Ioo (0 : ℝ) 1) : MapsTo (legMap top e x) (Icc 0 1) disc :=
  fun s hs => by
    obtain ⟨h0, h1⟩ := bounds (top := top) (e := e) hx hs
    show (legMap top e x s).1 ^ 2 + (x / 4) ^ 2 ≤ 1
    rw [sq_legMap, ← chord_sq hx]
    gcongr

/-- A leg reaches the circle at its outer end only. -/
theorem leg_mem_boundary_iff (hx : x ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    leg top e x s ∈ (𝓡∂ 2).boundary Carrier ↔ s = level (!e) := by
  obtain ⟨h0, h1⟩ := bounds (top := top) (e := e) hx hs
  have hr := reach_pos top hx
  have hr' : reach top x = chord x - level top / 4 := rfl
  rw [mem_boundary_iff, leg, flatCoord_flatPt (mapsTo_legMap hx hs), sq_legMap,
    show (legMap top e x s).2 = x / 4 from rfl, ← chord_sq hx, add_left_inj,
    sq_eq_sq₀ h0 (h0.trans h1), ← part_eq_one]
  refine ⟨fun h => ?_, fun h => by rw [h, hr']; ring⟩
  have : (part e s - 1) * reach top x = 0 := by linear_combination h - hr'
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hr.ne')

theorem contDiff_legMap (top e : Bool) (x : ℝ) : ContDiff ℝ ∞ (legMap top e x) := by
  unfold legMap part
  fun_prop

theorem contMDiffOn_leg (hx : x ∈ Ioo (0 : ℝ) 1) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (leg top e x) (Icc 0 1) :=
  mfderivWithin_flatPt_comp_mem (contDiff_legMap top e x) (mapsTo_legMap hx)

theorem hasDerivAt_part (e : Bool) (s : ℝ) : HasDerivAt (part e) (-outward e) s :=
  ((((hasDerivAt_id s).const_mul (outward e)).const_sub (level e))).congr_deriv (by simp)

theorem flatDeriv_leg (hx : x ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    flatDeriv (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (leg top e x) (Icc 0 1) s (1 : ℝ)) =
      ((outward top * (-outward e * reach top x), 0) : ℝ × ℝ) := by
  refine (flatDeriv_comp (contDiff_legMap top e x) (mapsTo_legMap hx) hs
    (uniqueDiffOn_Icc zero_lt_one s hs) 1).trans ?_
  rw [fderiv_apply_one_eq_deriv]
  exact ((((hasDerivAt_part e s).mul_const _).const_add _).const_mul _ |>.prodMk
    (hasDerivAt_const s (x / 4))).deriv

/-- Legs at different places are apart. -/
theorem leg_injective {top' e' : Bool} {x' s' : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hx' : x' ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (h : leg top e x s = leg top' e' x' s') : legMap top e x s = legMap top' e' x' s' :=
  flatPt_injOn (mapsTo_legMap hx hs) (mapsTo_legMap hx' hs') h

/-- A leg meets the square at its inner end only, on the base to which it belongs. -/
theorem leg_eq_upright {q : ℝ × ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ unitSquare) (h : leg top e x s = upright q) : s = level e ∧ q.2 = level top := by
  have := flatPt_injOn (mapsTo_legMap hx hs) (mapsTo_uprightMap hq) h
  obtain ⟨h1, -⟩ := Prod.mk.inj (this.trans (uprightMap_apply q))
  obtain ⟨-, hq0, hq1⟩ := hq
  have hr := reach_pos top hx
  have hp := part_mem (e := e) hs
  have hpr := mul_nonneg hp.1 hr.le
  have h0 : part e s * reach top x = 0 := by
    cases top <;> simp [outward, level] at h1 <;> linarith
  refine ⟨part_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right hr.ne'), ?_⟩
  rw [h0] at h1
  cases top <;> simp [outward, level] at h1 ⊢ <;> linarith

theorem leg_level (top e : Bool) (x : ℝ) : leg top e x (level e) = upright (x, level top) := by
  rw [leg, upright, uprightMap_apply, legMap, part_eq_zero.2 rfl]
  cases top <;> simp [outward, level]

/-- A leg leaves the square straight across its base. -/
theorem velocity_leg (hx : x ∈ Ioo (0 : ℝ) 1) :
    (-outward e) • tangentCoord (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (leg top e x) (Icc 0 1) (level e)
        (1 : ℝ)) = (4 * reach top x * outward top) • tangentCoord
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) upright unitSquare (x, level top) (0, 1)) := by
  have he : level e ∈ Icc (0 : ℝ) 1 := by cases e <;> simp [level]
  have ht : level top ∈ Icc (0 : ℝ) 1 := by cases top <;> simp [level]
  have hq : ((x, level top) : ℝ × ℝ) ∈ unitSquare := ⟨Ioo_subset_Icc_self hx, ht⟩
  have key : ∀ (p p' : Carrier) (u : TangentSpace (𝓡∂ 2) p) (w : TangentSpace (𝓡∂ 2) p') (a b : ℝ),
      p = p' → a • flatDeriv u = b • flatDeriv w → a • tangentCoord u = b • tangentCoord w := by
    rintro p p' u w a b rfl h
    rw [← flatDeriv_smul, ← flatDeriv_smul] at h
    have h' : flatDeriv (a • u - b • w) = 0 := by
      rw [← sub_eq_zero] at h
      exact (map_sub (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) flatCoord p) _ _).trans h
    exact sub_eq_zero.1 (eq_zero_of_flatDeriv h')
  refine key _ _ _ _ _ _ (leg_level top e x) ?_
  rw [flatDeriv_leg hx he, flatDeriv_upright hq]
  have h : outward e * outward e = 1 := by cases e <;> simp [outward]
  refine Prod.ext ?_ (by simp)
  simp only [Prod.smul_fst, smul_eq_mul]
  linear_combination (outward top * reach top x) * h

section Network

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {M : Mod C A}

/-- The places of the five legs. -/
def place : Fin 5 → ℝ := ![1 / 3, 2 / 3, 1 / 4, 1 / 2, 3 / 4]

/-- Their bases. -/
def base : Fin 5 → Bool := ![false, false, true, true, true]

/-- Their ends at the square: the second and the fourth leg run against the coupon. -/
def inner : Fin 5 → Bool := ![true, false, false, true, false]

theorem place_mem (r : Fin 5) : place r ∈ Ioo (0 : ℝ) 1 := by
  fin_cases r <;> norm_num [place]

theorem place_injective : Function.Injective place := fun r r' h => by
  fin_cases r <;> fin_cases r' <;> first | rfl | (norm_num [place] at h)

/-- The ribbon graph of a coupon with two ribbons at its bottom base and three at its top base. -/
abbrev graph : RibbonGraphB where
  ribbons := 5
  coupons := 1
  dir _ := true
  annular _ := false
  legs _ top := if top then [(2, false), (3, true), (4, false)] else [(0, true), (1, false)]
  legs_nodup := by decide
  legs_disjoint := by unfold List.Disjoint; decide
  annular_not_leg _ _ _ _ h := by simp at h

theorem mem_legs_iff (c : Fin 1) (top : Bool) (b : Fin 5 × Bool) :
    b ∈ graph.legs c top ↔ base b.1 = top ∧ inner b.1 = b.2 := by
  revert c top b
  decide

theorem isFree_iff {r : Fin 5} {e : Bool} : graph.IsFree (r, e) ↔ e = !inner r := by
  revert r e
  unfold RibbonGraphB.IsFree
  decide

theorem curveVelocity_leg {top e : Bool} {x s : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) : curveVelocity (fun s => (leg top e x s, (0 : ℝ))) s =
      (tangentCoord (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (leg top e x) (Icc 0 1) s (1 : ℝ)), 0) := by
  have hd := (contMDiffOn_leg (top := top) (e := e) hx s hs).mdifferentiableWithinAt
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  unfold curveVelocity
  erw [(hd.hasMFDerivWithinAt.prodMk (hasMFDerivWithinAt_const (0 : ℝ) _ s)).mfderivWithin
    (uniqueDiffOn_Icc zero_lt_one s hs).uniqueMDiffWithinAt]
  rfl

/-- The coupon coloured by `φ` in the middle slice, with straight ribbons to the circle. -/
def draft {U V W Y Z : C} (φ : U ⊗ Vᘁ ⟶ W ⊗ Yᘁ ⊗ Z) : Network (bareSheet (k := k) M) where
  graph := graph
  colouring := ⟨![U, V, W, Y, Z], fun _ => φ⟩
  kind _ := .vertex
  strand r s := (leg (base r) (inner r) (place r) s, 0)
  framing _ _ := (0, 1)
  plaque _ := upright
  dir_eq _ := rfl
  annular_eq _ := rfl
  strand_contMDiffOn r := (contMDiffOn_leg (place_mem r)).prodMk contMDiffOn_const
  framing_continuousOn r := by
    have h1 : ContinuousOn (fun s : ℝ => (⟨leg (base r) (inner r) (place r) s, 0⟩ :
        TangentBundle (𝓡∂ 2) Carrier)) (Icc 0 1) :=
      (Bundle.contMDiff_zeroSection ℝ (fun x : Carrier => TangentSpace (𝓡∂ 2) x)
        (F := EuclideanSpace ℝ (Fin 2)) (IB := 𝓡∂ 2) (n := ∞)).continuous.comp_continuousOn
        (contMDiffOn_leg (place_mem r)).continuousOn
    exact (contMDiff_equivTangentBundleProd_symm (I := 𝓡∂ 2) (M := Carrier)
      (I' := 𝓘(ℝ, ℝ)) (M' := ℝ) (n := ∞)).continuous.comp_continuousOn
      (h1.prodMk (continuousOn_const (c := (⟨(0 : ℝ), (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ))))
  framing_independent r s hs := by
    erw [curveVelocity_leg (place_mem r) hs]
    rw [LinearIndependent.pair_iff]
    intro a b hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, Prod.mk_eq_zero,
      smul_eq_mul, _root_.mul_one] at hab
    refine ⟨(smul_eq_zero.1 hab.1).resolve_right fun h0 => ?_, by simpa using hab.2⟩
    have h1 := flatDeriv_leg (top := base r) (e := inner r) (place_mem r) hs
    rw [show mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (leg (base r) (inner r) (place r)) (Icc 0 1) s (1 : ℝ) = 0
      from h0] at h1
    have h2 : (0 : ℝ) = outward (base r) * (-outward (inner r) * reach (base r) (place r)) :=
      (congrArg Prod.fst (map_zero (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) flatCoord _))).symm.trans
        (congrArg Prod.fst h1)
    have h3 := (reach_pos (base r) (place_mem r)).ne'
    have h4 : ∀ e, outward e ≠ 0 := fun e => by cases e <;> simp [outward]
    simp [h3, h4] at h2
  plaque_contMDiffOn _ := mfderivWithin_flatPt_comp_mem uprightMap.contDiff mapsTo_uprightMap
  plaque_interior _ _ hq := upright_interior hq
  plaque_positive _ _ hq := isPositivePair_upright hq
  plaque_injective c c' _ hq _ hq' e :=
    ⟨Subsingleton.elim (α := Fin 1) c c', upright_injOn hq hq' e⟩
  strand_injective r r' s hs s' hs' e := by
    have h := leg_injective (place_mem r) (place_mem r') hs hs' (congrArg Prod.fst e)
    obtain rfl : r = r' := place_injective (by linarith [congrArg Prod.snd h, show
      (legMap (base r) (inner r) (place r) s).2 = place r / 4 from rfl, show
      (legMap (base r') (inner r') (place r') s').2 = place r' / 4 from rfl])
    refine ⟨rfl, part_injective (inner r) ?_⟩
    have h4 : outward (base r) ≠ 0 := by cases base r <;> simp [outward]
    exact mul_right_cancel₀ (reach_pos (base r) (place_mem r)).ne'
      (add_left_cancel (mul_left_cancel₀ h4 (congrArg Prod.fst h)))
  strand_plaque r c s hs q hq e := by
    obtain ⟨h1, h2⟩ := leg_eq_upright (place_mem r) hs hq (congrArg Prod.fst e)
    exact ⟨inner r, base r, (mem_legs_iff c _ _).2 ⟨rfl, rfl⟩, h1, h2⟩
  legs_attached c top := by
    have key : ∀ r : Fin 5, base r = top → IsAttachedAt
        (fun s => (leg (base r) (inner r) (place r) s, (0 : ℝ))) (fun _ => (0, 1)) upright (inner r)
        top (place r) := by
      rintro r rfl
      refine ⟨Prod.ext (leg_level _ _ _) rfl, ⟨0, 4 * reach (base r) (place r),
        mul_pos four_pos (reach_pos _ (place_mem r)), ?_⟩, rfl⟩
      have he : level (inner r) ∈ Icc (0 : ℝ) 1 := by cases inner r <;> simp [level]
      rw [curveVelocity_leg (place_mem r) he, zero_smul, zero_add]
      exact Prod.ext (velocity_leg (place_mem r)) (by simp)
    cases top
    · exact ⟨[1 / 3, 2 / 3], List.sortedLT_iff_pairwise.2 (by norm_num), by norm_num,
        .cons (key 0 rfl) (.cons (key 1 rfl) .nil)⟩
    · exact ⟨[1 / 4, 1 / 2, 3 / 4], List.sortedLT_iff_pairwise.2 (by norm_num), by norm_num,
        .cons (key 2 rfl) (.cons (key 3 rfl) (.cons (key 4 rfl) .nil))⟩

/-- The coupon with its ribbons, in the connecting manifold of a double of the disc. -/
def network (D : Double (bareSheet (k := k) M)) {U V W Y Z : C} (φ : U ⊗ Vᘁ ⟶ W ⊗ Yᘁ ⊗ Z) :
    Network (bareSheet (k := k) M) (some D) :=
  ConnectingGraph.ofDraft (draft φ) D fun r s hs => by
    have h0 := D.isBoundaryDefining.nonneg (leg (base r) (inner r) (place r) s)
    refine ⟨(zero_pow two_ne_zero).trans_le h0, ?_⟩
    show (0 : ℝ) ^ 2 = _ ↔ _
    rw [zero_pow two_ne_zero, eq_comm, D.isBoundaryDefining.eq_zero_iff]
    exact (leg_mem_boundary_iff (place_mem r) hs).trans ⟨fun h => ⟨_, h, isFree_iff.2 rfl⟩,
      fun ⟨e, he, hf⟩ => isFree_iff.1 hf ▸ he⟩

end Network

end FurtherTheory.FlatCoupon
