/-
The double bracket of a planar surface by the crossings of transverse loops.
-/
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.BasedLoops.ArcFormula
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.BasedLoops.ArcPosition
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.BasedLoops.RaysAtBase
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.BasedLoops.RayValues

/-!
# The double bracket by crossings

The double bracket of a planar surface, given by its product rules and its values on a standard
system, is minus the sum over the crossings on every transverse pair of immersed loops.  Among
rays that both loops cross transversally, off their common points, the crossings are those of two
based plane loops.

## Main result

* `FurtherTheory.GoldmanTuraev.eventually_kappa_eq_neg_crossingSum`.
-/

open Set Filter Topology
open scoped Real unitInterval ContDiff
open FreeGroup (of)
open Diagram (planeDet)

noncomputable section

namespace FurtherTheory.GoldmanTuraev

open _root_.GoldmanTuraev _root_.GoldmanTuraev.Gap _root_.GoldmanTuraev.PlanarSurface

variable {n : ℕ} {P : PlanarSurface n} {p q : P.carrier}

/-- Inside the unit interval the velocity of an immersed path is its derivative. -/
theorem hasDerivAt_extend {c : Path p q} (hc : IsImmersedPath c) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun u => (c.extend u : EuclideanSpace ℝ (Fin 2))) (velocity c t) t :=
  ((hc.1.differentiableOn (by simp)) t (Ioo_subset_Icc_self ht)).hasDerivWithinAt.hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

/-- The derivative of a turned path. -/
theorem hasDerivAt_place {c : Path p q} (hc : IsImmersedPath c) (θ : ℝ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun u => place P θ (c.extend u)) (turn θ (velocity c t)) t :=
  (((turn θ).toContinuousLinearEquiv.hasFDerivAt).comp_hasDerivAt t
    ((hasDerivAt_extend hc ht).sub_const P.centre)).const_add P.centre

/-- No point of a disc is straight above a point of its upper half circle. -/
theorem not_isUp_sub_circlePoint {x c : EuclideanSpace ℝ (Fin 2)} {r a : ℝ} (hr : 0 < r)
    (hx : dist x c ≤ r) (ha : 0 ≤ Real.sin a) : ¬IsUp (x - circlePoint c r a) := fun h => by
  have h0 : x 0 - c 0 = r * Real.cos a := by
    have := h.1
    simp [circlePoint] at this
    linarith
  have h1 : r * Real.sin a < x 1 - c 1 := by
    have := h.2
    simp [circlePoint] at this
    linarith
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs] at hx
  have h2 := Real.sqrt_le_left hr.le |>.1 hx
  have h3 := pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
  have h4 : (r * Real.cos a) ^ 2 + (r * Real.sin a) ^ 2 = r ^ 2 := by
    rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
  rw [h0] at h2
  linarith

/-- Paths with the same values have the same element. -/
theorem holOf_congr {R : Rays n} {p q p' q' : R.space} (c : Path p q) (d : Path p' q')
    (h : ∀ t, c t = d t) : R.holOf (.mk c) = R.holOf (.mk d) := by
  obtain rfl : p = p' := by simpa using h 0
  obtain rfl : q = q' := by simpa using h 1
  rw [show c = d from Path.ext (funext h)]

variable {θ δ : ℝ} (B : BaseRays P θ)

/-- The word of a part of a path is that of the piece of the curve. -/
theorem toPi_word_subpath (c : Path p q) {f : C(ℝ, B.rays.space)}
    (hf : ∀ t, f t = B.map (c.extend t)) (a b : I) {p' q' : P.carrier} (d : Path p' q')
    (hd : ∀ t, d t = c.subpath a b t) : B.rays.toPi (B.word d) = B.rays.hol f a b := by
  rw [B.toPi_word]
  refine holOf_congr _ _ fun s => ?_
  have e : Path.segment (a : ℝ) b s = (Set.Icc.convexComb a b s : ℝ) := by
    simp [AffineMap.lineMap_apply_module]
  rw [Path.map_coe, Function.comp_apply, hd, Path.map_coe, Function.comp_apply, hf, e,
    Path.extend_apply _ (Subtype.coe_prop _)]
  rfl

variable {α : Path (P.sidePoint δ) (P.sidePoint δ)} {β : Path P.basePoint P.basePoint}
  {f g : C(ℝ, B.rays.space)} (hν : ∀ t, (B.map (P.sideArc δ t)).1 ∈ B.rays.slit)
  (hf : ∀ t, f t = B.map (α.extend t)) (hg : ∀ t, g t = B.map (β.extend t))

include hν hf hg

/-- The two loops at a crossing, read among the rays. -/
theorem toPi_coords_crossing {s t : I} (h : α s = β t) :
    B.rays.toPi (B.coords (element ((initialPart β t).trans
        (((finalPart α s).cast h.symm rfl).trans (P.sideArc δ))))) =
      B.rays.hol g 0 t * B.rays.hol f s 1 ∧
    B.rays.toPi (B.coords (element ((P.sideArc δ).symm.trans
        ((initialPart α s).trans ((finalPart β t).cast h rfl))))) =
      B.rays.hol f 0 s * B.rays.hol g t 1 := by
  simp only [B.coords_element, B.word_trans, B.word_symm, B.word_eq_one _ hν, mul_one, inv_one,
    one_mul, map_mul]
  exact ⟨congrArg₂ (· * ·) (toPi_word_subpath B β hg 0 t _ fun _ => rfl)
      (toPi_word_subpath B α hf s 1 _ fun _ => rfl),
    congrArg₂ (· * ·) (toPi_word_subpath B α hf 0 s _ fun _ => rfl)
      (toPi_word_subpath B β hg t 1 _ fun _ => rfl)⟩

/-- The two loops, read among the rays. -/
theorem toPi_coords_loops :
    B.rays.toPi (B.coords (element ((P.sideArc δ).symm.trans (α.trans (P.sideArc δ))))) =
      B.rays.hol f 0 1 ∧ B.rays.toPi (B.coords (element β)) = B.rays.hol g 0 1 := by
  simp only [B.coords_element, B.word_trans, B.word_symm, B.word_eq_one _ hν, mul_one, inv_one,
    one_mul]
  exact ⟨toPi_word_subpath B α hf 0 1 _ fun t => by simp [Path.subpath],
    toPi_word_subpath B β hg 0 1 _ fun t => by simp [Path.subpath]⟩

variable (K : Type*) [Field K]

/-- The sum over the crossings, read among the rays. -/
theorem mapDomain_crossingSum (S : Finset (ℝ × ℝ))
    (hS : ∀ z, z ∈ S ↔ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧
      place P θ (α.extend z.1) = place P θ (β.extend z.2)) :
    Finsupp.mapDomain (Prod.map (fun x => B.rays.toPi (B.coords x))
        fun x => B.rays.toPi (B.coords x)) (crossingSum K α β) =
      ∑ z ∈ S, Finsupp.single (B.rays.hol g 0 z.2 * B.rays.hol f z.1 1,
        B.rays.hol f 0 z.1 * B.rays.hol g z.2 1)
        ((SignType.sign (planeDet (turn θ (velocity α z.1)) (turn θ (velocity β z.2))) : ℤ) :
          K) := by
  have hS' : ∀ s t : I, ((s : ℝ), (t : ℝ)) ∈ S ↔ α s = β t := fun s t => by
    rw [hS, (place P θ).injective.eq_iff, Path.extend_extends', Path.extend_extends',
      Subtype.coe_inj]
    exact and_iff_right ⟨s.2, t.2⟩
  let E : {z : I × I // α z.1 = β z.2} ≃ S :=
    { toFun := fun z => ⟨(z.1.1, z.1.2), (hS' _ _).2 z.2⟩
      invFun := fun z =>
        ⟨(⟨z.1.1, ((hS _).1 z.2).1.1⟩, ⟨z.1.2, ((hS _).1 z.2).1.2⟩), (hS' _ _).1 z.2⟩
      left_inv := fun z => rfl
      right_inv := fun z => rfl }
  have : Fintype {z : I × I // α z.1 = β z.2} := Fintype.ofEquiv S E.symm
  rw [crossingSum, finsum_eq_sum_of_fintype, Finsupp.mapDomain_finsetSum, ← Finset.sum_coe_sort S]
  refine Fintype.sum_equiv E _ _ fun z => ?_
  obtain ⟨h1, h2⟩ := toPi_coords_crossing B hν hf hg z.2
  rw [Finsupp.mapDomain_single, Prod.map_apply, h1, h2, planeDet_turn]
  rfl

omit hν hf hg

/-- A turned point of the surface lies in the outer disc. -/
theorem dist_place_le (p : P.carrier) (θ : ℝ) : dist (place P θ p) P.centre ≤ P.radius := by
  rw [← place_centre P θ, (place P θ).dist_eq]
  exact Metric.mem_closedBall.1 p.2.1

variable [CharZero K] {γ : Fin n → P.Pi} (hγ : P.IsStandardSystem γ)
  {κ : P.Pi → P.Pi → (P.Pi × P.Pi →₀ K)}
  (hl : ∀ x y z, κ (x * y) z = Finsupp.mapDomain (fun q => (q.1 * y, q.2)) (κ x z) +
    Finsupp.mapDomain (fun q => (q.1, x * q.2)) (κ y z))
  (hr : ∀ x y z, κ x (y * z) = Finsupp.mapDomain (fun q => (q.1, q.2 * z)) (κ x y) +
    Finsupp.mapDomain (fun q => (y * q.1, q.2)) (κ x z))
  (hof : ∀ i j, κ (γ i) (γ j) =
    if i = j then Finsupp.single (1, γ i * γ i) 1 - Finsupp.single (γ i, γ i) 1
    else if j < i then Finsupp.single (1, γ i * γ j) 1 + Finsupp.single (γ j * γ i, 1) 1 -
      Finsupp.single (γ i, γ j) 1 - Finsupp.single (γ j, γ i) 1
    else 0)

include hγ hl hr hof

/-- **The double bracket by crossings**: on transverse immersed loops at the side point and at the
base point `κ` is minus the sum over the crossings. -/
theorem eventually_kappa_eq_neg_crossingSum :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (α : Path (P.sidePoint δ) (P.sidePoint δ))
      (β : Path P.basePoint P.basePoint),
      IsImmersedPath α → IsImmersedPath β → MeetTransversally α β →
        κ (element ((P.sideArc δ).symm.trans (α.trans (P.sideArc δ)))) (element β) =
          -crossingSum K α β := by
  obtain ⟨θ, lo, hi, hb, hlh, hrays⟩ := exists_baseRays P
  filter_upwards [Ioo_mem_nhdsGT hb.1] with δ hδ α β hα hβ hαβ
  set b := P.baseAngle + θ
  have hpi := hb.2
  have hpi' := Real.pi_pos
  let X : Bool → ℝ → EuclideanSpace ℝ (Fin 2) := fun i t =>
    if i then place P θ (α.extend t) else place P θ (β.extend t)
  let X' : Bool → ℝ → EuclideanSpace ℝ (Fin 2) := fun i t =>
    if i then turn θ (velocity α t) else turn θ (velocity β t)
  have hX' : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (X i) (X' i t) t := fun i t ht => by
    cases i
    exacts [hasDerivAt_place hβ θ ht, hasDerivAt_place hα θ ht]
  have hcont := (place P θ).continuous
  have hXc : ∀ i, Continuous (X i) := fun i => by
    cases i
    exacts [hcont.comp (continuous_subtype_val.comp β.continuous_extend),
      hcont.comp (continuous_subtype_val.comp α.continuous_extend)]
  have hcross : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, X true s = X false t →
      s ∈ Ioo (0 : ℝ) 1 ∧ t ∈ Ioo (0 : ℝ) 1 ∧ planeDet (X' true s) (X' false t) ≠ 0 := by
    intro s hs t ht h
    have h' : α ⟨s, hs⟩ = β ⟨t, ht⟩ := by
      rw [← Path.extend_extends' α, ← Path.extend_extends' β]
      exact Subtype.ext ((place P θ).injective h)
    obtain ⟨h1, h2, h3⟩ := hαβ _ _ h'
    refine ⟨h1, h2, fun h0 => h3 ?_⟩
    have h0' : planeDet (turn θ (velocity α s)) (turn θ (velocity β t)) = 0 := h0
    rw [planeDet_turn] at h0'
    simp [localSign, h0']
  have hfin := finite_arc_crossings (hXc true) (hXc false) (hX' true) (hX' false) hcross
  choose x hx hxbad hreg using fun k => exists_transverse_abscissa hX'
    (hfin.image fun z => X true z.1 0) (hlh k)
  obtain ⟨B, hB⟩ := hrays x hx
  -- the base points
  have hcirc : ∀ a, place P θ (circlePoint P.centre P.radius (P.baseAngle - a)) =
      circlePoint P.centre P.radius (b - a) := fun a => by
    rw [place_circlePoint]
    congr 1
    ring
  have hbase : place P θ P.basePoint = circlePoint P.centre P.radius b := by
    simpa [PlanarSurface.basePoint] using hcirc 0
  have hside : place P θ (P.sidePoint δ) = circlePoint P.centre P.radius (b - δ) := hcirc δ
  have hfirst : ∀ a, circlePoint P.centre P.radius a 0 = P.centre 0 + P.radius * Real.cos a :=
    fun a => by simp [circlePoint]
  have hν : ∀ t, (B.map (P.sideArc δ t)).1 ∈ B.rays.slit := fun t k hk => by
    have h1 := B.foot_lt k
    have h2 : Real.cos b ≤ Real.cos (b - (1 - t) * δ) := Real.cos_le_cos_of_nonneg_of_le_pi
      (by nlinarith [hδ.1, hδ.2, t.2.1, t.2.2]) (by linarith) (by nlinarith [hδ.1, t.2.2])
    rw [B.map_apply, show place P θ (P.sideArc δ t) = _ from hcirc _, hfirst] at hk
    rw [hbase, hfirst, ← hk] at h1
    exact absurd h1 (by nlinarith [P.radius_pos])
  let f : C(ℝ, B.rays.space) := B.map.comp ⟨α.extend, α.continuous_extend⟩
  let g : C(ℝ, B.rays.space) := B.map.comp ⟨β.extend, β.continuous_extend⟩
  have hft : ∀ t, (f t).1 = X true t := fun t => B.map_apply _
  have hgt : ∀ t, (g t).1 = X false t := fun t => B.map_apply _
  have harc : ∀ i o (h : C(ℝ, B.rays.space)), (∀ t, (h t).1 = X i t) → X i 0 = o → X i 1 = o →
      IsArc B.rays o (X i) (X' i) := fun i o h hh h0 h1 =>
    { continuous := hXc i
      hasDerivAt := hX' i
      mem_space := fun t => hh t ▸ (h t).2
      zero := h0
      one := h1
      fst_ne_zero := fun t ht hns => by
        obtain ⟨k, hk, -⟩ : ∃ k, X i t 0 = B.rays.foot k 0 ∧ B.rays.foot k 1 ≤ X i t 1 := by
          simpa [Rays.slit] using hns
        exact hreg k i t ht (hk.trans (hB k)) }
  have hup : ∀ (p : P.carrier) a, 0 ≤ a → a ≤ π →
      ¬IsUp (place P θ p - circlePoint P.centre P.radius a) := fun p a h0 h1 =>
    not_isUp_sub_circlePoint P.radius_pos (dist_place_le p θ)
      (Real.sin_nonneg_of_nonneg_of_le_pi h0 h1)
  obtain ⟨w, v, hw, hv, hsum⟩ := sum_arc_crossings K
    (harc true (place P θ (P.sidePoint δ)) f hft (by simp [X]) (by simp [X]))
    (harc false (place P θ P.basePoint) g hgt (by simp [X]) (by simp [X])) B.foot_lt
    (by
      rw [hbase, hside, hfirst, hfirst]
      have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := b - δ) (y := b) (by linarith [hδ.2])
        (by linarith) (by linarith [hδ.1])
      nlinarith [P.radius_pos])
    (fun s => hbase ▸ hup _ b hb.1.le (by linarith))
    (fun t => hside ▸ hup _ (b - δ) (by linarith [hδ.2]) (by linarith [hδ.1]))
    (fun s hs t ht h => by
      obtain ⟨h1, h2, h3⟩ := hcross s hs t ht h
      exact ⟨h1, h2, fun k hk => absurd ⟨(s, t), ⟨⟨hs, ht⟩, h⟩, hk.trans (hB k)⟩ (hxbad k), h3⟩)
    hfin.toFinset (fun z => hfin.mem_toFinset) f g hft hgt
  obtain ⟨h1, h2⟩ := toPi_coords_loops B hν (α := α) (β := β) (f := f) (g := g) (fun _ => rfl)
    fun _ => rfl
  have hw' := B.rays.toPi_injective (h1.trans hw)
  have hv' := B.rays.toPi_injective (h2.trans hv)
  choose j hj using B.hole
  rw [← B.coords.symm_apply_apply (element (_ : Path P.basePoint P.basePoint)), hw',
    ← B.coords.symm_apply_apply (element β), hv', kappa_symm_eq hγ hj B.outer hl hr hof]
  have hinj := B.rays.toPi_injective.comp B.coords.injective
  refine Finsupp.mapDomain_injective (hinj.prodMap hinj) ?_
  have hneg : ∀ a : P.Pi × P.Pi →₀ K, ∀ F : P.Pi × P.Pi → B.rays.Pi × B.rays.Pi,
      Finsupp.mapDomain F (-a) = -Finsupp.mapDomain F a := fun a F =>
    map_neg (Finsupp.mapDomain.addMonoidHom F) a
  rw [hneg]
  refine Eq.trans ?_ (congrArg Neg.neg ((mapDomain_crossingSum B hν (f := f) (g := g)
    (fun _ => rfl) (fun _ => rfl) K hfin.toFinset fun z => hfin.mem_toFinset).trans hsum)).symm
  rw [neg_neg, ← Finsupp.mapDomain_comp]
  exact congrArg (fun F => Finsupp.mapDomain F _) (funext fun q =>
    Prod.ext (congrArg B.rays.toPi (B.coords.apply_symm_apply _))
      (congrArg B.rays.toPi (B.coords.apply_symm_apply _)))

end FurtherTheory.GoldmanTuraev

end
