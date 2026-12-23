/-
A turned pair of links moved into general position, with crossings on both sides of the wall.
-/
import Canon.Lemmas.Khovanov.Mutation.RadialKink
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Skein.Kauffman.Tilt
import Canon.Knot.Complement
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# General position of a turned pair

A small shear makes the projection of the first link of a turned pair regular and keeps the four
radial segments; kinks on the segments, one on each side of the wall, then put a crossing between
any two meetings of a component with the wall.  Both changes carry the pair to a turned pair of
isotopic links.

## Main results

* `Knot.TurnedPair.exists_regular`: the shear.
* `Knot.TurnedPair.exists_kinked`, `Knot.TurnedPair.exists_kinked_crossing`: the kinks.
-/

open scoped Manifold ContDiff Topology
open Diagram Knot.RegularProjection

noncomputable section

namespace Knot

variable {n n' : ℕ}

/-- The planar part of a point given by its coordinates at one of the four points on the wall. -/
theorem norm_sq_vertProj_frame (u v z : ℝ) (k : ZMod 4) :
    ‖vertProj (u • wallPoint k + v • wallPoint (k + 1) + EuclideanSpace.single 2 z)‖ ^ 2 =
      u ^ 2 + v ^ 2 := by
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hk : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two]
  obtain rfl | rfl | rfl | rfl := hk k <;>
    simp +decide [vertProj, wallPoint] <;> linear_combination (u ^ 2 + v ^ 2) / 2 * h

/-- A point given by its coordinates at a point on the wall is over the axis only if the two
coordinates vanish. -/
theorem eq_zero_of_vertProj_frame_eq_zero {u v z : ℝ} {k : ZMod 4}
    (h : vertProj (u • wallPoint k + v • wallPoint (k + 1) + EuclideanSpace.single 2 z) = 0) :
    u = 0 ∧ v = 0 := by
  have := norm_sq_vertProj_frame u v z k
  rw [h, norm_zero] at this
  constructor <;> nlinarith [sq_nonneg u, sq_nonneg v]

/-- The height of a point given by its coordinates at one of the four points on the wall. -/
theorem frame_apply_two (u v z : ℝ) (k : ZMod 4) :
    (u • wallPoint k + v • wallPoint (k + 1) + EuclideanSpace.single 2 z :
      EuclideanSpace ℝ (Fin 3)) 2 = z := by
  simp [wallPoint]

/-- The planar part determines the two coordinates and, inside a sector, the point on the wall. -/
theorem eq_of_vertProj_frame_eq {u v z u' v' z' : ℝ} {k m : ZMod 4} (hv : 0 ≤ v) (hu : v < u)
    (hv' : 0 ≤ v') (hu' : v' < u')
    (h : vertProj (u • wallPoint k + v • wallPoint (k + 1) + EuclideanSpace.single 2 z) =
      vertProj (u' • wallPoint m + v' • wallPoint (m + 1) + EuclideanSpace.single 2 z')) :
    k = m ∧ u = u' ∧ v = v' := by
  have hq : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h
  have hk : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  obtain rfl | rfl | rfl | rfl := hk k <;> obtain rfl | rfl | rfl | rfl := hk m <;>
    simp +decide [vertProj, wallPoint] at h0 h1 ⊢ <;>
    first
      | (constructor <;> nlinarith)
      | nlinarith

variable {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n'}

namespace TurnedPair

variable (P : TurnedPair L L')

/-- **Regular projection.**  A turned pair is isotopic to one whose first link projects regularly;
the planar conditions are those of `Diagram.PlaneDiagram.ofLink`. -/
theorem exists_regular :
    ∃ (M : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (M' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n')
      (Q : TurnedPair M M'), Q.axis = P.axis ∧ Q.insideReversed = P.insideReversed ∧
        L.IsotopicB M ∧ L'.IsotopicB M' ∧ (∀ i t, vertProj (deriv (M i) t) ≠ 0) ∧
        (∀ i j s t, vertProj (M i s) = vertProj (M j t) → ¬ SameParam i j s t →
          LinearIndependent ℝ ![vertProj (deriv (M i) s), vertProj (deriv (M j) t)]) ∧
        ∀ i j k s t u, vertProj (M i s) = vertProj (M j t) →
          vertProj (M j t) = vertProj (M k u) →
          SameParam i j s t ∨ SameParam j k t u ∨ SameParam i k s u := by
  obtain ⟨B, hB⟩ := L.isCompact_carrier.exists_bound_of_continuousOn
    (show ContinuousOn (fun x : EuclideanSpace ℝ (Fin 3) => x 2) L.carrier by fun_prop)
  set B' := max B 0 + 1 with hB'
  have hB0 : 0 < B' := by positivity
  obtain ⟨w, hw2, hwa, hwb, h1, h2, h3⟩ := Skein.KauffmanSphere.exists_shear_regular L
    (δ := P.width / (4 * B')) (by have := P.width_pos; positivity)
  have hmove : ∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ L.carrier,
      |‖vertProj (shear w c x)‖ - ‖vertProj x‖| < P.width / 2 := by
    intro c hc x hx
    refine lt_of_le_of_lt (abs_norm_sub_norm_le _ _) ?_
    have hx2 : |x 2| ≤ B' := by
      have := hB x hx
      rw [Real.norm_eq_abs] at this
      linarith [le_max_left B 0]
    have hcx : |c * x 2| ≤ B' := by
      rw [abs_mul, abs_of_nonneg hc.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hc.2).trans hx2
    have hd : P.width / (4 * B') * B' = P.width / 4 := by field_simp
    have hk : ∀ a : ℝ, |a| < P.width / (4 * B') → |c * x 2 * a| ≤ P.width / 4 := fun a ha => by
      rw [abs_mul, ← hd, mul_comm (P.width / (4 * B'))]
      exact mul_le_mul hcx ha.le (abs_nonneg _) hB0.le
    have hp := P.width_pos
    have ha := sq_le_sq' (abs_le.1 (hk _ hwa)).1 (abs_le.1 (hk _ hwa)).2
    have hb := sq_le_sq' (abs_le.1 (hk _ hwb)).1 (abs_le.1 (hk _ hwb)).2
    rw [EuclideanSpace.norm_eq, Real.sqrt_lt' (by positivity), Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, vertProj, shear_apply,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring_nf at ha hb ⊢
    nlinarith
  have hfix : ∀ c, ∀ x ∈ L.carrier, |‖vertProj x‖ - 1| ≤ P.width → shear w c x = x := by
    intro c x hx hr
    obtain ⟨k, hk⟩ := P.eq_smul_wallPoint hx hr
    have h0 : x 2 = 0 := by rw [hk]; simp [wallPoint]
    rw [shear_apply, h0, zero_smul, smul_zero, sub_zero]
  have hfd : ∀ c i t,
      fderiv ℝ (fun x => shear w c x) (L i t) (deriv (L i) t) = shear w c (deriv (L i) t) :=
    fun c i t => by rw [(shear w c).hasFDerivAt.fderiv]
  have hs : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => shear w q.1 q.2 := by
    simp only [shear_apply]
    exact contDiff_snd.sub (contDiff_fst.smul
      (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_snd).smul
        contDiff_const))
  have hw := P.width_pos
  obtain ⟨M, M', Q, ha, -, hr, hM, hLM, hLM'⟩ := P.exists_map (fun c x => shear w c x)
    (w := P.width / 2) (by linarith) (by linarith) hs
    (fun x _ => by simp [shear_apply]) (fun c _ => (shear_injective hw2 c).injOn)
    (fun c _ i t h => L.deriv_ne_zero i t
      (shear_injective hw2 c ((hfd c i t).symm.trans h |>.trans (map_zero _).symm)))
    (fun c _ x hx hr => hfix c x hx (by linarith))
    (fun c hc x hx hr => by
      by_cases h : |‖vertProj x‖ - 1| ≤ P.width
      · rwa [hfix c x hx h]
      · have := (abs_lt.1 (hmove c hc x hx)).2
        rcases lt_abs.1 (not_le.1 h) with h' | h' <;> linarith)
    (fun c hc x hx hr => by
      by_cases h : |‖vertProj x‖ - 1| ≤ P.width
      · rwa [hfix c x hx h]
      · have := (abs_lt.1 (hmove c hc x hx)).1
        rcases lt_abs.1 (not_le.1 h) with h' | h' <;> linarith)
  have hd : ∀ i t, deriv (M i) t = shear w 1 (deriv (L i) t) := fun i t => by
    rw [funext (hM i), deriv_shear_comp w 1 ((L.contDiff i).differentiable (by simp) t)]
  refine ⟨M, M', Q, ha, hr, hLM, hLM', fun i t => ?_, fun i j s t => ?_,
    fun i j k s t u => ?_⟩
  · rw [hd]
    exact h1 i t
  · rw [hd, hd, hM, hM]
    exact h2 i j s t
  · rw [hM, hM, hM]
    exact h3 i j k s t u

/-- The kinked point of the band of half width `δ` inside that of the pair: it is given in the
frame of a point on the wall, stays in the band and on its side. -/
theorem exists_kinked_point {δ : ℝ} (hδ : 0 < δ) (hδw : δ < P.width) (hδh : δ ≤ 1 / 2)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ L.carrier) (hr : |‖vertProj x‖ - 1| ≤ δ)
    {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    ∃ k, x = ‖vertProj x‖ • wallPoint k ∧
      radialKink δ c x = kinkRadX δ c ‖vertProj x‖ • wallPoint k +
        kinkRadY δ c ‖vertProj x‖ • wallPoint (k + 1) +
        EuclideanSpace.single 2 (kinkRadZ δ c ‖vertProj x‖) ∧
      kinkRadY δ c ‖vertProj x‖ < kinkRadX δ c ‖vertProj x‖ ∧
      0 ≤ kinkRadY δ c ‖vertProj x‖ ∧ |‖vertProj (radialKink δ c x)‖ - 1| ≤ δ ∧
      (‖vertProj x‖ < 1 - δ / 8 → ‖vertProj (radialKink δ c x)‖ < 1 - δ / 8) ∧
      (1 + δ / 8 < ‖vertProj x‖ → 1 + δ / 8 < ‖vertProj (radialKink δ c x)‖) := by
  obtain ⟨k, hk⟩ := P.eq_smul_wallPoint hx (hr.trans hδw.le)
  obtain ⟨a, b⟩ := abs_le.1 hr
  have e : radialKink δ c x = _ :=
    (congrArg (radialKink δ c) hk).trans (radialKink_smul_wallPoint (by linarith) k)
  obtain ⟨hY, hmid, hin, hout⟩ := kinkRad_mem hδ hc.1 hc.2 hr
  have hn := norm_sq_vertProj_frame (kinkRadX δ c ‖vertProj x‖) (kinkRadY δ c ‖vertProj x‖)
    (kinkRadZ δ c ‖vertProj x‖) k
  rw [← e] at hn
  have hn0 := norm_nonneg (vertProj (radialKink δ c x))
  refine ⟨k, hk, e, ?_⟩
  rcases lt_or_ge ‖vertProj x‖ (1 - δ / 8) with h | h
  · obtain ⟨i1, i2⟩ := hin h
    exact ⟨by nlinarith, hY, abs_le.2 ⟨by nlinarith, by nlinarith⟩, fun _ => by nlinarith,
      fun h' => by linarith⟩
  rcases le_or_gt ‖vertProj x‖ (1 + δ / 8) with h' | h'
  · obtain ⟨m1, m2⟩ := hmid (abs_le.2 ⟨by linarith, by linarith⟩)
    exact ⟨by linarith, hY, abs_le.2 ⟨by nlinarith, by nlinarith⟩, fun g => by linarith,
      fun g => by linarith⟩
  · obtain ⟨o1, o2⟩ := hout h'
    exact ⟨by nlinarith, hY, abs_le.2 ⟨by nlinarith, by nlinarith⟩, fun g => by linarith,
      fun _ => by nlinarith⟩

/-- A kinked point over the kinked point of the band comes from the band. -/
theorem abs_sub_one_le_of_kinked_eq {δ : ℝ} (hδ : 0 < δ) (hδw : δ < P.width) (hδh : δ ≤ 1 / 2)
    {x y : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ L.carrier) {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (h : vertProj (radialKink δ c x) = vertProj (radialKink δ c y))
    (hr : |‖vertProj x‖ - 1| ≤ δ) : |‖vertProj y‖ - 1| ≤ δ := by
  by_contra hy
  obtain ⟨k, -, -, -, -, hb, -⟩ := P.exists_kinked_point hδ hδw hδh hx hr hc
  rw [h, radialKink_of_far hδ (Or.inl (by linarith [not_le.1 hy]))] at hb
  exact hy hb

/-- Near the wall the distance from the axis is a parameter of the component. -/
theorem exists_hasDerivAt_radius (i : Fin n) {t : ℝ}
    (h : |‖vertProj (L i t)‖ - 1| < P.width) :
    ∃ k g, g ≠ (0 : ℝ) ∧ HasDerivAt (fun s => ‖vertProj (L i s)‖) g t ∧
      L i t = ‖vertProj (L i t)‖ • wallPoint k ∧
      ∀ᶠ s in 𝓝 t, L i s = ‖vertProj (L i s)‖ • wallPoint k := by
  obtain ⟨k, hk⟩ := P.eventually_eq_smul_wallPoint i h
  have hne : vertProj (L i t) ≠ 0 := fun h0 => by
    rw [h0, norm_zero, zero_sub, abs_neg, abs_one] at h
    linarith [P.width_lt]
  have hd : DifferentiableAt ℝ (fun s => ‖vertProj (L i s)‖) t :=
    ((vertProjL.differentiableAt.comp t ((L.contDiff i).differentiable (by simp) t)).norm ℝ hne :)
  refine ⟨k, _, fun h0 => ?_, hd.hasDerivAt, hk.self_of_nhds.2, hk.mono fun s hs => hs.2⟩
  have hev : L i =ᶠ[𝓝 t] fun s => ‖vertProj (L i s)‖ • wallPoint k :=
    hk.mono fun s hs => hs.2
  refine L.deriv_ne_zero i t ?_
  rw [hev.deriv_eq, (hd.hasDerivAt.smul_const (wallPoint k)).deriv, h0, zero_smul]

/-- The velocity of the kinked link in the band. -/
theorem exists_kinked_deriv {δ : ℝ} (hδ : 0 < δ) (hδw : δ < P.width) (hδh : δ ≤ 1 / 2) (c : ℝ)
    (i : Fin n) {t : ℝ} (h : |‖vertProj (L i t)‖ - 1| ≤ δ) :
    ∃ k g, g ≠ (0 : ℝ) ∧ L i t = ‖vertProj (L i t)‖ • wallPoint k ∧
      deriv (fun s => radialKink δ c (L i s)) t =
        g • (deriv (kinkRadX δ c) ‖vertProj (L i t)‖ • wallPoint k +
          deriv (kinkRadY δ c) ‖vertProj (L i t)‖ • wallPoint (k + 1) +
          EuclideanSpace.single 2 (deriv (kinkRadZ δ c) ‖vertProj (L i t)‖)) := by
  obtain ⟨k, g, hg, hgd, hk, hev⟩ := P.exists_hasDerivAt_radius i (h.trans_lt hδw)
  refine ⟨k, g, hg, hk, ?_⟩
  obtain ⟨ε, hε, hs⟩ := exists_side hδ ‖vertProj (L i t)‖
  obtain ⟨dX, dY, dZ⟩ := hasDerivAt_kinkRad (c := c) hδ hε hs
  have hsing : ∀ z : ℝ, EuclideanSpace.single (2 : Fin 3) z =
      z • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := fun z => by
    ext j
    fin_cases j <;> simp
  simp only [hsing (deriv _ _)]
  rw [dX.deriv, dY.deriv, dZ.deriv]
  have hd := (((dX.comp t hgd).smul_const (wallPoint k)).add
    ((dY.comp t hgd).smul_const (wallPoint (k + 1)))).add
    ((dZ.comp t hgd).smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
  refine (hd.congr_of_eventuallyEq ?_).deriv.trans ?_
  · have hc : Continuous fun s => ‖vertProj (L i s)‖ :=
      (vertProjL.continuous.comp (L.contDiff i).continuous).norm
    have hpos : (0 : ℝ) < ‖vertProj (L i t)‖ := by linarith [(abs_le.1 h).1]
    filter_upwards [hev, (isOpen_lt continuous_const hc).mem_nhds hpos] with s hs hs'
    simp only [Pi.add_apply, Function.comp_apply]
    rw [← hsing, ← radialKink_smul_wallPoint hs' k, ← hs]
  · simp only [mul_smul, smul_add, mul_comm _ g]

omit P in
/-- Off the band the kinks do not change the velocity. -/
theorem deriv_kinked_of_far {δ : ℝ} (hδ : 0 < δ) (c : ℝ) (i : Fin n) {t : ℝ}
    (h : 5 * δ / 8 < |‖vertProj (L i t)‖ - 1|) :
    deriv (fun s => radialKink δ c (L i s)) t = deriv (L i) t := by
  refine Filter.EventuallyEq.deriv_eq ?_
  have hc : Continuous fun s => |‖vertProj (L i s)‖ - 1| :=
    ((vertProjL.continuous.comp (L.contDiff i).continuous).norm.sub continuous_const).abs
  filter_upwards [(isOpen_lt continuous_const hc).mem_nhds h] with s hs
  exact radialKink_of_far hδ (Or.inl (le_of_lt hs))

/-- Two different points of the kinked link over one point, one of them in the band: both are in
the band, on one ray, at the radii of a double point of a kink. -/
theorem kinked_double {δ : ℝ} (hδ : 0 < δ) (hδw : δ < P.width) (hδh : δ ≤ 1 / 2) {i j : Fin n}
    {s t : ℝ} (h : vertProj (radialKink δ 1 (L i s)) = vertProj (radialKink δ 1 (L j t)))
    (hne : ¬ SameParam i j s t) (hs : |‖vertProj (L i s)‖ - 1| ≤ δ) :
    |‖vertProj (L j t)‖ - 1| ≤ δ ∧ ‖vertProj (L i s)‖ ≠ ‖vertProj (L j t)‖ ∧
      kinkRadX δ 1 ‖vertProj (L i s)‖ = kinkRadX δ 1 ‖vertProj (L j t)‖ ∧
      kinkRadY δ 1 ‖vertProj (L i s)‖ = kinkRadY δ 1 ‖vertProj (L j t)‖ ∧
      ∀ k m, L i s = ‖vertProj (L i s)‖ • wallPoint k →
        L j t = ‖vertProj (L j t)‖ • wallPoint m → k = m := by
  have hone : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.2 zero_le_one
  have ht := P.abs_sub_one_le_of_kinked_eq hδ hδw hδh (mem_carrier L i s) hone h hs
  obtain ⟨k, hk, e, hlt, hY, -⟩ := P.exists_kinked_point hδ hδw hδh (mem_carrier L i s) hs hone
  obtain ⟨m, hm, e', hlt', hY', -⟩ :=
    P.exists_kinked_point hδ hδw hδh (mem_carrier L j t) ht hone
  rw [e, e'] at h
  obtain ⟨rfl, hX, hYY⟩ := eq_of_vertProj_frame_eq hY hlt hY' hlt' h
  have hpos : ∀ {r : ℝ}, |r - 1| ≤ δ → 0 < r := fun hr => by linarith [(abs_le.1 hr).1]
  refine ⟨ht, fun he => hne (L.injective (by rw [hk, hm, he])), hX, hYY,
    fun k' m' hk' hm' => ?_⟩
  rw [(eq_of_smul_wallPoint_eq (hpos hs) (hpos hs) (hk'.symm.trans hk)).1,
    (eq_of_smul_wallPoint_eq (hpos ht) (hpos ht) (hm'.symm.trans hm)).1]

/-- The kinks carry a turned pair to a turned pair. -/
theorem exists_kinked {δ : ℝ} (hδ : 0 < δ) (hδw : δ < P.width) (hδh : δ ≤ 1 / 2) :
    ∃ (M : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (M' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n')
      (Q : TurnedPair M M'), Q.axis = P.axis ∧ Q.insideReversed = P.insideReversed ∧
        (∀ i t, M i t = radialKink δ 1 (L i t)) ∧ L.IsotopicB M ∧ L'.IsotopicB M' := by
  have hdiff : ∀ c, Differentiable ℝ (radialKink δ c) := fun c =>
    (((contDiff_radialKink hδ (by linarith)).comp
      (contDiff_const.prodMk contDiff_id)).differentiable (by simp) : _)
  obtain ⟨M, M', Q, hQa, -, hQr, hM, hLM, hLM'⟩ := P.exists_map (radialKink δ) (w := δ / 8)
    (by linarith) (by linarith) (contDiff_radialKink hδ (by linarith))
    (fun x _ => radialKink_zero_left δ x)
    (fun c hc x hx y hy h => by
      have hv := congrArg vertProj h
      by_cases hr : |‖vertProj x‖ - 1| ≤ δ
      · have hr' := P.abs_sub_one_le_of_kinked_eq hδ hδw hδh hx hc hv hr
        obtain ⟨k, hk, e, hlt, hY, -⟩ := P.exists_kinked_point hδ hδw hδh hx hr hc
        obtain ⟨m, hm, e', hlt', hY', -⟩ := P.exists_kinked_point hδ hδw hδh hy hr' hc
        rw [e, e'] at h hv
        obtain ⟨rfl, hX, -⟩ := eq_of_vertProj_frame_eq hY hlt hY' hlt' hv
        have hZ := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
        simp only [frame_apply_two] at hZ
        rw [hk, hm, eq_of_kinkRad_eq hδ hc.1 hc.2 hX hZ]
      · have hr' : ¬ |‖vertProj y‖ - 1| ≤ δ := fun hr' =>
          hr (P.abs_sub_one_le_of_kinked_eq hδ hδw hδh hy hc hv.symm hr')
        rwa [radialKink_of_far hδ (Or.inl (by linarith [not_le.1 hr])),
          radialKink_of_far hδ (Or.inl (by linarith [not_le.1 hr']))] at h)
    (fun c hc i t => by
      have hch := ((hdiff c (L i t)).hasFDerivAt.comp_hasDerivAt t
        ((L.contDiff i).differentiable (by simp) t).hasDerivAt).deriv
      rw [← hch]
      by_cases hr : |‖vertProj (L i t)‖ - 1| ≤ δ
      · obtain ⟨k, g, hg, -, e⟩ := P.exists_kinked_deriv hδ hδw hδh c i hr
        rw [Function.comp_def, e]
        refine smul_ne_zero hg fun h0 => kinkRad_deriv_ne_zero hδ c _
          ⟨(eq_zero_of_vertProj_frame_eq_zero (by
            rw [h0]
            ext j
            fin_cases j <;> simp [vertProj])).1, ?_⟩
        have := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h0
        simp only [frame_apply_two] at this
        simpa using this
      · rw [Function.comp_def, deriv_kinked_of_far hδ c i (by linarith [not_le.1 hr])]
        exact L.deriv_ne_zero i t)
    (fun c _ x _ hr => radialKink_of_far hδ (Or.inr (by linarith)))
    (fun c hc x hx h => by
      by_cases hr : |‖vertProj x‖ - 1| ≤ δ
      · obtain ⟨k, -, -, -, -, -, hin, -⟩ := P.exists_kinked_point hδ hδw hδh hx hr hc
        exact hin h
      · rwa [radialKink_of_far hδ (Or.inl (by linarith [not_le.1 hr]))])
    (fun c hc x hx h => by
      by_cases hr : |‖vertProj x‖ - 1| ≤ δ
      · obtain ⟨k, -, -, -, -, -, -, hout⟩ := P.exists_kinked_point hδ hδw hδh hx hr hc
        exact hout h
      · rwa [radialKink_of_far hδ (Or.inl (by linarith [not_le.1 hr]))])
  exact ⟨M, M', Q, hQa, hQr, hM, hLM, hLM'⟩

variable {M : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {δ : ℝ}
  (hδ : 0 < δ) (hδw : δ < P.width) (hδh : δ ≤ 1 / 2)
  (hM : ∀ i t, M i t = radialKink δ 1 (L i t))
include P hδ hδw hδh hM

/-- A kinked component is an immersed curve in the plane. -/
theorem kinked_immersed (r1 : ∀ i t, vertProj (deriv (L i) t) ≠ 0) (i : Fin n) (t : ℝ) :
    vertProj (deriv (M i) t) ≠ 0 := by
  rw [funext (hM i)]
  by_cases hr : |‖vertProj (L i t)‖ - 1| ≤ δ
  · obtain ⟨k, g, hg, -, e⟩ := P.exists_kinked_deriv hδ hδw hδh 1 i hr
    rw [e, ← vertProjL_apply, map_smul, vertProjL_apply]
    exact smul_ne_zero hg fun h0 =>
      kinkRad_planeDeriv_ne_zero hδ _ (eq_zero_of_vertProj_frame_eq_zero h0)
  · rw [deriv_kinked_of_far hδ 1 i (by linarith [not_le.1 hr])]
    exact r1 i t

/-- Off the band a kinked double point is a double point of the unkinked projection. -/
theorem not_band_of_kinked_eq {i j : Fin n} {s t : ℝ} (h : vertProj (M i s) = vertProj (M j t))
    (hs : ¬ |‖vertProj (L i s)‖ - 1| ≤ δ) :
    ¬ |‖vertProj (L j t)‖ - 1| ≤ δ ∧ vertProj (L i s) = vertProj (L j t) := by
  rw [hM, hM] at h
  have ht : ¬ |‖vertProj (L j t)‖ - 1| ≤ δ := fun ht => hs (P.abs_sub_one_le_of_kinked_eq hδ hδw
    hδh (mem_carrier L j t) (Set.right_mem_Icc.2 zero_le_one) h.symm ht)
  refine ⟨ht, ?_⟩
  rwa [radialKink_of_far hδ (Or.inl (by linarith [not_le.1 hs])),
    radialKink_of_far hδ (Or.inl (by linarith [not_le.1 ht]))] at h

/-- The double points of a kinked projection are transversal. -/
theorem kinked_transversal
    (r2 : ∀ i j s t, vertProj (L i s) = vertProj (L j t) → ¬ SameParam i j s t →
      LinearIndependent ℝ ![vertProj (deriv (L i) s), vertProj (deriv (L j) t)])
    {i j : Fin n} {s t : ℝ} (h : vertProj (M i s) = vertProj (M j t))
    (hne : ¬ SameParam i j s t) :
    LinearIndependent ℝ ![vertProj (deriv (M i) s), vertProj (deriv (M j) t)] := by
  rw [funext (hM i), funext (hM j)]
  by_cases hs : |‖vertProj (L i s)‖ - 1| ≤ δ
  · obtain ⟨ht, hrs, hX, hY, hkm⟩ := P.kinked_double hδ hδw hδh (by rwa [← hM, ← hM]) hne hs
    obtain ⟨k, g, hg, hk, e⟩ := P.exists_kinked_deriv hδ hδw hδh 1 i hs
    obtain ⟨m, g', hg', hm, e'⟩ := P.exists_kinked_deriv hδ hδw hδh 1 j ht
    obtain rfl := hkm k m hk hm
    obtain ⟨-, hdet⟩ := kinkRad_double hδ hrs hX hY
    rw [e, e', LinearIndependent.pair_iff]
    intro a b hab
    have e2 : ∀ z : ℝ, vertProj (EuclideanSpace.single (2 : Fin 3) z) = 0 := fun z => by
      ext l
      fin_cases l <;> simp [vertProj]
    obtain ⟨z1, z2⟩ := eq_zero_of_vertProj_frame_eq_zero
      (u := a * g * deriv (kinkRadX δ 1) ‖vertProj (L i s)‖ +
        b * g' * deriv (kinkRadX δ 1) ‖vertProj (L j t)‖)
      (v := a * g * deriv (kinkRadY δ 1) ‖vertProj (L i s)‖ +
        b * g' * deriv (kinkRadY δ 1) ‖vertProj (L j t)‖) (z := 0) (k := k) (by
        simp only [← vertProjL_apply, map_add, map_smul] at hab e2 ⊢
        simp only [e2, add_zero, add_smul, mul_smul, smul_add] at hab ⊢
        rw [← hab]
        abel)
    constructor
    · refine (mul_eq_zero.1 (mul_right_cancel₀ hdet (?_ : a * g * _ = 0 * _))).resolve_right hg
      linear_combination deriv (kinkRadY δ 1) ‖vertProj (L j t)‖ * z1 -
        deriv (kinkRadX δ 1) ‖vertProj (L j t)‖ * z2
    · refine (mul_eq_zero.1
        (mul_right_cancel₀ hdet (?_ : b * g' * _ = 0 * _))).resolve_right hg'
      linear_combination -(deriv (kinkRadY δ 1) ‖vertProj (L i s)‖) * z1 +
        deriv (kinkRadX δ 1) ‖vertProj (L i s)‖ * z2
  · obtain ⟨ht, hL⟩ := P.not_band_of_kinked_eq hδ hδw hδh hM h hs
    rw [deriv_kinked_of_far hδ 1 i (by linarith [not_le.1 hs]),
      deriv_kinked_of_far hδ 1 j (by linarith [not_le.1 ht])]
    exact r2 i j s t hL hne

/-- A kinked projection has no triple points. -/
theorem kinked_no_triple
    (r3 : ∀ i j k s t u, vertProj (L i s) = vertProj (L j t) →
      vertProj (L j t) = vertProj (L k u) →
      SameParam i j s t ∨ SameParam j k t u ∨ SameParam i k s u)
    {i j k : Fin n} {s t u : ℝ} (h : vertProj (M i s) = vertProj (M j t))
    (h' : vertProj (M j t) = vertProj (M k u)) :
    SameParam i j s t ∨ SameParam j k t u ∨ SameParam i k s u := by
  by_cases hs : |‖vertProj (L i s)‖ - 1| ≤ δ
  · by_contra hcon
    push Not at hcon
    obtain ⟨n1, n2, n3⟩ := hcon
    rw [hM, hM] at h h'
    obtain ⟨ht, hrs, hX, hY, -⟩ := P.kinked_double hδ hδw hδh h n1 hs
    obtain ⟨-, hru, hX', hY', -⟩ := P.kinked_double hδ hδw hδh h' n2 ht
    obtain ⟨-, hsu, -⟩ := P.kinked_double hδ hδw hδh (h.trans h') n3 hs
    obtain ⟨⟨ε, hε, e1, b1⟩, -⟩ := kinkRad_double hδ hrs hX hY
    obtain ⟨⟨ε', hε', e2, b2⟩, -⟩ := kinkRad_double hδ hru hX' hY'
    obtain ⟨a1, a2⟩ := abs_lt.1 b1
    obtain ⟨a3, a4⟩ := abs_lt.1 b2
    simp only [kinkRadius] at e1 e2 a1 a2 a3 a4
    rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl
    · exact hsu (by linarith)
    · linarith
    · linarith
    · exact hsu (by linarith)
  · obtain ⟨ht, hL⟩ := P.not_band_of_kinked_eq hδ hδw hδh hM h hs
    obtain ⟨-, hL'⟩ := P.not_band_of_kinked_eq hδ hδw hδh hM h' ht
    exact r3 i j k s t u hL hL'

/-- Kinking moves no point to the wall. -/
theorem norm_eq_one_of_kinked {i : Fin n} {t : ℝ} (h : ‖vertProj (M i t)‖ = 1) :
    ‖vertProj (L i t)‖ = 1 := by
  have hone : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.2 zero_le_one
  rw [hM] at h
  by_cases hr : |‖vertProj (L i t)‖ - 1| ≤ δ
  · obtain ⟨k, -, -, -, -, -, hin, hout⟩ :=
      P.exists_kinked_point hδ hδw hδh (mem_carrier L i t) hr hone
    rcases lt_or_ge ‖vertProj (L i t)‖ (1 - δ / 8) with g | g
    · linarith [hin g]
    rcases le_or_gt ‖vertProj (L i t)‖ (1 + δ / 8) with g' | g'
    · rwa [radialKink_of_far hδ (Or.inr (abs_le.2 ⟨by linarith, by linarith⟩))] at h
    · linarith [hout g']
  · rwa [radialKink_of_far hδ (Or.inl (by linarith [not_le.1 hr]))] at h

/-- Between two meetings with the wall a kinked component passes a double point of a kink. -/
theorem exists_kinked_crossing {i : Fin n} {s t : ℝ} (hst : s < t)
    (hs : ‖vertProj (M i s)‖ = 1) (ht : ‖vertProj (M i t)‖ = 1) :
    ∃ u ∈ Set.Ioo s t, ∃ j w, vertProj (M j w) = vertProj (M i u) ∧ ¬ SameParam i j u w := by
  have hone : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.2 zero_le_one
  have hs' := P.norm_eq_one_of_kinked hδ hδw hδh hM hs
  have ht' := P.norm_eq_one_of_kinked hδ hδw hδh hM ht
  set r : ℝ → ℝ := fun v => ‖vertProj (L i v)‖ with hr
  have hrc : Continuous r := (vertProjL.continuous.comp (L.contDiff i).continuous).norm
  obtain ⟨u, hu, hbig⟩ : ∃ u ∈ Set.Ioo s t, δ ≤ |r u - 1| := by
    by_contra hcon
    push Not at hcon
    obtain ⟨u, hu, hd⟩ := exists_deriv_eq_zero hst hrc.continuousOn (hs'.trans ht'.symm)
    obtain ⟨k, g, hg, hgd, -⟩ := P.exists_hasDerivAt_radius i ((hcon u hu).trans hδw)
    exact hg (hgd.deriv.symm.trans hd)
  obtain ⟨ε, hε, hεu⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ δ ≤ ε * (r u - 1) := by
    rcases le_abs.1 hbig with h | h
    · exact ⟨1, Or.inl rfl, by linarith⟩
    · exact ⟨-1, Or.inr rfl, by linarith⟩
  obtain ⟨a, b, ha, hb, hab, hX, hY⟩ := exists_kinkRad_double hδ hε
  obtain ⟨a1, a2⟩ := abs_lt.1 ha
  obtain ⟨b1, b2⟩ := abs_lt.1 hb
  simp only [kinkRadius] at a1 a2 b1 b2
  have hbd : |b - 1| ≤ δ := by
    rcases hε with rfl | rfl <;> exact abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨v, hv, hva⟩ : ∃ v ∈ Set.Ioo s u, r v = a := by
    rcases hε with rfl | rfl
    · exact intermediate_value_Ioo hu.1.le hrc.continuousOn
        ⟨by rw [show r s = 1 from hs']; linarith, by linarith⟩
    · exact intermediate_value_Ioo' hu.1.le hrc.continuousOn
        ⟨by linarith, by rw [show r s = 1 from hs']; linarith⟩
  have had : |r v - 1| ≤ δ := by
    rw [hva]
    rcases hε with rfl | rfl <;> exact abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨k, hk, e, -⟩ := P.exists_kinked_point hδ hδw hδh (mem_carrier L i v) had hone
  have hbn : ‖vertProj (b • wallPoint k)‖ = b := by
    rw [Diagram.vertProj_smul, norm_smul, norm_vertProj_wallPoint, mul_one, Real.norm_eq_abs,
      abs_of_pos (by linarith [(abs_le.1 hbd).1])]
  obtain ⟨j, w, hw⟩ := Set.mem_iUnion.1
    ((P.mem_wall (b • wallPoint k) (by rw [hbn]; linarith)).2 ⟨k, by rw [hbn]⟩)
  refine ⟨v, ⟨hv.1, hv.2.trans hu.2⟩, j, w, ?_, fun hp => hab ?_⟩
  · rw [hM, hM, hw, e, radialKink_smul_wallPoint (by linarith [(abs_le.1 hbd).1]) k,
      show ‖vertProj (L i v)‖ = a from hva, hX, hY]
    ext l
    fin_cases l <;> simp [vertProj]
  · have hh := congrArg (fun x => ‖vertProj x‖) (PlaneDiagram.link_apply_eq_of_sameParam L hp)
    simp only [hw, hbn] at hh
    exact hva.symm.trans hh

end TurnedPair

end Knot
