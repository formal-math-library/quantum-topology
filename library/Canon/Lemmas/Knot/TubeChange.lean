/-
Change of tube: two tubes around one link that preserve the same orientation have conjugate
meridians, and their parallels differ, after the same conjugation, by a power of the meridian.
-/
import Canon.Knot.Tube
import Canon.Knot.Complement
import Canon.Manifold3.OrientedSurgery
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Knot.TubeComplement
import Canon.Lemmas.Knot.MeridianHomology
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.FundamentalGroup.CircleIndex
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Manifold.LocalRightInverse
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.ModelSpaceOrientation
import Canon.Lemmas.Manifold3.SolidTorusOrientation
import Canon.Lemmas.Topology.CircleLog
import Canon.Lemmas.Analysis.ThinTube

/-!
# Change of tube

Let `T` and `T'` be two tubes around a link `L` in an oriented 3-manifold `M`, both preserving
orientation, and fix a component `i`.  A meridian of `T` is a loop `m` of the link complement
with `m s = T i (0, e^{2πis})`, a parallel a loop `l` with `l s = T i (2πs, 1)`; likewise `m'`
and `l'` for `T'`.  The main result, `Knot.Tube.exists_path_meridian_parallel`, says that one
path `γ` of the complement, from the base point of `T'` to that of `T`, carries the class of `m'`
to the class of `m` and the class of `l'` to the class of `l` times a power of the class of `m`:
the meridian of a component and, up to meridians, its parallel do not depend on the tube.

The proof reads a thin part of `T'` in the coordinates of `T`.

* A thin enough part of `T'` lies in the image of `T i`
  (`Knot.Tube.exists_pos_forall_mem_range`), on which the circle coordinate
  (`Knot.Tube.angleCoord`) and the disc coordinate are continuous.
* A loop inside the image of `T i` and off the link is pushed radially onto the boundary torus
  of `T`, where its class is `l ^ d * m ^ e`, with `d` and `e` the winding numbers of its two
  coordinates (`Knot.Tube.exists_path_forall_transport_eq`).
* Along the thin meridian of `T'` the circle coordinate of `T` does not wind, because the
  meridian bounds a disc in the image of `T i`, and the disc coordinate winds once: it is the
  image of a circle under a map of the plane whose derivative at the centre has positive
  determinant, both tubes having the same core and preserving the same orientation
  (`Knot.Tube.exists_hasFDerivAt_transition`).  Along the thin parallel of `T'` the circle
  coordinate winds once, because the parallel is homotopic to the core.

When the meridian has infinite order in the first homology of the complement of the component,
as in the 3-sphere, the power of the meridian is the difference of the framing numbers of the two
tubes (`Knot.Tube.exists_path_meridian_parallel_of_hasFraming`,
`Knot.Tube.exists_path_meridian_parallel_sphere`).  In particular two zero-framed tubes of a link
of the 3-sphere that preserve the same orientation have, after one change of base point, the
same meridian and the same parallel (`Knot.Tube.exists_path_meridian_parallel_of_isZeroFramed`).
-/

open scoped Manifold ContDiff Topology
open Set unitInterval

namespace FundamentalGroup

/-- A loop on the torus `Circle × Circle` whose two coordinate loops wind `d` and `e` times has
the class of the standard loop winding `d` times around the first factor and `e` times around the
second. -/
theorem torus_eq_torusLoop_of_winding (α β : ℝ) (d e : ℤ)
    (q : Path (Circle.exp α, Circle.exp β) (Circle.exp α, Circle.exp β))
    (h1 : Circle.fundamentalGroupEquiv (Circle.exp α)
      (fromPath (Path.Homotopic.Quotient.mk (q.map continuous_fst))) = Multiplicative.ofAdd d)
    (h2 : Circle.fundamentalGroupEquiv (Circle.exp β)
      (fromPath (Path.Homotopic.Quotient.mk (q.map continuous_snd))) = Multiplicative.ofAdd e) :
    fromPath (Path.Homotopic.Quotient.mk q) =
      fromPath (Path.Homotopic.Quotient.mk (torusLoop α β d e)) := by
  apply (torusEquiv _ _).injective
  rw [torusEquiv_torusLoop]
  exact Prod.ext h1 h2

end FundamentalGroup

namespace Knot.Tube

section Coordinates

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- Near a point of the core, a parametrization of a tube has a smooth local inverse. -/
theorem exists_localInverse (T : Tube L) (i : Fin n) :
    ∃ g : M → ℝ × ℂ, g (T i (0, 0)) = (0, 0) ∧
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ g (T i (0, 0)) ∧
      (∀ᶠ y in 𝓝 (T i (0, 0)), T i (g y) = y) ∧
        ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℂ), g (T i p) = p := by
  obtain ⟨g, hg0, hg, hfg⟩ := Manifold.exists_contMDiffAt_rightInverse (n := ∞) (by simp)
    ((T.contMDiff_self i) (0, 0)) (T.mfderiv_self_bijective i (0, 0))
  refine ⟨g, hg0, hg, hfg, ?_⟩
  have hTc : ContinuousAt (T i) (0, 0) := (T.continuous i).continuousAt
  have hc : ContinuousAt (fun p => g (T i p)) (0, 0) := hg.continuousAt.comp hTc
  have h1 : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℂ), T i (g (T i p)) = T i p := hTc.eventually hfg
  have h2 : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℂ), |(g (T i p)).1| < Real.pi := by
    have h : ContinuousAt (fun p => |(g (T i p)).1|) (0, 0) :=
      continuous_abs.continuousAt.comp (continuous_fst.continuousAt.comp hc)
    have h0 : |(g (T i (0, 0))).1| < Real.pi := by
      rw [hg0]
      simpa using Real.pi_pos
    exact h.eventually (gt_mem_nhds h0)
  have h3 : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℂ), |p.1| < Real.pi := by
    have h : ContinuousAt (fun p : ℝ × ℂ => |p.1|) (0, 0) := by fun_prop
    exact h.eventually (gt_mem_nhds (by simpa using Real.pi_pos))
  filter_upwards [h1, h2, h3] with p hp1 hp2 hp3
  obtain ⟨-, hw, k, hk⟩ := T.injective (s := (g (T i p)).1) (w := (g (T i p)).2) (t := p.1)
    (w' := p.2) hp1
  have hk0 : k = 0 := by
    by_contra hne
    have h4 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have h5 : |(g (T i p)).1 - p.1| = |(k : ℝ)| * (2 * Real.pi) := by
      rw [hk, abs_mul, abs_of_pos Real.two_pi_pos]
    have h6 : |(g (T i p)).1 - p.1| < 2 * Real.pi := by
      calc |(g (T i p)).1 - p.1| ≤ |(g (T i p)).1| + |p.1| := abs_sub _ _
        _ < 2 * Real.pi := by linarith
    nlinarith [Real.pi_pos]
  rw [hk0] at hk
  refine Prod.ext ?_ hw
  simpa [sub_eq_zero] using hk

/-- A thin enough part of one tube lies in the image of another tube around the same link. -/
theorem exists_pos_forall_mem_range (T T' : Tube L) (i : Fin n) :
    ∃ ρ > 0, ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ ρ → T' i (t, w) ∈ Set.range (T i) := by
  have hU : IsOpen (Set.range (T i)) := (T.isOpenMap i).isOpen_range
  have hcore : ∀ t, T' i (t, 0) ∈ Set.range (T i) := fun t => ⟨(t, 0), by rw [T.core, T'.core]⟩
  by_contra hcon
  push Not at hcon
  have hbad : ∀ ε > 0, ∃ s ∈ Set.Ico (0 : ℝ) (2 * Real.pi), ∃ t ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
      ∃ x y : ℂ, ‖x‖ < ε ∧ ‖y‖ < ε ∧ T' i (s, x) ∉ Set.range (T i) := by
    intro ε hε
    obtain ⟨t, w, hw, hne⟩ := hcon (ε / 2) (by positivity)
    obtain ⟨t', ht', m, rfl⟩ := ThinTube.exists_mem_Ico_add_int_mul t
    refine ⟨t', ht', t', ht', w, w, by linarith, by linarith, ?_⟩
    rw [← T'.apply_add_int_mul i t' m w]
    exact hne
  obtain ⟨s₀, t₀, u, hu, hR⟩ :=
    ThinTube.exists_seq_tendsto (fun p _ => T' i p ∉ Set.range (T i)) hbad
  have h1 : Filter.Tendsto (fun k => T' i (u k).1) Filter.atTop (𝓝 (T' i (s₀, 0))) :=
    (((T'.continuous i).comp continuous_fst).tendsto _).comp hu
  obtain ⟨k, hk⟩ := (h1.eventually (hU.mem_nhds (hcore s₀))).exists
  exact hR k hk

/-- The circle coordinate of a point of the image of the `i`-th parametrization of a tube, as a
point of the unit circle. -/
noncomputable def angleCoord (T : Tube L) (i : Fin n) (v : Set.range (T i)) : Circle :=
  Circle.exp (Classical.choose v.2).1

/-- The circle coordinate of the point `T i (t, w)` is `e^{it}`. -/
theorem angleCoord_rangeMap (T : Tube L) (i : Fin n) (p : ℝ × ℂ) :
    T.angleCoord i (T.rangeMap i p) = Circle.exp p.1 := by
  have h := Classical.choose_spec (T.rangeMap i p).2
  obtain ⟨k, hk⟩ := (T.injective (i := i) (j := i)
    (s := (Classical.choose (T.rangeMap i p).2).1) (t := p.1)
    (w := (Classical.choose (T.rangeMap i p).2).2) (w' := p.2) h).2.2
  exact Circle.exp_eq_exp.2 ⟨k, by linarith⟩

/-- The circle coordinate is continuous on the image of a parametrization of a tube. -/
theorem continuous_angleCoord (T : Tube L) (i : Fin n) : Continuous (T.angleCoord i) := by
  rw [(T.isOpenQuotientMap_rangeMap i).isQuotientMap.continuous_iff]
  have h : T.angleCoord i ∘ T.rangeMap i = fun p : ℝ × ℂ => Circle.exp p.1 :=
    funext fun p => T.angleCoord_rangeMap i p
  rw [h]
  exact Circle.exp.continuous.comp continuous_fst

end Coordinates

section Complement

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Link (𝓡 3) M n}

/-- A point of the image of a parametrization of a tube with non-zero prescribed disc coordinate
lies in the complement of the link. -/
theorem setDisc_mem_complement (T : Tube L) (i : Fin n) (v : Set.range (T i))
    {w' : ℂ} (hw : w' ≠ 0) : T.setDisc i (v, w') ∈ L.complement := by
  obtain ⟨p, rfl⟩ := (T.isOpenQuotientMap_rangeMap i).surjective v
  rw [setDisc_rangeMap]
  exact T.mem_complement i _ hw

/-- The `i`-th boundary torus of a tube as a continuous map of the torus `Circle × Circle` into
the complement of the link: `(e^{it}, u) ↦ T i (t, u)`. -/
noncomputable def circleTorus (T : Tube L) (i : Fin n) :
    C(Circle × Circle, L.complement) where
  toFun x := ⟨T i (Complex.arg (x.1 : ℂ), (x.2 : ℂ)), T.mem_complement i _ (Circle.coe_ne_zero x.2)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have h := T.continuous_apply_int_mul_arg i 1
    have h' : Continuous fun x : Circle × Circle => (x.1, (x.2 : ℂ)) := by fun_prop
    have h'' := h.comp h'
    simp only [Int.cast_one, one_mul] at h''
    exact h''

/-- The value of the torus map at `(e^{it}, u)`. -/
theorem coe_circleTorus_exp (T : Tube L) (i : Fin n) (t : ℝ) (u : Circle) :
    (T.circleTorus i (Circle.exp t, u) : M) = T i (t, (u : ℂ)) :=
  T.apply_arg_exp i t u

open FundamentalGroup in
/-- Loops near a boundary torus, read on the torus.  Let `m` and `l` be a meridian and a parallel
of a tube `T`, and let `x = T i (α, ρ₀ e^{iβ})` be a point of the `i`-th solid torus off the core.
There is a path `γ` from `x` to the base point of `m` and `l` such that every loop `c` at `x`
inside the image of `T i` and off the link is carried by `γ` to `l ^ d * m ^ e`, where `d` is the
winding number of the circle coordinate along `c` and `e` that of the direction of the disc
coordinate. -/
theorem exists_path_forall_transport_eq (T : Tube L) (i : Fin n) {b : L.complement}
    (m l : Path b b)
    (hm : ∀ s : I, (m s : M) = T i (0, Complex.exp (2 * Real.pi * s * Complex.I)))
    (hl : ∀ s : I, (l s : M) = T i (2 * Real.pi * s, 1))
    {x : L.complement} (α β ρ₀ : ℝ) (hρ₀ : 0 < ρ₀)
    (hx : (x : M) = T i (α, (ρ₀ : ℂ) * Complex.exp (β * Complex.I))) :
    ∃ γ : Path x b, ∀ (c : Path x x) (hc : ∀ s, (c s : M) ∈ Set.range (T i)) {a u : Circle}
      (qa : Path a a) (qu : Path u u) (d e : ℤ),
      (∀ s, qa s = T.angleCoord i ⟨c s, hc s⟩) →
      (∀ s, ∃ r : ℝ, 0 < r ∧ T.discCoord i ⟨c s, hc s⟩ = r * (qu s : ℂ)) →
      Circle.fundamentalGroupEquiv a (fromPath (Path.Homotopic.Quotient.mk qa)) =
        Multiplicative.ofAdd d →
      Circle.fundamentalGroupEquiv u (fromPath (Path.Homotopic.Quotient.mk qu)) =
        Multiplicative.ofAdd e →
      fundamentalGroupMulEquivOfPath γ (fromPath (Path.Homotopic.Quotient.mk c)) =
        fromPath (Path.Homotopic.Quotient.mk l) ^ d *
          fromPath (Path.Homotopic.Quotient.mk m) ^ e := by
  set Ψ := T.circleTorus i with hΨ
  set y₁ : L.complement := Ψ (Circle.exp α, Circle.exp β) with hy₁
  have hy₁c : (y₁ : M) = T i (α, Complex.exp (β * Complex.I)) := by
    rw [hy₁, hΨ, coe_circleTorus_exp, Circle.coe_exp]
  have hδne : ∀ r : I, (((1 - (r : ℝ)) * ρ₀ + r : ℝ) : ℂ) * Complex.exp (β * Complex.I) ≠ 0 := by
    intro r
    have h1 : 0 < (1 - (r : ℝ)) * ρ₀ + r := by
      have h2 := r.2.2
      rcases eq_or_lt_of_le r.2.1 with h | h
      · rw [← h]
        simpa using hρ₀
      · have : 0 ≤ (1 - (r : ℝ)) * ρ₀ := mul_nonneg (by linarith) hρ₀.le
        linarith
    exact mul_ne_zero (by exact_mod_cast h1.ne') (Complex.exp_ne_zero _)
  let δ₂ : Path x y₁ :=
    { toFun := fun r =>
        ⟨T i (α, (((1 - (r : ℝ)) * ρ₀ + r : ℝ) : ℂ) * Complex.exp (β * Complex.I)),
          T.mem_complement i _ (hδne r)⟩
      continuous_toFun := Continuous.subtype_mk ((T.continuous i).comp (by fun_prop)) _
      source' := by
        apply Subtype.ext
        simp [hx]
      target' := by
        apply Subtype.ext
        simp [hy₁c] }
  have hy : T.torusMap i (α / (2 * Real.pi), β / (2 * Real.pi)) = y₁ := by
    apply Subtype.ext
    rw [hy₁c]
    show T i (2 * Real.pi * (α / (2 * Real.pi)),
      Complex.exp (2 * Real.pi * ((β / (2 * Real.pi) : ℝ) : ℂ) * Complex.I)) = _
    congr 2
    · field_simp
    · push_cast
      field_simp
  have hb : (b : M) = T i (0, 1) := by
    have h := hm 0
    rw [m.source] at h
    simpa using h
  have hy' : T.torusMap i (0, 0) = b := by
    apply Subtype.ext
    rw [hb]
    show T i (2 * Real.pi * (0 : ℝ),
      Complex.exp (2 * Real.pi * ((0 : ℝ) : ℂ) * Complex.I)) = _
    simp
  let δ₃ : Path y₁ b := planePath (T.continuous_torusMap i)
    (planeSegment (α / (2 * Real.pi), β / (2 * Real.pi)) (0, 0)) hy hy'
  refine ⟨δ₂.trans δ₃, ?_⟩
  intro c hc a u qa qu d e hqa hqu hd he
  have hv0 : (⟨c 0, hc 0⟩ : Set.range (T i)) =
      T.rangeMap i (α, (ρ₀ : ℂ) * Complex.exp (β * Complex.I)) := by
    apply Subtype.ext
    show (c 0 : M) = T i _
    rw [c.source, hx]
  obtain rfl : a = Circle.exp α := by
    rw [← qa.source, hqa 0, hv0, angleCoord_rangeMap]
  obtain rfl : u = Circle.exp β := by
    obtain ⟨r, hr, h⟩ := hqu 0
    rw [hv0, discCoord_rangeMap, qu.source] at h
    have hn : ρ₀ = r := by
      have h' := congrArg norm h
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Circle.norm_coe,
        Complex.norm_exp_ofReal_mul_I, mul_one, mul_one, Real.norm_of_nonneg hρ₀.le,
        Real.norm_of_nonneg hr.le] at h'
      exact h'
    apply Circle.ext
    rw [Circle.coe_exp]
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [hn] at h
    exact (mul_left_cancel₀ hr' h).symm
  let v : I → Set.range (T i) := fun s => ⟨c s, hc s⟩
  have hv : Continuous v := Continuous.subtype_mk (continuous_subtype_val.comp c.continuous) _
  have hw : Continuous fun s => T.discCoord i (v s) := (T.continuous_discCoord i).comp hv
  have hw0 : ∀ s, T.discCoord i (v s) ≠ 0 := by
    intro s
    obtain ⟨r, hr, h⟩ := hqu s
    rw [show T.discCoord i (v s) = _ from h]
    exact mul_ne_zero (by exact_mod_cast hr.ne') (Circle.coe_ne_zero _)
  have hsc : ∀ p : I × I, 0 < (1 - (p.1 : ℝ)) + p.1 / ‖T.discCoord i (v p.2)‖ := by
    intro p
    have hn : 0 < ‖T.discCoord i (v p.2)‖ := norm_pos_iff.2 (hw0 p.2)
    have h0 : 0 ≤ (p.1 : ℝ) / ‖T.discCoord i (v p.2)‖ := div_nonneg p.1.2.1 hn.le
    rcases eq_or_lt_of_le p.1.2.2 with h | h
    · rw [h]
      have : 0 < (1 : ℝ) / ‖T.discCoord i (v p.2)‖ := by positivity
      linarith
    · linarith
  let K : C(I × I, L.complement) :=
    ⟨fun p => ⟨T.setDisc i (v p.2,
        (((1 - (p.1 : ℝ)) + p.1 / ‖T.discCoord i (v p.2)‖ : ℝ) : ℂ) * T.discCoord i (v p.2)),
      T.setDisc_mem_complement i _ (mul_ne_zero (by exact_mod_cast (hsc p).ne') (hw0 p.2))⟩,
     Continuous.subtype_mk ((T.continuous_setDisc i).comp ((hv.comp continuous_snd).prodMk
       ((Complex.continuous_ofReal.comp (Continuous.add (by fun_prop)
         (Continuous.div (by fun_prop) (hw.norm.comp continuous_snd)
           (fun p => norm_ne_zero_iff.2 (hw0 p.2))))).mul (hw.comp continuous_snd)))) _⟩
  have hK : ∀ r, K (r, 0) = K (r, 1) := by
    intro r
    have h01 : v 0 = v 1 := Subtype.ext (by
      show (c 0 : M) = c 1
      rw [c.source, c.target])
    apply Subtype.ext
    show T.setDisc i (v 0, _) = T.setDisc i (v 1, _)
    rw [h01]
  let γ₁ : Path y₁ y₁ := (qa.prod qu).map Ψ.continuous
  have h₀ : ∀ s, c s = K (0, s) := by
    intro s
    apply Subtype.ext
    show (c s : M) = T.setDisc i (v s, (((1 - ((0 : I) : ℝ)) +
      ((0 : I) : ℝ) / ‖T.discCoord i (v s)‖ : ℝ) : ℂ) * T.discCoord i (v s))
    have h1 : (((1 - ((0 : I) : ℝ)) + ((0 : I) : ℝ) / ‖T.discCoord i (v s)‖ : ℝ) : ℂ) = 1 := by
      simp
    rw [h1, one_mul, setDisc_discCoord]
  have h₁ : ∀ s, γ₁ s = K (1, s) := by
    intro s
    apply Subtype.ext
    obtain ⟨p, hp⟩ := (T.isOpenQuotientMap_rangeMap i).surjective (v s)
    obtain ⟨r, hr, h⟩ := hqu s
    have ha : qa s = Circle.exp p.1 := by
      rw [hqa s, show (⟨c s, hc s⟩ : Set.range (T i)) = v s from rfl, ← hp, angleCoord_rangeMap]
    have hd' : T.discCoord i (v s) = r * (qu s : ℂ) := h
    have hnorm : ‖T.discCoord i (v s)‖ = r := by
      rw [hd', norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr.le]
    show (Ψ (qa s, qu s) : M) = T.setDisc i (v s, (((1 - ((1 : I) : ℝ)) +
      ((1 : I) : ℝ) / ‖T.discCoord i (v s)‖ : ℝ) : ℂ) * T.discCoord i (v s))
    rw [hnorm, hd', ← hp, setDisc_rangeMap, ha, hΨ, coe_circleTorus_exp]
    congr 2
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    simp only [Set.Icc.coe_one]
    push_cast
    field_simp
    ring
  have hδ : ∀ r, δ₂ r = K (r, 0) := by
    intro r
    apply Subtype.ext
    show T i (α, (((1 - (r : ℝ)) * ρ₀ + r : ℝ) : ℂ) * Complex.exp (β * Complex.I)) =
      T.setDisc i (v 0, (((1 - (r : ℝ)) + (r : ℝ) / ‖T.discCoord i (v 0)‖ : ℝ) : ℂ) *
        T.discCoord i (v 0))
    have hv0' : v 0 = T.rangeMap i (α, (ρ₀ : ℂ) * Complex.exp (β * Complex.I)) := hv0
    have hn : ‖(ρ₀ : ℂ) * Complex.exp (β * Complex.I)‖ = ρ₀ := by
      rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
        Real.norm_of_nonneg hρ₀.le]
    rw [hv0', discCoord_rangeMap, setDisc_rangeMap, hn]
    congr 2
    have hρ' : (ρ₀ : ℂ) ≠ 0 := by exact_mod_cast hρ₀.ne'
    push_cast
    field_simp
  have e1 := transport_of_freeHomotopy K hK c γ₁ δ₂ h₀ h₁ hδ
  have e2 : fromPath (Path.Homotopic.Quotient.mk γ₁) =
      fromPath (Path.Homotopic.Quotient.mk ((torusLoop α β d e).map Ψ.continuous)) := by
    have h := torus_eq_torusLoop_of_winding α β d e (qa.prod qu) (by
      have h1 : (qa.prod qu).map continuous_fst = qa := by
        ext s
        rfl
      rw [h1]
      exact hd) (by
      have h1 : (qa.prod qu).map continuous_snd = qu := by
        ext s
        rfl
      rw [h1]
      exact he)
    exact congrArg (FundamentalGroup.map Ψ _) h
  have e3 : (torusLoop α β d e).map Ψ.continuous =
      gridLoop (T.continuous_torusMap i) (T.torusMap_add_one_left i)
        (T.torusMap_add_one_right i) hy d e := by
    ext s
    rw [gridLoop_apply]
    show (Ψ (torusLoop α β d e s) : M) =
      T i (2 * Real.pi * (α / (2 * Real.pi) + s * d),
        Complex.exp (2 * Real.pi * ((β / (2 * Real.pi) + s * e : ℝ) : ℂ) * Complex.I))
    rw [torusLoop_apply, hΨ, coe_circleTorus_exp, Circle.coe_exp]
    congr 2
    · field_simp
    · push_cast
      field_simp
  have e4 := gridLoop_transport (T.continuous_torusMap i) (T.torusMap_add_one_left i)
    (T.torusMap_add_one_right i) hy hy' d e
  have e5 := gridLoop_eq_zpow_mul_zpow (T.continuous_torusMap i) (T.torusMap_add_one_left i)
    (T.torusMap_add_one_right i) hy' d e
  have el : l = gridLoop (T.continuous_torusMap i) (T.torusMap_add_one_left i)
      (T.torusMap_add_one_right i) hy' 1 0 :=
    T.eq_gridLoop_torusMap i 0 1 l (fun s => by rw [hl s]; simp) hy'
  have em : m = gridLoop (T.continuous_torusMap i) (T.torusMap_add_one_left i)
      (T.torusMap_add_one_right i) hy' 0 1 :=
    T.eq_gridLoop_torusMap i 1 0 m (fun s => by rw [hm s]; simp) hy'
  rw [fundamentalGroupMulEquivOfPath_trans, e1, e2, e3, el, em]
  exact e4.trans e5

end Complement

section Orientation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Link (𝓡 3) M n}

/-- The disc coordinate of one tube read along a meridian disc of another tube with the same
orientation: near the centre it is a map of the plane that is differentiable at the centre, with
a derivative of positive determinant. -/
theorem exists_hasFDerivAt_transition (T T' : Tube L) {o : Manifold.Orientation (𝓡 3) M}
    (hT : T.PreservesOrientation o) (hT' : T'.PreservesOrientation o) (i : Fin n) :
    ∃ (φ : ℂ → ℂ) (A : ℂ →L[ℝ] ℂ), HasFDerivAt φ A 0 ∧
      0 < (A 1).re * (A Complex.I).im - (A 1).im * (A Complex.I).re ∧
      ∀ᶠ w in 𝓝 (0 : ℂ), ∃ t : ℝ, T' i (0, w) = T i (t, φ w) := by
  obtain ⟨g, hg0, hg, hfg, hgf⟩ := T.exists_localInverse i
  have h00 : T' i (0, 0) = T i (0, 0) := by rw [T'.core, T.core]
  set Φ : ℝ × ℂ → ℝ × ℂ := g ∘ T' i with hΦ
  have hΦs : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ Φ (0, 0) :=
    hg.comp_of_eq ((T'.contMDiff_self i) (0, 0)) h00
  have hΦd : DifferentiableAt ℝ Φ (0, 0) :=
    (contMDiffAt_iff_contDiffAt.1 hΦs).differentiableAt (by simp)
  set D : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ) := fderiv ℝ Φ (0, 0) with hD
  have hΦD : HasFDerivAt Φ D (0, 0) := hΦd.hasFDerivAt
  have hD1 : D (1, 0) = (1, 0) := by
    have hc : HasDerivAt (fun t : ℝ => ((t, 0) : ℝ × ℂ)) (1, 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℂ))
    have h1 : HasDerivAt (fun t : ℝ => Φ (t, 0)) (D (1, 0)) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) hΦD hc
    have h2 : (fun t : ℝ => ((t, 0) : ℝ × ℂ)) =ᶠ[𝓝 0] fun t : ℝ => Φ (t, 0) := by
      have hcont : ContinuousAt (fun t : ℝ => ((t, 0) : ℝ × ℂ)) 0 := by fun_prop
      have h3 := hcont.eventually hgf
      filter_upwards [h3] with t ht
      show (t, 0) = g (T' i (t, 0))
      rw [T'.core, ← T.core i t]
      exact ht.symm
    exact (h1.congr_of_eventuallyEq h2).unique hc
  have hdet : 0 < LinearMap.det (D : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ)) := by
    have hTd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (0, 0) :=
      ((T.contMDiff_self i) (0, 0)).mdifferentiableAt (by simp)
    have hT'd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T' i) (0, 0) :=
      ((T'.contMDiff_self i) (0, 0)).mdifferentiableAt (by simp)
    have hgd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) g (T i (0, 0)) :=
      hg.mdifferentiableAt (by simp)
    have hid : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).PreservesAt
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
        (g ∘ T i) (0, 0) := by
      refine (Manifold.Orientation.preservesAt_id _ _).congr_of_eventuallyEq ?_
      filter_upwards [hgf] with p hp
      exact hp.symm
    have hgP := (hT i (0, 0)).of_comp_right hid hgd hTd
    rw [← h00] at hgP hgd
    have hΦP := hgP.comp (hT' i (0, 0)) hgd hT'd
    have key := (Manifold.exists_linearEquiv_mfderiv_map_eq_iff Φ (0, 0)
      Manifold3.stdOrientationRealComplex Manifold3.stdOrientationRealComplex).1 hΦP
    rcases key with ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · exact absurd h (Module.Ray.ne_neg_self _)
  set A : ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.snd ℝ ℝ ℂ).comp (D.comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) with hA
  have hA1 : ∀ w, A w = (D (0, w)).2 := fun w => rfl
  refine ⟨fun w => (Φ (0, w)).2, A, ?_, ?_, ?_⟩
  · have h1 : HasFDerivAt (fun w : ℂ => ((0, w) : ℝ × ℂ)) (ContinuousLinearMap.inr ℝ ℝ ℂ) 0 :=
      (ContinuousLinearMap.inr ℝ ℝ ℂ).hasFDerivAt
    have h2 : HasFDerivAt (fun w : ℂ => Φ (0, w)) (D.comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) 0 :=
      HasFDerivAt.comp (0 : ℂ) hΦD h1
    exact h2.snd
  · rw [Manifold3.det_eq_det_matrix, Matrix.det_fin_three] at hdet
    simp only [Matrix.of_apply, Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
      Manifold3.realComplexBasis_two, Manifold3.realComplexBasis_repr_zero,
      Manifold3.realComplexBasis_repr_one, Manifold3.realComplexBasis_repr_two,
      ContinuousLinearMap.coe_coe, hD1] at hdet
    rw [hA1, hA1]
    simp only [Complex.zero_re, Complex.zero_im] at hdet
    linarith
  · have hcont : ContinuousAt (fun w : ℂ => T' i (0, w)) 0 :=
      ((T'.continuous i).comp (by fun_prop)).continuousAt
    have h3 : ∀ᶠ y in 𝓝 (T' i (0, 0)), T i (g y) = y := by
      rw [h00]
      exact hfg
    have h4 := hcont.eventually h3
    filter_upwards [h4] with w hw
    exact ⟨(Φ (0, w)).1, hw.symm⟩

variable [T2Space M]

open FundamentalGroup in
/-- **Change of tube.**  Let `T` and `T'` be two tubes around a link in an oriented 3-manifold,
both preserving orientation, and let `m`, `l` and `m'`, `l'` be meridians and parallels of the
`i`-th component with respect to `T` and to `T'`: loops of the link complement with
`m s = T i (0, e^{2πis})` and `l s = T i (2πs, 1)`, and likewise for `T'`.  Then one path of the
complement, from the base point of `T'` to that of `T`, carries the class of `m'` to the class of
`m` and the class of `l'` to the class of `l` times a power of the class of `m`. -/
theorem exists_path_meridian_parallel (T T' : Tube L) {o : Manifold.Orientation (𝓡 3) M}
    (hT : T.PreservesOrientation o) (hT' : T'.PreservesOrientation o) (i : Fin n)
    {b b' : L.complement} (m l : Path b b) (m' l' : Path b' b')
    (hm : ∀ s : I, (m s : M) = T i (0, Complex.exp (2 * Real.pi * s * Complex.I)))
    (hl : ∀ s : I, (l s : M) = T i (2 * Real.pi * s, 1))
    (hm' : ∀ s : I, (m' s : M) = T' i (0, Complex.exp (2 * Real.pi * s * Complex.I)))
    (hl' : ∀ s : I, (l' s : M) = T' i (2 * Real.pi * s, 1)) :
    ∃ (k : ℤ) (γ : Path b' b),
      fundamentalGroupMulEquivOfPath γ (fromPath (Path.Homotopic.Quotient.mk m')) =
        fromPath (Path.Homotopic.Quotient.mk m) ∧
      fundamentalGroupMulEquivOfPath γ (fromPath (Path.Homotopic.Quotient.mk l')) =
        fromPath (Path.Homotopic.Quotient.mk l) *
          fromPath (Path.Homotopic.Quotient.mk m) ^ k := by
  obtain ⟨ρ, hρ, hmem⟩ := T.exists_pos_forall_mem_range T' i
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  -- the thin part of `T'` in the coordinates of `T`
  have hJmem : ∀ p : ℝ × ℂ, T' i (p.1, (ρ : ℂ) * CircleLog.retract p.2) ∈ Set.range (T i) := by
    intro p
    apply hmem
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    have h1 := mem_closedBall_zero_iff.1 (CircleLog.retract_mem p.2)
    nlinarith
  let J : ℝ × ℂ → Set.range (T i) :=
    fun p => ⟨T' i (p.1, (ρ : ℂ) * CircleLog.retract p.2), hJmem p⟩
  have hJ : Continuous J := Continuous.subtype_mk ((T'.continuous i).comp
    (continuous_fst.prodMk (continuous_const.mul
      (CircleLog.continuous_retract.comp continuous_snd)))) _
  have hJ0 : ∀ t, J (t, 0) = T.rangeMap i (t, 0) := by
    intro t
    apply Subtype.ext
    show T' i (t, (ρ : ℂ) * CircleLog.retract 0) = T i (t, 0)
    rw [CircleLog.retract_of_mem (by simp), mul_zero, T'.core, T.core]
  have hJu : ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → (J (t, w) : M) = T' i (t, (ρ : ℂ) * w) := by
    intro t w hw
    show T' i (t, (ρ : ℂ) * CircleLog.retract w) = _
    rw [CircleLog.retract_of_mem (mem_closedBall_zero_iff.2 hw)]
  have hJper : ∀ (t : ℝ) (w : ℂ), J (t + 2 * Real.pi, w) = J (t, w) := by
    intro t w
    apply Subtype.ext
    exact T'.periodic i t _
  let zJ : ℝ × ℂ → ℂ := fun p => T.discCoord i (J p)
  have hzJ : Continuous zJ := (T.continuous_discCoord i).comp hJ
  have hzJ0 : ∀ (t : ℝ) (w : ℂ), w ≠ 0 → zJ (t, w) ≠ 0 := by
    intro t w hw
    refine T.discCoord_ne_zero i _ ?_
    refine T'.apply_mem_compl_range i t (mul_ne_zero hρc ?_)
    rw [CircleLog.retract]
    exact smul_ne_zero (inv_ne_zero (lt_of_lt_of_le one_pos (le_max_left _ _)).ne') hw
  let aJ : ℝ × ℂ → Circle := fun p => T.angleCoord i (J p)
  have haJ : Continuous aJ := (T.continuous_angleCoord i).comp hJ
  -- the base point on the thin torus
  let x₁ : L.complement := ⟨T' i (0, (ρ : ℂ)), T'.mem_complement i 0 hρc⟩
  obtain ⟨⟨t₀, w₀⟩, h₀⟩ := (J (0, 1)).2
  have hJ1 : J (0, 1) = T.rangeMap i (t₀, w₀) := Subtype.ext h₀.symm
  have hw₀ : w₀ ≠ 0 := by
    have h := hzJ0 0 1 one_ne_zero
    rwa [show zJ (0, 1) = T.discCoord i (J (0, 1)) from rfl, hJ1, discCoord_rangeMap] at h
  have hx₁ : (x₁ : M) = T i (t₀, ((‖w₀‖ : ℝ) : ℂ) * Complex.exp (Complex.arg w₀ * Complex.I)) := by
    rw [Complex.norm_mul_exp_arg_mul_I, h₀, hJu 0 1 (by simp), mul_one]
  obtain ⟨γ₂, hγ₂⟩ := T.exists_path_forall_transport_eq i m l hm hl t₀ (Complex.arg w₀) ‖w₀‖
    (norm_pos_iff.2 hw₀) hx₁
  -- shrinking the torus of `T'`
  have hb' : (b' : M) = T' i (0, 1) := by
    have h := hm' 0
    rw [m'.source] at h
    simpa using h
  have hsc : ∀ r : I, 0 < (1 - (r : ℝ)) + r * ρ := by
    intro r
    have h1 := r.2.1
    have h2 := r.2.2
    rcases eq_or_lt_of_le h2 with h | h
    · rw [h]
      linarith
    · have : 0 ≤ (r : ℝ) * ρ := mul_nonneg h1 hρ.le
      linarith
  have hscc : ∀ r : I, (((1 - (r : ℝ)) + r * ρ : ℝ) : ℂ) ≠ 0 := fun r => by
    exact_mod_cast (hsc r).ne'
  let δ₁ : Path b' x₁ :=
    { toFun := fun r => ⟨T' i (0, (((1 - (r : ℝ)) + r * ρ : ℝ) : ℂ)),
        T'.mem_complement i 0 (hscc r)⟩
      continuous_toFun := Continuous.subtype_mk ((T'.continuous i).comp (by fun_prop)) _
      source' := by
        apply Subtype.ext
        simp [hb']
      target' := by
        apply Subtype.ext
        simp [x₁] }
  let mρ : Path x₁ x₁ :=
    { toFun := fun s => ⟨T' i (0, (ρ : ℂ) * Complex.exp (2 * Real.pi * s * Complex.I)),
        T'.mem_complement i 0 (mul_ne_zero hρc (Complex.exp_ne_zero _))⟩
      continuous_toFun := Continuous.subtype_mk ((T'.continuous i).comp (by fun_prop)) _
      source' := by
        apply Subtype.ext
        simp [x₁]
      target' := by
        apply Subtype.ext
        simp [x₁, Complex.exp_two_pi_mul_I] }
  let lρ : Path x₁ x₁ :=
    { toFun := fun s => ⟨T' i (2 * Real.pi * s, (ρ : ℂ)), T'.mem_complement i _ hρc⟩
      continuous_toFun := Continuous.subtype_mk ((T'.continuous i).comp (by fun_prop)) _
      source' := by
        apply Subtype.ext
        simp [x₁]
      target' := by
        apply Subtype.ext
        have h := T'.periodic i 0 (ρ : ℂ)
        simpa [x₁] using h }
  let Km : C(I × I, L.complement) :=
    ⟨fun p => ⟨T' i (0, (((1 - (p.1 : ℝ)) + p.1 * ρ : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * p.2 * Complex.I)),
      T'.mem_complement i 0 (mul_ne_zero (hscc p.1) (Complex.exp_ne_zero _))⟩,
     Continuous.subtype_mk ((T'.continuous i).comp (by fun_prop)) _⟩
  have em1 : fundamentalGroupMulEquivOfPath δ₁ (fromPath (Path.Homotopic.Quotient.mk m')) =
      fromPath (Path.Homotopic.Quotient.mk mρ) := by
    refine transport_of_freeHomotopy Km ?_ m' mρ δ₁ ?_ ?_ ?_
    · intro r
      apply Subtype.ext
      show T' i (0, _ * Complex.exp (2 * Real.pi * ((0 : I) : ℝ) * Complex.I)) =
        T' i (0, _ * Complex.exp (2 * Real.pi * ((1 : I) : ℝ) * Complex.I))
      simp [Complex.exp_two_pi_mul_I]
    · intro s
      apply Subtype.ext
      show (m' s : M) = T' i (0, (((1 - ((0 : I) : ℝ)) + ((0 : I) : ℝ) * ρ : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * s * Complex.I))
      rw [hm' s]
      simp
    · intro s
      apply Subtype.ext
      show T' i (0, (ρ : ℂ) * Complex.exp (2 * Real.pi * s * Complex.I)) =
        T' i (0, (((1 - ((1 : I) : ℝ)) + ((1 : I) : ℝ) * ρ : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * s * Complex.I))
      simp
    · intro r
      apply Subtype.ext
      show T' i (0, (((1 - (r : ℝ)) + r * ρ : ℝ) : ℂ)) =
        T' i (0, (((1 - (r : ℝ)) + r * ρ : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * ((0 : I) : ℝ) * Complex.I))
      simp
  let Kl : C(I × I, L.complement) :=
    ⟨fun p => ⟨T' i (2 * Real.pi * p.2, (((1 - (p.1 : ℝ)) + p.1 * ρ : ℝ) : ℂ)),
      T'.mem_complement i _ (hscc p.1)⟩,
     Continuous.subtype_mk ((T'.continuous i).comp (by fun_prop)) _⟩
  have el1 : fundamentalGroupMulEquivOfPath δ₁ (fromPath (Path.Homotopic.Quotient.mk l')) =
      fromPath (Path.Homotopic.Quotient.mk lρ) := by
    refine transport_of_freeHomotopy Kl ?_ l' lρ δ₁ ?_ ?_ ?_
    · intro r
      apply Subtype.ext
      show T' i (2 * Real.pi * ((0 : I) : ℝ), _) = T' i (2 * Real.pi * ((1 : I) : ℝ), _)
      have h := T'.periodic i 0 (((1 - (r : ℝ)) + r * ρ : ℝ) : ℂ)
      simpa using h.symm
    · intro s
      apply Subtype.ext
      show (l' s : M) = T' i (2 * Real.pi * s, (((1 - ((0 : I) : ℝ)) + ((0 : I) : ℝ) * ρ : ℝ) : ℂ))
      rw [hl' s]
      simp
    · intro s
      apply Subtype.ext
      show T' i (2 * Real.pi * s, (ρ : ℂ)) =
        T' i (2 * Real.pi * s, (((1 - ((1 : I) : ℝ)) + ((1 : I) : ℝ) * ρ : ℝ) : ℂ))
      simp
    · intro r
      apply Subtype.ext
      show T' i (0, (((1 - (r : ℝ)) + r * ρ : ℝ) : ℂ)) =
        T' i (2 * Real.pi * ((0 : I) : ℝ), (((1 - (r : ℝ)) + r * ρ : ℝ) : ℂ))
      simp
  -- the two loops on the thin torus lie in the image of `T`
  have hexpn : ∀ s : I, ‖Complex.exp (2 * Real.pi * s * Complex.I)‖ = 1 := by
    intro s
    rw [show (2 * (Real.pi : ℂ) * (s : ℝ) * Complex.I) = ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I by
      push_cast
      ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hcm : ∀ s, (mρ s : M) ∈ Set.range (T i) := fun s => hmem 0 _ (by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le, hexpn, mul_one])
  have hcl : ∀ s, (lρ s : M) ∈ Set.range (T i) := fun s => hmem _ _ (by
    rw [Complex.norm_real, Real.norm_of_nonneg hρ.le])
  have hvm : ∀ s : I, (⟨mρ s, hcm s⟩ : Set.range (T i)) =
      J (0, Complex.exp (2 * Real.pi * s * Complex.I)) := fun s =>
    Subtype.ext (hJu 0 _ (hexpn s).le).symm
  have hvl : ∀ s : I, (⟨lρ s, hcl s⟩ : Set.range (T i)) = J (2 * Real.pi * s, 1) := fun s =>
    Subtype.ext (by
      rw [hJu _ 1 (by simp), mul_one]
      rfl)
  -- the four coordinate loops
  have hexp0 : Complex.exp (2 * Real.pi * ((0 : I) : ℝ) * Complex.I) = 1 := by simp
  have hexp1 : Complex.exp (2 * Real.pi * ((1 : I) : ℝ) * Complex.I) = 1 := by
    simp [Complex.exp_two_pi_mul_I]
  let qam : Path (aJ (0, Complex.exp (2 * Real.pi * ((0 : I) : ℝ) * Complex.I)))
      (aJ (0, Complex.exp (2 * Real.pi * ((0 : I) : ℝ) * Complex.I))) :=
    { toFun := fun s => aJ (0, Complex.exp (2 * Real.pi * s * Complex.I))
      continuous_toFun := haJ.comp (by fun_prop)
      source' := rfl
      target' := by rw [hexp1, hexp0] }
  let qal : Path (aJ (2 * Real.pi * ((0 : I) : ℝ), 1)) (aJ (2 * Real.pi * ((0 : I) : ℝ), 1)) :=
    { toFun := fun s => aJ (2 * Real.pi * s, 1)
      continuous_toFun := haJ.comp (by fun_prop)
      source' := rfl
      target' := by
        show T.angleCoord i (J (2 * Real.pi * ((1 : I) : ℝ), 1)) =
          T.angleCoord i (J (2 * Real.pi * ((0 : I) : ℝ), 1))
        have h := hJper 0 1
        simp only [Set.Icc.coe_one, Set.Icc.coe_zero, mul_one, mul_zero]
        rw [← h, zero_add] }
  have hzm0 : ∀ s : I, zJ (0, Complex.exp (2 * Real.pi * s * Complex.I)) ≠ 0 := fun s =>
    hzJ0 0 _ (Complex.exp_ne_zero _)
  have hzl0 : ∀ s : I, zJ (2 * Real.pi * s, 1) ≠ 0 := fun s => hzJ0 _ 1 one_ne_zero
  let qum := Circle.unitVectorLoop (fun s : I => zJ (0, Complex.exp (2 * Real.pi * s * Complex.I)))
    (hzJ.comp (by fun_prop)) hzm0 (by rw [hexp1, hexp0])
  let qul := Circle.unitVectorLoop (fun s : I => zJ (2 * Real.pi * s, 1))
    (hzJ.comp (by fun_prop)) hzl0 (by
      show T.discCoord i (J (2 * Real.pi * ((0 : I) : ℝ), 1)) =
        T.discCoord i (J (2 * Real.pi * ((1 : I) : ℝ), 1))
      have h := hJper 0 1
      simp only [Set.Icc.coe_one, Set.Icc.coe_zero, mul_one, mul_zero]
      rw [← h, zero_add])
  -- the circle coordinate does not wind along the thin meridian
  have W1 : Circle.fundamentalGroupEquiv _ (fromPath (Path.Homotopic.Quotient.mk qam)) =
      Multiplicative.ofAdd 0 := by
    let K : C(I × I, Circle) :=
      ⟨fun p => aJ (0, ((p.1 : ℝ) : ℂ) * Complex.exp (2 * Real.pi * p.2 * Complex.I)),
        haJ.comp (by fun_prop)⟩
    have h := Circle.fundamentalGroupEquiv_eq_of_freeHomotopy K (fun r => by
      show aJ (0, _ * Complex.exp (2 * Real.pi * ((0 : I) : ℝ) * Complex.I)) =
        aJ (0, _ * Complex.exp (2 * Real.pi * ((1 : I) : ℝ) * Complex.I))
      rw [hexp1, hexp0]) (Path.refl (aJ (0, 0))) qam (fun s => by
      show aJ (0, 0) = aJ (0, (((0 : I) : ℝ) : ℂ) * Complex.exp (2 * Real.pi * s * Complex.I))
      simp) (fun s => by
      show aJ (0, Complex.exp (2 * Real.pi * s * Complex.I)) =
        aJ (0, (((1 : I) : ℝ) : ℂ) * Complex.exp (2 * Real.pi * s * Complex.I))
      simp)
    rw [← h]
    exact map_one _
  -- the circle coordinate winds once along the thin parallel
  have W3 : Circle.fundamentalGroupEquiv _ (fromPath (Path.Homotopic.Quotient.mk qal)) =
      Multiplicative.ofAdd 1 := by
    let K : C(I × I, Circle) :=
      ⟨fun p => aJ (2 * Real.pi * p.2, ((p.1 : ℝ) : ℂ)), haJ.comp (by fun_prop)⟩
    have h := Circle.fundamentalGroupEquiv_eq_of_freeHomotopy K (fun r => by
      show T.angleCoord i (J (2 * Real.pi * ((0 : I) : ℝ), _)) =
        T.angleCoord i (J (2 * Real.pi * ((1 : I) : ℝ), _))
      have h := hJper 0 ((r : ℝ) : ℂ)
      simp only [Set.Icc.coe_one, Set.Icc.coe_zero, mul_one, mul_zero]
      rw [← h, zero_add]) (Circle.loop 0 1) qal (fun s => by
      show Circle.exp (0 + ((1 : ℤ) : ℝ) * s * (2 * Real.pi)) =
        T.angleCoord i (J (2 * Real.pi * s, (((0 : I) : ℝ) : ℂ)))
      rw [Set.Icc.coe_zero, Complex.ofReal_zero, hJ0, angleCoord_rangeMap]
      congr 1
      push_cast
      ring) (fun s => by
      show aJ (2 * Real.pi * s, 1) = aJ (2 * Real.pi * s, (((1 : I) : ℝ) : ℂ))
      simp)
    rw [← h]
    exact Circle.fundamentalGroupEquiv_loop 0 1
  -- the disc coordinate winds once along the thin meridian
  have W2 : Circle.fundamentalGroupEquiv _ (fromPath (Path.Homotopic.Quotient.mk qum)) =
      Multiplicative.ofAdd 1 := by
    obtain ⟨φ, A, hφ, hAdet, hev⟩ := T.exists_hasFDerivAt_transition T' hT hT' i
    let S : ℂ →L[ℝ] ℂ := ρ • ContinuousLinearMap.id ℝ ℂ
    have hS : ∀ w, S w = (ρ : ℂ) * w := fun w => by
      show ρ • w = _
      rw [Complex.real_smul]
    have h2 : HasFDerivAt (fun w => φ (S w)) (A.comp S) 0 :=
      HasFDerivAt.comp (0 : ℂ) (by rw [map_zero]; exact hφ) S.hasFDerivAt
    have h3 : (fun w => zJ (0, w)) =ᶠ[𝓝 0] fun w => φ (S w) := by
      have hS0 : Filter.Tendsto S (𝓝 0) (𝓝 0) := by
        have h := S.continuous.tendsto 0
        rwa [map_zero] at h
      have h4 := hS0.eventually hev
      have h5 : ∀ᶠ w in 𝓝 (0 : ℂ), ‖w‖ ≤ 1 := by
        filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) one_pos] with w hw
        simpa using hw
      filter_upwards [h4, h5] with w ⟨t, ht⟩ hw
      have hJw : J (0, w) = T.rangeMap i (t, φ (S w)) := by
        apply Subtype.ext
        rw [hJu 0 w hw, ← hS]
        exact ht
      show T.discCoord i (J (0, w)) = _
      rw [hJw, discCoord_rangeMap]
    have hh : HasFDerivAt (fun w => zJ (0, w)) (A.comp S) 0 := h2.congr_of_eventuallyEq h3
    have hdet : 0 < ((A.comp S) 1).re * ((A.comp S) Complex.I).im -
        ((A.comp S) 1).im * ((A.comp S) Complex.I).re := by
      have e1 : ∀ w, (A.comp S) w = (ρ : ℂ) * A w := by
        intro w
        show A (ρ • w) = _
        rw [map_smul, Complex.real_smul]
      rw [e1, e1, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.re_ofReal_mul,
        Complex.im_ofReal_mul]
      have e2 : ρ * (A 1).re * (ρ * (A Complex.I).im) - ρ * (A 1).im * (ρ * (A Complex.I).re) =
          ρ ^ 2 * ((A 1).re * (A Complex.I).im - (A 1).im * (A Complex.I).re) := by ring
      rw [e2]
      positivity
    refine Circle.winding_of_hasFDerivAt_pos (h := fun w => zJ (0, w)) (hzJ.comp (by fun_prop))
      ?_ (fun w hw _ => hzJ0 0 w hw) hh hdet qum ?_
    · show T.discCoord i (J (0, 0)) = 0
      rw [hJ0, discCoord_rangeMap]
    · intro s
      exact ⟨_, norm_pos_iff.2 (hzm0 s), Circle.norm_mul_unitVector _ (hzm0 s)⟩
  set k : ℤ := Multiplicative.toAdd (Circle.fundamentalGroupEquiv _
    (fromPath (Path.Homotopic.Quotient.mk qul))) with hk
  have W4 : Circle.fundamentalGroupEquiv _ (fromPath (Path.Homotopic.Quotient.mk qul)) =
      Multiplicative.ofAdd k := (ofAdd_toAdd _).symm
  have em2 := hγ₂ mρ hcm qam qum 0 1 (fun s => by rw [hvm s]; rfl)
    (fun s => ⟨_, norm_pos_iff.2 (hzm0 s), by
      rw [hvm s]
      exact Circle.norm_mul_unitVector _ (hzm0 s)⟩) W1 W2
  have el2 := hγ₂ lρ hcl qal qul 1 k (fun s => by rw [hvl s]; rfl)
    (fun s => ⟨_, norm_pos_iff.2 (hzl0 s), by
      rw [hvl s]
      exact Circle.norm_mul_unitVector _ (hzl0 s)⟩) W3 W4
  refine ⟨k, δ₁.trans γ₂, ?_, ?_⟩
  · rw [fundamentalGroupMulEquivOfPath_trans, em1, em2, zpow_zero, one_mul, zpow_one]
  · rw [fundamentalGroupMulEquivOfPath_trans, el1, el2, zpow_one]

open FundamentalGroup in
/-- **Change of tube, with framings.**  Let `T` and `T'` be two tubes around a link in an
oriented 3-manifold, both preserving orientation, with framing numbers `a` and `a'` on the `i`-th
component, and suppose that the meridian of `T` has infinite order in the first homology of the
complement of that component.  Then one path of the link complement carries a meridian of `T'`
to a meridian of `T` and a parallel of `T'` to a parallel of `T` times the `(a' - a)`-th power of
the meridian. -/
theorem exists_path_meridian_parallel_of_hasFraming (T T' : Tube L)
    {o : Manifold.Orientation (𝓡 3) M} (hT : T.PreservesOrientation o)
    (hT' : T'.PreservesOrientation o) (i : Fin n)
    (hinj : Function.Injective fun k : ℤ => T.meridianHomology i ^ k) {a a' : ℤ}
    (ha : T.HasFraming i a) (ha' : T'.HasFraming i a')
    {b b' : L.complement} (m l : Path b b) (m' l' : Path b' b')
    (hm : ∀ s : I, (m s : M) = T i (0, Complex.exp (2 * Real.pi * s * Complex.I)))
    (hl : ∀ s : I, (l s : M) = T i (2 * Real.pi * s, 1))
    (hm' : ∀ s : I, (m' s : M) = T' i (0, Complex.exp (2 * Real.pi * s * Complex.I)))
    (hl' : ∀ s : I, (l' s : M) = T' i (2 * Real.pi * s, 1)) :
    ∃ γ : Path b' b,
      fundamentalGroupMulEquivOfPath γ (fromPath (Path.Homotopic.Quotient.mk m')) =
        fromPath (Path.Homotopic.Quotient.mk m) ∧
      fundamentalGroupMulEquivOfPath γ (fromPath (Path.Homotopic.Quotient.mk l')) =
        fromPath (Path.Homotopic.Quotient.mk l) *
          fromPath (Path.Homotopic.Quotient.mk m) ^ (a' - a) := by
  obtain ⟨k, γ, h1, h2⟩ := T.exists_path_meridian_parallel T' hT hT' i m l m' l' hm hl hm' hl'
  suffices hk : k = a' - a by
    rw [hk] at h2
    exact ⟨γ, h1, h2⟩
  obtain rfl : b = ⟨T i (0, 1), T.mem_complement i 0 one_ne_zero⟩ := Subtype.ext (by
    have h := hm 0
    rw [m.source] at h
    simpa using h)
  obtain rfl : b' = ⟨T' i (0, 1), T'.mem_complement i 0 one_ne_zero⟩ := Subtype.ext (by
    have h := hm' 0
    rw [m'.source] at h
    simpa using h)
  let ι : C(L.complement, ↥(Set.range (L i))ᶜ) :=
    ⟨fun x => ⟨x, fun ⟨t, ht⟩ => (L.mem_complement x).1 x.2 i t ht⟩,
      Continuous.subtype_mk continuous_subtype_val _⟩
  have em : m.map ι.continuous = T.meridianLoop i := by
    ext s
    exact hm s
  have el : l.map ι.continuous = T.parallelLoop i := by
    ext s
    exact hl s
  have em' : m'.map ι.continuous = T'.meridianLoop i := by
    ext s
    exact hm' s
  have el' : l'.map ι.continuous = T'.parallelLoop i := by
    ext s
    exact hl' s
  let θ : FundamentalGroup ↥(Set.range (L i))ᶜ (T'.framingBase i) ≃*
      FundamentalGroup ↥(Set.range (L i))ᶜ (T.framingBase i) :=
    fundamentalGroupMulEquivOfPath (γ.map ι.continuous)
  have g1 : θ (fromPath (Path.Homotopic.Quotient.mk (T'.meridianLoop i))) =
      fromPath (Path.Homotopic.Quotient.mk (T.meridianLoop i)) := by
    have h := congrArg (FundamentalGroup.map ι _) h1
    rw [map_fundamentalGroupMulEquivOfPath] at h
    rw [← em, ← em']
    exact h
  have g2 : θ (fromPath (Path.Homotopic.Quotient.mk (T'.parallelLoop i))) =
      fromPath (Path.Homotopic.Quotient.mk (T.parallelLoop i)) *
        fromPath (Path.Homotopic.Quotient.mk (T.meridianLoop i)) ^ k := by
    have h := congrArg (FundamentalGroup.map ι _) h2
    rw [map_fundamentalGroupMulEquivOfPath, map_mul, map_zpow] at h
    rw [← em, ← el, ← el']
    exact h
  have g3 : T.meridianHomology i ^ a' = T.meridianHomology i ^ (a + k) := by
    have e1 : θ.abelianizationCongr (T'.parallelHomology i) =
        T.parallelHomology i * T.meridianHomology i ^ k := by
      unfold parallelHomology meridianHomology
      rw [abelianizationCongr_of, g2, map_mul, map_zpow]
    have e2 : θ.abelianizationCongr (T'.meridianHomology i) = T.meridianHomology i := by
      unfold meridianHomology
      rw [abelianizationCongr_of, g1]
    rw [show T'.parallelHomology i = T'.meridianHomology i ^ a' from ha', map_zpow, e2,
      show T.parallelHomology i = T.meridianHomology i ^ a from ha, ← zpow_add] at e1
    exact e1
  have g4 : a' = a + k := hinj g3
  exact eq_sub_iff_add_eq'.2 g4.symm

end Orientation

section Sphere

open Metric FundamentalGroup

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- **Change of tube in the 3-sphere.**  Let `T` and `T'` be two tubes around a link in the
3-sphere that preserve the same orientation, with framing numbers `a` and `a'` on the `i`-th
component.  Then one path of the link complement carries a meridian of `T'` to a meridian of `T`
and a parallel of `T'` to a parallel of `T` times the `(a' - a)`-th power of the meridian. -/
theorem exists_path_meridian_parallel_sphere (T T' : Tube L)
    {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hT : T.PreservesOrientation o) (hT' : T'.PreservesOrientation o) (i : Fin n) {a a' : ℤ}
    (ha : T.HasFraming i a) (ha' : T'.HasFraming i a')
    {b b' : L.complement} (m l : Path b b) (m' l' : Path b' b')
    (hm : ∀ s : I, (m s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T i (0, Complex.exp (2 * Real.pi * s * Complex.I)))
    (hl : ∀ s : I, (l s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = T i (2 * Real.pi * s, 1))
    (hm' : ∀ s : I, (m' s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T' i (0, Complex.exp (2 * Real.pi * s * Complex.I)))
    (hl' : ∀ s : I, (l' s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T' i (2 * Real.pi * s, 1)) :
    ∃ γ : Path b' b,
      fundamentalGroupMulEquivOfPath γ (fromPath (Path.Homotopic.Quotient.mk m')) =
        fromPath (Path.Homotopic.Quotient.mk m) ∧
      fundamentalGroupMulEquivOfPath γ (fromPath (Path.Homotopic.Quotient.mk l')) =
        fromPath (Path.Homotopic.Quotient.mk l) *
          fromPath (Path.Homotopic.Quotient.mk m) ^ (a' - a) :=
  T.exists_path_meridian_parallel_of_hasFraming T' hT hT' i
    (T.meridianHomology_zpow_injective_sphere i) ha ha' m l m' l' hm hl hm' hl'

/-- **The peripheral pair does not depend on the tube.**  Let `T` and `T'` be two zero-framed
tubes around a link in the 3-sphere that preserve the same orientation.  Then one path of the
link complement carries a meridian of `T'` to a meridian of `T` and a parallel of `T'` to a
parallel of `T`, for each component. -/
theorem exists_path_meridian_parallel_of_isZeroFramed (T T' : Tube L)
    {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hT : T.PreservesOrientation o) (hT' : T'.PreservesOrientation o) (h0 : T.IsZeroFramed)
    (h0' : T'.IsZeroFramed) (i : Fin n)
    {b b' : L.complement} (m l : Path b b) (m' l' : Path b' b')
    (hm : ∀ s : I, (m s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T i (0, Complex.exp (2 * Real.pi * s * Complex.I)))
    (hl : ∀ s : I, (l s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = T i (2 * Real.pi * s, 1))
    (hm' : ∀ s : I, (m' s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T' i (0, Complex.exp (2 * Real.pi * s * Complex.I)))
    (hl' : ∀ s : I, (l' s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T' i (2 * Real.pi * s, 1)) :
    ∃ γ : Path b' b,
      fundamentalGroupMulEquivOfPath γ (fromPath (Path.Homotopic.Quotient.mk m')) =
        fromPath (Path.Homotopic.Quotient.mk m) ∧
      fundamentalGroupMulEquivOfPath γ (fromPath (Path.Homotopic.Quotient.mk l')) =
        fromPath (Path.Homotopic.Quotient.mk l) := by
  obtain ⟨γ, h1, h2⟩ := T.exists_path_meridian_parallel_sphere T' hT hT' i
    (T.isZeroFramed_iff_forall_hasFraming_zero.1 h0 i)
    (T'.isZeroFramed_iff_forall_hasFraming_zero.1 h0' i) m l m' l' hm hl hm' hl'
  rw [sub_zero, zpow_zero, mul_one] at h2
  exact ⟨γ, h1, h2⟩

end Sphere

end Knot.Tube
