/-
A bundle with a flat connection is even on spheres.
-/
import Canon.Lemmas.GaugeAnalysis.Irreducible.SurfaceParity
import Canon.Lemmas.GaugeAnalysis.Irreducible.TransverseBox
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.FlatGauge

/-!
# Flat connections and spheres

Along a map of a simply connected closed surface the frames of a flat marked connection can be
turned to one parallel frame.  The lifts of this frame to the marking are a double cover of the
surface off the curve, which is not trivial near a crossing with the curve.  So the curve crosses
the surface an even number of times.

## Main definitions

* `FurtherProofs.InstantonKnot.LiftedGauge`: a parallel gauge with a frame of the lift.
* `FurtherProofs.InstantonKnot.CrossesAt`: the crossings of a map of a surface with a curve.

## Main results

* `FurtherProofs.InstantonKnot.even_card_of_flat`: the crossings are even in number.
* `FurtherProofs.InstantonKnot.even_ncard_of_flat`: the same for a fibre of a map to the circle.
-/

open scoped Manifold ContDiff Topology Quaternion Real
open Set Filter Metric InstantonWeb GaugeAnalysis GaugeAnalysis.Marking FloerAnalysis
open FarTopology.Excision.ParallelFrame FarTopology.Excision.FrameHolonomy
open InstantonWeb.FlatModel InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A quaternion over a rotation. -/
def quaternionOver (h : End3) : ℍ[ℝ] := Classical.epsilon fun q => LiftsRotation q h

/-- It lies over the rotation. -/
theorem liftsRotation_quaternionOver {h : End3} (hh : IsRotation h) :
    LiftsRotation (quaternionOver h) h :=
  Classical.epsilon_spec (exists_lifts hh)

section Crossings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {A : BifoldAtlas 3 I M (∅ : Set M)} {P : BifoldBundle A} {B : FrameOneForm A} {R w : Set M}
  {L : SpinLift P R}

/-- A parallel gauge with a frame of the lift over its section. -/
structure LiftedGauge (a : Official.Anchor L) (B : FrameOneForm A) where
  /-- The gauge. -/
  flat : FlatGauge B
  /-- The set of the frame. -/
  set : Set M
  /-- The frame. -/
  frame : M → ℍ[ℝ]
  isOpen_set : IsOpen set
  subset_baseSet : set ⊆ flat.baseSet
  subset : set ⊆ R
  isFrame : a.IsFrame flat.toChartSection set frame

namespace LiftedGauge

variable {a : Official.Anchor L} {X : Type*} [TopologicalSpace X] {f : X → M}
  {r : FlatGauge B → X → End3} {j l o : LiftedGauge a B} {x : X}

variable (f r) in
/-- The lift of the common parallel frame to the anchor, up to sign. -/
def value (j : LiftedGauge a B) (x : X) : ℍ[ℝ] :=
  j.frame (f x) * star (j.flat.turn (f x)) * quaternionOver (r j.flat x)

variable (f r) in
/-- The sign between the lifts that two frames give. -/
def sign (j l : LiftedGauge a B) (x : X) : ℝ :=
  (star (j.value f r x) * l.value f r x).re

/-- The value lies over the common parallel frame. -/
theorem liftsRotation_value (hr : IsParallelAlong P f r) (hj : f x ∈ j.set) :
    LiftsRotation (j.value f r x) (P.transition j.flat.index (a.piece (f x)).1
      (j.flat.toFun (f x)) (a.point (f x)) * star (conjTurn (j.flat.turn (f x))) * r j.flat x) :=
  lifts_mul (lifts_mul (j.isFrame.1 _ hj) (lifts_star (liftsRotation_conjTurn
    (FlatGauge.norm_turn (j.subset_baseSet hj)))).1)
    (liftsRotation_quaternionOver (hr.isRotation _ _))

/-- Two values differ by the sign. -/
theorem value_eq (hr : IsParallelAlong P f r) (hj : f x ∈ j.set) (hl : f x ∈ l.set) :
    (sign f r j l x = 1 ∨ sign f r j l x = -1) ∧
      l.value f r x = sign f r j l x • j.value f r x := by
  have h1 := liftsRotation_value hr hj
  have h2 := liftsRotation_value hr hl
  have hjb := j.subset_baseSet hj
  have hlb := l.subset_baseSet hl
  have e1 := j.flat.chart_toFun _ hjb
  have e2 := l.flat.chart_toFun _ hlb
  have e : P.transition l.flat.index (a.piece (f x)).1 (l.flat.toFun (f x)) (a.point (f x)) *
      star (conjTurn (l.flat.turn (f x))) * r l.flat x =
        P.transition j.flat.index (a.piece (f x)).1 (j.flat.toFun (f x)) (a.point (f x)) *
          star (conjTurn (j.flat.turn (f x))) * r j.flat x := by
    rw [← hr.change_mul j.flat l.flat x hjb hlb, FlatGauge.change, ← P.transition_comp j.flat.index
      l.flat.index _ _ (l.flat.toFun (f x)) _ (j.flat.isRegularPoint hjb)
      (l.flat.isRegularPoint hlb) (Official.Anchor.isRegularPoint (j.subset hj))
      (e1.trans e2.symm) (e2.trans (a.chart_point _ (j.subset hj)).symm)]
    simp only [mul_assoc]
    rw [← mul_assoc (star (conjTurn (l.flat.turn (f x)))), (FlatGauge.isRotation_turn hlb).1,
      one_mul]
    rfl
  rw [e] at h2
  have h3 := (unit_mul_star h1.1).2
  rcases FarTopology.Excision.CircleModel.eq_or_neg_of_lifts h2 h1 with e | e
  · have hs : sign f r j l x = 1 := by rw [sign, e, h3, Quaternion.re_one]
    exact ⟨Or.inl hs, by rw [hs, one_smul, e]⟩
  · have hs : sign f r j l x = -1 := by
      rw [sign, e, mul_neg, h3, Quaternion.re_neg, Quaternion.re_one]
    exact ⟨Or.inr hs, by rw [hs, neg_one_smul, e]⟩

/-- The signs compose. -/
theorem sign_mul_sign (hr : IsParallelAlong P f r) (hj : f x ∈ j.set) (hl : f x ∈ l.set)
    (ho : f x ∈ o.set) : sign f r l o x * sign f r j l x = sign f r j o x := by
  have h1 := (value_eq hr hl ho).2
  have h0 : j.value f r x ≠ 0 := fun h => by simpa [h] using (liftsRotation_value hr hj).1
  rw [(value_eq hr hj hl).2, smul_smul, (value_eq hr hj ho).2] at h1
  exact (smul_left_injective ℝ h0 h1).symm

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

/-- The signs are continuous. -/
theorem continuousOn_sign (hf : Continuous f) (hr : IsParallelAlong P f r) :
    ContinuousOn (sign f r j l) {x | f x ∈ j.set ∩ l.set} := by
  have hq : ∀ {k : LiftedGauge a B} {x : X}, f x ∈ k.set →
      ContinuousAt (fun x => quaternionOver (r k.flat x)) x := fun {k x} hx => by
    refine continuousAt_const.congr (f := fun _ => quaternionOver (r k.flat x)) ?_
    filter_upwards [hr.eventually_eq k.flat x (k.subset_baseSet hx)] with y hy
    rw [hy]
  have ht : ∀ {k : LiftedGauge a B} {x : X}, f x ∈ k.set →
      ContinuousAt (fun x => k.flat.turn (f x)) x := fun {k x} hx =>
    ContinuousAt.comp (g := k.flat.turn) (FlatGauge.continuousAt_turn (k.subset_baseSet hx))
      hf.continuousAt
  have hc := (((j.isFrame.mono inter_subset_left).quotient (l.isFrame.mono inter_subset_right)
    (fun m hm => j.subset hm.1) (fun m hm => j.subset_baseSet hm.1)
    fun m hm => l.subset_baseSet hm.2).2.comp (s := {x | f x ∈ j.set ∩ l.set}) hf.continuousOn
      fun x hx => hx)
  intro x hx
  refine Quaternion.continuous_re.continuousAt.comp_continuousWithinAt ?_
  refine ((((hq hx.1).star.mul (ht hx.1)).continuousWithinAt.mul (hc x hx)).mul
    ((ht hx.2).star.mul (hq hx.2)).continuousWithinAt).congr (fun y _ => ?_) ?_ <;>
  simp only [value, star_mul, star_star, mul_assoc, Pi.mul_apply, Function.comp_apply]

/-- Each point off the curve lies in the set of a frame. -/
theorem exists_mem_set (a : Official.Anchor L) (hR : IsOpen R) (hB : P.IsConnection B)
    (hflat : ∀ i, ∀ x ∈ A.domain i, ∀ μ ν, curvature B i x μ ν = 0) {m : M} (hm : m ∈ R) :
    ∃ j : LiftedGauge a B, m ∈ j.set := by
  obtain ⟨k, hk⟩ := FlatGauge.exists_mem_baseSet hB hflat m
  obtain ⟨N, hN, hmN, hNR, c, hc⟩ := a.exists_isFrame_nhds hR hk hm
  exact ⟨⟨k, k.baseSet ∩ N, c, k.isOpen_baseSet.inter hN, inter_subset_left,
    fun z hz => hNR hz.2, hc⟩, hk, hmN⟩

/-- **The transport.**  The signs are the cocycle of an invariant of paths off the curve. -/
theorem exists_transport (a : Official.Anchor L) (hR : IsOpen R) (hB : P.IsConnection B)
    (hflat : ∀ i, ∀ x ∈ A.domain i, ∀ μ ν, curvature B i x μ ν = 0) (hf : Continuous f)
    (hr : IsParallelAlong P f r) (hfR : ∀ x, f x ∈ R) :
    ∃ (Θ : ∀ ⦃x y : X⦄, Path x y → ZMod 2) (χ : LiftedGauge a B → X → ZMod 2),
      IsPathInvariant Θ ∧ (∀ j l x, f x ∈ j.set → f x ∈ l.set →
        χ l x = χ j x + signParity (sign f r l j x)) ∧
      ∀ (j : LiftedGauge a B) (x y : X) (p : Path x y), (∀ t, f (p t) ∈ j.set) →
        Θ p = χ j y - χ j x := by
  obtain ⟨Θ, χ, h1, h2, h3⟩ := exists_pathInvariant_of_cocycle
    (V := fun j : LiftedGauge a B => f ⁻¹' j.set)
    (g := fun j l x => signParity (sign f r j l x)) (fun j => j.isOpen_set.preimage hf)
    (fun x => exists_mem_set a hR hB hflat (hfR x))
    (fun j l => (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
      have hop : IsOpen {x | f x ∈ j.set ∩ l.set} := (j.isOpen_set.inter l.isOpen_set).preimage hf
      have hev := eventually_eq_of_continuousOn_sign (continuousOn_sign hf hr (j := j) (l := l))
        (fun y hy => (value_eq hr hy.1 hy.2).1) x.2
      rw [hop.nhdsWithin_eq x.2] at hev
      filter_upwards [continuous_subtype_val.continuousAt.eventually hev] with y hy
      exact congrArg signParity hy)
    fun j l o x hx => by
      rw [← signParity_mul (value_eq hr hx.1.2 hx.2).1 (value_eq hr hx.1.1 hx.1.2).1,
        sign_mul_sign hr hx.1.1 hx.1.2 hx.2]
  exact ⟨Θ, χ, h1, fun j l x hj hl => h2 j l x ⟨hj, hl⟩, h3⟩

end LiftedGauge

/-! ### The crossings -/

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] {a : Official.Anchor L} {X : Type*}
  [TopologicalSpace X] {f : X → M} {r : FlatGauge B → X → End3}

/-- The part of a box above the axis for `e = 1`, and below it for `e = -1`. -/
def sideBox (δ e : ℝ) : Set (ℝ × ℂ) := {p | p ∈ modelBox δ ∧ 0 < e * p.2.im}

/-- Near a crossing the lifts on the two slit halves of a box differ by another sign above the axis
than below it. -/
theorem exists_sign_ne (hL : L.IsMarking univ w) (hr : IsParallelAlong P f r)
    (Ψ : OpenPartialHomeomorph M (ℝ × ℂ)) {δ : ℝ} (h0 : 0 < δ) (hδ : modelBox δ ⊆ Ψ.target)
    {k : FlatGauge B} (hk : Ψ.symm '' modelBox δ ⊆ k.baseSet)
    (haxis : ∀ p ∈ modelBox δ, Ψ.symm p ∈ w ↔ p.2 = 0) :
    ∃ j l : LiftedGauge a B, j.set = Ψ.symm '' slitBox δ 1 ∧ l.set = Ψ.symm '' slitBox δ (-1) ∧
      ∀ x y, f x ∈ Ψ.symm '' sideBox δ 1 → f y ∈ Ψ.symm '' sideBox δ (-1) →
        LiftedGauge.sign f r j l x ≠ LiftedGauge.sign f r j l y := by
  have hR : R = wᶜ := by rw [hL.1]; simp [compl_eq_univ_sdiff]
  have hO : IsOpen (Ψ.symm '' modelBox δ) :=
    Ψ.isOpen_image_symm_of_subset_target (isOpen_modelBox δ) hδ
  let S (e : ℝ) : Set M := Ψ.symm '' slitBox δ e
  have hSo (e : ℝ) : IsOpen (S e) :=
    Ψ.isOpen_image_symm_of_subset_target (isOpen_slitBox δ e) fun p hp => hδ hp.1
  have hSO (e : ℝ) : S e ⊆ Ψ.symm '' modelBox δ := image_mono fun p hp => hp.1
  have hSw (e : ℝ) : S e ⊆ R := by
    rw [hR]
    rintro _ ⟨p, hp, rfl⟩ h
    exact snd_ne_zero_of_mem_slitBox hp ((haxis p hp.1).1 h)
  let k' : FlatGauge B := k.restrict hO
  have hbase : k'.baseSet = Ψ.symm '' modelBox δ := inter_eq_right.2 hk
  have hwO : k'.baseSet \ w = S 1 ∪ S (-1) := by
    rw [hbase]
    ext z
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hz⟩
      exact (mem_slitBox_or hp fun h => hz ((haxis p hp).2 h)).imp (mem_image_of_mem _)
        (mem_image_of_mem _)
    · exact fun h => h.elim (fun h => ⟨hSO _ h, hR.subset (hSw _ h)⟩) fun h =>
        ⟨hSO _ h, hR.subset (hSw _ h)⟩
  have hframe : ∀ e, e = 1 ∨ e = -1 → ∃ c, a.IsFrame k'.toChartSection (S e) c := fun e he => by
    obtain ⟨hstar, hmem⟩ := starConvex_slitBox (half_pos h0) (half_lt_self h0) he
    obtain ⟨h1, h2⟩ := simplyConnected_chart_preimage Ψ hstar ⟨_, hmem⟩ (isOpen_slitBox δ e)
      fun p hp => hδ hp.1
    exact a.exists_isFrame (hSo e) (hSw e) (by rw [hbase]; exact hSO e)
  obtain ⟨c, hc⟩ := hframe 1 (Or.inl rfl)
  obtain ⟨c', hc'⟩ := hframe (-1) (Or.inr rfl)
  let j : LiftedGauge a B := ⟨k', S 1, c, hSo 1, by rw [hbase]; exact hSO 1, hSw 1, hc⟩
  let l : LiftedGauge a B := ⟨k', S (-1), c', hSo (-1), by rw [hbase]; exact hSO _, hSw _, hc'⟩
  have h0' : ((0 : ℝ), (0 : ℂ)) ∈ modelBox δ := ⟨⟨by linarith, h0⟩, mem_ball_self h0⟩
  obtain ⟨ε, h1, h2, h3, h4⟩ := a.exists_sign_ne hL ((haxis _ h0').2 rfl)
    (by rw [hbase]; exact mem_image_of_mem _ h0') (hSo 1) (hSo (-1)) hwO hc hc'
  have hC (e : ℝ) : IsPreconnected (Ψ.symm '' sideBox δ e) :=
    ((((convex_Ioo (-δ) δ).prod (convex_ball (0 : ℂ) δ)).inter (convex_halfSpace_gt
      (f := fun q : ℝ × ℂ => e * q.2.im) ⟨fun x y => by simp [mul_add], fun c x => by simp; ring⟩
        0)).isPreconnected).image _ (Ψ.continuousOn_symm.mono fun q hq => hδ hq.1)
  have hCS (e : ℝ) : Ψ.symm '' sideBox δ e ⊆ S 1 ∩ S (-1) := by
    rintro _ ⟨q, hq, rfl⟩
    have hi : q.2.im ≠ 0 := fun h => by simpa [h] using hq.2
    exact ⟨mem_image_of_mem _ ⟨hq.1, Or.inl hi⟩, mem_image_of_mem _ ⟨hq.1, Or.inl hi⟩⟩
  have hsign {e : ℝ} {x : X} (hx : f x ∈ Ψ.symm '' sideBox δ e) :
      LiftedGauge.sign f r j l x = ε (f x) := by
    have e1 := (LiftedGauge.value_eq hr (j := j) (l := l) (hCS e hx).1 (hCS e hx).2).2
    have e2 : l.value f r x = ε (f x) • j.value f r x := by
      simp only [LiftedGauge.value, l, j, h3 _ (hCS e hx), smul_mul_assoc]
    have e3 : j.value f r x ≠ 0 := fun h => by
      simpa [h] using (LiftedGauge.liftsRotation_value hr (j := j) (hCS e hx).1).1
    exact smul_left_injective ℝ e3 (e1.symm.trans e2)
  refine ⟨j, l, rfl, rfl, fun x y hx hy h => ?_⟩
  rw [hsign hx, hsign hy] at h
  obtain ⟨_, ⟨⟨p, hp, rfl⟩, p', hp', hpp⟩, hz⟩ := h4 _ (h2 _ (hCS _ hx))
  obtain rfl : p' = p := Ψ.symm.injOn (hδ hp'.1) (hδ hp.1) hpp
  have hi : p'.2.im ≠ 0 := fun hi => by
    have k1 := hp.2.resolve_left (not_not_intro hi)
    have k2 := hp'.2.resolve_left (not_not_intro hi)
    linarith
  have hc (e : ℝ) {x y : M} (hx : x ∈ Ψ.symm '' sideBox δ e) (hy : y ∈ Ψ.symm '' sideBox δ e) :
      ε x = ε y :=
    sign_eq_of_isPreconnected (hC e) (h1.mono (hCS e)) (fun z hz => h2 z (hCS e hz)) hx hy
  rcases lt_or_gt_of_ne hi with hi | hi
  · exact hz ((hc (-1) ⟨p', ⟨hp.1, by simpa using hi⟩, rfl⟩ hy).trans h.symm)
  · exact hz (hc 1 ⟨p', ⟨hp.1, by simpa using hi⟩, rfl⟩ hx)

/-- The point of a circle at an angle, in a slit half of a box and in one of its sides. -/
theorem exp_mem_box {δ s e θ : ℝ} (hs : 0 < s) (hsδ : s < δ) :
    (Real.sin θ ≠ 0 ∨ 0 < e * Real.cos θ → ((0 : ℝ), (s : ℂ) * Circle.exp θ) ∈ slitBox δ e) ∧
      (0 < e * Real.sin θ → ((0 : ℝ), (s : ℂ) * Circle.exp θ) ∈ sideBox δ e) := by
  have him : ((s : ℂ) * Circle.exp θ).im = s * Real.sin θ := by
    simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re]
  have hre : ((s : ℂ) * Circle.exp θ).re = s * Real.cos θ := by
    simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re]
  have hbox : ((0 : ℝ), (s : ℂ) * Circle.exp θ) ∈ modelBox δ := by
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rwa [mem_ball_zero_iff, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
      Real.norm_eq_abs, abs_of_pos hs]
  refine ⟨fun h => ⟨hbox, ?_⟩, fun h => ⟨hbox, ?_⟩⟩ <;> simp only [him, hre]
  · exact h.imp (mul_ne_zero hs.ne') fun h => by simpa only [mul_left_comm] using mul_pos hs h
  · simpa only [mul_left_comm] using mul_pos hs h

/-- Different signs have different residues. -/
theorem signParity_sub_signParity {u v : ℝ} (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1)
    (h : u ≠ v) : signParity u - signParity v = 1 := by
  have key : ∀ p q : ZMod 2, p ≠ q → p - q = 1 := by decide
  refine key _ _ fun e => h ?_
  rw [← paritySign_signParity hu, e, paritySign_signParity hv]

/-- **Round a crossing the transport is not zero.**  The box is a product neighbourhood of a point
of the curve, inside the set of one gauge, with the curve as its axis. -/
theorem transport_circle (hL : L.IsMarking univ w) (hr : IsParallelAlong P f r)
    {Θ : ∀ ⦃x y : X⦄, Path x y → ZMod 2} {χ : LiftedGauge a B → X → ZMod 2}
    (hΘ : IsPathInvariant Θ) (hχ : ∀ j l x, f x ∈ j.set → f x ∈ l.set →
      χ l x = χ j x + signParity (LiftedGauge.sign f r l j x))
    (hpot : ∀ (j : LiftedGauge a B) (x y : X) (p : Path x y), (∀ t, f (p t) ∈ j.set) →
      Θ p = χ j y - χ j x)
    (Ψ : OpenPartialHomeomorph M (ℝ × ℂ)) {δ : ℝ} (hδ : modelBox δ ⊆ Ψ.target) {k : FlatGauge B}
    (hk : Ψ.symm '' modelBox δ ⊆ k.baseSet) (haxis : ∀ p ∈ modelBox δ, Ψ.symm p ∈ w ↔ p.2 = 0)
    {s : ℝ} (hs : 0 < s) (hsδ : s < δ) {cv : Circle → X} (hcv : Continuous cv)
    (hcvΨ : ∀ z : Circle, f (cv z) = Ψ.symm (0, s * (z : ℂ))) :
    Θ (curvePath cv hcv 0 (2 * π)) = 1 := by
  obtain ⟨j, l, hj, hl, hne⟩ := exists_sign_ne (a := a) (f := f) hL hr Ψ (hs.trans hsδ) hδ hk haxis
  have hpi := Real.pi_pos
  have harc {e α β : ℝ} (h : ∀ θ ∈ uIcc α β, Real.sin θ ≠ 0 ∨ 0 < e * Real.cos θ)
      (t : unitInterval) : f (curvePath cv hcv α β t) ∈ Ψ.symm '' slitBox δ e :=
    ⟨_, (exp_mem_box hs hsδ).1 (h _ ((convex_uIcc α β) left_mem_uIcc right_mem_uIcc
      (by linarith [t.2.2]) t.2.1 (by ring))), (hcvΨ _).symm⟩
  have hsin (θ : ℝ) (h : (0 < θ ∧ θ < π) ∨ (π < θ ∧ θ < 2 * π)) : Real.sin θ ≠ 0 := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (Real.sin_pos_of_pos_of_lt_pi h1 h2).ne'
    · rw [← Real.sin_sub_two_pi]
      exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)).ne
  have A1 := hpot j _ _ (curvePath cv hcv 0 (π / 2)) (hj ▸ harc fun θ hθ => by
    rw [uIcc_of_le (by linarith)] at hθ
    rcases eq_or_lt_of_le hθ.1 with h | h
    · right; simp [← h]
    · exact Or.inl (hsin θ (Or.inl ⟨h, by linarith [hθ.2]⟩)))
  have A2 := hpot l _ _ (curvePath cv hcv (π / 2) (3 * π / 2)) (hl ▸ harc fun θ hθ => by
    rw [uIcc_of_le (by linarith)] at hθ
    rcases eq_or_ne θ π with rfl | h
    · right; simp
    · rcases lt_or_gt_of_ne h with h | h
      · exact Or.inl (hsin θ (Or.inl ⟨by linarith [hθ.1], h⟩))
      · exact Or.inl (hsin θ (Or.inr ⟨h, by linarith [hθ.2]⟩)))
  have A3 := hpot j _ _ (curvePath cv hcv (3 * π / 2) (2 * π)) (hj ▸ harc fun θ hθ => by
    rw [uIcc_of_le (by linarith)] at hθ
    rcases eq_or_lt_of_le hθ.2 with h | h
    · right; simp [h]
    · exact Or.inl (hsin θ (Or.inr ⟨by linarith [hθ.1], h⟩)))
  have hsin3 : Real.sin (3 * π / 2) = -1 := by
    rw [show 3 * π / 2 = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  have hmem {θ : ℝ} (h : Real.sin θ ≠ 0) :
      f (cv (Circle.exp θ)) ∈ j.set ∧ f (cv (Circle.exp θ)) ∈ l.set := by
    rw [hj, hl]
    exact ⟨⟨_, (exp_mem_box hs hsδ).1 (Or.inl h), (hcvΨ _).symm⟩,
      ⟨_, (exp_mem_box hs hsδ).1 (Or.inl h), (hcvΨ _).symm⟩⟩
  have htop := hmem (θ := π / 2) (by simp)
  have hbot := hmem (θ := 3 * π / 2) (by rw [hsin3]; norm_num)
  have key := signParity_sub_signParity (LiftedGauge.value_eq hr htop.1 htop.2).1
    (LiftedGauge.value_eq hr hbot.1 hbot.2).1
    (hne _ _ ⟨_, (exp_mem_box hs hsδ).2 (by simp), (hcvΨ _).symm⟩
      ⟨_, (exp_mem_box hs hsδ).2 (by rw [hsin3]; norm_num), (hcvΨ _).symm⟩)
  rw [← hΘ.curvePath_trans hcv 0 (3 * π / 2) (2 * π), ← hΘ.curvePath_trans hcv 0 (π / 2)
    (3 * π / 2), A1, A2, A3, hχ l j _ htop.2 htop.1, hχ l j _ hbot.2 hbot.1, Circle.exp_two_pi,
    Circle.exp_zero, ← key]
  abel

end Crossings

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] {A : BifoldAtlas 3 I M (∅ : Set M)} {θ : M → ℂ} {w : Set M}
  {c : MarkedConnection A univ w}

/-- A map `f` of a surface crosses the curve `w` at the point `q`: the curve is the axis of a
product neighbourhood, of which `f` is the central slice in the coordinate of the surface. -/
def CrossesAt {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] (w : Set M) (f : X → M) (q : X) :
    Prop :=
  ∃ (Ψ : OpenPartialHomeomorph M (ℝ × ℂ)) (δ : ℝ), 0 < δ ∧ modelBox δ ⊆ Ψ.target ∧
    (∀ p ∈ modelBox δ, Ψ.symm p ∈ w ↔ p.2 = 0) ∧
      ∀ z ∈ ball (0 : ℂ) δ, Ψ.symm (0, z) = f ((chartAt ℂ q).symm (chartAt ℂ q q + z))

omit [T2Space M] [CompactSpace M] in
/-- **Flat bundles are even on maps of spheres.**  The curve of a flat marked connection crosses a
map of a simply connected closed surface an even number of times. -/
theorem even_card_of_flat
    (hflat : ∀ i, ∀ x ∈ A.domain i, ∀ μ ν, curvature c.form i x μ ν = 0) {X : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
    [SimplyConnectedSpace X] {f : X → M} (hf : Continuous f) {F : Finset X}
    (hF : ∀ q, f q ∈ w ↔ q ∈ F) (hw : ∀ q ∈ F, CrossesAt w f q) : Even F.card := by
  classical
  have : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace ℂ _
  set U : TopologicalSpace.Opens X :=
    ⟨(F : Set X)ᶜ, F.finite_toSet.isClosed.isOpen_compl⟩ with hU
  obtain ⟨r, hr⟩ := exists_isParallelAlong c.isConnection hflat hf
  obtain ⟨a⟩ := Official.nonempty_anchor c.spin
  have hRo : IsOpen (univ \ (∅ ∪ w)) := by
    simpa [compl_eq_univ_sdiff] using isOpen_compl_curve c
  obtain ⟨Θ, χ, hΘ, hχ, hpot⟩ := LiftedGauge.exists_transport a hRo c.isConnection hflat
    (hf.comp continuous_subtype_val)
    (hr.comp (continuous_subtype_val : Continuous (Subtype.val : U → _)))
    fun q => ⟨trivial, fun h => q.2 (by simpa [hF] using h)⟩
  have hsum := sum_circle_eq_zero (P := F) (U := U) rfl hΘ (a := fun _ => 1) fun q hq => by
    obtain ⟨Ψ, δ₀, hδ₀, hbox, haxis, hslice⟩ := hw q hq
    obtain ⟨k, hk⟩ := FlatGauge.exists_mem_baseSet c.isConnection hflat (f q)
    have h0 : ((0 : ℝ), (0 : ℂ)) ∈ modelBox δ₀ := ⟨⟨by linarith, hδ₀⟩, mem_ball_self hδ₀⟩
    have h1 : Ψ.symm (0, 0) = f q := by
      rw [hslice 0 (mem_ball_self hδ₀), add_zero, (chartAt ℂ q).left_inv (mem_chart_source ℂ q)]
    obtain ⟨ε, hε, hεk⟩ := Metric.mem_nhds_iff.1 ((Ψ.continuousAt_symm (hbox h0)).preimage_mem_nhds
      (k.isOpen_baseSet.mem_nhds (h1 ▸ hk)))
    set δ := min ε δ₀
    have hδ : 0 < δ := lt_min hε hδ₀
    have hle : modelBox δ ⊆ modelBox δ₀ := prod_mono (Ioo_subset_Ioo
      (neg_le_neg (min_le_right _ _)) (min_le_right _ _)) (ball_subset_ball (min_le_right _ _))
    have hsub : Ψ.symm '' modelBox δ ⊆ k.baseSet := image_subset_iff.2 fun p hp => hεk <| by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨(by simpa [abs_lt] using hp.1 : dist p.1 0 < δ).trans_le (min_le_left _ _),
        (by simpa using hp.2 : dist p.2 0 < δ).trans_le (min_le_left _ _)⟩
    refine ⟨(chartAt ℂ q).source ∩ chartAt ℂ q ⁻¹' ball (chartAt ℂ q q) δ,
      ((chartAt ℂ q).isOpen_inter_preimage isOpen_ball).mem_nhds
        ⟨mem_chart_source ℂ q, mem_ball_self hδ⟩, fun s hs htgt hdisc cv hcv hcvs => ?_⟩
    have hsδ : s < δ := by
      have hmem : chartAt ℂ q q + (s : ℂ) ∈ closedBall (chartAt ℂ q q) s := by
        simp [dist_eq_norm, abs_of_pos hs]
      have h := (hdisc (mem_image_of_mem _ hmem)).2
      rw [mem_preimage, (chartAt ℂ q).right_inv (htgt hmem), mem_ball, dist_eq_norm] at h
      simpa [abs_of_pos hs] using h
    refine transport_circle c.isMarking
      (hr.comp (continuous_subtype_val : Continuous (Subtype.val : U → _))) hΘ hχ hpot Ψ
      (hle.trans hbox) hsub (fun p hp => haxis p (hle hp)) hs hsδ hcv fun z => ?_
    rw [hslice _ (by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
        Real.norm_eq_abs, abs_of_pos hs]
      exact hsδ.trans_le (min_le_right _ _))]
    exact congrArg f (hcvs z)
  rw [← ZMod.natCast_eq_zero_iff_even]
  simpa using hsum

/-- **Flat bundles are even on spheres.**  If a regular fibre of a map to the circle is simply
connected, the curve of a flat marked connection crosses it an even number of times. -/
theorem even_ncard_of_flat (hA : A.IsOriented)
    (hflat : ∀ i, ∀ x ∈ A.domain i, ∀ μ ν, curvature c.form i x μ ν = 0)
    (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) (hθ1 : ∀ m, ‖θ m‖ = 1)
    (hreg : ∀ m, θ m = 1 → Manifold.angularForm I θ m ≠ 0) (hw : IsTransverseCurve I θ w)
    [SimplyConnectedSpace {m // θ m = 1}] : Even (w ∩ {m | θ m = 1}).ncard := by
  obtain ⟨cs, hR⟩ := exists_riemannSurface_fibre hA hθ hθ1 hreg
  have : CompactSpace {m // θ m = 1} :=
    isCompact_iff_compactSpace.1 (isClosed_eq hθ.continuous continuous_const).isCompact
  have hfin := finite_crossings (A := A) (fun p hp => exists_levelChart hθ hreg hp) hθ hθ1 hw
  have hfin' : {q : {m // θ m = 1} | q.1 ∈ w}.Finite :=
    (hfin.preimage Subtype.val_injective.injOn).subset fun q hq => ⟨hq, q.2⟩
  have h := even_card_of_flat hflat (f := (Subtype.val : {m // θ m = 1} → M))
    continuous_subtype_val (F := hfin'.toFinset) (fun q => by simp) fun q hq => by
      obtain ⟨Ψ, hΨ⟩ := exists_levelChart (A := A) hθ hreg q.2
      obtain ⟨Ψ', δ, hδ, hbox, -, haxis, hslice⟩ := exists_box hθ hθ1 hw Ψ (by simpa using hq) hΨ
        (chartAt ℂ q) (mem_chart_source ℂ q) Filter.univ_mem
      exact ⟨Ψ', δ, hδ, hbox, haxis, hslice⟩
  convert h using 1
  rw [← Set.ncard_coe_finset, hfin'.coe_toFinset,
    ← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext m
  exact ⟨fun h => ⟨⟨m, h.2⟩, h.1, rfl⟩, by rintro ⟨q, hq, rfl⟩; exact ⟨hq, q.2⟩⟩

end FurtherProofs.InstantonKnot
