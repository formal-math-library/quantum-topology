/-
A round 2-sphere in space-time and changes of coordinates of local models.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Canon.InstantonFloer.Webs.Web

/-!
# A sphere in space-time

The sphere of radius `1/4` about `(1/2, 0)` in the hyperplane where the last coordinate vanishes
has the plane as local model at each of its points.  It serves the tests of foams.
-/

noncomputable section

namespace InstantonWeb

open scoped ContDiff
open Set

namespace FoamSphere

/-- A point of space with the given coordinates. -/
def vec (a b c : ℝ) : Space := WithLp.toLp 2 ![a, b, c]

@[simp] theorem vec_zero (a b c : ℝ) : vec a b c 0 = a := rfl
@[simp] theorem vec_one (a b c : ℝ) : vec a b c 1 = b := rfl
@[simp] theorem vec_two (a b c : ℝ) : vec a b c 2 = c := rfl

/-- Two events with the same time and coordinates are equal. -/
theorem event_ext {p q : ℝ × Space} (h : p.1 = q.1) (h0 : p.2 0 = q.2 0) (h1 : p.2 1 = q.2 1)
    (h2 : p.2 2 = q.2 2) : p = q := by
  refine Prod.ext h ?_
  ext i
  fin_cases i <;> assumption

/-- A coordinate of the place of an event is smooth. -/
theorem contDiffOn_coord (i : Fin 3) (s : Set (ℝ × Space)) :
    ContDiffOn ℝ ∞ (fun q : ℝ × Space => q.2 i) s :=
  ((contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 3 => ℝ) (i := i)).comp
    contDiff_snd).contDiffOn

/-- A map to space-time is smooth when its four coordinates are. -/
theorem contDiffOn_event {f a b c : ℝ × Space → ℝ} {s : Set (ℝ × Space)}
    (hf : ContDiffOn ℝ ∞ f s) (ha : ContDiffOn ℝ ∞ a s) (hb : ContDiffOn ℝ ∞ b s)
    (hc : ContDiffOn ℝ ∞ c s) :
    ContDiffOn ℝ ∞ (fun x => (f x, vec (a x) (b x) (c x))) s := by
  refine hf.prodMk (contDiffOn_euclidean.2 fun i => ?_)
  fin_cases i <;> assumption

/-- A local model is carried back by a diffeomorphism of the whole space. -/
theorem hasLocalModel_preimage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X S : Set E}
    {p : E} (e : E ≃ₜ E) (he : ContDiff ℝ ∞ e) (he' : ContDiff ℝ ∞ e.symm)
    (h : HasLocalModel X (e p) S) : HasLocalModel (e ⁻¹' X) p S := by
  obtain ⟨φ, hp, h0, hs, ht, hm⟩ := h
  refine ⟨e.toOpenPartialHomeomorph.trans φ, ⟨mem_univ _, hp⟩, h0, ?_, ?_, fun x hx => hm _ hx.2⟩
  · exact hs.comp he.contDiffOn fun x hx => hx.2
  · exact he'.comp_contDiffOn (ht.mono inter_subset_left)

/-- The sphere of radius `1/4` about `(1/2, 0)` in the hyperplane of last coordinate zero. -/
def sphereSet : Set (ℝ × Space) :=
  {q | q.2 2 = 0 ∧ (q.1 - 1 / 2) ^ 2 + q.2 0 ^ 2 + q.2 1 ^ 2 = 1 / 16}

/-- The event `(1/4, 0)`, a point of the sphere. -/
theorem quarter_mem_sphereSet : ((1 / 4 : ℝ), (0 : Space)) ∈ sphereSet :=
  ⟨rfl, by norm_num⟩

/-- On the sphere the time lies between `1/4` and `3/4`. -/
theorem time_mem_Icc {q : ℝ × Space} (h : q ∈ sphereSet) : q.1 ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
  have := h.2
  constructor <;> nlinarith [sq_nonneg (q.2 0), sq_nonneg (q.2 1)]

/-- The sphere is compact. -/
theorem isCompact_sphereSet : IsCompact sphereSet := by
  have hc : ∀ i : Fin 3, Continuous fun q : ℝ × Space => q.2 i := fun i =>
    (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 3 => ℝ) (i := i)
      (n := ∞)).continuous.comp continuous_snd
  refine Metric.isCompact_of_isClosed_isBounded ((isClosed_eq (hc 2) continuous_const).inter
    (isClosed_eq ((((continuous_fst.sub continuous_const).pow 2).add ((hc 0).pow 2)).add
      ((hc 1).pow 2)) continuous_const)) ?_
  refine (Metric.isBounded_closedBall (x := (0 : ℝ × Space)) (r := 1)).subset fun q hq => ?_
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  refine max_le ?_ ?_
  · obtain ⟨a, b⟩ := time_mem_Icc hq
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  · have h3 : ‖q.2‖ ^ 2 = q.2 0 ^ 2 + q.2 1 ^ 2 + q.2 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp
    have := hq.2
    rw [hq.1] at h3
    nlinarith [norm_nonneg q.2, sq_nonneg (q.1 - 1 / 2)]

/-- The plane that is the local model of a surface in space-time. -/
abbrev plane : Set (ℝ × Space) := {q | q.2 1 = 0 ∧ q.2 2 = 0}

/-- The height of the upper half of the sphere over an event. -/
def height (a b : ℝ) : ℝ := Real.sqrt (1 / 16 - (a - 1 / 2) ^ 2 - b ^ 2)

/-- The height is smooth where it is positive. -/
theorem contDiffOn_height {a b : ℝ × Space → ℝ} {s : Set (ℝ × Space)}
    (ha : ContDiffOn ℝ ∞ a s) (hb : ContDiffOn ℝ ∞ b s)
    (h : ∀ q ∈ s, 0 < 1 / 16 - (a q - 1 / 2) ^ 2 - b q ^ 2) :
    ContDiffOn ℝ ∞ (fun q => height (a q) (b q)) s :=
  ContDiffOn.sqrt ((contDiffOn_const.sub ((ha.sub contDiffOn_const).pow 2)).sub (hb.pow 2))
    fun q hq => (h q hq).ne'

/-- The chart that flattens the upper half of the sphere about `p`. -/
def upperChart (p : ℝ × Space) : OpenPartialHomeomorph (ℝ × Space) (ℝ × Space) where
  toFun q := (q.1 - p.1, vec (q.2 0 - p.2 0) (q.2 1 - height q.1 (q.2 0)) (q.2 2))
  invFun y := (y.1 + p.1, vec (y.2 0 + p.2 0) (y.2 1 + height (y.1 + p.1) (y.2 0 + p.2 0)) (y.2 2))
  source := {q | 0 < 1 / 16 - (q.1 - 1 / 2) ^ 2 - q.2 0 ^ 2 ∧ 0 < q.2 1}
  target := {y | 0 < 1 / 16 - (y.1 + p.1 - 1 / 2) ^ 2 - (y.2 0 + p.2 0) ^ 2 ∧
    0 < y.2 1 + height (y.1 + p.1) (y.2 0 + p.2 0)}
  map_source' q hq := by simpa using hq
  map_target' y hy := by simpa using hy
  left_inv' q _ := event_ext (by simp) (by simp) (by simp) (by simp)
  right_inv' y _ := event_ext (by simp) (by simp) (by simp) (by simp)
  open_source := by
    have h0 : Continuous fun q : ℝ × Space => q.2 0 :=
      (PiLp.continuous_apply 2 _ 0).comp continuous_snd
    have h1 : Continuous fun q : ℝ × Space => q.2 1 :=
      (PiLp.continuous_apply 2 _ 1).comp continuous_snd
    exact (isOpen_lt continuous_const ((continuous_const.sub
      ((continuous_fst.sub continuous_const).pow 2)).sub (h0.pow 2))).and
      (isOpen_lt continuous_const h1)
  open_target := by
    have h0 : Continuous fun q : ℝ × Space => q.2 0 :=
      (PiLp.continuous_apply 2 _ 0).comp continuous_snd
    have h1 : Continuous fun q : ℝ × Space => q.2 1 :=
      (PiLp.continuous_apply 2 _ 1).comp continuous_snd
    have ht : Continuous fun q : ℝ × Space => q.1 + p.1 := continuous_fst.add continuous_const
    have hb : Continuous fun q : ℝ × Space => q.2 0 + p.2 0 := h0.add continuous_const
    have he := (continuous_const (y := (1 / 16 : ℝ))).sub
      ((ht.sub (continuous_const (y := (1 / 2 : ℝ)))).pow 2) |>.sub (hb.pow 2)
    exact (isOpen_lt continuous_const he).and
      (isOpen_lt continuous_const (h1.add (Real.continuous_sqrt.comp he)))
  continuousOn_toFun := (contDiffOn_event (contDiffOn_fst.sub contDiffOn_const)
    ((contDiffOn_coord 0 _).sub contDiffOn_const)
    ((contDiffOn_coord 1 _).sub (contDiffOn_height contDiffOn_fst (contDiffOn_coord 0 _)
      fun q hq => hq.1)) (contDiffOn_coord 2 _)).continuousOn
  continuousOn_invFun := (contDiffOn_event (contDiffOn_fst.add contDiffOn_const)
    ((contDiffOn_coord 0 _).add contDiffOn_const)
    ((contDiffOn_coord 1 _).add (contDiffOn_height (contDiffOn_fst.add contDiffOn_const)
      ((contDiffOn_coord 0 _).add contDiffOn_const) fun q hq => hq.1))
    (contDiffOn_coord 2 _)).continuousOn

/-- At a point of the upper half the sphere looks like a plane. -/
theorem hasLocalModel_upper {p : ℝ × Space} (hp : p ∈ sphereSet) (h : 0 < p.2 1) :
    HasLocalModel sphereSet p plane := by
  have hh : height p.1 (p.2 0) = p.2 1 := by
    rw [height, show 1 / 16 - (p.1 - 1 / 2) ^ 2 - p.2 0 ^ 2 = p.2 1 ^ 2 by linarith [hp.2]]
    exact Real.sqrt_sq h.le
  have hs : p ∈ (upperChart p).source :=
    ⟨by nlinarith [hp.2, pow_pos h 2], h⟩
  refine ⟨upperChart p, hs, event_ext (sub_self p.1) (sub_self (p.2 0)) ?_ hp.1, ?_, ?_, ?_⟩
  · exact sub_eq_zero.2 hh.symm
  · exact contDiffOn_event (contDiffOn_fst.sub contDiffOn_const)
      ((contDiffOn_coord 0 _).sub contDiffOn_const)
      ((contDiffOn_coord 1 _).sub (contDiffOn_height contDiffOn_fst (contDiffOn_coord 0 _)
        fun q hq => hq.1)) (contDiffOn_coord 2 _)
  · exact contDiffOn_event (contDiffOn_fst.add contDiffOn_const)
      ((contDiffOn_coord 0 _).add contDiffOn_const)
      ((contDiffOn_coord 1 _).add (contDiffOn_height (contDiffOn_fst.add contDiffOn_const)
        ((contDiffOn_coord 0 _).add contDiffOn_const) fun q hq => hq.1)) (contDiffOn_coord 2 _)
  · rintro q ⟨hpos, hq1⟩
    change q ∈ sphereSet ↔ q.2 1 - height q.1 (q.2 0) = 0 ∧ q.2 2 = 0
    have hsq := Real.sq_sqrt hpos.le
    constructor
    · rintro ⟨h2, hr⟩
      refine ⟨?_, h2⟩
      rw [height, show 1 / 16 - (q.1 - 1 / 2) ^ 2 - q.2 0 ^ 2 = q.2 1 ^ 2 by linarith,
        Real.sqrt_sq hq1.le, sub_self]
    · rintro ⟨h1, h2⟩
      refine ⟨h2, ?_⟩
      rw [sub_eq_zero] at h1
      rw [h1, height]
      linarith

/-- A change of coordinates that is its own inverse, as a homeomorphism. -/
def involution (f : ℝ × Space → ℝ × Space) (hf : Function.Involutive f)
    (hc : ContDiff ℝ ∞ f) : (ℝ × Space) ≃ₜ (ℝ × Space) where
  toEquiv := hf.toPerm f
  continuous_toFun := hc.continuous
  continuous_invFun := hc.continuous

/-- The plane is the local model at `p` if it is so at the image of `p` under an involution that
keeps the sphere. -/
theorem hasLocalModel_of_involution {p : ℝ × Space} (f : ℝ × Space → ℝ × Space)
    (hf : Function.Involutive f) (hc : ContDiff ℝ ∞ f)
    (hX : ∀ q, f q ∈ sphereSet ↔ q ∈ sphereSet) (h : HasLocalModel sphereSet (f p) plane) :
    HasLocalModel sphereSet p plane := by
  have h' := hasLocalModel_preimage (involution f hf hc) hc hc h
  rwa [show involution f hf hc ⁻¹' sphereSet = sphereSet from Set.ext hX] at h'

/-- The sphere looks like a plane at a point where the middle coordinate is not zero. -/
theorem hasLocalModel_of_ne_zero {p : ℝ × Space} (hp : p ∈ sphereSet) (h : p.2 1 ≠ 0) :
    HasLocalModel sphereSet p plane := by
  rcases lt_or_gt_of_ne h with h | h
  · let f : ℝ × Space → ℝ × Space := fun q => (q.1, vec (q.2 0) (-q.2 1) (q.2 2))
    have hX : ∀ q, f q ∈ sphereSet ↔ q ∈ sphereSet := fun q => by simp [f, sphereSet]
    exact hasLocalModel_of_involution f (fun q => event_ext rfl rfl (neg_neg (q.2 1)) rfl)
      (contDiffOn_univ.1 (contDiffOn_event contDiffOn_fst (contDiffOn_coord 0 _)
        (contDiffOn_coord 1 _).neg (contDiffOn_coord 2 _))) hX
      (hasLocalModel_upper ((hX p).2 hp) (neg_pos.2 h))
  · exact hasLocalModel_upper hp h

/-- The sphere looks like a plane at each of its points. -/
theorem hasLocalModel_sphereSet {p : ℝ × Space} (hp : p ∈ sphereSet) :
    HasLocalModel sphereSet p plane := by
  by_cases h1 : p.2 1 = 0
  swap
  · exact hasLocalModel_of_ne_zero hp h1
  by_cases h0 : p.2 0 = 0
  · let f : ℝ × Space → ℝ × Space := fun q => (q.2 1 + 1 / 2, vec (q.2 0) (q.1 - 1 / 2) (q.2 2))
    have hX : ∀ q, f q ∈ sphereSet ↔ q ∈ sphereSet := fun q => by
      simp only [f, sphereSet, mem_ofPred_eq, vec_zero, vec_one, vec_two]
      constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a, by linarith⟩
    refine hasLocalModel_of_involution f (fun q => event_ext (by simp [f]) rfl (by simp [f]) rfl)
      (contDiffOn_univ.1 (contDiffOn_event ((contDiffOn_coord 1 _).add contDiffOn_const)
        (contDiffOn_coord 0 _) (contDiffOn_fst.sub contDiffOn_const) (contDiffOn_coord 2 _))) hX
      (hasLocalModel_of_ne_zero ((hX p).2 hp) ?_)
    simp only [f, vec_one]
    intro ht
    have := hp.2
    rw [h0, h1, ht] at this
    norm_num at this
  · let f : ℝ × Space → ℝ × Space := fun q => (q.1, vec (q.2 1) (q.2 0) (q.2 2))
    have hX : ∀ q, f q ∈ sphereSet ↔ q ∈ sphereSet := fun q => by
      simp only [f, sphereSet, mem_ofPred_eq, vec_zero, vec_one, vec_two]
      constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a, by linarith⟩
    exact hasLocalModel_of_involution f (fun q => event_ext rfl rfl rfl rfl)
      (contDiffOn_univ.1 (contDiffOn_event contDiffOn_fst (contDiffOn_coord 1 _)
        (contDiffOn_coord 0 _) (contDiffOn_coord 2 _))) hX
      (hasLocalModel_of_ne_zero ((hX p).2 hp) (by simpa [f] using h0))

/-- The bend `(t, x) ↦ (t, x + c t (1 - t) e₂)` of space-time. -/
def bend (c : ℝ) (q : ℝ × Space) : ℝ × Space :=
  (q.1, vec (q.2 0) (q.2 1) (q.2 2 + c * (q.1 * (1 - q.1))))

/-- Bending by `c` and then by `-c` does nothing. -/
theorem bend_neg_bend (c : ℝ) (q : ℝ × Space) : bend (-c) (bend c q) = q :=
  event_ext rfl rfl rfl (by simp [bend])

/-- The bend by `c`, as a homeomorphism. -/
def bendHomeomorph (c : ℝ) : (ℝ × Space) ≃ₜ (ℝ × Space) where
  toFun := bend c
  invFun := bend (-c)
  left_inv := bend_neg_bend c
  right_inv q := by simpa using bend_neg_bend (-c) q
  continuous_toFun := (contDiffOn_univ.1 (contDiffOn_event contDiffOn_fst (contDiffOn_coord 0 _)
    (contDiffOn_coord 1 _) ((contDiffOn_coord 2 _).add (contDiffOn_const.mul
      (contDiffOn_fst.mul (contDiffOn_const.sub contDiffOn_fst)))))).continuous
  continuous_invFun := (contDiffOn_univ.1 (contDiffOn_event contDiffOn_fst (contDiffOn_coord 0 _)
    (contDiffOn_coord 1 _) ((contDiffOn_coord 2 _).add (contDiffOn_const.mul
      (contDiffOn_fst.mul (contDiffOn_const.sub contDiffOn_fst)))))).continuous

/-- A bend is smooth. -/
theorem contDiff_bend (c : ℝ) : ContDiff ℝ ∞ (bend c) :=
  contDiffOn_univ.1 (contDiffOn_event contDiffOn_fst (contDiffOn_coord 0 _)
    (contDiffOn_coord 1 _) ((contDiffOn_coord 2 _).add (contDiffOn_const.mul
      (contDiffOn_fst.mul (contDiffOn_const.sub contDiffOn_fst)))))

/-- The family of bends by `c s` is smooth in `s` and the event together. -/
theorem contDiff_bend_family (c : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × (ℝ × Space) => bend (c * p.1) p.2 := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : ℝ × (ℝ × Space) => p.2.2 i := fun i =>
    (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 3 => ℝ) (i := i)).comp
      (contDiff_snd.comp contDiff_snd)
  have ht : ContDiff ℝ ∞ fun p : ℝ × (ℝ × Space) => p.2.1 := contDiff_fst.comp contDiff_snd
  refine ht.prodMk (contDiff_euclidean.2 fun i => ?_)
  fin_cases i
  · exact hc 0
  · exact hc 1
  · exact (hc 2).add ((contDiff_const.mul contDiff_fst).mul (ht.mul (contDiff_const.sub ht)))

/-- The bent sphere looks like a plane at each of its points. -/
theorem hasLocalModel_bentSphere (c : ℝ) {p : ℝ × Space} (hp : bend c p ∈ sphereSet) :
    HasLocalModel (bendHomeomorph c ⁻¹' sphereSet) p plane :=
  hasLocalModel_preimage (bendHomeomorph c) (contDiff_bend c) (contDiff_bend (-c))
    (hasLocalModel_sphereSet hp)

end FoamSphere

end InstantonWeb
