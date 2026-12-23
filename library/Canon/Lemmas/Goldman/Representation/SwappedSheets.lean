/-
Two sheets over one strip of representations of the torus, exchanged by negative numbers.
-/
import Canon.Lemmas.Goldman.Representation.TorusLogarithms

/-!
# Two sheets exchanged by negative numbers

Besides a strip around the origin the parameters have two strips over one strip of logarithms, and
the negative real numbers exchange these two.  The classes are the orbits, but the centre does not
act trivially.

## Main results

* `Goldman.SwappedSheets.logs_swap`, `Goldman.SwappedSheets.eq_swap`: the orbits are the fibres.
* `Goldman.SwappedSheets.isOpen_image`, `Goldman.SwappedSheets.exists_lift`: the family is open
  and lifts.
-/

open CharacterVariety (HomConj)
open Goldman.TorusLog (Plane Z2 rep)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Goldman.SwappedSheets

/-- The translation by three in the first logarithm. -/
def shift : Plane := EuclideanSpace.single 0 3

theorem shift_apply : shift 0 = 3 := by simp [shift]

theorem continuous_fst : Continuous fun x : Plane => x 0 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous

/-- The three strips. -/
def domain : TopologicalSpace.Opens Plane :=
  ⟨(fun x : Plane => x 0) ⁻¹' (Set.Ioo (-1) 1 ∪ Set.Ioo 2 4 ∪ Set.Ioo 5 7),
    ((isOpen_Ioo.union isOpen_Ioo).union isOpen_Ioo).preimage continuous_fst⟩

theorem mem_domain {x : Plane} :
    x ∈ domain ↔ (-1 < x 0 ∧ x 0 < 1) ∨ (2 < x 0 ∧ x 0 < 4) ∨ (5 < x 0 ∧ x 0 < 7) :=
  or_assoc

theorem zero_mem_domain : (0 : Plane) ∈ domain := mem_domain.2 (Or.inl (by simp))

/-- The logarithms: the last strip lies over the middle one. -/
def logs (x : Plane) : Plane := if x 0 < 9 / 2 then x else x - shift

/-- The exchange of the last two strips. -/
def swap (x : Plane) : Plane :=
  if x 0 < 3 / 2 then x else if x 0 < 9 / 2 then x + shift else x - shift

theorem ne_middle {x : Plane} (hx : x ∈ domain) : x 0 ≠ 9 / 2 ∧ x 0 ≠ 3 / 2 := by
  rcases mem_domain.1 hx with h | h | h <;> constructor <;> intro e <;> linarith [h.1, h.2]

theorem swap_mem {x : Plane} (hx : x ∈ domain) : swap x ∈ domain := by
  refine mem_domain.2 ?_
  rcases mem_domain.1 hx with h | h | h
  · exact Or.inl (by rw [swap, if_pos (by linarith)]; exact h)
  · refine Or.inr (Or.inr ?_)
    rw [swap, if_neg (by linarith), if_pos (by linarith), PiLp.add_apply, shift_apply]
    constructor <;> linarith
  · refine Or.inr (Or.inl ?_)
    rw [swap, if_neg (by linarith), if_neg (by linarith), PiLp.sub_apply, shift_apply]
    constructor <;> linarith

theorem swap_swap {x : Plane} (hx : x ∈ domain) : swap (swap x) = x := by
  rcases mem_domain.1 hx with h | h | h
  · simp only [swap, if_pos (show x 0 < 3 / 2 by linarith)]
  · have h1 : ¬ x 0 + 3 < 3 / 2 := by linarith
    have h2 : ¬ x 0 + 3 < 9 / 2 := by linarith
    simp [swap, if_neg (show ¬ x 0 < 3 / 2 by linarith), if_pos (show x 0 < 9 / 2 by linarith),
      shift_apply, h1, h2]
  · have h1 : ¬ x 0 - 3 < 3 / 2 := by linarith
    have h2 : x 0 - 3 < 9 / 2 := by linarith
    simp [swap, if_neg (show ¬ x 0 < 3 / 2 by linarith),
      if_neg (show ¬ x 0 < 9 / 2 by linarith), shift_apply, h1, h2]

theorem logs_swap {x : Plane} (hx : x ∈ domain) : logs (swap x) = logs x := by
  rcases mem_domain.1 hx with h | h | h
  · rw [swap, if_pos (by linarith)]
  · have h1 : ¬ x 0 + 3 < 9 / 2 := by linarith
    simp [swap, logs, if_neg (show ¬ x 0 < 3 / 2 by linarith),
      if_pos (show x 0 < 9 / 2 by linarith), shift_apply, h1]
  · have h1 : x 0 - 3 < 9 / 2 := by linarith
    simp [swap, logs, if_neg (show ¬ x 0 < 3 / 2 by linarith),
      if_neg (show ¬ x 0 < 9 / 2 by linarith), shift_apply, h1]

theorem eq_swap {x y : Plane} (h : logs x = logs y) :
    y = x ∨ y = swap x := by
  have h0 := congrArg (fun z : Plane => z 0) h
  by_cases a : x 0 < 9 / 2 <;> by_cases b : y 0 < 9 / 2 <;>
    simp only [logs, a, b, if_true, if_false] at h h0
  · exact Or.inl h.symm
  · refine Or.inr ?_
    simp only [PiLp.sub_apply, shift_apply] at h0
    rw [swap, if_neg (by linarith), if_pos a, h, sub_add_cancel]
  · refine Or.inr ?_
    simp only [PiLp.sub_apply, shift_apply] at h0
    rw [swap, if_neg (by linarith), if_neg a, h]
  · exact Or.inl (sub_left_injective h.symm)

theorem eventually_id : ∀ᶠ x in 𝓝 (0 : Plane), logs x = x ∧ swap x = x := by
  filter_upwards [continuous_fst.continuousAt.eventually_mem (isOpen_Iio.mem_nhds
    (show (0 : Plane) 0 ∈ Set.Iio (1 : ℝ) by simp))] with x hx
  have hx' : x 0 < 1 := hx
  exact ⟨if_pos (by linarith), if_pos (by linarith)⟩

theorem fderiv_logs : DifferentiableAt ℝ logs 0 ∧ Function.Bijective (fderiv ℝ logs 0) := by
  have e : logs =ᶠ[𝓝 0] id := eventually_id.mono fun _ h => h.1
  refine ⟨differentiableAt_id.congr_of_eventuallyEq e, ?_⟩
  rw [e.fderiv_eq, fderiv_id]
  exact Function.bijective_id

theorem fderiv_swap : fderiv ℝ swap 0 = fderiv ℝ (id : Plane → Plane) 0 :=
  Filter.EventuallyEq.fderiv_eq (eventually_id.mono fun _ h => h.2)

theorem contDiffOn_swap : ContDiffOn ℝ ∞ swap (domain : Set Plane) := by
  intro x hx
  obtain ⟨h9, h3⟩ := ne_middle hx
  refine ContDiffAt.contDiffWithinAt ?_
  rcases lt_or_gt_of_ne h3 with a | a
  · exact contDiffAt_id.congr_of_eventuallyEq ((continuous_fst.continuousAt.eventually_mem
      (isOpen_Iio.mem_nhds a)).mono fun y hy => if_pos hy)
  · rcases lt_or_gt_of_ne h9 with b | b
    · exact (contDiffAt_id.add (contDiffAt_const (c := shift))).congr_of_eventuallyEq
        ((continuous_fst.continuousAt.eventually_mem
          (isOpen_Ioo.mem_nhds (⟨a, b⟩ : x 0 ∈ Set.Ioo (3 / 2 : ℝ) (9 / 2)))).mono
          fun y hy => (if_neg (not_lt.2 hy.1.le)).trans (if_pos hy.2))
    · exact (contDiffAt_id.sub (contDiffAt_const (c := shift))).congr_of_eventuallyEq
        ((continuous_fst.continuousAt.eventually_mem (isOpen_Ioi.mem_nhds b)).mono fun y hy =>
          (if_neg (by have : (9 / 2 : ℝ) < y 0 := hy; linarith)).trans
            (if_neg (not_lt.2 (le_of_lt hy))))

theorem contMDiffOn_rep (γ : Z2) :
    ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) ∞ (fun q => rep (logs q) γ) (domain : Set Plane) := by
  intro x hx
  refine (TorusLog.contMDiffAt_rep ?_ γ).contMDiffWithinAt
  rcases lt_or_gt_of_ne (ne_middle hx).1 with a | a
  · exact contDiffAt_id.congr_of_eventuallyEq ((continuous_fst.continuousAt.eventually_mem
      (isOpen_Iio.mem_nhds a)).mono fun y hy => if_pos hy)
  · exact (contDiffAt_id.sub (contDiffAt_const (c := shift))).congr_of_eventuallyEq
      ((continuous_fst.continuousAt.eventually_mem (isOpen_Ioi.mem_nhds a)).mono fun y hy =>
        if_neg (not_lt.2 (le_of_lt hy)))

theorem isOpen_image {O : Set Plane} (hO : IsOpen O) (hOD : O ⊆ (domain : Set Plane)) :
    IsOpen[homConjTopology Z2 ℝˣ] ((fun q => HomConj.mk (rep (logs q))) '' O) := by
  have e : logs '' O = (O ∩ {x | x 0 < 9 / 2}) ∪ (· - shift) '' (O ∩ {x | 9 / 2 < x 0}) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases lt_or_gt_of_ne (ne_middle (hOD hx)).1 with a | a
      · exact Or.inl (by rw [logs, if_pos a]; exact ⟨hx, a⟩)
      · exact Or.inr ⟨x, ⟨hx, a⟩, (if_neg (not_lt.2 a.le)).symm⟩
    · rintro (⟨hz, a⟩ | ⟨x, ⟨hx, a⟩, rfl⟩)
      · exact ⟨z, hz, if_pos a⟩
      · exact ⟨x, hx, if_neg (not_lt.2 (le_of_lt a))⟩
  have h : IsOpen (logs '' O) := by
    rw [e]
    exact (hO.inter (isOpen_lt continuous_fst continuous_const)).union
      ((Homeomorph.subRight shift).isOpenMap _
          (hO.inter (isOpen_lt continuous_const continuous_fst)))
  have h' := TorusLog.isOpen_image_mk_rep h
  rwa [Set.image_image] at h'

theorem exists_lift (τ : Plane → (Z2 →* ℝˣ)) (y : Plane)
    (hτ : ∀ γ, ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) ∞ (fun w => τ w γ) y)
    {q : Plane} (hq : q ∈ domain) (hy : HomConj.mk (τ y) = HomConj.mk (rep (logs q))) :
    ∃ s : Plane → Plane, ContDiffAt ℝ ∞ s y ∧ s y = q ∧
      ∀ᶠ w in 𝓝 y, s w ∈ domain ∧ HomConj.mk (τ w) = HomConj.mk (rep (logs (s w))) := by
  rcases lt_or_gt_of_ne (ne_middle hq).1 with a | a
  · exact TorusLog.exists_lift_rep (f := logs) (g := fun z => z) (fun z => z) contDiff_id (if_pos a)
      domain.isOpen hq
      ((continuous_fst.continuousAt.eventually_mem (isOpen_Iio.mem_nhds a)).mono
        fun z hz => (if_pos hz).symm) (fun _ => rfl) τ y hτ hy
  · exact TorusLog.exists_lift_rep (f := logs) (g := fun z => z - shift) (fun z => z + shift)
      (contDiff_id.add contDiff_const) (by rw [logs, if_neg (not_lt.2 a.le), sub_add_cancel])
      domain.isOpen hq
      ((continuous_fst.continuousAt.eventually_mem (isOpen_Ioi.mem_nhds a)).mono
        fun z hz => (if_neg (not_lt.2 (le_of_lt hz))).symm)
      (fun z => add_sub_cancel_right z shift) τ y hτ hy

/-- The action of the units: the negative ones exchange the strips. -/
def act (h : ℝˣ) (x : Plane) : Plane := if (h : ℝ) < 0 then swap x else x

theorem act_mul (h k : ℝˣ) {x : Plane} (hx : x ∈ domain) : act (h * k) x = act h (act k x) := by
  rcases lt_or_gt_of_ne h.ne_zero with a | a <;> rcases lt_or_gt_of_ne k.ne_zero with b | b
  · rw [act, Units.val_mul, if_neg (not_lt.2 (mul_pos_of_neg_of_neg a b).le), act, act, if_pos a,
      if_pos b, swap_swap hx]
  · rw [act, Units.val_mul, if_pos (mul_neg_of_neg_of_pos a b), act, act, if_pos a,
      if_neg (not_lt.2 b.le)]
  · rw [act, Units.val_mul, if_pos (mul_neg_of_pos_of_neg a b), act, act, if_neg (not_lt.2 a.le),
      if_pos b]
  · rw [act, Units.val_mul, if_neg (not_lt.2 (mul_pos a b).le), act, act, if_neg (not_lt.2 a.le),
      if_neg (not_lt.2 b.le)]

theorem mk_eq_mk_iff {x y : Plane} (hx : x ∈ domain) (hy : y ∈ domain) :
    HomConj.mk (rep (logs x)) = HomConj.mk (rep (logs y)) ↔ ∃ h, act h x = y := by
  rw [TorusLog.mk_rep_eq_iff]
  constructor
  · intro e
    rcases eq_swap e with rfl | rfl
    · exact ⟨1, if_neg (by simp)⟩
    · exact ⟨-1, if_pos (by simp)⟩
  · rintro ⟨h, rfl⟩
    rw [act]
    split <;> simp [logs_swap hx]

theorem act_action (h : ℝˣ) : Set.MapsTo (act h) (domain : Set Plane) domain ∧
    ContDiffOn ℝ ∞ (act h) (domain : Set Plane) ∧ act h 0 = 0 := by
  by_cases a : (h : ℝ) < 0
  · rw [show act h = swap from funext fun x => if_pos a]
    exact ⟨fun x hx => swap_mem hx, contDiffOn_swap, eventually_id.self_of_nhds.2⟩
  · rw [show act h = id from funext fun x => if_neg a]
    exact ⟨fun x hx => hx, contDiffOn_id, rfl⟩

theorem fderiv_act (h : ℝˣ) : fderiv ℝ (act h) 0 = fderiv ℝ (id : Plane → Plane) 0 := by
  by_cases a : (h : ℝ) < 0
  · rw [show act h = swap from funext fun x => if_pos a, fderiv_swap]
  · rw [show act h = id from funext fun x => if_neg a]

/-- A point of the middle strip, which `-1` moves. -/
theorem act_neg_one_ne :
    (EuclideanSpace.single 0 3 : Plane) ∈ domain ∧
      act (-1) (EuclideanSpace.single 0 3) ≠ EuclideanSpace.single 0 3 := by
  refine ⟨mem_domain.2 (Or.inr (Or.inl (by norm_num))), ?_⟩
  rw [act, if_pos (by simp), swap, if_neg (by norm_num), if_pos (by norm_num)]
  intro h
  simpa [shift] using congrArg (fun z : Plane => z 0) h

end Goldman.SwappedSheets

end
