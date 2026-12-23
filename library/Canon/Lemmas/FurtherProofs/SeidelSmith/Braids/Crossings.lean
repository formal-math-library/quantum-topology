import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.BraidLoops
import Canon.Lemmas.FurtherProofs.SeidelSmith.MotionClasses
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# Crossings of neighbouring points

A smooth centred loop at increasing real points in which only two neighbours change their order
represents Artin's generator or its inverse, according to the side on which they pass.  No angles
are needed: the tuples in which the other points keep their order and the two neighbours pass on
the given side form a star-shaped set.

## Main results

* `SeidelSmith.homotopic_of_contractibleSpace`: motions in a contractible set of tuples.
* `SeidelSmith.isBraidLoop_of_crossing`.
-/

open Set Function SymplecticKhovanov Braid UnorderedConfigurationSpace
open scoped ContDiff unitInterval

namespace SeidelSmith

variable {m : ℕ} {μ : Fin m → ℂ} {γ γ' : ℝ → Fin m → ℂ}
  {a b c : UnorderedConfigurationSpace (Fin m) ℂ}

/-- Motions with the same ends in a contractible set of tuples of distinct points have homotopic
traces. -/
theorem homotopic_of_contractibleSpace {S : Set (Fin m → ℂ)} [ContractibleSpace S]
    (hi : ∀ w ∈ S, Injective w) {p q : Path a b} (hp : HasTrace γ p)
    (hq : HasTrace γ' q) (hc : ContinuousOn γ (Icc 0 1)) (hc' : ContinuousOn γ' (Icc 0 1))
    (h : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ S) (h' : ∀ s ∈ Icc (0 : ℝ) 1, γ' s ∈ S)
    (e0 : γ' 0 = γ 0) (e1 : γ' 1 = γ 1) : p.Homotopic q := by
  have l0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have l1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  let P : Path (⟨γ 0, h 0 l0⟩ : S) ⟨γ 1, h 1 l1⟩ :=
    { toFun := fun s => ⟨γ s, h s s.2⟩
      continuous_toFun := (continuousOn_iff_continuous_domRestrict.1 hc).subtype_mk _
      source' := by simp
      target' := by simp }
  let P' : Path (⟨γ 0, h 0 l0⟩ : S) ⟨γ 1, h 1 l1⟩ :=
    { toFun := fun s => ⟨γ' s, h' s s.2⟩
      continuous_toFun := (continuousOn_iff_continuous_domRestrict.1 hc').subtype_mk _
      source' := by simp [e0]
      target' := by simp [e1] }
  obtain ⟨K⟩ := SimplyConnectedSpace.paths_homotopic P P'
  let π : ℝ → I := projIcc 0 1 zero_le_one
  have hπ : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), π s = ⟨s, hs⟩ := fun s hs => projIcc_of_mem _ hs
  refine homotopic_of_deformation hp hq (H := fun x => (K (π x.1, π x.2)).1) ?_ ?_ ?_ ?_ ?_ ?_
  · exact continuous_subtype_val.comp (K.continuous.comp
      ((continuous_projIcc.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd)))
  · exact fun r _ s _ => hi _ (K _).2
  · intro s hs
    rw [show π (0, s).1 = 0 from projIcc_left _, hπ _ hs, K.apply_zero]
    rfl
  · intro s hs
    rw [show π (1, s).1 = 1 from projIcc_right _, hπ _ hs, K.apply_one]
    rfl
  · intro r _
    rw [show π (r, 0).2 = 0 from projIcc_left _, K.source]
  · intro r _
    rw [show π (r, 1).2 = 1 from projIcc_right _, K.target]

/-- Two motions, one after the other. -/
noncomputable def joinMotion (γ γ' : ℝ → Fin m → ℂ) (s : ℝ) : Fin m → ℂ :=
  if s ≤ 1 / 2 then γ (2 * s) else γ' (2 * s - 1)

theorem hasTrace_joinMotion {p : Path a b} {q : Path b c} (hp : HasTrace γ p)
    (hq : HasTrace γ' q) : HasTrace (joinMotion γ γ') (p.trans q) := by
  intro s
  rw [Path.trans_apply, joinMotion]
  split_ifs with h
  · exact hp ⟨2 * s, _⟩
  · exact hq ⟨2 * s - 1, _⟩

theorem continuousOn_joinMotion (h : ContinuousOn γ (Icc 0 1)) (h' : ContinuousOn γ' (Icc 0 1))
    (e : γ' 0 = γ 1) : ContinuousOn (joinMotion γ γ') (Icc 0 1) := by
  refine ContinuousOn.if (p := fun s : ℝ => s ≤ 1 / 2) ?_ ?_ ?_
  · rintro s ⟨-, hs⟩
    have : s = 1 / 2 := by
      rw [show {a : ℝ | a ≤ 1 / 2} = Iic (1 / 2) from rfl, frontier_Iic] at hs
      exact hs
    subst this
    norm_num [e]
  · refine h.comp (by fun_prop) ?_
    rintro s ⟨hs, h2⟩
    rw [show {a : ℝ | a ≤ 1 / 2} = Iic (1 / 2) from rfl, closure_Iic] at h2
    simp only [mem_Icc, mem_Iic] at hs h2 ⊢
    constructor <;> linarith
  · refine h'.comp (by fun_prop) ?_
    rintro s ⟨hs, h2⟩
    rw [show {a : ℝ | ¬ a ≤ 1 / 2} = Ioi (1 / 2) from by ext; simp, closure_Ioi] at h2
    simp only [mem_Icc, mem_Ici] at hs h2 ⊢
    constructor <;> linarith

theorem joinMotion_mem {S : Set (Fin m → ℂ)} (h : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ S)
    (h' : ∀ s ∈ Icc (0 : ℝ) 1, γ' s ∈ S) : ∀ s ∈ Icc (0 : ℝ) 1, joinMotion γ γ' s ∈ S := by
  intro s hs
  rw [joinMotion]
  split_ifs with h2
  · exact h _ ⟨by linarith [hs.1], by linarith⟩
  · exact h' _ ⟨by linarith, by linarith [hs.2]⟩

/-- The tuples in which all points keep their order but two, which may pass each other on one
side: the first one above the second one if `b` is true. -/
def crossingTuples (i j : Fin m) (b : Bool) : Set (Fin m → ℂ) :=
  {z | (∀ k l : Fin m, k < l → ¬(k = i ∧ l = j) → (z k).re < (z l).re) ∧
    ((z i).re = (z j).re → if b then (z j).im < (z i).im else (z i).im < (z j).im)}

theorem injective_of_mem_crossingTuples {i j : Fin m} {b : Bool} {z : Fin m → ℂ}
    (h : z ∈ crossingTuples i j b) : Injective z := by
  have key : ∀ k l : Fin m, k < l → z k ≠ z l := by
    intro k l hkl e
    by_cases hij : k = i ∧ l = j
    · obtain ⟨rfl, rfl⟩ := hij
      have := h.2 (by rw [e])
      rw [e] at this
      split_ifs at this <;> exact lt_irrefl _ this
    · exact absurd (h.1 k l hkl hij) (by rw [e]; exact lt_irrefl _)
  intro k l e
  rcases lt_trichotomy k l with hkl | hkl | hkl
  · exact (key k l hkl e).elim
  · exact hkl
  · exact (key l k hkl e.symm).elim

/-- The middle of the set of tuples with a crossing. -/
noncomputable def crossingCentre (i j : Fin m) (b : Bool) (k : Fin m) : ℂ :=
  if k = i then ⟨i.val + 1 / 2, if b then 1 else -1⟩
  else if k = j then ⟨i.val + 1 / 2, if b then -1 else 1⟩ else k.val

theorem crossingCentre_mem {i j : Fin m} (hij : i.val + 1 = j.val) (b : Bool) :
    crossingCentre i j b ∈ crossingTuples i j b := by
  have hne : j ≠ i := fun h => by rw [h] at hij; omega
  refine ⟨fun k l hkl h => ?_, fun _ => ?_⟩
  · have hkl' : k.val < l.val := hkl
    have hk : k.val + 1 ≤ l.val := hkl
    have hk' : (k.val : ℝ) + 1 ≤ l.val := by exact_mod_cast hk
    have hij' : (i.val : ℝ) + 1 = j.val := by exact_mod_cast hij
    simp only [crossingCentre]
    split_ifs
    all_goals simp only [Complex.natCast_re]
    all_goals subst_vars
    all_goals first | exact absurd ⟨rfl, rfl⟩ h | linarith
  · simp only [crossingCentre, if_pos, if_neg hne]
    cases b <;> norm_num

theorem starConvex_crossingTuples {i j : Fin m} (hij : i.val + 1 = j.val) (b : Bool) :
    StarConvex ℝ (crossingCentre i j b) (crossingTuples i j b) := by
  have hc := crossingCentre_mem hij b
  have hne : j ≠ i := fun h => by rw [h] at hij; omega
  intro z hz p q hp hq hpq
  have lt : ∀ {x y x' y' : ℝ}, x < y → x' < y' → p * x + q * x' < p * y + q * y' := by
    intro x y x' y' h h'
    rcases hp.eq_or_lt with rfl | hp'
    · have : q = 1 := by linarith
      subst this
      linarith
    · have h1 := mul_lt_mul_of_pos_left h hp'
      have h2 := mul_le_mul_of_nonneg_left h'.le hq
      linarith
  refine ⟨fun k l hkl h => ?_, fun e => ?_⟩
  · simpa using lt (hc.1 k l hkl h) (hz.1 k l hkl h)
  · have e' : q * (z i).re = q * (z j).re := by
      simpa [crossingCentre, hne] using e
    rcases hq.eq_or_lt with rfl | hq'
    · have : p = 1 := by linarith
      subst this
      simpa using hc.2 (by simp [crossingCentre, hne])
    · have h1 := hc.2 (by simp [crossingCentre, hne])
      have h2 := hz.2 (mul_left_cancel₀ hq'.ne' e')
      cases b
      · simpa using lt (by simpa using h1) (by simpa using h2)
      · simpa using lt (by simpa using h1) (by simpa using h2)

/-- Exchanging the numbers of the two points exchanges the sides. -/
theorem comp_swap_mem {i j : Fin m} (hij : i.val + 1 = j.val) {b : Bool} {z : Fin m → ℂ}
    (h : z ∈ crossingTuples i j b) : z ∘ Equiv.swap i j ∈ crossingTuples i j (!b) := by
  refine ⟨fun k l hkl hn => h.1 _ _ ?_ ?_, fun e => ?_⟩
  · have hkl' : k.val < l.val := hkl
    rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
    simp only [Fin.ext_iff, Fin.lt_def] at hn ⊢
    split_ifs <;> omega
  · rintro ⟨h1, h2⟩
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at h1
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at h2
    subst h1 h2
    have : k.val < l.val := hkl
    omega
  · have := h.2 (by simpa using e.symm)
    cases b <;> simpa using this

/-- Tuples in order have no crossing. -/
theorem mem_crossingTuples_of_lt {i j : Fin m} (hij : i.val + 1 = j.val) (b : Bool)
    {z : Fin m → ℂ} (h : ∀ k l, k < l → (z k).re < (z l).re) : z ∈ crossingTuples i j b :=
  ⟨fun k l hkl _ => h k l hkl, fun e => absurd (h i j (Fin.lt_def.2 (by omega)))
    (by rw [e]; exact lt_irrefl _)⟩

/-- If two neighbours stay between their places and the other points rest, the order of the other
points is kept. -/
theorem mem_crossingTuples_of_rest {i j : Fin m} (hij : i.val + 1 = j.val) {b : Bool}
    {t : Fin m → ℝ} (ht : StrictMono t) {z : Fin m → ℂ}
    (hz : ∀ k, k ≠ i → k ≠ j → (z k).re = t k)
    (h : ∀ k, k = i ∨ k = j → t i ≤ (z k).re ∧ (z k).re ≤ t j)
    (hs : (z i).re = (z j).re → if b then (z j).im < (z i).im else (z i).im < (z j).im) :
    z ∈ crossingTuples i j b := by
  refine ⟨fun k l hkl hn => ?_, hs⟩
  have hkl' : k.val < l.val := hkl
  by_cases hk' : k = i ∨ k = j <;> by_cases hl' : l = i ∨ l = j
  · rcases hk' with rfl | rfl <;> rcases hl' with rfl | rfl
    · exact absurd hkl (lt_irrefl _)
    · exact absurd ⟨rfl, rfl⟩ hn
    · omega
    · exact absurd hkl (lt_irrefl _)
  · obtain ⟨l1, l2⟩ := not_or.1 hl'
    have h1 : l.val ≠ i.val := fun e => l1 (Fin.ext e)
    have h2 : l.val ≠ j.val := fun e => l2 (Fin.ext e)
    have : j < l := Fin.lt_def.2 (by rcases hk' with rfl | rfl <;> omega)
    rw [hz l l1 l2]
    exact (h k hk').2.trans_lt (ht this)
  · obtain ⟨k1, k2⟩ := not_or.1 hk'
    have h1 : k.val ≠ i.val := fun e => k1 (Fin.ext e)
    have : k < i := Fin.lt_def.2 (by rcases hl' with rfl | rfl <;> omega)
    rw [hz k k1 k2]
    exact (ht this).trans_le (h l hl').1
  · obtain ⟨l1, l2⟩ := not_or.1 hl'
    obtain ⟨k1, k2⟩ := not_or.1 hk'
    rw [hz k k1 k2, hz l l1 l2]
    exact ht hkl

/-- In the middle of a half turn the sine is positive. -/
theorem sin_pos_of_cos_eq_zero {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : Real.cos (Real.pi * s) = 0) : 0 < Real.sin (Real.pi * s) := by
  have s0 : 0 ≤ Real.sin (Real.pi * s) := Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le hs.1) (mul_le_of_le_one_right Real.pi_pos.le hs.2)
  refine lt_of_le_of_ne s0 fun e => ?_
  have := Real.sin_sq_add_cos_sq (Real.pi * s)
  rw [h, ← e] at this
  norm_num at this

/-- The counterclockwise half twist of two neighbours passes the first one below the second. -/
theorem halfTwistPoints_mem {i j : Fin m} (hij : i.val + 1 = j.val) (h : i.val < m - 1) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : halfTwistPoints ⟨i.val, h⟩ s ∈ crossingTuples i j false := by
  have hne : j ≠ i := fun h => by rw [h] at hij; omega
  have e : ((Real.pi : ℂ) * s * Complex.I) = ((Real.pi * s : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hi : halfTwistPoints ⟨i.val, h⟩ s i =
      ⟨i.val + 3 / 2 - Real.cos (Real.pi * s) / 2, -(Real.sin (Real.pi * s) / 2)⟩ := by
    apply Complex.ext <;>
      simp [halfTwistPoints, e, slot, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;>
      ring
  have hj : halfTwistPoints ⟨i.val, h⟩ s j =
      ⟨i.val + 3 / 2 + Real.cos (Real.pi * s) / 2, Real.sin (Real.pi * s) / 2⟩ := by
    apply Complex.ext <;>
      simp [halfTwistPoints, e, slot, hij.symm, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im] <;>
      ring
  have c1 := Real.neg_one_le_cos (Real.pi * s)
  have c2 := Real.cos_le_one (Real.pi * s)
  have hij' : (i.val : ℝ) + 1 = j.val := by exact_mod_cast hij
  refine mem_crossingTuples_of_rest hij (t := fun k => (k.val : ℝ) + 1)
    (fun k l hkl => by simpa using hkl) (fun k h1 h2 => ?_) ?_ fun he => ?_
  · have h1' : k.val ≠ i.val := fun e => h1 (Fin.ext e)
    have h2' : k.val ≠ i.val + 1 := fun e => h2 (Fin.ext (e.trans hij))
    simp [halfTwistPoints, h1', h2', slot]
  · rintro k (rfl | rfl)
    · rw [hi]
      constructor <;> simp only <;> linarith
    · rw [hj]
      constructor <;> simp only <;> linarith
  · rw [hi, hj] at he ⊢
    have c0 : Real.cos (Real.pi * s) = 0 := by simp only at he; linarith
    have := sin_pos_of_cos_eq_zero hs c0
    simp only [Bool.false_eq_true, if_false]
    linarith

open CategoryTheory in
/-- A loop that is a conjugate of another one, with the path on the other side. -/
theorem homotopic_conj_of_trans {X : Type*} [TopologicalSpace X] {x y : X} {s : Path x y}
    {p : Path x x} {q : Path y y} (h : (p.trans s).Homotopic (s.trans q)) :
    (s.symm.trans (p.trans s)).Homotopic q := by
  let S : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y := Path.Homotopic.Quotient.mk s
  let P : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk x := Path.Homotopic.Quotient.mk p
  let Q : FundamentalGroupoid.mk y ⟶ FundamentalGroupoid.mk y := Path.Homotopic.Quotient.mk q
  have e : P ≫ S = S ≫ Q := Path.Homotopic.Quotient.eq.2 h
  have key : Groupoid.inv S ≫ P ≫ S = Q := by simp [e]
  exact Path.Homotopic.Quotient.eq.1 key

/-- Loops with homotopic traces represent the same braid. -/
theorem isBraidLoop_of_homotopic {m : ℕ} {t : Fin m → ℝ} {β : BraidGroup m}
    {γ γ' : ℝ → Fin m → ℂ} {a : UnorderedConfigurationSpace (Fin m) ℂ} (h : IsBraidLoop t β γ)
    (h' : IsCentredLoop (fun k => (t k : ℂ)) γ') {p p' : Path a a} (hp : HasTrace γ p)
    (hp' : HasTrace γ' p') (H : p'.Homotopic p) : IsBraidLoop t β γ' := by
  obtain ⟨-, b, q, seg, w, hq, hs, hw, K⟩ := h
  obtain rfl : b = a := by
    have h1 := hp 0
    have h2 := hq.hasTrace 0
    rw [p.source] at h1
    rw [q.source] at h2
    exact eq_of_isConfigurationOf h2 h1
  obtain rfl := eq_of_hasTrace hq.hasTrace hp
  exact ⟨h', b, p', seg, w, hp'.isTraceOf h'.1.continuous.continuousOn, hs, hw, H.trans K⟩

/-- **A crossing is a generator.**  If in a smooth centred loop at increasing real points only the
points of index `j` and `j + 1` change their order, the first passing above the second, the loop
represents Artin's generator; if it passes below, its inverse. -/
theorem isBraidLoop_of_crossing {m : ℕ} {t : Fin m → ℝ} (ht : StrictMono t) {γ : ℝ → Fin m → ℂ}
    (hγ : IsCentredLoop (fun k => (t k : ℂ)) γ) {i j : Fin m} (hij : i.val + 1 = j.val) (b : Bool)
    (h1 : (γ 1 j).re < (γ 1 i).re)
    (hre : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k l : Fin m, k < l → ¬(k = i ∧ l = j) →
      (γ s k).re < (γ s l).re)
    (him : ∀ s ∈ Icc (0 : ℝ) 1, (γ s i).re = (γ s j).re →
      if b then (γ s j).im < (γ s i).im else (γ s i).im < (γ s j).im) :
    IsBraidLoop t (BraidGroup.mk m (FreeGroup.mk [(⟨i.val, by omega⟩, b)])) γ := by
  have ha := isConfigurationOf_real ht
  obtain ⟨seg, hs⟩ := exists_segment ht ha
  obtain ⟨p, hp⟩ := exists_hasTrace_loop hγ ha
  refine (isBraidLoop_iff hγ hp hs _).2 (homotopic_conj_of_trans ?_)
  have hi' : i.val < m - 1 := by omega
  let τ := Equiv.swap i j
  let ν : ℝ → Fin m → ℂ := fun s k => (1 - (s : ℂ)) * t k + (s : ℂ) * (k.val + 1)
  have hν : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k l, k < l → (ν s k).re < (ν s l).re := by
    intro s hs k l hkl
    have h1 := ht hkl
    have h2 : (k.val : ℝ) < l.val := by exact_mod_cast hkl
    have e : ∀ k, (ν s k).re = (1 - s) * t k + s * (k.val + 1) := fun k => by simp [ν]
    rw [e, e]
    rcases hs.1.eq_or_lt with rfl | h0
    · simpa using h1
    · have h3 := mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 hs.2)
      have h4 := mul_lt_mul_of_pos_left (add_lt_add_left h2 1) h0
      linarith
  have hνc : Continuous ν := by fun_prop
  have e1 : γ 1 = fun k => (t (τ k) : ℂ) := by
    have l1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hr : range (γ 1 ∘ τ) = range fun k => (t k : ℂ) :=
      (EquivLike.range_comp _ τ).trans hγ.2.2.1
    have hm : ∀ k, ((γ 1 ∘ τ) k).re = (γ 1 ∘ τ) k := fun k => by
      obtain ⟨l, hl⟩ : (γ 1 ∘ τ) k ∈ range fun k => (t k : ℂ) := hr ▸ mem_range_self k
      rw [← hl, Complex.ofReal_re]
    have hmono : StrictMono fun k => ((γ 1 ∘ τ) k).re := by
      intro k l hkl
      by_cases h : k = i ∧ l = j
      · obtain ⟨rfl, rfl⟩ := h
        simpa [τ] using h1
      · exact (comp_swap_mem hij (b := b) ⟨hre 1 l1, him 1 l1⟩).1 k l hkl h
    have e : (fun k => ((γ 1 ∘ τ) k).re) = t := by
      refine (hmono.range_inj ht).1 ?_
      have := congrArg (fun S => Complex.re '' S) hr
      simpa [← range_comp, comp_def] using this
    funext k
    have h2 := hm (τ k)
    rw [congrFun e (τ k)] at h2
    simpa [τ] using h2.symm
  let X : Path (planeBase m) (planeBase m) :=
    if b then (halfTwistLoop ⟨i.val, hi'⟩).symm else halfTwistLoop ⟨i.val, hi'⟩
  let T : ℝ → Fin m → ℂ := fun s => if b then halfTwistPoints ⟨i.val, hi'⟩ (1 - s) ∘ τ else
    halfTwistPoints ⟨i.val, hi'⟩ s
  have hT : HasTrace T X := by
    cases b
    · exact fun s => ⟨halfTwistPoints_injective _ s, rfl⟩
    · refine hasTrace_comp_perm (γ := fun s => halfTwistPoints ⟨i.val, hi'⟩ (1 - s))
        (fun s => ?_) τ
      exact ⟨halfTwistPoints_injective _ _, rfl⟩
  have h0 : halfTwistPoints ⟨i.val, hi'⟩ 0 = fun k : Fin m => (k.val + 1 : ℂ) := by
    funext k
    simp only [halfTwistPoints, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, slot]
    split_ifs with h h'
    · rw [h]; ring
    · rw [h']; push_cast; ring
    · rfl
  have h2 : halfTwistPoints ⟨i.val, hi'⟩ 1 ∘ τ = fun k : Fin m => (k.val + 1 : ℂ) := by
    funext k
    rcases eq_or_ne k i with rfl | h1
    · simp [halfTwistPoints, τ, ← hij, slot, Complex.exp_pi_mul_I]
    rcases eq_or_ne k j with rfl | h2
    · simp [halfTwistPoints, τ, ← hij, slot, Complex.exp_pi_mul_I]
      ring
    have h1' : k.val ≠ i.val := fun e => h1 (Fin.ext e)
    have h2' : k.val ≠ i.val + 1 := fun e => h2 (Fin.ext (e.trans hij))
    simp [halfTwistPoints, τ, Equiv.swap_apply_of_ne_of_ne h1 h2, h1', h2', slot]
  have h2' : halfTwistPoints ⟨i.val, hi'⟩ 1 = fun k => ((τ k).val + 1 : ℂ) := by
    funext k
    simpa [τ] using congrFun h2 (τ k)
  have hTc : Continuous T := by
    have h : Continuous (halfTwistPoints (n := m) ⟨i.val, hi'⟩) := by
      refine continuous_pi fun k => ?_
      unfold halfTwistPoints
      split_ifs <;> fun_prop
    cases b
    · exact h
    · exact continuous_pi fun k => (continuous_apply (τ k)).comp (h.comp (by fun_prop))
  have hTm : ∀ s ∈ Icc (0 : ℝ) 1, T s ∈ crossingTuples i j b := by
    intro s hs
    cases b
    · exact halfTwistPoints_mem hij hi' hs
    · exact comp_swap_mem hij (halfTwistPoints_mem hij hi' ⟨by linarith [hs.2], by linarith [hs.1]⟩)
  have hX : (seg.trans X).Homotopic (seg.trans (wordLoop [(⟨i.val, hi'⟩, b)])) :=
    (Path.Homotopic.refl seg).hcomp ⟨(Path.Homotopy.reflTrans X).symm⟩
  refine Path.Homotopic.trans ?_ hX
  have := (starConvex_crossingTuples hij b).contractibleSpace ⟨_, crossingCentre_mem hij b⟩
  refine homotopic_of_contractibleSpace (fun w hw => injective_of_mem_crossingTuples hw)
    (hasTrace_joinMotion hp (hasTrace_comp_perm hs τ)) (hasTrace_joinMotion hs hT)
    (continuousOn_joinMotion hγ.1.continuous.continuousOn ?_ ?_)
    (continuousOn_joinMotion hνc.continuousOn hTc.continuousOn ?_)
    (joinMotion_mem (fun s hs => ⟨hre s hs, him s hs⟩) fun s hs => ?_)
    (joinMotion_mem (fun s hs => mem_crossingTuples_of_lt hij b (hν s hs)) hTm) ?_ ?_
  · exact (continuous_pi fun k => (continuous_apply (τ k)).comp hνc).continuousOn
  · simp [e1, comp_def]
  · cases b
    · simp [T, h0]
    · simp [T, h2]
  · simpa using comp_swap_mem hij (b := !b) (mem_crossingTuples_of_lt hij _ (hν s hs))
  · simp [joinMotion, hγ.2.1]
  · cases b
    · norm_num [joinMotion, T, ν, h2', comp_def]
    · norm_num [joinMotion, T, ν, h0, comp_def]

end SeidelSmith
