/-
The discs of the torus on the circles of a thin triple.
-/
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Orbits
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.ThinCircles

/-!
# Simple discs of the torus

On the marked circles of a thin triple every holomorphic disc of the torus on two of the circles is
constant or injective of index one, and up to translation evenly many join two points.

## Main definitions

* `FurtherProofs.NeckTriangles.MarkedCircles.HasSimpleDiscs`: constant or injective discs, evenly
  many of the second kind.

## Main results

* `FurtherProofs.NeckTriangles.hasSimpleDiscs_thinCircles`: the circles of a thin triple.
-/

open Set Metric HeegaardFloer

open scoped Real Manifold

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab FloerAnalysis.OneHandle AngleTorus

namespace MarkedCircles

variable (T : MarkedCircles)

/-- The holomorphic discs of the torus on two of the circles between two points. -/
def discs (i j : Fin 3) (x y : AngleTorus) : Set C(closedBall (0 : ℂ) 1, AngleTorus) :=
  {e | IsWhitneyDisk (range (T.circle i)) (range (T.circle j)) x y e ∧
    ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (diskExtension e) z}

variable {T} in
/-- The translates of a disc. -/
theorem comp_mem_discs {i j : Fin 3} {x y : AngleTorus} {e : C(closedBall (0 : ℂ) 1, AngleTorus)}
    (he : e ∈ T.discs i j x y) {r : ℝ} (hr : |r| < 1) :
    e.comp (diskTranslation r hr) ∈ T.discs i j x y := by
  refine ⟨he.1.comp_diskTranslation hr, fun z hz => ?_⟩
  have hmaps : ∀ w ∈ ball (0 : ℂ) 1, diskTranslationFun r w ∈ ball (0 : ℂ) 1 := fun w hw =>
    mem_ball_zero_iff.2 (norm_diskTranslationFun_lt hr (mem_ball_zero_iff.1 hw))
  refine ((he.2 _ (hmaps z hz)).comp z (hasDerivAt_diskTranslationFun r (one_add_I_mul_ne_zero hr
    (mem_ball_zero_iff.1 hz).le)).differentiableAt.mdifferentiableAt).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  rw [Function.comp_apply, diskExtension, diskExtension, dif_pos (ball_subset_closedBall hw),
    dif_pos (ball_subset_closedBall (hmaps w hw))]
  rfl

/-- Those that are not constant, up to translation. -/
def discOrbits (i j : Fin 3) (x y : AngleTorus) : Set (Set C(closedBall (0 : ℂ) 1, AngleTorus)) :=
  orbits {e ∈ T.discs i j x y | ∃ z w, e z ≠ e w}

/-- Every holomorphic disc of the torus on two of the circles is near the cross and constant or
injective, and evenly many that are not constant join two points. -/
structure HasSimpleDiscs : Prop where
  /-- A disc is near the cross. -/
  mem_crossNbhd : ∀ i j, i < j → ∀ x y, ∀ e ∈ T.discs i j x y, ∀ z, e z ∈ crossNbhd 1
  /-- It is constant, between corners of index zero, or injective, between corners of index one. -/
  constant_or_injective : ∀ i j, i < j → ∀ x y, ∀ e ∈ T.discs i j x y,
    (∀ z w, e z = e w) ∧ T.discIndex i j x y = 0 ∨ Function.Injective e ∧ T.discIndex i j x y = 1
  /-- Finitely many discs join two points. -/
  finite : ∀ i j, i < j → ∀ x y, (T.discOrbits i j x y).Finite
  /-- Their number is even. -/
  even : ∀ i j, i < j → ∀ x y, Even (T.discOrbits i j x y).ncard

end MarkedCircles

variable {h R : ℝ} {q : Fin 3 → ℂ} (h0 : 0 < h) (h1 : h ≤ 1 / 8) (hq : IsThinMarking h q R)

/-- The crossings of the lower and the thin circle are two points. -/
theorem proj_neg_pi_div_two_ne : proj (-(π / 2 : ℝ)) ≠ proj (π / 2 : ℝ) := fun e => by
  have h2 := congrArg (fun q : AngleTorus => ((q.1 : Circle) : ℂ).im) e
  have h3 : ∀ x : ℝ, ((proj x).1 : ℂ).im = Real.sin x := fun x => by
    show (Circle.exp (x : ℂ).re : ℂ).im = _
    rw [Complex.ofReal_re, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  rw [← Complex.ofReal_neg, h3, h3, Real.sin_neg, Real.sin_pi_div_two] at h2
  norm_num at h2

/-- The index of the corners of a thin triple is at least `-1`. -/
theorem neg_one_le_discIndex_thinCircles (i j : Fin 3) (x y : AngleTorus) :
    -1 ≤ (thinCircles h0 h1 hq).discIndex i j x y := by
  unfold thinCircles
  dsimp only
  split_ifs <;> norm_num

/-- Translates have the same corners, and are injective together. -/
theorem corners_of_isTranslate {X : Type*} [TopologicalSpace X] {u v : C(closedBall (0 : ℂ) 1, X)}
    (h : IsTranslate u v) : (v ⟨-Complex.I, by simp⟩ = u ⟨-Complex.I, by simp⟩ ∧
      v ⟨Complex.I, by simp⟩ = u ⟨Complex.I, by simp⟩) ∧
      (Function.Injective u → Function.Injective v) := by
  obtain ⟨c, hc, rfl⟩ := h.exists_eq_comp_diskTranslation
  refine ⟨⟨congrArg u (Subtype.ext ?_), congrArg u (Subtype.ext ?_)⟩, fun hu => hu.comp ?_⟩
  · rw [coe_diskTranslation, diskTranslationFun_neg_I hc]
  · rw [coe_diskTranslation, diskTranslationFun_I hc]
  · refine Function.LeftInverse.injective (g := diskTranslation (-c) (by rwa [abs_neg])) fun z => ?_
    have := diskTranslation_neg_comp (c := -c) (by rwa [abs_neg]) z
    simpa only [neg_neg] using this

/-- **The discs of the circles of a thin triple are simple.** -/
theorem hasSimpleDiscs_thinCircles : (thinCircles h0 h1 hq).HasSimpleDiscs := by
  have hπ := Real.pi_pos
  obtain ⟨e₀, h₀, hd⟩ := exists_thinDiscs h0 (h1.trans (by norm_num))
  -- a disc that is not constant runs from the first crossing to the second one
  have hcase : ∀ {i j}, i < j → ∀ {x y}, ∀ e ∈ (thinCircles h0 h1 hq).discs i j x y,
      (∀ z w, e z = e w) ∧ x = y ∨ (i = 0 ∧ j = 1) ∧ ∃ k, IsTranslate (e₀ k) e ∧
        x = proj (-(π / 2 : ℝ)) ∧ y = proj (π / 2 : ℝ) := by
    intro i j hij x y e ⟨he, hol⟩
    have hx := he.1 ⟨-Complex.I, by simp⟩ rfl
    have hy := he.2.1 ⟨Complex.I, by simp⟩ rfl
    by_cases hj : j = 2
    · subst hj
      have hc := eq_of_thinTriple_upper hij he hol
      exact Or.inl ⟨hc, hx.symm.trans ((hc _ _).trans hy)⟩
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    rcases hd e ⟨⟨x, y, he⟩, hol⟩ with hc | ⟨k, hk⟩
    · exact Or.inl ⟨hc, hx.symm.trans ((hc _ _).trans hy)⟩
    · obtain ⟨⟨hm, hp⟩, -⟩ := corners_of_isTranslate hk
      exact Or.inr ⟨⟨rfl, rfl⟩, k, hk, hx.symm.trans (hm.trans ((h₀ k).1.1 _ rfl)),
        hy.symm.trans (hp.trans ((h₀ k).1.2.1 _ rfl))⟩
  -- so there are none or two
  have hset : ∀ i j, i < j → ∀ x y, (thinCircles h0 h1 hq).discOrbits i j x y = ∅ ∨
      (thinCircles h0 h1 hq).discOrbits i j x y = range fun k => {v | IsTranslate (e₀ k) v} := by
    intro i j hij x y
    refine (eq_empty_or_nonempty _).imp id fun ⟨_, e, ⟨he, z, w, hzw⟩, _⟩ => ?_
    obtain ⟨⟨rfl, rfl⟩, -, -, rfl, rfl⟩ :=
      (hcase hij e he).resolve_left fun hc => hzw (hc.1 z w)
    ext O
    constructor
    · rintro ⟨e, ⟨he, z, w, hzw⟩, rfl⟩
      obtain ⟨-, k, hk, -⟩ := (hcase hij e he).resolve_left fun hc => hzw (hc.1 z w)
      exact ⟨k, hk.setOf_eq.symm⟩
    · rintro ⟨k, rfl⟩
      exact ⟨e₀ k, ⟨⟨(h₀ k).1, (h₀ k).2.1⟩, ⟨1, by simp⟩, ⟨0, by simp⟩, fun h => by
        simpa using congrArg Subtype.val ((h₀ k).2.2.1 h)⟩, rfl⟩
  -- the first disc passes the origin, the second one does not
  have hne : {v | IsTranslate (e₀ 0) v} ≠ {v | IsTranslate (e₀ 1) v} := fun h' => by
    obtain ⟨c, hc, hc'⟩ := (h'.subset (IsTranslate.refl _)).exists_eq_comp_diskTranslation
    obtain ⟨z, hz⟩ : proj 0 ∈ range (e₀ 0) := by
      rw [(h₀ 0).2.2.2]
      exact ⟨0, ⟨by rw [mem_uIcc]; left; constructor <;> simp <;> linarith, by simp⟩, rfl⟩
    obtain ⟨w, hw, hwz⟩ : proj 0 ∈ proj '' graphRegion (fun x => h * thinHeight x) (-(π / 2))
        (-(3 * π / 2)) := by
      rw [show -(3 * π / 2) = ![π / 2, -(3 * π / 2)] 1 from rfl, ← (h₀ 1).2.2.2, ← hz, hc']
      exact mem_range_self _
    have h2 := hw.1
    rw [uIcc_of_ge (by linarith)] at h2
    have h3 : Circle.exp w.re = Circle.exp 0 := congrArg Prod.fst hwz
    have h4 := congrArg (fun q : Circle => (q : ℂ).re) h3
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_zero] at h4
    have h5 : Real.cos w.re ≤ 0 := by
      rw [← Real.cos_neg]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [h2.2]) (by linarith [h2.1])
    linarith
  have hinj : Function.Injective fun k => {v | IsTranslate (e₀ k) v} := fun a b hab => by
    fin_cases a <;> fin_cases b
    exacts [rfl, absurd hab hne, absurd hab.symm hne, rfl]
  have hcross : ∀ {w : ℂ}, w.im ∈ uIcc 0 (h * thinHeight w.re) → proj w ∈ crossNbhd 1 := by
    intro w hw
    have h2 := abs_sub_left_of_mem_uIcc hw
    rw [sub_zero, sub_zero, abs_mul, abs_of_pos h0] at h2
    exact ⟨w, Or.inr (h2.trans_lt (by
      linarith [mul_le_of_le_one_right h0.le (abs_thinHeight_le_one w.re)])), rfl⟩
  refine ⟨fun i j hij x y e he z => ?_, fun i j hij x y e he => ?_, fun i j hij x y => ?_,
    fun i j hij x y => ?_⟩
  · rcases hcase hij e he with ⟨hc, -⟩ | ⟨-, k, hk, -⟩
    · obtain ⟨s, hs⟩ := he.1.2.2.1 ⟨1, by simp⟩ (by simp) (by simp)
      rw [hc z ⟨1, by simp⟩, ← hs, ← Circle.exp_arg s]
      fin_cases i
      · exact ⟨⟨(s : ℂ).arg, 0⟩, Or.inr (by simp), Prod.ext rfl Circle.exp_zero⟩
      · show thinLower h (Circle.exp (s : ℂ).arg) ∈ _
        rw [thinLower_exp]
        exact hcross (by simp)
      · exact absurd hij (Fin.le_last j).not_gt
    · obtain ⟨c, hc, rfl⟩ := hk.exists_eq_comp_diskTranslation
      obtain ⟨w, hw, hwz⟩ := (h₀ k).2.2.2.subset (mem_range_self (diskTranslation c hc z))
      rw [ContinuousMap.comp_apply, ← hwz]
      exact hcross hw.2
  · rcases hcase hij e he with ⟨hc, rfl⟩ | ⟨⟨rfl, rfl⟩, k, hk, rfl, rfl⟩
    · refine Or.inl ⟨hc, ?_⟩
      by_cases h01 : i = 0 ∧ j = 1 <;> simp [thinCircles, h01]
    · refine Or.inr ⟨(corners_of_isTranslate hk).2 (h₀ k).2.2.1, ?_⟩
      have := proj_neg_pi_div_two_ne
      simp only [thinCircles, and_self, if_true, if_neg this, sub_zero]
  · rcases hset i j hij x y with h | h <;> rw [h]
    exacts [finite_empty, finite_range _]
  · rcases hset i j hij x y with h | h <;> rw [h]
    · simp
    · rw [← image_univ, ncard_image_of_injective _ hinj, ncard_univ, Nat.card_eq_fintype_card,
        Fintype.card_fin]
      exact even_two

end FurtherProofs.NeckTriangles

end
