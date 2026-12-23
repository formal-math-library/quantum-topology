/-
The Euler characteristic of the last level of a pair of sheets.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.LevelDisc

/-!
# The level at the end of a pair of sheets

The levels of a pair of transversal sheets are made of parts of the sheets joined at the crossings.
If there are none below a whole number, the Euler characteristic of the first level above it is that
of the parts of the two sheets there, less that of the crossing.

## Main results

* `FurtherTheorems.ZeroSurgery.lift_crossBox`
* `FurtherTheorems.ZeroSurgery.exists_hasEulerChar_lastLevel`
-/

noncomputable section

open Set Metric Function Topology Canon Canon.Sutured Canon.Sutured.Piece
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ ψ : N → ℂ} {v : N → ℝ} {V : Set N} {r : ℝ}

/-- In the box about the crossing the lift is a whole number plus the difference of the turns. -/
theorem lift_crossBox (hd : P.IsLiftedPair φ ψ v V)
    (e : P.crossBox φ ψ r ≃ₜ ↥(P.sheet φ ∩ P.sheet ψ) × ball (0 : ℝ × ℝ) r) (hr : 0 < r)
    (he : ∀ x, ((e x).2 : ℝ × ℝ) = (turn (φ x.1), turn (ψ x.1))) (c : ↥(P.sheet φ ∩ P.sheet ψ)) :
    ∃ n : ℤ, ∀ q : ball (0 : ℝ × ℝ) r,
      v (e.symm (c, q)).1 = n + (q : ℝ × ℝ).1 - (q : ℝ × ℝ).2 := by
  have key (q : ball (0 : ℝ × ℝ) r) : ∃ n : ℤ,
      v (e.symm (c, q)).1 = n + (q : ℝ × ℝ).1 - (q : ℝ × ℝ).2 := by
    set x := e.symm (c, q)
    have hτ : (turn (φ x.1), turn (ψ x.1)) = (q : ℝ × ℝ) := by rw [← he, e.apply_symm_apply]
    have h1 := hd.isSheet_left.norm_eq_one _ x.2.1
    have h2 := hd.isSheet_right.norm_eq_one _ x.2.1
    have h3 := hd.eq x.1 (hd.side_subset x.2.1)
    rw [h1, h2, Complex.ofReal_one, mul_one, mul_one, ← exp_turn h1, ← exp_turn h2,
      ← Circle.coe_mul, ← Circle.exp_add, ← mul_add] at h3
    obtain ⟨n, hn⟩ := exists_int_of_exp_eq (Circle.coe_injective h3)
    refine ⟨-n, ?_⟩
    rw [← hτ, hn]
    push_cast
    ring
  choose n hn using key
  have hnc : Continuous fun q => (n q : ℝ) := by
    have : (fun q => (n q : ℝ)) =
        fun q : ball (0 : ℝ × ℝ) r => v (e.symm (c, q)).1 - (q : ℝ × ℝ).1 + (q : ℝ × ℝ).2 :=
      funext fun q => by rw [hn q]; ring
    rw [this]
    exact ((hd.contMDiff.continuous.comp (continuous_subtype_val.comp (e.symm.continuous.comp
      (continuous_const.prodMk continuous_id)))).sub (continuous_fst.comp
        continuous_subtype_val)).add (continuous_snd.comp continuous_subtype_val)
  have : PreconnectedSpace (ball (0 : ℝ × ℝ) r) :=
    Subtype.preconnectedSpace (convex_ball _ _).isPreconnected
  have hsub := (countable_range ((↑) : ℤ → ℝ)).isTotallyDisconnected
    (range fun q : ball (0 : ℝ × ℝ) r => (n q : ℝ))
    (by rintro _ ⟨q, rfl⟩; exact mem_range_self _) (isPreconnected_range hnc)
  refine ⟨n ⟨0, mem_ball_self hr⟩, fun q => ?_⟩
  have h : (n q : ℝ) = n ⟨0, mem_ball_self hr⟩ := hsub ⟨q, rfl⟩ ⟨_, rfl⟩
  rw [hn, h]

variable [T2Space N] [IsManifold (𝓡 3) ∞ N]

/-- **The last level.**  If the lift is more than `m - 1` on both sheets, the level next to `m - 1`
is made of the parts of the sheets where the lift is at most `m`, joined along the crossing. -/
theorem exists_hasEulerChar_lastLevel (hd : P.IsLiftedPair φ ψ v V) (hp : P.IsTransversePair φ ψ)
    {m : ℤ} (hvφ : ∀ x ∈ P.sheet φ, (m : ℝ) - 1 < v x) (hvψ : ∀ x ∈ P.sheet ψ, (m : ℝ) - 1 < v x) :
    ∃ w₀ > (0 : ℝ), ∀ w ∈ Ioo 0 w₀, ∀ a b c, HasEulerChar ↥{x ∈ P.sheet φ | v x ≤ m} a →
      HasEulerChar ↥{x ∈ P.sheet ψ | v x ≤ m} b →
      HasEulerChar ↥{x ∈ P.sheet φ ∩ P.sheet ψ | v x = m} c →
      HasEulerChar ↥(P.levelSlice (levelFun w v φ ψ) (m - 1)) (a + b - c) := by
  obtain ⟨r, hr, hr4, hbox⟩ := hp.exists_crossBox
  obtain ⟨-, e, he⟩ := hbox r ⟨hr, le_rfl⟩
  refine ⟨r, hr, fun w ⟨hw, hwr⟩ a b c ha hb hc => ?_⟩
  have hw4 : w ≤ 1 / 4 := hwr.le.trans hr4
  choose n hn using lift_crossBox hd e hr fun x => (he x).1
  set τ : N → ℝ × ℝ := fun x => (turn (φ x), turn (ψ x))
  have hev (x : P.crossBox φ ψ r) : ((e x).2 : ℝ × ℝ) = τ x.1 := (he x).1
  have hsymm (q) : τ (e.symm q).1 = (q.2 : ℝ × ℝ) := by rw [← hev, e.apply_symm_apply]
  have hball {q : ℝ × ℝ} : q ∈ ball (0 : ℝ × ℝ) r ↔ |q.1| < r ∧ |q.2| < r := by
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs]
  have hzero {z : ℂ} (hz : ‖z‖ = 1) : turn z = 0 ↔ z = 1 :=
    ⟨eq_one_of_turn_eq_zero hz, fun h => by simp [h, Canon.turn]⟩
  have hmemφ (q) : (e.symm q).1 ∈ P.sheet φ ↔ (q.2 : ℝ × ℝ).1 = 0 := by
    rw [← hsymm]
    exact (and_iff_right (e.symm q).2.1).trans
      (hzero (hp.isSheet_left.norm_eq_one _ (e.symm q).2.1)).symm
  have hmemψ (q) : (e.symm q).1 ∈ P.sheet ψ ↔ (q.2 : ℝ × ℝ).2 = 0 := by
    rw [← hsymm]
    exact (and_iff_right (e.symm q).2.1).trans
      (hzero (hp.isSheet_right.norm_eq_one _ (e.symm q).2.1)).symm
  have hn1 (c) : m ≤ n c := by
    have := hvφ (e.symm (c, ⟨0, mem_ball_self hr⟩)).1 ((hmemφ _).2 rfl)
    rw [hn] at this
    have : ((m - 1 : ℤ) : ℝ) < n c := by push_cast; simpa using this
    have := Int.cast_lt.1 this
    omega
  have hlt (q : ball (0 : ℝ × ℝ) r) : |(q : ℝ × ℝ).1| < 1 / 4 ∧ |(q : ℝ × ℝ).2| < 1 / 4 :=
    (hball.1 q.2).imp (·.trans_le hr4) (·.trans_le hr4)
  have hU (c q) : levelFun w v φ ψ (e.symm (c, q)).1 =
      n c + (riseWindow w (q : ℝ × ℝ).1 - riseWindow w (q : ℝ × ℝ).2) := by
    have h0 {t : ℝ} (ht : |t| < 1 / 4) : stair w t = riseWindow w t := by
      simpa using stair_eq hw hw4 (θ := t) 0 (by simp; linarith)
    have h1 : turn (ψ (e.symm (c, q)).1) = (q : ℝ × ℝ).2 := congrArg Prod.snd (hsymm (c, q))
    rw [hd.levelFun_eq (hd.side_subset (e.symm (c, q)).2.1) (norm_mul_exp_turn _), h1, hn,
      show (q : ℝ × ℝ).2 + (n c + (q : ℝ × ℝ).1 - (q : ℝ × ℝ).2) = (q : ℝ × ℝ).1 + n c by ring,
      stair_add_intCast, h0 (hlt q).1, h0 (hlt q).2]
    ring
  -- the crossing curve at the level
  set Γ : Set ↥(P.sheet φ ∩ P.sheet ψ) := {c | n c = m}
  have hcross (x : ↥(P.sheet φ ∩ P.sheet ψ)) : x.1 ∈ P.crossBox φ ψ r :=
    ⟨x.2.1.1, by simp [x.2.1.2, Canon.turn, hr], by simp [x.2.2.2, Canon.turn, hr]⟩
  have hcross0 (x : ↥(P.sheet φ ∩ P.sheet ψ)) :
      e ⟨x.1, hcross x⟩ = ((e ⟨x.1, hcross x⟩).1, ⟨0, mem_ball_self hr⟩) :=
    Prod.ext rfl (Subtype.ext (by
      rw [hev]
      exact Prod.ext (by simp [τ, x.2.1.2, Canon.turn]) (by simp [τ, x.2.2.2, Canon.turn])))
  have hΓ : HasEulerChar Γ c := by
    refine hc.of_homeomorph
      { toFun := fun x => ⟨(e ⟨x.1, hcross ⟨x.1, x.2.1⟩⟩).1, ?_⟩
        invFun := fun c => ⟨(e.symm (c.1, ⟨0, mem_ball_self hr⟩)).1,
          ⟨(hmemφ _).2 rfl, (hmemψ _).2 rfl⟩, ?_⟩
        left_inv := fun x => Subtype.ext ?_
        right_inv := fun c => Subtype.ext ?_
        continuous_toFun := ?_
        continuous_invFun := ?_ }
    · have h1 := hn (e ⟨x.1, hcross ⟨x.1, x.2.1⟩⟩).1 ⟨0, mem_ball_self hr⟩
      rw [← hcross0 ⟨x.1, x.2.1⟩, e.symm_apply_apply] at h1
      replace h1 := x.2.2.symm.trans h1
      simp only [Prod.fst_zero, Prod.snd_zero, add_zero, sub_zero] at h1
      exact (Int.cast_injective h1).symm
    · rw [hn, show n c.1 = m from c.2]
      simp
    · show (e.symm ((e ⟨x.1, hcross ⟨x.1, x.2.1⟩⟩).1, ⟨0, mem_ball_self hr⟩)).1 = x.1
      rw [← hcross0 ⟨x.1, x.2.1⟩, e.symm_apply_apply]
    · show (e (e.symm (c.1, ⟨0, mem_ball_self hr⟩))).1 = c.1
      rw [e.apply_symm_apply]
    · exact (continuous_fst.comp (e.continuous.comp
        (continuous_subtype_val.subtype_mk _))).subtype_mk _
    · exact (continuous_subtype_val.comp (e.symm.continuous.comp
        (continuous_subtype_val.prodMk continuous_const))).subtype_mk _
  -- open sets cutting the square of radius `r` from the piece and missing the window square
  obtain ⟨U₁, U₂, hU₁, hU₂, hU₁₂⟩ := exists_isOpen_turns hp.isSheet_left hp.isSheet_right hw.le hwr
    (hr4.trans (by norm_num))
  -- a set cut out by the turns, inside the box
  have hprod (X : Set N) (p : ℝ × ℝ → Prop) (hXs : X ⊆ P.side)
      (hX : ∀ c (q : ball (0 : ℝ × ℝ) r), (e.symm (c, q)).1 ∈ X ↔ n c = m ∧ p q)
      (U : Set N) (R : Set (ℝ × ℝ)) (hUR : ∀ x, 0 ≤ P.height x →
        (x ∈ U ↔ x ∈ P.crossBox φ ψ r ∧ τ x ∈ R)) {D : Set (ℝ × ℝ)}
      (hD : {q : ℝ × ℝ | q ∈ ball 0 r ∧ q ∈ R ∧ p q} = D) (hDc : ContractibleSpace D) :
      HasEulerChar ↥(X ∩ U) c := by
    subst hD
    refine (hΓ.prod_contractible (Y := {q : ℝ × ℝ | q ∈ ball 0 r ∧ q ∈ R ∧ p q})).of_homeomorph
      (Homeomorph.symm ?_)
    have hbox' {x : N} (hx : x ∈ X ∩ U) : x ∈ P.crossBox φ ψ r := ((hUR x (hXs hx.1)).1 hx.2).1
    have hXe (x : P.crossBox φ ψ r) : x.1 ∈ X ↔ n (e x).1 = m ∧ p (τ x) := by
      have := hX (e x).1 (e x).2
      rwa [Prod.mk.eta, e.symm_apply_apply, hev] at this
    exact {
      toFun := fun x => (⟨(e ⟨x.1, hbox' x.2⟩).1, ((hXe ⟨x.1, hbox' x.2⟩).1 x.2.1).1⟩,
        ⟨τ x.1, hball.2 (hbox' x.2).2, ((hUR x.1 (hXs x.2.1)).1 x.2.2).2,
          ((hXe ⟨x.1, hbox' x.2⟩).1 x.2.1).2⟩)
      invFun := fun q => ⟨(e.symm (q.1.1, ⟨q.2.1, q.2.2.1⟩)).1, (hX _ _).2 ⟨q.1.2, q.2.2.2.2⟩,
        (hUR _ (e.symm _).2.1).2 ⟨(e.symm _).2, by rw [hsymm]; exact q.2.2.2.1⟩⟩
      left_inv := fun x => Subtype.ext (by
        show (e.symm ((e ⟨x.1, hbox' x.2⟩).1, _)).1 = x.1
        rw [show ((e ⟨x.1, hbox' x.2⟩).1, (⟨τ x.1, _⟩ : ball (0 : ℝ × ℝ) r)) =
          e ⟨x.1, hbox' x.2⟩ from Prod.ext rfl (Subtype.ext (hev ⟨x.1, hbox' x.2⟩).symm),
          e.symm_apply_apply])
      right_inv := fun q => Prod.ext (Subtype.ext (by simp)) (Subtype.ext (hsymm _))
      continuous_toFun := by
        refine ((continuous_fst.comp (e.continuous.comp
          (continuous_subtype_val.subtype_mk _))).subtype_mk _).prodMk
          (Continuous.subtype_mk ?_ _)
        exact (continuous_subtype_val.comp (continuous_snd.comp (e.continuous.comp
          (continuous_subtype_val.subtype_mk _)))).congr fun x => hev ⟨x.1, hbox' x.2⟩
      continuous_invFun := ((continuous_subtype_val.comp e.symm.continuous).comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
        ((continuous_subtype_val.comp continuous_snd).subtype_mk _))).subtype_mk _ }
  have hU₁' (x) (hx : 0 ≤ P.height x) : x ∈ U₁ ↔ x ∈ P.crossBox φ ψ r ∧ τ x ∈ univ := by
    rw [(hU₁₂ x hx).1, and_iff_left (mem_univ _)]
    exact (and_iff_right hx).symm
  have hUU (x) (hx : 0 ≤ P.height x) :
      x ∈ U₁ ∩ U₂ ↔ x ∈ P.crossBox φ ψ r ∧ τ x ∈ {q | ¬(|q.1| ≤ w ∧ |q.2| ≤ w)} := by
    refine and_congr ?_ (hU₁₂ x hx).2
    rw [(hU₁₂ x hx).1]
    exact (and_iff_right hx).symm
  have hcover {X : Set N} (hX : X ⊆ P.side) : X ⊆ U₁ ∪ U₂ := fun x hx => by
    refine or_iff_not_imp_right.2 fun h => ?_
    rw [(hU₁₂ x (hX hx)).2, not_not] at h
    exact (hU₁₂ x (hX hx)).1.2 (h.imp (·.trans_lt hwr) (·.trans_lt hwr))
  -- the two sheets, split by the two open sets
  set A : Set N := {x ∈ P.sheet φ | v x ≤ m}
  set B : Set N := {x ∈ P.sheet ψ | v x ≤ m}
  have hnm {c} {t : ℝ} (ht : |t| < 1 / 4) : n c + t ≤ m ↔ n c = m ∧ t ≤ 0 := by
    have h1 := hn1 c
    obtain ⟨h2, h3⟩ := abs_lt.1 ht
    refine ⟨fun h => ?_, fun ⟨h, h'⟩ => by rw [h]; linarith⟩
    have h4 : (n c : ℝ) < (m + 1 : ℤ) := by push_cast; linarith
    have h5 := Int.cast_lt.1 h4
    have h6 : n c = m := by omega
    exact ⟨h6, by rw [h6] at h; linarith⟩
  have hA (c) (q : ball (0 : ℝ × ℝ) r) : (e.symm (c, q)).1 ∈ A ↔
      n c = m ∧ ((q : ℝ × ℝ).1 = 0 ∧ 0 ≤ (q : ℝ × ℝ).2) := by
    have h1 := hnm (c := c) (t := -(q : ℝ × ℝ).2) (by rw [abs_neg]; exact (hlt q).2)
    show (e.symm (c, q)).1 ∈ P.sheet φ ∧ v (e.symm (c, q)).1 ≤ m ↔ _
    rw [hmemφ, hn, and_left_comm]
    refine and_congr_right fun h0 => ?_
    rw [h0, add_zero, sub_eq_add_neg, h1, neg_nonpos]
  have hB (c) (q : ball (0 : ℝ × ℝ) r) : (e.symm (c, q)).1 ∈ B ↔
      n c = m ∧ ((q : ℝ × ℝ).2 = 0 ∧ (q : ℝ × ℝ).1 ≤ 0) := by
    have h1 := hnm (c := c) (hlt q).1
    show (e.symm (c, q)).1 ∈ P.sheet ψ ∧ v (e.symm (c, q)).1 ≤ m ↔ _
    rw [hmemψ, hn, and_left_comm]
    refine and_congr_right fun h0 => ?_
    rw [h0, sub_zero, h1]
  have hsplit {X : Set N} {s : ℤ} (hX : X ⊆ P.side) (hs : HasEulerChar X s)
      (h1 : HasEulerChar ↥(X ∩ U₁) c) (h2 : HasEulerChar ↥(X ∩ (U₁ ∩ U₂)) c) :
      HasEulerChar ↥(X ∩ U₂) s := by
    obtain ⟨u, u', hu, hu', hsum⟩ := hs.exists_split hU₁ hU₂ (hcover hX) h2
    exact (show u' = s by linarith [hu.unique h1]) ▸ hu'
  have hcontr {I J : Set ℝ} (hI : Convex ℝ I) (hJ : Convex ℝ J) (hI' : I.Nonempty)
      (hJ' : J.Nonempty) : ContractibleSpace ↥(I ×ˢ J) :=
    (hI.prod hJ).contractibleSpace (hI'.prod hJ')
  have hAs : A ⊆ P.side := fun x hx => hx.1.1
  have hBs : B ⊆ P.side := fun x hx => hx.1.1
  have hA₁₂ : HasEulerChar ↥(A ∩ (U₁ ∩ U₂)) c := by
    refine hprod A (fun q => q.1 = 0 ∧ 0 ≤ q.2) hAs hA _ _ hUU (D := {0} ×ˢ Ioo w r)
      (ext fun q => ?_)
      (hcontr (convex_singleton _) (convex_Ioo _ _) (singleton_nonempty _) (nonempty_Ioo.2 hwr))
    simp only [mem_ofPred_eq, hball, mem_prod, mem_singleton_iff, mem_Ioo]
    constructor
    · rintro ⟨⟨-, h1⟩, h2, h3, h4⟩
      rw [h3, abs_zero, abs_of_nonneg h4, and_iff_right hw.le, not_le] at h2
      exact ⟨h3, h2, abs_of_nonneg h4 ▸ h1⟩
    · rintro ⟨h3, h1, h2⟩
      rw [h3, abs_zero, abs_of_pos (hw.trans h1), and_iff_right hw.le, not_le]
      exact ⟨⟨hr, h2⟩, h1, rfl, (hw.trans h1).le⟩
  have hA₂ : HasEulerChar ↥(A ∩ U₂) a := by
    refine hsplit hAs ha (hprod A (fun q => q.1 = 0 ∧ 0 ≤ q.2) hAs hA _ _ hU₁'
      (D := {0} ×ˢ Ico 0 r) (ext fun q => ?_)
      (hcontr (convex_singleton _) (convex_Ico _ _) (singleton_nonempty _) (nonempty_Ico.2 hr)))
      hA₁₂
    simp only [mem_ofPred_eq, hball, mem_prod, mem_singleton_iff, mem_Ico, mem_univ, true_and]
    exact ⟨fun ⟨⟨_, h1⟩, h2, h3⟩ => ⟨h2, h3, abs_of_nonneg h3 ▸ h1⟩,
      fun ⟨h1, h2, h3⟩ => ⟨⟨by rw [h1, abs_zero]; exact hr, by rwa [abs_of_nonneg h2]⟩, h1, h2⟩⟩
  have hB₁₂ : HasEulerChar ↥(B ∩ (U₁ ∩ U₂)) c := by
    refine hprod B (fun q => q.2 = 0 ∧ q.1 ≤ 0) hBs hB _ _ hUU (D := Ioo (-r) (-w) ×ˢ {0})
      (ext fun q => ?_) (hcontr (convex_Ioo _ _) (convex_singleton _)
        (nonempty_Ioo.2 (by linarith)) (singleton_nonempty _))
    simp only [mem_ofPred_eq, hball, mem_prod, mem_singleton_iff, mem_Ioo]
    constructor
    · rintro ⟨⟨h1, -⟩, h2, h3, h4⟩
      rw [h3, abs_zero, abs_of_nonpos h4, and_iff_left hw.le, not_le] at h2
      exact ⟨⟨(abs_lt.1 h1).1, by linarith⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have h4 : q.1 < 0 := by linarith
      rw [h3, abs_zero, abs_of_neg h4, and_iff_left hw.le, not_le]
      exact ⟨⟨by linarith, hr⟩, by linarith, rfl, h4.le⟩
  have hB₂ : HasEulerChar ↥(B ∩ U₂) b := by
    refine hsplit hBs hb (hprod B (fun q => q.2 = 0 ∧ q.1 ≤ 0) hBs hB _ _ hU₁'
      (D := Ioc (-r) 0 ×ˢ {0}) (ext fun q => ?_)
      (hcontr (convex_Ioc _ _) (convex_singleton _) (nonempty_Ioc.2 (by linarith))
        (singleton_nonempty _))) hB₁₂
    simp only [mem_ofPred_eq, hball, mem_prod, mem_singleton_iff, mem_Ioc, mem_univ, true_and]
    exact ⟨fun ⟨⟨h1, _⟩, h2, h3⟩ => ⟨⟨(abs_lt.1 h1).1, h3⟩, h2⟩, fun ⟨⟨h1, h2⟩, h3⟩ =>
      ⟨⟨by rw [abs_of_nonpos h2]; linarith, by rw [h3, abs_zero]; exact hr⟩, h3, h2⟩⟩
  -- the level
  set L := P.levelSlice (levelFun w v φ ψ) (m - 1)
  have hLs : L ⊆ P.side := fun x hx => hx.1
  have hL (c) (q : ball (0 : ℝ × ℝ) r) : (e.symm (c, q)).1 ∈ L ↔
      n c = m ∧ riseWindow w (q : ℝ × ℝ).2 - riseWindow w (q : ℝ × ℝ).1 = 1 / 2 := by
    refine (and_iff_right (e.symm (c, q)).2.1).trans ?_
    obtain ⟨h1, h2⟩ := riseWindow_mem_Icc (w := w) (q : ℝ × ℝ).1
    obtain ⟨h3, h4⟩ := riseWindow_mem_Icc (w := w) (q : ℝ × ℝ).2
    rw [hU]
    push_cast
    refine ⟨fun h => ?_, fun ⟨h, h'⟩ => by rw [h]; linarith⟩
    have h5 : (n c : ℝ) < (m + 1 : ℤ) := by push_cast; linarith
    have h6 := Int.cast_lt.1 h5
    have h7 := hn1 c
    have h8 : n c = m := by omega
    exact ⟨h8, by rw [h8] at h; linarith⟩
  have hL₁ : HasEulerChar ↥(L ∩ U₁) c := by
    obtain ⟨g⟩ := nonempty_homeomorph_stairCross hw hwr
    let sw : stairCross w r ≃ₜ ↥(Prod.swap ⁻¹' stairCross w r) :=
      { toFun := fun q => ⟨q.1.swap, by simp [q.2]⟩
        invFun := fun q => ⟨q.1.swap, q.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    have : ContractibleSpace (Ioo (-r) r) :=
      (convex_Ioo _ _).contractibleSpace (nonempty_Ioo.2 (by linarith))
    have : ContractibleSpace (stairCross w r) := g.contractibleSpace
    refine hprod L (fun q => riseWindow w q.2 - riseWindow w q.1 = 1 / 2) hLs hL _ _ hU₁'
      (D := Prod.swap ⁻¹' stairCross w r) (ext fun q => ?_) sw.symm.contractibleSpace
    simp only [stairCross, mem_ofPred_eq, mem_univ, true_and, mem_preimage, Prod.fst_swap,
      Prod.snd_swap, hball, and_comm (a := |q.1| < r)]
  have hoff (x) (hx : 0 ≤ P.height x) (hx₂ : x ∈ U₂) :
      (x ∈ L ↔ x ∈ A ∨ x ∈ B) ∧ ¬(x ∈ P.sheet φ ∧ x ∈ P.sheet ψ) := by
    have hns := (hU₁₂ x hx).2.1 hx₂
    have h1 := (hd.mem_doubleSum_iff hw hw4 hx).trans (abs_riseWindow_sub_eq_half_iff hw hns)
    rw [hzero (hp.isSheet_left.norm_eq_one x hx), hzero (hp.isSheet_right.norm_eq_one x hx)] at h1
    have key {i : ℤ} (h2 : levelFun w v φ ψ x = i + 1 / 2) (h3 : v x ∈ Icc (i + w) (i + 1 - w))
        (h4 : (m : ℝ) - 1 < v x) (h5 : v x ≤ m) : x ∈ L := by
      have h6 : (i : ℝ) < m := by linarith [h3.1]
      have h7 : ((m - 2 : ℤ) : ℝ) < i := by push_cast; linarith [h3.2]
      have h6' := Int.cast_lt.1 h6
      have h7' := Int.cast_lt.1 h7
      exact ⟨hx, by rw [h2, show i = m - 1 by omega]⟩
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => hns ⟨by simp [h.1.2, Canon.turn, hw.le],
      by simp [h.2.2, Canon.turn, hw.le]⟩⟩
    · refine (h1.1 ⟨hx, _, h.2⟩).imp (fun h2 => ⟨⟨hx, h2⟩, ?_⟩) fun h2 => ⟨⟨hx, h2⟩, ?_⟩
      · have := ((levelFun_eq_iff_left hd hw hw4 hx h2 _).1 h.2).2
        push_cast at this
        linarith
      · have := ((levelFun_eq_iff_right hd hw hw4 hx h2 _).1 h.2).2
        push_cast at this
        linarith
    · obtain ⟨-, i, hi⟩ := h1.2 (h.imp (fun h => h.1.2) fun h => h.1.2)
      rcases h with h | h
      · exact key hi ((levelFun_eq_iff_left hd hw hw4 hx h.1.2 i).1 hi) (hvφ x h.1) h.2
      · exact key hi ((levelFun_eq_iff_right hd hw hw4 hx h.1.2 i).1 hi) (hvψ x h.1) h.2
  -- off the window square the level is the disjoint union of the parts of the sheets
  have hunion {U : Set N} (hU : U ⊆ U₂) {p q : ℤ} (hpU : HasEulerChar ↥(A ∩ U) p)
      (hqU : HasEulerChar ↥(B ∩ U) q) : HasEulerChar ↥(L ∩ U) (p + q) := by
    have hl : A ∩ U ⊆ L ∩ U := fun x hx => ⟨(hoff x hx.1.1.1 (hU hx.2)).1.2 (.inl hx.1), hx.2⟩
    have hr' : B ∩ U ⊆ L ∩ U := fun x hx => ⟨(hoff x hx.1.1.1 (hU hx.2)).1.2 (.inr hx.1), hx.2⟩
    have h1 : (Subtype.val ⁻¹' (A ∩ U) : Set ↥(L ∩ U)) = (Subtype.val ⁻¹' P.sheet ψ)ᶜ := by
      ext x
      obtain ⟨hiff, hnot⟩ := hoff x.1 (hLs x.2.1) (hU x.2.2)
      exact ⟨fun h h' => hnot ⟨h.1.1, h'⟩,
        fun h => ⟨(hiff.1 x.2.1).resolve_right fun h' => h h'.1, x.2.2⟩⟩
    have h2 : (Subtype.val ⁻¹' (B ∩ U) : Set ↥(L ∩ U)) = (Subtype.val ⁻¹' P.sheet φ)ᶜ := by
      ext x
      obtain ⟨hiff, hnot⟩ := hoff x.1 (hLs x.2.1) (hU x.2.2)
      exact ⟨fun h h' => hnot ⟨h', h.1.1⟩,
        fun h => ⟨(hiff.1 x.2.1).resolve_left fun h' => h h'.1, x.2.2⟩⟩
    refine HasEulerChar.of_disjoint (U := Subtype.val ⁻¹' (A ∩ U)) (V := Subtype.val ⁻¹' (B ∩ U))
      ?_ ?_ (eq_univ_of_forall fun x => ?_) (disjoint_left.2 fun x h h' =>
        (hoff x.1 (hLs x.2.1) (hU x.2.2)).2 ⟨h.1.1, h'.1.1⟩)
      (hpU.of_homeomorph (subsetHomeomorph hl)) (hqU.of_homeomorph (subsetHomeomorph hr'))
    · rw [h1]
      exact (hp.isSheet_right.isCompact_sheet.isClosed.preimage continuous_subtype_val).isOpen_compl
    · rw [h2]
      exact (hp.isSheet_left.isCompact_sheet.isClosed.preimage continuous_subtype_val).isOpen_compl
    · exact ((hoff x.1 (hLs x.2.1) (hU x.2.2)).1.1 x.2.1).imp (fun h => ⟨h, x.2.2⟩)
        fun h => ⟨h, x.2.2⟩
  have hsum := hL₁.of_split hU₁ hU₂ (hcover hLs) (hunion subset_rfl hA₂ hB₂)
    (hunion inter_subset_right hA₁₂ hB₁₂)
  exact (show c + (a + b) - (c + c) = a + b - c by ring) ▸ hsum

end FurtherTheorems.ZeroSurgery

end
