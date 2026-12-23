/-
Two distant thick edges that change places are realised on the frames of resolutions.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidBigonPieces
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylFunctorUnit

/-!
# Distant thick edges change places

For distant letters `a` and `b` the exchange of `a b` into `b a` is a thick edge `b` that appears
in front followed by the merge of the two `b` over `a`, in the drawing of `b a b`: the entries of
the two foams pair through one middle colouring and their difference of variables cancels, and so
do their degrees `1` and `-1`.

* `GlFoam.BraidDrawing.exists_exchangeFrame`: the three resolutions.
* `GlFoam.BraidDrawing.hasRealisation_exchange`: the exchange below any letters.
-/

open MvPolynomial

namespace GlFoam

set_option maxSynthPendingDepth 3

-- the rational structure of the rational functions with which rows are defined
attribute [local instance 2000] OreLocalization.instAlgebra

namespace Vinyl

/-- The exchange of distant letters keeps the degree. -/
theorem exchange_mem_homogeneousPart {k a b : ℕ} (ha : a + 1 < k) (hb : b + 1 < k)
    (hab : a + 1 < b ∨ b + 1 < a) (v : List ℕ) {d : ℤ} {x : bottSamelson k (a :: b :: v)}
    (hx : x ∈ homogeneousPart (a :: b :: v) d) :
    (consEquiv₂ v hb ha).symm.toLinearMap.comp
        ((thickCommEquiv (letter_ne ha) (letter_ne hb) (by simp; omega) (by simp; omega)
          (by simp; omega) (by simp; omega) (bottSamelson k v)).toLinearMap.comp
          (consEquiv₂ v ha hb).toLinearMap) x ∈
      homogeneousPart (b :: a :: v) (d + 0) := by
  refine (mem_homogeneousPart_cons₂ hb ha).2 ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, add_zero]
  exact thickCommEquiv_mem_thickPart _ _ _ _ _ _ ((mem_homogeneousPart_cons₂ ha hb).1 hx)

end Vinyl

namespace BraidDrawing

open Vinyl

variable {m N : ℕ}

/-- The drawing of `b a b` with the three resolutions: a step at the first `b` and a bigon. -/
theorem exists_exchangeFrame {u v : List ℕ} {a b : ℕ} (hab : a + 1 < b ∨ b + 1 < a)
    (hw : ∀ x ∈ u ++ b :: a :: b :: v, x + 1 < m) :
    ∃ (w : List (Fin (m - 1) × Bool)) (c c' : Fin w.length) (s t r : (diagram w).State),
      IsBigon w r t c c' ∧ (w.get c).1.1 = b ∧ (w.get c).2 = false ∧
        wide w s c = false ∧ wide w t c = true ∧ (∀ d, d ≠ c → wide w t d = wide w s d) ∧
        u.length = (Finset.univ.filter fun d => d < c ∧ wide w s d = true).card ∧
        (((List.finRange w.length).take c).filter (wide w r)).length = u.length ∧
        wideWord w s = u ++ a :: b :: v ∧ wideWord w t = u ++ b :: a :: b :: v ∧
        wideWord w r = u ++ b :: a :: v := by
  classical
  let w : List (Fin (m - 1) × Bool) :=
    (u ++ b :: a :: b :: v).pmap (fun x hx => (⟨x, hx⟩, false))
      fun x hx => Nat.lt_sub_of_add_lt (hw x hx)
  have hlen : w.length = u.length + (v.length + 3) := by simp [w]
  have hget : ∀ d : Fin w.length, (w.get d).1.1 =
      (u ++ b :: a :: b :: v)[d.1]'(by simpa [w] using d.isLt) ∧ (w.get d).2 = false :=
    fun d => by simp only [w, List.get_eq_getElem, List.getElem_pmap, and_self]
  let c : Fin w.length := ⟨u.length, by omega⟩
  let c' : Fin w.length := ⟨u.length + 2, by omega⟩
  have hwide : ∀ ε, wide w ((stateEquiv w).symm ε) = ε :=
    fun ε => (stateEquiv w).apply_symm_apply ε
  have hc : (w.get c).1.1 = b := (hget c).1.trans (by simp [c])
  have hc' : (w.get c').1.1 = b := (hget c').1.trans (by simp [c'])
  have hall : (List.finRange w.length).map (fun d => (w.get d).1.1) = u ++ b :: a :: b :: v :=
    List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => by
      rw [List.getElem_map, List.getElem_finRange]
      exact (hget _).1
  have hword : ∀ (e : Fin w.length) (p q : List ℕ) (x : ℕ), p.length = e.1 →
      u ++ b :: a :: b :: v = p ++ x :: q →
      wideWord w ((stateEquiv w).symm fun d => decide (d ≠ e)) = p ++ q := by
    intro e p q x hp hpq
    obtain ⟨A, B, hA, hf⟩ := exists_filter_update (fun _ : Fin w.length => true) e
    have hs : (fun d => decide (d ≠ e)) =
        Function.update (fun _ : Fin w.length => true) e false :=
      funext fun d => by by_cases hd : d = e <;> simp [hd]
    have hft := hf true
    rw [if_pos rfl, Function.update_eq_self_iff.2 rfl, List.filter_true] at hft
    rw [hft, hpq, List.map_append, List.map_cons] at hall
    have hA' : A.length = p.length := hA.trans (by
      simp only [and_true]
      rw [show (Finset.univ.filter fun d : Fin w.length => d < e) = Finset.Iio e from
        Finset.ext fun d => by simp, Fin.card_Iio, hp])
    obtain ⟨hp', hq'⟩ := List.append_inj hall (by simpa using hA')
    rw [wideWord, presentLetters, hwide, hs, hf false, if_neg Bool.false_ne_true, List.map_append,
      hp', (List.cons.inj hq').2]
  refine ⟨w, c, c', (stateEquiv w).symm fun d => decide (d ≠ c),
    (stateEquiv w).symm fun _ => true, (stateEquiv w).symm fun d => decide (d ≠ c'),
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hc, (hget c).2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [c, c', Fin.lt_def]
  · simp only [lo, hc, hc']
  · simp only [hi, hc, hc']
  · simp [hwide, c, c', Fin.ext_iff]
  · simp [hwide]
  · simp [hwide]
  · intro d hd
    exact Fin.ext (by simp [stateEquiv, hd])
  · intro d h₁ h₂ _
    rw [Fin.lt_def] at h₁ h₂
    have h₃ : u.length < d.1 := h₁
    have h₄ : d.1 < u.length + 2 := h₂
    have hd : d.1 = u.length + 1 := by omega
    have : (w.get d).1.1 = a := (hget d).1.trans (by simp [hd])
    simp only [lo, hi, ne_eq, Fin.ext_iff, hc, this]
    omega
  · simp [hwide]
  · simp [hwide]
  · intro d hd
    simp [hwide, hd]
  · rw [show (Finset.univ.filter fun d : Fin w.length => d < c ∧ _) = Finset.Iio c from
      Finset.ext fun d => by
        simp only [hwide, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio,
          decide_eq_true_eq]
        exact ⟨And.left, fun h => ⟨h, h.ne⟩⟩, Fin.card_Iio]
  · rw [hwide, List.filter_eq_self.2 fun d hd => ?_, List.length_take, List.length_finRange]
    · exact min_eq_left c.isLt.le
    · obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.1 hd
      have h₁ : i < u.length := lt_of_lt_of_le hi (min_le_left _ _)
      simp [c', Fin.ext_iff]
      omega
  · exact hword c u (a :: b :: v) b rfl rfl
  · rw [wideWord, presentLetters, hwide, List.filter_true, hall]
  · exact (hword c' (u ++ [b, a]) v b (by simp [c']) (by simp)).trans (by simp)

namespace IsBigon

variable {w : List (Fin (m - 1) × Bool)} {c c' : Fin w.length} {s t r : (diagram w).State}
  (h : IsBigon w r t c c') {u v : List ℕ} {a : ℕ}
  (hu : (((List.finRange w.length).take c).filter (wide w r)).length = u.length)
  (hwt : wideWord w t = u ++ (w.get c).1.1 :: a :: (w.get c).1.1 :: v)
  (hwr : wideWord w r = u ++ (w.get c).1.1 :: a :: v) (hne : a ≠ (w.get c).1.1)

include h hu hwt hwr hne

/-- The choices of two rows around one distant letter. -/
theorem exists_exchange_choices (β : LevelColouring w N t) :
    ∃ (eA : List Bool) (x y : Bool) (eB : List Bool), eA.length = u.length ∧
      choicesOf (wide w t) β.1 = eA ++ x :: y :: (h.bigonEquiv.symm β).2 :: eB ∧
      choicesOf (wide w r) (h.bigonEquiv.symm β).1.1 =
        eA ++ xor x (h.bigonEquiv.symm β).2 :: y :: eB ∧
      bottomLevel u (β.1 0) eA = β.1 c.castSucc ∧
      β.1 c.succ = crossLevel (w.get c).1.1 x (β.1 c.castSucc) ∧
      (h.bigonEquiv.symm β).1.1 0 = β.1 0 := by
  obtain ⟨A, M, B, eA, eM, eB, x, er, et, hA, -, hMne, hlA, hlM, hb, ha, hbot, hcross, h0⟩ :=
    h.exists_choices β
  obtain ⟨rfl, e₁⟩ := List.append_inj (et.symm.trans hwt) (hA.trans hu)
  obtain ⟨-, e₂⟩ := List.append_inj (er.symm.trans hwr) (hA.trans hu)
  obtain ⟨y, rfl⟩ : ∃ y, eM = [y] := by
    simp only [List.cons.injEq, true_and] at e₁ e₂
    rcases M with _ | ⟨x₀, M⟩
    · simp only [List.nil_append, List.cons.injEq] at e₁
      exact absurd e₁.1.symm hne
    rcases M with _ | ⟨x₁, M⟩
    · exact List.length_eq_one_iff.1 (hlM.trans List.length_singleton)
    · simp only [List.cons_append, List.cons.injEq] at e₁
      exact absurd e₁.2.1 (hMne x₁ (by simp))
  exact ⟨eA, x, y, eB, hlA, hb, ha, hbot, hcross, h0⟩

omit hu hwt hwr hne in
/-- A colouring of the three edges from one of two and the choice at the last. -/
theorem symm_eq_iff (α : LevelColouring w N r) (z : Bool) (β : LevelColouring w N t) :
    β = h.bigonEquiv (α, z) ↔
      (h.bigonEquiv.symm β).1 = α ∧ (h.bigonEquiv.symm β).2 = z := by
  rw [← Equiv.symm_apply_eq, Prod.ext_iff]

open Classical in
/-- **Unit then merge.**  Where a matrix has the entries of the unit and another those of the
merge at the gauges, their product has those of the exchange. -/
theorem sum_exchange (a' : LevelColouring w N s)
    (α : LevelColouring w N r)
    {g : FractionRing (MvPolynomial (Fin N) ℚ)}
    {U M : LevelColouring w N t → FractionRing (MvPolynomial (Fin N) ℚ)}
    (hU : ∀ β, U β * g = if a'.1 0 = β.1 0 then ratFunMap N ℚ (colouringGauge β) *
      prefixMatrix u (fun y bs' bs => if bs'.headD false = false ∧ bs = bs'.tail then
          levelPoint y (lo w c) - levelPoint y (hi w c) else 0)
        (β.1 0) (choicesOf (wide w t) β.1) (choicesOf (wide w s) a'.1)
      else 0)
    (hM : ∀ β, ratFunMap N ℚ (colouringGauge β) * M β = ratFunMap N ℚ (colouringGauge α) *
      if (h.bigonEquiv.symm β).1 = α then
        (levelPoint (β.1 c.succ) (lo w c) - levelPoint (β.1 c.succ) (hi w c))⁻¹ else 0)
    (hsw : (choicesOf (wide w s) a'.1).length = (u ++ a :: (w.get c).1.1 :: v).length) :
    (∑ β, U β * M β) * g = if a'.1 0 = α.1 0 then ratFunMap N ℚ (colouringGauge α) *
      prefixMatrix u (fun _ bs' bs =>
          if bs = bs'.tail.headD false :: bs'.headD false :: bs'.tail.tail then 1 else 0)
        (α.1 0) (choicesOf (wide w r) α.1) (choicesOf (wide w s) a'.1)
      else 0 := by
  obtain ⟨e, q, hle, heq⟩ : ∃ e q, e.length = u.length ∧ choicesOf (wide w s) a'.1 = e ++ q :=
    ⟨_, _, by rw [List.length_take, hsw, List.length_append]; simp,
      (List.take_append_drop u.length _).symm⟩
  have hlen : (choicesOf (wide w r) α.1).length = (wideWord w r).length := by
    simp [choicesOf, wideWord, presentLetters]
  obtain ⟨eα, z, tα, hlα, hα⟩ : ∃ eα z t, eα.length = u.length ∧
      choicesOf (wide w r) α.1 = eα ++ z :: t := by
    obtain ⟨z, t, hzt⟩ := List.exists_cons_of_length_eq_add_one
      (l := (choicesOf (wide w r) α.1).drop u.length) (n := v.length + 1)
      (by rw [List.length_drop, hlen, hwr, List.length_append]; simp)
    refine ⟨(choicesOf (wide w r) α.1).take u.length, z, t, ?_, ?_⟩
    · rw [List.length_take, hlen, hwr, List.length_append]
      simp
    · rw [← hzt, List.take_append_drop]
  rw [Finset.sum_mul, Finset.sum_eq_single (h.bigonEquiv (α, z))]
  · obtain ⟨eA, x, y, eB, hlA, hβ, hsymm, hbot, hcross, h0⟩ :=
      h.exists_exchange_choices hu hwt hwr hne (h.bigonEquiv (α, z))
    rw [Equiv.symm_apply_apply] at hβ hsymm h0
    dsimp only at hβ hsymm h0
    obtain ⟨rfl, e'⟩ := List.append_inj (hα.symm.trans hsymm) (hlα.trans hlA.symm)
    obtain ⟨hx, rfl⟩ := List.cons.inj e'
    obtain rfl : x = false := by
      cases x
      · rfl
      · exact absurd hx (by cases z <;> decide)
    rw [mul_right_comm, hU, hβ, heq, prefixMatrix_append _ _ _ _ _ _ _ hlA hle, hα,
      prefixMatrix_append _ _ _ _ _ _ _ hlα hle, ← h0]
    simp only [List.headD_cons, List.tail_cons, true_and]
    split_ifs with h₁ h₂ h₃
    · rw [mul_right_comm, hM, Equiv.symm_apply_apply, if_pos rfl]
      have hlev : (h.bigonEquiv (α, z)).1 c.succ = bottomLevel u (α.1 0) eα := by
        rw [h0, hbot, hcross]
        simp [crossLevel]
      have hD : levelPoint ((h.bigonEquiv (α, z)).1 c.succ) (lo w c) -
          levelPoint ((h.bigonEquiv (α, z)).1 c.succ) (hi w c) ≠ 0 :=
        sub_ne_zero.2 fun e => h.ne_colours (.inr rfl) _ ((levelPoint_eq_iff _ _ _).1 e)
      rw [hlev] at hD ⊢
      rw [mul_assoc, inv_mul_cancel₀ hD, mul_one]
      exact ((congrArg _ (if_pos h₃)).trans (mul_one _)).symm
    · rw [mul_zero, zero_mul]
      exact ((congrArg _ (if_neg h₃)).trans (mul_zero _)).symm
    all_goals simp
  · intro β _ hne'
    by_cases hsym : (h.bigonEquiv.symm β).1 = α
    swap
    · have := hM β
      rw [if_neg hsym, mul_zero] at this
      rw [mul_right_comm, hU]
      split_ifs
      · rw [mul_right_comm, this, zero_mul]
      · rw [zero_mul]
    obtain ⟨eA, x, y, eB, hlA, hβ, hsymm, -, -, -⟩ :=
      h.exists_exchange_choices hu hwt hwr hne β
    obtain ⟨rfl, e'⟩ := List.append_inj
      (hα.symm.trans ((congrArg (fun p : LevelColouring w N r => choicesOf (wide w r) p.1)
        hsym.symm).trans hsymm)) (hlα.trans hlA.symm)
    obtain rfl : x = true := by
      cases x
      · exact absurd ((h.symm_eq_iff α z β).2 ⟨hsym, by simpa using (List.cons.inj e').1.symm⟩) hne'
      · rfl
    rw [mul_right_comm, hU, hβ, heq, prefixMatrix_append _ _ _ _ _ _ _ hlA hle]
    split_ifs <;> simp_all
  · simp

end IsBigon

open Classical in
/-- **Two distant thick edges change places below any letters.** -/
theorem hasRealisation_exchange {a b : ℕ} (ha : a + 1 < m) (hb : b + 1 < m)
    (hab : a + 1 < b ∨ b + 1 < a) (v : List ℕ) {v₁ v₂ : List ℕ}
    {g : bottSamelson m v₁ →ₗ[Sides m] bottSamelson m v₂}
    (hg : Placed ((consEquiv₂ v hb ha).symm.toLinearMap.comp
      ((thickCommEquiv (letter_ne ha) (letter_ne hb) (by simp; omega) (by simp; omega)
        (by simp; omega) (by simp; omega) (bottSamelson m v)).toLinearMap.comp
        (consEquiv₂ v ha hb).toLinearMap)) g)
    (hv₁ : ∀ x ∈ v₁, x + 1 < m) : HasRealisation (resolutionFrames N m) g := by
  obtain ⟨u, rfl, rfl, hL, hd⟩ := hg.exists_prefix (N := N)
  obtain ⟨w, c, c', s, t, r, h, rfl, hsign, hs₀, ht₀, hoff, hlen, hu, hws, hwt, hwr⟩ :=
    exists_exchangeFrame (m := m) (u := u) (v := v) hab fun x hx => by
      simp only [List.mem_append, List.mem_cons] at hx hv₁
      exact hv₁ x (by tauto)
  have hne : a ≠ (w.get c).1.1 := by omega
  have hstep : (diagram w).IsStepAt c s t := (isStepAt_iff w s t c).2
    ⟨hs₀.trans hsign.symm, funext fun d => by
      rcases eq_or_ne d c with rfl | hd'
      · rw [Function.update_self, ht₀, hsign]; rfl
      · rw [Function.update_of_ne hd', hoff d hd']⟩
  obtain ⟨P, hs, he, hP⟩ := DrawnDiagram.exists_stepFoam_eq _ hstep
  have hM₁ := (diagram w).isMatrixOfDegree_stepFoam N hstep
  rw [he, combinationMatrix_membrane w hs] at hM₁
  have hM := hM₁.mul (SlabFoam.isMatrixOfDegree_colourMatrix h.hasWeightDegree_mergeFoam
    (resolutionFrame w N t hwt).hasDualFamilies (resolutionFrame w N r hwr).hasDualFamilies)
    (resolutionFrame w N t hwt).hasDualFamilies
  refine ⟨_, resolutionFrame_mem w N s hws, _, resolutionFrame_mem w N r hwr, 0,
    WordFrame.isRealised_of_localMatrix (hL _ (hasLocalMatrix_exchange ha hb hab v))
      (fun D x hx => hd 0 (fun hy => exchange_mem_homogeneousPart ha hb hab v hy) hx)
      (show IsMatrixOfDegree (0 : ℤ) _ from hM) fun γ γ' => ?_⟩
  obtain ⟨a', rfl⟩ := (levelColouringEquiv w N s).surjective γ
  obtain ⟨α, rfl⟩ := (levelColouringEquiv w N r).surjective γ'
  rw [choice_levelColouringEquiv, choice_levelColouringEquiv, gauge_levelColouringEquiv,
    gauge_levelColouringEquiv]
  dsimp only
  rw [← mul_assoc, Matrix.mul_apply, ← Equiv.sum_comp (levelColouringEquiv w N t)]
  have hU : ∀ β : LevelColouring w N t,
      rationalMatrix (SlabFoam.colourMatrix N (FoamBetween.membrane hs).toSlab)
          (levelColouringEquiv w N s a') (levelColouringEquiv w N t β) *
          ratFunMap N ℚ (colouringGauge a') =
        if a'.1 0 = β.1 0 then ratFunMap N ℚ (colouringGauge β) *
          prefixMatrix u (fun y bs' bs => if bs'.headD false = false ∧ bs = bs'.tail then
              levelPoint y (lo w c) - levelPoint y (hi w c) else 0)
            (β.1 0) (choicesOf (wide w t) β.1) (choicesOf (wide w s) a'.1)
        else 0 := fun β => by
    rw [rationalMatrix, ← map_mul]
    exact entries_unit hP hoff (isFillable_levelColouringEquiv w s)
      (isFillable_levelColouringEquiv w t) a' β hs₀ ht₀ hlen hwt
  have hV : ∀ β : LevelColouring w N t, ratFunMap N ℚ (colouringGauge β) *
      rationalMatrix (SlabFoam.colourMatrix N h.mergeFoam)
          (levelColouringEquiv w N t β) (levelColouringEquiv w N r α) =
        ratFunMap N ℚ (colouringGauge α) * if (h.bigonEquiv.symm β).1 = α then
          (levelPoint (β.1 c.succ) (lo w c) - levelPoint (β.1 c.succ) (hi w c))⁻¹ else 0 :=
    fun β => by
      rw [rationalMatrix, ← map_mul, h.colourMatrix_mergeFoam_gauge α β
        (isFillable_levelColouringEquiv w r α) (isFillable_levelColouringEquiv w t β), map_mul,
        apply_ite (ratFunMap N ℚ), map_zero, map_inv₀, ratFunMap_sub]
      rfl
  have hlen' : (choicesOf (wide w s) a'.1).length = (u ++ a :: (w.get c).1.1 :: v).length := by
    rw [← hws]
    simp [choicesOf, wideWord, presentLetters]
  rw [h.sum_exchange hu hwt hwr hne a' α hU hV hlen']
  split_ifs with htop
  · rw [htop]; ring
  · rw [zero_mul]

end BraidDrawing

end GlFoam
