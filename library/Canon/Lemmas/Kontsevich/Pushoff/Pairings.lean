/-
The pairings of a knot and its push-off, and the words of pairs of edges.
-/
import Canon.Kontsevich.PreliminaryFramed
import Canon.Lemmas.Kontsevich.Pushoff.Forms
import Canon.Lemmas.Kontsevich.Pushoff.Measurable
import Canon.Lemmas.Kontsevich.Invariance.EdgeChords
import Canon.Lemmas.Kontsevich.Invariance.RegularLevels

/-!
# The pairings of a knot and its push-off

Let the push-off `K'` of a framed knot `K` have the same edges as `K`. The regular levels of the
pair are then those of `K`, and a pairing at regular levels chooses at each of them an edge of `K`
and an edge of `K'`. So the integrand of the coefficient of a chord diagram in the integral
`Z(K, K_ε)` is a sum over words of pairs of edges.

## Main results

* `Kontsevich.Pushoff.isRegularLevel_iff`: the regular levels.
* `Kontsevich.Pushoff.sum_pairings_eq`: the sum over the pairings as a sum over words.
-/

open ChordDiagram MeasureTheory Set

noncomputable section

namespace Kontsevich

open Invariance

namespace Invariance.Picture.PresentsBy

variable {K : Knot3} {M : Picture} {s : Fin (M.c + 1) → ℝ}

/-- The end of an arc between critical points is the beginning of an arc, up to the period. -/
theorem exists_height_castSucc_eq (hP : M.PresentsBy K s) (e : Fin M.c) :
    ∃ e' : Fin M.c, K.height 0 (s e'.castSucc) = K.height 0 (s e.succ) := by
  by_cases h : e.succ = Fin.last M.c
  · refine ⟨⟨0, e.pos⟩, ?_⟩
    rw [h, hP.last, K.periodic_height 0]
    rfl
  · exact ⟨e.succ.castPred h, by rw [Fin.castSucc_castPred]⟩

/-- Some critical point is at most as high as a given point. -/
theorem exists_height_castSucc_le (hP : M.PresentsBy K s) (x : ℝ) :
    ∃ e : Fin M.c, K.height 0 (s e.castSucc) ≤ K.height 0 x := by
  by_cases h0 : deriv (K.height 0) x = 0
  · obtain ⟨e, k, rfl⟩ := (hP.crit x).1 h0
    exact ⟨e, ((K.periodic_height 0).int_mul k _).ge⟩
  · obtain ⟨e, k, hk⟩ := hP.exists_mem_Ioo_of_deriv_ne_zero h0
    have ha := (hP.alive_height hk).1
    rw [(K.periodic_height 0).int_mul k x, hP.lo e] at ha
    rcases min_lt_iff.1 ha with h | h
    · exact ⟨e, h.le⟩
    · obtain ⟨e', he'⟩ := hP.exists_height_castSucc_eq e
      exact ⟨e', he'.trans_le h.le⟩

/-- Some critical point is at least as high as a given point. -/
theorem exists_le_height_castSucc (hP : M.PresentsBy K s) (x : ℝ) :
    ∃ e : Fin M.c, K.height 0 x ≤ K.height 0 (s e.castSucc) := by
  by_cases h0 : deriv (K.height 0) x = 0
  · obtain ⟨e, k, rfl⟩ := (hP.crit x).1 h0
    exact ⟨e, ((K.periodic_height 0).int_mul k _).le⟩
  · obtain ⟨e, k, hk⟩ := hP.exists_mem_Ioo_of_deriv_ne_zero h0
    have ha := (hP.alive_height hk).2
    rw [(K.periodic_height 0).int_mul k x, hP.hi e] at ha
    rcases lt_max_iff.1 ha with h | h
    · exact ⟨e, h.le⟩
    · obtain ⟨e', he'⟩ := hP.exists_height_castSucc_eq e
      exact ⟨e', h.le.trans he'.ge⟩

end Invariance.Picture.PresentsBy

namespace Pushoff

variable {m : ℕ} {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {ε : ℝ} {K' : Knot3}
  {M : Picture} {ζ : Fin M.c → ℝ → ℂ} {s : Fin (M.c + 1) → ℝ}

/-- Two knots with the same edges have the same heights at the critical parameters. -/
theorem height_castSucc_eq {K : Knot3} (hP : M.PresentsBy K s)
    (hP' : Picture.PresentsBy { M with pos := ζ } K' s) (e : Fin M.c) :
    K'.height 0 (s e.castSucc) = K.height 0 (s e.castSucc) := by
  have h1 := hP.up e
  have h2 : M.up e = true ↔ _ := hP'.up e
  have h3 := hP.lo e
  have h4 : M.lo e = _ := hP'.lo e
  have h5 := hP.hi e
  have h6 : M.hi e = _ := hP'.hi e
  cases he : M.up e
  · rw [he] at h1 h2
    have h7 := not_lt.1 fun h => Bool.false_ne_true (h1.2 h)
    have h8 := not_lt.1 fun h => Bool.false_ne_true (h2.2 h)
    rw [max_eq_left h7] at h5
    rw [max_eq_left h8] at h6
    exact h6.symm.trans h5
  · rw [min_eq_left (h1.1 he).le] at h3
    rw [min_eq_left (h2.1 he).le] at h4
    exact h4.symm.trans h3

/-- The height along the copy of a framed knot is that of the knot that this copy is. -/
theorem height_copy (hK' : K' 0 = K.shiftPoint ε) :
    preliminaryFramedIntegral.height (preliminaryFramedIntegral.copy K ε) = K'.height 0 := by
  funext x
  change K.shiftPoint ε x 2 = K' 0 x 2
  rw [hK']

/-- The regular levels of a framed knot and its push-off with the same edges are the regular levels
of the knot. -/
theorem isRegularLevel_iff (hP : M.PresentsBy K.toLink s)
    (hP' : Picture.PresentsBy { M with pos := ζ } K' s) (hK' : K' 0 = K.shiftPoint ε) (t : ℝ) :
    preliminaryFramedIntegral.IsRegularLevel K ε t ↔ integral.IsRegularLevel K.toLink t := by
  have hh0 : preliminaryFramedIntegral.height (K.toFun 0) = K.toLink.height 0 := rfl
  unfold preliminaryFramedIntegral.IsRegularLevel
  rw [height_copy hK', hh0]
  constructor
  · rintro ⟨⟨⟨x, hx⟩, y, hy⟩, hreg⟩
    refine ⟨?_, fun i x => ?_⟩
    · obtain ⟨a, ha⟩ : ∃ a, K.toLink.height 0 a < t := by
        rcases hx with hx | hx
        · exact ⟨x, hx⟩
        · obtain ⟨e, he⟩ := hP'.exists_height_castSucc_le x
          exact ⟨_, (height_castSucc_eq hP hP' e).ge.trans_lt (he.trans_lt hx)⟩
      obtain ⟨b, hb⟩ : ∃ b, t < K.toLink.height 0 b := by
        rcases hy with hy | hy
        · exact ⟨y, hy⟩
        · obtain ⟨e, he⟩ := hP'.exists_le_height_castSucc y
          exact ⟨_, (hy.trans_le he).trans_eq (height_castSucc_eq hP hP' e)⟩
      exact ⟨(0, a), (0, b), ha, hb⟩
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      exact (hreg x).1
  · rintro ⟨⟨p, q, hp, hq⟩, hreg⟩
    have hp0 : p.1 = 0 := Subsingleton.elim _ _
    have hq0 : q.1 = 0 := Subsingleton.elim _ _
    rw [hp0] at hp
    rw [hq0] at hq
    refine ⟨⟨⟨p.2, Or.inl hp⟩, q.2, Or.inl hq⟩, fun x => ⟨hreg 0 x, fun hx h0 => ?_⟩⟩
    obtain ⟨e, k, rfl⟩ := (hP'.crit x).1 h0
    rw [(K'.periodic_height 0).int_mul k] at hx
    exact hreg 0 _ ((height_castSucc_eq hP hP' e).symm.trans hx) (hP.deriv_height_castSucc e)

/-- The pair of the points of height `t` on the edge `q.1` of a knot and the edge `q.2` of its copy,
as parameters in `[0, 2π)`. -/
def edgePair (K K' : Knot3) {c : ℕ} (s : Fin (c + 1) → ℝ) (q : Fin c × Fin c) (t : ℝ) : ℝ × ℝ :=
  ((edgePoint K s q.1 t).2, (edgePoint K' s q.2 t).2)

/-- The diagram of the pairing of a word is the diagram of the word. -/
theorem diagram_edgePair (hP : M.PresentsBy K.toLink s)
    (hP' : Picture.PresentsBy { M with pos := ζ } K' s) {w : Fin m → Fin M.c × Fin M.c}
    {τ : Fin m → ℝ} (ha : ∀ j, M.Alive (w j).1 (τ j) ∧ M.Alive (w j).2 (τ j)) :
    preliminaryFramedIntegral.diagram (fun j => edgePair K.toLink K' s (w j) (τ j)) =
      mixedDiagram K.toLink K' s w τ := by
  have hwin : ∀ j b, toIcoMod Real.two_pi_pos (s 0) (bif b then edgeParam K' s (w j).2 (τ j)
      else edgeParam K.toLink s (w j).1 (τ j)) = bif b then edgeParam K' s (w j).2 (τ j)
      else edgeParam K.toLink s (w j).1 (τ j) := by
    intro j b
    refine (toIcoMod_eq_self Real.two_pi_pos).2 ?_
    cases b
    · exact hP.mem_Ico_of_mem_Ioo (hP.edgeParam_mem (ha j).1)
    · exact hP'.mem_Ico_of_mem_Ioo (hP'.edgeParam_mem (e := (w j).2) (t := τ j) (ha j).2)
  have h := ofEndpoints_toIcoMod Real.two_pi_pos (fun (j : Fin m) b => ((0 : Fin 1),
    bif b then edgeParam K' s (w j).2 (τ j) else edgeParam K.toLink s (w j).1 (τ j))) fun _ => s 0
  simp only [hwin] at h
  refine Eq.trans ?_ h.symm
  unfold preliminaryFramedIntegral.diagram
  congr 1
  funext j b
  cases b <;> rfl

/-- The points of two edges at a common regular level form a pair, and every pair is of this
kind. -/
theorem isPair_iff (hP : M.PresentsBy K.toLink s)
    (hP' : Picture.PresentsBy { M with pos := ζ } K' s) (hK' : K' 0 = K.shiftPoint ε) {t : ℝ}
    (ht : integral.IsRegularLevel K.toLink t) (p : ℝ × ℝ) :
    preliminaryFramedIntegral.IsPair K ε t p ↔ ∃ q : Fin M.c × Fin M.c,
      (M.Alive q.1 t ∧ M.Alive q.2 t) ∧ edgePair K.toLink K' s q t = p := by
  have ht' : integral.IsRegularLevel K' t := by
    rw [hP'.isRegularLevel_iff]
    obtain ⟨h1, h2⟩ := (hP.isRegularLevel_iff t).1 ht
    exact ⟨h1, fun e => (height_castSucc_eq hP hP' e).trans_ne (h2 e)⟩
  unfold preliminaryFramedIntegral.IsPair
  rw [height_copy hK']
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨e, he, hpe⟩ := hP.exists_edgePoint_eq ht (p := (0, p.1)) h1 h3
    obtain ⟨f, hf, hpf⟩ := hP'.exists_edgePoint_eq ht' (p := (0, p.2)) h2 h4
    exact ⟨(e, f), ⟨he, hf⟩, Prod.ext (congrArg Prod.snd hpe :) (congrArg Prod.snd hpf :)⟩
  · rintro ⟨q, ⟨he, hf⟩, rfl⟩
    exact ⟨edgePoint_mem _ _ _ _, edgePoint_mem _ _ _ _, hP.height_edgePoint he,
      hP'.height_edgePoint (e := q.2) hf⟩

/-- The signed form of the pair of the points of two edges. -/
theorem sign_mul_sign_mul_pairForm (hP : M.PresentsBy K.toLink s)
    (hP' : Picture.PresentsBy { M with pos := ζ } K' s) (hK' : K' 0 = K.shiftPoint ε) {t : ℝ}
    {q : Fin M.c × Fin M.c} (he : M.Alive q.1 t) (hf : M.Alive q.2 t) :
    preliminaryFramedIntegral.sign (K.toFun 0) (edgePair K.toLink K' s q t).1 *
        preliminaryFramedIntegral.sign (preliminaryFramedIntegral.copy K ε)
          (edgePair K.toLink K' s q t).2 *
        preliminaryFramedIntegral.pairForm K ε (edgePair K.toLink K' s q t) =
      (((bif M.up q.1 then 1 else -1) * (bif M.up q.2 then 1 else -1) : ℤ) : ℂ) *
        mixedForm M ζ q t := by
  have hc : preliminaryFramedIntegral.copy K ε = K' 0 := hK'.symm
  have h1 := hP.sign_edgePoint he
  have h2 := hP.planar_edgePoint he
  have h3 := hP.slope_edgePoint he
  have h1' := hP'.sign_edgePoint (e := q.2) hf
  have h2' := hP'.planar_edgePoint (e := q.2) hf
  have h3' := hP'.slope_edgePoint (e := q.2) hf
  unfold preliminaryFramedIntegral.pairForm
  rw [hc]
  change integral.sign K.toLink (edgePoint K.toLink s q.1 t) *
    integral.sign K' (edgePoint K' s q.2 t) *
      ((integral.slope K.toLink (edgePoint K.toLink s q.1 t) -
        integral.slope K' (edgePoint K' s q.2 t)) /
      (integral.planar K.toLink (edgePoint K.toLink s q.1 t).1 (edgePoint K.toLink s q.1 t).2 -
        integral.planar K' (edgePoint K' s q.2 t).1 (edgePoint K' s q.2 t).2)) = _
  rw [h1, h2, h3, h1', h2', h3']
  unfold mixedForm
  cases M.up q.1 <;> cases M.up q.2 <;> simp

/-- **The sum over the pairings is a sum over words.** At regular levels, the sum over the pairings
with a given diagram is the sum over the words of pairs of edges with that diagram. -/
theorem sum_pairings_eq (hP : M.PresentsBy K.toLink s)
    (hP' : Picture.PresentsBy { M with pos := ζ } K' s) (hK' : K' 0 = K.shiftPoint ε)
    {τ : Fin m → ℝ} (hτ : ∀ j, integral.IsRegularLevel K.toLink (τ j)) (D : OnCircles 1)
    [∀ w, Decidable (mixedDiagram K.toLink K' s w τ = D)] :
    ∑ᶠ P ∈ {P : Fin m → ℝ × ℝ | (∀ j, preliminaryFramedIntegral.IsPair K ε (τ j) (P j)) ∧
        preliminaryFramedIntegral.diagram P = D},
      ∏ j, (preliminaryFramedIntegral.sign (K.toFun 0) (P j).1 *
        preliminaryFramedIntegral.sign (preliminaryFramedIntegral.copy K ε) (P j).2 *
        preliminaryFramedIntegral.pairForm K ε (P j)) =
    ∑ w : Fin m → Fin M.c × Fin M.c, if mixedDiagram K.toLink K' s w τ = D then
      (wordSign M.up w : ℂ) * mixedIntegrand M ζ w τ else 0 := by
  classical
  set W : Finset (Fin m → Fin M.c × Fin M.c) := Finset.univ.filter fun w =>
    mixedDiagram K.toLink K' s w τ = D ∧ ∀ j, M.Alive (w j).1 (τ j) ∧ M.Alive (w j).2 (τ j) with hW
  have himg : {P : Fin m → ℝ × ℝ | (∀ j, preliminaryFramedIntegral.IsPair K ε (τ j) (P j)) ∧
      preliminaryFramedIntegral.diagram P = D} =
      (fun (w : Fin m → Fin M.c × Fin M.c) j => edgePair K.toLink K' s (w j) (τ j)) '' W := by
    ext P
    constructor
    · rintro ⟨hp, hD⟩
      choose w hw hwP using fun j => (isPair_iff hP hP' hK' (hτ j) (P j)).1 (hp j)
      obtain rfl : (fun j => edgePair K.toLink K' s (w j) (τ j)) = P := funext hwP
      refine ⟨w, ?_, rfl⟩
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (diagram_edgePair hP hP' hw).symm.trans hD, hw⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨-, hD, ha⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hw)
      exact ⟨fun j => (isPair_iff hP hP' hK' (hτ j) _).2 ⟨_, ha j, rfl⟩,
        (diagram_edgePair hP hP' ha).trans hD⟩
  have hinj : Set.InjOn (fun (w : Fin m → Fin M.c × Fin M.c) j =>
      edgePair K.toLink K' s (w j) (τ j)) W := by
    intro w hw w' hw' h
    obtain ⟨-, -, ha⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hw)
    obtain ⟨-, -, ha'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hw')
    funext j
    have h1 := Prod.ext_iff.1 (congrFun h j)
    exact Prod.ext (hP.edgePoint_injective (ha j).1 (ha' j).1 (Prod.ext rfl h1.1))
      (hP'.edgePoint_injective (e := (w j).2) (f := (w' j).2) (ha j).2 (ha' j).2
        (Prod.ext rfl h1.2))
  have hval : ∀ w ∈ W, ∏ j, (preliminaryFramedIntegral.sign (K.toFun 0)
        (edgePair K.toLink K' s (w j) (τ j)).1 *
      preliminaryFramedIntegral.sign (preliminaryFramedIntegral.copy K ε)
        (edgePair K.toLink K' s (w j) (τ j)).2 *
      preliminaryFramedIntegral.pairForm K ε (edgePair K.toLink K' s (w j) (τ j))) =
      (wordSign M.up w : ℂ) * mixedIntegrand M ζ w τ := by
    intro w hw
    obtain ⟨-, -, ha⟩ := Finset.mem_filter.1 hw
    rw [Finset.prod_congr rfl fun j _ => sign_mul_sign_mul_pairForm hP hP' hK' (ha j).1 (ha j).2,
      Finset.prod_mul_distrib, wordSign, mixedIntegrand, Int.cast_prod,
      Finset.prod_congr rfl fun j _ => if_pos (ha j)]
  rw [himg, finsum_mem_image hinj, finsum_mem_coe_finset, Finset.sum_congr rfl hval, hW,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h1 : mixedDiagram K.toLink K' s w τ = D
  · by_cases h2 : ∀ j, M.Alive (w j).1 (τ j) ∧ M.Alive (w j).2 (τ j)
    · rw [if_pos ⟨h1, h2⟩, if_pos h1]
    · obtain ⟨j, hj⟩ := not_forall.1 h2
      rw [if_neg fun h => h2 h.2, if_pos h1, mixedIntegrand,
        Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj), mul_zero]
  · rw [if_neg fun h => h1 h.1, if_neg h1]

end Pushoff

end Kontsevich

end
