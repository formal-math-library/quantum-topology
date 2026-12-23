/-
Twisting a link of the thickened annulus that is a pushed closed braid.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Twisting.AnnularTwist
import Canon.Lemmas.FloerLinks.GrigsbyNi.Twisting.FullTwistWord
import Canon.Lemmas.FloerLinks.GrigsbyNi.Twisting.WindowFamily
import Canon.Lemmas.FloerLinks.GrigsbyNi.Twisting.WindowBlend
import Canon.Lemmas.FloerLinks.GrigsbyNi.Seam.UniformTwist

/-!
# Twisting a pushed closed braid

A link of the thickened annulus that is annularly isotopic to the pushed closed braid of a word
becomes, twisted `N` times, annularly isotopic to the pushed closed braid of the word followed by
`N` full twists of the first slots: the twist is first gathered in the directions of the window,
where only the outer slots pass.

## Main results

* `FloerLinks.GrigsbyNi.Twisting.exists_twistedPush`: the twisted link and the twisted word.
-/

open Braid Braid.ClosedBraid Knot Set Real
open FloerLinks.GrigsbyNi.Braiding
open scoped ContDiff Manifold

noncomputable section

namespace FloerLinks.GrigsbyNi.Twisting

variable {m n l : ℕ}

/-- Twisting by a multiple of the height is a phase. -/
theorem isPhase_mul (N : ℤ) : IsPhase N fun h => (N : ℝ) * h :=
  ⟨contDiff_const.mul contDiff_id, fun h => by ring⟩

/-- The spread twist is the twist by the linear phase without shrinking. -/
theorem annularTwist_linear_eq (N : ℤ) {q : ℂ × ℝ} (hq : ‖q.1‖ < 1) :
    annularTwist (fun h => (N : ℝ) * h) 1 (closureMap q) = closureMap (Seam.turn N q) := by
  rw [annularTwist_closureMap (isPhase_mul N) 1
    (by linarith [(abs_lt.1 ((Complex.abs_re_le_norm q.1).trans_lt hq)).1])]
  refine congrArg closureMap (Prod.ext ?_ rfl)
  simp only [turnBy, Seam.turn, Seam.rotate, Complex.ofReal_one, one_mul]
  rw [show 2 * π * ((N : ℝ) * q.2) = 2 * π * (N : ℝ) * q.2 by ring]

/-- Phases that differ keep, up to annular isotopy, the image of a link under the twist that
shrinks to a half. -/
theorem exists_twist_phase {N : ℤ} {g g' : ℝ → ℝ} (hg : IsPhase N g) (hg' : IsPhase N g')
    {L X : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l} (hL : L.IsAnnular)
    (hX : ∀ i t, X i t = annularTwist g (1 / 2) (L i t)) :
    ∃ X' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l,
      (∀ i t, X' i t = annularTwist g' (1 / 2) (L i t)) ∧ X.AnnularIsotopic X' := by
  obtain ⟨X', hX', -⟩ := exists_annularTwist hg' (c := 1 / 2) (by norm_num) L hL
    fun i t => inSquare_of_le_half (hL i t) g' (by norm_num) le_rfl
  refine ⟨X', hX', annularIsotopic_twistFamily (N := N) (F := fun _ => L)
    (fun i => Link.contMDiff_prod_iff_contDiff.2 ((L.contDiff i).comp contDiff_snd)) (fun _ => hL)
    (G := fun u h => (1 - u) * g h + u * g' h)
    (((contDiff_const.sub contDiff_fst).mul (hg.contDiff.comp contDiff_snd)).add
      (contDiff_fst.mul (hg'.contDiff.comp contDiff_snd)))
    (fun u => ⟨(contDiff_const.mul hg.contDiff).add (contDiff_const.mul hg'.contDiff),
      fun h => by rw [hg.add_one, hg'.add_one]; ring⟩)
    (C := fun _ => 1 / 2) contDiff_const (fun _ _ => by norm_num)
    (fun u _ i t => inSquare_of_le_half (hL i t) _ (by norm_num) le_rfl)
    (fun i t => ?_) fun i t => ?_⟩
  · simpa using hX i t
  · simpa using hX' i t

/-- Shrinking without turning keeps the annular class. -/
theorem exists_shrink {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l} (hK : K.IsAnnular) :
    ∃ Y : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l,
      (∀ i t, Y i t = annularTwist (fun _ => 0) (1 / 2) (K i t)) ∧ Y.AnnularIsotopic K := by
  have h0 : IsPhase 0 fun _ : ℝ => (0 : ℝ) := ⟨contDiff_const, fun _ => by simp⟩
  obtain ⟨Y, hY, -⟩ := exists_annularTwist h0 (c := 1 / 2) (by norm_num) K hK
    fun i t => inSquare_of_le_half (hK i t) _ (by norm_num) le_rfl
  refine ⟨Y, hY, annularIsotopic_twistFamily (N := 0) (F := fun _ => K)
    (fun i => Link.contMDiff_prod_iff_contDiff.2 ((K.contDiff i).comp contDiff_snd)) (fun _ => hK)
    (G := fun _ _ => 0) contDiff_const (fun _ => h0) (C := fun u => (1 + u) / 2)
    ((contDiff_const.add contDiff_id).div_const _) (fun u hu => by linarith [hu.1])
    (fun u hu i t => inSquare_of_zero (hK i t) (by linarith [hu.1]) (by linarith [hu.2]))
    (fun i t => ?_) fun i t => ?_⟩
  · simpa using hY i t
  · rw [annularTwist,
      show turnBy (fun _ => 0) ((1 + 1) / 2) (cylPoint (K i t)) = cylPoint (K i t) by simp [turnBy],
      closureMap_cylPoint]

/-- The spread twist is annularly isotopic to the twist that shrinks to a half. -/
theorem exists_turned_half {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l}
    {e : Fin l → ℝ → ℂ × ℝ} (hL : Seam.IsTubeLift L e) {N : ℤ}
    (hL' : Seam.IsTubeLift L' fun j t => Seam.turn N (e j t)) :
    ∃ X : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l,
      (∀ i t, X i t = annularTwist (fun h => (N : ℝ) * h) (1 / 2) (L i t)) ∧
        L'.AnnularIsotopic X := by
  have hsq : ∀ c ∈ Icc (0 : ℝ) 1, ∀ i t, InSquare (fun h => (N : ℝ) * h) c (L i t) := by
    intro c hc i t
    have he := hL.norm_lt i t
    have h1 : (cylPoint (L i t)).1 = (e i t).1 := by
      rw [hL.apply_eq]
      exact (cylPoint_closureMap
        (by linarith [(abs_lt.1 ((Complex.abs_re_le_norm (e i t).1).trans_lt he)).1])).1
    have h2 : ‖(turnBy (fun h => (N : ℝ) * h) c (cylPoint (L i t))).1‖ < 1 := by
      rw [turnBy, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hc.1, h1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hc.2).trans_lt he
    exact ⟨(Complex.abs_re_le_norm _).trans_lt h2, (Complex.abs_im_le_norm _).trans_lt h2⟩
  obtain ⟨X, hX, -⟩ := exists_annularTwist (isPhase_mul N) (c := 1 / 2) (by norm_num) L hL.isAnnular
    (hsq _ ⟨by norm_num, by norm_num⟩)
  refine ⟨X, hX, annularIsotopic_twistFamily (N := N) (F := fun _ => L)
    (fun i => Link.contMDiff_prod_iff_contDiff.2 ((L.contDiff i).comp contDiff_snd))
    (fun _ => hL.isAnnular) (G := fun _ h => (N : ℝ) * h) (contDiff_const.mul contDiff_snd)
    (fun _ => isPhase_mul N) (C := fun u => 1 - u / 2)
    (contDiff_const.sub (contDiff_id.div_const _)) (fun u hu => by linarith [hu.2])
    (fun u hu => hsq _ ⟨by linarith [hu.2], by linarith [hu.1]⟩) (fun i t => ?_) fun i t => ?_⟩
  · rw [zero_div, sub_zero, hL'.apply_eq, hL.apply_eq, annularTwist_linear_eq N (hL.norm_lt i t)]
  · rw [hX i t]
    norm_num

/-- The closed braid is the loop along the paths without turns, up to annular isotopy. -/
theorem exists_straightBraid (hn : n ≤ m) (hm : 0 < m) {w : List (Fin (m - 1) × Bool)}
    {f : Fin l → Fin m} {C K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l}
    (hC : IsClosedBraidFrom w f C) (hK : ∀ i t, K i t = pushMap (pushLine m n) 0 (C i t)) :
    ∃ K₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l,
      (∀ i t, K₀ i t = pushMap (pushLine m n) 0
        (straightPoint w n (f i) (Function.minimalPeriod (strandPerm w) (f i) * t))) ∧
      K₀.IsAnnular ∧ K.AnnularIsotopic K₀ := by
  obtain ⟨CN, KN, K', hCN, hKN, hK', -, -, hiso⟩ := exists_windowPush hn hC 0
  obtain ⟨K₀, hK₀, hann, hiso'⟩ := exists_straightPush hm hn 0 hC.1 hK'
  have hw : w ++ twistWord n m 0 = w := by simp [twistWord]
  rw [hw] at hCN
  have hKK : K = KN := by
    ext i t
    rw [hKN, hK, hCN.2, hC.2]
    rfl
  exact ⟨K₀, fun i t => hK₀ i t, hann, hKK ▸ hiso.trans hiso'⟩

/-- **A twist of a pushed closed braid is the pushed closed braid of the twisted word**, up to
annular isotopy. -/
theorem exists_twistedPush (hn : n ≤ m) (hn0 : 0 < n) {w : List (Fin (m - 1) × Bool)}
    {f : Fin l → Fin m} {C K L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l}
    (hC : IsClosedBraidFrom w f C) (hK : ∀ i t, K i t = pushMap ((m : ℝ) - n + 1 / 2) 0 (C i t))
    {e : Fin l → ℝ → ℂ × ℝ} (hL : Seam.IsTubeLift L e) (hiso : L.AnnularIsotopic K) (N : ℤ) :
    ∃ (C' K' L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l),
      IsClosedBraidFrom (w ++ twistWord n m N) f C' ∧
      (∀ i t, K' i t = pushMap ((m : ℝ) - n + 1 / 2) 0 (C' i t)) ∧
      Seam.IsTubeLift L' (fun j t => Seam.turn N (e j t)) ∧ L'.AnnularIsotopic K' := by
  have hm : 0 < m := hn0.trans_le hn
  have hph := isPhase_windowPhase w N
  obtain ⟨M, hM⟩ := hL.exists_twisted (δ := 1 / 4) (by norm_num) (by norm_num) N
  obtain ⟨L', hL', -⟩ := hL.exists_turned (by norm_num) (by norm_num) hM
  obtain ⟨A, hA, hLA⟩ := exists_turned_half hL hL'
  obtain ⟨B, hB, hAB⟩ := exists_twist_phase (isPhase_mul N) hph hL.isAnnular hA
  obtain ⟨K₀, hK₀, hann₀, hiso₀⟩ := exists_straightBraid hn hm hC hK
  obtain ⟨X, hX, -⟩ := exists_annularTwist hph (c := 1 / 2) (by norm_num) K₀ hann₀
    fun i t => inSquare_of_le_half (hann₀ i t) _ (by norm_num) le_rfl
  have hBX : B.AnnularIsotopic X :=
    annularIsotopic_twist (hiso.trans hiso₀) hph (by norm_num) le_rfl hB hX
  obtain ⟨CN, KN, K', hCN, hKN, hK', -, -, hiso'⟩ := exists_windowPush hn hC N
  obtain ⟨K₁, hK₁, hann₁, hiso₁⟩ := exists_windowFamily hm hn N hC.1 hK'
  obtain ⟨Y, hY, hYK⟩ := exists_shrink hann₁
  exact ⟨CN, KN, L', hCN, hKN, hL', ((((hLA.trans hAB).trans hBX).trans
    (annularIsotopic_windowBlend hm hn hC.1 N hK₀ hK₁ hX hY)).trans hYK).trans
      (hiso₁.symm.trans hiso'.symm)⟩

end FloerLinks.GrigsbyNi.Twisting
