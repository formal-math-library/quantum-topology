/-
The lifts of nearby twisted curves near the punctures at east infinity.
-/
import Canon.Lemmas.BorderedFloer.Strips.Source.LevelPieces
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Source.LevelHeights
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Source.LevelLifts
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Source.SheetMatching

/-!
# The pieces at the levels

Let the tautological maps of simple twisted curves converge to that of a simple twisted curve, the
late curves being unbranched away from the branch values and the limit having no double points over
small half discs at the levels.  Then over these half discs the sheets of the late curves, read
through translations tending to zero, are lifts of the deformed projection under which their
punctures at east infinity are the images of those of the limit.

## Main results

* `BorderedFloer.Isotopy.IsApproximationOn.exists_levelSheets`: the converging sheets.
* `BorderedFloer.Isotopy.IsApproximationOn.exists_pieces_of_selected`: the pieces of chosen sheets.
* `BorderedFloer.Isotopy.IsApproximationOn.exists_pieces_of_sheets`: the pieces of given shifts.
* `BorderedFloer.Isotopy.IsApproximation.exists_levelPieces`.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric StripCover DiscBranchedCover EuclideanHalfSpace

noncomputable section

namespace BorderedFloer.Isotopy

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedSequence Z}
  {X : Type} [TopologicalSpace X] [cs : ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {Jn : ℕ → H.StructureFamily} {x y x' y' : H.Generator} {O : Set ℂ}
  {ρs ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)]
  {Pmn Ppn En : ∀ n, Set (Xn n)} {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}
  {ι : Type*} [Fintype ι] {D : DeformationData v ι (Fin ρs.length)}

namespace IsApproximationOn

/-- **The sheets at the levels.**  Over small half discs at the levels late curves have sheets
whose values converge to those of the sheets of the limit. -/
theorem exists_levelSheets
    (hA : IsApproximationOn H O J Jn x y ρs x' y' ρs' Pm Pp E u v w Pmn Ppn En un vn)
    (hO : ∀ c : ℂ, c.re ∈ Icc (0 : ℝ) 1 → toDisc c ∈ O) {t : Fin ρs.length → ℝ} (ht : StrictMono t)
    (hcentre : ∀ l, D.centre l = 1 + t l * Complex.I)
    (hEt : ∀ q ∈ E, ∃ l, v q = D.centre l) {ρ : ℝ} (hρ : 0 < ρ)
    (hline : ∀ l, ∀ q ∉ Pm ∪ Pp ∪ E, dist (v q) (D.centre l) < ρ → ∀ r,
      completion v Pm Pp r = completion v Pm Pp q → u r = u q → r = q)
    (hfulln : ∀ σ > 0, ∀ C : ℝ, ∀ᶠ n in atTop, ∀ c : ℂ, c.re ∈ Icc (0 : ℝ) 1 → |c.im| ≤ C →
      (∀ i, σ ≤ ‖c - D.value i‖) →
        {q | q ∉ Pmn n ∪ Ppn n ∧ vn n q = c}.ncard = H.genus) :
    ∃ (R : ℝ) (S : Fin ρs.length → Fin H.genus → ℂ → X)
      (Sn : ∀ n, Fin ρs.length → Fin H.genus → ℂ → Xn n),
      (0 < R ∧ R ≤ 1 ∧ R < ρ ∧ ∀ l, R ≤ (D.bump l).rIn) ∧
      (∀ l i, East.IsSheet Pm Pp v (t l) R (S l i)) ∧
      (∀ l, ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, Function.Injective fun i => S l i ζ) ∧
      (∀ q ∈ E, ∃ l i, S l i 0 = q) ∧
      (∀ᶠ n in atTop, ∀ l, (∀ i, East.IsSheet (Pmn n) (Ppn n) (vn n) (t l) R (Sn n l i)) ∧
        ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, Function.Injective fun i => Sn n l i ζ) ∧
      ∀ l i, ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im},
        Tendsto (fun a : ℕ × ℂ => un a.1 (Sn a.1 l i a.2))
          (atTop ×ˢ 𝓝[ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}] ζ) (𝓝 (u (S l i ζ))) := by
  classical
  have := hA.borderedRiemannSurface
  have := hA.compactSpace
  have hsc := hA.curve
  obtain ⟨R₀, hR₀, hR₀1, hRbump₀, hRre₀, hRgap₀, hfull₀⟩ :=
      DeformationData.exists_levelRadius D hsc ht.injective
  obtain ⟨R, hR, hRR₀, hRρ⟩ : ∃ R > 0, R ≤ R₀ ∧ R < ρ :=
    ⟨min R₀ (ρ / 2), lt_min hR₀ (half_pos hρ), min_le_left _ _,
      (min_le_right _ _).trans_lt (half_lt_self hρ)⟩
  have hR1 : R ≤ 1 := hRR₀.trans hR₀1
  have hRbump : ∀ l, R ≤ (D.bump l).rIn := fun l => hRR₀.trans (hRbump₀ l)
  set Dsc : Set ℂ := ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}
  have hfull : ∀ l, ∀ ζ ∈ Dsc,
      {q | q ∉ Pm ∪ Pp ∧ v q = East.eastPoint (t l) ζ}.ncard = H.genus := fun l ζ hζ =>
    hfull₀ l ζ ⟨ball_subset_ball hRR₀ hζ.1, hζ.2⟩
  have hE0 : ∀ {l : Fin ρs.length} {ζ : ℂ}, ζ ∈ Dsc → ∀ q ∈ E,
      v q = East.eastPoint (t l) ζ → ζ = 0 := fun {l ζ} hζ q hq hv => by
    obtain ⟨l', hl'⟩ := hEt q hq
    rw [hl', hcentre] at hv
    have h1 := congrArg Complex.im hv
    have h2 := congrArg Complex.re hv
    simp only [East.eastPoint_im, East.eastPoint_re] at h1 h2
    simp at h1 h2
    have hll : l' = l := by
      by_contra hne
      have h3 := hRgap₀ l' l hne
      rw [show t l' - t l = ζ.re by linarith] at h3
      linarith [(Complex.abs_re_le_norm ζ).trans_lt (mem_ball_zero_iff.1 hζ.1)]
    subst hll
    exact Complex.ext (by simp; linarith) (by simp; linarith)
  choose S hS hSi hSall using fun l => East.exists_sheets hsc.toIsCurveData hR hR1 (hfull l)
  have hSE : ∀ l, ∀ ζ ∈ Dsc, ∀ i, S l i ζ ∈ E → ζ = 0 := fun l ζ hζ i hE =>
    hE0 hζ _ hE ((hS l i).lifts ζ hζ).2
  have h0D : (0 : ℂ) ∈ Dsc := ⟨mem_ball_self hR, show (0 : ℝ) ≤ (0 : ℂ).im by simp⟩
  have hEsheet : ∀ q ∈ E, ∃ l i, S l i 0 = q := fun q hq => by
    obtain ⟨l, hl⟩ := hEt q hq
    obtain ⟨i, hi⟩ := hSall l 0 h0D q (fun h => disjoint_left.1 hsc.punctures.2.2.2 h hq)
      (by rw [hl, hcentre, East.eastPoint, mul_zero, add_zero])
    exact ⟨l, i, hi⟩
  have hnorm : ∀ l ζ, East.eastPoint (t l) ζ - D.centre l = Complex.I * ζ := fun l ζ => by
    rw [hcentre, East.eastPoint]
    ring
  have hsep' : ∀ l, ∀ ζ ∈ Dsc, ∀ i, S l i ζ ∉ E → ∀ q,
      completion v Pm Pp q = completion v Pm Pp (S l i ζ) → u q = u (S l i ζ) → q = S l i ζ :=
    fun l ζ hζ i hE => by
    obtain ⟨hP, hv⟩ := (hS l i).lifts ζ hζ
    refine hline l _ (fun h => h.elim hP hE) ?_
    rw [hv, dist_eq_norm, hnorm, norm_mul, Complex.norm_I, one_mul]
    exact (mem_ball_zero_iff.1 hζ.1).trans hRρ
  have hfulln' : ∀ l, ∀ᶠ n in atTop, ∀ ζ ∈ Dsc,
      {q | q ∉ Pmn n ∪ Ppn n ∧ vn n q = East.eastPoint (t l) ζ}.ncard = H.genus := fun l =>
    (hfulln R hR (|t l| + 1)).mono fun n hn ζ hζ => hn _
      (East.eastPoint_mem_strip (t l) ((mem_ball_zero_iff.1 hζ.1).le.trans hR1) hζ.2) (by
        rw [East.eastPoint_im]
        linarith [abs_add_le (t l) ζ.re, Complex.abs_re_le_norm ζ, mem_ball_zero_iff.1 hζ.1])
      fun i => by
      refine le_trans ?_ (Complex.abs_re_le_norm _)
      rw [Complex.sub_re, East.eastPoint_re]
      linarith [hRre₀ i, le_abs_self (1 - ζ.im - (D.value i).re),
        ((le_abs_self _).trans (Complex.abs_im_le_norm ζ)).trans_lt (mem_ball_zero_iff.1 hζ.1)]
  choose Sn hSn hlimS using fun l => hA.exists_matched_sheets D hR hR1
    (fun ζ hζ => hO _ (East.eastPoint_mem_strip (t l)
      ((mem_ball_zero_iff.1 hζ.1).le.trans hR1) hζ.2))
    (hS l) (hSi l) (hSall l)
    (hSE l) (hsep' l) (hfulln' l)
  exact ⟨R, S, fun n l => Sn l n, ⟨hR, hR1, hRρ, hRbump⟩, hS, hSi, hEsheet,
    (eventually_all.2 hSn).mono fun n hn l => ⟨(hn l).1, (hn l).2.1⟩, hlimS⟩

/-- **The pieces of chosen sheets.**  Converging sheets at the levels, some of them chosen, read
through translations tending to zero, are lifts of the deformed projection on neighbourhoods of
their centres. -/
theorem exists_pieces_of_selected
    (hA : IsApproximationOn H O J Jn x y ρs x' y' ρs' Pm Pp E u v w Pmn Ppn En un vn)
    {t : Fin ρs.length → ℝ} (hcentre : ∀ l, D.centre l = 1 + t l * Complex.I)
    (hsep : Pairwise fun l l' => Disjoint (closedBall (D.centre l) (D.bump l).rOut)
      (closedBall (D.centre l') (D.bump l').rOut))
    {R ρ : ℝ} (hR : 0 < R) (hRρ : R < ρ) (hRbump : ∀ l, R ≤ (D.bump l).rIn)
    {S : Fin ρs.length → Fin H.genus → ℂ → X} (hS : ∀ l i, East.IsSheet Pm Pp v (t l) R (S l i))
    (hSi : ∀ l, ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, Function.Injective fun i => S l i ζ)
    {sel : Set (Fin ρs.length × Fin H.genus)}
    {Sn : ∀ n, Fin ρs.length → Fin H.genus → ℂ → Xn n}
    (hSn : ∀ᶠ n in atTop, ∀ l,
      (∀ i, (l, i) ∈ sel → East.IsSheet (Pmn n) (Ppn n) (vn n) (t l) R (Sn n l i)) ∧
      ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, InjOn (fun i => Sn n l i ζ) {i | (l, i) ∈ sel})
    (hlimS : ∀ l i, (l, i) ∈ sel → ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im},
      Tendsto (fun a : ℕ × ℂ => un a.1 (Sn a.1 l i a.2))
        (atTop ×ˢ 𝓝[ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}] ζ) (𝓝 (u (S l i ζ))))
    {δ : ℕ → Fin ρs.length → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    {bb : ℕ → ∀ i, Fin (D.order i - 1) → ℂ} (hbb : Tendsto bb atTop (𝓝 0)) :
    ∃ (K : Set X) (Ψ : ∀ n, X → Xn n), IsCompact K ∧
      (∀ l i, (l, i) ∈ sel → K ∈ 𝓝 (S l i 0) ∧
        S l i '' (closedBall 0 (R / 2) ∩ {ζ : ℂ | 0 ≤ ζ.im}) ⊆ K) ∧
      (∀ p ∈ K, p ∉ Pm ∪ Pp ∧ (∀ i, p ∉ (D.disc i).source) ∧
        ∃ l, dist (v p) (D.centre l) < ρ) ∧
      IsLift Pm Pp u D (fun n => (bb n, δ n)) Pmn Ppn un vn K Ψ ∧
      ∀ n l i, (l, i) ∈ sel → ∀ ζ ∈ closedBall (0 : ℂ) (R / 2) ∩ {ζ : ℂ | 0 ≤ ζ.im},
        Ψ n (S l i ζ) = Sn n l i (ζ + δ n l) := by
  classical
  have := hA.borderedRiemannSurface
  have := hA.compactSpace
  have hsc := hA.curve
  set Dsc : Set ℂ := ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}
  have h0D : (0 : ℂ) ∈ Dsc := ⟨mem_ball_self hR, show (0 : ℝ) ≤ (0 : ℂ).im by simp⟩
  have hnorm : ∀ l ζ, East.eastPoint (t l) ζ - D.centre l = Complex.I * ζ := fun l ζ => by
    rw [hcentre, East.eastPoint]
    ring
  set b : ℕ → D.Parameter := fun n => (bb n, δ n)
  have hb : Tendsto b atTop (𝓝 0) := hbb.prodMk_nhds hδ
  -- the pieces
  set Dh : Set ℂ := closedBall (0 : ℂ) (R / 2) ∩ {ζ : ℂ | 0 ≤ ζ.im}
  have hDh : Dh ⊆ Dsc := inter_subset_inter_left _ (closedBall_subset_ball (half_lt_self hR))
  set K : sel → Set X := fun a => S a.1.1 a.1.2 '' Dh
  set F : sel → ∀ n, X → Xn n := fun a n p =>
    Sn n a.1.1 a.1.2 (levelCoord v (D.centre a.1.1) p + (b n).2 a.1.1)
  have hsheet : ∀ a : sel, ∀ p ∈ K a, ∃ ζ ∈ Dh,
      S a.1.1 a.1.2 ζ = p ∧ p ∉ Pm ∪ Pp ∧ v p = East.eastPoint (t a.1.1) ζ ∧
      (∀ i, p ∉ (D.disc i).source) ∧ dist (v p) (D.centre a.1.1) < ρ ∧
      dist (v p) (D.centre a.1.1) ≤ (D.bump a.1.1).rOut := by
    rintro ⟨⟨l, i⟩, ha⟩ _ ⟨ζ, hζ, rfl⟩
    obtain ⟨hP, hv⟩ := (hS l i).lifts ζ (hDh hζ)
    have hn : ‖ζ‖ < R := mem_ball_zero_iff.1 (hDh hζ).1
    have hd : dist (v (S l i ζ)) (D.centre l) = ‖ζ‖ := by
      rw [hv, dist_eq_norm, hnorm, norm_mul, Complex.norm_I, one_mul]
    exact ⟨ζ, hζ, rfl, hP, hv,
      (D.deform_sheet hsep hcentre 0 hv (hn.le.trans (hRbump l))).1, hd ▸ hn.trans hRρ,
      hd ▸ hn.le.trans ((hRbump l).trans (D.bump l).rIn_lt_rOut.le)⟩
  have hKc : ∀ a, IsCompact (K a) := fun a =>
    ((isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const Complex.continuous_im)).image_of_continuousOn
        ((hS a.1.1 a.1.2).continuousOn.mono hDh)
  have hdisj : Pairwise fun a a' => Disjoint (K a) (K a') := by
    rintro ⟨⟨l, i⟩, ha⟩ ⟨⟨l', i'⟩, ha'⟩ hne'
    refine disjoint_left.2 fun p hp hp' => ?_
    obtain ⟨ζ, hζ, he, -, hv, -, -, hd⟩ := hsheet _ p hp
    obtain ⟨ζ', hζ', he', -, hv', -, -, hd'⟩ := hsheet _ p hp'
    dsimp only at he he' hv hv' hd hd'
    by_cases hl : l = l'
    · subst hl
      obtain rfl := East.eastPoint_injective _ (hv.symm.trans hv')
      exact hne' (Subtype.ext (Prod.ext rfl (hSi l ζ (hDh hζ) (he.trans he'.symm))))
    · exact disjoint_left.1 (hsep hl) (mem_closedBall.2 hd) (mem_closedBall.2 hd')
  have hlift : ∀ a, IsLift Pm Pp u D b Pmn Ppn un vn (K a) (F a) := fun a =>
    isLift_level hsc hsep hcentre hR (hRbump a.1.1) (hS a.1.1 a.1.2) hb
      (hSn.mono fun n hn => (hn a.1.1).1 a.1.2 a.2) (hlimS a.1.1 a.1.2 a.2)
  have hdiff : Pairwise fun a a' => ∀ᶠ n in atTop, ∀ p ∈ K a, ∀ p' ∈ K a', F a n p ≠ F a' n p' := by
    rintro ⟨⟨l, i⟩, ha⟩ ⟨⟨l', i'⟩, ha'⟩ hne'
    by_cases hl : l = l'
    · subst hl
      have hsmall : ∀ᶠ n in atTop, |δ n l| < R / 2 :=
        ((tendsto_pi_nhds.1 hδ l).abs.eventually (gt_mem_nhds (by simpa using half_pos hR)))
      filter_upwards [hSn, hsmall] with n hn' hδn p hp p' hp' h
      have hn := hn' l
      obtain ⟨ζ, hζ, rfl, -, hv, -⟩ := hsheet _ p hp
      obtain ⟨ζ', hζ', rfl, -, hv', -⟩ := hsheet _ p' hp'
      have hmem : ∀ z ∈ Dh, z + (δ n l : ℂ) ∈ Dsc := fun z hz => by
        refine ⟨mem_ball_zero_iff.2 ((norm_add_le _ _).trans_lt ?_),
          show (0 : ℝ) ≤ (z + (δ n l : ℂ)).im by simpa using hz.2⟩
        rw [Complex.norm_real, Real.norm_eq_abs]
        linarith [mem_closedBall_zero_iff.1 hz.1]
      simp only [F, b, hcentre, levelCoord_eq hv, levelCoord_eq hv'] at h
      have h1 := congrArg (vn n) h
      rw [((hn.1 i ha).lifts _ (hmem ζ hζ)).2, ((hn.1 i' ha').lifts _ (hmem ζ' hζ')).2] at h1
      obtain rfl := add_right_cancel (East.eastPoint_injective _ h1)
      exact hne' (Subtype.ext (Prod.ext rfl (hn.2 _ (hmem ζ hζ) ha ha' h)))
    · refine IsLift.eventually_ne (hF := hlift ⟨(l, i), ha⟩) hA hb (hKc _) (hKc _)
        (hlift ⟨(l', i'), ha'⟩)
        fun p hp p' hp' h => ?_
      obtain ⟨ζ, -, -, hP, -, -, -, hd⟩ := hsheet _ p hp
      obtain ⟨ζ', -, -, hP', -, -, -, hd'⟩ := hsheet _ p' hp'
      rw [IsStripMap.completion_of_notMem hP, IsStripMap.completion_of_notMem hP'] at h
      rw [toDisc_inj (hsc.strip p hP) (hsc.strip p' hP') h] at hd
      exact absurd (mem_closedBall.2 hd') (disjoint_left.1 (hsep hl) (mem_closedBall.2 hd))
  obtain ⟨Ψ, hΨ, hΨeq⟩ := exists_isLift_iUnion hA.nonempty_source (fun a => (hKc a).isClosed)
    hdisj hlift hdiff
  refine ⟨⋃ a, K a, Ψ, isCompact_iUnion hKc, fun l i ha => ⟨?_, subset_iUnion K ⟨(l, i), ha⟩⟩,
    ?_, hΨ, fun n l i ha ζ hζ => ?_⟩
  · refine mem_of_superset
      (East.IsSheet.image_mem_nhds (hS l i) hsc.toIsCurveData h0D
        (ball_mem_nhds 0 (half_pos hR))) ?_
    exact (image_mono (show ball (0 : ℂ) (R / 2) ∩ Dsc ⊆ Dh from
      fun z hz => ⟨ball_subset_closedBall hz.1, hz.2.2⟩)).trans (subset_iUnion K ⟨(l, i), ha⟩)
  · intro p hp
    obtain ⟨a, ha⟩ := mem_iUnion.1 hp
    obtain ⟨-, -, -, hP, -, hdisc, hd, -⟩ := hsheet a p ha
    exact ⟨hP, hdisc, a.1.1, hd⟩
  · rw [hΨeq ⟨(l, i), ha⟩ n ⟨ζ, hζ, rfl⟩]
    simp only [F, b, hcentre, levelCoord_eq ((hS l i).lifts ζ (hDh hζ)).2]

/-- **The pieces of given shifts.**  Converging sheets at the levels, read through translations
tending to zero, are lifts of the deformed projection near the punctures at east infinity. -/
theorem exists_pieces_of_sheets
    (hA : IsApproximationOn H O J Jn x y ρs x' y' ρs' Pm Pp E u v w Pmn Ppn En un vn)
    {t : Fin ρs.length → ℝ} (hcentre : ∀ l, D.centre l = 1 + t l * Complex.I)
    (hsep : Pairwise fun l l' => Disjoint (closedBall (D.centre l) (D.bump l).rOut)
      (closedBall (D.centre l') (D.bump l').rOut))
    {R ρ : ℝ} (hR : 0 < R) (hRρ : R < ρ) (hRbump : ∀ l, R ≤ (D.bump l).rIn)
    {S : Fin ρs.length → Fin H.genus → ℂ → X} (hS : ∀ l i, East.IsSheet Pm Pp v (t l) R (S l i))
    (hSi : ∀ l, ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, Function.Injective fun i => S l i ζ)
    (hEsheet : ∀ q ∈ E, ∃ l i, S l i 0 = q)
    {Sn : ∀ n, Fin ρs.length → Fin H.genus → ℂ → Xn n}
    (hSn : ∀ᶠ n in atTop, ∀ l, (∀ i, East.IsSheet (Pmn n) (Ppn n) (vn n) (t l) R (Sn n l i)) ∧
      ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, Function.Injective fun i => Sn n l i ζ)
    (hlimS : ∀ l i, ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im},
      Tendsto (fun a : ℕ × ℂ => un a.1 (Sn a.1 l i a.2))
        (atTop ×ˢ 𝓝[ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}] ζ) (𝓝 (u (S l i ζ))))
    {δ : ℕ → Fin ρs.length → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    {bb : ℕ → ∀ i, Fin (D.order i - 1) → ℂ} (hbb : Tendsto bb atTop (𝓝 0)) :
    ∃ (K : Set X) (Ψ : ∀ n, X → Xn n), IsCompact K ∧ (∀ q ∈ E, K ∈ 𝓝 q) ∧
      (∀ p ∈ K, p ∉ Pm ∪ Pp ∧ (∀ i, p ∉ (D.disc i).source) ∧
        ∃ l, dist (v p) (D.centre l) < ρ) ∧
      IsLift Pm Pp u D (fun n => (bb n, δ n)) Pmn Ppn un vn K Ψ ∧
      ∀ n l i, Ψ n (S l i 0) = Sn n l i (δ n l) := by
  have h0h : (0 : ℂ) ∈ closedBall (0 : ℂ) (R / 2) ∩ {ζ : ℂ | 0 ≤ ζ.im} :=
    ⟨mem_closedBall_self (half_pos hR).le, show (0 : ℝ) ≤ (0 : ℂ).im by simp⟩
  obtain ⟨K, Ψ, hK, hKs, hKp, hΨ, hval⟩ := hA.exists_pieces_of_selected hcentre hsep hR hRρ hRbump
    hS hSi (sel := univ)
    (hSn.mono fun n hn l => ⟨fun i _ => (hn l).1 i, fun ζ hζ => ((hn l).2 ζ hζ).injOn⟩)
    (fun l i _ => hlimS l i) hδ hbb
  refine ⟨K, Ψ, hK, fun q hq => ?_, hKp, hΨ, fun n l i => ?_⟩
  · obtain ⟨l, i, rfl⟩ := hEsheet q hq
    exact (hKs l i (mem_univ _)).1
  · rw [hval n l i (mem_univ _) 0 h0h, zero_add]

end IsApproximationOn

/-- **The pieces at the levels.** -/
theorem IsApproximation.exists_levelPieces
    (hA : IsApproximation H J Jn x y ρs Pm Pp E u v w Pmn Ppn En un vn)
    {V : Set H.Surface} (hV : V ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hne : ∀ ρ ∈ ρs, ρ.Nonempty) {t : Fin ρs.length → ℝ} (ht : StrictMono t)
    (hcentre : ∀ l, D.centre l = 1 + t l * Complex.I)
    (hsep : Pairwise fun l l' => Disjoint (closedBall (D.centre l) (D.bump l).rOut)
      (closedBall (D.centre l') (D.bump l').rOut))
    (hEt : ∀ q ∈ E, ∃ l, v q = D.centre l) {ρ : ℝ} (hρ : 0 < ρ)
    (hline : ∀ l, ∀ q ∉ Pm ∪ Pp ∪ E, dist (v q) (D.centre l) < ρ → ∀ r,
      completion v Pm Pp r = completion v Pm Pp q → u r = u q → r = q)
    (hfulln : ∀ σ > 0, ∀ᶠ n in atTop, ∀ c : ℂ, c.re ∈ Icc (0 : ℝ) 1 →
      (∀ i, σ ≤ ‖c - D.value i‖) →
        {q | q ∉ Pmn n ∪ Ppn n ∧ vn n q = c}.ncard = H.genus)
    {bb : ℕ → ∀ i, Fin (D.order i - 1) → ℂ} (hbb : Tendsto bb atTop (𝓝 0)) :
    ∃ (δ : ℕ → Fin ρs.length → ℝ) (K : Set X) (Ψ : ∀ n, X → Xn n),
      Tendsto δ atTop (𝓝 0) ∧ IsCompact K ∧ (∀ q ∈ E, K ∈ 𝓝 q) ∧
      (∀ p ∈ K, p ∉ Pm ∪ Pp ∧ (∀ i, p ∉ (D.disc i).source) ∧
        ∃ l, dist (v p) (D.centre l) < ρ) ∧
      IsLift Pm Pp u D (fun n => (bb n, δ n)) Pmn Ppn un vn K Ψ ∧
      ∀ᶠ n in atTop, Ψ n '' E = En n := by
  classical
  have hre := fun (c : ℂ) (hc : c.re ∈ Icc (0 : ℝ) 1) =>
    mem_closedBall_zero_iff.2 (norm_toDisc_le hc)
  obtain ⟨R, S, Sn, ⟨hR, hR1, hRρ, hRbump⟩, hS, hSi, hEsheet, hSn, hlimS⟩ :=
    hA.toApproximationOn.exists_levelSheets hre ht hcentre hEt hρ hline
      fun σ hσ _ => (hfulln σ hσ).mono fun n hn c hc _ => hn c hc
  obtain ⟨δ, hδ, hEn⟩ :=
    hA.exists_levelHeights hV hJ hne ht (fun _ => ⟨hR, hR1⟩) hS hEsheet hSn hlimS
  obtain ⟨K, Ψ, hK, hKE, hKp, hΨ, hval⟩ := hA.toApproximationOn.exists_pieces_of_sheets hcentre
    hsep hR hRρ hRbump hS hSi hEsheet hSn hlimS hδ hbb
  refine ⟨δ, K, Ψ, hδ, hK, hKE, hKp, hΨ, hEn.mono fun n hn => ?_⟩
  ext q
  rw [hn q]
  refine ⟨?_, ?_⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨l, i, rfl⟩ := hEsheet p hp
    exact ⟨l, i, hp, (hval n l i).symm⟩
  · rintro ⟨l, i, hE, rfl⟩
    exact ⟨S l i 0, hE, hval n l i⟩

end BorderedFloer.Isotopy
