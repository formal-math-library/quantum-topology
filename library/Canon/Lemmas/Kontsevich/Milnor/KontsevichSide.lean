/-
The Kontsevich side of the comparison with the Milnor invariants: from the cut-off relation to
the relation for the Kontsevich integral of the string link.
-/
import Canon.Lemmas.Kontsevich.Milnor.KontsevichLimit
import Canon.Lemmas.Kontsevich.Milnor.IsolatedFeet
import Canon.Lemmas.Kontsevich.Milnor.BridgeTerm
import Canon.Lemmas.Kontsevich.Milnor.DeframeFeet
import Canon.Lemmas.Kontsevich.Milnor.WirtingerKZ
import Canon.Lemmas.Kontsevich.Milnor.WordIntegrable
import Canon.Lemmas.Jacobi.Forest.DeframeStar
import Canon.Lemmas.Jacobi.Forest.TopDeg
import Canon.Tangle.Longitude

/-!
# The Kontsevich side: removing the cut-off

Let the string picture `M` present the Morse string link `T`. For the pictures `M.trunc η` cut
off near the ends of the edges, the parts `(M.trunc η).term d` of the Kontsevich integral, which
are combinations of chord diagrams with their isolated chords, and a series `θ η` of words (the
solution of the Wirtinger–KZ system of the cut-off picture at the bottom end of the `j`-th
string) satisfy

`Z_d · τ_j ≡ ∑_{a + b = d + 1} top_a(θ) · Z_b`

modulo the diagrams with a cycle or a component with two legs on the extra strand `*`. This
file derives the same relation for the parts `stringLinkIntegral.unframedTerm T d` of the
Kontsevich integral of `T` without its framing and the limit of the series `θ η`: the deframing
is applied to the cut-off relation, it kills the diagrams of the words whose iterated integrals
diverge, and the remaining coefficients converge as the cut-off is removed.

## Main results

* `Kontsevich.Milnor.kzRelation_eq_topDeg`: the relation in terms of `Jacobi.Forest.topDeg`.
* `Kontsevich.Milnor.StringPicture.Presents.kzRelation_unframedTerm_mem_starPart`: the relation
  for the Kontsevich integral of the presented string link, from the relation for the cut-off
  pictures and the convergence of the iterated integrals of the guarded words.
* `Kontsevich.Milnor.StringPicture.Presents.kontsevich_side`: the relation for the Kontsevich
  integral of a Morse string link and the limit of the values of the cut-off series at the
  bottom end of a string.
* `Kontsevich.Milnor.kontsevich_side_of_cutoff`: the relation for the Kontsevich integral of a
  Morse string link and a limit of solutions of the Wirtinger–KZ systems of the cut-off
  pictures, from the relation at every small cut-off.
-/

open Filter Topology MeasureTheory Set

noncomputable section

namespace Kontsevich

namespace Milnor

open Jacobi Jacobi.Forest Jacobi.TangleSpace Invariance stringLinkIntegral

variable {m : ℕ}

/-- The relation between a series of diagrams and a series of words, with the chords of the
words of each length collected in `Jacobi.Forest.topDeg`. -/
theorem kzRelation_eq_topDeg (j : Fin m) (d : ℕ)
    (Z : ℕ → TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) (t : List (Fin m) → ℂ) :
    kzRelation j d Z t =
      stack ℂ (starKinds m) (starKinds_free m) (emb ℂ m (Z d)) (strutClass ℂ m j) -
        ∑ ab ∈ Finset.antidiagonal (d + 1),
          stack ℂ (starKinds m) (starKinds_free m) (topDeg ab.1 t) (emb ℂ m (Z ab.2)) := by
  simp only [kzRelation, topDeg, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]

namespace StringPicture

variable {M : StringPicture m} {T : TangleB m 0} {h : ℝ} {p : Fin m → ℂ}

/-- **The Kontsevich side, from the cut-off relation.**  Let the string picture `M` of a Morse
string link present the tangle `T`, let the iterated integrals of the guarded words of `M`
converge and be the limits of their cut-off integrals. If, for all small `η > 0`, the
parts of the Kontsevich integral of the cut-off picture `M.trunc η` and a series `θ η` of words
satisfy the relation with the chord `τ_j` modulo the diagrams with a cycle or a component with
two legs on `*`, and the coefficients of `θ η` converge to those of `θ₀` as `η` decreases to
zero, then the parts of the Kontsevich integral of `T` without its framing and the series `θ₀`
satisfy the relation. -/
theorem Presents.kzRelation_unframedTerm_mem_starPart (hMT : M.Presents T)
    (hM : M.IsMorseLike h p)
    (hint : ∀ (d : ℕ) (w : Fin d → Fin M.c × Fin M.c), (∀ j, (w j).1 < (w j).2) →
      M.IsGuarded w → IntegrableOn (M.wordIntegrand w) {τ | StrictAnti τ} volume)
    (hlim : ∀ (d : ℕ) (w : Fin d → Fin M.c × Fin M.c), (∀ j, (w j).1 < (w j).2) →
      M.IsGuarded w →
        Tendsto (fun η : ℝ => (M.trunc η).wordIntegral w) (𝓝[>] 0) (𝓝 (M.wordIntegral w)))
    {θ : ℝ → List (Fin m) → ℂ} {θ₀ : List (Fin m) → ℂ}
    (hθ : ∀ u, Tendsto (fun η => θ η u) (𝓝[>] 0) (𝓝 (θ₀ u))) (j : Fin m) (d : ℕ)
    (hcut : ∀ᶠ η in 𝓝[>] (0 : ℝ),
      kzRelation j d (M.trunc η).term (θ η) ∈ starPart ℂ (starKinds m)) :
    kzRelation j d (unframedTerm T) θ₀ ∈ starPart ℂ (starKinds m) := by
  classical
  have hguard : ∀ (d : ℕ) (w : Fin d → Fin M.c × Fin M.c), (∀ j, (w j).1 < (w j).2) →
      deframed (M.wordFeet w) ≠ 0 → M.IsGuarded w := fun d w hw hne =>
    isGuarded_of_deframed_wordFeet_ne_zero (fun e he => hM.up_next e he)
      (fun j => (hw j).ne) hne
  -- the diagrams of the words, and their coefficients in the cut-off pictures and in `M`
  set x : ∀ d : ℕ, (Fin d → Fin M.c × Fin M.c) →
      TangleSpace ℂ (fun _ : Fin m => SiteKind.interval) := fun d w => ofFeet (M.wordFeet w)
    with hx
  set c : ℝ → ∀ d : ℕ, (Fin d → Fin M.c × Fin M.c) → ℂ := fun η d w =>
    if ∀ j, (w j).1 < (w j).2 then ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ d *
      ((((wordSign M.up w : ℤ) : ℂ)) * (M.trunc η).wordIntegral w) else 0 with hc
  set c₀ : ∀ d : ℕ, (Fin d → Fin M.c × Fin M.c) → ℂ := fun d w =>
    if ∀ j, (w j).1 < (w j).2 then ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ d *
      ((((wordSign M.up w : ℤ) : ℂ)) * M.wordIntegral w) else 0 with hc₀
  have hterm : ∀ (η : ℝ) (d : ℕ), (M.trunc η).term d = ∑ w, c η d w • x d w := by
    intro η d
    rw [term, Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : ∀ j, (w j).1 < (w j).2
    · have e : c η d w = ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ d *
          ((((wordSign M.up w : ℤ) : ℂ)) * (M.trunc η).wordIntegral w) := if_pos hw
      rw [e]
      exact (congrArg (fun z : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval) =>
        ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ d • z) (if_pos hw)).trans (mul_smul _ _ _).symm
    · have e : c η d w = 0 := if_neg hw
      rw [e, zero_smul]
      exact (congrArg (fun z : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval) =>
        ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ d • z) (if_neg hw)).trans (smul_zero _)
  have hP : ∀ (d : ℕ) (w : Fin d → Fin M.c × Fin M.c),
      deframe ℂ Set.univ (x d w) = deframed (M.wordFeet w) := fun d w =>
    deframe_ofFeet (isFeetCode_wordFeet w)
  have hunf : ∀ d : ℕ, unframedTerm T d = ∑ w, c₀ d w • deframe ℂ Set.univ (x d w) := by
    intro d
    rw [hMT.unframedTerm_eq_sum hM.strand_mono hM.strand_surj d fun w hw hne =>
      hint d w hw (hguard d w hw hne), Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : ∀ j, (w j).1 < (w j).2
    · have e : c₀ d w = ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ d *
          ((((wordSign M.up w : ℤ) : ℂ)) * M.wordIntegral w) := if_pos hw
      rw [e, hP, if_pos hw]
      exact (mul_smul _ _ _).symm
    · have e : c₀ d w = 0 := if_neg hw
      rw [e, zero_smul, if_neg hw, smul_zero]
  have hconv : ∀ (d : ℕ) (w : Fin d → Fin M.c × Fin M.c),
      deframe ℂ Set.univ (x d w) ≠ 0 → Tendsto (fun η => c η d w) (𝓝[>] 0) (𝓝 (c₀ d w)) := by
    intro d w hne
    by_cases hw : ∀ j, (w j).1 < (w j).2
    · have e : ∀ η, c η d w = ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ d *
          ((((wordSign M.up w : ℤ) : ℂ)) * (M.trunc η).wordIntegral w) := fun η => if_pos hw
      have e₀ : c₀ d w = ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ d *
          ((((wordSign M.up w : ℤ) : ℂ)) * M.wordIntegral w) := if_pos hw
      simp only [e, e₀]
      exact ((hlim d w hw (hguard d w hw (hP d w ▸ hne))).const_mul _).const_mul _
    · have e : ∀ η, c η d w = 0 := fun η => if_neg hw
      have e₀ : c₀ d w = 0 := if_neg hw
      simp only [e, e₀]
      exact tendsto_const_nhds
  have key := kzRelation_mem_starPart_of_tendsto
    (Ps := deframe ℂ (Set.range (Sum.inl : Fin m → Fin m ⊕ Unit)))
    (P := deframe ℂ (Set.univ : Set (Fin m)))
    (fun a b => deframe_mul ℂ _ a b) (deframe_emb ℂ m) (deframe_strutClass ℂ m)
    (deframe_of_topDiagram ℂ m) (fun _ hx => deframe_mem_starPart hx) x hconv hθ j d
    (hcut.mono fun η hη => by
      have e : (M.trunc η).term = fun d => ∑ w, c η d w • x d w := funext (hterm η)
      rwa [e] at hη)
  have e : unframedTerm T = fun d => ∑ w, c₀ d w • deframe ℂ Set.univ (x d w) := funext hunf
  rwa [e]

/-- **The Kontsevich side** of the comparison of the tree part of the Kontsevich integral with
the Milnor invariants.  Let the string picture `M` of a Morse string link, with distinct end
points, present the tangle `T`, let `Θc η` be series along the edges of the cut-off pictures
`M.trunc η` whose values at the bottom end of the last edge `e` of a string converge, as `η`
decreases to zero, to the value `Θ e (M.lo e)` of a series along the edges of `M`, and let the
parts of the Kontsevich integral of the cut-off pictures satisfy the relation with these values
and the chord from the string of `e` to `*`, for all small `η > 0`. Then the parts of the
Kontsevich integral of `T` without its framing satisfy the relation with `Θ e (M.lo e)`:

`Z_d · τ_j ≡ ∑_{a + b = d + 1} top_a(Θ e (M.lo e)) · Z_b`

modulo the diagrams with a cycle or a component with two legs on `*`. -/
theorem Presents.kontsevich_side (hMT : M.Presents T) (hM : M.IsMorseLike h p)
    (hp : Function.Injective p)
    {Θ : Fin M.c → ℝ → List (Fin m) → ℂ} {Θc : ℝ → Fin M.c → ℝ → List (Fin m) → ℂ}
    {e : Fin M.c}
    (hΘ : ∀ u, Tendsto (fun η => Θc η e (M.lo e + η) u) (𝓝[>] 0) (𝓝 (Θ e (M.lo e) u)))
    (d : ℕ)
    (hcut : ∀ᶠ η in 𝓝[>] (0 : ℝ), kzRelation (M.strand e) d (M.trunc η).term
      (Θc η e (M.lo e + η)) ∈ starPart ℂ (starKinds m)) :
    stack ℂ (starKinds m) (starKinds_free m) (emb ℂ m (unframedTerm T d))
        (strutClass ℂ m (M.strand e)) -
      ∑ ab ∈ Finset.antidiagonal (d + 1), stack ℂ (starKinds m) (starKinds_free m)
        (topDeg ab.1 (Θ e (M.lo e))) (emb ℂ m (unframedTerm T ab.2)) ∈
      starPart ℂ (starKinds m) := by
  obtain ⟨C, hC, hform⟩ := hM.exists_hasFormBound hp
  rw [← kzRelation_eq_topDeg]
  exact hMT.kzRelation_unframedTerm_mem_starPart hM
    (fun d w hw hg => hM.integrableOn_wordIntegrand hC.le hform w hw hg)
    (fun d w hw hg => hM.tendsto_wordIntegral_trunc hC.le hform w hw hg) hΘ (M.strand e) d hcut

end StringPicture

/-- **The Kontsevich side, from the relation at every small cut-off.**  Let the string picture
`M` present the Morse string link `T`, let `Θc η` solve the Wirtinger–KZ system of the cut-off
picture `M.trunc η` for all small `η > 0`, and let the values of `Θc η` at the bottom ends of the
strings converge, as `η` decreases to zero, to the values of `Θ`. If, for every cut-off `η > 0`
with `2 η` at most the length of every interval of heights, the parts of the Kontsevich integral
of the cut-off picture satisfy the relation with every solution of its Wirtinger–KZ system at
the bottom end of the last edge of each string, then the parts of the Kontsevich integral of `T`
without its framing satisfy the relation with `Θ`, at the bottom end of the last edge `e` of
each string, modulo the diagrams with a cycle or a component with two legs on `*`. -/
theorem kontsevich_side_of_cutoff {p : Fin m → ℝ} {T : TangleB m 0} (hT : T.IsStringLink p)
    {M : StringPicture m} (hMT : M.Presents T)
    (hML : M.IsMorseLike T.height (fun i => ((p i : ℝ) : ℂ)))
    {Θ : Fin M.c → ℝ → List (Fin m) → ℂ} {Θc : ℝ → Fin M.c → ℝ → List (Fin m) → ℂ} {η₀ : ℝ}
    (hη₀ : 0 < η₀) (hΘc : ∀ η ∈ Set.Ioo 0 η₀, (M.trunc η).IsWirtingerKZ (Θc η))
    (hlim : ∀ e, ¬ M.IsTip e → ∀ w,
      Tendsto (fun η => Θc η e (M.lo e + η) w) (𝓝[>] 0) (𝓝 (Θ e (M.lo e) w)))
    (hcut : ∀ η : ℝ, 0 < η → (∀ e, 2 * η ≤ M.hi e - M.lo e) →
      ∀ Θ' : Fin M.c → ℝ → List (Fin m) → ℂ, (M.trunc η).IsWirtingerKZ Θ' →
        ∀ (d : ℕ) (e : Fin M.c), ¬ M.IsTip e →
          kzRelation (M.strand e) d (M.trunc η).term (Θ' e (M.lo e + η)) ∈
            starPart ℂ (starKinds m))
    (e : Fin M.c) (he : ¬ M.IsTip e) (d : ℕ) :
    kzRelation (M.strand e) d (unframedTerm T) (Θ e (M.lo e)) ∈ starPart ℂ (starKinds m) := by
  have hp : Function.Injective fun i => ((p i : ℝ) : ℂ) := fun i j hij =>
    hT.point_injective (Complex.ofReal_injective hij)
  have hsmall : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ f, 2 * η ≤ M.hi f - M.lo f := by
    rw [Filter.eventually_all]
    intro f
    have hpos : 0 < (M.hi f - M.lo f) / 2 := by
      have := hML.lo_lt_hi f
      linarith
    filter_upwards [Ioo_mem_nhdsGT hpos] with η hη
    have := hη.2
    linarith
  rw [kzRelation_eq_topDeg]
  refine hMT.kontsevich_side hML hp (hlim e he) d ?_
  filter_upwards [Ioo_mem_nhdsGT hη₀, hsmall] with η hη hη'
  exact hcut η hη.1 hη' (Θc η) (hΘc η hη) d e he

end Milnor

end Kontsevich

end
