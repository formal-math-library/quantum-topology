/-
The Kontsevich integral of a string link is group-like.
-/
import Canon.Lemmas.FurtherTheory.StringLinkIntegral.GroupLikeLog
import Canon.Lemmas.FurtherTheory.StringLinkIntegral.JoinGroupLike
import Canon.Lemmas.FurtherTheory.StringLinkIntegral.SplitFeet
import Canon.Lemmas.Kontsevich.Milnor.BridgeTerm
import Canon.Lemmas.Kontsevich.Milnor.FormBound
import Canon.Lemmas.Kontsevich.Milnor.Hierarchy.Insertion
import Canon.Lemmas.Kontsevich.Milnor.IsolatedFeet
import Canon.Lemmas.Kontsevich.Milnor.StringPictureExists
import Canon.Lemmas.Kontsevich.Milnor.WordIntegrable
import Canon.Tangle.Longitude

/-!
# The Kontsevich integral of a string link is group-like

The iterated integrals of the words that are shuffled from two given words add up to the product
of the iterated integrals of the two words. So the splittings of a term of the preliminary
Kontsevich integral of a string link in Morse position are the pairs of its terms. So the integral
is group-like, and its logarithm is a series of connected diagrams.

## Main results

* `FurtherTheory.StringLinkIntegral.sum_wordIntegral_shuffles`: the product of two iterated
  integrals.
* `FurtherTheory.StringLinkIntegral.splitMap_unframedTerm`: the splittings of a term of the
  preliminary integral.
* `FurtherTheory.StringLinkIntegral.stringLinkIntegral_mem_groupLikeSeries_of_isMorse`: the
  integral is group-like.
* `FurtherTheory.StringLinkIntegral.exists_connected_symmEquiv_eq_component_log`: its logarithm is
  connected.
-/

noncomputable section

open MeasureTheory
open scoped TensorProduct

namespace FurtherTheory.StringLinkIntegral

open ChordDiagram Jacobi Jacobi.TangleDiagram Jacobi.TangleSpace Kontsevich Kontsevich.Invariance
  Kontsevich.Milnor Kontsevich.stringLinkIntegral
open Jacobi.Strands (groupLikeSeries)
open LogTree (symmEquiv)

variable {m a b d : ℕ} {M : StringPicture m}

/-- **Shuffled words.** The iterated integrals of the words shuffled from two words add up to the
product of their iterated integrals. -/
theorem sum_wordIntegral_shuffles (hd : a + b = d) {u : Fin a → Fin M.c × Fin M.c}
    {v : Fin b → Fin M.c × Fin M.c} (hu : IntegrableOn (M.wordIntegrand u) {τ | StrictAnti τ})
    (hv : IntegrableOn (M.wordIntegrand v) {τ | StrictAnti τ}) :
    ∑ e ∈ shuffles a b d, M.wordIntegral (shuffleWord e (u, v)) =
      M.wordIntegral u * M.wordIntegral v := by
  have hG : IntegrableOn (fun p : (Fin a → ℝ) × (Fin b → ℝ) =>
      M.wordIntegrand u p.1 * M.wordIntegrand v p.2)
      ({σ | StrictAnti σ} ×ˢ {ρ | StrictAnti ρ}) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact Integrable.mul_prod hu hv
  have h := sum_setIntegral_shuffles hd hG
  rw [Measure.volume_eq_prod, setIntegral_prod_mul] at h
  refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) h
  refine setIntegral_congr_fun (measurableSet_strictAnti d) fun τ _ => ?_
  unfold Picture.wordIntegrand
  rw [prod_eq_mul_places e]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [shuffleWord_leftPlaces]
    rfl
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [shuffleWord_rightPlaces]
    rfl

/-- The feet of a family of chords of a word are the feet of the word of this family. -/
theorem keepFeet_wordFeet {w : Fin d → Fin M.c × Fin M.c} (hw : ∀ j, (w j).1 ≠ (w j).2)
    (f : Fin a ↪ Fin d) (hf : StrictMono f) :
    keepFeet f (M.wordFeet w) = M.wordFeet fun i => w (f i) := by
  classical
  have he : ∀ g : Fin a × Bool,
      M.footEdge w (familyFoot f g) = M.footEdge (fun i => w (f i)) g := fun g => rfl
  refine StringPicture.eq_wordFeet (fun i => hw _) (fun i g => ?_) fun i => ?_
  · rw [mem_keepFeet_iff, StringPicture.mem_wordFeet, he]
  · have h := (StringPicture.pairwise_wordFeet (M := M) hw i).filter
      (fun g => decide (g.1 ∈ Set.range f))
    rw [← map_familyFoot_keepFeet, List.pairwise_map] at h
    refine h.imp fun {g g'} hg => ?_
    unfold StringPicture.FootLT at hg ⊢
    rw [he, he] at hg
    simpa [familyFoot_apply, hf.lt_iff_lt] using hg

/-- **The preliminary integral is group-like.** The splittings of a term of the preliminary
Kontsevich integral of a string link in Morse position, without its framing, are the pairs of terms
whose degrees add up to the degree of this term. -/
theorem splitMap_unframedTerm {T : TangleB m 0} {p : Fin m → ℝ} (hT : T.IsStringLink p)
    (hM : T.IsMorse) {N : Type*} [AddCommGroup N] [Module ℂ N]
    (β : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval) →ₗ[ℂ]
      TangleSpace ℂ (fun _ : Fin m => SiteKind.interval) →ₗ[ℂ] N) (d : ℕ) :
    splitMap (intervals_ne_circledAsterisk m) β (unframedTerm T d) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal d, β (unframedTerm T q.1) (unframedTerm T q.2) := by
  classical
  obtain ⟨M, hMT, hML⟩ := exists_stringPicture hT hM
  obtain ⟨C, hC, hform⟩ := hML.exists_hasFormBound fun i j hij =>
    hT.point_injective (Complex.ofReal_injective hij)
  have hint : ∀ (n : ℕ) (w : Fin n → Fin M.c × Fin M.c), (∀ j, (w j).1 < (w j).2) →
      deframed (M.wordFeet w) ≠ 0 → IntegrableOn (M.wordIntegrand w) {τ | StrictAnti τ} :=
    fun n w hw hne => hML.integrableOn_wordIntegrand hC.le hform w hw
      (StringPicture.isGuarded_of_deframed_wordFeet_ne_zero (fun e he => hML.up_next e he)
        (fun j => (hw j).ne) hne)
  have hsum := fun n => hMT.unframedTerm_eq_sum hML.strand_mono hML.strand_surj n (hint n)
  -- the splittings of the term of a word
  have hterm : ∀ w : Fin d → Fin M.c × Fin M.c,
      splitMap (intervals_ne_circledAsterisk m) β
          (if ∀ j, (w j).1 < (w j).2 then
            (((wordSign M.up w : ℤ) : ℂ) * M.wordIntegral w) • deframed (M.wordFeet w) else 0) =
        ∑ q ∈ Finset.HasAntidiagonal.antidiagonal d, ∑ e ∈ shuffles q.1 q.2 d,
          if ∀ j, (w j).1 < (w j).2 then
            (((wordSign M.up w : ℤ) : ℂ) * M.wordIntegral w) •
              β (deframed (M.wordFeet fun i => w (leftPlaces e i)))
                (deframed (M.wordFeet fun i => w (rightPlaces e i)))
          else 0 := by
    intro w
    by_cases hw : ∀ j, (w j).1 < (w j).2
    · rw [if_pos hw, map_smul, splitMap_deframed β (StringPicture.isFeetCode_wordFeet w),
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      obtain ⟨h1, h2⟩ := mem_shuffles.mp he
      rw [if_pos hw, keepFeet_wordFeet (fun j => (hw j).ne) _ h1,
        keepFeet_wordFeet (fun j => (hw j).ne) _ h2]
    · simp [if_neg hw]
  rw [hsum d, map_smul, map_sum, Finset.sum_congr rfl fun w _ => hterm w, Finset.sum_comm,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hd := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
  rw [hsum q.1, hsum q.2, map_smul, map_smul, LinearMap.smul_apply, smul_smul, ← pow_add, add_comm,
    hd]
  refine congrArg _ ?_
  rw [Finset.sum_comm, Finset.sum_congr rfl fun e _ => ((shuffleWord e).sum_comp _).symm,
    Finset.sum_comm, Fintype.sum_prod_type]
  simp only [map_sum, LinearMap.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  have hgood : ∀ e : Fin q.1 ⊕ Fin q.2 ≃ Fin d,
      (∀ j, (shuffleWord e (u, v) j).1 < (shuffleWord e (u, v) j).2) ↔
        (∀ i, (u i).1 < (u i).2) ∧ ∀ j, (v j).1 < (v j).2 := fun e => by
    constructor
    · intro h
      refine ⟨fun i => ?_, fun j => ?_⟩
      · simpa only [shuffleWord_leftPlaces] using h (leftPlaces e i)
      · simpa only [shuffleWord_rightPlaces] using h (rightPlaces e j)
    · rintro ⟨h1, h2⟩ j
      obtain ⟨x | x, rfl⟩ := e.surjective j
      · rw [← leftPlaces_apply, shuffleWord_leftPlaces]
        exact h1 x
      · rw [← rightPlaces_apply, shuffleWord_rightPlaces]
        exact h2 x
  simp only [hgood, shuffleWord_leftPlaces, shuffleWord_rightPlaces]
  by_cases hu : ∀ i, (u i).1 < (u i).2
  · by_cases hv : ∀ j, (v j).1 < (v j).2
    · rw [if_pos hu, if_pos hv]
      simp only [if_pos (And.intro hu hv), map_smul, LinearMap.smul_apply]
      by_cases hDu : deframed (M.wordFeet u) = 0
      · simp [hDu]
      by_cases hDv : deframed (M.wordFeet v) = 0
      · simp [hDv]
      have hI := sum_wordIntegral_shuffles hd (hint _ u hu hDu) (hint _ v hv hDv)
      have hs : ∀ e : Fin q.1 ⊕ Fin q.2 ≃ Fin d, wordSign M.up (shuffleWord e (u, v)) =
          wordSign M.up u * wordSign M.up v := fun e => by
        simp only [wordSign, prod_eq_mul_places e, shuffleWord_leftPlaces, shuffleWord_rightPlaces]
      rw [← Finset.sum_smul, smul_smul]
      refine congrArg (· • _) ?_
      simp only [hs, ← Finset.mul_sum, hI]
      push_cast
      ring
    · simp [hv]
  · simp [hu]

/-- **The Kontsevich integral of a string link is group-like.** Splitting the integral of a string
link in Morse position in two gives the product of its two copies, for every framing. -/
theorem stringLinkIntegral_mem_groupLikeSeries_of_isMorse {T : TangleB m 0} {p : Fin m → ℝ}
    (hT : T.IsStringLink p) (hM : T.IsMorse) (w : Fin m → ℤ) :
    stringLinkIntegral T w ∈ groupLikeSeries ℂ (Fin m) :=
  stringLinkIntegral_mem_groupLikeSeries (splitMap_unframedTerm hT hM _) w

/-- **The logarithm of the Kontsevich integral of a string link is connected.** For a string link
in Morse position with any framing, every term of the logarithm is the image, under the
symmetrization map, of a combination of connected diagrams. -/
theorem exists_connected_symmEquiv_eq_component_log {T : TangleB m 0} {p : Fin m → ℝ}
    (hT : T.IsStringLink p) (hM : T.IsMorse) (w : Fin m → ℤ) (n : ℕ) :
    ∃ b ∈ Submodule.span ℂ {x | ∃ D : TangleDiagram (Fin m), D.graph.Connected ∧ D.degree = n ∧
      x = TangleSpace.of ℂ (fun _ : Fin m => SiteKind.asterisk) D},
      symmEquiv m b = GradedCompletion.component _ n
        (GradedCompletion.log (stringLinkIntegral T w)) :=
  exists_connected_symmEquiv_eq (stringLinkIntegral_mem_groupLikeSeries_of_isMorse hT hM w)
    (component_zero_stringLinkIntegral T w) n

end FurtherTheory.StringLinkIntegral

end
