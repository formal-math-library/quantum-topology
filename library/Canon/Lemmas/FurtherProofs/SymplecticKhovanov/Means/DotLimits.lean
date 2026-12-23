/-
The limits of discs with a dot and further conditions.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.DotPairs
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.PairLimits

/-!
# Limits of discs with a dot

Let discs go from one side of a manifold to another, and let the parts into which they break either
do the same or stay on one side.  If the centres of the discs satisfy a closed condition, the dot,
then one part inherits it.  So discs with a dot break into one with a dot and a rigid one, or into
one with a dot that stays on one side and one without that does not.

## Main results

* `SeidelSmith.HasLimits.exists_subseq_of_dots`: **the ends**.
-/

open Set Filter Metric HeegaardFloer FloerAnalysis
open FloerAnalysis.GLUB (stripCurve IsSplicedAt)
open FloerAnalysis.Orientation (IsTamedPath)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace SeidelSmith

variable {W : Type*} [MetricSpace W] {d k l : ℕ} {X : Type} [TopologicalSpace X]
  [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {e : X → W} {deg : X → ℤ} {m : ℤ}

/-- A disc that is near two discs is near translates of them at other times. -/
theorem exists_isSplicedAt_translate (he : Continuous e)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) {x y z : X} {u v : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsDiscBetween Tα Tβ J x y u) (hv : IsDiscBetween Tα Tβ J y z v) (s t : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ ε' > 0, ∀ f a b, IsSplicedAt (stripCurve e u) (stripCurve e v) ε' a b f →
      IsSplicedAt (stripCurve e (translate s u)) (stripCurve e (translate t v)) ε (a + s) (b + t)
        f := by
  obtain ⟨ε', hε', h⟩ := exists_isSplicedAt_of_shift
    (GLUB.hasLimits_stripCurve he (hu.translate hJ s).isWhitneyDisk)
    (GLUB.hasLimits_stripCurve he (hv.translate hJ t).isWhitneyDisk) (-s) (-t) hε
  refine ⟨ε', hε', fun f a b hf => ?_⟩
  have h1 := h f a b
  simp only [stripCurve, GLUB.translate_stripPointIn, neg_add_cancel_right, sub_neg_eq_add] at h1
  exact h1 hf

/-- **The ends of the discs with a dot** over a class: a sequence of them has a subsequence that
converges to a disc of `P` with a dot, or to a disc with a dot and a rigid one, or to a disc with a
dot and one without. -/
theorem HasLimits.exists_subseq_of_dots {D D' S P R S₀ S₁ : Set C(closedBall (0 : ℂ) 1, X)}
    (h : HasLimits Tα Tβ J e deg m (D ∩ S) (D' ∩ (P ∪ R)) (P ∪ R)) (hJ : IsTamedPath Tα Tβ J)
    (hm : 0 < m) (he : Topology.IsEmbedding e) (hT : IsStraightPair (d := d) Tα Tβ)
    {x z : ↥(Tα ∩ Tβ)} {β : Type*} {side : X → β} (hside : side x ≠ side z)
    (hP : ∀ {y y' v}, IsDiscBetween Tα Tβ J y y' v → v ∈ P → side y = side x ∧ side y' = side z)
    (hR : ∀ {y y' v}, IsDiscBetween Tα Tβ J y y' v → v ∈ R → side y = side y')
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {Q : ∀ x y : ↥(Tα ∩ Tβ), WhitneyClass Tα Tβ (x : X) y → Prop}
    (hDP : ∀ (y y' : ↥(Tα ∩ Tβ)) v, v ∈ D' ∩ P → IsDiscBetween Tα Tβ J (y : X) y' v →
      deg y - deg y' = m → v ∈ D ∩ S ∧ IsRegularOfIndex p Tα Tβ J (y : X) y' v (k + l))
    (hDR : ∀ (y y' : ↥(Tα ∩ Tβ)) v, v ∈ D' ∩ R → IsDiscBetween Tα Tβ J (y : X) y' v →
      deg y - deg y' = m → v ∈ S₀ ∧ IsRegularOfIndex p Tα Tβ J (y : X) y' v k)
    (hP' : ∀ (y y' : ↥(Tα ∩ Tβ)) v, v ∈ P → IsDiscBetween Tα Tβ J (y : X) y' v →
      deg y - deg y' = 1 → ∃ t, translate t v ∈ S₁ ∧
        IsRegularOfIndex p Tα Tβ J (y : X) y' (translate t v) (l + 1))
    (hR' : ∀ (y y' : ↥(Tα ∩ Tβ)) v (hv : IsDiscBetween Tα Tβ J (y : X) y' v), v ∈ R →
      (∃ b b', v b ≠ v b') → deg y - deg y' = 1 →
        IsRegularOfIndex p Tα Tβ J (y : X) y' v 1 ∧ Q y y' (Quot.mk _ ⟨v, hv.isWhitneyDisk⟩))
    (hxz : deg x - deg z = m + 1) {χ : WhitneyClass Tα Tβ (x : X) z}
    (w : ℕ → ↥(D ∩ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ)) :
    ∃ j : ℕ → ℕ, StrictMono j ∧
      ((∃ w' ∈ D' ∩ P ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ,
        Tendsto (fun n => (w (j n)).1) atTop (𝓝 w')) ∨
      ∃ (y : ↥(Tα ∩ Tβ)) (φ : WhitneyClass Tα Tβ (x : X) y) (ψ : _) (u : _) (v : _),
        juxtapose φ ψ = χ ∧
        (((IsLatePair (k + l) J p Q (D ∩ S) φ ψ u v ∨ IsCutPair J p k (l + 1) S₀ S₁ φ ψ u v) ∧
          ∀ ε > 0, ∀ᶠ n in atTop, ∃ r, IsSplicedAt (stripCurve e u) (stripCurve e v) ε 0 r
            (stripCurve e (w (j n)).1)) ∨
        (IsEarlyPair (k + l) J p Q (D ∩ S) φ ψ u v ∨ IsCutPair J p (l + 1) k S₁ S₀ φ ψ u v) ∧
          ∀ ε > 0, ∀ᶠ n in atTop, ∃ r, IsSplicedAt (stripCurve e u) (stripCurve e v) ε r 0
            (stripCurve e (w (j n)).1))) := by
  have hdisc := fun {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y} {u} =>
    mem_moduliSpace_iff (u := u) hJ.1 x.2 y.2 (φ := φ)
  have hsub : D ∩ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ ⊆
      D ∩ S ∩ {u | IsDiscBetween Tα Tβ J x z u} := fun u hu => ⟨hu.1, (hdisc.1 hu.2).1⟩
  have hc : HasChains Tα Tβ J e x z
      (D ∩ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ) :=
    fun u hu => h.hasChains x x.2 z z.2 u fun n => hsub (hu n)
  obtain ⟨j, hj, ⟨v, hv, hlim⟩ | ⟨y, u, v, hu, hv, rfl, H⟩⟩ := hc.exists_tendsto_or_isSplicedAt hJ
    x.2 hm (fun _ _ _ _ hu => h.mem_of_tendsto fun n => hsub (hu n)) (fun _ _ _ => h.add_le)
      (fun _ _ _ _ _ hu => h.mem_of_tendsto_translate fun n => hsub (hu n)) (fun _ _ _ => h.lt)
        he hT z.2 hxz inter_subset_right w
  · exact ⟨j, hj, .inl ⟨v, ⟨⟨hv.1.1, hv.1.2.resolve_right fun h1 =>
      hside (hR (hdisc.1 hv.2).1 h1)⟩, hv.2⟩, hlim⟩⟩
  lift y to ↥(Tα ∩ Tβ) using hu.right_mem
  have hφ := hdisc.2 ⟨hu, rfl⟩
  have hψ := hdisc.2 ⟨hv, rfl⟩
  refine ⟨j, hj, .inr ?_⟩
  rcases H with ⟨⟨huD, huP⟩, hvP, hne, h4, h5, h6⟩ | ⟨huP, ⟨hvD, hvP⟩, hne, h4, h5, h6⟩
  · rcases huP with huP | huR
    · have hvR := hvP.resolve_left fun h1 => hside ((hP hv h1).1.symm.trans (hP hu huP).2)
      obtain ⟨h7, h8⟩ := hDP x y u ⟨huD, huP⟩ hu h4
      obtain ⟨h9, h0⟩ := hR' y z v hv hvR hne h5
      exact ⟨y, _, _, u, v, rfl, .inl ⟨.inl ⟨⟨h7, hφ⟩, h8, hψ, h9, h0⟩, h6⟩⟩
    · have hvP := hvP.resolve_right fun h1 => hside ((hR hu huR).trans (hR hv h1))
      obtain ⟨h7, h8⟩ := hDR x y u ⟨huD, huR⟩ hu h4
      obtain ⟨t, h9, h0⟩ := hP' y z v hvP hv h5
      refine ⟨y, _, _, u, translate t v, rfl, .inl ⟨.inr ⟨⟨h7, hφ⟩, h8,
        ⟨h9, translate_mem_moduliSpace hψ t⟩, h0⟩, fun ε hε => ?_⟩⟩
      obtain ⟨ε', hε', h1⟩ := exists_isSplicedAt_translate he.continuous hJ.1 hu hv 0 t hε
      refine (h6 ε' hε').mono fun n ⟨r, hr⟩ => ⟨r + t, ?_⟩
      have h2 := h1 _ _ _ hr
      rwa [add_zero, FarFloer.Signs.translate_zero_eq] at h2
  · rcases hvP with hvP | hvR
    · have huR := huP.resolve_left fun h1 => hside ((hP hv hvP).1.symm.trans (hP hu h1).2)
      obtain ⟨h7, h8⟩ := hDP y z v ⟨hvD, hvP⟩ hv h5
      obtain ⟨h9, h0⟩ := hR' x y u hu huR hne h4
      exact ⟨y, _, _, u, v, rfl, .inr ⟨.inl ⟨hφ, h9, h0, ⟨h7, hψ⟩, h8⟩, h6⟩⟩
    · have huP := huP.resolve_right fun h1 => hside ((hR hu h1).trans (hR hv hvR))
      obtain ⟨h7, h8⟩ := hDR y z v ⟨hvD, hvR⟩ hv h5
      obtain ⟨t, h9, h0⟩ := hP' x y u huP hu h4
      refine ⟨y, _, _, translate t u, v, rfl, .inr ⟨.inr ⟨⟨h9, translate_mem_moduliSpace hφ t⟩, h0,
        ⟨h7, hψ⟩, h8⟩, fun ε hε => ?_⟩⟩
      obtain ⟨ε', hε', h1⟩ := exists_isSplicedAt_translate he.continuous hJ.1 hu hv t 0 hε
      refine (h6 ε' hε').mono fun n ⟨r, hr⟩ => ⟨r + t, ?_⟩
      have h2 := h1 _ _ _ hr
      rwa [add_zero, FarFloer.Signs.translate_zero_eq] at h2

end SeidelSmith
