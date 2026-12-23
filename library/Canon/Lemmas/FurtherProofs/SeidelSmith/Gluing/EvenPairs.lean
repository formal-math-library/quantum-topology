/-
The broken discs of index two come in even numbers.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Floer
import Canon.Lemmas.FloerAnalysis.GLUB.Reduction
import Canon.Lemmas.FloerAnalysis.HAT.BrokenCount
import Canon.Lemmas.FloerAnalysis.HAT.OneManifoldParity
import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.Gluable
import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.OrbitChart

/-!
# Broken discs come in even numbers

The orbits of the discs of a class of index two are the interior of a compact one-manifold whose
boundary points are the pairs of consecutive rigid discs with that juxtaposed class.  So these
pairs come in even numbers.

## Main results

* `SeidelSmith.IsStraightPair.natCard_eq_zero_of_pairs`: the pairs over one class.
* `SeidelSmith.IsStraightPair.natCard_rigidStrips_eq_zero`: all pairs of rigid strips.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer FloerAnalysis
open EmbeddedKahler (rigidStrips)
open FloerAnalysis.Orientation (IsTamedPath)

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [SecondCountableTopology X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {x z : X}

/-- **The pairs over one class are even.**  Let the discs of the class `φ` between different points
be regular of index two, and let finitely many pairs of non-constant discs, regular of index one
and no two of them translates, juxtapose to `φ`.  If every sequence of discs of the class
subconverges or breaks along one of the pairs, their number is even. -/
theorem IsStraightPair.natCard_eq_zero_of_pairs (hT : IsStraightPair (d := d) Tα Tβ)
    (hJ : IsTamedPath Tα Tβ J) {W : Type*} [MetricSpace W] {e : X → W} (he : Topology.IsEmbedding e)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) (hx : x ∈ Tα ∩ Tβ) (hz : z ∈ Tα ∩ Tβ)
    (hxz : x ≠ z) {φ : WhitneyClass Tα Tβ x z}
    (hreg : ∀ u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x z φ, IsRegularOfIndex p Tα Tβ J x z u 2)
    {ι : Type} [Finite ι] {y : ι → X} {w₁ w₂ : ι → C(closedBall (0 : ℂ) 1, X)}
    (h₁ : ∀ i, IsDiscBetween Tα Tβ J x (y i) (w₁ i))
    (h₂ : ∀ i, IsDiscBetween Tα Tβ J (y i) z (w₂ i))
    (hne₁ : ∀ i, ∃ a b, w₁ i a ≠ w₁ i b) (hne₂ : ∀ i, ∃ a b, w₂ i a ≠ w₂ i b)
    (hr₁ : ∀ i, IsRegularOfIndex p Tα Tβ J x (y i) (w₁ i) 1)
    (hr₂ : ∀ i, IsRegularOfIndex p Tα Tβ J (y i) z (w₂ i) 1)
    (hφ : ∀ i, φ = juxtapose (Quot.mk _ ⟨w₁ i, (h₁ i).isWhitneyDisk⟩)
      (Quot.mk _ ⟨w₂ i, (h₂ i).isWhitneyDisk⟩))
    (hdiff : Pairwise fun i j => ¬(IsTranslate (w₁ i) (w₁ j) ∧ IsTranslate (w₂ i) (w₂ j)))
    (hbreak : ∀ w : ℕ → moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x z φ,
      (∃ q, ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (fun n =>
        UnparametrizedModuliSpace.mk 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x z φ (w (k n))) atTop (𝓝 q)) ∨
      ∃ i, ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ ε > 0, ∀ᶠ n in atTop,
        GLUB.IsNearBroken (GLUB.stripCurve e (w₁ i)) (GLUB.stripCurve e (w₂ i)) ε
          (GLUB.stripCurve e (w (k n)).1)) :
    (Nat.card ι : ZMod 2) = 0 := by
  let := he.comapMetricSpace e
  obtain ⟨P, _, _, _, _, -, ⟨q⟩⟩ := GLUB.exists_compactification_of_pairs he.continuous
    he.injective (fun u hu => ((mem_moduliSpace_iff hJ.1 hx hz).1 hu).1.exists_ne hxz)
    (hT.exists_orbitChart hJ hp hp' hx hz hxz hreg) (fun i => (h₁ i).isWhitneyDisk)
    (fun i => (h₂ i).isWhitneyDisk) hne₁ hne₂ hdiff
    (fun i => hT.isGluable hJ he hp hp' (h₁ i) (h₂ i) (hr₁ i) (hr₂ i) (hne₁ i) (hne₂ i) (hφ i))
    hbreak
  exact (OneManifold.natCast_card_eq_zero_of_boundary_equiv q).2

omit [SecondCountableTopology X] in
/-- A translate of a disc is a disc of the same class. -/
theorem IsDiscBetween.exists_of_isTranslate (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    {u v : C(closedBall (0 : ℂ) 1, X)} (hu : IsDiscBetween Tα Tβ J x z u) (h : IsTranslate u v) :
    ∃ hv : IsDiscBetween Tα Tβ J x z v,
      (Quot.mk _ ⟨v, hv.isWhitneyDisk⟩ : WhitneyClass Tα Tβ x z) =
        Quot.mk _ ⟨u, hu.isWhitneyDisk⟩ := by
  obtain ⟨τ, rfl⟩ := GLUB.exists_translate_eq h
  exact (mem_moduliSpace_iff hJ hu.left_mem hu.right_mem).1 (translate_mem_moduliSpace
    ((mem_moduliSpace_iff hJ hu.left_mem hu.right_mem).2 ⟨hu, rfl⟩) τ)

omit [SecondCountableTopology X] in
/-- A rigid strip is the orbit of a disc. -/
theorem exists_disc_of_mem_rigidStrips (hx : x ∈ Tα ∩ Tβ) (hz : z ∈ Tα ∩ Tβ)
    {O : Set C(closedBall (0 : ℂ) 1, X)} (hO : O ∈ rigidStrips J Tα Tβ x z) :
    ∃ u, IsDiscBetween Tα Tβ J x z u ∧ {v | IsTranslate u v} = O := by
  obtain ⟨φ, ⟨u, ⟨-, h, -, hh⟩, hu⟩, -⟩ := hO
  exact ⟨u, ⟨hx, hz, h, hh⟩, hu.symm⟩

/-- **The pairs of rigid strips are even.**  Between two different points let all discs be regular
of index two, and let rigid strips join different points and be regular of index one.  If every
sequence of discs of one class subconverges or breaks along two rigid strips that juxtapose to the
class, the pairs of consecutive rigid strips come in even number. -/
theorem IsStraightPair.natCard_rigidStrips_eq_zero (hT : IsStraightPair (d := d) Tα Tβ)
    (hJ : IsTamedPath Tα Tβ J) {W : Type*} [MetricSpace W] {e : X → W} (he : Topology.IsEmbedding e)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) (hx : x ∈ Tα ∩ Tβ) (hz : z ∈ Tα ∩ Tβ)
    (hxz : x ≠ z) (h₁ : ∀ a b u, IsDiscBetween Tα Tβ J a b u →
      {v | IsTranslate u v} ∈ rigidStrips J Tα Tβ a b →
        a ≠ b ∧ IsRegularOfIndex p Tα Tβ J a b u 1)
    (h₂ : ∀ u, IsDiscBetween Tα Tβ J x z u → IsRegularOfIndex p Tα Tβ J x z u 2)
    [Finite (Σ y : ↥(Tα ∩ Tβ), rigidStrips J Tα Tβ y z × rigidStrips J Tα Tβ x y)]
    (hbreak : ∀ (φ : WhitneyClass Tα Tβ x z) (w : ℕ → moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x z φ),
      (∃ q, ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (fun n =>
        UnparametrizedModuliSpace.mk 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x z φ (w (k n))) atTop (𝓝 q)) ∨
      ∃ y u v, ∃ hu : IsDiscBetween Tα Tβ J x y u, ∃ hv : IsDiscBetween Tα Tβ J y z v,
        {u' | IsTranslate u u'} ∈ rigidStrips J Tα Tβ x y ∧
        {v' | IsTranslate v v'} ∈ rigidStrips J Tα Tβ y z ∧
        φ = juxtapose (Quot.mk _ ⟨u, hu.isWhitneyDisk⟩) (Quot.mk _ ⟨v, hv.isWhitneyDisk⟩) ∧
        ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ ε > 0, ∀ᶠ n in atTop,
          GLUB.IsNearBroken (GLUB.stripCurve e u) (GLUB.stripCurve e v) ε
            (GLUB.stripCurve e (w (k n)).1)) :
    (Nat.card (Σ y : ↥(Tα ∩ Tβ), rigidStrips J Tα Tβ y z × rigidStrips J Tα Tβ x y) : ZMod 2) =
      0 := by
  choose u hu hOu using fun b : Σ y : ↥(Tα ∩ Tβ), rigidStrips J Tα Tβ y z ×
    rigidStrips J Tα Tβ x y => exists_disc_of_mem_rigidStrips hx b.1.2 b.2.2.2
  choose v hv hOv using fun b : Σ y : ↥(Tα ∩ Tβ), rigidStrips J Tα Tβ y z ×
    rigidStrips J Tα Tβ x y => exists_disc_of_mem_rigidStrips b.1.2 hz b.2.1.2
  have hru := fun b => h₁ _ _ _ (hu b) ((hOu b).symm ▸ b.2.2.2)
  have hrv := fun b => h₁ _ _ _ (hv b) ((hOv b).symm ▸ b.2.1.2)
  refine BrokenCount.natCard_eq_zero_of_fibers
    (fun b => juxtapose (Quot.mk _ ⟨u b, (hu b).isWhitneyDisk⟩)
      (Quot.mk _ ⟨v b, (hv b).isWhitneyDisk⟩)) fun φ => ?_
  refine hT.natCard_eq_zero_of_pairs hJ he hp hp' hx hz hxz
    (fun w hw => h₂ w ((mem_moduliSpace_iff hJ.1 hx hz).1 hw).1)
    (fun b => hu b.1) (fun b => hv b.1) (fun b => (hu b.1).exists_ne (hru b.1).1)
    (fun b => (hv b.1).exists_ne (hrv b.1).1) (fun b => (hru b.1).2) (fun b => (hrv b.1).2)
    (fun b => b.2.symm) ?_ fun w => ?_
  · rintro ⟨b, hb⟩ ⟨c, hc⟩ hbc ⟨hbu, hbv⟩
    have hy : b.1 = c.1 := by
      obtain ⟨h, -⟩ := (hu b).exists_of_isTranslate hJ.1 hbu
      exact Subtype.ext ((h.isWhitneyDisk.2.1 ⟨Complex.I, by simp⟩ rfl).symm.trans
        ((hu c).isWhitneyDisk.2.1 _ rfl))
    have hO₁ := (hOu b).symm.trans (hbu.setOf_eq.symm.trans (hOu c))
    have hO₂ := (hOv b).symm.trans (hbv.setOf_eq.symm.trans (hOv c))
    refine hbc (Subtype.ext (show b = c from ?_))
    clear hbc hbu hbv hb hc
    obtain ⟨y, O₂, O₁⟩ := b
    obtain ⟨y', O₂', O₁'⟩ := c
    dsimp only at hy hO₁ hO₂
    subst hy
    rw [Subtype.ext hO₁, Subtype.ext hO₂]
  · refine (hbreak φ w).imp_right ?_
    rintro ⟨y, u', v', hu', hv', hRu, hRv, rfl, k, hk, hnear⟩
    set b : Σ y : ↥(Tα ∩ Tβ), rigidStrips J Tα Tβ y z × rigidStrips J Tα Tβ x y :=
      ⟨⟨y, hu'.right_mem⟩, ⟨_, hRv⟩, ⟨_, hRu⟩⟩
    have hbu : IsTranslate u' (u b) := (Set.ext_iff.1 (hOu b) (u b)).1 (IsTranslate.refl _)
    have hbv : IsTranslate v' (v b) := (Set.ext_iff.1 (hOv b) (v b)).1 (IsTranslate.refl _)
    refine ⟨⟨b, congrArg₂ juxtapose (hu'.exists_of_isTranslate hJ.1 hbu).2
      (hv'.exists_of_isTranslate hJ.1 hbv).2⟩, k, hk, fun ε hε => ?_⟩
    obtain ⟨r₁, hr₁⟩ := GLUB.exists_translate_eq hbu
    obtain ⟨r₂, hr₂⟩ := GLUB.exists_translate_eq hbv
    have hsh : ∀ (u : C(closedBall (0 : ℂ) 1, X)) (r : ℝ),
        GLUB.stripCurve e u = fun s t => GLUB.stripCurve e (translate r u) s (t + -r) := fun u r =>
      funext fun s => funext fun t => congrArg e (by rw [GLUB.translate_stripPointIn,
        neg_add_cancel_right])
    obtain ⟨ε', hε', hsub⟩ := GLUB.exists_isNearBroken_of_shift
      (GLUB.hasLimits_stripCurve he.continuous (hu b).isWhitneyDisk)
      (GLUB.hasLimits_stripCurve he.continuous (hv b).isWhitneyDisk) (-r₁) (-r₂) hε
    filter_upwards [hnear ε' hε'] with n hn
    refine hsub _ ?_
    rw [← hr₁, ← hr₂, ← hsh, ← hsh]
    exact hn

end SeidelSmith
