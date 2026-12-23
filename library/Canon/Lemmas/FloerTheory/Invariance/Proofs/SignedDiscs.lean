/-
Lemmas only: the signed disc counts of a pointed diagram square to zero and have finite support.
-/
import Canon.Lemmas.FloerApplications.Signs.Degeneration.Proofs.SignedSquare
import Canon.Lemmas.FloerApplications.Signs.Degeneration.Proofs.SignedTripleModel
import Canon.Lemmas.FloerAnalysis.Flavours.Equivalence
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.StrongContinuation
import Canon.Lemmas.FloerAnalysis.Flavours.SignedPairCounts

/-!
# The signed discs of each multiplicity

On a pointed diagram with one basepoint and a set of generators closed under classes with a domain
antichain, the signed counts of the discs of index one of each multiplicity at a regular path
convolve with themselves to zero: over a class that does not cover the surface once by the
oriented ends, over one that does by the vanishing of the signed degeneration count.  With a
strong antichain they have finite support (Ozsváth and Szabó, *Holomorphic disks and topological
invariants for closed three-manifolds*, Theorem 4.1 and Lemma 4.14).  The system of orientations
is for any set of paths with those of the data, so the systems of one choice of data and those for
all tamed paths are both covered.

## Main results

* `FloerTheory.convolve_signedDiscs_self_eq_zero`: square zero at every multiplicity.
* `FloerTheory.hasFiniteSupport_signedDiscs`: finite support on a strong antichain.
-/

open scoped Manifold ContDiff ENNReal
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration

noncomputable section

namespace FloerTheory

variable {D : PointedDiagram} (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  (hk : D.k = 1) (hJ : A.IsPath J) (m : Fin D.k) {S : Set D.Generator}
  (o : CoherentOrientation 𝒥 (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))

include A hJ in
/-- A disc at a path of data is non-negative at a basepoint. -/
theorem nonneg_of_disc (x y : D.Generator) (t : Disc D.lower D.upper J x y) (n : ℤ)
    (hn : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) t.1.1 n) : 0 ≤ n := by
  obtain ⟨u, hu, -⟩ := t.2.2
  exact GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ hu (D.w_notMem m) hn

variable [Fact (1 ≤ (3 : ℝ≥0∞))] (hreg : D.IsMinusRegular 3 J) (h𝒥 : ∀ K, A.IsPath K → K ∈ 𝒥)

include A hk hJ hreg h𝒥 in
/-- **The signed counts of every multiplicity square to zero.** -/
theorem convolve_signedDiscs_self_eq_zero (hS : FlavourLevels.IsClassClosed D S)
    (hanti : FlavourLevels.HasDomainAntichain D S) :
    FlavourLevels.convolve
        (fun a b : S => DiscLevels.weightCount (fun _ _ t : _ => t.1.1)
          (fun x y (t : Disc D.lower D.upper J x y) =>
            o.diskSign (x := x) (y := y) J t.1.1 t.2.1) (D.w m) a.1 b.1)
        (fun a b : S => DiscLevels.weightCount (fun _ _ t : _ => t.1.1)
          (fun x y (t : Disc D.lower D.upper J x y) =>
            o.diskSign (x := x) (y := y) J t.1.1 t.2.1) (D.w m) a.1 b.1) = 0 := by
  classical
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨l, w, hw⟩ := A.exists_range_eq_marked
  have := D.finite_generator
  have : Finite S := Subtype.finite
  have hz : D.w m ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := D.w_notMem m
  have hnn := nonneg_of_disc A hJ m
  have hclosed : ∀ x y : D.Generator, x ∈ S → Nonempty (Cls D.lower D.upper x y) → y ∈ S :=
    fun x y hx hc => (hS x y hc).1 hx
  have hfin : ∀ x ∈ S, ∀ y ∈ S, ∀ n,
      Finite (DiscLevels.LevelDisc D.lower D.upper (D.w m) J x y n) :=
    fun x hx y hy n => A.finite_levelDisc hp hp' hJ hreg hk m hw hanti hx hy n
  have hpairs := FarFloer.Signs.Degeneration.hasSignedPairs_of_isMinusRegular A hk hp hp' hJ hreg
    h𝒥 o
  have hfull := FarFloer.Signs.Degeneration.signedFull_eq_zero hk A hJ hreg h𝒥 o
  funext x v n
  have := DiscLevels.finite_pairs (A := Disc D.lower D.upper J) (B := Disc D.lower D.upper J)
    (f := fun _ _ s => s.1.1) (g := fun _ _ s => s.1.1) hz hnn hnn hclosed hfin hfin x.2 v.2 n
  rw [DiscLevels.convolve_weightCount hz hnn hnn hclosed hfin hfin x v n]
  -- the pairs are sorted by their class, or gathered where they cover the surface once
  refine FarFloer.Signs.Degeneration.finsum_eq_zero_of_fibres _
    (fun t : {t : Composable D.lower D.upper J x.1 v.1 //
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) (glue t) n} =>
      if x.1 = v.1 ∧ IsFull D.lower D.upper (glue t.1) then none else some (glue t.1)) ?_
  rintro (_ | χ)
  · by_cases hxv : x.1 = v.1 ∧ n = 1
    · obtain ⟨x, hx⟩ := x
      obtain ⟨v, hv⟩ := v
      obtain ⟨rfl, rfl⟩ := hxv
      refine Eq.trans ?_
        ((FarFloer.Signs.Degeneration.finsum_full_eq_signedFull (o := o) x).trans (hfull x))
      refine finsum_eq_of_bijective (fun t => ⟨t.1.1, ?_⟩) ⟨?_, ?_⟩ fun t => rfl
      · by_contra hn
        exact absurd t.2 (by simp [hn])
      · exact fun t t' h => Subtype.ext (Subtype.ext (congrArg Subtype.val h :))
      · exact fun t => ⟨⟨⟨t.1, t.2 _ hz⟩, if_pos ⟨rfl, t.2⟩⟩, rfl⟩
    · refine @finsum_of_isEmpty _ _ _ ⟨fun ⟨⟨t, hn⟩, ht⟩ => hxv ?_⟩ _
      split_ifs at ht with hf
      exact ⟨hf.1, (existsUnique_mult (glue t) hz).unique hn (hf.2 _ hz)⟩
  · by_cases hχ : ¬ (x.1 = v.1 ∧ IsFull D.lower D.upper χ) ∧
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) χ n ∧
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ 2
    · obtain ⟨hnf, hn, h2⟩ := hχ
      refine Eq.trans ?_ ((FarFloer.Signs.Degeneration.finsum_glue_eq (o := o) χ).trans
        (hpairs x.1 v.1 χ h2 hnf))
      refine finsum_eq_of_bijective (fun t => ⟨t.1.1, ?_⟩) ⟨?_, ?_⟩ fun t => rfl
      · have ht := t.2
        split_ifs at ht
        exact Option.some_injective _ ht
      · exact fun t t' h => Subtype.ext (Subtype.ext (congrArg Subtype.val h :))
      · rintro ⟨t, rfl⟩
        exact ⟨⟨⟨t, hn⟩, if_neg hnf⟩, rfl⟩
    · refine @finsum_of_isEmpty _ _ _ ⟨fun ⟨⟨t, hn⟩, ht⟩ => hχ ?_⟩ _
      split_ifs at ht with hf
      obtain rfl := Option.some_injective _ ht
      exact ⟨hf, hn, (isMaslovIndex_juxtapose D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
        x.1.2 t.1.2 v.1.2 t.2.1.1.2 t.2.2.1.2 2).2 rfl⟩

omit [Fact (1 ≤ (3 : ℝ≥0∞))] hreg in
include A hk hJ in
/-- **The signed counts have finite support** on a set with a strong domain antichain. -/
theorem hasFiniteSupport_signedDiscs (hp : 2 < p) (hp' : p ≠ ⊤) (hreg : D.IsMinusRegular p J)
    (hanti : FlavourLevels.HasStrongDomainAntichain D S) :
    FlavourLevels.HasFiniteSupport
      (fun a b : S => DiscLevels.weightCount (fun _ _ t : _ => t.1.1)
        (fun x y (t : Disc D.lower D.upper J x y) =>
          o.diskSign (x := x) (y := y) J t.1.1 t.2.1) (D.w m) a.1 b.1) where
  neg a b n hn := DiscLevels.weightCount_of_neg (nonneg_of_disc A hJ m) a.1 b.1 hn
  finite a b := by
    have := A.finite_disc_of_strong hp hp' hk hanti hJ hreg a.2 b.2
    exact (DiscLevels.finite_setOf_exists_isClassMultiplicity
      (fun t : Disc D.lower D.upper J a.1 b.1 => t.1.1) (D.w_notMem m)).subset fun n hn =>
        (DiscLevels.nonempty_of_weightCount_ne_zero hn).elim fun t => ⟨t.1, t.2⟩

end FloerTheory
