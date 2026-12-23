import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Twisted
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.DiagramLevels
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.SystemInputs
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.PartClasses

/-!
# The twisted differential of a diagram

On an admissible diagram with one basepoint, at a regular path, the discs of index one between
two generators of a graded set have one multiplicity at the basepoint and so are finitely many.
Hence, at any points off the circles, the twisted differential is defined on such a set and squares
to zero, in particular on the part of a torsion generator.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.twistedInputs`: the inputs on a closed
  graded set.
* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.twistedInputs_part`: the inputs on the
  part of a torsion generator.
* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.holdsForGenericPath_twistedInputs_part`:
  they hold at generic paths. -/

open scoped Manifold ContDiff ENNReal

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration FloerTheory.AbsoluteGrading

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

open _root_.FloerTheory.TorsionNonvanishing

variable {D : PointedDiagram}

/-- Between generators of a graded set all discs of index one have one multiplicity at the
basepoint. -/
theorem exists_forall_disc_isClassMultiplicity (hk : D.k = 1) {G : Set D.Generator}
    (hG : IsGradedSet D G) (m : Fin D.k) (J : D.target.Path D.d) {x y : D.Generator}
    (hx : x ∈ G) (hy : y ∈ G) :
    ∃ n, ∀ t : Disc D.lower D.upper J x y,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) t.1.1 n := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  obtain ⟨M, -, hM⟩ := hG x hx y hy
  refine ⟨(1 - M) / 2, fun t => ?_⟩
  obtain ⟨n, hn, -⟩ := existsUnique_mult t.1.1 (D.w_notMem m)
  have h := hM _ ⟨t.1.1, 1, fun _ => n, t.1.2, fun i => Subsingleton.elim m i ▸ hn, rfl⟩
  rw [maslovDifference, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hk, one_smul] at h
  rw [show (1 - M) / 2 = n by omega]
  exact hn

/-- The part of a generator is closed under classes. -/
theorem part_closed (hk : D.k = 1) (x : D.Generator) (a b : D.Generator) (ha : a ∈ part D x)
    (h : Nonempty (Cls D.lower D.upper a b)) : b ∈ part D x :=
  (mem_part_iff hk).2 <| by
    obtain ⟨φ⟩ := h
    obtain ⟨ψ⟩ := (mem_part_iff hk).1 ha
    exact ⟨juxtapose ψ φ⟩

/-- **The twisted inputs on a closed graded set** of an admissible diagram with one basepoint, at
a regular path. -/
theorem twistedInputs [Fact (1 ≤ (3 : ℝ≥0∞))] (A : AnalyticData D) (hk : D.k = 1)
    (hadm : D.IsAdmissible) {J : D.target.Path D.d} (hJ : A.IsPath J)
    (hreg : D.IsMinusRegular 3 J) {G : Set D.Generator} (hG : IsGradedSet D G)
    (hclosed : ∀ a b : D.Generator, a ∈ G → Nonempty (Cls D.lower D.upper a b) → b ∈ G)
    {l : ℕ} {q : Fin l → D.Surface}
    (hq : ∀ i, q i ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) :
    TwistedInputs D.lower D.upper q J G := by
  obtain ⟨L, v, hv⟩ := A.exists_range_eq_marked
  let m : Fin D.k := ⟨0, by omega⟩
  have hpar : ∀ a, Degeneration.parity D.lower D.upper J a = 0 :=
    fun a => MinusParity.parity_eq_zero MinusParity.systemInputs D hk A hJ hreg a
  have h := A.levelInputs (by norm_num) ENNReal.ofNat_ne_top hJ hreg hk m hv
    (FlavourLevels.hasDomainAntichain_of_isAdmissible hadm G) hclosed fun a _ => hpar a
  refine TwistedInputs.of_levelInputs h hq (fun a b φ hφ i n hn => ?_) fun a ha b hb =>
    exists_forall_disc_isClassMultiplicity hk hG m J ha hb
  obtain ⟨-, u, hu, rfl⟩ := hφ
  exact GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ hu (hq i) hn

/-- **The twisted inputs on the part of a torsion generator.** -/
theorem twistedInputs_part [Fact (1 ≤ (3 : ℝ≥0∞))] (A : AnalyticData D) (hk : D.k = 1)
    (hadm : D.IsAdmissible) {J : D.target.Path D.d} (hJ : A.IsPath J)
    (hreg : D.IsMinusRegular 3 J) {x : D.Generator} (hx : IsTorsionAt D x) {l : ℕ}
    {q : Fin l → D.Surface} (hq : ∀ i, q i ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) :
    TwistedInputs D.lower D.upper q J (part D x) :=
  twistedInputs A hk hadm hJ hreg (isGradedSet_part hx) (part_closed hk x) hq

/-- **At generic paths the twisted inputs hold on every torsion part**, at any points off the
circles. -/
theorem holdsForGenericPath_twistedInputs_part (A : AnalyticData D) (hk : D.k = 1)
    (hadm : D.IsAdmissible) :
    A.HoldsForGenericPath fun J => ∀ x, IsTorsionAt D x → ∀ (l : ℕ) (q : Fin l → D.Surface),
      (∀ i, q i ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) →
        TwistedInputs D.lower D.upper q J (part D x) := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨G, hG, hd, hP⟩ :=
    A.holdsForGenericPath_isMinusRegular (p := 3) (by norm_num) ENNReal.ofNat_ne_top
  exact ⟨G, hG, hd, fun J hJ x hx l q hq =>
    twistedInputs_part A hk hadm (hP J hJ).1 (hP J hJ).2 hx hq⟩

end FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

end
