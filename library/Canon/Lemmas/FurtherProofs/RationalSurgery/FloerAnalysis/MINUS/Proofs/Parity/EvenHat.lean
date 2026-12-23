/-
The parity of a band pair with one basepoint vanishes.
-/
import Canon.FloerAnalysis.CountsInNiceDiagrams.Proofs
import Canon.Lemmas.FloerAnalysis.ISO.BandPairTop
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.Parity.Deformation

/-!
# The parity of a band pair

In a band pair the multiplicities of a class with a holomorphic disc are bounded by its multiplicity
at the basepoint: the values on the two lenses of a band are at least minus that multiplicity and
add up to at most one.  So the basepoint alone gives inputs of the degeneration parity, and since
the hat differential of a band pair vanishes at generic paths, the parity vanishes.

## Main results

* `FloerAnalysis.Degeneration.hatDifferential_single_apply`: the hat differential counts the discs
  of exponent zero at the basepoint.
* `FloerAnalysis.Isotopy.PairRealisation.squareInputs`: the inputs at the basepoint.
* `FloerAnalysis.Isotopy.IsBandPair.parity_eq_zero`: the parity vanishes.
-/

open scoped Manifold ContDiff ENNReal
open Set Function HeegaardFloer Manifold3

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

namespace Degeneration

open _root_.FloerAnalysis.Degeneration

/-- At the one basepoint the hat differential counts the discs of exponent zero. -/
theorem hatDifferential_single_apply {D : PointedDiagram} (hk : D.k = 1) (i : Fin D.k)
    {J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
    (h : SquareInputs D.lower D.upper (fun _ : Fin 1 => D.w i) J) (x y : D.Generator) :
    D.hatDifferential J (Finsupp.single x 1) y =
      (Nat.card {t : Disc D.lower D.upper J x y //
        exponent D.lower D.upper (fun _ : Fin 1 => D.w i) t.1.1 = 0} : ZMod 2) := by
  classical
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ D.lower) ∩
      torus.model SymmetricProductSpace.mk (range ∘ D.upper)) := D.finite_generator
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  set a := range ∘ D.lower
  set b := range ∘ D.upper
  let C := {φ : WhitneyClass (torus a) (torus b) x.1 y.1 //
    IsMaslovIndex a b φ 1 ∧ ((∀ μ, IsMaslovIndex a b φ μ → μ = 1) ∧ IsWFree a b D.w φ)}
  -- a class with a disc has exponent zero exactly when it avoids the basepoint
  have hfree : ∀ φ : WhitneyClass (torus a) (torus b) x.1 y.1,
      (Degeneration.Orbits D.lower D.upper J φ).Nonempty →
      (exponent D.lower D.upper (fun _ : Fin 1 => D.w i) φ = 0 ↔ IsWFree a b D.w φ) := by
    intro φ hne
    obtain ⟨n, hn, hu⟩ := existsUnique_mult φ (h.off 0)
    have hn0 := h.nonneg x y φ hne 0 n hn
    have he := exponent_apply (i := (0 : Fin 1)) h.off hn
    constructor
    · intro h0 j m
      obtain rfl := Subsingleton.elim j i
      rw [h0, Finsupp.zero_apply] at he
      obtain rfl : n = 0 := by omega
      exact ⟨hu m, fun hm => hm ▸ hn⟩
    · intro hw
      obtain rfl : n = 0 := (hw i n).1 hn
      exact Finsupp.ext fun j => by rw [Subsingleton.elim j 0, he]; rfl
  let E : (Σ φ : C, ↥(Degeneration.Orbits D.lower D.upper J φ.1)) ≃
      {t : Disc D.lower D.upper J x y //
        exponent D.lower D.upper (fun _ : Fin 1 => D.w i) t.1.1 = 0} :=
    { toFun := fun s => ⟨⟨⟨s.1.1, s.1.2.1⟩, s.2⟩, (hfree s.1.1 ⟨_, s.2.2⟩).2 s.1.2.2.2⟩
      invFun := fun t => ⟨⟨t.1.1.1, t.1.1.2, fun μ hμ =>
        (TR.existsUnique_isMaslovIndex t.1.1.1).unique hμ t.1.1.2,
        (hfree t.1.1.1 ⟨_, t.1.2.2⟩).1 t.2⟩, t.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have := h.finite x y 0
  have : Finite (Σ φ : C, ↥(Degeneration.Orbits D.lower D.upper J φ.1)) := Finite.of_equiv _ E.symm
  show hatFloerDifferential _ a b D.w D.w J (Finsupp.single x 1) y = _
  refine (HatDifferential.single_apply x y).trans
    ((HatDifferential.diskCount_eq_natCard this).trans ?_)
  exact congrArg Nat.cast (Nat.card_congr E)

end Degeneration

namespace Isotopy.PairRealisation

open _root_.FloerAnalysis.Isotopy

variable {D : PointedDiagram} (R : PairRealisation D)

include R in
/-- In a band pair the multiplicities of a non-negative domain are bounded by that at the one
basepoint. -/
theorem domain_le (hk : D.k = 1) (i : Fin D.k) {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {f : D.Surface → ℤ} (hf : FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (hpos : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p) {p : D.Surface}
    (hp : p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) : f p ≤ 2 * f (D.w i) + 1 := by
  classical
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  obtain ⟨x, rfl⟩ := R.bijective_generator.surjective x
  obtain ⟨y, rfl⟩ := R.bijective_generator.surjective y
  set a := range ∘ D.lower
  set b := range ∘ D.upper
  set c := f (D.w i)
  set g : D.Surface → ℤ := fun q => f q - c with hg
  have hgc : ∀ z ∉ curveUnion a ∪ curveUnion b,
      ∀ q ∈ connectedComponentIn (curveUnion a ∪ curveUnion b)ᶜ z, g q = g z := fun z hz q hq => by
    simp only [hg, hf.eq_of_mem_connectedComponentIn (fun k => (D.isClosed_circles k).1)
      (fun k => (D.isClosed_circles k).2) hz hq]
  have hgw : ∀ w ∈ range D.w, g w = 0 := forall_mem_range.2 fun j => by
    rw [Subsingleton.elim j i]
    exact sub_self _
  have heq := R.table.eqOn_spread hgc hgw
  set u := fun n => regionValue g (R.table.region n)
  have hcor : DomainBoundary.HasCorners (⋃ k, range (D.lower k)) (⋃ k, range (D.upper k)) g
      (R.generator x).1 (R.generator y).1 := fun q hq => by
    obtain ⟨Ψ, hΨ, hax, hs⟩ :=
      hf.hasCorners D.isCurveFamily_lower D.isCurveFamily_upper D.crosses q hq
    refine ⟨Ψ, hΨ, hax, Eq.trans ?_ hs⟩
    simp only [hg, CornerChart.alternatingSum]
    ring
  -- the values on the lenses of a band add up to the difference of the choices
  have hpair : ∀ k, pairValue u k = choiceDiff x y k := fun k => by
    have := DomainBoundary.HasCorners.alternatingSum_eq hcor hgc
      (R.table.crossing (k, true)).2 one_ne_zero (R.table.straightening (k, true))
      (R.table.axes (k, true))
    have hquad : ∀ j, g (quadrantPoint (CornerChart.onUniv (R.table.chart (k, true))) j) =
        R.table.quarterValue u (k, true) j := fun j => by
      rw [← R.table.spread_quadrantPoint]
      refine heq ?_
      rcases hq : R.table.quarter (k, true) j with _ | n
      · obtain ⟨w, -, hw⟩ := R.table.quarter_none _ j hq
        exact connectedComponentIn_nonempty_iff.1 ⟨w, hw⟩
      · exact RegionTable.mem_offCurves (R.table.region_mem n) (R.table.quarter_some _ j n hq)
    rw [R.count_generator, R.count_generator] at this
    rw [CornerChart.alternatingSum, hquad, hquad, hquad, hquad,
      (R.quarterValue_sums u (k, true)).1] at this
    simpa [choiceDiff] using this
  have hlow : ∀ n, -c ≤ u n := fun n => by
    obtain ⟨q, hq⟩ := R.table.region_nonempty n
    have hq0 := RegionTable.mem_offCurves (R.table.region_mem n) hq
    have h1 : g q = u n := RegionTable.apply_eq_regionValue hgc (R.table.region_mem n) hq
    have := hpos q hq0
    simp only [hg] at h1
    omega
  have hup : ∀ n, u n ≤ c + 1 := by
    rintro ⟨k, s⟩
    have h1 := hpair k
    have h2 := hlow (k, true)
    have h3 := hlow (k, false)
    rw [pairValue, choiceDiff] at h1
    cases s <;> (split_ifs at h1 <;> omega)
  have hc : 0 ≤ c := hpos _ (D.w_notMem i)
  have h1 : g p = R.table.spread u p := heq hp
  have h2 : R.table.spread u p ≤ c + 1 := by
    unfold RegionTable.spread
    split_ifs
    exacts [hup _, by omega]
  simp only [hg] at h1
  omega

/-- **The inputs of the degeneration parity at the basepoint** of a band pair. -/
theorem squareInputs [Fact (1 ≤ (3 : ℝ≥0∞))] (R : PairRealisation D) (hk : D.k = 1) (i : Fin D.k)
    (A : AnalyticData D)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) (hreg : D.IsMinusRegular 3 J) :
    Degeneration.SquareInputs D.lower D.upper (fun _ : Fin 1 => D.w i) J := by
  classical
  obtain ⟨F, ⟨hmfin, -, -, -, -, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨l, w, -, hw⟩ := hmfin.fin_param
  have hS := A.squareInputs (p := 3) (by norm_num) ENNReal.ofNat_ne_top hJ hreg hk hw
  have hoff : ∀ _ : Fin 1, D.w i ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
    fun _ => D.w_notMem i
  have hnn : ∀ {x y : D.Generator} {φ : Degeneration.Cls D.lower D.upper x y},
      (Degeneration.Orbits D.lower D.upper J φ).Nonempty →
      ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), ∀ n,
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q φ n → 0 ≤ n := by
    rintro x y φ ⟨-, u, hu, rfl⟩ q hq n hn
    exact GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ hu hq hn
  refine ⟨hoff, fun x y k => ?_, fun x y φ hφ _ n hn => hnn hφ _ (D.w_notMem i) n hn, hS.even⟩
  set M : Fin l →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => 2 * k 0 + 1
  have hle : ∀ t : {t : Degeneration.Disc D.lower D.upper J x y //
      Degeneration.exponent D.lower D.upper (fun _ : Fin 1 => D.w i) t.1.1 = k},
      Degeneration.exponent D.lower D.upper w t.1.1.1 ∈ Iic M := fun ⟨⟨φ, O⟩, ht⟩ j => by
    obtain ⟨f, hf⟩ := exists_isDomain φ.1
    have hne : (Degeneration.Orbits D.lower D.upper J φ.1).Nonempty := ⟨O.1, O.2⟩
    have hpos : ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f q := fun q hq =>
      hnn hne q hq _ ((hf q hq _).2 rfl)
    have hwj := hS.off j
    have h1 := R.domain_le hk i hf hpos hwj
    have h2 := hpos _ hwj
    have h3 := Degeneration.exponent_apply hS.off ((hf _ hwj _).2 rfl)
    have h4 := Degeneration.exponent_apply (i := 0) hoff ((hf _ (D.w_notMem i) _).2 rfl)
    have h5 := hpos _ (D.w_notMem i)
    have h6 : Degeneration.exponent D.lower D.upper (fun _ : Fin 1 => D.w i) φ.1 0 = k 0 :=
      DFunLike.congr_fun ht 0
    have h7 : M j = 2 * k 0 + 1 := by simp [M]
    refine h3.trans_le ?_
    omega
  have := fun e => hS.finite x y e
  have : Finite ↥(Iic M) := (finite_Iic M).to_subtype
  exact Finite.of_injective (β := Σ e : ↥(Iic M), {t : Degeneration.Disc D.lower D.upper J x y //
    Degeneration.exponent D.lower D.upper w t.1.1 = e.1})
    (fun t => ⟨⟨_, hle t⟩, t.1, rfl⟩) fun t t' e => Subtype.ext (congrArg (fun s => s.2.1) e)

end Isotopy.PairRealisation

/-- **The parity of a band pair with one basepoint vanishes.** -/
theorem Isotopy.IsBandPair.parity_eq_zero [Fact (1 ≤ (3 : ℝ≥0∞))] {D : PointedDiagram}
    {G : Fin D.d → ℝ × ℝ → D.Surface} (h : Isotopy.IsBandPair D G) (hk : D.k = 1) (A : AnalyticData
        D)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) (hr : D.IsMinusRegular 3 J) (x : D.Generator) :
    Degeneration.parity D.lower D.upper J x = 0 := by
  have := D.finite_generator
  obtain ⟨R, -⟩ := h.exists_pairRealisation
  have hnice := R.isNiceDiagram
  obtain ⟨U, hU, hUd, hUP⟩ := counts_in_nice_diagrams_polygonDomain D A hnice
  have hzero : A.HoldsForGenericPath fun K => D.hatDifferential K = 0 :=
    h.holdsForGenericPath_eq_zero
      (fun _ _ _ _ hf hw hi hpos => Cells.isEmptyPolygon_of_index_one hnice hf hpos
        ((hf.isWFree_iff D.w_notMem).1 hw)
        (D.maslovIndex_eq_measures _ _ hi hf))
      ⟨U, hU, hUd, fun K hK a b φ hw hμ =>
        ⟨fun f hf hp => ((hUP K hK a b φ hw hμ).1 f hf hp).2, (hUP K hK a b φ hw hμ).2⟩⟩
  obtain ⟨K, hK0, hK, hKr⟩ := A.toNearlySymmetricData.exists_of_holdsForGenericPath hzero
    (D.holdsForGenericPath_isMinusRegular hk A)
  let i : Fin D.k := ⟨0, by omega⟩
  have hS := R.squareInputs hk i A hK hKr
  rw [Degeneration.parity_eq_of_isPath hk A (by norm_num) ENNReal.ofNat_ne_top hJ hr hK hKr x]
  refine Degeneration.parity_eq_zero_of_even D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    hS (fun y => ?_) fun y => ?_
  · rw [← Degeneration.hatDifferential_single_apply hk i hS x y, hK0]
    rfl
  · rw [← Degeneration.hatDifferential_single_apply hk i hS y x, hK0]
    rfl

end FurtherProofs.RationalSurgery.FloerAnalysis
