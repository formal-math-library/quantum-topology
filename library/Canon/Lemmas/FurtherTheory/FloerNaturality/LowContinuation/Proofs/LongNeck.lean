/-
The path of a stabilisation with a long neck is regular in low index.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.LowContinuation.CarriedTransversality
import Canon.Lemmas.FurtherTheory.FloerNaturality.LowContinuation.Proofs.TransverseClass
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.CarriedClasses
import Canon.Lemmas.FloerTheory.Naturality.StabilisationCounts
import Canon.Lemmas.FurtherProofs.FloerNaturality.CrossingClass.Proofs.KeepsClass

/-!
# Long necks are regular in low index

The discs of a placed connected sum are those of the connected sum.  So, when the neck of a
stabilisation is long for a `Spin^c` structure, its path is regular in low index on the generators
of this structure.

## Main results

* `FurtherTheory.FloerNaturality.hasRegularLowDiscs_of_isPlacedBy`: transversality in low index.
* `FurtherTheory.FloerNaturality.isLowRegular_of_isLongNeck`: regularity in low index.
-/

open scoped Manifold ContDiff ENNReal
open Set Metric HeegaardFloer FloerAnalysis FloerTheory.NaturalityStabilisation
  FurtherProofs.CrossingClass
open FloerAnalysis.AnalyticBridge (pointed data)

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {X : BasedThreeManifold} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath} {J' : D'.StructurePath}
  {K : StabilisationDatum D J}

/-- The tuple `x × {c}` on a placed connected sum is carried from the connected sum. -/
theorem exists_appendsCrossing_id {ε : Ioo (0 : ℝ) (1 / 4)} {h : K.ConnectedSum ε ≃ₜ D'.Surface}
    (e : D'.genus + 1 - 1 = D.genus + 1) {x : D.SymProduct} {x' : D'.SymProduct}
    (hx : K.AppendsCrossing ε h x x') :
    ∃ x'' : SymmetricProductSpace (K.ConnectedSum ε) (D.genus + 1),
      K.AppendsCrossing ε id x x'' ∧ Carries h x'' x' := by
  obtain ⟨p, σ, hp, rfl⟩ := hx
  refine ⟨SymmetricProductSpace.mk (joinTuple (K.oldPart ε) (K.newPart ε)
    ((finCongr e).symm.trans σ) (p, K.crossing)), ⟨p, _, hp, rfl⟩, _, finCongr e, rfl, ?_⟩
  refine congrArg SymmetricProductSpace.mk (funext fun i => ?_)
  simp [joinTuple]

/-- The circles of a placed connected sum are carried from the connected sum, in some order. -/
theorem exists_equiv_curves {ε : Ioo (0 : ℝ) (1 / 4)} {h : K.ConnectedSum ε ≃ₜ D'.Surface}
    (hp : K.IsPlacedBy ε D' J' h) :
    ∃ π ρ : Fin (D'.genus + 1 - 1) ≃ Fin (D.genus + 1),
      (∀ i, range (D'.lower i) = h '' K.lowerCurves ε (π i)) ∧
        ∀ i, range (D'.upper i) = h '' K.upperCurves ε (ρ i) := by
  obtain ⟨σ, ρ, hσ, hρ⟩ := exists_numbering hp
  refine ⟨σ.trans (finSuccEquiv D.genus).symm, ρ.trans (finSuccEquiv D.genus).symm,
    fun i => (hσ i).trans ?_, fun i => (hρ i).trans ?_⟩
  · rw [Equiv.trans_apply]
    rcases σ i with _ | k <;> exact image_comp _ _ _
  · rw [Equiv.trans_apply]
    rcases ρ i with _ | k <;> exact image_comp _ _ _

/-- **The discs of low index of a placed connected sum** are cut out transversally when those of the
connected sum are. -/
theorem hasRegularLowDiscs_of_isPlacedBy {ε : Ioo (0 : ℝ) (1 / 4)}
    {h : K.ConnectedSum ε ≃ₜ D'.Surface} (e : D'.genus + 1 - 1 = D.genus + 1)
    (hp : K.IsPlacedBy ε D' J' h)
    (hreg : HasRegularLowDiscs (K.lowerCurves ε)
      (K.upperCurves ε)
      {x' | ∃ x ∈ D.spinGenerators s, K.AppendsCrossing ε id x.1 x'} (K.path ε)) :
    HasRegularLowDiscs (range ∘ D'.lower) (range ∘ D'.upper)
      (Subtype.val '' D'.spinGenerators s) J' := by
  obtain ⟨π, ρ, hπ, hρ⟩ := exists_equiv_curves hp
  refine hasRegularLowDiscs_of_intertwinesPaths e hp.1 hp.2.1 hp.2.2.1 (K.isJoinedPath ε).1 hπ hρ ?_
    hreg
  rintro _ ⟨x', hx', rfl⟩
  obtain ⟨g, hg⟩ := exists_generatorEquiv hp
  obtain ⟨x, rfl⟩ := g.surjective x'
  have hx := (hg x _).2 rfl
  obtain ⟨x'', hx'', hc⟩ := exists_appendsCrossing_id e hx
  exact ⟨x'', ⟨x, (mem_spinGenerators_iff_of_appendsCrossing hp s hx).2 hx', hx''⟩, hc⟩

/-- **Long necks are regular in low index** on the generators of the `Spin^c` structure. -/
theorem isLowRegular_of_isLongNeck {ε : ℝ} (long : IsLongNeck K ε s J')
    (hd : 0 < D'.genus + 1 - 1) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) :
    IsLowRegular (D := pointed D' hd) p (D'.spinGenerators s) J' := by
  obtain ⟨⟨hg, hε, h, hpl⟩, hJ', hlong⟩ := long
  obtain ⟨η, hη, hdiscs⟩ := hlong ε hε.1 le_rfl
  obtain rfl : η = ⟨ε, hε⟩ := Subtype.ext hη
  exact isLowRegular_of_hasRegularLowDiscs (data D' hd) hJ' hp hp'
    (hasRegularLowDiscs_of_isPlacedBy (by omega) hpl fun x' ⟨x, hx, hxx⟩ y' ⟨y, hy, hyy⟩ =>
      (hdiscs x hx y hy x' y' hxx hyy).2.1)

/-- **Long necks have the coefficients of the diagram.** -/
theorem levelCount_eq_of_isLongNeck {ε : ℝ} (long : IsLongNeck K ε s J')
    {hε : ε ∈ Ioo (0 : ℝ) (1 / 4)} {h : K.ConnectedSum ⟨ε, hε⟩ ≃ₜ D'.Surface}
    (hp : K.IsPlacedBy ⟨ε, hε⟩ D' J' h) {x y : D.Generator} (hx : x ∈ D.spinGenerators s)
    (hy : y ∈ D.spinGenerators s) {x' y' : D'.Generator} {n : ℤ}
    (hxx : K.AppendsCrossing ⟨ε, hε⟩ h x.1 x'.1) (hyy : K.AppendsCrossing ⟨ε, hε⟩ h y.1 y'.1)
    (hfin : Finite (DiscLevels.LevelDisc D.lower D.upper D.basepoint J x y n)) :
    levelCount SymmetricProductSpace.mk (range ∘ D'.lower) (range ∘ D'.upper) D'.basepoint J'
        x'.1 y'.1 n =
      levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J
        x.1 y.1 n := by
  have e : D'.genus + 1 - 1 = D.genus + 1 := by have := long.1.1; omega
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨x'', hx'', hcx⟩ := exists_appendsCrossing_id e hxx
  obtain ⟨y'', hy'', hcy⟩ := exists_appendsCrossing_id e hyy
  obtain ⟨η, hη, hdiscs⟩ := long.2.2 ε hε.1 le_rfl
  obtain rfl : η = ⟨ε, hε⟩ := Subtype.ext hη
  obtain ⟨-, -, Θ, hΘ⟩ := hdiscs x hx y hy x'' y'' hx'' hy''
  obtain ⟨π, ρ, hπ, hρ⟩ := exists_equiv_curves hp
  obtain ⟨Ψ, hΨ⟩ := exists_equiv_isCarriedClass e hp.1 hp.2.1 hp.2.2.1 hπ hρ hcx hcy (p := 3)
    (by norm_num) ENNReal.ofNat_ne_top
  obtain ⟨Λ, hΛ⟩ := exists_homeomorph_indexOneModuli Ψ (fun φ => ((hΨ φ).isMaslovIndex_iff 1).symm)
    fun φ => (hΨ φ).nonempty_homeomorph
  refine levelCount_eq (Θ.trans Λ).toEquiv (fun u m => ?_) hfin
  have hb := mem_offCurves_iff.1 (basepoint_mem_offCurves (D := D))
  rw [show ((Θ.trans Λ).toEquiv u).1.1 = Ψ (Θ u).1.1 from hΛ _, hp.2.2.2.2.2.1]
  exact (hΘ u D.basepoint basepoint_notMem_disc hb.1 hb.2 m).trans
    ((hΨ _).isClassMultiplicity_iff _ m).symm

end FurtherTheory.FloerNaturality

end
