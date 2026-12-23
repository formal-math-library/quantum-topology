import Canon.Lemmas.FloerTheory.AbsoluteGrading.Invariant.Laws
import Canon.Lemmas.FloerAnalysis.CLS.IndexShift
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.FloerAnalysis.SpinClass.GeneratorClass
import Canon.Lemmas.HeegaardFloer.PointModel
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.Orientation.Torsor.Proofs.Duality
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinClass.Proofs.JoinedOfClass
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinPairing.Proofs.PositiveFrame
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinPairing.TuplePairing

/-!
# Torsion structures

The first Chern class of a torsion structure pairs to zero with every periodic domain.  Hence a
diagram that the flavour `+` admits for it is admissible, and the index formula gives every class
from a generator of the structure to itself the index `2 n`, `n` its multiplicity at the
basepoint: the generators of the structure are a graded set.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.chernPairing_eq_zero`: the pairings.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.isAdmissible_pointed`: admissibility.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.isGradedSet_spinGenerators`: the graded set.
-/

open scoped Manifold ContDiff

open Set Function HeegaardFloer FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis
  FloerAnalysis.FlavourLevels

open HeegaardFloer.CurveFamily

open FloerAnalysis.AnalyticBridge (pointed)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {s : Manifold.VectorFieldClass (𝓡 3) M}

/-- **A torsion structure pairs to zero.** -/
theorem chernPairing_eq_zero (hs : HasTorsionChernClass o s) {g : ℕ} {H₁ H₂ : Set M}
    {α β : Fin g → Circle → M} {φ : M → ℤ} {k : ℤ}
    (h : HasChernPairing o H₁ H₂ α β φ s k) : k = 0 := by
  obtain ⟨e, he, u, hu, θ, ho, hus, hu', hθ, hθ1, -, hk⟩ := h
  rw [hs e he u hu θ ho hus hu' hθ hθ1] at hk
  exact_mod_cast (by simpa using hk : (k : ℝ) = 0)

/-- **A diagram that `+` admits for a torsion structure is admissible.** -/
theorem isAdmissible_pointed (hs : HasTorsionChernClass o s) (D : AnalyticDiagram o)
    (hd : 0 < D.genus + 1 - 1) (hD : D.IsAdmissibleFor .plus s) :
    (pointed D hd).IsAdmissible := by
  intro φ hφ hpos p hp
  have hι := D.isDiagram.complexStructure
  have hinj := hι.isEmbedding.injective
  have hsp := D.isDiagram.isPointed
  have : ConnectedSpace M := hsp.isHeegaardSplitting.connectedSpace
  have he : extend D.inclusion φ 0 ∘ D.inclusion = φ := funext fun x => hinj.extend_apply φ 0 x
  have hφ' : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower)
      (Manifold3.circleSet D.upper) {D.basepoint} φ := by
    have hw : range (pointed D hd).w = {D.basepoint} := range_const
    rwa [hw] at hφ
  have himg := Diag.isPeriodicDomain_image hι.isEmbedding (φ := extend D.inclusion φ 0)
    (by rwa [he])
  rw [image_univ, hι.range_eq, ← Manifold3.circleSet_comp, ← Manifold3.circleSet_comp,
    image_singleton] at himg
  have hset : (D.lowerBody ∩ D.upperBody) \ (Manifold3.circleSet (fun i => D.inclusion ∘ D.lower i)
      ∪ Manifold3.circleSet fun i => D.inclusion ∘ D.upper i) =
      D.inclusion '' (univ \ (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper)) := by
    rw [Manifold3.circleSet_comp, Manifold3.circleSet_comp, ← hι.range_eq, ← image_univ,
      Manifold3.image_sdiff_union hinj]
  by_contra hne
  obtain ⟨e, hfr, ho⟩ := SpinPairing.exists_positive_frame o
  obtain ⟨θ, hθ⟩ := Orientation.exists_isDual_of_isPeriodicDomain o hsp himg
  obtain ⟨k, hk⟩ := SpinAdmissible.exists_hasChernPairing o hfr ho
    (θ := fun y => (θ y : ℂ)) (continuous_subtype_val.comp θ.continuous)
    (fun y => Circle.norm_coe _) hθ s
  rw [chernPairing_eq_zero hs hk] at hk
  obtain ⟨-, y, hy, hneg⟩ := hD.2 (by simp [Flavour.plus]) _ himg
    ⟨D.inclusion p, hset ▸ mem_image_of_mem _ hp, by rwa [hinj.extend_apply]⟩ hk
  rw [hset] at hy
  obtain ⟨q, hq, rfl⟩ := hy
  rw [hinj.extend_apply] at hneg
  exact (hpos q hq).not_gt hneg

/-- **A class from a generator of a torsion structure to itself** has index twice its
multiplicity at the basepoint. -/
theorem isTorsionAt_of_mem_spinGenerators (hs : HasTorsionChernClass o s) (D : AnalyticDiagram o)
    (hd : 0 < D.genus + 1 - 1) {x : D.Generator} (hx : x ∈ D.spinGenerators s) :
    IsTorsionAt (pointed D hd) x := by
  intro m hm
  set P := pointed D hd
  have hD := D.isDiagram.isPointed
  have hsp := hD.isHeegaardSplitting
  have : ConnectedSpace M := hsp.connectedSpace
  obtain ⟨e, he, ho⟩ := SpinPairing.exists_positive_frame o
  have hι := D.isDiagram.complexStructure
  let j : D.Surface ≃ₜ ↥(D.lowerBody ∩ D.upperBody) :=
    hι.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hι.range_eq)
  obtain ⟨eS⟩ := hsp.nonempty_homeomorph_inter_standard
  have hS : Surface.IsOfType D.Surface D.genus 0 0 :=
    Surface.isOfType_of_homeomorph_standard (j.trans eS)
  have : ConnectedSpace P.Surface := hS.connectedSpace
  have : CompactSpace P.Surface := hS.compactSpace
  obtain ⟨φ, μ, nw, hμ, hn, rfl⟩ := hm
  obtain ⟨f, hf⟩ := exists_isDomain φ
  set n := nw (0 : Fin 1) with hn0
  have hfz : f D.basepoint = n :=
    ((hf D.basepoint (P.w_notMem (0 : Fin 1)) _).1 (hn (0 : Fin 1))).symm
  have ha := P.isCurveFamily_lower
  have hb := P.isCurveFamily_upper
  set Q : P.Surface → ℤ := fun q => f q - n with hQ
  have hQper : Manifold3.IsPeriodicDomain univ (⋃ k, range (D.lower k)) (⋃ k, range (D.upper k))
      {D.basepoint} Q := hf.isPeriodicDomain_sub_const ha.isClosed_range hb.isClosed_range
    (fun q hq => by rw [mem_singleton_iff.1 hq, hfz])
  -- the pairing read at the generator
  obtain ⟨p, hpu, hp⟩ := hx
  obtain ⟨⟨a, ha', hau⟩, b, hb', hbu⟩ := x.2
  obtain ⟨π, hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff a p).1 (hau.trans hpu.symm)
  obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff b a).1 (hbu.trans hau.symm)
  have ha'' : a = p ∘ π.symm := funext fun k => by simp [hπ]
  have hp' : IsGeneratorSpinClass D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (D.inclusion D.basepoint) (D.inclusion ∘ a) s := by
    rw [ha'']
    exact SpinClass.isGeneratorSpinClass_comp_perm π.symm hp
  obtain ⟨w, hw, v, hv, hball, hvs⟩ := SpinBalls.isGeneratorSpinClass_iff.1 hp'
  obtain ⟨K, hK, hKe⟩ := SpinPairing.exists_hasChernPairing_tuple (n := D.genus) hD he ho
    hι.contMDiff hι.isEmbedding hι.injective_mfderiv hι.range_eq ha hb P.crosses
    P.contMDiff_lower P.contMDiff_upper hw τ ha' (fun k => by simpa [hτ] using hb' (τ k)) hv hball
    hQper
  rw [hvs] at hK
  rw [chernPairing_eq_zero hs hK] at hKe
  have hpm : pointMeasure (range ∘ P.lower) (range ∘ P.upper) Q x.1 =
      ∑ k, pointMeasureAt (range ∘ P.lower) (range ∘ P.upper) Q (a k) := by
    rw [← hau]
    exact IND.pointMeasure_mk _ _ _ _
  -- the index formula
  have hQreg : ∀ R ∈ regions (range ∘ P.lower) (range ∘ P.upper), ∀ q ∈ R,
      Q q = regionValue Q R := fun R hR q hq => by
    have hne : R.Nonempty := ⟨q, hq⟩
    have hv : ∀ r ∈ R, f r = regionValue f R := fun r hr =>
      hf.eqOn_region ha.isClosed_range hb.isClosed_range hR hr
    rw [regionValue, dif_pos hne]
    simp only [hQ, hv q hq, hv _ hne.some_mem]
  let C : Cells.CurvePair P.Surface P.d := ⟨fun c => if c then P.upper else P.lower,
    fun c => by cases c <;> assumption, P.crosses⟩
  have hcross : ∀ q ∈ SymmetricProductSpace.points x.1,
      IsCrossing (range ∘ P.lower) (range ∘ P.upper) q := fun q hq =>
    (Cells.CurvePair.isCrossing_iff C).2
      (Cells.CurvePair.mem_crossings_of_mem_points (P := C) x.2 hq)
  have hidx := P.maslovIndex_eq_measures x x hμ hf
  have hfQ : f = fun q => Q q + n := funext fun q => by simp [hQ]
  rw [hfQ, eulerMeasure_add_const ha hb P.crosses P.contMDiff_lower P.contMDiff_upper hQreg,
    pointMeasure_add_const Q n hcross, hpm] at hidx
  rw [show AlgebraicTopology.eulerCharacteristic P.Surface =
    AlgebraicTopology.eulerCharacteristic D.Surface from rfl,
    hS.eulerCharacteristic_eq_of_punctured] at hidx
  have hkey : (μ : ℚ) = ((2 * n : ℤ) : ℚ) := by
    have hgd : (P.d : ℚ) = D.genus := by
      show ((D.genus + 1 - 1 : ℕ) : ℚ) = D.genus
      rw [Nat.add_sub_cancel]
    rw [hgd] at hidx
    push_cast at hKe hidx ⊢
    linear_combination hidx - hKe
  rw [Int.cast_inj.1 hkey]
  show maslovDifference (2 * n) nw = 0
  simp [maslovDifference, n]

/-- **The generators of a torsion structure are graded.** -/
theorem isGradedSet_spinGenerators (hs : HasTorsionChernClass o s) (D : AnalyticDiagram o)
    (hd : 0 < D.genus + 1 - 1) : IsGradedSet (pointed D hd) (D.spinGenerators s) := by
  intro x hx y hy
  obtain ⟨φ⟩ := SpinClass.joined_of_mem_spinGenerators D hx hy
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex (pointed D hd).isCurveFamily_lower
    (pointed D hd).isCurveFamily_upper (pointed D hd).crosses φ
  obtain ⟨f, hf⟩ := exists_isDomain φ
  have hn : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint φ (f D.basepoint) :=
    (hf D.basepoint ((pointed D hd).w_notMem (0 : Fin 1)) _).2 rfl
  have hdeg : (pointed D hd).HasDegreeDifference x y (maslovDifference μ fun _ : Fin 1 => f D.basepoint) :=
    ⟨φ, μ, _, hμ, fun _ => hn, rfl⟩
  refine ⟨_, hdeg, fun d hd' => ?_⟩
  have := isTorsionAt_of_mem_spinGenerators hs D hd hy _ (hd'.symm.trans hdeg)
  omega

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

end
