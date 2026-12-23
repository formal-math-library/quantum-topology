/-
The involutive correction terms of a rational homology sphere in the plus flavour.
-/
import Canon.HeegaardFloer.Involutive.Proofs.InvarianceOfInputs
import Canon.Lemmas.HeegaardFloer.Involutive.PlusTerms
import Canon.Lemmas.HeegaardFloer.Proofs.InvolutiveSandwichVertex
import Canon.Lemmas.FurtherProofs.FloerNaturality.Involutive.Proofs.Intertwiners
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.ModelLoops
import Canon.Lemmas.FurtherProofs.FloerNaturality.TorsionFlavours.Proofs.MinusNaturality
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Proofs.VertexInfinity

/-!
# The involutive correction terms of a rational homology sphere

At a diagram of a rational homology sphere `HF^∞` is one tower.  So the numbers `d̲` and `d̄`, read
from `CF⁻` by localisation, are those that Hendricks and Manolescu read from `HFI⁺`, whatever the
two diagrams and their conjugation maps.

## Main results

* `FurtherProofs.FloerNaturality.exists_isConjugationInvolution_minus`: a conjugation involution
  of `CF⁺` has, up to homotopy, the coefficients of one of `CF⁻`.
* `FloerAnalysis.FloerVertex.isLowerCorrectionTerm_iff_plusFlavour`,
  `FloerAnalysis.FloerVertex.isUpperCorrectionTerm_iff_plusFlavour`: the two readings agree.
-/

open scoped Manifold ContDiff Polynomial LaurentPolynomial
open Polynomial Filter
open FloerAnalysis HeegaardFloer HeegaardFloer.Involutive StatementNotions
open KnotFloer (IsHomogeneous)
open FurtherProofs.DInvariant

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}

/-- **Conjugation involutions of a torsion structure** have, up to homotopy, the coefficients of
conjugation involutions of the minus complexes. -/
theorem exists_isConjugationInvolution_minus (ht : HasTorsionChernClass X.orientation s)
    {p : FloerVertex X f s} {ι : p.Chains →ₗ[ZMod 2] p.Chains} (h : IsConjugationInvolution p p ι) :
    ∃ ψ, IsConjugationInvolution (minusVertex ht p) (minusVertex ht p) ψ ∧
      p.AreHomotopic p ι (inFlavour f ψ) := by
  obtain ⟨hs, -, n, k, Φ, hc, hΦ, e⟩ := h
  obtain ⟨ψ, hψ, ⟨χ, hχ⟩, eψ⟩ := exists_isNaturalityMap_minus ht hΦ
  have hc' : (minusVertex ht p).IsConjugate (minusVertex ht n) k := hc
  have hη := hc'.isEquivariantChainMap_conjugationIso hs hs
  have := AnalyticBridge.finite_generator n.diagram
  have := AnalyticBridge.finite_generator p.diagram
  have he : p.conjugationIso n k =
      inFlavour f ((minusVertex ht p).conjugationIso (minusVertex ht n) k) := by
    have e₁ : p.conjugationIso n k = p.carryTuples n k := if_pos ⟨hc, hs⟩
    have e₂ : (minusVertex ht p).conjugationIso (minusVertex ht n) k =
      (minusVertex ht p).carryTuples (minusVertex ht n) k := if_pos ⟨hc', hs⟩
    rw [e₁, e₂]
    exact (inFlavour_levelMap (hasFiniteSupport_pointCoefficient _)).symm
  refine ⟨ψ ∘ₗ (minusVertex ht p).conjugationIso (minusVertex ht n) k,
    ⟨hs, rfl, minusVertex ht n, k, ψ, hc', hψ, (hχ.1.comp hη).homotopic⟩, e.trans ?_⟩
  exact (congrArg (p.AreHomotopic p _) ((inFlavour_comp (G' := n.diagram.spinGenerators s)
    (G'' := p.diagram.spinGenerators s) hη.1 hχ.1.1).trans (congrArg _ he.symm))).mpr
      (eψ.comp_right (hc.isEquivariantChainMap_conjugationIso hs hs))

end FurtherProofs.FloerNaturality

open FurtherProofs FurtherProofs.FloerNaturality

namespace FloerAnalysis.FloerVertex

section Readings

variable {X : BasedThreeManifold} {s : X.SpinClass}

/-- **A conjugation involution of `CF⁺` from one of `CF⁻`.**  At a vertex of the plus flavour over a
rational homology sphere, with the absolute grading, the minus complex has a conjugation involution
of degree zero whose coefficients give the same graded involutive homology in the plus flavour. -/
theorem exists_minusInvolution (hY : Manifold3.IsRationalHomologySphere (𝓡 3) X.carrier)
    (ht : HasTorsionChernClass X.orientation s) {deg : DegreeFamily} (hdeg : IsAbsoluteGrading deg)
    {p : FloerVertex X Flavour.plus s}
    (h0 : p.diagram.genus = 0 → ∀ x ∈ p.diagram.spinGenerators s, deg p.diagram x = 0)
    {gr : p.diagram.spinGenerators s × Flavour.plus.levels → ℤ} {a : ℚ}
    (hgr : ∀ q, (gr q : ℚ) + a = deg p.diagram q.1 + 2 * ((q.2 : ℤ) : ℚ))
    {ι : Module.End (ZMod 2) (p.diagram.spinGenerators s × Flavour.plus.levels →₀ ZMod 2)}
    (hι : IsConjugationInvolution p p ι) (hι0 : p.HasDegree deg p 0 ι) :
    ∃ (M : p.diagram.Generator → ℤ)
      (ψ : Module.End (ZMod 2) (p.diagram.spinGenerators s × Flavour.minus.levels →₀ ZMod 2)),
      GradedTower.IsGradedBy (vertexCounts p) (fun x => M x) ∧
        (minusVertex ht p).IsMinusGrading deg
          (levelDegree fun x : p.diagram.spinGenerators s => M x) a ∧
        IsConjugationInvolution (minusVertex ht p) (minusVertex ht p) ψ ∧
        (minusVertex ht p).HasDegree deg (minusVertex ht p) 0 ψ ∧
        AreGradedIsomorphic p.chainU p.chainDifferential
          (levelDegree fun x : p.diagram.spinGenerators s => M x) a (inFlavour .plus ψ)
          p.chainU p.chainDifferential gr a ι := by
  have hm : (minusVertex ht p).IsMinusGrading deg (fun q : p.diagram.spinGenerators s × _ =>
      gr (q.1, ⟨0, le_refl (0 : ℤ)⟩) + 2 * (q.2 : ℤ)) a :=
    isMinusGrading_of_forall rfl ht hdeg h0 fun q => by
      have := hgr (q.1, ⟨0, le_refl (0 : ℤ)⟩)
      change ((gr _ + 2 * (q.2 : ℤ) : ℤ) : ℚ) + a = deg p.diagram q.1.1 + 2 * ((q.2 : ℤ) : ℚ)
      push_cast at this ⊢
      linarith
  obtain ⟨(M : p.diagram.Generator → ℤ), hM, hgm⟩ := hm.exists_isLiftedGrading
  obtain ⟨ψ, hψ, eψ⟩ := exists_isConjugationInvolution_minus ht hι
  obtain ⟨χ, eχ, hχ, hχ0⟩ := exists_hasDegree_zero_of_isConjugationInvolution hdeg
    (hasNaturalityMaps s) hm hψ
  have : Finite p.diagram.Generator := AnalyticBridge.finite_generator p.diagram
  have H := GradedTower.isGradedBy_levelCount p.path hM.1
    (RationalGrading.gradingIndeterminacy_eq_zero' hY p.diagram _)
  refine ⟨M, χ, H, hgm ▸ hm, hχ, hχ0, ?_⟩
  have hgrM : gr = levelDegree fun x : p.diagram.spinGenerators s => M x := funext fun q => by
    have h₁ := hgr q
    have h₂ : deg p.diagram q.1 = M q.1 + a := hM.2 _ q.1.2
    rw [h₂] at h₁
    simp only [levelDegree]
    exact_mod_cast (by push_cast; linarith : (gr q : ℚ) = (M q.1 + 2 * (q.2 : ℤ) : ℤ))
  have e : p.AreHomotopic p (inFlavour .plus χ) ι := (eψ.trans (areHomotopic_inFlavour ht eχ)).symm
  have hχh : IsHomogeneous (levelDegree fun x : p.diagram.spinGenerators s => M x)
      (levelDegree fun x : p.diagram.spinGenerators s => M x) 0 (inFlavour .plus χ) := by
    have : Finite ((minusVertex ht p).diagram.spinGenerators s) :=
      inferInstanceAs (Finite (p.diagram.spinGenerators s))
    exact InvolutiveCone.isHomogeneous_inFlavour
      ((FloerTheory.InvolutiveCobordism.hasDegree_iff_self (hgm ▸ hm) χ).1 (by simpa using hχ0)) _
  have hιh : IsHomogeneous gr gr 0 ι := fun q q' hq => by
    have := hι0 q q' hq
    rw [← hgr, ← hgr, add_zero] at this
    rw [add_zero]
    exact_mod_cast add_right_cancel this
  have hU : IsHomogeneous gr gr (-2) p.chainU := hgrM ▸ InvolutiveCone.isHomogeneous_lowerLevel _ _
  have hδ : IsHomogeneous gr gr (-1) p.chainDifferential := by
    rw [hgrM]
    intro q q' hq
    exact H.lowersByOne Flavour.plus.levels q q' (Finsupp.mem_support_iff.1 hq)
  have hc : Commute p.chainU p.chainDifferential :=
    FloerTheory.GenericPaths.chainU_mul_chainDifferential p
  have hsq := FloerTheory.GenericPaths.chainDifferential_mul_self p
  have hid := IsEquivariantChainMap.id (U := p.chainU) (δ := p.chainDifferential)
  rw [← hgrM] at hχh ⊢
  exact areGradedIsomorphic_of_homotopyInverse (s := 0) hU hU hδ hδ hc hc hsq hsq e.1 e.2.1 hχh hιh
    (LocalMap.isHomogeneous_id gr) ⟨hid, hid, hid.homotopic, hid.homotopic⟩ e (by simp)

/-- **The two readings on one diagram.**  Over a rational homology sphere the graded involutive
homology of a minus complex and that of a plus complex are, up to isomorphism, given by the counts
and one homotopy involution of one diagram, for which `HF^∞` is one tower. -/
theorem exists_towerReading (hY : Manifold3.IsRationalHomologySphere (𝓡 3) X.carrier)
    {deg : DegreeFamily} {n : FloerVertex X Flavour.minus s}
    {gr : n.diagram.spinGenerators s × Flavour.minus.levels → ℤ} {c : ℚ}
    (h : n.IsMinusGrading deg gr c)
    {ι : Module.End (ZMod 2) (n.diagram.spinGenerators s × Flavour.minus.levels →₀ ZMod 2)}
    (hι : IsConjugationInvolution n n ι) (hι0 : n.HasDegree deg n 0 ι)
    {p : FloerVertex X Flavour.plus s}
    (h0 : p.diagram.genus = 0 → ∀ x ∈ p.diagram.spinGenerators s, deg p.diagram x = 0)
    {gr' : p.diagram.spinGenerators s × Flavour.plus.levels → ℤ} {c' : ℚ}
    (h' : ∀ q, (gr' q : ℚ) + c' = deg p.diagram q.1 + 2 * ((q.2 : ℤ) : ℚ))
    {ι' : Module.End (ZMod 2) (p.diagram.spinGenerators s × Flavour.plus.levels →₀ ZMod 2)}
    (hι' : IsConjugationInvolution p p ι') (hι0' : p.HasDegree deg p 0 ι') :
    ∃ (M : p.diagram.spinGenerators s → ℤ)
      (ψ : Module.End (ZMod 2) (p.diagram.spinGenerators s × Flavour.minus.levels →₀ ZMod 2)),
      GradedTower.IsGradedBy (vertexCounts p) M ∧
      (∀ v, levelDifferential (vertexCounts p) Flavour.infinity.levels
        (levelDifferential (vertexCounts p) Flavour.infinity.levels v) = 0) ∧
      Nonempty (levelHomology (vertexCounts p) Flavour.infinity.levels ≃ₗ[(ZMod 2)[X]]
        (ZMod 2)[T;T⁻¹]) ∧
      IsHomotopyInvolution (lowerLevel (ZMod 2) _ Flavour.minus.levels)
        (levelDifferential (vertexCounts p) Flavour.minus.levels) (levelDegree M) ψ ∧
      AreGradedIsomorphic n.chainU n.chainDifferential gr c ι
        (lowerLevel (ZMod 2) _ Flavour.minus.levels)
        (levelDifferential (vertexCounts p) Flavour.minus.levels) (levelDegree M) c' ψ ∧
      AreGradedIsomorphic (lowerLevel (ZMod 2) _ Flavour.plus.levels)
        (levelDifferential (vertexCounts p) Flavour.plus.levels) (levelDegree M) c'
        (inFlavour .plus ψ) p.chainU p.chainDifferential gr' c' ι' := by
  have ht := hasTorsionChernClass_of_isRationalHomologySphere X.orientation hY s
  have hdeg := h.2.2.1
  have S := hasNaturalityMaps (f := Flavour.minus) s
  obtain ⟨M, ψ, H, hm, hψ, hψ0, hp⟩ := exists_minusInvolution hY ht hdeg h0 h' hι' hι0'
  obtain ⟨hsq, he⟩ := InvolutiveCobordism.hasInfinityTower_of_mem (s := s)
    FloerTheory.MirrorDegree.haveInfinityTowers hY p.mem_generic
  have hψc := (areHomotopic_of_isConjugationInvolution hψ.1 S hψ hψ).1
  refine ⟨fun x => M x, ψ, H, hsq, he, ?_, ?_, hp⟩
  · obtain ⟨-, -, K, hKU, hK⟩ := areHomotopic_id_of_isConjugationInvolution hψ.1 S hψ hψ
    have : Finite p.diagram.Generator := AnalyticBridge.finite_generator p.diagram
    exact LocalMap.isHomotopyInvolution_of_homotopy (InvolutiveCone.isHomogeneous_U _)
      (fun q q' hq => H.lowersByOne Flavour.minus.levels q q' (Finsupp.mem_support_iff.1 hq))
      hψc.1 hψc.2 ((FloerTheory.InvolutiveCobordism.hasDegree_iff_self hm ψ).1 (by simpa using hψ0))
      hKU <| LinearMap.ext fun v => (ZModModule.sub_eq_add ((ψ * ψ) v) v).symm.trans
        (LinearMap.congr_fun hK v)
  · obtain ⟨Φ, hΦ⟩ := S.exists_map n (minusVertex ht p)
    obtain ⟨Φ₀, e, hΦ0⟩ := exists_hasDegree_zero_of_isNaturalityMap hdeg ht S h hm hΦ
    obtain ⟨Ψ, hΨ⟩ := S.exists_map (minusVertex ht p) n
    obtain ⟨-, hΨc, hl, hr⟩ := S.isHomotopyInverse hΦ hΨ
    exact FloerTheory.Involutive.areGradedIsomorphic_of_equivariant h hm
      (areHomotopic_of_isConjugationInvolution hι.1 S hι hι).1 hψc hι0 hψ0 hΦ0
      ⟨e.2.1, hΨc, (e.symm.comp_left hΨc).trans hl, (e.symm.comp_right hΨc).trans hr⟩
      ((isIntertwiner_of_isNaturalityMap S hι.1 hΦ e hΦ0).natural ι ψ hι hψ)

end Readings

/-- **The lower involutive correction term of a rational homology sphere** `Y`.  Let `n` and `p` be
diagrams of `Y` with their complexes `CF⁻` and `CF⁺`, absolutely graded by `gr + c` and `gr' + c'`,
and let `ι` and `ι'` be conjugation maps of these complexes.  Then the number `d̲` read from `CF⁻`
by localisation is the one that Hendricks and Manolescu read from `HFI⁺`: one less than the
least degree of a class that for all large `k` lies in the image of `U ^ k` and not in that of
`U ^ k Q`.  Here `h0` gives the generator of a diagram of genus zero the degree zero. -/
theorem isLowerCorrectionTerm_iff_plusFlavour {Y : BasedThreeManifold} {s : Y.SpinClass}
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y.carrier) {deg : DegreeFamily}
    {n : FloerVertex Y Flavour.minus s}
    {gr : n.diagram.spinGenerators s × Flavour.minus.levels → ℤ} {c : ℚ}
    (h : n.IsMinusGrading deg gr c)
    {ι : Module.End (ZMod 2) (n.diagram.spinGenerators s × Flavour.minus.levels →₀ ZMod 2)}
    (hι : IsConjugationInvolution n n ι) (hι0 : n.HasDegree deg n 0 ι)
    {p : FloerVertex Y Flavour.plus s}
    (h0 : p.diagram.genus = 0 → ∀ x ∈ p.diagram.spinGenerators s, deg p.diagram x = 0)
    {gr' : p.diagram.spinGenerators s × Flavour.plus.levels → ℤ} {c' : ℚ}
    (h' : ∀ q, (gr' q : ℚ) + c' = deg p.diagram q.1 + 2 * ((q.2 : ℤ) : ℚ))
    {ι' : Module.End (ZMod 2) (p.diagram.spinGenerators s × Flavour.plus.levels →₀ ZMod 2)}
    (hι' : IsConjugationInvolution p p ι') (hι0' : p.HasDegree deg p 0 ι') {d : ℚ} :
    IsLowerCorrectionTerm n.chainU n.chainDifferential gr ι (c + 2) d ↔
      IsLeast {r : ℚ | ∃ v ∈ degreePiece p.chainU p.chainDifferential ι' gr' (c' + 1) r,
        ∀ᶠ k : ℕ in atTop, (∃ w, v = (X ^ k : (ZMod 2)[X]) • w) ∧
          ¬ ∃ w, v = (X ^ k : (ZMod 2)[X]) • qMap p.chainU p.chainDifferential ι' w} (d + 1) := by
  obtain ⟨M, ψ, H, hsq, ⟨e⟩, hψ, hn, hp⟩ := exists_towerReading hY h hι hι0 h0 h' hι' hι0'
  have : Finite p.diagram.Generator := AnalyticBridge.finite_generator p.diagram
  exact hn.isLowerCorrectionTerm_iff.trans
    ((InvolutiveCone.isLowerCorrectionTerm_iff_plus H hsq e hψ c' d).trans
      (iff_of_eq (congrArg (IsLeast · (d + 1)) hp.first_eq)))

/-- **The upper involutive correction term of a rational homology sphere** `Y`.  Let `n` and `p` be
diagrams of `Y` with their complexes `CF⁻` and `CF⁺`, absolutely graded by `gr + c` and `gr' + c'`,
and let `ι` and `ι'` be conjugation maps of these complexes.  Then the number `d̄` read from `CF⁻`
by localisation is the one that Hendricks and Manolescu read from `HFI⁺`: the least
degree of a class that is not zero and for all large `k` lies in the image of `U ^ k Q`.  Here `h0`
gives the generator of a diagram of genus zero the degree zero. -/
theorem isUpperCorrectionTerm_iff_plusFlavour {Y : BasedThreeManifold} {s : Y.SpinClass}
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y.carrier) {deg : DegreeFamily}
    {n : FloerVertex Y Flavour.minus s}
    {gr : n.diagram.spinGenerators s × Flavour.minus.levels → ℤ} {c : ℚ}
    (h : n.IsMinusGrading deg gr c)
    {ι : Module.End (ZMod 2) (n.diagram.spinGenerators s × Flavour.minus.levels →₀ ZMod 2)}
    (hι : IsConjugationInvolution n n ι) (hι0 : n.HasDegree deg n 0 ι)
    {p : FloerVertex Y Flavour.plus s}
    (h0 : p.diagram.genus = 0 → ∀ x ∈ p.diagram.spinGenerators s, deg p.diagram x = 0)
    {gr' : p.diagram.spinGenerators s × Flavour.plus.levels → ℤ} {c' : ℚ}
    (h' : ∀ q, (gr' q : ℚ) + c' = deg p.diagram q.1 + 2 * ((q.2 : ℤ) : ℚ))
    {ι' : Module.End (ZMod 2) (p.diagram.spinGenerators s × Flavour.plus.levels →₀ ZMod 2)}
    (hι' : IsConjugationInvolution p p ι') (hι0' : p.HasDegree deg p 0 ι') {d : ℚ} :
    IsUpperCorrectionTerm n.chainU n.chainDifferential gr ι (c + 2) d ↔
      IsLeast {r : ℚ | ∃ v ∈ degreePiece p.chainU p.chainDifferential ι' gr' (c' + 1) r,
        v ≠ 0 ∧ ∀ᶠ k : ℕ in atTop,
          ∃ w, v = (X ^ k : (ZMod 2)[X]) • qMap p.chainU p.chainDifferential ι' w} d := by
  obtain ⟨M, ψ, H, hsq, ⟨e⟩, hψ, hn, hp⟩ := exists_towerReading hY h hι hι0 h0 h' hι' hι0'
  have : Finite p.diagram.Generator := AnalyticBridge.finite_generator p.diagram
  exact hn.isUpperCorrectionTerm_iff.trans
    ((InvolutiveCone.isUpperCorrectionTerm_iff_plus H hsq e hψ c' d).trans
      (iff_of_eq (congrArg (IsLeast · d) hp.second_eq)))

end FloerAnalysis.FloerVertex

end
