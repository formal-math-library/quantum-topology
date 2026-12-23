/-
The signs of solutions with insertions on disjoint unions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SumJets
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SumUnion
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Comparison
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Family

/-!
# Signs on disjoint unions

A solution with insertions on the disjoint union of finitely many framed four-manifolds is a family
of solutions on the parts.  It is regular if they are, and then its sign is the product of theirs.

## Main results

* `FurtherProofs.PropertyP.exists_isInsertionLinearization_sigma`,
  `FurtherProofs.PropertyP.derivPoints_sigma`: the linearised problem on a disjoint union.
* `FurtherProofs.PropertyP.isRegularInsertion_of_sigma`: regular solutions on disjoint unions.
* `FurtherProofs.PropertyP.insertionSign_sigma`,
  `FurtherProofs.PropertyP.TwistedSpace.IsSum.insertionSign_eq`: their signs.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP

attribute [local instance] instNormedSpaceRealFormSpace

open Piece

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {α : Type*} {M : α → Piece G q} {X : Piece G q}
  {j : ∀ a, M a → X} (hj : ∀ a, IsEmbedding (j a)) (hb : Bijective fun p : Σ a, M a => j p.1 p.2)
  [∀ a, MeasurableSpace (M a)] [∀ a, BorelSpace (M a)] [MeasurableSpace X] [BorelSpace X]
  [Fintype α] {P : Perturbation (I := 𝓡 4) X.frame q}
  {Q : ∀ a, Perturbation (I := 𝓡 4) (M a).frame q} (hP : P.IsSum Q j) {ι : α → Type*}
  {ι' κ : Type*} [∀ a, Fintype (ι a)] [Fintype ι'] [Fintype κ] {Φ : Type} [NormedAddCommGroup Φ]
  [NormedSpace ℂ Φ] {C' : Insertions X.frame G ι' κ Φ} {C : ∀ a, Insertions (M a).frame G (ι a) κ Φ}
  {f : (Σ a, ι a) ≃ ι'} (hC : C'.IsSum C f j) (hC' : C'.IsAdmissible P)
  (hCa : ∀ a, (C a).IsAdmissible (Q a)) {A : Fin 4 → X → ℍ[ℝ]} (hA : IsConnection (𝓡 4) q A)
  {x : ∀ a, ι a → M a} {y : ι' → X} (hx : ∀ a i, x a i ∈ (C a).region i)
  (hxy : ∀ a i, y (f ⟨a, i⟩) = j a (x a i))
  {T : TwistedJets (twistForm q) imaginaryForms X.isLocalFrameOn ≃L[ℝ]
    ∀ a, TwistedJets (twistForm q) imaginaryForms (M a).isLocalFrameOn}
  (hT : ∀ J a, (T J a).1.1 =ᵐ[frameVolume (M a).frame] fun x => J.1.1 (j a x))
  {S : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume X.frame) ≃L[ℝ]
    ∀ a, TwistedLp (twistForm q) imaginaryForms 2 (frameVolume (M a).frame)}
  (hS : ∀ F a, (S F a).1 =ᵐ[frameVolume (M a).frame] fun x => F.1 (j a x))

include hC in
omit [Fintype α] [∀ a, Fintype (ι a)] [Fintype ι'] [Fintype κ] [NormedAddCommGroup Φ]
  [NormedSpace ℂ Φ] [∀ a, MeasurableSpace (M a)] [∀ a, BorelSpace (M a)] [MeasurableSpace X]
  [BorelSpace X] in
private theorem along_sigma (B : Fin 4 → X → ℍ[ℝ]) (a : α) (i : ι a) (k : κ) (z : M a) :
    (C'.path (f ⟨a, i⟩) k).along B (j a z) = ((C a).path i k).along (fun l z => B l (j a z)) z :=
  funext fun s => by simp only [PathSystem.along, hC.point_eq, hC.velocity_eq]

include hj hC hC' hCa hA hx hxy in
omit [Fintype α] [∀ a, Fintype (ι a)] [Fintype ι'] in
/-- The derivatives of the conditions in the points on a disjoint union are those on the parts. -/
theorem derivPoints_sigma (w : ι' → ℍ[ℝ]) (a : α) (i : ι a) :
    C'.derivPoints q A y w (f ⟨a, i⟩) =
      (C a).derivPoints q (fun k x => A k (j a x)) (x a) (fun i => w (f ⟨a, i⟩)) i := by
  have : Nonempty (M a) := ⟨x a i⟩
  obtain ⟨φ, hφ, hφs, -, hφi⟩ := (hj a).exists_identification
  have hO := (hCa a).isOpen_region i
  have hOφ : (C a).region i ⊆ φ.source := hφs ▸ subset_univ _
  have h1 : y (f ⟨a, i⟩) = φ (x a i) := by rw [hφ, hxy]
  refine Prod.ext ?_ ?_
  · show frameDifferential X.frame (transportSum q (C'.path (f ⟨a, i⟩)) (C'.weight (f ⟨a, i⟩)) A)
      (y (f ⟨a, i⟩)) (w (f ⟨a, i⟩)) = frameDifferential (M a).frame (transportSum q ((C a).path i)
        ((C a).weight i) fun k x => A k (j a x)) (x a i) (w (f ⟨a, i⟩))
    rw [h1, frameDifferential_eq_of_identification hφi hO hOφ
      ((hC'.isTransportWeight _).contMDiff_transportSum hA) (fun z hz => ?_) (hx a i)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hφ, (hC.isImage a).weight_eq i k hz, PathSystem.holonomy, PathSystem.holonomy,
      ((hC.isImage a).path i k).element_eq, along_sigma hC]
  · show frameDifferential X.frame (C'.place (f ⟨a, i⟩)) (y (f ⟨a, i⟩)) (w (f ⟨a, i⟩)) =
      frameDifferential (M a).frame ((C a).place i) (x a i) (w (f ⟨a, i⟩))
    rw [h1, frameDifferential_eq_of_identification hφi hO hOφ (hC'.contMDiff_place _)
      (fun z hz => ?_) (hx a i)]
    rw [hφ, (hC.isImage a).place_eq i hz]

include hj hb hP hC hCa hx hxy hT hS in
omit [∀ a, Fintype (ι a)] [Fintype ι'] in
private theorem isInsertionLinearization_sigma
    {D : TwistedJets (twistForm q) imaginaryForms X.isLocalFrameOn →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume X.frame)}
    {D' : ∀ a, TwistedJets (twistForm q) imaginaryForms (M a).isLocalFrameOn →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume (M a).frame)}
    {l : TwistedJets (twistForm q) imaginaryForms X.isLocalFrameOn →L[ℝ] ι' → ℍ[ℝ] × Φ}
    {l' : ∀ a, TwistedJets (twistForm q) imaginaryForms (M a).isLocalFrameOn →L[ℝ] ι a → ℍ[ℝ] × Φ}
    (hD : ∀ J a, S (D J) a = D' a (T J a)) (hl : ∀ J a i, l J (f ⟨a, i⟩) = l' a (T J a) i)
    (h : ∀ a, IsInsertionLinearization (Q a) (C a) (fun k x => A k (j a x)) (x a) (D' a) (l' a)) :
    IsInsertionLinearization P C' A y D l := by
  refine ⟨hP.isLinearization hj hb hT hS (fun a => (h a).isLinearization) hD,
    fun {J w} hJ hw => funext fun i' => ?_⟩
  obtain ⟨⟨a, i⟩, rfl⟩ := f.surjective i'
  have h1 : D' a (T J a) = 0 := by rw [← hD, hJ, map_zero, Pi.zero_apply]
  have h2 : ∀ i, HasValueOn (T J a) ((C a).region i) fun x => w (j a x) := fun i => by
    have h3 := hw (f ⟨a, i⟩)
    rw [(hC.isImage a).region_eq] at h3
    refine ⟨h3.1.comp (hj a).contMDiff.continuous.continuousOn fun z hz => ⟨z, hz, rfl⟩, ?_⟩
    have hO := (hCa a).isOpen_region i
    have h4 := (ae_sigma_iff hj hb).1 ((ae_restrict_iff'
      ((hj a).isOpenEmbedding.isOpenMap _ hO).measurableSet).1 h3.2) a
    refine (ae_restrict_iff' hO.measurableSet).2 ?_
    filter_upwards [hT J a, h4] with z h5 h6 hz
    rw [h5, h6 ⟨z, hz, rfl⟩]
  rw [hl, (h a).eq_derivForm h1 h2]
  refine Prod.ext (Finset.sum_congr rfl fun k _ => ?_) rfl
  rw [hxy, (hC.isImage a).weight_eq i k (hx a i), PathSystem.holonomyDeriv,
    PathSystem.holonomyDeriv, ((hC.isImage a).path i k).element_eq, along_sigma hC, along_sigma hC]
  rfl

include hj hb hP hC hCa hx hxy hT hS in
omit [∀ a, Fintype (ι a)] [Fintype ι'] in
/-- The linearised equation and conditions on a disjoint union, in terms of those on the parts. -/
theorem exists_isInsertionLinearization_sigma
    {p : ∀ a, (TwistedJets (twistForm q) imaginaryForms (M a).isLocalFrameOn →L[ℝ]
        TwistedLp (twistForm q) imaginaryForms 2 (frameVolume (M a).frame)) ×
      (TwistedJets (twistForm q) imaginaryForms (M a).isLocalFrameOn →L[ℝ] ι a → ℍ[ℝ] × Φ)}
    (h : ∀ a, IsInsertionLinearization (Q a) (C a) (fun k x => A k (j a x)) (x a) (p a).1 (p a).2) :
    ∃ D l, IsInsertionLinearization P C' A y D l ∧ (∀ J a, S (D J) a = (p a).1 (T J a)) ∧
      ∀ J a i, l J (f ⟨a, i⟩) = (p a).2 (T J a) i := by
  let D := S.symm.toContinuousLinearMap ∘L .piMap (fun a => (p a).1) ∘L T.toContinuousLinearMap
  let l : TwistedJets (twistForm q) imaginaryForms X.isLocalFrameOn →L[ℝ] ι' → ℍ[ℝ] × Φ :=
    .pi fun i => .proj (f.symm i).2 ∘L (p (f.symm i).1).2 ∘L .proj (f.symm i).1 ∘L
      T.toContinuousLinearMap
  have hD : ∀ J a, S (D J) a = (p a).1 (T J a) := fun J a =>
    congrFun (S.apply_symm_apply fun a => (p a).1 (T J a)) a
  have hl : ∀ J a i, l J (f ⟨a, i⟩) = (p a).2 (T J a) i := fun J a i =>
    congrArg (fun b : Σ a, ι a => (p b.1).2 (T J b.1) b.2) (f.symm_apply_apply ⟨a, i⟩)
  exact ⟨D, l, isInsertionLinearization_sigma hj hb hP hC hCa hx hxy hT hS hD hl h, hD, hl⟩

include hj hb hP hC hC' hCa hA hx hxy in
/-- **Regular solutions on a disjoint union**: a solution is regular if it is on all parts. -/
theorem isRegularInsertion_of_sigma (h : ∀ a, IsRegularInsertion (M a).isLocalFrameOn (Q a) (C a)
    (fun k x => A k (j a x)) (x a)) : IsRegularInsertion X.isLocalFrameOn P C' A y := by
  obtain ⟨T, hT⟩ := exists_sigma_jets hj hb (twistForm q) imaginaryForms
  obtain ⟨S, hS⟩ := exists_sigma_lp hj hb (twistForm q) imaginaryForms
  choose p hp hinv using h
  obtain ⟨D, l, h1, hD, hl⟩ := exists_isInsertionLinearization_sigma hj hb hP hC hCa hx hxy hT hS hp
  exact ⟨(D, l), h1, isInvertible_border_sigma hD hl
    (derivPoints_sigma hj hC hC' hCa hA hx hxy) hinv⟩

section Sign

variable [Fintype G] [FiniteDimensional ℂ Φ] (hPc : P.HasCompactDomain)
  (hm : MemLp (deformationPotential X.isLocalFrameOn A) ∞ (frameVolume X.frame)) {K₀ : ℝ≥0}
  (hK₀ : IsEmbedded X.isLocalFrameOn q K₀)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms X.isLocalFrameOn)) {s : X → ℍ[ℝ]}
  (hs : IsComplexField X.isLocalFrameOn G s) {s' : ∀ a, M a → ℍ[ℝ]}
  (hs' : ∀ a, IsComplexField (M a).isLocalFrameOn G (s' a)) (hss : ∀ a x, s (j a x) = s' a x)

include hj hb hP hC hC' hCa hA hx hxy hPc hm hK₀ hd hss in
/-- **Signs on a disjoint union**: the sign of a solution is the product of its signs on the parts,
if it is regular on all parts. -/
theorem insertionSign_sigma (h : ∀ a, IsRegularInsertion (M a).isLocalFrameOn (Q a) (C a)
    (fun k x => A k (j a x)) (x a)) : insertionSign P C' A y X.isTwist hs =
      ∏ a, insertionSign (Q a) (C a) (fun k x => A k (j a x)) (x a) (M a).isTwist (hs' a) := by
  obtain ⟨T, hT⟩ := exists_sigma_jets hj hb (twistForm q) imaginaryForms
  obtain ⟨S, hS⟩ := exists_sigma_lp hj hb (twistForm q) imaginaryForms
  have h1 : ∀ a, insertionSign (Q a) (C a) (fun k x => A k (j a x)) (x a) (M a).isTwist (hs' a) =
      _ := fun a => dif_pos (h a)
  have hp := fun a => (h a).choose_spec
  simp only [h1]
  obtain ⟨D, l, h2, hD, hl⟩ := exists_isInsertionLinearization_sigma hj hb hP hC hCa hx hxy hT hS
    fun a => (hp a).1
  have h3 := (h2.isLinearization.hasDeformationPart hPc X.isTwist hA hm hK₀ hd).isAlmostComplex
    X.isTwist (fun i => (hA i).1.continuous) hs
  have h4 := derivPoints_sigma hj hC hC' hCa hA hx hxy
  rw [insertionSign_eq X.isTwist hA hm hK₀ hd hC' hs h2
    (isInvertible_border_sigma hD hl h4 fun a => (hp a).2) h3]
  refine complexSign_border_sigma hD hl h4 (fun a => leftJets_comp_self (M a).isTwist (hs' a))
    (fun a => leftLp_comp_self q (hs' a)) ?_ ?_ (sigma_leftJets hj hb hT hs hs' hss)
    (sigma_leftLp hj hb hS hs hs' hss) h3 fun a => (hp a).2
  · exact ContinuousLinearMap.ext fun v =>
      congrFun (DFunLike.congr_fun (pointLeft_comp_self Unit) fun _ => v) ()
  · exact ContinuousLinearMap.ext fun v =>
      congrFun (DFunLike.congr_fun (valueLeft_comp_self Unit Φ) fun _ => v) ()

end Sign

/-- **Signs on a disjoint union of twisted spaces.** -/
theorem TwistedSpace.IsSum.insertionSign_eq {Z : TwistedSpace} {Y : α → TwistedSpace}
    {l : ∀ a, (Y a).toPiece → Z.toPiece} (h : Z.IsSum Y l)
    {P : Perturbation (I := 𝓡 4) Z.frame pairTwist}
    {Q : ∀ a, Perturbation (I := 𝓡 4) (Y a).frame pairTwist} (hP : P.IsSum Q l)
    (hPc : P.HasCompactDomain) {C' : Insertions Z.frame (Fin 2 → ℤˣ) ι' κ ℂ}
    {C : ∀ a, Insertions (Y a).frame (Fin 2 → ℤˣ) (ι a) κ ℂ}
    (hC : C'.IsSum (M := fun a => (Y a).toPiece) C f l) (hC' : C'.IsAdmissible P)
    (hCa : ∀ a, (C a).IsAdmissible (Q a)) {A : Fin 4 → Z → ℍ[ℝ]}
    (hA : IsConnection (𝓡 4) pairTwist A) (hb : ∃ K, ∀ i x, ‖A i x‖ ≤ K)
    {x : ∀ a, ι a → Y a} {y : ι' → Z} (hx : ∀ a i, x a i ∈ (C a).region i)
    (hxy : ∀ a i, y (f ⟨a, i⟩) = l a (x a i))
    (hreg : ∀ a, IsRegularInsertion (Y a).isLocalFrameOn (Q a) (C a) (fun k x => A k (l a x))
      (x a)) : insertionSign P C' A y Z.isTwist Z.isComplexField =
      ∏ a, insertionSign (Q a) (C a) (fun k x => A k (l a x)) (x a) (Y a).isTwist
        (Y a).isComplexField := by
  obtain ⟨N, hN⟩ := Z.exists_structureFunction_le
  obtain ⟨K₀, hK₀⟩ := Z.exists_isEmbedded
  exact insertionSign_sigma (M := fun a => (Y a).toPiece) h.isEmbedding h.bijective hP hC hC' hCa hA
    hx hxy hPc (memLp_top_deformationPotential (fun i => (hA i).1.continuous) hN hb.choose_spec) hK₀
    Z.denseRange_smoothJet Z.isComplexField (fun a => (Y a).isComplexField) h.complexField_eq hreg

end FurtherProofs.PropertyP
