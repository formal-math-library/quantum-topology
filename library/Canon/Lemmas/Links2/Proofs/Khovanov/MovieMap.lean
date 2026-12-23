import Canon.Lemmas.FurtherProofs.ExoticSurfaces.Proofs.FarChains
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.MovieChains

/-!
# The maps of a movie on Khovanov homology

`Canon.LinkHomology.Movie.IsMovieMap` gives a movie of drawings of the slices of a cobordism its
chain maps on labelled states, and `BarNatan.Movie.homologyMap` gives a movie of codes of diagrams
its map on Khovanov homology. When both movies present one cobordism, the chain maps of the first
induce, up to sign, the map of the second, with coefficients in any commutative ring.

## Main definitions and results

* `Published2.Links.Khovanov.labelledStates`: the labelled states of a chain.
* `Published2.Links.Khovanov.exists_homologyMap_eq_iff`: the comparison.
-/

noncomputable section

open CategoryTheory BarNatan Lasagna TensorProduct
open Canon (LinkDiagram)
open Canon.BarNatan (toKobUpToSign)
open Canon.LinkCobordism (drawnBracket)
open Canon.LinkHomology (FormalFamily KhovanovGenerator familyChains familyChains_differential
  formalChains heightPart heightPart_mem isPlanar_diagram khovanovDifferential
  supportProjection_apply heightChains)
open Canon.VirtualTangleDiagram (ofLinkDiagram)
open FurtherProofs.ExoticSurfaces TopologicalFour.BallSurfaces

namespace Published2.Links.Khovanov

variable (R : Type) [CommRing R]

section family

variable {D D' : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}

/-- The map of a formal family over `R` is the integral one with coefficients extended. -/
theorem familyChains_piScalarRightHom (f : FormalFamily hD hD')
    (t : R ⊗[ℤ] (KhovanovGenerator D.toUnorientedDiagram → ℤ)) :
    familyChains R f (piScalarRightHom ℤ R R _ t) =
      piScalarRightHom ℤ R R _ ((familyChains ℤ f).baseChange R t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul c v =>
    funext g
    simp only [familyChains, LinearMap.baseChange_tmul, piScalarRightHom_tmul,
      Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, zsmul_eq_mul,
      Int.cast_sum, Int.cast_mul, Finset.sum_mul, Int.cast_id, mul_assoc]

/-- The part in one degree of a chain over `R` is the integral one with coefficients extended. -/
theorem heightPart_piScalarRightHom (r : ℤ)
    (t : R ⊗[ℤ] (KhovanovGenerator D.toUnorientedDiagram → ℤ)) :
    heightPart R D r (piScalarRightHom ℤ R R _ t) =
      piScalarRightHom ℤ R R _ ((heightPart ℤ D r).baseChange R t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul c v =>
    funext g
    rw [LinearMap.baseChange_tmul, piScalarRightHom_tmul, piScalarRightHom_tmul]
    refine (supportProjection_apply _ g).trans (Eq.trans ?_
      (congrArg (· • c) (supportProjection_apply v g)).symm)
    split_ifs <;> simp

end family

variable {so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool)}
  {X Y : DrawnRecord}

variable (so X) in
/-- The labelled states of an integral chain of a drawn record, as a linear map. -/
def integralStates (r : ℤ) :
    (tqftComplex ((toKob 0).obj (khovanovBracket X.diagram Fin.instLinearOrder
      (so X.diagram)))).X r →ₗ[ℤ]
    (KhovanovGenerator
      (X.diagram.toCode.1.toLinkDiagram X.diagram.toCode.2).toUnorientedDiagram → ℤ) :=
  { codeChains (recordIso so X) r with
    map_smul' := fun c a => map_intCast_smul (codeChains (recordIso so X) r) ℤ ℤ c a }

variable (so X) in
/-- The **labelled states of a chain** of a drawn record with coefficients in `R`: those of an
integral chain, with coefficients extended. -/
def labelledStates (r : ℤ) : (X.diagram.chainsOver R (so X.diagram)).X r →ₗ[R]
    (KhovanovGenerator
      (X.diagram.toCode.1.toLinkDiagram X.diagram.toCode.2).toUnorientedDiagram → R) :=
  piScalarRightHom ℤ R R _ ∘ₗ (integralStates so X r).baseChange R ∘ₗ
    (tqftChainsBaseChange R _ r).symm.toLinearMap

theorem labelledStates_tqftChainsBaseChange (r : ℤ) (t) :
    labelledStates R so X r (tqftChainsBaseChange R _ r t) = piScalarRightHom ℤ R R _
      ((integralStates so X r).baseChange R t) := by
  rw [labelledStates, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]

/-- An integral chain is given by its labelled states, which are all those of its height. -/
theorem exists_leftInverse_integralStates (r : ℤ) : ∃ g,
    g ∘ₗ integralStates so X r = LinearMap.id ∧
      integralStates so X r ∘ₗ g = heightPart ℤ _ r := by
  let c := integralStates so X r
  have hc : Function.Injective c := codeChains_injective r
  let E := LinearEquiv.ofInjective c hc
  have hE : ∀ w, c (E.symm w) = w := fun w => congrArg Subtype.val (E.apply_symm_apply w)
  let h := (heightPart ℤ _ r).codRestrict (LinearMap.range c)
    fun v => exists_codeChains_eq (heightPart_mem r v)
  refine ⟨E.symm.toLinearMap ∘ₗ h, LinearMap.ext fun a => hc ((hE _).trans ?_),
    LinearMap.ext fun z => hE _⟩
  funext g
  refine (supportProjection_apply _ g).trans ?_
  split_ifs with hg
  · rfl
  · exact (layerChains_eq_zero _ hg).symm

theorem labelledStates_injective (r : ℤ) : Function.Injective (labelledStates R so X r) := by
  classical
  obtain ⟨g, hg, -⟩ := exists_leftInverse_integralStates (so := so) (X := X) r
  have h : Function.LeftInverse (g.baseChange R) ((integralStates so X r).baseChange R) :=
    fun t => by
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hg, LinearMap.baseChange_id]
      rfl
  exact (piScalarRight ℤ R R _).injective.comp
    (h.injective.comp (tqftChainsBaseChange R _ r).symm.injective)

/-- Every combination of labelled states in one degree comes from a chain. -/
theorem exists_labelledStates_eq (r : ℤ) (z) :
    ∃ a, labelledStates R so X r a = heightPart R _ r z := by
  classical
  obtain ⟨g, -, hg⟩ := exists_leftInverse_integralStates (so := so) (X := X) r
  obtain ⟨t, rfl⟩ := (piScalarRight ℤ R R _).surjective z
  refine ⟨tqftChainsBaseChange R _ r (g.baseChange R t), ?_⟩
  refine (labelledStates_tqftChainsBaseChange R r _).trans (Eq.trans (congrArg _ ?_)
    (heightPart_piScalarRightHom R r t).symm)
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hg]

/-- A map that is given on integral labelled states by a formal family is so over `R`. -/
theorem labelledStates_eq_familyChains {r r' : ℤ} {T}
    {S : (X.diagram.chainsOver R (so X.diagram)).X r → (Y.diagram.chainsOver R (so Y.diagram)).X r'}
    (hS : ∀ t, tqftChainsBaseChange R _ r' (T.baseChange R t) = S (tqftChainsBaseChange R _ r t))
    {f : FormalFamily X.frame.toDrawing.isPlanar_ofLinkDiagram
      Y.frame.toDrawing.isPlanar_ofLinkDiagram}
    (hT : integralStates so Y r' ∘ₗ T = familyChains ℤ f ∘ₗ integralStates so X r) (a) :
    labelledStates R so Y r' (S a) = familyChains R f (labelledStates R so X r a) := by
  obtain ⟨t, rfl⟩ := (tqftChainsBaseChange R _ r).surjective a
  rw [← hS, labelledStates_tqftChainsBaseChange, labelledStates_tqftChainsBaseChange,
    familyChains_piScalarRightHom]
  refine congrArg _ ?_
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hT,
    LinearMap.baseChange_comp]

/-- The differential on labelled states. -/
theorem khovanovDifferential_labelledStates (r : ℤ)
    (a : (X.diagram.chainsOver R (so X.diagram)).X r) :
    khovanovDifferential R _ (labelledStates R so X r a) =
      labelledStates R so X (r + 1) ((X.diagram.chainsOver R (so X.diagram)).d r (r + 1) a) := by
  have hP := isPlanar_diagram X.frame.drawnDiagram
  rw [← familyChains_differential (hD := X.frame.toDrawing.isPlanar_ofLinkDiagram) hP]
  refine (labelledStates_eq_familyChains R (tqftChainsBaseChange_d R _ r (r + 1))
    (LinearMap.ext fun a => ?_) a).symm
  exact ((khovanovDifferential_codeChains r a).symm.trans
    (LinearMap.congr_fun (familyChains_differential hP).symm _))

/-- The chain map of a morphism of brackets on labelled states. -/
theorem labelledStates_mapOver (φ) (r : ℤ) (a : (X.diagram.chainsOver R (so X.diagram)).X r) :
    labelledStates R so Y r
        ((OrientedTangleDiagram.mapOver R (so X.diagram) (so Y.diagram) φ).f r a) =
      formalChains R ((recordIso so X).inv ≫ komToUndotted.map φ ≫ (recordIso so Y).hom)
        (labelledStates R so X r a) := by
  refine labelledStates_eq_familyChains R (formalSumBaseChange_map R (φ.hom.f r))
    (LinearMap.ext fun a => ?_) a
  refine Eq.trans ?_ (formalChains_layerChains _ _).symm
  refine congrArg (layerChains _ r) (Eq.trans (congrArg _ (labels_map (φ.hom.f r) a).symm) ?_)
  refine Eq.trans ?_ (LinearMap.congr_fun ((labelMap_comp ((recordIso so X).inv.f r) _).trans
    (congrArg (· ∘ₗ _) (labelMap_comp _ _))) _).symm
  exact congrArg (labelMap _) (congrArg (labelMap _) (labelMap_labelMap
    (HomologicalComplex.congr_hom (recordIso so X).hom_inv_id r) _).symm)

/-- The labelled states of a chain have its height. -/
theorem labelledStates_mem (r : ℤ) (a : (X.diagram.chainsOver R (so X.diagram)).X r) :
    labelledStates R so X r a ∈ heightChains R _ r := by
  obtain ⟨g, hg, hg'⟩ := exists_leftInverse_integralStates (so := so) (X := X) r
  have h : heightPart ℤ _ r ∘ₗ integralStates so X r = integralStates so X r := by
    rw [← hg', LinearMap.comp_assoc, hg, LinearMap.comp_id]
  obtain ⟨t, rfl⟩ := (tqftChainsBaseChange R _ r).surjective a
  rw [labelledStates_tqftChainsBaseChange, ← h, LinearMap.baseChange_comp, LinearMap.comp_apply,
    ← heightPart_piScalarRightHom]
  exact heightPart_mem r _

/-- A chain of a record is a boundary just when its labelled states bound. -/
theorem exists_d_eq_iff {r : ℤ} {a : (X.diagram.chainsOver R (so X.diagram)).X r} :
    (∃ c, (X.diagram.chainsOver R (so X.diagram)).d (r - 1) r c = a) ↔
      labelledStates R so X r a ∈
        LinearMap.range (khovanovDifferential R X.frame.drawnDiagram.diagram) := by
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, (sub_add_cancel r 1).symm⟩
  have h : q + 1 - 1 = q := add_sub_cancel_right q 1
  rw [h]
  refine ⟨fun ⟨c, hc⟩ => ⟨_, (khovanovDifferential_labelledStates R q c).trans (congrArg _ hc)⟩,
    fun ⟨w, hw⟩ => ?_⟩
  obtain ⟨c, hc⟩ := exists_labelledStates_eq R (so := so) (X := X) q w
  refine ⟨c, labelledStates_injective R (q + 1) ?_⟩
  rw [← khovanovDifferential_labelledStates, hc, ← hw]
  exact khovanovDifferential_heightPart_of_mem (isPlanar_diagram X.frame.drawnDiagram)
    (hw ▸ labelledStates_mem R (q + 1) a)

variable {m : Movie X.diagram Y.diagram}
  {J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)}
  {S : Knot.LinkCobordism X.link Y.link}
  {T : Canon.LinkCobordism X.frame.link.toPeriodOne Y.frame.link.toPeriodOne}
  {M : Canon.LinkHomology.Movie T 0 X.frame.toDrawing 1 Y.frame.toDrawing} {χ : _}

/-- **The map on homology of a movie `m` of codes is, up to one sign, that of each chain map `χ` of
a movie `M` of drawings** when `m` and `M` present one cobordism: `m` sends the class of a cycle
`a` to that of `b`, up to the sign, just when `χ` sends the labelled states of `a` to those of `b`,
up to boundaries. -/
theorem exists_homologyMap_eq_iff (hm : m.toKnot.Represents X.frame J Y.frame S)
    (hT : S.toSlab.IsIsotopicRelBoundary T) (hχ : M.IsMovieMap R χ) :
    ∃ ε : ℤˣ, ∀ (r : ℤ) (a : (X.diagram.chainsOver R (so X.diagram)).cycles r)
      (b : (Y.diagram.chainsOver R (so Y.diagram)).cycles r),
        m.homologyMap (khovanovTQFTOver R ⋙ inducedFunctor GradedModuleCatB.carrier) so r
            ((X.diagram.chainsOver R (so X.diagram)).homologyπ r a) =
          (ε : ℤ) • (Y.diagram.chainsOver R (so Y.diagram)).homologyπ r b ↔
        χ (labelledStates R so X r ((X.diagram.chainsOver R (so X.diagram)).iCycles r a)) -
            labelledStates R so Y r ((Y.diagram.chainsOver R (so Y.diagram)).iCycles r b) ∈
          LinearMap.range (khovanovDifferential R Y.frame.drawnDiagram.diagram) := by
  obtain ⟨φ, hφ⟩ := M.exists_isFormalMovieMap (k := ℤ) X.frame.toDrawing.isPlanar_ofLinkDiagram
    Y.frame.toDrawing.isPlanar_ofLinkDiagram
  obtain ⟨η, hη, h'⟩ := Canon.LinkHomology.Movie.exists_sign_formalMovieMap (R := R) hφ hχ
  obtain ⟨g, hg, he⟩ :=
    (stepValues_of_readings (so := so) hasReadings).movie m X.frame J Y.frame S hm
  obtain rfl := hg.eq ⟨T, M, φ, hT, hφ, rfl⟩
  replace he : (toKobUpToSign ℤ).map (komToUndotted.map (m.map so)) =
      (twistedIso so X.diagram X.frame).hom ≫ (toKobUpToSign ℤ).map φ ≫
        (twistedIso so Y.diagram Y.frame).inv := he
  rw [twistedIso_eq, twistedIso_eq, ← Iso.inv_comp_eq, Iso.eq_comp_inv, Category.assoc] at he
  replace he : (toKobUpToSign ℤ).map ((recordIso so X).inv ≫ komToUndotted.map (m.map so) ≫
      (recordIso so Y).hom) = (toKobUpToSign ℤ).map φ := by
    rw [Functor.map_comp, Functor.map_comp]
    exact he
  obtain ⟨η', hη', h⟩ := Canon.LinkHomology.exists_sign_of_toKobUpToSign_eq (R := R) he
  obtain ⟨ε, hε⟩ : IsUnit (η' * η) := (Int.isUnit_iff.2 hη').mul (Int.isUnit_iff.2 hη)
  refine ⟨ε, fun r a b => ?_⟩
  let f := OrientedTangleDiagram.mapOver R (so X.diagram) (so Y.diagram) (m.map so)
  let z := labelledStates R so X r ((X.diagram.chainsOver R (so X.diagram)).iCycles r a)
  have hz : khovanovDifferential R _ z = 0 := by
    rw [khovanovDifferential_labelledStates, ClarkMorrisonWalker.d_iCycles, map_zero]
  have key := add_mem (h z hz) (Submodule.smul_mem _ (η' : R) (h' z hz))
  have e := (ClarkMorrisonWalker.homologyπ_eq_zero_iff
    (HomologicalComplex.cyclesMap f r a - (ε : ℤ) • b)).trans (exists_d_eq_iff R)
  rw [map_sub, map_zsmul, map_sub, map_zsmul, map_sub, map_zsmul] at e
  refine (Iff.of_eq (congrArg (· = _)
    congr($(HomologicalComplex.homologyπ_naturality f r).hom a))).trans (sub_eq_zero.symm.trans
      (e.trans ((Iff.of_eq (congrArg (· ∈ _) ?_)).trans ((Submodule.add_mem_iff_right _ key).trans
        (Submodule.smul_mem_iff_of_isUnit _ (ε.isUnit.map (Int.castRingHom R)))))))
  refine (congrArg (labelledStates R so Y r · - _)
    congr($(HomologicalComplex.cyclesMap_i f r).hom a)).trans ?_
  refine (congrArg (· - _) (labelledStates_mapOver R (m.map so) r
    ((X.diagram.chainsOver R (so X.diagram)).iCycles r a))).trans ?_
  rw [hε, ← Int.cast_smul_eq_zsmul R, eq_intCast, Int.cast_mul]
  module

end Published2.Links.Khovanov
