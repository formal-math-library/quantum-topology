import Canon.Bridge.Proofs.DerivedGeometry.ModuleComplexCoproducts
import Canon.Lemmas.DerivedGeometry.DG.ModuleTransports
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.CylinderFamily
import Canon.Lemmas.LanglandsSpectral.SL.ConnectiveAlgebraInclusion
import Canon.Lemmas.LanglandsSpectral.SL.FullInclusionUniversal
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.AlgebraColimitsTotal
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.CoreflectionUniversal
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.GroundRestrictionPolynomials
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PolynomialUnitArrows

/-!
# The variables are universal arrows to the complexes of restricted algebras

The complexes are the single modules over the ground ring, which is initial, so restriction is
right adjoint to their inclusion.  A universal arrow from connective complexes to the algebras as
modules over themselves thus factors through a universal arrow to the underlying complexes of their
restrictions, and for the variables of a polynomial algebra this is the inclusion of the variables
followed by the comparison (Lurie, *Spectral algebraic geometry*, proof of Proposition 25.1.2.2).

## Main results

* `LanglandsSpectral.exists_isUniversalArrow_variables_groundRestriction`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  DerivedGeometry InfinityCat
open InfinityCat.FunctorNerve (smallNerve)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace LanglandsSpectral

/-- **A universal arrow out of a full part of the fibre over an initial object, from two
triangles.**  An arrow `η₁ ≫ η₂` to a map into the full part is universal when, with a Cartesian
component, it composes to an arrow universal for the target of the transformation. -/
theorem isUniversalArrow_of_triangles {D X S Y : SSet.{u}} [Quasicategory D] [Quasicategory X]
    [Quasicategory S] [Quasicategory Y] {p : X ⟶ S} [InnerFibration p] {s₀ : S _⦋0⦌}
    (hs₀ : IsStronglyInitial s₀) {U : X ⟶ (InfinityCat.fibre p s₀ : SSet.{u})} {H : X ⊗ Δ[1] ⟶ X}
    (h₀ : ι₀ ≫ H = U ≫ (InfinityCat.fibre p s₀).ι) (h₁ : ι₁ ≫ H = 𝟙 _)
    (hH : ∀ x, SSet.IsCartesianEdge p (homotopyTrace H x))
    {j : Y ⟶ (InfinityCat.fibre p s₀ : SSet.{u})} (hj : InfinityCat.IsFullyFaithful j)
    {F : D ⟶ Y} {s : D ⟶ X} {τ : D ⊗ Δ[1] ⟶ X}
    (τ₀ : ι₀ ≫ τ = (F ≫ j) ≫ (InfinityCat.fibre p s₀).ι) (τ₁ : ι₁ ≫ τ = s)
    (hτ : ∀ z, SSet.IsCartesianEdge p (homotopyTrace τ z)) {v z : Y _⦋0⦌} {a : D _⦋0⦌}
    {η₁ : Edge v z} {η₂ : Edge z (F.app _ a)} {η : Edge v (F.app _ a)}
    (hη : HomotopyCategory.homMk η₁.toTruncated ≫ HomotopyCategory.homMk η₂.toTruncated =
      HomotopyCategory.homMk η.toTruncated)
    {w : X _⦋0⦌} {g : Edge w (s.app _ a)} (hg : InfinityCat.IsUniversalArrow s g)
    (c₁ c₂ : X _⦋2⦌) (hc₂₂ : X.δ 2 c₂ = (j ≫ (InfinityCat.fibre p s₀).ι).app _ η₁.edge)
    (hc₂₁ : X.δ 1 c₂ = g.edge)
    (hc₁₂ : X.δ 2 c₁ = (j ≫ (InfinityCat.fibre p s₀).ι).app _ η₂.edge)
    (hc₁₀ : X.δ 0 c₁ = homotopyTrace τ a) (hc : X.δ 0 c₂ = X.δ 1 c₁) :
    InfinityCat.IsUniversalArrow F η := by
  have := quasicategory_fibre p s₀
  let i := (InfinityCat.fibre p s₀).ι
  let A := η₁.map (j ≫ i)
  let B := η₂.map (j ≫ i)
  let C : Edge ((j ≫ i).app _ (F.app _ a)) (s.app _ a) := MapEdge.component τ τ₀ τ₁ a
  let T : Edge ((j ≫ i).app _ z) (s.app _ a) := Edge.mk (X.δ 1 c₁)
    ((δ_comp_δ_self_apply (i := (1 : Fin 2)) c₁).trans ((congrArg _ hc₁₂).trans B.src_eq))
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl c₁).trans
      ((congrArg _ hc₁₀).trans C.tgt_eq))
  let g' : Edge (i.app _ (j.app _ v)) (s.app _ a) := Edge.mk g.edge
    ((congrArg (X.δ 1) hc₂₁).symm.trans
      ((δ_comp_δ_self_apply (i := (1 : Fin 2)) c₂).trans ((congrArg _ hc₂₂).trans A.src_eq)))
    g.tgt_eq
  have hg' : InfinityCat.IsUniversalArrow s g' :=
    hg.of_endpoints_eq (g.src_eq.symm.trans g'.src_eq) rfl g' rfl
  refine InfinityCat.IsUniversalArrow.of_map_fullyFaithful hj
    (isUniversalArrow_of_cartesian_comp hs₀ h₀ h₁ hH τ₀ τ₁ hτ hg' ?_)
  have hAB := ((mapHomotopyCategory ((truncation 2).map (j ≫ i))).map_comp _ _).symm.trans
    (congrArg (mapHomotopyCategory ((truncation 2).map (j ≫ i))).map hη)
  have hBC : HomotopyCategory.homMk B.toTruncated ≫ HomotopyCategory.homMk C.toTruncated =
      HomotopyCategory.homMk T.toTruncated :=
    (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨Edge.CompStruct.mk c₁ hc₁₂ hc₁₀ rfl⟩
  have hAT : HomotopyCategory.homMk A.toTruncated ≫ HomotopyCategory.homMk T.toTruncated =
      HomotopyCategory.homMk g'.toTruncated :=
    (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨Edge.CompStruct.mk c₂ hc₂₂ hc hc₂₁⟩
  exact (congrArg (· ≫ HomotopyCategory.homMk C.toTruncated) hAB.symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hBC).trans hAT))

variable (k : Type u) [Field k] [CharZero k]

/-- The connective complexes, as single modules. -/
def connectiveToObjects :
    (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1}) ⟶
      (singleModules k : SSet.{u + 1}) :=
  Subcomplex.lift ((InfinityCat.underlying (connectiveVectProj k)).ι ≫ (connectiveVect k).ι ≫
      (Mod (algebraVertex (groundSemifree k))).ι)
    (range_le_fibre _ _ _ (by
      refine Eq.trans ?_ (fibre_ι_comp (connectiveVectProj k) (NFin.pt.{u + 1} 1))
      rfl))

/-- The connective complexes, as single modules over the ground ring. -/
def connectiveToGround :
    (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1}) ⟶
      (InfinityCat.fibre (moduleOneProj k) (algebraVertex (groundSemifree k)) : SSet.{u + 1}) :=
  Subcomplex.lift (connectiveToObjects k) (range_le_fibre _ _ _ (by
    have h : (Mod (algebraVertex (groundSemifree k))).ι ≫ moduleFamilyToAlgebra k =
        SSet.const (algebraVertex (groundSemifree k)) := fibre_ι_comp _ _
    rw [moduleOneProj, connectiveToObjects, Subcomplex.lift_ι_assoc, Category.assoc,
      Category.assoc, h, comp_const, comp_const]))

omit [CharZero k] in
/-- **Connective complexes are a full part of the single modules over the ground ring.** -/
theorem isFullInclusion_connectiveToGround : IsFullInclusion (connectiveToGround k) := by
  have hi : connectiveToGround k ≫ (InfinityCat.fibre (moduleOneProj k) _).ι ≫
      (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)).ι =
      (InfinityCat.underlying (connectiveVectProj k)).ι ≫ (connectiveVect k).ι ≫
        (Mod (algebraVertex (groundSemifree k))).ι := by
    rw [connectiveToGround, Subcomplex.lift_ι_assoc, connectiveToObjects, Subcomplex.lift_ι]
  refine ⟨mono_of_mono_fac hi, fun {S} h hh => ?_⟩
  let f := h ≫ (InfinityCat.fibre (moduleOneProj k) _).ι ≫
    (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)).ι
  let f₁ : S ⟶ (Mod (algebraVertex (groundSemifree k)) : SSet.{u + 1}) :=
    Subcomplex.lift f (range_le_fibre _ _ _ (by
      simp only [f, Category.assoc]
      exact (congrArg (h ≫ ·) (fibre_ι_comp (moduleOneProj k) _)).trans (comp_const _ _)))
  let f₂ : S ⟶ (connectiveVect k : SSet.{u + 1}) :=
    Subcomplex.lift f₁ (range_le_fullSubcomplex _ fun v => by
      obtain ⟨w, hw⟩ := hh v
      have e : f₁.app _ v =
          ((InfinityCat.underlying (connectiveVectProj k)).ι ≫ (connectiveVect k).ι).app _ w :=
        Subtype.ext (congrArg (fun z => z.1.1) hw).symm
      rw [e]
      exact (vertex_mem_fullSubcomplex_iff _).1
        ((InfinityCat.underlying (connectiveVectProj k)).ι.app _ w).2)
  let f₃ : S ⟶ (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1}) :=
    Subcomplex.lift f₂ (range_le_fibre _ _ _ (by
      show f ≫ moduleFamilyToNFin k = _
      simp only [f, Category.assoc]
      rw [fibre_ι_comp, comp_const, comp_const]))
  exact ⟨f₃, by ext d x; rfl⟩


variable [Algebra ℚ k]

/-- **Single modules are coreflected onto those over the ground ring**, by Cartesian edges. -/
theorem exists_singleModuleCoreflection :
    ∃ (U : (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) : SSet.{u + 1}) ⟶
        (InfinityCat.fibre (moduleOneProj k) (algebraVertex (groundSemifree k)) : SSet.{u + 1}))
      (H : (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) : SSet.{u + 1}) ⊗ Δ[1] ⟶
        (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) : SSet.{u + 1})),
      ι₀ ≫ H = U ≫ (InfinityCat.fibre (moduleOneProj k) _).ι ∧ ι₁ ≫ H = 𝟙 _ ∧
        ∀ x, SSet.IsCartesianEdge (moduleOneProj k) (homotopyTrace H x) := by
  let g₀ := algebraVertex (k := k) (groundSemifree k)
  let X : SSet.{u + 1} := InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)
  have : Quasicategory X := quasicategory_moduleObjects
  have : InnerFibration (moduleOneProj k) := isCoCartesianFibration_moduleOneProj.1
  have := quasicategory_dgAlgebra k
  have := innerFibration_lift_point (p := moduleOneProj k)
  have : Quasicategory (Δ[0] : SSet.{u + 1}) := HomInitial.quasicategory_point.{u + 1}
  obtain ⟨G₂, H₂, e₀, e₁, eN, hH₂⟩ := exists_moduleCoreflection k
  have hcart : ∀ {e : X _⦋1⦌}, SSet.IsCartesianEdge (moduleFamilyProj k) e.1 →
      SSet.IsCartesianEdge (moduleOneProj k) e := fun {e} he => by
    have : (opFunctor.{u + 1}).IsEquivalence := opEquivalence.isEquivalence_functor
    rw [isCartesianEdge_iff_isCoCartesianEdge_op] at he ⊢
    exact IsCoCartesianEdge.of_isPullback ((isPullback_moduleOneProj (k := k)).map opFunctor) he
  obtain ⟨U₁, H₁, h₀, h₁, -, hH₁⟩ := exists_cartesian_coreflection (p := moduleOneProj k)
    (q := stdSimplex.isTerminalObj₀.from X) (isStronglyInitial_groundSemifree k)
    (SSet.IsCartesianEdge (moduleOneProj k)) fun x => by
      have hN : (moduleFamilyToNFin k).app _ (homotopyTrace H₂ x.1) =
          NFin.{u + 1}.σ 0 (NFin.pt.{u + 1} 1) := by
        rw [homotopyTrace, ← SSet.yonedaEquiv_comp, Category.assoc, eN, lift_fst_assoc,
          const_comp, (vertex_mem_fibre_iff _ _ _).1 x.2]
        exact SSet.yonedaEquiv_const_one _
      refine ⟨⟨_, mem_fibre_of_app_eq (SimplexCategory.σ 0) hN⟩, ?_, Subtype.ext ?_,
        SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _),
        isCartesianEdge_lift_fromPoint (hcart (hH₂ x.1).1), hcart (hH₂ x.1).1⟩
      · show (moduleFamilyToAlgebra k).app _ ((moduleFamily k : SSet.{u + 1}).δ 1
          (homotopyTrace H₂ x.1)) = g₀
        rw [homotopyTrace, δ_one_component, e₀, ← NatTrans.comp_app_apply, Category.assoc,
          show (Mod g₀).ι ≫ moduleFamilyToAlgebra k = SSet.const g₀ from fibre_ι_comp _ _,
          comp_const, SSet.const_app_vertex]
      · show (moduleFamily k : SSet.{u + 1}).δ 0 (homotopyTrace H₂ x.1) = x.1
        rw [homotopyTrace, δ_zero_component, e₁]
        rfl
  exact ⟨U₁, H₁, h₀, h₁, fun x => (hH₁ x).2⟩

/-- Forgetting on the connective algebra objects is forgetting on the algebras over the ground
ring. -/
theorem connectiveAlgebrasMap_algebraForgetOne :
    connectiveAlgebrasMap k ≫ (algebraFamilyFibreIso (algebraVertex (groundSemifree k))).inv ≫
        (groundAlgebras k).ι ≫ algebraForgetOne k =
      commutativeAlgebraForget (connectiveVectProj k) ≫ connectiveToGround k ≫
        (InfinityCat.fibre (moduleOneProj k) _).ι := by
  rw [← cancel_mono (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)).ι]
  simp only [Category.assoc, algebraForgetOne_ι, connectiveToGround, connectiveToObjects,
    Subcomplex.lift_ι]
  rw [← algebraFamilyFibreIso_forget, Iso.inv_hom_id_assoc]
  ext d x
  rfl

variable {k}
  {U : (algebraFamily k : SSet.{u + 1}) ⟶ (groundAlgebras k : SSet.{u + 1})}
  {K : (algebraFamily k : SSet.{u + 1}) ⊗ Δ[1] ⟶ (algebraFamily k : SSet.{u + 1})}
  (hK₀ : ι₀ ≫ K = U ≫ (groundAlgebras k).ι) (hK₁ : ι₁ ≫ K = 𝟙 _)
  (hK : ∀ B, IsQuasiIsoEdge ((algebraFamilyForget k).app _ (homotopyTrace K B)))
  {G : DGAlgebra k ⟶ (commutativeAlgebras (connectiveVectProj k) : SSet.{u + 1})}
  (hG : G ≫ connectiveAlgebrasMap k =
    (unitAlgebras k ≫ U) ≫ (algebraFamilyFibreIso (algebraVertex (groundSemifree k))).hom)

include hK₀ hK₁ hK hG

/-- **The restriction maps to the algebras as modules over themselves by Cartesian edges.** -/
theorem exists_restrictionTransformation :
    ∃ τ : DGAlgebra k ⊗ Δ[1] ⟶
        (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) : SSet.{u + 1}),
      ι₀ ≫ τ = ((G ≫ commutativeAlgebraForget (connectiveVectProj k)) ≫ connectiveToGround k) ≫
        (InfinityCat.fibre (moduleOneProj k) _).ι ∧
      ι₁ ≫ τ = unitObjectsSection k ∧
      (∀ z, SSet.IsCartesianEdge (moduleOneProj k) (homotopyTrace τ z)) ∧
      ∀ a, homotopyTrace τ a = (algebraForgetOne k).app _
        (homotopyTrace K ((unitAlgebras k).app _ a)) := by
  have htr : ∀ a, homotopyTrace (unitAlgebras k ▷ Δ[1] ≫ K ≫ algebraForgetOne k) a =
      (algebraForgetOne k).app _ (homotopyTrace K ((unitAlgebras k).app _ a)) := fun a => by
    rw [homotopyTrace_whiskerRight, homotopyTrace, ← Category.assoc, SSet.yonedaEquiv_comp]
    rfl
  refine ⟨unitAlgebras k ▷ Δ[1] ≫ K ≫ algebraForgetOne k, ?_, ?_, fun z => ?_, htr⟩
  · rw [ι₀_comp_assoc, reassoc_of% hK₀]
    simp only [Category.assoc]
    rw [← connectiveAlgebrasMap_algebraForgetOne, reassoc_of% hG, Iso.hom_inv_id_assoc]
  · rw [← cancel_mono (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)).ι]
    simp only [Category.assoc, algebraForgetOne_ι]
    rw [ι₁_comp_assoc, reassoc_of% hK₁]
    exact unitAlgebras_forget_eq_unitObjects k
  · rw [htr]
    have : (opFunctor.{u + 1}).IsEquivalence := opEquivalence.isEquivalence_functor
    have h : SSet.IsCartesianEdge (moduleFamilyProj k) ((algebraForgetOne k).app (op ⦋1⦌)
        (homotopyTrace K ((unitAlgebras k).app _ z))).1 := by
      rw [show ((algebraForgetOne k).app (op ⦋1⦌) (homotopyTrace K ((unitAlgebras k).app _ z))).1 =
        (algebraFamilyForget k).app _ (homotopyTrace K ((unitAlgebras k).app _ z)) from by
          rw [← algebraForgetOne_ι k]; rfl]
      refine (isCartesianEdge_single_iff k ?_).2 (hK _)
      rw [show moduleFamilyToNFin k = moduleFamilyProj k ≫ snd _ _ from (lift_snd _ _).symm,
        ← NatTrans.comp_app_apply, ← Category.assoc, algebraFamilyForget_comp, Category.assoc,
        lift_snd, comp_const, SSet.const_app_one_eq_σ]
    rw [isCartesianEdge_iff_isCoCartesianEdge_op] at h ⊢
    exact IsCoCartesianEdge.of_isPullback ((isPullback_moduleOneProj (k := k)).map opFunctor) h

/-- **The comparison of a polynomial algebra factors through the restriction**, by an invertible
map of algebra objects of connective complexes. -/
theorem exists_restriction_edge
    {θ : smallNerve.{u} (PolynomialAlgebraCat k) ⊗ Δ[1] ⟶ (algebraFamily k : SSet.{u + 1})}
    (hθt : NFin.{u + 1} ◁ (ι₀ ≫ θ) ≫ algebraTuples k =
      NFin.{u + 1} ◁ polynomialIncl k ≫ algebraDiagramLift k ≫ (connectiveVect k).ι ≫
        (Mod (algebraVertex (groundSemifree k))).ι)
    (hθ₀ : ι₀ ≫ θ ≫ algebraFamilyProj k = SSet.const (algebraVertex (groundSemifree k)))
    (hθ₁ : ι₁ ≫ θ = polynomialYoneda k ≫ unitAlgebras k)
    (hθ : ∀ a, IsQuasiIsoEdge ((algebraFamilyForget k).app _ (homotopyTrace θ a)))
    (R : PolynomialAlgebraCat k) :
    ∃ (t : Edge (polynomialObject R) (G.app _
        ((polynomialYoneda k).app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj R)))))
      (c : (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) : SSet.{u + 1}) _⦋2⦌),
      InfinityCat.IsInvertibleEdge t ∧
      (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) : SSet.{u + 1}).δ 2 c =
        (connectiveToGround k ≫ (InfinityCat.fibre (moduleOneProj k) _).ι).app _
          ((commutativeAlgebraForget (connectiveVectProj k)).app _ t.edge) ∧
      (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) : SSet.{u + 1}).δ 0 c =
        (algebraForgetOne k).app _ (homotopyTrace K ((unitAlgebras k).app _
          ((polynomialYoneda k).app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj R))))) ∧
      (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) : SSet.{u + 1}).δ 1 c =
        (algebraForgetOne k).app _
          (homotopyTrace θ (nerveEquiv.symm (AsSmall.up.obj R))) := by
  have := quasicategory_algebraFamily k
  have := innerFibration_algebraFamilyProj k
  have := quasicategory_groundAlgebras k
  have := quasicategory_dgAlgebra k
  let g₀ := algebraVertex (k := k) (groundSemifree k)
  let x₀ : (smallNerve.{u} (PolynomialAlgebraCat k) : SSet.{u + 1}) _⦋0⦌ :=
    nerveEquiv.symm (AsSmall.up.obj R)
  let a := (polynomialYoneda k).app _ x₀
  let sA := (unitAlgebras k).app _ a
  let b₀ : smallNerve.{u} (PolynomialAlgebraCat k) ⟶ (groundAlgebras k : SSet.{u + 1}) :=
    Subcomplex.lift (ι₀ ≫ θ) (range_le_fibre _ _ _ (by rw [Category.assoc]; exact hθ₀))
  let ε : Edge ((groundAlgebras k).ι.app _ (U.app _ sA)) sA := MapEdge.component K hK₀ hK₁ sA
  have hε : SSet.IsCartesianEdge (algebraFamilyProj k) ε.edge :=
    (isCartesianEdge_algebraFamilyProj_iff k _).2 (hK sA)
  let T : Edge ((groundAlgebras k).ι.app _ (b₀.app _ x₀)) sA :=
    MapEdge.component θ (f := b₀ ≫ (groundAlgebras k).ι) (g := polynomialYoneda k ≫ unitAlgebras k)
      (Subcomplex.lift_ι _ _).symm hθ₁ x₀
  obtain ⟨w₀, hw₀⟩ := (overObjects.bijective_map_comp_of_isStronglyFinal
    (isStronglyFinal_algebraCoreflection k ε hε) (b₀.app _ x₀)).2
      (HomotopyCategory.homMk T.toTruncated)
  obtain ⟨w, rfl⟩ := TwoCells.exists_homMk_eq w₀
  let w' := w.map (groundAlgebras k).ι
  obtain ⟨c⟩ := (TwoCells.nonempty_compStruct_iff w' ε T).2 hw₀
  have hwi : InfinityCat.IsInvertibleEdge w := by
    have h := IsCartesianEdge.first_of_triangle inferInstance c.simplex (c.d₀.symm ▸ hε)
      (c.d₁.symm ▸ (isCartesianEdge_algebraFamilyProj_iff k _).2 (hθ x₀))
    rw [c.d₂] at h
    have hinv := IsCartesianEdge.isInvertibleEdge_of_degenerate inferInstance _ h (s := g₀)
      ((congrArg (fun φ => φ.app _ w.edge) (fibre_ι_comp _ _)).trans
        (SSet.const_app_one_eq_σ g₀ _))
    obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_fibre w
      (isCoCartesianEdge_of_isInvertibleEdge inferInstance _
        ((InfinityCat.isInvertibleEdge_iff_edge _).1 hinv))
    exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
  let Φ := algebraFamilyFibreIso g₀
  have hb : Φ.hom.app _ (b₀.app _ x₀) = (connectiveAlgebrasMap k).app _ (polynomialObject R) := by
    refine (congrArg (fun φ => φ.app (op ⦋0⦌) x₀)
      (comp_algebraFamilyFibreIso_polynomial hθt (b := b₀) (Subcomplex.lift_ι _ _))).trans ?_
    exact congrArg (fun z => (connectiveAlgebrasMap k).app _ ((toAlgebraObjects k).app _ z))
      (ComposableArrows.ext₀ rfl)
  have hA : Φ.hom.app _ (U.app _ sA) = (connectiveAlgebrasMap k).app _ (G.app _ a) :=
    (congrArg (fun φ => φ.app (op ⦋0⦌) a) hG).symm
  have hincl := isFullInclusion_connectiveAlgebrasMap k
  have := hincl.mono
  have hinj : Function.Injective ((connectiveAlgebrasMap k).app (op ⦋0⦌)) :=
    (mono_iff_injective _).1 inferInstance
  let C' : SSet.{u + 1} := commutativeAlgebras (vectProj k)
  let wΦ : Edge ((connectiveAlgebrasMap k).app _ (polynomialObject R))
      ((connectiveAlgebrasMap k).app _ (G.app _ a)) := (w.map Φ.hom).ofEq hb hA
  obtain ⟨l, hl⟩ := Generation.mem_range_of_isFullInclusion hincl wΦ.edge fun v => by
    obtain ⟨j, rfl⟩ := SimplexCategory.exists_eq_const_of_zero v
    fin_cases j
    · exact ⟨_, wΦ.src_eq.symm.trans
        (congrArg (fun φ : ⦋0⦌ ⟶ ⦋1⦌ => C'.map φ.op wΦ.edge) (by ext l; fin_cases l; rfl))⟩
    · exact ⟨_, wΦ.tgt_eq.symm.trans
        (congrArg (fun φ : ⦋0⦌ ⟶ ⦋1⦌ => C'.map φ.op wΦ.edge) (by ext l; fin_cases l; rfl))⟩
  let t : Edge (polynomialObject R) (G.app _ a) := Edge.mk l
    (hinj (by rw [SSet.δ_naturality_apply, hl, wΦ.src_eq]))
    (hinj (by rw [SSet.δ_naturality_apply, hl, wΦ.tgt_eq]))
  have hl' : (connectiveAlgebrasMap k).app _ l = Φ.hom.app _ w.edge := hl
  have hw : (algebraForgetOne k).app _ ((groundAlgebras k).ι.app _ w.edge) =
      (connectiveToGround k ≫ (InfinityCat.fibre (moduleOneProj k) _).ι).app _
        ((commutativeAlgebraForget (connectiveVectProj k)).app _ l) := by
    refine Eq.trans ?_ (congrArg (fun φ => φ.app (op ⦋1⦌) l)
      (connectiveAlgebrasMap_algebraForgetOne k))
    show _ = (algebraForgetOne k).app _ ((groundAlgebras k).ι.app _
      (Φ.inv.app _ ((connectiveAlgebrasMap k).app _ l)))
    rw [hl']
    exact congrArg (fun z => (algebraForgetOne k).app _ ((groundAlgebras k).ι.app _ z))
      (Φ.hom_inv_id_app_apply _ w.edge).symm
  refine ⟨t, (algebraForgetOne k).app _ c.simplex, ?_, ?_, ?_, ?_⟩
  · exact Generation.isInvertibleEdge_of_isFullInclusion hincl t
      (InfinityCat.isInvertibleEdge_of_edge_eq (f := w.map Φ.hom) hl'.symm
        (IsInvertibleEdge.map hwi _))
  · exact (δ_naturality_apply (algebraForgetOne k) 2 c.simplex).symm.trans
      ((congrArg ((algebraForgetOne k).app _) c.d₂).trans hw)
  · exact (δ_naturality_apply (algebraForgetOne k) 0 c.simplex).symm.trans
      (congrArg ((algebraForgetOne k).app _) c.d₀)
  · exact (δ_naturality_apply (algebraForgetOne k) 1 c.simplex).symm.trans
      (congrArg ((algebraForgetOne k).app _) c.d₁)

omit hK₀ hK₁ hK hG [CharZero k] [Algebra ℚ k] in
/-- A triangle of modules with single modules on two sides is one of single modules. -/
theorem mem_singleModules_of_sides (σ : (moduleFamily k : SSet.{u + 1}) _⦋2⦌)
    {e₂ e₀ : (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) : SSet.{u + 1}) _⦋1⦌}
    (h₂ : (moduleFamily k : SSet.{u + 1}).δ 2 σ = e₂.1)
    (h₀ : (moduleFamily k : SSet.{u + 1}).δ 0 σ = e₀.1) :
    σ ∈ (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)).obj (op ⦋2⦌) := by
  let X : SSet.{u + 1} := InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)
  have hpt : ∀ (l : Fin 3) (z : X _⦋1⦌), (SSet.const (NFin.pt.{u + 1} 1) : X ⟶ _).app _ z =
      NFin.{u + 1}.δ l (NFin.{u + 1}.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op (NFin.pt 1)) :=
    fun l z => by
      refine (SSet.const_app_one_eq_σ _ _).trans ?_
      show _ = ((NFin.{u + 1}).map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op ≫
        (NFin.{u + 1}).map (SimplexCategory.δ l).op) _
      rw [← Functor.map_comp, ← op_comp]
      exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => NFin.{u + 1}.map φ.op _) (Subsingleton.elim _ _)
  refine mem_fibre_of_app_eq (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) (nerve_ext_two ?_ ?_)
  · refine (δ_naturality_apply (moduleFamilyToNFin k) 2 σ).symm.trans ?_
    rw [h₂]
    exact (congrArg (fun φ => φ.app (op ⦋1⦌) e₂) (fibre_ι_comp _ _)).trans (hpt _ _)
  · refine (δ_naturality_apply (moduleFamilyToNFin k) 0 σ).symm.trans ?_
    rw [h₀]
    exact (congrArg (fun φ => φ.app (op ⦋1⦌) e₀) (fibre_ι_comp _ _)).trans (hpt _ _)

/-- **The variables of a polynomial algebra give a universal arrow to the underlying complexes of
restrictions.** -/
theorem exists_isUniversalArrow_variables_groundRestriction (R : PolynomialAlgebraCat k) :
    ∃ (t : Edge (polynomialObject R) (G.app _
        ((polynomialYoneda k).app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj R)))))
      (η : Edge ((moduleComplexes k).app (op ⦋0⦌) (nerveEquiv.symm (variablesModule R)))
        ((commutativeAlgebraForget (connectiveVectProj k)).app _ (G.app _
          ((polynomialYoneda k).app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj R)))))),
      InfinityCat.IsInvertibleEdge t ∧
      InfinityCat.IsUniversalArrow (d := (polynomialYoneda k).app (op ⦋0⦌)
          (nerveEquiv.symm (AsSmall.up.obj R)))
        (G ≫ commutativeAlgebraForget (connectiveVectProj k)) η ∧
      HomotopyCategory.homMk (variablesEdge R).toTruncated ≫
          HomotopyCategory.homMk
            (t.map (commutativeAlgebraForget (connectiveVectProj k))).toTruncated =
        HomotopyCategory.homMk η.toTruncated := by
  have := quasicategory_dgAlgebra k
  have : Quasicategory (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1}) :=
    quasicategory_connectiveComplexes k
  have : Quasicategory
      (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) : SSet.{u + 1}) :=
    quasicategory_moduleObjects
  have : InnerFibration (moduleOneProj k) := isCoCartesianFibration_moduleOneProj.1
  obtain ⟨θ, hθt, hθ₀, hθ₁, hθ, hv⟩ := exists_polynomialUnitArrows k
  obtain ⟨g, σ, hg, hσ₂, hσ₀, hσ₁⟩ := hv R
  obtain ⟨U₁, H₁, hU₀, hU₁, hU⟩ := exists_singleModuleCoreflection k
  obtain ⟨τ, τ₀, τ₁, hτ, htr⟩ := exists_restrictionTransformation hK₀ hK₁ hK hG
  obtain ⟨t, c, ht, hc₂, hc₀, hc₁⟩ :=
    exists_restriction_edge hK₀ hK₁ hK hG hθt hθ₀ hθ₁ hθ R
  obtain ⟨η, hη⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk
        (V := (truncation 2).obj (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1}))
        (variablesEdge R).toTruncated ≫
      HomotopyCategory.homMk
        (V := (truncation 2).obj (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1}))
        (t.map (commutativeAlgebraForget (connectiveVectProj k))).toTruncated)
  refine ⟨t, η, ht, ?_, hη.symm⟩
  have e₂ : (moduleFamily k : SSet.{u + 1}).δ 2 σ = ((connectiveToGround k ≫
      (InfinityCat.fibre (moduleOneProj k) _).ι).app _ (variablesEdge R).edge).1 := hσ₂
  have e₀ : (moduleFamily k : SSet.{u + 1}).δ 0 σ = ((algebraForgetOne k).app _
      (homotopyTrace θ (nerveEquiv.symm (AsSmall.up.obj R)))).1 := by
    rw [hσ₀, ← algebraForgetOne_ι k]
    rfl
  exact isUniversalArrow_of_triangles (isStronglyInitial_groundSemifree k) hU₀ hU₁ hU
    (isFullyFaithful_of_isFullInclusion (isFullInclusion_connectiveToGround k))
    (F := G ≫ commutativeAlgebraForget (connectiveVectProj k)) τ₀ τ₁ hτ
    (a := (polynomialYoneda k).app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj R)))
    (η₁ := variablesEdge R) (η₂ := t.map (commutativeAlgebraForget (connectiveVectProj k)))
    hη.symm hg c ⟨σ, mem_singleModules_of_sides σ e₂ e₀⟩ (Subtype.ext e₂) (Subtype.ext hσ₁) hc₂
    (hc₀.trans (htr _).symm) ((Subtype.ext e₀).trans hc₁.symm)

end LanglandsSpectral

end
