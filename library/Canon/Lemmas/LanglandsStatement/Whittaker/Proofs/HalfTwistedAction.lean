import Canon.Bridge.Proofs.DerivedGeometry.AffineSheaves.Pushforward
import Canon.Lemmas.DerivedGeometry.UnitSheaf
import Canon.Lemmas.InfinityCat.Operators.DualisableCompact
import Canon.Lemmas.InfinityCat.Stable.FibreImage
import Canon.Lemmas.InfinityCat.UnitVertexObject
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeInvolution

/-!
# Complexes preserve half-twisted crystals

The crystals `π^* V ⊗ F` with `F` half-twisted are half-twisted for every complex `V`: this holds
for the unit, and the complexes with this property are closed under colimits and fibres.

See more: Gaitsgory and others, *Proof of the geometric Langlands conjecture I*, Section 1.1.

## Main results

* `LanglandsStatement.mem_halfTwisted_tensor`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace LanglandsStatement

open DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} {L : StackLine X}

/-- Tensoring with a unit object on the left gives an isomorphic object. -/
theorem nonempty_iso_unit_tensor {C : SymmetricMonoidalInfinityCategory.{u}}
    {T : (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}) ⟶
      (underlying C.proj : SSet.{u})} (hT : C.IsTensorProduct T)
    (a : (underlying C.proj : SSet.{u}) _⦋0⦌) {x : (underlying C.proj : SSet.{u}) _⦋0⦌}
    (hx : C.IsUnitObject x) :
    Nonempty (Truncated.HomotopyCategory.mk
        (V := (truncation 2).obj (underlying C.proj : SSet.{u})) (T.app _ (x, a)) ≅
      Truncated.HomotopyCategory.mk a) := by
  obtain ⟨i⟩ := Operators.nonempty_tensor_objColour_iso hT (SSet.const x) (𝟙 _) a
  obtain ⟨j⟩ := Operators.nonempty_objColour_iso_unit hx
  refine ⟨eqToIso (congrArg Truncated.HomotopyCategory.mk
    (congrArg (fun z => T.app _ (z, a)) (SSet.const_app_vertex x a)).symm) ≪≫
    (Operators.underlyingToColours C).preimageIso (i.symm ≪≫
      ((eqToIso (congrArg Operators.objColour (SSet.const_app_vertex x a)) ≪≫ j) ⊗ᵢ Iso.refl _) ≪≫
      λ_ _)⟩

/-- **Complexes preserve half-twisted crystals.** -/
theorem mem_halfTwisted_tensor [Quasicategory (DGAlgebra k)]
    (hfib : ∀ (a b z w : (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌)
      (f'' : Edge a z) (g : Edge z w) (g'' : Edge a b) (f : Edge b w) (h : Edge a w)
      (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h),
      SSet.IsZeroVertex (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) z →
      SSet.IsPullbackSquare τ₁ τ₂ → b ∈ (halfTwisted L).obj (op ⦋0⦌) →
      w ∈ (halfTwisted L).obj (op ⦋0⦌) → a ∈ (halfTwisted L).obj (op ⦋0⦌))
    {T : (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) ⊗
        (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) ⟶
      (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1})}
    (hT : (Prestack.qcohMonoidal (isCoCartesianFamily_moduleFamilyProj k)
      (squareRootGerbe L).deRham).IsTensorProduct T)
    (hTc : PreservesColimitsInEachVariable.{u} T)
    (v : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) _⦋0⦌)
    {m : (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌}
    (hm : m ∈ (halfTwisted L).obj (op ⦋0⦌)) :
    T.app _ ((Prestack.underlyingPullback (Prestack.toPoint (squareRootGerbe L).deRham)).app _ v, m)
      ∈ (halfTwisted L).obj (op ⦋0⦌) := by
  let Z := (squareRootGerbe L).deRham
  have hst := Prestack.isStableCategory_qcoh Z
  have hst₀ := Prestack.isStableCategory_qcoh (Prestack.point k)
  have := hst.quasicategory
  have := hst₀.quasicategory
  obtain ⟨y, hy⟩ := Prestack.exists_isStronglyInitial_point (k := k)
  let π := Prestack.underlyingPullback (Prestack.toPoint Z)
  let g := π ≫ lift (𝟙 (Prestack.QCoh Z : SSet.{u + 1})) (SSet.const m) ≫ T
  have hg : SSet.PreservesSmallColimits.{u} g :=
    PresentableObj.preservesSmallColimits_comp
      (Prestack.preservesSmallColimits_underlyingPullback_field _) (hTc.1 m)
  have happ : ∀ x, g.app (op ⦋0⦌) x = T.app _ (π.app _ x, m) := fun x =>
    congrArg (fun z => T.app _ (π.app _ x, z)) (SSet.const_app_vertex m (π.app _ x))
  rw [← happ]
  refine Prestack.forall_of_isUnitObject_of_closed hy
    ((Prestack.isUnitVertex_structureSheaf (Prestack.point k)).isUnitObject
      (Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k)
        (Prestack.point k)))
    (fun x => g.app _ x ∈ (halfTwisted L).obj (op ⦋0⦌)) ?_ (fun K hK p c hp hc => ?_)
    (fun a b z w f'' g'' e f h τ₁ τ₂ hz hsq hb hw =>
      prop_app_of_isPullbackSquare hst₀ hst hg (· ∈ (halfTwisted L).obj (op ⦋0⦌)) hfib hz hsq hb hw)
    v
  · rw [happ]
    have hx : π.app _ (Prestack.structureSheaf (Prestack.point k)) = Prestack.structureSheaf Z :=
      Subtype.ext (Prestack.pullback_structureSheaf (Prestack.toPoint Z))
    rw [hx]
    obtain ⟨i⟩ := nonempty_iso_unit_tensor hT m
      ((Prestack.isUnitVertex_structureSheaf Z).isUnitObject
        (Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Z))
    exact mem_halfTwisted_of_retract L ⟨i.hom, i.inv, i.hom_inv_id⟩ hm
  · refine mem_halfTwisted_of_isColimitCocone L
      ((preservesSmallColimits_iff g).1 hg K hK _ _ (isColimitCocone_of_sset hc)) fun j => ?_
    rw [← Category.assoc, ι₀_coconeCylinder]
    exact hp j

end LanglandsStatement

end
