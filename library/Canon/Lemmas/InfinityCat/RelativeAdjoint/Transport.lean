import Canon.Lemmas.InfinityCat.CoCartesianTransportRel
import Canon.Lemmas.InfinityCat.MappingSpaces.Opposite
import Canon.Lemmas.InfinityCat.RelativeAdjoint.Existence

/-!
# Transport of cylinders for Cartesian fibrations

A map whose opposite is a coCartesian fibration, that is a Cartesian fibration, lifts cylinders
from their ends `1` relative to monomorphisms, with components whose opposites are coCartesian.
The degenerate edges are among these. This is the hypothesis under which relative left adjoints
exist fibre by fibre (`InfinityCat.exists_relativeLeftAdjoint`).

## Main results

* `InfinityCat.hasRelativeTransport_of_op`: the lifting property.
* `InfinityCat.isCoCartesianEdge_op_σ_zero`: degenerate edges have coCartesian opposites.
* `InfinityCat.exists_relativeLeftAdjoint_of_op`: the relative left adjoint for maps of Cartesian
  fibrations that preserve Cartesian edges.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X S K A : SSet.{u}}

/-- A cylinder on an opposite, as the opposite of a cylinder. -/
noncomputable def opEndCylinder (K : SSet.{u}) : Δ[1] ⊗ K.op ⟶ (Δ[1] ⊗ K : SSet.{u}).op :=
  (stdSimplex.opIso ⦋1⦌).inv ▷ K.op ≫ opTensor Δ[1] K

instance isIso_opEndCylinder (K : SSet.{u}) : IsIso (opEndCylinder K) := by
  have : IsIso (opTensor (Δ[1] : SSet.{u}) K) := by
    have (d : SimplexCategoryᵒᵖ) : IsIso ((opTensor (Δ[1] : SSet.{u}) K).app d) :=
      (isIso_iff_bijective _).2 ⟨fun a b h => h, fun b => ⟨b, rfl⟩⟩
    exact NatIso.isIso_of_isIso_app _
  exact IsIso.comp_isIso

/-- The opposite cylinder is natural in the base. -/
theorem opEndCylinder_naturality (f : A ⟶ K) :
    (Δ[1] : SSet.{u}) ◁ opFunctor.map f ≫ opEndCylinder K =
      opEndCylinder A ≫ opFunctor.map ((Δ[1] : SSet.{u}) ◁ f) := rfl

/-- The opposite of the end `1` is the end `0`. -/
theorem endIncl_zero_opEndCylinder (K : SSet.{u}) :
    endIncl 0 K.op ≫ opEndCylinder K = opFunctor.map (endIncl 1 K) := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun a => ?_
  refine congrArg opObjEquiv.symm (Prod.ext ?_ rfl)
  exact asOrderHom_injective fun l => rfl

/-- The edge of the opposite of a cylinder is the opposite of its edge. -/
theorem cylinderEdge_opEndCylinder (l : Δ[1] ⊗ K ⟶ X) (k : K _⦋0⦌) :
    cylinderEdge (opEndCylinder K ≫ opFunctor.map l) (opObjEquiv.symm k) =
      opObjEquiv.symm (cylinderEdge l k) := by
  change opObjEquiv.symm (l.app _ _) = opObjEquiv.symm (l.app _ _)
  refine congrArg (fun z => opObjEquiv.symm (l.app _ z)) (Prod.ext ?_ ?_)
  · exact asOrderHom_injective fun i => Fin.rev_rev i
  · change K.map _ k = K.map _ k
    exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => K.map φ.op k) (Subsingleton.elim _ _)

/-- A map with coCartesian opposite lifts cylinders from their ends `1`, relative to
monomorphisms, with components whose opposites are coCartesian. -/
theorem hasRelativeTransport_of_op {p : X ⟶ S}
    (hp : IsCoCartesianFibration (opFunctor.map p)) :
    HasRelativeTransport p fun e =>
      IsCoCartesianEdge (opFunctor.map p) (opObjEquiv.symm e) := by
  intro A K i _ a H g hH hg hg₁ hedge
  have : opFunctor.{u}.Full := opEquivalence.full_functor
  have : opFunctor.{u}.Faithful := opEquivalence.faithful_functor
  have : opFunctor.{u}.PreservesMonomorphisms :=
    inferInstanceAs opEquivalence.functor.PreservesMonomorphisms
  obtain ⟨l', hl'p, hl'g, hl'a, hl'e⟩ := hp.exists_transport_of_mono (opFunctor.map i)
    (opFunctor.map a) (opEndCylinder K ≫ opFunctor.map H) (opEndCylinder A ≫ opFunctor.map g)
    (by rw [reassoc_of% endIncl_zero_opEndCylinder, ← Functor.map_comp, hH, Functor.map_comp])
    (by rw [reassoc_of% opEndCylinder_naturality, Category.assoc, ← Functor.map_comp, hg,
      Functor.map_comp])
    (by rw [reassoc_of% endIncl_zero_opEndCylinder, ← Functor.map_comp, hg₁, Functor.map_comp])
    (fun k => by
      obtain ⟨k, rfl⟩ := opObjEquiv.symm.surjective k
      exact (congrArg (IsCoCartesianEdge (opFunctor.map p))
        (cylinderEdge_opEndCylinder g k)).mpr (hedge k))
  obtain ⟨l, hl⟩ := opFunctor.map_surjective (inv (opEndCylinder K) ≫ l')
  have hl' : opEndCylinder K ≫ opFunctor.map l = l' := by rw [hl, IsIso.hom_inv_id_assoc]
  refine ⟨l, opFunctor.map_injective ?_, opFunctor.map_injective ?_, opFunctor.map_injective ?_,
    fun k => ?_⟩
  · rw [← cancel_epi (opEndCylinder K), Functor.map_comp, reassoc_of% hl', hl'p]
  · rw [← cancel_epi (opEndCylinder A), Functor.map_comp,
      ← reassoc_of% opEndCylinder_naturality, hl', hl'g]
  · rw [Functor.map_comp, ← endIncl_zero_opEndCylinder, Category.assoc, hl', hl'a]
  · change IsCoCartesianEdge (opFunctor.map p) (opObjEquiv.symm (cylinderEdge l k))
    rw [← cylinderEdge_opEndCylinder, hl']
    exact hl'e _

/-- Degenerate edges have coCartesian opposites. -/
theorem isCoCartesianEdge_op_σ_zero [Quasicategory S.op] {p : X ⟶ S}
    (hp : InnerFibration (opFunctor.map p)) (x : X _⦋0⦌) :
    IsCoCartesianEdge (opFunctor.map p) (opObjEquiv.symm (X.σ 0 x)) := by
  have e : X.op.σ 0 (opObjEquiv.symm x) = opObjEquiv.symm (X.σ 0 x) := by
    rw [op_σ]
    rfl
  rw [← e]
  exact isCoCartesianEdge_σ_zero' hp _

/-- A map of Cartesian fibrations over a quasicategory that preserves Cartesian edges has a
relative left adjoint as soon as it has one fibre by fibre: universal arrows in the fibres
assemble to a functor over the base with a transformation from the identity. -/
theorem exists_relativeLeftAdjoint_of_op {C D : SSet.{u}} [Quasicategory S] {q : C ⟶ S}
    {p : D ⟶ S} {G : D ⟶ C} [InnerFibration q] [InnerFibration p] (hG : G ≫ q = p)
    (hq : IsCoCartesianFibration (opFunctor.map q)) (hp : IsCoCartesianFibration (opFunctor.map p))
    (hG₁ : ∀ e, IsCoCartesianEdge (opFunctor.map p) (opObjEquiv.symm e) →
      IsCoCartesianEdge (opFunctor.map q) (opObjEquiv.symm (G.app _ e)))
    (m : C _⦋0⦌ → (relComma q p G) _⦋0⦌) (hm : ∀ c, (relComma.src q p G).app _ (m c) = c)
    (huniv : ∀ c, relComma.IsFibrewiseUniversal (m c)) :
    ∃ (F : C ⟶ D) (η : Δ[1] ⊗ C ⟶ C), F ≫ p = q ∧ endIncl 0 C ≫ η = 𝟙 C ∧
      endIncl 1 C ≫ η = F ≫ G ∧ η ≫ q = snd _ _ ≫ q ∧
      ∀ c : C _⦋0⦌, relComma.cod (SSet.const (X := Δ[0]) (m c)) = SSet.const (F.app _ c) ∧
        relComma.arrow (SSet.const (X := Δ[0]) (m c)) = Δ[1] ◁ SSet.const c ≫ η :=
  have : Quasicategory S.op := SSet.JoyalHorn.quasicategory_op
  exists_relativeLeftAdjoint hG (hasRelativeTransport_of_op hq) (hasRelativeTransport_of_op hp)
    (isCoCartesianEdge_op_σ_zero hq.1) (isCoCartesianEdge_op_σ_zero hp.1) hG₁ m hm huniv

end InfinityCat
