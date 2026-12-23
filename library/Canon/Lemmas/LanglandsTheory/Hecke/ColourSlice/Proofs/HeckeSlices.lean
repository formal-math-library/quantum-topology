import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.ReductiveModel
import Canon.Lemmas.LanglandsTheory.Hecke.ColourSlice.LatticeChain
import Canon.Lemmas.LanglandsTheory.Hecke.ColourSlice.Proofs.OutputPushes
import Canon.Lemmas.LanglandsTheory.Hecke.ColourSlice.Proofs.SliceInvariant
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.ClassifiedAdjointable
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.DiscLatticesIndProjective
import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.ChainBase

/-!
# Slices at Hecke outputs are ind-proper

Under a chain over the part at a Hecke output the slice of the transport is classified on reduced
algebras by the families of lattices at the cuts with given first and last ones: every family is
that of a point, unique up to a unique isomorphism.  These families are ind-projective over the
algebra, so the slice is universally left adjointable and its reduced points descend.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 3.1.

## Main results

* `LanglandsTheory.Hecke.exists_slice_cutFamily_eq`: every family is that of a point.
* `LanglandsTheory.Hecke.isUniversallyLeftAdjointable_deRhamMap_sliceParams_of_isHecke`
* `LanglandsTheory.Hecke.exists_descended_slice_of_isHecke`
* `LanglandsTheory.Hecke.isUniversallyLeftAdjointable_toOutputPart`
-/

noncomputable section

universe u w

open CategoryTheory Opposite AlgebraicGeometry HopfAlgebra ClassicalLanglands LanglandsStatement
  LanglandsSpectral DerivedGeometry InfinityCat
open LanglandsTheory.PointsDescend
open FactorisationOperation
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.Hecke

namespace Frame

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {I : Type u} [Fintype I] {b : FrameBase X H I} {n : ℕ} {e : Fin n → Fin n → H}

/-- Families that satisfy the conditions have the given first and last lattices. -/
theorem pushLattice_eq_of_satisfies_cutConditions {ρ : FactorisationOperation.{w}}
    (hρ : (colour ρ).isHecke = true) (σ : Label ρ → I)
    {L : Bool → Submodule (discRing (paramTuple b.tuple (AlgHom.id k b.disc.algebra)))
      (DiskRows n b.affine (AlgHom.id k b.disc.algebra))}
    {hL : ∀ ε, IsDiskLattice b.affine e (L ε)} {A : CommAlgCat.{u} k}
    {φ : b.disc.algebra →ₐ[k] A}
    {M : ULift.{u} (InputSet ρ) → Submodule (discRing (paramTuple b.tuple φ))
      (DiskRows n b.affine φ)}
    (h : (cutConditions hρ σ L hL).Satisfies φ M) (ε : Bool) :
    pushLattice b.affine (AlgHom.comp_id φ) (L ε) = M ⟨endpointInputs ρ ε⟩ := by
  obtain ⟨p, hp⟩ := h.2 ⟨Sum.inr (ε, false)⟩
  obtain ⟨p', hp'⟩ := h.2 ⟨Sum.inr (ε, true)⟩
  have ht : ∀ q, (cutConditions hρ σ L hL).ideal ⟨Sum.inr q⟩ = ⊤ := fun _ => rfl
  rw [ht, Ideal.map_top, Ideal.top_pow, Submodule.top_smul] at hp hp'
  exact le_antisymm hp hp'

/-- A family with the parameters and the lattices of a frame is that of the frame. -/
theorem toFamily_push_id {J E : Type u} (D : LatticeConditions b.affine e J E)
    (hc : FDComod.IsComatrix (k := k) e) {A : ChainPoint.{u, w} X (hopfGroup k H)} {f q : Frame b A}
    (hq : q = f) (U : J → InputSet A.operation)
    (h : D.Satisfies q.map.hom fun j => q.cutLattice e (U j)) (L : D.Family A.algebra)
    (hm : f.map.hom = L.map) (hl : ∀ j, HEq (f.cutLattice e (U j)) (L.lattice j)) :
    (q.toFamily D U h).push hc (eqToHom (rfl : A.algebra = A.algebra)).hom = L := by
  subst hq
  refine LatticeConditions.Family.eq_of ((AlgHom.id_comp _).trans hm) fun j => ?_
  exact (LatticeConditions.heq_pushLattice rfl (AlgHom.id_comp _) _).trans
    ((heq_of_eq (pushLattice_id rfl _ _)).trans (hl j))

end Frame

/-- Over the part at an output no modification or every one has been made. -/
theorem inputSet_outputPart_eq {ρ : FactorisationOperation.{u + 1}}
    (V : InputSet (outputPart ρ)) : V = startInputs _ ∨ V = endInputs _ := by
  rcases Set.eq_empty_or_nonempty V.1 with h | ⟨a, ha⟩
  · exact Or.inl (Subtype.ext h)
  · refine Or.inr (Subtype.ext (Set.Subset.antisymm V.2.1 fun c hc => ?_))
    exact Option.some.inj (hc.2.trans (V.2.1 ha).2.symm) ▸ ha

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {ρ : FactorisationOperation.{u + 1}}

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- The points of `v` over an algebra are disjoint across the clusters of the operation. -/
theorem isClusterDisjoint_outputLabel (v : ChainFibre k H X (outputPart ρ))
    {R : CommAlgCat.{u} k} (φ : v.1.algebra ⟶ R) :
    IsClusterDisjoint X (colour ρ)
      fun j => testHom φ ≫ v.1.points (labelsAt (ρ := outputPart ρ) v.2 j) := by
  have key : ∀ {τ : FactorisationOperation.{u + 1}} (h : τ = outputPart ρ)
      (x : Label τ → (testScheme v.1.algebra ⟶ X)), IsClusterDisjoint X (colour τ) x →
      IsClusterDisjoint X (colour ρ) fun j => testHom φ ≫ x (labelsAt h j) := by
    rintro τ rfl x hx i j hij
    exact (hx i j hij).restrict (testHom φ).left
  exact key v.2 v.1.points v.1.disjoint

variable
  {hC : ∀ (a : ChainPoint.{u, u + 1} X (hopfGroup k H)) {d : OperationWithAlgebra k}
    (f : (chainBase k H X).obj a ⟶ d),
    ∃ (b : ChainPoint.{u, u + 1} X (hopfGroup k H)) (φ : a ⟶ b),
      (chainBase k H X).IsHomLift f φ}
  {hC' : ∀ {a b c : ChainPoint.{u, u + 1} X (hopfGroup k H)} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (chainBase k H X).obj b ⟶ (chainBase k H X).obj c),
    (chainBase k H X).map φ ≫ w = (chainBase k H X).map g →
      ∃! χ : b ⟶ c, (chainBase k H X).map χ = w ∧ φ ≫ χ = g}
  (hρ : (colour ρ).isHecke = true) (v : ChainFibre k H X (outputPart ρ))
  {n : ℕ} {e : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) e)
  (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ e p.1 p.2) = ⊤)

omit [Algebra.FiniteType k H] in
include hc htop in
/-- **A framed chain over the operation with the first and last lattices of `v` is a point of the
slice.** -/
theorem exists_slice_of_frame (a : ChainFibre k H X ρ) (f : Frame (outputBase hρ v) a.1)
    (hlab : ∀ j, f.label (labelsAt a.2 j) = ULift.up (labelsAt (ρ := outputPart ρ) v.2 j))
    (hend : ∀ ε, pushLattice (outputBase hρ v).affine (g := f.map.hom)
      (f := AlgHom.id k (outputBase hρ v).disc.algebra) (f' := f.map.hom) (AlgHom.comp_id _)
      ((outputFrame hρ v).cutLattice e (endpointInputs v.1.operation ε)) =
        f.cutLattice e (inputsAt a.2 (endpointInputs ρ ε))) :
    ∃ γ : v ⟶ (operationTransport (chainBase k H X) hC hC' (toOutputPart ρ)).obj a,
      sliceFrame (hC := hC) (hC' := hC') hρ (⟨a, γ⟩ : (OutputSlice hC hC' v).obj) = f := by
  let T := transportObj (chainBase k H X) hC (toOutputPart ρ) a
  let τ := transportHom (chainBase k H X) hC (toOutputPart ρ) a
  have ha : a.1.operation = ρ := a.2
  have hT : T.1.operation = outputPart ρ := T.2
  have hv : v.1.operation = outputPart ρ := v.2
  have hTh : (colour T.1.operation).isHecke = true := isHecke_of_eq (ρ := outputPart ρ) hT hρ
  obtain ⟨hτb, hτl, hτj⟩ := outputMap_facts (o := τ.operation) ha hT
    (congrArg Prod.fst (map_transportHom (chainBase k H X) hC (toOutputPart ρ) a))
  let g := f.push τ hτl.2 hTh
  obtain ⟨htopN, hN⟩ := identityMap_lift (o := eqToHom (hv.trans hT.symm)) hv hT rfl
    (isHecke_output hρ v) hTh
  have hends : ∀ ε, pushLattice (outputBase hρ v).affine (g := g.map.hom)
      (f := (outputFrame hρ v).map.hom) (f' := g.map.hom) (AlgHom.comp_id _)
      ((outputFrame hρ v).cutLattice e (endpointInputs v.1.operation ε)) =
        g.cutLattice e (endpointInputs T.1.operation ε) := by
    intro ε
    have hle : fullNode f.isHecke (inputsAt ha (endpointInputs ρ ε)) ∅ ≤
        (fullNode hTh (endpointInputs T.1.operation ε) ∅).lift τ.operation := by
      cases ε
      · exact (inputsAt_start ha).symm ▸ (cut_le_lift hτb hτl.2 f.isHecke hTh).1
      · exact (inputsAt_end ha).symm ▸ (cut_le_lift hτb hτl.2 f.isHecke hTh).2
    exact ((pushLattice_comp (AlgHom.comp_id f.map.hom) (g' := τ.map.hom) rfl
      (AlgHom.comp_id g.map.hom) rfl _).symm.trans
        (congrArg (pushLattice (outputBase hρ v).affine rfl) (hend ε))).trans
          (f.pushLattice_cutLattice e hc τ hτl.2 hTh _ _ hle)
  have hlabel : ∀ i, (outputFrame hρ v).label (labelMap (eqToHom (hv.trans hT.symm)) i) =
      g.label i := fun i => by
    obtain ⟨j, rfl⟩ := (bijective_labelsAt hT).2 i
    rw [(identityMap_facts (o := eqToHom (hv.trans hT.symm)) hv hT rfl).2.2.1 j]
    exact ((congrArg f.label (hτj j)).trans (hlab j)).symm
  have hsel : ∀ V : InputSet (outputPart ρ), ∃ ε, inputsAt hv V = endpointInputs v.1.operation ε ∧
      inputsAt hT V = endpointInputs T.1.operation ε := fun V => by
    rcases inputSet_outputPart_eq V with rfl | rfl
    · exact ⟨false, inputsAt_start hv, inputsAt_start hT⟩
    · exact ⟨true, inputsAt_end hv, inputsAt_end hT⟩
  obtain ⟨F, hFo, -, hF⟩ := (outputFrame hρ v).exists_push_eq_of_cuts hc htop g
    (eqToHom (hv.trans hT.symm)) g.map (Category.id_comp _) hlabel htopN fun U' =>
      ⟨inputsAt hv (hN U').choose, (hN U').choose_spec.2,
        ((congrArg (fun U => pushLattice (outputBase hρ v).affine _
            ((outputFrame hρ v).cutLattice e U))
          (hsel _).choose_spec.1).trans (hends _)).trans (congrArg (g.cutLattice e)
            ((hsel _).choose_spec.2.symm.trans (hN U').choose_spec.1))⟩
  let γ : v ⟶ T := ⟨F, IsHomLift.of_fac' _ _ _ v.2 T.2 (hFo.trans (by simp))⟩
  let y : (OutputSlice hC hC' v).obj := ⟨a, γ⟩
  exact ⟨γ, (existsUnique_sliceFrame (hC := hC) (hC' := hC') hρ y).unique
    (sliceFrame_push_sliceImageHom (hC := hC) (hC' := hC') hρ y) (hF _).symm⟩

include htop in
/-- **Every family of lattices is that of a point of the slice.** -/
theorem exists_slice_cutFamily_eq {A : CommAlgCat.{u} k} (L : (sliceConditions hρ v e).Family A) :
    ∃ (y : (OutputSlice hC hC' v).obj) (h : y.1.1.algebra = A),
      (cutFamily hρ e hc y).push hc (eqToHom h).hom = L := by
  classical
  let φ : v.1.algebra ⟶ A := CommAlgCat.ofHom L.map
  let σ : Label ρ → ULift.{u} (Label v.1.operation) := fun j =>
    ⟨labelsAt (ρ := outputPart ρ) v.2 j⟩
  have hσ : Function.Surjective σ := fun i => by
    obtain ⟨j, hj⟩ := (bijective_labelsAt (ρ := outputPart ρ) v.2).2 i.down
    exact ⟨j, congrArg ULift.up hj⟩
  have hcut : IsCutFamily (b := outputBase hρ v) (φ := φ) (fun U => L.lattice ⟨U⟩) σ hρ e :=
    ⟨fun U => L.satisfies.1 ⟨U⟩, fun U U' => L.satisfies.2 ⟨Sum.inl (U, U')⟩⟩
  have hx := isClusterDisjoint_outputLabel v φ
  let x : Label ρ → (testScheme A ⟶ X) := fun j => testHom φ ≫ (outputBase hρ v).tuple (σ j)
  have hy : ∀ j, x j = testHom φ ≫ (outputBase hρ v).tuple (σ j) := fun _ => rfl
  obtain ⟨T, hres, t, hT⟩ := exists_frame_cutLattice_eq (b := outputBase hρ v) (y := x) (φ := φ)
    (σ := σ) hρ hx hσ hy hc htop hcut
  let a : ChainFibre k H X ρ := ⟨T.toChain hx hres, rfl⟩
  let f : Frame (outputBase hρ v) a.1 := ⟨hρ, φ, σ, hσ, hy, t⟩
  have hend : ∀ ε, pushLattice (outputBase hρ v).affine (g := L.map)
      (f := AlgHom.id k (outputBase hρ v).disc.algebra) (f' := L.map) (AlgHom.comp_id _)
      ((outputFrame hρ v).cutLattice e (endpointInputs v.1.operation ε)) =
        L.lattice ⟨endpointInputs ρ ε⟩ :=
    Frame.pushLattice_eq_of_satisfies_cutConditions (φ := L.map) (M := L.lattice)
      (L := fun ε => (outputFrame hρ v).cutLattice e (endpointInputs v.1.operation ε)) hρ σ
      L.satisfies
  have hinputs : ∀ U, inputsAt (σ := a.1.operation) a.2 U = U := fun _ => rfl
  have hend' : ∀ ε, pushLattice (outputBase hρ v).affine (g := f.map.hom)
      (f := AlgHom.id k (outputBase hρ v).disc.algebra) (f' := f.map.hom) (AlgHom.comp_id _)
      ((outputFrame hρ v).cutLattice e (endpointInputs v.1.operation ε)) =
        f.cutLattice e (inputsAt (σ := a.1.operation) a.2 (endpointInputs ρ ε)) := fun ε =>
    (hend ε).trans ((hT _).symm.trans (congrArg (f.cutLattice e) (hinputs _).symm))
  obtain ⟨γ, hγ⟩ := exists_slice_of_frame (hC := hC) (hC' := hC') hρ v hc htop a f (fun _ => rfl)
    hend'
  exact ⟨⟨a, γ⟩, rfl, Frame.toFamily_push_id (sliceConditions hρ v e) hc hγ _ _ L rfl
    fun U => heq_of_eq (hT U.down)⟩

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)

omit [Algebra.FiniteType k H] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The parameters of the family of a point are those of the point. -/
theorem familiesPoints_cutFamily (y : (OutputSlice hC hC' v).obj) :
    (coyonedaIsoSchemePoints v.1.algebra).inv.app _
        (((sliceConditions hρ v e).familiesPoints hc).app y.1.1.algebra
          (ULift.up (cutFamily hρ e hc y))).down =
      ClassicalPrestack.valueAt
        (sliceParams (chainBase k H X) hC hC' (toOutputPart ρ) v) y :=
  ((coyonedaIsoSchemePoints v.1.algebra).hom_inv_id_app_apply y.1.1.algebra _).trans
    ((CommAlgCat.hom_ext (cutFamily_map hρ e hc y)).trans
      (valueAt_sliceParams (chainBase k H X) hC hC' (toOutputPart ρ) v y).symm)

include hρ hH in
/-- **Slices at Hecke outputs are universally left adjointable over the points of the algebra.** -/
theorem isUniversallyLeftAdjointable_deRhamMap_sliceParams_of_isHecke
    (hv : Algebra.FiniteType k v.1.algebra) (hv' : IsReduced v.1.algebra) :
    Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap
      (sliceParams (chainBase k H X) hC hC' (toOutputPart ρ) v)) := by
  classical
  obtain ⟨K⟩ := hH.nonempty_matrixModel
  let D := sliceConditions hρ v K.c
  have : Finite D.Cond := inferInstanceAs (Finite (ULift _))
  have := Fintype.ofFinite (ULift.{u} (InputSet ρ))
  exact isUniversallyLeftAdjointable_deRhamMap_of_classified (R := v.1.algebra)
    (F := D.families K.isComatrix ⋙ CategoryTheory.uliftFunctor.{u + 1})
    (p := D.familiesPoints K.isComatrix) (W := OutputSlice hC hC' v)
    (c := fun y => ULift.up (cutFamily hρ K.c K.isComatrix y))
    (sliceParams (chainBase k H X) hC hC' (toOutputPart ρ) v) hv hv'
    (D.isIndProjectiveOnAlgebras_familiesPoints K.isComatrix K.adjoin_eq_top K.isIntegral)
    (fun φ => congrArg ULift.up (cutFamily_push hρ K.c K.isComatrix φ))
    (familiesPoints_cutFamily hρ v K.isComatrix)
    (fun he _ h => existsUnique_sliceHom_of_cutFamily hρ K.c K.isComatrix K.adjoin_eq_top he
      (congrArg ULift.down h))
    fun A _ L => (exists_slice_cutFamily_eq hρ v K.isComatrix K.adjoin_eq_top L.down).imp
      fun _ ⟨h, hL⟩ => ⟨h, congrArg ULift.up hL⟩

include hρ hH in
/-- **Their reduced points descend to reduced algebras of finite type.** -/
theorem exists_descended_slice_of_isHecke (hv : Algebra.FiniteType k v.1.algebra)
    (hv' : IsReduced v.1.algebra) (x : (OutputSlice hC hC' v).obj)
    (hx : IsReduced x.1.1.algebra) :
    ∃ y : (OutputSlice hC hC' v).obj, Nonempty (y ⟶ x) ∧ Algebra.FiniteType k y.1.1.algebra ∧
      IsReduced y.1.1.algebra := by
  classical
  obtain ⟨K⟩ := hH.nonempty_matrixModel
  let D := sliceConditions hρ v K.c
  have : Finite D.Cond := inferInstanceAs (Finite (ULift _))
  have := Fintype.ofFinite (ULift.{u} (InputSet ρ))
  exact exists_descended_of_classified (R := v.1.algebra)
    (F := D.families K.isComatrix ⋙ CategoryTheory.uliftFunctor.{u + 1})
    (p := D.familiesPoints K.isComatrix) (W := OutputSlice hC hC' v)
    (c := fun y => ULift.up (cutFamily hρ K.c K.isComatrix y))
    hv hv'
    (D.isIndProjectiveOnAlgebras_familiesPoints K.isComatrix K.adjoin_eq_top K.isIntegral)
    (fun φ => congrArg ULift.up (cutFamily_push hρ K.c K.isComatrix φ))
    (fun he _ h => existsUnique_sliceHom_of_cutFamily hρ K.c K.isComatrix K.adjoin_eq_top he
      (congrArg ULift.down h))
    (fun A _ L => (exists_slice_cutFamily_eq hρ v K.isComatrix K.adjoin_eq_top L.down).imp
      fun _ ⟨h, hL⟩ => ⟨h, congrArg ULift.up hL⟩) x hx

include hH in
/-- **Transports of chains with roots to the parts at outputs are universally left
adjointable.** -/
theorem isUniversallyLeftAdjointable_toOutputPart
    (hpush : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
      {D : RootSet A.operation} {E : RootSet B.operation}
      (h : RootSet.IsComap f.operation D E),
      ∃ p : A.RunDet D →ₛₗ[f.map.hom.toRingHom] B.RunDet E,
        Submodule.span B.algebra (Set.range p) = ⊤ ∧
          ∀ x y, ChainPoint.IsRunPushed f h x y ↔ y = p x)
    (hmul : ∀ (A : ChainPoint.{u, u + 1} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet A.operation}
      (h : RootSet.IsSplit D₁ D₂ D₃),
      ∃ m : A.RunDet D₁ ⊗[A.algebra] A.RunDet D₂ →ₗ[A.algebra] A.RunDet D₃,
        Function.Bijective m ∧ ∀ x₁ x₂ x₃, A.IsRunComposite h x₁ x₂ x₃ ↔ x₃ = m (x₁ ⊗ₜ x₂))
    (hcomp : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
      {D₁ D₂ D₃ : RootSet A.operation} {E₁ E₂ E₃ : RootSet B.operation}
      (h₁ : RootSet.IsComap f.operation D₁ E₁) (h₂ : RootSet.IsComap f.operation D₂ E₂)
      (h₃ : RootSet.IsComap f.operation D₃ E₃) (h : RootSet.IsSplit D₁ D₂ D₃)
      (h' : RootSet.IsSplit E₁ E₂ E₃) {x₁ x₂ x₃ y₁ y₂ y₃},
      ChainPoint.IsRunPushed f h₁ x₁ y₁ → ChainPoint.IsRunPushed f h₂ x₂ y₂ →
        ChainPoint.IsRunPushed f h₃ x₃ y₃ → A.IsRunComposite h x₁ x₂ x₃ →
          B.IsRunComposite h' y₁ y₂ y₃)
    (hR : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {d : OperationWithAlgebra k}
      (f : (RootedChainPoint.toBase k H X).obj a ⟶ d),
      ∃ (b : RootedChainPoint.{u, u + 1} k H X) (φ : a ⟶ b),
        (RootedChainPoint.toBase k H X).IsHomLift f φ)
    (hR' : ∀ {a b c : RootedChainPoint.{u, u + 1} k H X} (φ : a ⟶ b) (g : a ⟶ c)
      (w : (RootedChainPoint.toBase k H X).obj b ⟶ (RootedChainPoint.toBase k H X).obj c),
      (RootedChainPoint.toBase k H X).map φ ≫ w = (RootedChainPoint.toBase k H X).map g →
        ∃! χ : b ⟶ c, (RootedChainPoint.toBase k H X).map χ = w ∧ φ ≫ χ = g)
    (σ : FactorisationOperation.{u + 1}) :
    Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap
      (operationTransport (RootedChainPoint.toBase k H X) hR hR' (toOutputPart σ))) :=
  isUniversallyLeftAdjointable_toOutputPart_of_heckeSlices hH hpush hmul hcomp hR hR'
    chainBase_exists_lift chainBase_existsUnique_factor
    (fun _ hτ w hw hw' =>
      ⟨isUniversallyLeftAdjointable_deRhamMap_sliceParams_of_isHecke hτ w hH hw hw',
        fun x hx => exists_descended_slice_of_isHecke (hC := chainBase_exists_lift)
          (hC' := chainBase_existsUnique_factor) hτ w hH hw hw' x hx⟩) σ

end LanglandsTheory.Hecke
