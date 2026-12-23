/-
The operations on nets, defects and sectors respect the factors of tensor products.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.FunctorSpecs
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.Transformations
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalTensor
import Canon.FieldTheoryResults.ConformalNets.ThreeCategory.TensorOperations
import Canon.FieldTheoryResults.Dicategory

/-!
# The operations of nets and tensor products

A functor on pairs that is split over tensor products compares the pair of two tensor products with
the tensor product of the values by its splitting. So the symmetric monoidal structures of the
operations on nets, defects and sectors compare tensor products factor by factor.

## Main results

* `FieldTheoryResults.StrictPullback.Splitting.heq_map_comp_δ`: the comparison of a split functor.
* `FurtherNotions.ConformalNets.hasTensorOperations`: the operations respect the factors.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal (μ)
open Functor.OplaxMonoidal (δ)

noncomputable section

namespace FieldTheoryResults.StrictPullback

universe u v

variable {A B C D : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} D]

variable [MonoidalCategory A] [SymmetricCategory A] [MonoidalCategory B] [SymmetricCategory B]
  [MonoidalCategory C] [SymmetricCategory C] [MonoidalCategory D] [SymmetricCategory D]
  {F : A ⥤ B} {G : C ⥤ B} [F.Braided] [G.Braided] [IsStrictlyMonoidal F] [IsStrictlyMonoidal G]
  [IsIsofibration G]

/-- The first projection compares tensor products through pairs of tensor products. -/
theorem δ_fst (x y : StrictPullback F G) : δ (π₁ F G) x y = (tensorIso x y).hom.fst := by
  refine (cancel_epi (μ (π₁ F G) x y)).1 ((Functor.Monoidal.μ_δ _ _ _).trans ?_)
  exact (congrArg StrictPullback.Hom.fst (tensorIso x y).inv_hom_id).symm.trans
    (congrArg (· ≫ (tensorIso x y).hom.fst) (μ_fst x y)).symm

/-- So does the second. -/
theorem δ_snd (x y : StrictPullback F G) : δ (π₂ F G) x y = (tensorIso x y).hom.snd := by
  refine (cancel_epi (μ (π₂ F G) x y)).1 ((Functor.Monoidal.μ_δ _ _ _).trans ?_)
  exact (congrArg StrictPullback.Hom.snd (tensorIso x y).inv_hom_id).symm.trans
    (congrArg (· ≫ (tensorIso x y).hom.snd) (μ_snd x y)).symm

/-- **A split functor compares the pair of two tensor products by its splitting.** -/
theorem Splitting.heq_map_comp_δ {H : StrictPullback F G ⥤ D} (S : Splitting H)
    {x y z : StrictPullback F G} (κ : z ⟶ x ⊗ y)
    (h₁ : IsEqToHom ((π₁ F G).map κ ≫ δ (π₁ F G) x y))
    (h₂ : IsEqToHom ((π₂ F G).map κ ≫ δ (π₂ F G) x y)) :
    letI := S.braided
    HEq (H.map κ ≫ δ H x y) (S.split x y).hom := by
  let := S.braided
  rw [δ_fst] at h₁
  rw [δ_snd] at h₂
  obtain ⟨e, h⟩ := isEqToHom_of_components (m := κ ≫ (tensorIso x y).hom) h₁ h₂
  have hd : δ H x y = H.map (tensorIso x y).hom ≫ (S.split x y).hom := rfl
  subst e
  rw [hd, ← Category.assoc, ← H.map_comp, h, eqToHom_refl, H.map_id, Category.id_comp]

end FieldTheoryResults.StrictPullback

open ConformalNet VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor FieldTheoryResults FieldTheoryResults.ConformalNets
open FieldTheoryResults.ConcreteTwoCategory (pullback)
open Operations (Twisting)

namespace FurtherNotions.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe
  FiniteNet.monoidalCategory FiniteNet.symmetricCategory DefectObj.monoidalCategory
  DefectObj.symmetricCategory SectorObj.monoidalCategory SectorObj.symmetricCategory
  DefectObj.srcBraided DefectObj.tgtBraided SectorObj.upperBraided SectorObj.lowerBraided

/-- The inverse of a map that keeps both factors of a tensor product keeps them. -/
theorem isTensorMap_inverse {M N R R' : VonNeumannAlgCat.{0}}
    {ι : NormalStarAlgHom R.alg (spatialTensor M.alg N.alg)}
    {ι' : NormalStarAlgHom R'.alg (spatialTensor M.alg N.alg)} {Φ : NormalStarAlgHom R.alg R'.alg}
    {Ψ : NormalStarAlgHom R'.alg R.alg}
    (h : IsTensorMap ι ι' (NormalStarAlgHom.id _) (NormalStarAlgHom.id _) Φ)
    (hΨ : ∀ z, Ψ (Φ z) = z) :
    IsTensorMap ι' ι (NormalStarAlgHom.id _) (NormalStarAlgHom.id _) Ψ where
  left z x hz := by
    obtain ⟨w, hw⟩ := h.source.2 (leftFactor _ x)
    have e : Φ w = z := h.target.1 ((h.left w x hw).trans hz.symm)
    exact (congrArg ι ((congrArg Ψ e).symm.trans (hΨ w))).trans hw
  right z y hz := by
    obtain ⟨w, hw⟩ := h.source.2 (rightFactor _ y)
    have e : Φ w = z := h.target.1 ((h.right w y hw).trans hz.symm)
    exact (congrArg ι ((congrArg Ψ e).symm.trans (hΨ w))).trans hw
  source := h.target
  target := h.source

/-- The inverse of an isomorphism of sectors undoes its operator. -/
theorem inv_toCLM {H K : SectorObj} (k : H ⟶ K) [IsIso k] {v : H.sector.sector.space}
    {w : K.sector.sector.space} (h : SectorHom.toCLM k v = w) :
    SectorHom.toCLM (inv k) w = v :=
  (congrArg (SectorHom.toCLM (inv k)) h.symm).trans
    (congrArg (fun q : SectorHom H H => q.toCLM v) (IsIso.hom_inv_id k))

section Operations

variable (O : Operations) (M : O.MiddleSplitting)

/-- The vacuum sector of a tensor product is read as the tensor product of the vacuum sectors. -/
theorem isVacuumTensor_vacuumTensorSpace (X Y : DefectObj) :
    IsVacuumTensor spatialTensor O X Y (O.vacuumTensorSpace X Y) :=
  ⟨O.tensorStandardIso X Y, O.isTensorStandard_tensorStandardIso X Y, fun a b =>
    (O.vacuumTensorSpace X Y).symm.injective
      ((LinearIsometryEquiv.symm_apply_apply _ _).trans
        ((O.vacuumComparison_apply a b).symm.trans (O.vacuumTensorSpace_symm X Y _).symm))⟩

/-- The comparison of vacuum sectors is this reading. -/
theorem space_inv_vacuumComparison (X Y : DefectObj) [IsIso (O.vacuumComparison X Y)]
    (v : (O.vacuumFunctor.obj (DefectObj.tensor X Y)).sector.sector.space) :
    SectorObj.space (O.vacuumFunctor.obj X) (O.vacuumFunctor.obj Y)
        (SectorHom.toCLM (inv (O.vacuumComparison X Y)) v) = O.vacuumTensorSpace X Y v := by
  obtain ⟨t, rfl⟩ := (O.vacuumTensorSpace X Y).symm.surjective v
  exact (congrArg (SectorObj.space (O.vacuumFunctor.obj X) (O.vacuumFunctor.obj Y))
    (inv_toCLM (O.vacuumComparison X Y) (O.vacuumTensorSpace_symm X Y t).symm)).trans
    ((LinearIsometryEquiv.apply_symm_apply _ t).trans
      (LinearIsometryEquiv.apply_symm_apply _ t).symm)

variable {O} in
/-- Read on vacuum sectors, identity sectors of a tensor product map to tensor products. -/
theorem space_inv_comparison {T : O.Twisting} [T.pairFunctor.Braided]
    (hT : T.IsTensorCompatible) (X Y : DefectObj) [IsIso (Twisting.comparison hT X Y)]
    (a : (O.vacuum X.defect).sector.space) (b : (O.vacuum Y.defect).sector.space) :
    SectorObj.space (T.functor.obj X) (T.functor.obj Y)
        (SectorHom.toCLM (inv (Twisting.comparison hT X Y))
          ((O.vacuumIso (DefectObj.tensor X Y).defect).symm.trans
            (T.twist (DefectObj.tensor X Y).defect)
            ((O.vacuumTensorSpace X Y).symm (tensorVector a b)))) =
      tensorVector ((O.vacuumIso X.defect).symm.trans (T.twist X.defect) a)
        ((O.vacuumIso Y.defect).symm.trans (T.twist Y.defect) b) := by
  obtain ⟨a, rfl⟩ := (O.vacuumIso X.defect).surjective a
  obtain ⟨b, rfl⟩ := (O.vacuumIso Y.defect).surjective b
  let S := SectorObj.space (T.functor.obj X) (T.functor.obj Y)
  have h : (O.vacuumIso (DefectObj.tensor X Y).defect).symm ((O.vacuumTensorSpace X Y).symm
      (tensorVector (O.vacuumIso X.defect a) (O.vacuumIso Y.defect b))) =
        (O.tensorStandardIso X Y).symm (tensorVector a b) :=
    (congrArg (O.vacuumIso (DefectObj.tensor X Y).defect).symm
      ((O.vacuumTensorSpace_symm X Y _).trans (O.vacuumComparison_apply a b))).trans
      (LinearIsometryEquiv.symm_apply_apply _ _)
  refine ((congrArg S (inv_toCLM (Twisting.comparison hT X Y)
    (((Twisting.isTwistHom_comparison hT X Y).2.2 (isCanonicalUnitary_id _) _).trans
      (congrArg (T.twist (DefectObj.tensor X Y).defect) h.symm)))).trans
    ((congrArg S (Operations.tensorTwist_apply (H := T.functor.obj X) (K := T.functor.obj Y)
      (T.twist X.defect) (T.twist Y.defect) a b)).trans
      (LinearIsometryEquiv.apply_symm_apply _ _))).trans ?_
  exact (congrArg₂ (fun s t => tensorVector (T.twist X.defect s) (T.twist Y.defect t))
    ((O.vacuumIso X.defect).symm_apply_apply a) ((O.vacuumIso Y.defect).symm_apply_apply b)).symm

/-- Composition compares tensor products by its splitting. -/
theorem heq_comparison_compHom {x y z : DefectPairs}
    {κ : z ⟶ tensor (pullback netCells.t₀ netCells.s₀) x y}
    (hκ : IsTensorPair netCells.t₀ netCells.s₀ κ) :
    HEq (comparison O.compHom κ) (O.splitTensor x.eq y.eq) :=
  O.compSplitting.heq_map_comp_δ κ hκ.1 hκ.2

/-- So does vertical composition. -/
theorem heq_comparison_vertHom (b : O.VerticalBraiding) {x y z : SectorPairs}
    {κ : z ⟶ tensor (pullback netCells.t₁ netCells.s₁) x y}
    (hκ : IsTensorPair netCells.t₁ netCells.s₁ κ) :
    HEq (comparison (O.vertHom b) κ) (O.splitVert x.eq y.eq) := by
  rw [← b.split_hom]
  exact b.splitting.heq_map_comp_δ κ hκ.1 hκ.2

/-- So does the right whisker. -/
theorem heq_comparison_whiskerRightHom {x y z : RightWhiskerPairs}
    {κ : z ⟶ tensor (pullback (netCells.t₁ ≫ netCells.t₀) netCells.s₀) x y}
    (hκ : IsTensorPair (netCells.t₁ ≫ netCells.t₀) netCells.s₀ κ) :
    HEq (comparison (O.whiskerRightHom M) κ) (O.splitWhiskerRight M x.eq y.eq) :=
  (O.whiskerRightSplitting M).heq_map_comp_δ κ hκ.1 hκ.2

/-- So does the left whisker. -/
theorem heq_comparison_whiskerLeftHom
    {_ : IsIsofibration (netCells.s₁ ≫ netCells.s₀).toFunctor} {x y z : LeftWhiskerPairs}
    {κ : z ⟶ tensor (pullback netCells.t₀ (netCells.s₁ ≫ netCells.s₀)) x y}
    (hκ : IsTensorPair netCells.t₀ (netCells.s₁ ≫ netCells.s₀) κ) :
    HEq (comparison (O.whiskerLeftHom M) κ) (O.splitWhiskerLeft M x.eq y.eq) :=
  (O.whiskerLeftSplitting M).heq_map_comp_δ κ hκ.1 hκ.2

variable {A B N A' B' N' : FiniteNet}

/-- The splitting of a vertical composite, between the sectors themselves. -/
theorem exists_heq_splitVert {D E F : Defect A B} {D' E' F' : Defect A' B'}
    (H : DefectSector D E) (K : DefectSector E F) (H' : DefectSector D' E')
    (K' : DefectSector E' F') :
    ∃ k : O.tensorVertObj H K H' K' ⟶
        SectorObj.tensor ⟨A, B, D, F, O.vertical H K⟩ ⟨A', B', D', F', O.vertical H' K'⟩,
      HEq (O.splitVert (H := ⟨A, B, D, E, H⟩) (K := ⟨A, B, E, F, K⟩)
        (H' := ⟨A', B', D', E', H'⟩) (K' := ⟨A', B', E', F', K'⟩) rfl rfl) k ∧
        O.IsVerticalSplit H K H' K' k.toCLM :=
  ⟨(O.exists_splitVert H K H' K').choose, HEq.rfl,
    (O.exists_splitVert H K H' K').choose_spec.2.2.2⟩

/-- The splitting of a right whisker, between the sectors themselves. -/
theorem exists_heq_splitWhiskerRight {D E : Defect A B} {D' E' : Defect A' B'}
    (H : DefectSector D E) (G : Defect B N) (H' : DefectSector D' E') (G' : Defect B' N') :
    ∃ k : (⟨_, _, _, _, O.whiskerRight
          (SectorObj.tensor ⟨A, B, D, E, H⟩ ⟨A', B', D', E', H'⟩).sector
          (DefectObj.tensor ⟨B, N, G⟩ ⟨B', N', G'⟩).defect⟩ : SectorObj) ⟶
        SectorObj.tensor ⟨_, _, _, _, O.whiskerRight H G⟩ ⟨_, _, _, _, O.whiskerRight H' G'⟩,
      HEq (O.splitWhiskerRight M (H := ⟨A, B, D, E, H⟩) (Y := ⟨B, N, G⟩)
        (H' := ⟨A', B', D', E', H'⟩) (Y' := ⟨B', N', G'⟩) rfl rfl) k ∧
      IsHorizontalInterchange (O.rightFusion H G) (O.rightFusion H' G') (O.rightFusion _ _)
        (M.iso B B') (SectorObj.space _ _) (O.vacuumTensorSpace ⟨B, N, G⟩ ⟨B', N', G'⟩)
        (SectorObj.space _ _) k.toCLM :=
  ⟨O.splitWhiskerRight M (H := ⟨A, B, D, E, H⟩) (Y := ⟨B, N, G⟩)
      (H' := ⟨A', B', D', E', H'⟩) (Y' := ⟨B', N', G'⟩) rfl rfl, HEq.rfl,
    O.isRightWhiskerSplit_splitWhiskerRight M (H := ⟨A, B, D, E, H⟩) (Y := ⟨B, N, G⟩)
      (H' := ⟨A', B', D', E', H'⟩) (Y' := ⟨B', N', G'⟩) rfl rfl⟩

/-- The splitting of a left whisker, between the sectors themselves. -/
theorem exists_heq_splitWhiskerLeft {E F : Defect B N} {E' F' : Defect B' N'} (D : Defect A B)
    (H : DefectSector E F) (D' : Defect A' B') (H' : DefectSector E' F') :
    ∃ k : (⟨_, _, _, _, O.whiskerLeft (DefectObj.tensor ⟨A, B, D⟩ ⟨A', B', D'⟩).defect
          (SectorObj.tensor ⟨B, N, E, F, H⟩ ⟨B', N', E', F', H'⟩).sector⟩ : SectorObj) ⟶
        SectorObj.tensor ⟨_, _, _, _, O.whiskerLeft D H⟩ ⟨_, _, _, _, O.whiskerLeft D' H'⟩,
      HEq (O.splitWhiskerLeft M (Y := ⟨A, B, D⟩) (H := ⟨B, N, E, F, H⟩)
        (Y' := ⟨A', B', D'⟩) (H' := ⟨B', N', E', F', H'⟩) rfl rfl) k ∧
      IsHorizontalInterchange (O.leftFusion D H) (O.leftFusion D' H') (O.leftFusion _ _)
        (M.iso B B') (O.vacuumTensorSpace ⟨A, B, D⟩ ⟨A', B', D'⟩) (SectorObj.space _ _)
        (SectorObj.space _ _) k.toCLM :=
  ⟨O.splitWhiskerLeft M (Y := ⟨A, B, D⟩) (H := ⟨B, N, E, F, H⟩)
      (Y' := ⟨A', B', D'⟩) (H' := ⟨B', N', E', F', H'⟩) rfl rfl, HEq.rfl,
    O.isLeftWhiskerSplit_splitWhiskerLeft M (Y := ⟨A, B, D⟩) (H := ⟨B, N, E, F, H⟩)
      (Y' := ⟨A', B', D'⟩) (H' := ⟨B', N', E', F', H'⟩) rfl rfl⟩

end Operations

/-- **The operations respect the factors of tensor products**, for splittings of middle standard
forms that respect the cones. -/
theorem hasTensorOperations_operations (C : Choices) {M : C.op.MiddleSplitting}
    (hM : ∀ B B' : FiniteNet, IsTensorStandard ((B.tensorProduct B').iso gluingInterval)
      (M.iso B B')) (b : C.op.VerticalBraiding) :
    HasTensorOperations spatialTensor C.op (C.operations M b) where
  id₁ A B a b ha hb := by
    obtain rfl := (eq_of_heq ha).symm
    obtain rfl := (eq_of_heq hb).symm
    exact ⟨(inv (identityComparison A B) :),
      heq_of_eq ((congrArg (· ≫ inv (identityComparison A B)) (identityFunctor.map_id _)).trans
        (Category.id_comp _)), fun I =>
      isTensorMap_inverse (isTensorMap_identityComparison A B I) fun z =>
        congrArg (fun q : DefectHom _ _ => q.iso.hom I z)
          (IsIso.hom_inv_id (identityComparison A B))⟩
  hcomp {A B N A' B' N'} D E D' E' x y z κ h₁ h₂ h₁' h₂' hκ := by
    obtain ⟨_, _, _⟩ := x
    obtain ⟨_, _, _⟩ := y
    obtain rfl := eq_of_heq h₁
    obtain rfl := eq_of_heq h₂
    obtain rfl := eq_of_heq h₁'
    obtain rfl := eq_of_heq h₂'
    exact ⟨(C.op.splitTensor (X := ⟨A, B, D⟩) (Y := ⟨B, N, E⟩) (X' := ⟨A', B', D'⟩)
        (Y' := ⟨B', N', E'⟩) rfl rfl :), heq_comparison_compHom C.op hκ,
      C.op.isTensorMap_splitTensor (X := ⟨A, B, D⟩) (Y := ⟨B, N, E⟩) (X' := ⟨A', B', D'⟩)
        (Y' := ⟨B', N', E'⟩) rfl rfl⟩
  id₂ X Y x y hx hy := by
    obtain rfl := (eq_of_heq hx).symm
    obtain rfl := (eq_of_heq hy).symm
    have := C.op.isIso_vacuumComparison X Y
    exact ⟨(inv (C.op.vacuumComparison X Y) :), C.op.vacuumTensorSpace X Y,
      heq_of_eq ((congrArg (· ≫ inv (C.op.vacuumComparison X Y))
        (C.op.vacuumFunctor.map_id _)).trans (Category.id_comp _)),
      isVacuumTensor_vacuumTensorSpace C.op X Y, space_inv_vacuumComparison C.op X Y⟩
  vcomp {A B A' B' D E F D' E' F'} H K H' K' x y z κ h₁ h₂ h₁' h₂' hκ := by
    obtain ⟨_, _, _⟩ := x
    obtain ⟨_, _, _⟩ := y
    obtain rfl := eq_of_heq h₁
    obtain rfl := eq_of_heq h₂
    obtain rfl := eq_of_heq h₁'
    obtain rfl := eq_of_heq h₂'
    obtain ⟨k, hk, hv⟩ := exists_heq_splitVert C.op H K H' K'
    exact ⟨k, C.op.tensorStandardIso ⟨A, B, E⟩ ⟨A', B', E'⟩,
      (heq_comparison_vertHom C.op b hκ).trans hk,
      C.op.isTensorStandard_tensorStandardIso ⟨A, B, E⟩ ⟨A', B', E'⟩, hv⟩
  whiskerR {A B N A' B' N' D E D' E'} H G H' G' x y z κ h₁ h₂ h₁' h₂' hκ := by
    obtain ⟨_, _, _⟩ := x
    obtain ⟨_, _, _⟩ := y
    obtain rfl := eq_of_heq h₁
    obtain rfl := eq_of_heq h₂
    obtain rfl := eq_of_heq h₁'
    obtain rfl := eq_of_heq h₂'
    obtain ⟨k, hk, hv⟩ := exists_heq_splitWhiskerRight C.op M H G H' G'
    exact ⟨k, M.iso B B', C.op.vacuumTensorSpace ⟨B, N, G⟩ ⟨B', N', G'⟩,
      (heq_comparison_whiskerRightHom C.op M hκ).trans hk, hM B B',
      isVacuumTensor_vacuumTensorSpace C.op ⟨B, N, G⟩ ⟨B', N', G'⟩, hv⟩
  whiskerL {A B N A' B' N' E F E' F'} D H D' H' x y z κ h₁ h₂ h₁' h₂' hκ := by
    obtain ⟨_, _, _⟩ := x
    obtain ⟨_, _, _⟩ := y
    obtain rfl := eq_of_heq h₁
    obtain rfl := eq_of_heq h₂
    obtain rfl := eq_of_heq h₁'
    obtain rfl := eq_of_heq h₂'
    obtain ⟨k, hk, hv⟩ := exists_heq_splitWhiskerLeft C.op M D H D' H'
    exact ⟨k, M.iso B B', C.op.vacuumTensorSpace ⟨A, B, D⟩ ⟨A', B', D'⟩,
      (heq_comparison_whiskerLeftHom C.op M hκ).trans hk, hM B B',
      isVacuumTensor_vacuumTensorSpace C.op ⟨A, B, D⟩ ⟨A', B', D'⟩, hv⟩
  identities := by
    let : (C.op.leftTwisting C.isLeftTwist).pairFunctor.Braided := C.op.leftPairBraided
    let : (C.op.rightTwisting C.isRightTwist).pairFunctor.Braided := C.op.rightPairBraided
    have hl := C.op.leftUnit_isTensorCompatible C.isLeftTwist
    have hr := C.op.rightUnit_isTensorCompatible C.isRightTwist
    refine ⟨C.gap.left, fun _ _ D => C.leftVacuumTwist D, fun _ _ D => C.rightVacuumTwist D, _, _,
      ⟨C.op.isLeftUnitFunctor C.gap.isLeftCollapse C.isLeftTwist,
        (congrArg (IsRightUnitFunctor C.op · _ _) C.gap.reflection_left).mpr
          (C.op.isRightUnitFunctor C.gap.isRightCollapse C.isRightTwist), HEq.rfl, HEq.rfl⟩,
      fun X Y x y hx hy => ?_⟩
    obtain rfl := (eq_of_heq hx).symm
    obtain rfl := (eq_of_heq hy).symm
    have := (Twisting.isTwistHom_comparison hl X Y).isIso
    have := (Twisting.isTwistHom_comparison hr X Y).isIso
    exact ⟨(inv (Twisting.comparison hl X Y) :), (inv (Twisting.comparison hr X Y) :),
      C.op.vacuumTensorSpace X Y,
      heq_of_eq ((congrArg (· ≫ inv (Twisting.comparison hl X Y))
        ((C.op.leftTwisting C.isLeftTwist).functor.map_id _)).trans (Category.id_comp _)),
      heq_of_eq ((congrArg (· ≫ inv (Twisting.comparison hr X Y))
        ((C.op.rightTwisting C.isRightTwist).functor.map_id _)).trans (Category.id_comp _)),
      isVacuumTensor_vacuumTensorSpace C.op X Y,
      fun a b => ⟨space_inv_comparison hl X Y a b, space_inv_comparison hr X Y a b⟩⟩

/-- **The chosen operations respect the factors of tensor products.** -/
theorem hasTensorOperations (C : LawfulChoices)
    (hC : ∀ B B' : FiniteNet, IsTensorStandard ((B.tensorProduct B').iso gluingInterval)
      (C.middleSplitting.iso B B')) :
    HasTensorOperations spatialTensor C.op C.transformations.toOperations :=
  hasTensorOperations_operations C.toChoices hC C.op.verticalBraiding

end FurtherNotions.ConformalNets

end
