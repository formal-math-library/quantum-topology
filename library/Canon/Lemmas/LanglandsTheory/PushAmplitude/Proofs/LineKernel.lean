import Canon.Bridge.Proofs.DerivedGeometry.IndProper.LineToDeRham
import Canon.Lemmas.DerivedGeometry.IndProper.StrictSquares
import Canon.Lemmas.InfinityCat.DiscreteTargetEquivalence
import Canon.Lemmas.LanglandsTheory.PushAmplitude.KoszulKernel
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.LineSquare
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.ScalarAction

/-!
# The kernel of the commutator on the push of the structure sheaf of a line

Let `q` be the line over its de Rham prestack, `M` a sheaf with unit value on the line, `η` a
universal arrow from `M` to the pullback of `L₀` and `ℓ` the endomorphism of `L₀` under the
coordinate.  On the pairs of points with the same image the difference `f` of the coordinates is
nilpotent and generates polynomially over either factor, so base change of `q` along itself
carries `f` to `D = q^* ℓ - τ` on `N = q^* L₀`: the fibre of `D` is `M`, and one minus the shift
of `D` is invertible.

## Main results

* `LanglandsTheory.exists_locusFibre`: the fibre of `f` on the locus where `f` is nilpotent.
* `LanglandsTheory.exists_lineKernel`: the triangle and the invertibility.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial SSet InfinityCat MonoidalCategory
  CartesianMonoidalCategory CommDGAlgCat Pretriangulated
open CategoryTheory.Triangulated CategoryTheory.Triangulated.CompactLocalizing InfinityFoundations
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] [CharZero k]

/-- Sheaves with unit value at a strongly initial dg point are isomorphic. -/
theorem nonempty_iso_of_hasUnitValue {Z : Prestack k}
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {a : (dgPoints Z : SSet.{u + 1}) _⦋0⦌}
    {ha : (dgPoints.algebra Z).app _ a = algebraVertex R} (hai : IsStronglyInitial a)
    {U U' : qcohHo.obj (op Z)} (hU : HasUnitValue ha U) (hU' : HasUnitValue ha U') :
    Nonempty (U ≅ U') := by
  have := isEquivalence_valueFunctor ha hai
  obtain ⟨ε⟩ := hU
  obtain ⟨ε'⟩ := hU'
  exact ⟨(valueFunctor ha).preimageIso (ε ≪≫ ε'.symm)⟩

/-- Universality along an equality of functors. -/
theorem isUniversalArrowTo_of_eq {A B : Type*} [Category* A] [Category* B] {G G' : B ⥤ A}
    (h : G = G') {M : A} {N : B} {η : M ⟶ G.obj N} (hη : G.IsUniversalArrowTo η) :
    G'.IsUniversalArrowTo (η ≫ eqToHom (CategoryTheory.Functor.congr_obj h N)) := by
  subst h
  simpa using hη

/-- One minus the shift stays invertible along an isomorphism of endomorphisms. -/
theorem isIso_oneSubShift_of_iso {S : Type*} [Category* S] [Preadditive S] [HasCoproducts.{u} S]
    {X Y : S} (e : X ≅ Y) {s : X ⟶ X} {t : Y ⟶ Y} (h : s ≫ e.hom = e.hom ≫ t)
    [IsIso (oneSubShift.{u} (fun _ => X) fun _ => s)] :
    IsIso (oneSubShift.{u} (fun _ => Y) fun _ => t) := by
  let ε := Sigma.mapIso fun _ : ULift.{u} ℕ => e
  have hε : oneSubShift.{u} (fun _ => X) (fun _ => s) ≫ ε.hom =
      ε.hom ≫ oneSubShift.{u} (fun _ => Y) (fun _ => t) := by
    refine Sigma.hom_ext _ _ fun ⟨n⟩ => ?_
    rw [← Category.assoc, ← Category.assoc]
    erw [ι_oneSubShift (fun _ => X) (fun _ => s) n]
    have hι : ∀ m : ULift.{u} ℕ, Sigma.ι (fun _ => X) m ≫ ε.hom = e.hom ≫ Sigma.ι (fun _ => Y) m :=
      fun m => by simp [ε]
    rw [Preadditive.sub_comp, Category.assoc, hι, hι, reassoc_of% h]
    erw [Category.assoc, ι_oneSubShift (fun _ => Y) (fun _ => t) n]
    rw [Preadditive.comp_sub]
  have : IsIso (ε.hom ≫ oneSubShift.{u} (fun _ => Y) (fun _ => t)) := hε ▸ inferInstance
  exact IsIso.of_isIso_comp_left ε.hom _

/-- An endomorphism under a coordinate acts on the arrow of base change as the action of the
coordinate of the first factor. -/
theorem map_comm_of_square {D E W S : Type*} [Category* D] [Category* E] [Category* W]
    [Category* S] {Q : D ⥤ E} {P₁ P : E ⥤ W} {ι : W ⥤ S} {A₁ A₂ : E ⥤ S} (h₁ : A₁ = P₁ ⋙ ι)
    (h₂ : A₂ = P ⋙ ι) (sq : Q ⋙ A₁ = Q ⋙ A₂) {M : E} {L₀ : D} {η : M ⟶ Q.obj L₀}
    {ℓ : L₀ ⟶ L₀} {t : M ⟶ M} (hℓ : η ≫ Q.map ℓ = t ≫ η) (Θ : ∀ X : W, X ⟶ X)
    (hΘ : ∀ {X Y : W} (g : X ⟶ Y), g ≫ Θ Y = Θ X ≫ g) (ht : P₁.map t = Θ (P₁.obj M))
    (i : P₁.obj M ≅ P.obj M) :
    ((ι.map i.inv ≫ eqToHom (CategoryTheory.Functor.congr_obj h₁ M).symm) ≫
      ((A₁.map η ≫ eqToHom (CategoryTheory.Functor.congr_obj sq L₀)) ≫
        eqToHom (CategoryTheory.Functor.congr_obj h₂ (Q.obj L₀)))) ≫ ι.map (P.map (Q.map ℓ)) =
    ι.map (Θ (P.obj M)) ≫
      ((ι.map i.inv ≫ eqToHom (CategoryTheory.Functor.congr_obj h₁ M).symm) ≫
        ((A₁.map η ≫ eqToHom (CategoryTheory.Functor.congr_obj sq L₀)) ≫
          eqToHom (CategoryTheory.Functor.congr_obj h₂ (Q.obj L₀)))) := by
  subst h₁ h₂
  have es := CategoryTheory.Functor.congr_hom sq ℓ
  have ec := congrArg (fun g => ι.map (P₁.map g)) hℓ
  simp only [Functor.comp_map, Functor.comp_obj, Functor.map_comp] at es ec
  rw [es, ht] at ec
  have ei : ι.map (Θ (P.obj M)) ≫ ι.map i.inv = ι.map i.inv ≫ ι.map (Θ (P₁.obj M)) := by
    rw [← ι.map_comp, ← ι.map_comp, hΘ]
  have ec' := ec =≫ eqToHom (CategoryTheory.Functor.congr_obj sq L₀)
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at ec'
  simp only [Functor.comp_map, Functor.comp_obj, Category.assoc, eqToHom_refl, Category.comp_id]
  rw [reassoc_of% ei, ec']

variable [InnerFibration (moduleFamilyProj k)]
  [SSet.Quasicategory (moduleFamily k)]
  [∀ X : Prestack k, HasShift (qcohHo.obj (op X)) ℤ]
  [∀ X : Prestack k, Preadditive (qcohHo.obj (op X))]
  [∀ X : Prestack k, HasZeroObject (qcohHo.obj (op X))]
  [∀ (X : Prestack k) (n : ℤ), (shiftFunctor (qcohHo.obj (op X)) n).Additive]
  [∀ X : Prestack k, Pretriangulated (qcohHo.obj (op X))]
  [∀ X : Prestack k, CategoryTheory.IsTriangulated (qcohHo.obj (op X))]
  [∀ X : Prestack k, HasCoproducts.{u} (qcohHo.obj (op X))]
  [∀ {X Y : Prestack k} (φ : X ⟶ Y), (sheafPullback φ).CommShift ℤ]
  [∀ {X Y : Prestack k} (φ : X ⟶ Y), (sheafPullback φ).IsTriangulated]
  [∀ {X Y : Prestack k} (φ : X ⟶ Y) (J : Type u),
    PreservesColimitsOfShape (Discrete J) (sheafPullback φ)]

omit [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)] in
/-- **The fibre of a polynomial generator on the locus of a cycle.**  When the ends of the edges
over the Koszul algebra of `f` go to strongly initial dg points, pullback to the locus where `f`
is nilpotent is bijective on the arrows out of the fibre of `f` on a pullback with unit value, and
one minus the shift of `f` is invertible there. -/
theorem exists_locusFibre
    (hψ : ∀ T : Prestack k,
      letI : HasShift (SSet.hoFunctor.obj (QCoh T : SSet.{u + 1})) ℤ :=
        inferInstanceAs (HasShift (qcohHo.obj (op T)) ℤ)
      ∃ ψ : SuspensionIso (QCoh T : SSet.{u + 1})
        (shiftFunctor (SSet.hoFunctor.obj (QCoh T : SSet.{u + 1})) (1 : ℤ)),
        ∀ K : Triangle (qcohHo.obj (op T)),
          K ∈ (distTriang (qcohHo.obj (op T))) ↔ IsCofiberTriangle ψ K)
    {U W : Prestack k} {A T : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {x : (dgPoints U : SSet.{u + 1}) _⦋0⦌} {z : (dgPoints W : SSet.{u + 1}) _⦋0⦌}
    (hx : (dgPoints.algebra U).app _ x = algebraVertex A) (hxi : IsStronglyInitial x)
    (hzT : (dgPoints.algebra W).app _ z = algebraVertex T) (hz : IsStronglyInitial z)
    (p : W ⟶ U) {φ : A.1 ⟶ T.1} {e : SSet.Edge x ((dgPointsMap p).app _ z)}
    (he : (dgPoints.algebra U).app _ e.edge = (algebraEdge φ).edge)
    {M : qcohHo.obj (op U)} (hM : HasUnitValue hx M) (hflat : IsFlatMap φ) {f : zeroCycles T.1}
    (hgen : Function.Bijective (Polynomial.eval₂ (zeroHomologyMap φ).toRingHom
      (CommDGAlgCat.toZeroHomology T.1 f)))
    {S O : Set (W.points _⦋0⦌)} (hS : ∀ a b, SSet.Edge a b → a ∈ S → b ∈ S)
    (hSeq : ∀ (y : (dgPoints W : SSet.{u + 1}) _⦋0⦌) (g : SSet.Edge z y)
      (S' : {R : CommDGAlgCat.{u} k // IsSemifree R}) (χ : T.1 ⟶ S'.1),
        (dgPoints.algebra W).app _ g.edge = (algebraEdge χ).edge →
          (y ∈ dgPointsIn S ↔ ∀ i : Fin 1,
            IsNilpotent (CommDGAlgCat.toZeroHomology S'.1 (zeroCyclesMap χ (![f] i)))))
    (hO : ∀ (y : (dgPoints W : SSet.{u + 1}) _⦋0⦌) (g : SSet.Edge z y)
      (S' : {R : CommDGAlgCat.{u} k // IsSemifree R}) (χ : T.1 ⟶ S'.1),
        (dgPoints.algebra W).app _ g.edge = (algebraEdge χ).edge →
          (y ∈ dgPointsIn O ↔ Ideal.span (Set.range fun i : Fin 1 =>
            CommDGAlgCat.toZeroHomology S'.1 (zeroCyclesMap χ (![f] i))) = ⊤))
    (hslice : ∀ (y : (dgPoints W : SSet.{u + 1}) _⦋0⦌) (g : SSet.Edge z y),
      (dgPoints.algebra W).app _ g.edge =
        (algebraEdge (R := T) (S := koszulSemifree ![f]) (koszulIncl ![f])).edge →
      IsStronglyInitial ((dgPointsMap p).app _ y)) :
    let P := sheafPullback p
    let ι := sheafPullback (subprestackMap _ hS)
    let F₀ : End (P.obj M) := scalarAction hzT hz (CommDGAlgCat.toZeroHomology T.1 f) (P.obj M)
    P.PolynomialAt F₀ ∧
      (∃ (F : qcohHo.obj (op W)) (c : F ⟶ P.obj M) (δ : P.obj M ⟶ F⟦(1 : ℤ)⟧),
        Triangle.mk c F₀ δ ∈ distTriang _ ∧ ∀ Y, Function.Bijective fun ψ : F ⟶ Y => ι.map ψ) ∧
      IsIso (oneSubShift.{u} (fun _ => ι.obj (P.obj M)) fun _ => ι.map (F₀ : P.obj M ⟶ P.obj M)) ∧
      (∀ Y, ∃ T' : qcohHo.obj (op W), (∀ N, Function.Bijective fun ψ : T' ⟶ N => ι.map ψ) ∧
        Nonempty (ι.obj T' ≅ ι.obj Y)) ∧
      (P ⋙ ι).IsRightAdjoint := by
  intro P ι F₀
  have hT := isEquivalence_toAnimated (k := k)
  have := quasicategory_dgAlgebra k
  have hM₁ := isCoCartesianFibration_moduleFamilyProj k
  have hv : SSet.leftFibrations (dgPoints.algebra W) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) (isPullback_dgPoints W) W.2
  let m := subprestackMap _ hS
  -- the slice at the end of the edge over the inclusion into the Koszul algebra
  obtain ⟨L, hL, hff, himgL⟩ := exists_isLeftAdjoint_restriction_koszulLocus hz hzT hS hSeq hO
  obtain ⟨g₁, hs, hvg, -⟩ := (isCoCartesianFibration_of_leftFibrations hv).2 z
    (algebraEdge (R := T) (S := koszulSemifree ![f]) (koszulIncl ![f])).edge
    ((algebraEdge _).src_eq.trans hzT.symm)
  obtain ⟨v', hv'⟩ : ∃ v', (dgPoints W : SSet.{u + 1}).δ 0 g₁ = v' := ⟨_, rfl⟩
  let α : SSet.Edge z v' := SSet.Edge.mk g₁ hs hv'
  have hv'S : v' ∈ dgPointsIn S :=
    (hSeq v' α (koszulSemifree ![f]) (koszulIncl ![f]) hvg).2 fun i =>
      (toZeroHomology_koszulIncl ![f] i).symm ▸ IsNilpotent.zero
  let U' := pointSlice W v'.1.1
  let j := pointSlice.toBase W v'.1.1
  have hjS : ∀ p : U'.points _⦋0⦌, (Hom.points j).app _ p ∈ S := fun p => by
    have := pointSlice.quasicategory_base W
    obtain ⟨g⟩ := (HomInitial.isStronglyInitial_identity (X := W.points) v'.1.1).nonempty_edge p
    exact hS _ _ (g.map (Hom.points j))
      (Set.mem_of_eq_of_mem (pointSlice.toBase_identityPoint W v'.1.1) hv'S)
  let j' : U' ⟶ subprestack _ hS :=
    ObjectProperty.homMk (Over.homMk
      (SSet.Subcomplex.lift (Hom.points j) (range_le_fullSubcomplex _ hjS))
      ((SSet.Subcomplex.lift_ι_assoc _ _ _).trans (Over.w j.hom)))
  have hj' : j' ≫ subprestackMap _ hS = j :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext
      (SSet.Subcomplex.lift_ι (Hom.points j) (range_le_fullSubcomplex _ hjS)))
  have ho := pointSlice.isStronglyInitial_identityDGPoint W v' hT
  have hoj := pointSlice.dgPointsMap_identityDGPoint W v'
  let o := pointSlice.identityDGPoint W v'
  let m := subprestackMap _ hS
  let J := sheafPullback j
  have hext : ∀ Y, ∃ N, ZeroValuesOn hM₁ O (𝟙 W) N ∧ Nonempty (ι.obj N ≅ Y) :=
    exists_zeroValuesOn_pullback_iso hS hM₁ O (𝟙 W) hL hff himgL
  have hbijι : ∀ N, ZeroValuesOn hM₁ O (𝟙 W) N → ∀ N', Function.Bijective
      fun ψ : N ⟶ N' => ι.map ψ :=
    bijective_map_of_zeroValuesOn hS hM₁ O (𝟙 W) hL hff himgL
  have hj'ι : ι ⋙ sheafPullback j' = J := by
    change sheafPullback m ⋙ _ = sheafPullback j
    rw [← sheafPullback_comp]
    exact congrArg sheafPullback hj'
  have hcons : ∀ Y, IsZero ((sheafPullback j').obj Y) → IsZero Y := fun Y hY => by
    obtain ⟨N, hN, ⟨i⟩⟩ := hext Y
    have h₀ : IsZero (J.obj N) :=
      hY.of_iso ((eqToIso (CategoryTheory.Functor.congr_obj hj'ι N).symm) ≪≫
        (sheafPullback j').mapIso i)
    exact (ι.map_isZero (isZero_of_isZero_sheafPullback_koszul hz α hvg hO j ho hoj hN h₀)).of_iso
      i.symm
  have : (P ⋙ J).IsEquivalence := by
    change (sheafPullback p ⋙ sheafPullback j).IsEquivalence
    rw [← sheafPullback_comp]
    refine isEquivalence_sheafPullback_of_isStronglyInitial (j ≫ p) ho ?_
    rw [dgPointsMap_comp]
    exact (congrArg (fun y => IsStronglyInitial ((dgPointsMap p).app _ y)) hoj).mpr
      (hslice v' α hvg)
  have : (P ⋙ ι).IsRightAdjoint := by
    change (sheafPullback p ⋙ sheafPullback m).IsRightAdjoint
    rw [← sheafPullback_comp]
    exact isRightAdjoint_sheafPullback_koszulLocus p hz hzT hS hSeq hO hslice
  have := locallySmall_qcohHo_of_isStronglyInitial hzT hz
  -- the action of the difference
  let θ := fun (c : zeroCycles T.1) Y => scalarAction hzT hz (CommDGAlgCat.toZeroHomology T.1 c) Y
  have hP : P.PolynomialAt F₀ :=
    polynomialAt_of_valueFunctor_map hx hxi hzT hz he hM hflat f hgen
      (valueFunctor_map_scalarAction hzT hz _ _)
  obtain ⟨F, c, δ, hF⟩ := distinguished_cocone_triangle₁ (F₀ : P.obj M ⟶ P.obj M)
  have hoT : (dgPoints.algebra U').app _ o = algebraVertex (koszulSemifree ![f]) := by
    rw [← app_app_eq_of_section (dgPointsMap_algebra j) o, hoj]
    exact (α.map (dgPoints.algebra W)).tgt_eq.symm.trans ((congrArg _ hvg).trans
      (algebraEdge (R := T) (S := koszulSemifree ![f]) (koszulIncl ![f])).tgt_eq)
  have hJ₀ : ∀ Y, J.map (θ f Y) = 0 := fun Y => by
    refine (map_scalarAction hzT hz hoT ho j (α.ofEq rfl hoj.symm) hvg _ Y).trans ?_
    rw [show zeroHomologyMap (koszulIncl ![f]) (CommDGAlgCat.toZeroHomology T.1 f) = 0 from
      toZeroHomology_koszulIncl ![f] 0, scalarAction_zero]
  have hPU : HasUnitValue hzT (P.obj M) := hasUnitValue_pullback p hx hzT e he hM
  have hJU : HasUnitValue hoT (J.obj (P.obj M)) :=
    hasUnitValue_pullback j hzT hoT (α.ofEq rfl hoj.symm) hvg hPU
  obtain ⟨u, hu⟩ : ∃ u : J.obj (P.obj M) ⟶ J.obj F, 𝟙 _ = u ≫ J.map c :=
    Triangle.coyoneda_exact₂ _ (J.map_distinguished _ hF) (𝟙 _)
      ((Category.id_comp _).trans (hJ₀ (P.obj M)))
  have : IsIso (u ≫ J.map c) := by rw [← hu]; infer_instance
  have hu' : J.IsUniversalArrowTo u := bijective_comp_map_slice hP hF u
    (factorsFiniteSums_of_hasUnitValue hzT hz hPU) (factorsFiniteSums_of_hasUnitValue hoT ho hJU)
    (fun X hX => isZero_of_forall_hasUnitValue_hom_eq_zero (Z := W) (i₄ := fun n => inferInstance)
      (hψ W) hzT hz hPU hX)
  obtain ⟨N₁, u₁, hN₁, hu₁⟩ :=
    exists_universalArrow_zeroValuesOn_koszul hz α hvg hO j ho hoj (J.obj (P.obj M))
  obtain ⟨θ₁, -⟩ := GluedPair.exists_iso_of_isUniversalArrowTo hu' hu₁ (𝟙 _)
  have hι : ∀ Y : qcohHo.obj (op W), Function.Bijective fun ψ : F ⟶ Y => ι.map ψ := fun Y => by
    have e : (fun ψ : F ⟶ Y => ι.map ψ) = ((ι.mapIso θ₁.symm).homCongr (Iso.refl (ι.obj Y))) ∘
        (fun ψ : N₁ ⟶ Y => ι.map ψ) ∘ (θ₁.homCongr (Iso.refl Y)) := funext fun ψ => by
      dsimp [Iso.homCongr]
      rw [Category.comp_id, Category.comp_id, ← ι.map_comp, Iso.hom_inv_id_assoc]
    rw [e]
    exact (Equiv.bijective _).comp ((hbijι N₁ hN₁ Y).comp (Equiv.bijective _))
  refine ⟨hP, ⟨F, c, δ, hF, hι⟩, ?_, fun Y => ?_, inferInstance⟩
  · let φ := oneSubShift.{u} (fun _ => ι.obj (P.obj M)) fun _ => ι.map (F₀ : _ ⟶ _)
    obtain ⟨Z, b₁, b₂, hZ⟩ := distinguished_cocone_triangle φ
    refine (Triangle.isZero₃_iff_isIso₁ _ hZ).1 (hcons _ ?_)
    refine (Triangle.isZero₃_iff_isIso₁ _ ((sheafPullback j').map_distinguished _ hZ)).2 ?_
    refine (isIso_oneSubShift_map (sheafPullback j') _ _).2 ?_
    have e : (sheafPullback j').map (ι.map (F₀ : P.obj M ⟶ P.obj M)) = 0 := by
      have h := CategoryTheory.Functor.congr_hom hj'ι (F₀ : P.obj M ⟶ P.obj M)
      rw [Functor.comp_map] at h
      simp [h, show J.map (F₀ : P.obj M ⟶ P.obj M) = 0 from hJ₀ _]
    rw [e]
    exact isIso_oneSubShift_zero _
  · obtain ⟨T', hT', hiso⟩ := hext (ι.obj Y)
    exact ⟨T', hbijι T' hT', hiso⟩

/-- **The kernel of the difference of the coordinates on the push of the structure sheaf.** -/
theorem exists_lineKernel
    (hψ : ∀ T : Prestack k,
      letI : HasShift (SSet.hoFunctor.obj (QCoh T : SSet.{u + 1})) ℤ :=
        inferInstanceAs (HasShift (qcohHo.obj (op T)) ℤ)
      ∃ ψ : SuspensionIso (QCoh T : SSet.{u + 1})
        (shiftFunctor (SSet.hoFunctor.obj (QCoh T : SSet.{u + 1})) (1 : ℤ)),
        ∀ K : Triangle (qcohHo.obj (op T)),
          K ∈ (distTriang (qcohHo.obj (op T))) ↔ IsCofiberTriangle ψ K)
    (q : Spec ((toAnimated k).app _ (algebraVertex (polynomialDGAlgebra k 1))) ⟶
      (ClassicalPrestack.affineLine k).deRham) (τ : (polynomialDGAlgebra k 1).1.zeroCycles)
    (hτX : τ.1 = MvPolynomial.X 0)
    (hq : (dgPointsMap q).app _ (Spec.dgIdentityPoint (algebraVertex (polynomialDGAlgebra k 1))) =
      LinePoints.pointAt (polynomialDGAlgebra k 1) τ)
    (hbij : Function.Bijective
      (Polynomial.aeval (LinePoints.residue (polynomialDGAlgebra k 1) τ) :
        Polynomial k →ₐ[k] LinePoints.residueRing (polynomialDGAlgebra k 1)))
    (hxi : IsStronglyInitial (Spec.dgIdentityPoint (algebraVertex (polynomialDGAlgebra k 1))))
    {M : qcohHo.obj (op (Spec ((toAnimated k).app _ (algebraVertex (polynomialDGAlgebra k 1)))))}
    (hM : HasUnitValue (a := Spec.dgIdentityPoint (algebraVertex (polynomialDGAlgebra k 1)))
      (R := polynomialDGAlgebra k 1) rfl M)
    {L₀ : qcohHo.obj (op (ClassicalPrestack.affineLine k).deRham)}
    {η : M ⟶ (sheafPullback q).obj L₀} (hη : (sheafPullback q).IsUniversalArrowTo η)
    (ℓ : L₀ ⟶ L₀)
    (hℓ : η ≫ (sheafPullback q).map ℓ =
      scalarAction rfl hxi (CommDGAlgCat.toZeroHomology _ τ) M ≫ η) :
    (∃ (η' : M ⟶ (sheafPullback q).obj L₀) (δ : (sheafPullback q).obj L₀ ⟶ M⟦(1 : ℤ)⟧),
      Triangle.mk η' ((sheafPullback q).map ℓ -
        scalarAction rfl hxi (CommDGAlgCat.toZeroHomology _ τ) _) δ ∈ distTriang _) ∧
      IsIso (oneSubShift.{u} (fun _ => (sheafPullback q).obj L₀) fun _ =>
        (sheafPullback q).map ℓ -
          scalarAction rfl hxi (CommDGAlgCat.toZeroHomology _ τ) ((sheafPullback q).obj L₀)) := by
  have hT := isEquivalence_toAnimated (k := k)
  have := quasicategory_dgAlgebra k
  have := animatedAlgebras.quasicategory k
  have hdR : IsDiscreteLeftFibration (ClassicalPrestack.affineLine k).deRham.proj :=
    isDiscreteLeftFibration_functorDeRham (forget (CommAlgCat.{u} k))
  have hM₁ := isCoCartesianFibration_moduleFamilyProj k
  let A := polynomialDGAlgebra k 1
  let V := Spec ((toAnimated k).app _ (algebraVertex A))
  let W := fibreProduct (toPoint V) (toPoint V)
  let p₁ : W ⟶ V := fibreProduct.fst (toPoint V) (toPoint V)
  let p₂ : W ⟶ V := fibreProduct.snd (toPoint V) (toPoint V)
  let x := Spec.dgIdentityPoint (algebraVertex A)
  have hx : (dgPoints.algebra V).app _ x = algebraVertex A := rfl
  have hline := isUniversallyLeftAdjointable_lineToDeRham q τ hq hbij
  obtain ⟨η₀, a, haX, hη₀, hpol⟩ := exists_polynomialDGAlgebra_coordinate (k := k)
  obtain rfl : a = τ := Subtype.ext (haX.trans hτX.symm)
  obtain ⟨hflat, hgenf⟩ := bijective_eval₂_difference A.2 hη₀ a hpol
  obtain ⟨z, hz, ⟨e₂, he₂⟩, e₁, he₁⟩ :=
    exists_isStronglyInitial_dgPoints_product V V hxi hxi (P := A) (R := A) hx hx
  let T := tensorSemifree A A
  let c₁ : zeroCycles T.1 := zeroCyclesMap (CommDGAlgCat.tensorRight A.1 A.1) a
  let c₂ : zeroCycles T.1 := zeroCyclesMap (CommDGAlgCat.tensorLeft A.1 A.1) a
  let f : zeroCycles T.1 := c₁ - c₂
  have hzT : (dgPoints.algebra W).app _ z = algebraVertex T := by
    rw [← app_app_eq_of_section (dgPointsMap_algebra p₂) z]
    exact (e₂.map (dgPoints.algebra V)).tgt_eq.symm.trans ((congrArg _ he₂).trans
      (algebraEdge (R := A) (S := T) (CommDGAlgCat.tensorLeft A.1 A.1)).tgt_eq)
  let Sₛ := sameImage q q
  have hS : ∀ b₁ b₂, SSet.Edge b₁ b₂ → b₁ ∈ Sₛ → b₂ ∈ Sₛ := sameImage_closed hdR
  let O := unitDifference (p₁ ≫ q) (p₂ ≫ q)
  have himg : ∀ (y' : (dgPoints W : SSet.{u + 1}) _⦋0⦌) (g : SSet.Edge z y')
      (S' : {R : CommDGAlgCat.{u} k // IsSemifree R}) (χ : T.1 ⟶ S'.1),
      (dgPoints.algebra W).app _ g.edge = (algebraEdge χ).edge →
      (dgPointsMap (p₁ ≫ q)).app _ y' = LinePoints.pointAt S' (zeroCyclesMap χ c₁) ∧
        (dgPointsMap (p₂ ≫ q)).app _ y' = LinePoints.pointAt S' (zeroCyclesMap χ c₂) :=
    fun y' g S' χ hg => ⟨dgPointsMap_comp_eq_pointAt p₁ q hq e₁ he₁ g hg,
      dgPointsMap_comp_eq_pointAt p₂ q hq e₂ he₂ g hg⟩
  have hdiff : ∀ {S' : {R : CommDGAlgCat.{u} k // IsSemifree R}} (χ : T.1 ⟶ S'.1) (i : Fin 1),
      zeroCyclesMap χ (![f] i) = zeroCyclesMap χ c₁ - zeroCyclesMap χ c₂ := fun χ i => by
    rw [Matrix.cons_val_fin_one, map_sub]
  have hSeq : ∀ (y : (dgPoints W : SSet.{u + 1}) _⦋0⦌) (g : SSet.Edge z y)
      (S' : {R : CommDGAlgCat.{u} k // IsSemifree R}) (χ : T.1 ⟶ S'.1),
        (dgPoints.algebra W).app _ g.edge = (algebraEdge χ).edge →
          (y ∈ dgPointsIn Sₛ ↔ ∀ i : Fin 1,
            IsNilpotent (CommDGAlgCat.toZeroHomology S'.1 (zeroCyclesMap χ (![f] i)))) := by
    intro y' g S' χ hg
    obtain ⟨h₁, h₂⟩ := himg y' g S' χ hg
    rw [mem_dgPointsIn_sameImage_iff, h₁, h₂, LinePoints.pointAt_eq_iff, Fin.forall_fin_one, hdiff,
      ← neg_sub (zeroCyclesMap χ c₁), map_neg, isNilpotent_neg_iff]
  have hO : ∀ (y : (dgPoints W : SSet.{u + 1}) _⦋0⦌) (g : SSet.Edge z y)
      (S' : {R : CommDGAlgCat.{u} k // IsSemifree R}) (χ : T.1 ⟶ S'.1),
        (dgPoints.algebra W).app _ g.edge = (algebraEdge χ).edge →
          (y ∈ dgPointsIn O ↔ Ideal.span (Set.range fun i : Fin 1 =>
            CommDGAlgCat.toZeroHomology S'.1 (zeroCyclesMap χ (![f] i))) = ⊤) := by
    intro y' g S' χ hg
    obtain ⟨h₁, h₂⟩ := himg y' g S' χ hg
    rw [mem_unitDifference_iff h₁ h₂, Set.range_unique, Ideal.span_singleton_eq_top, hdiff]
  have hslice : ∀ (y : (dgPoints W : SSet.{u + 1}) _⦋0⦌) (g : SSet.Edge z y),
      (dgPoints.algebra W).app _ g.edge =
        (algebraEdge (R := T) (S := koszulSemifree ![f]) (koszulIncl ![f])).edge →
      IsStronglyInitial ((dgPointsMap p₂).app _ y) := fun y g hg =>
    isStronglyInitial_dgPointsMap_of_isHomologyBijective p₂ hxi e₂ he₂ g hg
      (isHomologyBijective_tensorLeft_koszulIncl (R := A.1)
        (LinePoints.bijective_aeval_of_residue a hbij) a)
  obtain ⟨hP, ⟨F, c, δ, hF, hι⟩, hoss, hext, hadj⟩ :=
    exists_locusFibre hψ hx hxi hzT hz p₂ he₂ hM hflat hgenf hS hSeq hO hslice
  let m := subprestackMap _ hS
  let ι := sheafPullback m
  let P := sheafPullback p₂
  let θ := fun (c : zeroCycles T.1) Y => scalarAction hzT hz (CommDGAlgCat.toZeroHomology T.1 c) Y
  let F₀ : End (P.obj M) := θ f (P.obj M)
  have : (P ⋙ ι).IsRightAdjoint := hadj
  let adj := Adjunction.ofIsRightAdjoint (P ⋙ ι)
  let := adj.leftAdjointCommShift ℤ
  have := adj.commShift_of_rightAdjoint ℤ
  have := adj.isTriangulated_leftAdjoint
  have : PreservesColimitsOfShape (Discrete (ULift.{u} ℕ)) (P ⋙ ι).leftAdjoint :=
    adj.leftAdjoint_preservesColimits.preservesColimitsOfShape
  have hPU : HasUnitValue hzT (P.obj M) := hasUnitValue_pullback p₂ hx hzT e₂ he₂ hM
  -- the universal arrow on the pairs
  let a₁ := m ≫ p₁
  let a₂ := m ≫ p₂
  have hpb := isPullback_sameImage (q := q) (t := q) hdR
  have w : a₁ ≫ q = a₂ ≫ q := ObjectProperty.hom_ext _ (Over.OverMorphism.ext hpb.w)
  have := (isPointwiseEquivalence_lift_left
    (hdR.leftFibrations_of_comp (Over.w q.hom) V.property) hpb w).isEquivalence_qcohHo_map
  have hν₀ := isUniversalArrowTo_map_sameImage hdR hline hη a₁ a₂ w
  have hp₁U : HasUnitValue hzT ((sheafPullback p₁).obj M) :=
    hasUnitValue_pullback p₁ hx hzT e₁ he₁ hM
  obtain ⟨i⟩ := nonempty_iso_of_hasUnitValue hz hp₁U hPU
  let N := (sheafPullback q).obj L₀
  have h₁ : sheafPullback a₁ = sheafPullback p₁ ⋙ ι := sheafPullback_comp _ _
  have h₂ : sheafPullback a₂ = P ⋙ ι := sheafPullback_comp _ _
  let ν : ι.obj (P.obj M) ⟶ ι.obj (P.obj N) :=
    (ι.map i.inv ≫ eqToHom (CategoryTheory.Functor.congr_obj h₁ M).symm) ≫
      (((sheafPullback a₁).map η ≫
        eqToHom (CategoryTheory.Functor.congr_obj (sheafPullback_square w) L₀)) ≫
        eqToHom (CategoryTheory.Functor.congr_obj h₂ N))
  have hν : (P ⋙ ι).IsUniversalArrowTo ν :=
    (Functor.IsUniversalArrowTo.precomp_iff _ _).2 (isUniversalArrowTo_of_eq h₂ hν₀)
  let D : N ⟶ N := (sheafPullback q).map ℓ - scalarAction rfl hxi (CommDGAlgCat.toZeroHomology _ a) N
  have hD : ν ≫ ι.map (P.map D) = ι.map (F₀ : P.obj M ⟶ P.obj M) ≫ ν := by
    have hθ₁ : (sheafPullback p₁).map
        (scalarAction rfl hxi (CommDGAlgCat.toZeroHomology _ a) M) = θ c₁ _ :=
      map_scalarAction rfl hxi hzT hz p₁ e₁ he₁ _ M
    have hθ₂ : P.map (scalarAction rfl hxi (CommDGAlgCat.toZeroHomology _ a) N) = θ c₂ (P.obj N) :=
      map_scalarAction rfl hxi hzT hz p₂ e₂ he₂ _ N
    have hl : ν ≫ ι.map (P.map ((sheafPullback q).map ℓ)) = ι.map (θ c₁ (P.obj M)) ≫ ν := by
      exact map_comm_of_square h₁ h₂ (sheafPullback_square w) hℓ (fun Y => θ c₁ Y)
        (fun g => scalarAction_naturality hzT hz _ g) hθ₁ i
    have hr : ν ≫ ι.map (θ c₂ (P.obj N)) = ι.map (θ c₂ (P.obj M)) ≫ ν := by
      exact exists_natTrans_map_comm (fun Y => θ c₂ Y)
        (fun g => scalarAction_naturality hzT hz _ g) (hext (P.obj M)) ν
    have hf : (F₀ : P.obj M ⟶ P.obj M) = θ c₁ (P.obj M) - θ c₂ (P.obj M) :=
      (congrArg (fun c => scalarAction hzT hz c (P.obj M)) (map_sub _ c₁ c₂)).trans
        (scalarAction_sub hzT hz _ _ _)
    rw [show P.map D = _ from P.map_sub, ι.map_sub, Preadditive.comp_sub, hθ₂, hl, hr, hf,
      ι.map_sub, Preadditive.sub_comp]
  refine ⟨exists_kernel_triangle adj hP hF hι ν hν D hD, ?_⟩
  have := hoss
  have h' := (isIso_oneSubShift_map.{u} (P ⋙ ι).leftAdjoint (ι.obj (P.obj M))
    (ι.map (F₀ : P.obj M ⟶ P.obj M))).1 (Functor.map_isIso _ _)
  obtain ⟨e, he⟩ := GluedPair.exists_iso_of_isUniversalArrowTo
    (adj.isUniversalArrowTo_unit (ι.obj (P.obj M))) hν (𝟙 _)
  refine isIso_oneSubShift_of_iso e
    (s := (P ⋙ ι).leftAdjoint.map (ι.map (F₀ : P.obj M ⟶ P.obj M)))
    ((adj.homEquiv _ _).injective ?_)
  rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right, adj.homEquiv_unit, he,
    Category.id_comp]
  exact hD.symm

end LanglandsTheory

end
