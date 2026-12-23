import Canon.Lemmas.LanglandsSpectral.SL.Proofs.ConnectiveBaseChange
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.CurveConnective
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.RanAdjointable

/-!
# Pullback to products with powers of a curve keeps orthogonality to connective sheaves

Let `X` be a smooth proper curve over a field of characteristic zero.  Over any base `S` the
pullback to `S × (X^ι)_dR` of a sheaf orthogonal to connective sheaves is orthogonal to them:
for `X` itself the left adjoint of pullback keeps connective sheaves, as this is tested over
affines, and the powers are reached by iterating.

## Main results

* `LanglandsSpectral.isOrthogonalToConnective_sheafPullback_prodFst`: reduction to affine bases;
* `LanglandsSpectral.isOrthogonalToConnective_sheafPullback_prodFst_tuplesDeRham`: the powers.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack LanglandsStatement

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k]

/-- Pullback along an isomorphism keeps orthogonality to connective sheaves. -/
theorem isOrthogonalToConnective_sheafPullback_of_isIso {Y Z : Prestack k} (c : Y ⟶ Z) [IsIso c]
    {M : qcohHo.obj (op Z)} (hM : IsOrthogonalToConnective M) :
    IsOrthogonalToConnective ((sheafPullback c).obj M) := by
  intro N hN
  have : (sheafPullback (inv c)).IsEquivalence := isEquivalence_sheafPullback_of_isIso _
  have e : (sheafPullback (inv c)).obj ((sheafPullback c).obj M) = M :=
    Functor.congr_obj ((sheafPullback_comp (inv c) c).symm.trans
      ((congrArg sheafPullback (IsIso.inv_hom_id c)).trans (sheafPullback_id _))) M
  have := ((Iso.refl _).homCongr (eqToIso e)).subsingleton_congr.mpr
    (hM _ (connectiveHo_pullback (inv c) hN))
  exact (sheafPullback (inv c)).map_injective.subsingleton

/-- **Pullback along a universally left adjointable projection keeps orthogonality to connective
sheaves when it does over affines.** -/
theorem isOrthogonalToConnective_sheafPullback_prodFst {S T : Prestack k}
    (hT : IsUniversallyLeftAdjointable (prod.fst S T))
    (hU : ∀ (U : Prestack k) (w : (dgPoints U : SSet.{u + 1}) _⦋0⦌), IsStronglyInitial w →
      ∀ M : qcohHo.obj (op U), IsOrthogonalToConnective M →
        IsOrthogonalToConnective ((sheafPullback (prod.fst U T)).obj M))
    {M : qcohHo.obj (op S)} (hM : IsOrthogonalToConnective M) :
    IsOrthogonalToConnective ((sheafPullback (prod.fst S T)).obj M) := by
  intro N hN
  obtain ⟨A, η, hη, -⟩ := hT.exists_isKeptUniversal (isEquivalence_toAnimated k) N
  have hA := connectiveHo_of_isUniversalArrowTo_prodFst hT
    (fun U ⟨w, hw⟩ _ _ _ hN' ha => connectiveHo_of_isUniversalArrowTo_pullback _ hw (hU U w hw)
      hN' ha) hN hη
  have := hM A hA
  exact (hη M).2.subsingleton

variable (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom]

/-- The powers of the de Rham prestack are universally left adjointable over the point. -/
theorem isUniversallyLeftAdjointable_toPoint_marks (ι : Type u) [Finite ι] :
    IsUniversallyLeftAdjointable
      (toPoint ((functorDeRham k).obj (marks (algebraPoints X) ι))) := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have := isIso_elementsToDeRham (tupleMarks X ι).hom
  let e : tuplesDeRham X ι ⟶ (functorDeRham k).obj (marks (algebraPoints X) ι) :=
    ObjectProperty.homMk (elementsToDeRham (tupleMarks X ι).hom)
  have : IsIso ((Over.forget _).map e.hom) := this
  have : IsIso e.hom := isIso_of_reflects_iso e.hom (Over.forget _)
  have : IsIso ((ObjectProperty.ι _).map e) := this
  have : IsIso e := isIso_of_fully_faithful (ObjectProperty.ι _) e
  exact (isUniversallyLeftAdjointable_toPoint_tuplesDeRham X
    isUniversallyLeftAdjointable_projectiveLine ι).of_square (a := inv e) (b := 𝟙 _)
    (isPointwiseEquivalence_of_rlp
      (have : IsIso (Hom.points (inv e)) :=
        inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map (inv e)))
      MorphismProperty.rlp_of_isIso _ _))
    (isPointwiseEquivalence_id _) (hom_ext_point _ _)

/-- The projection from products with the de Rham prestack of a proper scheme is universally left
adjointable. -/
theorem isUniversallyLeftAdjointable_prodFst_algebraPoints (S : Prestack k) :
    IsUniversallyLeftAdjointable (prod.fst S ((functorDeRham k).obj (algebraPoints X))) := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  let e : (functorDeRham k).obj (algebraPoints X) ≅
      (functorDeRham k).obj (marks (algebraPoints X) PUnit.{u + 1}) :=
    (functorDeRham k).mapIso (NatIso.ofComponents
      (fun R => (Equiv.funUnique PUnit.{u + 1} ((algebraPoints X).obj R)).symm.toIso)
      fun _ => rfl)
  have hP : IsUniversallyLeftAdjointable (toPoint ((functorDeRham k).obj (algebraPoints X))) :=
    (isUniversallyLeftAdjointable_toPoint_marks X PUnit.{u + 1}).of_square (a := e.hom) (b := 𝟙 _)
      (isPointwiseEquivalence_of_rlp
        (have : IsIso (Hom.points e.hom) :=
          inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map e.hom))
        MorphismProperty.rlp_of_isIso _ _))
      (isPointwiseEquivalence_id _) (hom_ext_point _ _)
  exact hP.of_isPullback (a := prod.snd S _) (g := toPoint S)
    ((functorDeRham k).obj (algebraPoints X)).property
    (IsPullback.of_hasPullback S.proj ((functorDeRham k).obj (algebraPoints X)).proj).flip

variable [SmoothOfRelativeDimension 1 X.hom] [Nonempty X.left]

/-- Over any base, pullback to the product with the de Rham prestack of the curve keeps
orthogonality to connective sheaves. -/
theorem isOrthogonalToConnective_sheafPullback_prodFst_algebraPoints {S : Prestack k}
    {M : qcohHo.obj (op S)} (hM : IsOrthogonalToConnective M) :
    IsOrthogonalToConnective
      ((sheafPullback (prod.fst S ((functorDeRham k).obj (algebraPoints X)))).obj M) :=
  isOrthogonalToConnective_sheafPullback_prodFst
    (isUniversallyLeftAdjointable_prodFst_algebraPoints X S)
    (fun _ _ hw _ hM' => isOrthogonalToConnective_sheafPullback_fst_curve X hw hM') hM

omit [SmoothOfRelativeDimension 1 X.hom] [Nonempty X.left] [IsProper X.hom] in
/-- Keeping orthogonality passes along isomorphisms of functors. -/
theorem isOrthogonalToConnective_sheafPullback_prodFst_of_iso
    {F G : CommAlgCat.{u} k ⥤ Type u} (e : F ≅ G) {S : Prestack k} {M : qcohHo.obj (op S)}
    (hM : IsOrthogonalToConnective ((sheafPullback (prod.fst S ((functorDeRham k).obj G))).obj M)) :
    IsOrthogonalToConnective
      ((sheafPullback (prod.fst S ((functorDeRham k).obj F))).obj M) := by
  let c := (timesDeRham S).map e.hom
  have h : c ≫ prod.fst S ((functorDeRham k).obj G) = prod.fst S ((functorDeRham k).obj F) :=
    timesDeRham_map_fst S _
  refine (congrArg IsOrthogonalToConnective (Functor.congr_obj
    ((congrArg sheafPullback h.symm).trans (sheafPullback_comp _ _)) M)).mpr ?_
  exact isOrthogonalToConnective_sheafPullback_of_isIso c hM

omit [SmoothOfRelativeDimension 1 X.hom] [Nonempty X.left] [IsProper X.hom] in
/-- Keeping orthogonality over all bases passes to products of functors. -/
theorem isOrthogonalToConnective_sheafPullback_prodFst_functorProd
    {F G : CommAlgCat.{u} k ⥤ Type u}
    (hG : ∀ (S : Prestack k) (M : qcohHo.obj (op S)), IsOrthogonalToConnective M →
      IsOrthogonalToConnective ((sheafPullback (prod.fst S ((functorDeRham k).obj G))).obj M))
    {S : Prestack k} {M : qcohHo.obj (op S)}
    (hM : IsOrthogonalToConnective
      ((sheafPullback (prod.fst S ((functorDeRham k).obj F))).obj M)) :
    IsOrthogonalToConnective ((sheafPullback
      (prod.fst S ((functorDeRham k).obj (FunctorToTypes.prod F G)))).obj M) := by
  let m := (timesDeRham S).map (FunctorToTypes.prod.fst (F := F) (G := G))
  let n := (timesDeRham S).map (FunctorToTypes.prod.snd (F := F) (G := G))
  let SF := Prestack.prod S ((functorDeRham k).obj F)
  let c : Prestack.prod S ((functorDeRham k).obj (FunctorToTypes.prod F G)) ⟶
      Prestack.prod SF ((functorDeRham k).obj G) :=
    prod.lift m (n ≫ prod.snd S ((functorDeRham k).obj G))
  have h := (isPullback_timesDeRham_prod S F G).paste_horiz
    (IsPullback.of_hasPullback S.proj ((functorDeRham k).obj G).proj).flip
  replace h : IsPullback (Hom.points n ≫ pullback.snd S.proj ((functorDeRham k).obj G).proj)
      (Hom.points m) ((functorDeRham k).obj G).proj SF.proj :=
    (congrArg (IsPullback _ _ _) (Hom.points_proj (prod.fst S ((functorDeRham k).obj F)))).mp h
  have hc : Hom.points c = h.flip.isoPullback.hom :=
    Limits.pullback.hom_ext
      ((pullback.lift_fst _ _ _).trans h.flip.isoPullback_hom_fst.symm)
      ((pullback.lift_snd _ _ _).trans h.flip.isoPullback_hom_snd.symm)
  have hi : IsIso (Hom.points c) := hc ▸ Iso.isIso_hom h.flip.isoPullback
  have : IsIso ((Over.forget _).map c.hom) := hi
  have : IsIso c.hom := isIso_of_reflects_iso c.hom (Over.forget _)
  have : IsIso ((ObjectProperty.ι _).map c) := this
  have : IsIso c := isIso_of_fully_faithful (ObjectProperty.ι _) c
  have e : c ≫ prod.fst SF ((functorDeRham k).obj G) ≫ prod.fst S ((functorDeRham k).obj F) =
      prod.fst S ((functorDeRham k).obj (FunctorToTypes.prod F G)) := by
    exact ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (Prestack.prod.lift_fst _ _))).trans (timesDeRham_map_fst S _)
  refine (congrArg IsOrthogonalToConnective (Functor.congr_obj
    ((congrArg sheafPullback e.symm).trans
    ((sheafPullback_comp _ _).trans (congrArg (· ⋙ sheafPullback c) (sheafPullback_comp _ _))))
    M)).mpr ?_
  exact isOrthogonalToConnective_sheafPullback_of_isIso c (hG SF _ hM)

/-- **Over any base, pullback to the product with a power of the curve keeps orthogonality to
connective sheaves.** -/
theorem isOrthogonalToConnective_sheafPullback_prodFst_marks (ι : Type u) [Finite ι] [Nonempty ι]
    {S : Prestack k} {M : qcohHo.obj (op S)} (hM : IsOrthogonalToConnective M) :
    IsOrthogonalToConnective ((sheafPullback
      (prod.fst S ((functorDeRham k).obj (marks (algebraPoints X) ι)))).obj M) := by
  let P := algebraPoints X
  suffices key : ∀ n : ℕ, IsOrthogonalToConnective ((sheafPullback (prod.fst S
      ((functorDeRham k).obj (marks P (ULift.{u} (Fin (n + 1))))))).obj M) by
    obtain ⟨m, ⟨f⟩⟩ := Finite.exists_equiv_fin ι
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := Nat.exists_eq_add_one.2
      (Fin.pos_iff_nonempty.2 ⟨f (Classical.arbitrary _)⟩)
    exact isOrthogonalToConnective_sheafPullback_prodFst_of_iso (NatIso.ofComponents
      (fun R => (Equiv.arrowCongr (f.trans Equiv.ulift.{u}.symm) (Equiv.refl (P.obj R))).toIso)
      fun _ => rfl) (key n)
  intro n
  induction n with
  | zero =>
    let e : marks P (ULift.{u} (Fin 1)) ≅ P := NatIso.ofComponents
      (fun R => (Equiv.funUnique (ULift.{u} (Fin 1)) (P.obj R)).toIso) fun _ => rfl
    exact isOrthogonalToConnective_sheafPullback_prodFst_of_iso e
      (isOrthogonalToConnective_sheafPullback_prodFst_algebraPoints X hM)
  | succ n ih =>
    let e : marks P (ULift.{u} (Fin (n + 1 + 1))) ≅
        FunctorToTypes.prod (marks P (ULift.{u} (Fin (n + 1)))) P := NatIso.ofComponents
      (fun R => Equiv.toIso
        { toFun := fun x => (fun i => x ⟨i.down.castSucc⟩, x ⟨Fin.last _⟩)
          invFun := fun y i => Fin.snoc (α := fun _ => P.obj R) (fun j => y.1 ⟨j⟩) y.2 i.down
          left_inv := fun x => funext fun ⟨i⟩ => by
            induction i using Fin.lastCases <;> simp
          right_inv := fun y => by
            refine Prod.ext (funext fun ⟨i⟩ => ?_) ?_ <;> simp })
      fun _ => rfl
    exact isOrthogonalToConnective_sheafPullback_prodFst_of_iso e
      (isOrthogonalToConnective_sheafPullback_prodFst_functorProd
        (fun _ _ => isOrthogonalToConnective_sheafPullback_prodFst_algebraPoints X) ih)

/-- **Over any base, pullback to the product with the tuples keeps orthogonality to connective
sheaves.** -/
theorem isOrthogonalToConnective_sheafPullback_prodFst_tuplesDeRham (ι : Type u) [Finite ι]
    [Nonempty ι] {S : Prestack k} {M : qcohHo.obj (op S)} (hM : IsOrthogonalToConnective M) :
    IsOrthogonalToConnective ((sheafPullback (prod.fst S (tuplesDeRham X ι))).obj M) := by
  have := isIso_elementsToDeRham (tupleMarks X ι).hom
  let e : tuplesDeRham X ι ⟶ (functorDeRham k).obj (marks (algebraPoints X) ι) :=
    ObjectProperty.homMk (elementsToDeRham (tupleMarks X ι).hom)
  have : IsIso ((Over.forget _).map e.hom) := this
  have : IsIso e.hom := isIso_of_reflects_iso e.hom (Over.forget _)
  have : IsIso ((ObjectProperty.ι _).map e) := this
  have : IsIso e := isIso_of_fully_faithful (ObjectProperty.ι _) e
  let c := Prestack.prod.map (𝟙 S) e
  have : IsIso c := ⟨Prestack.prod.map (𝟙 S) (inv e), by
    constructor <;>
      refine Prestack.prod.hom_ext ?_ ?_ <;>
      simp only [c, Category.assoc, Prestack.prod.map_fst, Prestack.prod.map_snd, Category.id_comp,
        Category.comp_id] <;>
      rw [← Category.assoc, Prestack.prod.map_snd, Category.assoc] <;> simp⟩
  have h : c ≫ prod.fst S ((functorDeRham k).obj (marks (algebraPoints X) ι)) =
      prod.fst S (tuplesDeRham X ι) :=
    (Prestack.prod.map_fst _ _).trans (Category.comp_id _)
  refine (congrArg IsOrthogonalToConnective (Functor.congr_obj
    ((congrArg sheafPullback h.symm).trans (sheafPullback_comp _ _)) M)).mpr ?_
  exact isOrthogonalToConnective_sheafPullback_of_isIso c
    (isOrthogonalToConnective_sheafPullback_prodFst_marks X ι hM)

end LanglandsSpectral

end
