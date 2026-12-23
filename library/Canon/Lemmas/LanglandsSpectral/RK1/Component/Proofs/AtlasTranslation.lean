import Canon.Lemmas.ClassicalLanglands.Connection.AbelianGeometry
import Canon.Lemmas.ClassicalLanglands.Picard.Jacobian.Translation
import Canon.Lemmas.LanglandsSpectral.RK1.Component.Proofs.TwistInstance
import Canon.Lemmas.LanglandsSpectral.RK1.Rigidity.Proofs.SchemeRigidity
import Canon.Lemmas.LanglandsSpectral.RK1.TensorMap.DegreeSplitAtlas
import Canon.Lemmas.LanglandsSpectral.RK1.TensorMap.Proofs.AtlasClasses
import Canon.Lemmas.LanglandsStatement.RankOne.JacobianPieces
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.JacobianBundle
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.MultiplicativeBundle

/-!
# The atlases of the degrees are translates of that of degree zero

A universal bundle of degree `0` times the multiple `d p` of the base point is one of degree `d`.
So along its atlas a multiplicative bundle that is trivial at the image of `p` has the class it
has along the atlas of degree zero.

See more: Milne, *Jacobian Varieties*, §1; Gaitsgory–Raskin, Proof of the geometric Langlands
conjecture I, p. 13.

## Main results

* `LanglandsSpectral.RK1.IsUniversal.exists_translate`: the universal bundle of a translate.
* `LanglandsSpectral.RK1.IsUniversal.exists_atlasTranslation`: the classes along the atlases.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
open DerivedGeometry InfinityCat ClassicalLanglands ClassicalLanglands.Picard Simplicial
open LanglandsStatement LanglandsStatement.RankOne
open DerivedGeometry.Prestack (sheafClass pullbackClass)
open AlgebraicGeometry.Scheme.LineClass (along along_along)

noncomputable section

namespace LanglandsSpectral.RK1

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {W : Over (Spec (CommRingCat.of k))}

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The class of a family at a point is the inverse image of its class. -/
theorem classAt_familyAtlas (L : (X ⊗ W).left.LineBundle) (z : (schemePrestack W).obj) :
    classAt (familyAtlas L) z = along (X ◁ z.2) (Scheme.LineClass.mk L.1 L.2) := by
  change along (X ◁ (algSpec (CommRingCat.of k)).map (𝟙 z.1).op)
    (Scheme.LineClass.mk ((Scheme.Modules.pullback (X ◁ z.2).left).obj L.1) (L.2.pullback _)) = _
  rw [op_id, CategoryTheory.Functor.map_id, MonoidalCategory.whiskerLeft_id]
  exact Scheme.LineClass.pullback_id _

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The class of a family of degree `d` at a point. -/
theorem classAt_degreeAtlas_comp (L : (X ⊗ W).left.LineBundle) {d : ℤ}
    (hL : HasFibreDegree L.1 d) (z : (schemePrestack W).obj) :
    classAt (BasedFunctor.comp (degreeAtlas L hL) (degreePieceι X d)) z =
      along (X ◁ z.2) (Scheme.LineClass.mk L.1 L.2) := by
  change along (X ◁ (algSpec (CommRingCat.of k)).map (𝟙 z.1).op)
    (Scheme.LineClass.mk ((Scheme.Modules.pullback (X ◁ z.2).left).obj L.1) (L.2.pullback _)) = _
  rw [op_id, CategoryTheory.Functor.map_id, MonoidalCategory.whiskerLeft_id]
  exact Scheme.LineClass.pullback_id _

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- A family of degree `d` trivial along the section is trivial at its points. -/
theorem isTrivialised_degreeAtlas_comp {L : (X ⊗ W).left.LineBundle} {d : ℤ}
    (hL : HasFibreDegree L.1 d)
    (e : (Scheme.Modules.pullback (sectionAlong x W).left).obj L.1 ≅ SheafOfModules.unit _)
    (z : (schemePrestack W).obj) :
    IsTrivialised ((evaluationAt x).obj
      ((BasedFunctor.comp (degreeAtlas L hL) (degreePieceι X d)).obj z)) :=
  isTrivialised_familyAtlas x e z

/-- An Abel–Jacobi map has the inverse class of the graph ideal at every point. -/
theorem classAt_abelJacobi
    {f : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hf : HasPointValues f) (z : (schemePrestack X).obj) :
    classAt f z = (Autoduality.graphIdealClass z.2)⁻¹ := by
  let y : (algSpec (CommRingCat.of k)).obj (op ((schemePrestack X).p.obj z)) ⟶ X :=
    (z : ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements).2
  have h : pointClass (f.obj z) * Autoduality.graphIdealClass
      ((algSpec (CommRingCat.of k)).map (eqToHom (f.w_obj z).symm).op ≫ y) = 1 :=
    Scheme.LineClass.mk_eq_mk_iff.2 ⟨(hf z).some⟩
  refine eq_inv_of_mul_eq_one_left ?_
  have h' := congrArg (along (X ◁ (algSpec (CommRingCat.of k)).map (eqToHom (f.w_obj z)).op)) h
  rwa [Scheme.LineClass.along_mul, Autoduality.along_graphIdealClass,
    Scheme.LineClass.along_one, ← Category.assoc, ← Functor.map_comp, ← op_comp, eqToHom_trans,
    eqToHom_refl, op_id, CategoryTheory.Functor.map_id, Category.id_comp] at h'

/-- Multiplication by a constant class of degree `n` identifies the parts of degree `d` and
`d + n` of the rigidified Picard functor. -/
theorem exists_picardDegreeShift (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) (d n : ℤ)
    {D : (X ⊗ 𝟙_ (Over (Spec (CommRingCat.of k)))).left.LineBundle}
    (hD : HasFibreDegree D.1 n) :
    ∃ ε : picardDegreeFunctor x d ≅ picardDegreeFunctor x (d + n),
      ∀ (S : (Over (Spec (CommRingCat.of k)))ᵒᵖ) (q : (picardDegreeFunctor x d).obj S),
        letI := picardGroup x (surjective_app_snd_left x) S.unop
        (ε.hom.app S q).1 = q.1 * (rigidifiedPicard x).map (toUnit S.unop).op
          (classOf x (surjective_app_snd_left x) D) := by
  let hS := surjective_app_snd_left x
  let : ∀ S, CommGroup ((rigidifiedPicard x).obj (op S)) := picardGroup x hS
  let P (m : ℤ) (S : Over (Spec (CommRingCat.of k))) (q : (rigidifiedPicard x).obj (op S)) :=
    ∃ M : RigidifiedLineBundle x S, q = Quotient.mk'' M ∧ HasFibreDegree M.bundle.1 m
  let t (S : Over (Spec (CommRingCat.of k))) :=
    (rigidifiedPicard x).map (toUnit S).op (classOf x hS D)
  have hmem : ∀ S q, P d S q ↔ P (d + n) S (q * t S) := fun S q => by
    obtain ⟨L, rfl, -⟩ := exists_lineBundle_classOf_eq x hS q (Scheme.LineBundle.trivial S.left)
    let D' := (Scheme.LineBundle.pullback (X ◁ toUnit S).left).obj D
    rw [show classOf x hS L * t S = classOf x hS L * classOf x hS D' from
      congrArg (classOf x hS L * ·) (classOf_pullback x hS (toUnit S) D).symm,
      ← classOf_tensorObj x hS L D']
    refine (exists_hasFibreDegree_classOf_iff x hS L d).trans
      (Iff.trans ?_ (exists_hasFibreDegree_classOf_iff x hS _ (d + n)).symm)
    have hD' : Autoduality.IsDegreeClass (Scheme.LineClass.mk D'.1 D'.2) n :=
      ⟨_, D'.2, rfl, hD.pullback _⟩
    refine ⟨fun h => ((show Autoduality.IsDegreeClass (Scheme.LineClass.mk L.1 L.2) d from
      ⟨_, L.2, rfl, h⟩).mul hD').hasFibreDegree (Scheme.LineClass.mk_mul_mk L.2 D'.2).symm,
      fun h => ?_⟩
    have := (show Autoduality.IsDegreeClass
      (Scheme.LineClass.mk L.1 L.2 * Scheme.LineClass.mk D'.1 D'.2) (d + n) from
        ⟨_, L.2.tensorObj D'.2, (Scheme.LineClass.mk_mul_mk L.2 D'.2).symm, h⟩).mul hD'.inv
    rw [mul_inv_cancel_right, add_neg_cancel_right] at this
    exact this.hasFibreDegree rfl
  refine ⟨NatIso.ofComponents (fun S => (Equiv.subtypeEquiv (Equiv.mulRight (t S.unop))
    (hmem S.unop)).toIso) ?_, ?_⟩
  · intro S T f
    ext q
    refine Subtype.ext ?_
    change (rigidifiedPicard x).map f q.1 * t T.unop =
      (rigidifiedPicard x).map f (q.1 * t S.unop)
    rw [← Quiver.Hom.op_unop f, picardGroup_map_mul x hS, ← Functor.map_comp_apply, ← op_comp,
      toUnit_unique (f.unop ≫ toUnit S.unop) (toUnit T.unop)]
  · exact fun _ _ => rfl

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The class of the tensor product of two families. -/
theorem classAt_prodLift_comp {V : ClassicalPrestack k}
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hm : HasTensorValues m) (F F' : V.toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory)
    (z : V.obj) :
    classAt (BasedFunctor.comp (ClassicalPrestack.prodLift F F') m) z =
      classAt F z * classAt F' z := by
  refine (classAt_comp m (ClassicalPrestack.prodLift F F') z).trans
    (((congrArg _ (classAt_tensor hm _)).trans (Scheme.LineClass.along_mul _ _ _)).trans
      (congrArg₂ (· * ·) ?_ ?_))
  · exact (classAt_comp (picardSquareFst X) (ClassicalPrestack.prodLift F F') z).symm.trans
      (congrArg (fun G => classAt G z) (ClassicalPrestack.prodLift_comp_fiberProductFst F F'))
  · exact (classAt_comp (picardSquareSnd X) (ClassicalPrestack.prodLift F F') z).symm.trans
      (congrArg (fun G => classAt G z) (ClassicalPrestack.prodLift_comp_fiberProductSnd F F'))

/-- The class of the constant family at the image of a point. -/
theorem classAt_constant
    {f : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hf : HasPointValues f) (z : (schemePrestack W).obj) :
    classAt (BasedFunctor.comp (schemePrestackMap (toUnit W))
        (BasedFunctor.comp (schemePrestackMap x) f)) z =
      (along (X ◁ (z.2 ≫ toUnit W)) (Autoduality.graphIdealClass x))⁻¹ := by
  refine ((classAt_comp _ _ z).trans (congrArg _ ((classAt_comp f _ _).trans
    (congrArg _ (classAt_abelJacobi hf _))))).trans ((congrArg _ (map_inv _ _)).trans
      ((map_inv _ _).trans (congrArg (·⁻¹) ?_)))
  refine (congrArg _ (Autoduality.along_graphIdealClass _ _)).trans
    ((Autoduality.along_graphIdealClass _ _).trans ((congrArg Autoduality.graphIdealClass ?_).trans
      (Autoduality.along_graphIdealClass _ _).symm))
  change _ ≫ _ ≫ (((z.2 ≫ toUnit W) ≫ x)) = _
  exact (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ x) (toUnit_unique _ _)))

/-- **The translate of a universal bundle by a constant bundle is universal.** -/
theorem IsUniversal.exists_translate {d e n : ℤ} {r : (picardDegreeFunctor x d).RepresentableBy W}
    {L : (X ⊗ W).left.LineBundle} (hL : IsUniversal r L)
    {D : (X ⊗ 𝟙_ (Over (Spec (CommRingCat.of k)))).left.LineBundle} (hD : HasFibreDegree D.1 n)
    (he : e = d + n) :
    ∃ (r' : (picardDegreeFunctor x e).RepresentableBy W) (L' : (X ⊗ W).left.LineBundle),
      IsUniversal r' L' ∧ Scheme.LineClass.mk L'.1 L'.2 =
        Scheme.LineClass.mk L.1 L.2 * along (X ◁ toUnit W) (Scheme.LineClass.mk D.1 D.2) := by
  subst he
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  let hS := surjective_app_snd_left x
  let : ∀ S, CommGroup ((rigidifiedPicard x).obj (op S)) := picardGroup x hS
  obtain ⟨ε, hε⟩ := exists_picardDegreeShift x d n hD
  let M : (X ⊗ W).left.LineBundle :=
    ⟨_, L.2.tensorObj (D.2.pullback (X ◁ toUnit W).left)⟩
  refine ⟨r.ofIso ε, M, ⟨?_, ?_, HasFibreDegree.tensorObj C hL.hasFibreDegree
    (hD.pullback _) L.2 (D.2.pullback _)⟩, rfl⟩
  · refine (classOf_tensorObj x hS L ((Scheme.LineBundle.pullback (X ◁ toUnit W).left).obj D)).trans
      ?_
    rw [classOf_pullback, hL.classOf_eq]
    exact (hε (op W) (r.homEquiv (𝟙 W))).symm
  · have h₀ : Scheme.LineClass.pullback (sectionAlong x W).left (Scheme.LineClass.mk L.1 L.2) =
        1 := Scheme.LineClass.mk_eq_one_iff.2 hL.trivial_along
    have : Subsingleton (𝟙_ (Over (Spec (CommRingCat.of k)))).left :=
      inferInstanceAs (Subsingleton (PrimeSpectrum k))
    have h₁ : Scheme.LineClass.pullback (sectionAlong x W).left
        (along (X ◁ toUnit W) (Scheme.LineClass.mk D.1 D.2)) = 1 := by
      rw [along, Scheme.LineClass.pullback_pullback, sectionAlong_naturality x (toUnit W),
        ← Scheme.LineClass.pullback_pullback, Scheme.LineClass.eq_one_of_subsingleton
          (Scheme.LineClass.pullback (sectionAlong x (𝟙_ _)).left (Scheme.LineClass.mk D.1 D.2)),
        map_one]
    have h := map_mul (Scheme.LineClass.pullback (sectionAlong x W).left)
      (Scheme.LineClass.mk L.1 L.2) (along (X ◁ toUnit W) (Scheme.LineClass.mk D.1 D.2))
    rw [h₀, h₁, one_mul] at h
    exact Scheme.LineClass.mk_eq_one_iff.1 h

variable [CharZero k]
  {f : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {A : Over (Spec (CommRingCat.of k))} [GrpObj A] [IsAbelianVariety A]

attribute [local instance] DivisionRing.toRatAlgebra

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- A multiplicative bundle carries a tensor product of families to the product of the classes. -/
theorem pullbackClass_prodLift_comp {V : ClassicalPrestack k} {S : Prestack k}
    {T : (Prestack.QCoh (Prestack.prod S (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌}
    (hT : IsMultiplicativeBundle m T)
    (F F' : V.toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory) :
    pullbackClass (Prestack.prod.map (𝟙 S)
        (ClassicalPrestack.deRhamMap (BasedFunctor.comp (ClassicalPrestack.prodLift F F') m)))
        (sheafClass T) =
      pullbackClass (Prestack.prod.map (𝟙 S) (ClassicalPrestack.deRhamMap F)) (sheafClass T) *
        pullbackClass (Prestack.prod.map (𝟙 S) (ClassicalPrestack.deRhamMap F'))
          (sheafClass T) := by
  let H := ClassicalPrestack.prodLift F F'
  have hp : ∀ G : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory,
      pullbackClass (Prestack.prod.map (𝟙 S) (ClassicalPrestack.deRhamMap H))
          (sheafClass (pullAlong G T)) =
        pullbackClass (Prestack.prod.map (𝟙 S) (ClassicalPrestack.deRhamMap (H.comp G)))
          (sheafClass T) := fun G => by
    refine (congrArg _ (Prestack.pullbackClass_sheafClass _ T).symm).trans ?_
    exact (Prestack.pullbackClass_pullbackClass _ _ _).trans (congrArg (fun g => pullbackClass g _)
      ((Prestack.prod.map_map _ _ _ _).trans (congrArg₂ Prestack.prod.map (Category.id_comp _)
        (ClassicalPrestack.deRhamMap_comp H G).symm)))
  have h := (congrArg (pullbackClass (Prestack.prod.map (𝟙 S) (ClassicalPrestack.deRhamMap H)))
    (Prestack.sheafClass_eq_mul_iff.2
      ((isMultiplicativeBundle_iff (Prestack.isSymmetricMonoidal_qcoh _)).1 hT))).trans
    (map_mul _ _ _)
  rw [hp, hp, hp] at h
  exact h.trans (congrArg₂ (fun G G' => pullbackClass (Prestack.prod.map (𝟙 S)
      (ClassicalPrestack.deRhamMap G)) (sheafClass T) *
    pullbackClass (Prestack.prod.map (𝟙 S) (ClassicalPrestack.deRhamMap G')) (sheafClass T))
    (ClassicalPrestack.prodLift_comp_fiberProductFst F F')
    (ClassicalPrestack.prodLift_comp_fiberProductSnd F F'))

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- A composite through the point, regrouped. -/
private theorem comp_regroup {C : Type*} [Category* C] {A B S P Q R D : C} {s : A ⟶ B} {f : A ⟶ S}
    {t : B ⟶ P} {t' : S ⟶ P} {b : P ⟶ Q} {g : Q ⟶ R} {h : R ⟶ D} (e : f ≫ t' = s ≫ t) :
    s ≫ (t ≫ b) ≫ g ≫ h = f ≫ t' ≫ (b ≫ g) ≫ h := by
  rw [← Category.assoc f, e]
  simp only [Category.assoc]

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- A bundle trivial at the image of a point is trivial along the constant family at it. -/
theorem pullbackClass_constant_eq_one {S : Prestack k}
    {T : (Prestack.QCoh (Prestack.prod S (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌}
    (hfx : pullbackClass (Prestack.prod.lift (𝟙 S) (Prestack.toPoint S ≫
        (BasePoint.baseSection k ≫ ClassicalPrestack.deRhamMap (schemePrestackMap x)) ≫
          ClassicalPrestack.deRhamMap f)) (sheafClass T) = 1)
    (V : Over (Spec (CommRingCat.of k))) :
    pullbackClass (Prestack.prod.map (𝟙 S)
        (ClassicalPrestack.deRhamMap (BasedFunctor.comp (schemePrestackMap (toUnit V))
          (BasedFunctor.comp (schemePrestackMap x) f))))
        (sheafClass T) = 1 := by
  have e : Prestack.prod.map (𝟙 S)
      (ClassicalPrestack.deRhamMap (BasedFunctor.comp (schemePrestackMap (toUnit V))
        (BasedFunctor.comp (schemePrestackMap x) f))) =
      Prestack.prod.fst S (schemePrestack V).deRham ≫ Prestack.prod.lift (𝟙 S)
        (Prestack.toPoint S ≫
          (BasePoint.baseSection k ≫ ClassicalPrestack.deRhamMap (schemePrestackMap x)) ≫
            ClassicalPrestack.deRhamMap f) := by
    have h₁ : ClassicalPrestack.deRhamMap (schemePrestackMap (toUnit V)) =
        Prestack.toPoint (schemePrestack V).deRham ≫ BasePoint.baseSection k :=
      schemeDeRham_point_hom_ext _ _
    refine Prestack.prod.hom_ext ?_ ?_
    · refine (Prestack.prod.map_fst _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      rw [Prestack.prod.lift_fst]
    · refine (Prestack.prod.map_snd _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      rw [Prestack.prod.lift_snd]
      refine (congrArg (_ ≫ ·) ((ClassicalPrestack.deRhamMap_comp _ _).trans (congrArg₂ (· ≫ ·) h₁
        (ClassicalPrestack.deRhamMap_comp _ _)))).trans ?_
      exact comp_regroup (Prestack.toPoint_ext _ _)
  rw [e, ← Prestack.pullbackClass_pullbackClass, hfx, map_one]

/-- **The atlas of degree `d` is the translate of that of degree zero**: a multiplicative bundle
trivial at the image of the base point has the same class along both. -/
theorem IsUniversal.exists_atlasTranslation (hf : HasPointValues f) (hm : HasTensorValues m)
    {r : (picardDegreeFunctor x 0).RepresentableBy A} {L₀ : (X ⊗ A).left.LineBundle}
    (hL₀ : IsUniversal r L₀) (d : ℤ) :
    ∃ (rd : (picardDegreeFunctor x d).RepresentableBy A) (Ld : (X ⊗ A).left.LineBundle)
      (hLd : IsUniversal rd Ld), ∀ (Q : Prestack k)
      (T : (Prestack.QCoh (Prestack.prod Q (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌),
      Prestack.IsLineBundle _ T → IsMultiplicativeBundle m T →
      pullbackClass (Prestack.prod.lift (𝟙 Q) (Prestack.toPoint Q ≫
        (BasePoint.baseSection k ≫ ClassicalPrestack.deRhamMap (schemePrestackMap x)) ≫
          ClassicalPrestack.deRhamMap f)) (sheafClass T) = 1 →
      pullbackClass (Prestack.prod.map (𝟙 Q)
          ((ClassicalPrestack.deRhamMap (degreeAtlas Ld hLd.hasFibreDegree) :
            pointsDeRham A ⟶ _) ≫ ClassicalPrestack.deRhamMap (degreePieceι X d)))
            (sheafClass T) =
        pullbackClass (Prestack.prod.map (𝟙 Q)
          ((ClassicalPrestack.deRhamMap (degreeAtlas L₀ hL₀.hasFibreDegree) :
            pointsDeRham A ⟶ _) ≫ ClassicalPrestack.deRhamMap (degreePieceι X 0)))
            (sheafClass T) := by
  let I := Autoduality.graphIdealClass x
  have hmult : ∀ n : ℤ, ∃ D : (X ⊗ 𝟙_ (Over (Spec (CommRingCat.of k)))).left.LineBundle,
      HasFibreDegree D.1 n ∧ Scheme.LineClass.mk D.1 D.2 = I ^ (-n) := fun n => by
    obtain ⟨L, hL, hc, hd⟩ := (Autoduality.isDegreeClass_graphIdealClass x).zpow (-n)
    rw [neg_mul_neg, mul_one] at hd
    exact ⟨⟨L, hL⟩, hd, hc⟩
  choose D hD hDc using hmult
  choose rn Ln hLn hLc using fun n => hL₀.exists_translate (hD n) (zero_add n).symm
  refine ⟨rn d, Ln d, hLn d, fun Q T _ hmul hfx => ?_⟩
  have := IsAbelianVariety.isIntegral A
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  -- the classes at the points
  have hclass : ∀ n z,
      classAt (BasedFunctor.comp (degreeAtlas (Ln n) (hLn n).hasFibreDegree) (degreePieceι X n)) z =
        along (X ◁ z.2) (Scheme.LineClass.mk L₀.1 L₀.2) *
          along (X ◁ (z.2 ≫ toUnit A)) (I ^ (-n)) := fun n z => by
    rw [classAt_degreeAtlas_comp, hLc, Scheme.LineClass.along_mul, along_along, hDc]
    exact congrArg (fun g => _ * along g (I ^ (-n))) (MonoidalCategory.whiskerLeft_comp X _ _).symm
  have hstep : ∀ n,
      pullbackClass (Prestack.prod.map (𝟙 Q) (ClassicalPrestack.deRhamMap
          (BasedFunctor.comp (degreeAtlas (Ln (n + 1)) (hLn (n + 1)).hasFibreDegree)
            (degreePieceι X (n + 1))))) (sheafClass T) =
        pullbackClass (Prestack.prod.map (𝟙 Q) (ClassicalPrestack.deRhamMap
          (BasedFunctor.comp (degreeAtlas (Ln n) (hLn n).hasFibreDegree) (degreePieceι X n))))
          (sheafClass T) := fun n => by
    let F := BasedFunctor.comp (degreeAtlas (Ln n) (hLn n).hasFibreDegree) (degreePieceι X n)
    let F₁ := BasedFunctor.comp (schemePrestackMap (toUnit A))
      (BasedFunctor.comp (schemePrestackMap x) f)
    let G' := BasedFunctor.comp (degreeAtlas (Ln (n + 1)) (hLn (n + 1)).hasFibreDegree)
      (degreePieceι X (n + 1))
    refine ((pullbackClass_eq_of_classAt_eq (x := x)
      (G := BasedFunctor.comp (ClassicalPrestack.prodLift F F₁) m) (G' := G') (fun z _ => ?_)
      (fun z => isTrivialised_degreeAtlas_comp (hLn (n + 1)).hasFibreDegree
        (hLn (n + 1)).trivial_along.some z) (sheafClass T)).symm.trans
      (pullbackClass_prodLift_comp hmul F F₁)).trans
      ((congrArg (_ * ·) (pullbackClass_constant_eq_one hfx A)).trans (mul_one _))
    rw [classAt_prodLift_comp hm, hclass, hclass, classAt_constant hf, neg_add, zpow_add,
      zpow_neg_one]
    have key : ∀ {S T : Over (Spec (CommRingCat.of k))} (g : S ⟶ T) (l : S.left.LineClass)
        (a b : T.left.LineClass), l * along g a * (along g b)⁻¹ = l * along g (a * b⁻¹) :=
      fun g l a b => (mul_assoc _ _ _).trans
        (congrArg (l * ·) (((Scheme.LineClass.along_mul g a b⁻¹).trans
          (congrArg (along g a * ·) (map_inv (Scheme.LineClass.pullback g.left) b))).symm))
    exact key _ _ _ _
  have hzero : pullbackClass (Prestack.prod.map (𝟙 Q) (ClassicalPrestack.deRhamMap
        (BasedFunctor.comp (degreeAtlas (Ln 0) (hLn 0).hasFibreDegree) (degreePieceι X 0))))
        (sheafClass T) =
      pullbackClass (Prestack.prod.map (𝟙 Q) (ClassicalPrestack.deRhamMap
        (BasedFunctor.comp (degreeAtlas L₀ hL₀.hasFibreDegree) (degreePieceι X 0))))
        (sheafClass T) := by
    refine pullbackClass_eq_of_classAt_eq (x := x)
      (G := BasedFunctor.comp (degreeAtlas (Ln 0) (hLn 0).hasFibreDegree) (degreePieceι X 0))
      (G' := BasedFunctor.comp (degreeAtlas L₀ hL₀.hasFibreDegree) (degreePieceι X 0))
      (fun z _ => ?_) (fun z => isTrivialised_degreeAtlas_comp hL₀.hasFibreDegree
        hL₀.trivial_along.some z) (sheafClass T)
    rw [hclass, classAt_degreeAtlas_comp, neg_zero, zpow_zero]
    exact (congrArg (_ * ·) (map_one (Scheme.LineClass.pullback _))).trans (mul_one _)
  have hall : pullbackClass (Prestack.prod.map (𝟙 Q) (ClassicalPrestack.deRhamMap
        (BasedFunctor.comp (degreeAtlas (Ln d) (hLn d).hasFibreDegree) (degreePieceι X d))))
        (sheafClass T) =
      pullbackClass (Prestack.prod.map (𝟙 Q) (ClassicalPrestack.deRhamMap
        (BasedFunctor.comp (degreeAtlas L₀ hL₀.hasFibreDegree) (degreePieceι X 0))))
        (sheafClass T) := by
    induction d using Int.induction_on with
    | zero => exact hzero
    | succ n ih => exact (hstep _).trans ih
    | pred n ih =>
      refine Eq.trans ?_ ih
      have h := hstep (-(n : ℤ) - 1)
      rw [sub_add_cancel] at h
      exact h.symm
  exact ((congrArg (fun g => pullbackClass (Prestack.prod.map (𝟙 Q) g) (sheafClass T))
    (ClassicalPrestack.deRhamMap_comp _ _)).symm.trans hall).trans
      (congrArg (fun g => pullbackClass (Prestack.prod.map (𝟙 Q) g) (sheafClass T))
        (ClassicalPrestack.deRhamMap_comp _ _))

end LanglandsSpectral.RK1

end
