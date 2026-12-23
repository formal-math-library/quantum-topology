import Canon.Lemmas.DerivedGeometry.IndProper.AdjointableDescent
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.ClassicalSurjectionDetect
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.FiniteSlice

/-!
# Left adjoints for crystals on a prestack in groupoids with a finite cover

Let a morphism `W ⟶ S`, where `S_dR` is that of the points of a reduced algebra `R` of finite
type, have a point `c` whose algebra is finite over `R`.  Suppose that over each field point of
`R`, after an extension, every point of `W` receives smooth locally a morphism from `c`, and that
the morphisms from `c` and from a point of finite type have finite reduced pushouts.  Then the de
Rham map of `W ⟶ S` is universally left adjointable.

## Main results

* `LanglandsSpectral.isUniversallyLeftAdjointable_deRhamMap_of_finite_cover`
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite InfinityCat AlgebraicGeometry DerivedGeometry

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] {W S : ClassicalPrestack k} {R : CommAlgCat.{u} k}

omit [CharZero k] in
/-- Points of an algebra of finite type descend to finitely generated subalgebras. -/
theorem exists_coyoneda_descended (hR : Algebra.FiniteType k R) (A : CommAlgCat.{u} k)
    [IsReduced A] (b : (coyoneda.obj (op R)).obj A) :
    ∃ (B : ReducedPoints.FGSubalgebra A) (c : (coyoneda.obj (op R)).obj (CommAlgCat.of k B.1)),
      (coyoneda.obj (op R)).map (CommAlgCat.ofHom B.1.val) c = b := by
  let f : R →ₐ[k] A := CommAlgCat.Hom.hom (b : R ⟶ A)
  exact ⟨⟨f.range, Algebra.map_top f ▸ hR.out.map f⟩, CommAlgCat.ofHom f.rangeRestrict, rfl⟩

omit [CharZero k] in
/-- A pushout of morphisms out of `c` and `x` on reduced algebras gives an initial point of the
slice of `pointsTo c` at `x`. -/
theorem exists_initial_sliceTotal_pointsTo {c x y : W.obj} (f : c ⟶ y) (g : x ⟶ y)
    (hy : ∀ y' : W.obj, IsReduced (W.p.obj y') → ∀ (f' : c ⟶ y') (g' : x ⟶ y'),
      ∃! χ : y ⟶ y', f ≫ χ = f' ∧ g ≫ χ = g')
    (hg : (W.p.map g).hom.toRingHom.Finite) :
    ∃ z : (sliceTotal (pointsTo c) x).obj,
      (∀ z' : (sliceTotal (pointsTo c) x).obj, IsReduced ((sliceTotal (pointsTo c) x).p.obj z') →
        Nonempty (z ⟶ z') ∧ Subsingleton (z ⟶ z')) ∧
      (W.p.map z.2).hom.toRingHom.Finite := by
  let a : (coyoneda.obj (op (W.p.obj c))).Elements := ⟨W.p.obj y, W.p.map f⟩
  obtain ⟨θ, ⟨hθ, hfθ⟩, -⟩ := ClassicalPrestack.existsUnique_factor W f (pointLiftHom c a)
    (eqToHom (obj_pointLift c a).symm) (map_pointLiftHom c a).symm
  let z : (sliceTotal (pointsTo c) x).obj :=
    (⟨a, g ≫ θ⟩ : ((pointsTo c).toFunctor ⋙ coyoneda.obj (op x)).Elements)
  refine ⟨z, fun z' hz' => ?_, ?_⟩
  · obtain ⟨b, h⟩ := z'
    have hb : IsReduced (W.p.obj (pointLift c b)) :=
      (obj_pointLift c b).symm ▸ (show IsReduced b.1 from hz')
    obtain ⟨χ, ⟨hfχ, hgχ⟩, hχ⟩ := hy _ hb (pointLiftHom c b) (h : x ⟶ pointLift c b)
    let φ : a ⟶ b := CategoryOfElements.homMk a b (W.p.map χ ≫ eqToHom (obj_pointLift c b)) (by
      change W.p.map f ≫ W.p.map χ ≫ eqToHom _ = b.2
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((W.p.map_comp _ _).symm.trans
        ((congrArg W.p.map hfχ).trans (map_pointLiftHom c b)))).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (Category.comp_id _)))))
    have key : ∀ ψ : a ⟶ b, θ ≫ (existsUnique_pointLiftMap c ψ).choose =
        χ ↔ ψ.1 = W.p.map χ ≫ eqToHom (obj_pointLift c b) := fun ψ => by
      obtain ⟨h₁, h₂⟩ := (existsUnique_pointLiftMap c ψ).choose_spec.1
      have hm : W.p.map (θ ≫ (existsUnique_pointLiftMap c ψ).choose) =
          ψ.1 ≫ eqToHom (obj_pointLift c b).symm := by
        rw [W.p.map_comp, hθ, h₁]
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (eqToHom_trans _ _)).trans
          (Category.id_comp _))
      refine ⟨fun e => ?_, fun e => ?_⟩
      · rw [← e, hm]
        exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans
          (Category.comp_id _))).symm
      · obtain ⟨w, -, hw⟩ := ClassicalPrestack.existsUnique_factor W f (pointLiftHom c b)
          (W.p.map χ) ((W.p.map_comp _ _).symm.trans (congrArg W.p.map hfχ))
        refine (hw _ ⟨?_, ?_⟩).trans (hw χ ⟨rfl, hfχ⟩).symm
        · rw [hm, e]
          exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans
            (Category.comp_id _))
        · rw [reassoc_of% hfθ, h₂]
    refine ⟨⟨CategoryOfElements.homMk _ _ φ ?_⟩, ⟨fun u₁ u₂ => ?_⟩⟩
    · change (g ≫ θ) ≫ (existsUnique_pointLiftMap c φ).choose = h
      rw [Category.assoc, (key φ).2 rfl, hgχ]
    · refine CategoryOfElements.ext _ _ _ (CategoryOfElements.ext _ _ _ ?_)
      have hu : ∀ u : z ⟶ (⟨b, h⟩ : (sliceTotal (pointsTo c) x).obj),
          u.1.1 = W.p.map χ ≫ eqToHom (obj_pointLift c b) := fun u => (key u.1).1 (hχ _ ⟨by
        rw [reassoc_of% hfθ, (existsUnique_pointLiftMap c u.1).choose_spec.1.2],
        (Category.assoc _ _ _).symm.trans u.2⟩)
      exact (hu u₁).trans (hu u₂).symm
  · change (W.p.map (g ≫ θ)).hom.toRingHom.Finite
    rw [W.p.map_comp, hθ]
    exact RingHom.Finite.comp (RingHom.Finite.of_surjective _
      (ConcreteCategory.bijective_of_isIso (eqToHom (obj_pointLift c a).symm)).2) hg

/-- **A finite cover**: a morphism to the points of a reduced algebra of finite type with a point
finite over it that reaches smooth locally all points over extensions of each field point, and
has finite pushouts with points of finite type on reduced algebras, has universally left
adjointable de Rham map. -/
theorem isUniversallyLeftAdjointable_deRhamMap_of_finite_cover (hR : Algebra.FiniteType k R)
    (hR' : IsReduced R) (F : W.toBasedCategory ⥤ᵇ S.toBasedCategory)
    (q : S.toBasedCategory ⥤ᵇ (ClassicalPrestack.ofFunctor (coyoneda.obj (op R))).toBasedCategory)
    (hq : Prestack.IsPointwiseEquivalence (ClassicalPrestack.deRhamMap q)) (c : W.obj)
    (hc : (ClassicalPrestack.valueAt (F.comp q) c : R ⟶ W.p.obj c).hom.toRingHom.Finite)
    (hpush : ∀ x : W.obj, IsReduced (W.p.obj x) → ∃ x₀ : W.obj, Nonempty (x₀ ⟶ x) ∧
      Algebra.FiniteType k (W.p.obj x₀) ∧ IsReduced (W.p.obj x₀) ∧
        ∃ (y : W.obj) (f : c ⟶ y) (g : x₀ ⟶ y), (W.p.map g).hom.toRingHom.Finite ∧
          ∀ y' : W.obj, IsReduced (W.p.obj y') → ∀ (f' : c ⟶ y') (g' : x₀ ⟶ y'),
            ∃! χ : y ⟶ y', f ≫ χ = f' ∧ g ≫ χ = g')
    (hreach : ∀ (L : Type u) [Field L] [Algebra k L] (φ : R ⟶ CommAlgCat.of k L),
      ∃ (L' : Type u) (_ : Field L') (_ : Algebra k L') (γ : L →ₐ[k] L'),
        ∀ (x : W.obj) (ι : CommAlgCat.of k L' ⟶ W.p.obj x), IsReduced (W.p.obj x) →
          φ ≫ CommAlgCat.ofHom γ ≫ ι = (ClassicalPrestack.valueAt (F.comp q) x : R ⟶ W.p.obj x) →
          ∀ P : PrimeSpectrum (W.p.obj x), ∃ (b : W.obj) (m : x ⟶ b), Nonempty (c ⟶ b) ∧
            (W.p.map m).hom.toRingHom.Smooth ∧
              P ∈ Set.range (PrimeSpectrum.comap (W.p.map m).hom.toRingHom)) :
    Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap F) := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  obtain ⟨_, _, _, _, _, _, _, _, _, _, -⟩ := Prestack.exists_triangulated_qcohHo (k := k)
  let g := pointsTo c
  have hU : Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap g) :=
    isUniversallyLeftAdjointable_deRhamMap_of_slices g fun x hx => by
      obtain ⟨x₀, hx₀, h₀, h₀', y, f, g', hg', hy⟩ := hpush x hx
      obtain ⟨z, hz, hfin⟩ := exists_initial_sliceTotal_pointsTo f g' hy hg'
      exact ⟨x₀, hx₀, isUniversallyLeftAdjointable_deRhamMap_sliceMap_of_finite g x₀ h₀ h₀' z hz
        hfin⟩
  have hgF : Prestack.IsUniversallyLeftAdjointable
      (ClassicalPrestack.deRhamMap g ≫ ClassicalPrestack.deRhamMap F) := by
    have H := isUniversallyLeftAdjointable_deRhamMap_coyoneda hR hR' _ hc
    change Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap
      (ClassicalPrestack.ofFunctorMap _)) at H
    rw [← pointsTo_comp_eq c (F.comp q)] at H
    exact H.of_square (Prestack.isPointwiseEquivalence_id _) hq (Category.id_comp _)
  refine Prestack.IsUniversallyLeftAdjointable.of_forall_comp
    (ι₀ := PUnit.{u + 1}) (W := fun _ => _) (g := fun _ => ClassicalPrestack.deRhamMap g)
    (fun _ A t => hU.isLeftAdjointableAt_field _) (fun A t M hM => ?_) fun _ => hgF
  refine isZero_of_classical_pullback (g := g) (fun B _ b => exists_coyoneda_descended hR B b)
    (F.comp q) (fun L _ _ φ => ?_) (fun T => Prestack.isStableCategory_qcoh T)
    (fun T => (Prestack.qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj k)
      exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
      exists_adjunction_baseChange T).2.2) M (hM PUnit.unit)
  obtain ⟨L', _, _, γ, hγ⟩ := hreach L φ
  refine ⟨L', inferInstance, inferInstance, γ, fun x B ι hx hred P => ?_⟩
  obtain ⟨hB, hval⟩ : ∃ hB : B = W.p.obj x,
      (ClassicalPrestack.valueAt (F.comp q) x : R ⟶ W.p.obj x) =
        (φ ≫ CommAlgCat.ofHom γ) ≫ ι ≫ eqToHom hB := by
    have key : ∀ (a : (coyoneda.obj (op R)).Elements) {T : CommAlgCat.{u} k} (h : a.1 = T)
        (e : (coyoneda.obj (op R)).obj B), a = ⟨B, e⟩ → ∃ h' : B = T,
          (a.2 : R ⟶ a.1) ≫ eqToHom h = (e : R ⟶ B) ≫ eqToHom h' := by
      rintro _ T h e rfl
      exact ⟨h, rfl⟩
    obtain ⟨h', he⟩ := key _ ((F.comp q).w_obj x) _ hx
    exact ⟨h', he.trans (Category.assoc _ _ _)⟩
  obtain ⟨b, m, ⟨n⟩, hm, hP⟩ := hγ x (ι ≫ eqToHom hB) hred
    ((Category.assoc _ _ _).symm.trans hval.symm) P
  let a : (coyoneda.obj (op (W.p.obj c))).Elements := ⟨W.p.obj b, W.p.map n⟩
  obtain ⟨χ, -, -⟩ := ClassicalPrestack.existsUnique_factor W (pointLiftHom c a) n
    (eqToHom (obj_pointLift c a)) (by
      rw [map_pointLiftHom, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id])
  exact ⟨a, b, m, ⟨χ⟩, hm, hP⟩

end LanglandsSpectral
