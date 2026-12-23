import Canon.ClassicalLanglands.IndScheme
import Canon.Lemmas.DerivedGeometry.IndProper.IndSchemeStages
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.FiniteSlice

/-!
# Ind-projective functors of points over an algebra of finite type

A functor on algebras that is ind-projective over the spectrum of a reduced algebra of finite type
is in bijection with the points of a filtered colimit of schemes projective over it.  The map of
this colimit to the points of the algebra has universally left adjointable de Rham map, and its
points over reduced algebras come from subalgebras of finite type.

## Main results

* `LanglandsSpectral.exists_points_of_isIndProjectiveOnAlgebras`
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedGeometry InfinityCat SSet

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- Projective maps are proper. -/
theorem isProper_of_isProjectiveOver {Z Y : Over (Spec (CommRingCat.of k))} {q : Z ⟶ Y}
    (hq : IsProjectiveOver q) : IsProper q.left := by
  obtain ⟨n, i, hi, hiq⟩ := hq
  rw [← hiq]
  infer_instance

omit [CharZero k] in
/-- A map of schemes over a field is determined by its values on points in algebras. -/
theorem eq_of_schemePoints_map_eq {Z Y : Over (Spec (CommRingCat.of k))} {f g : Z ⟶ Y}
    (h : (Scheme.schemePoints (CommRingCat.of k)).map f =
      (Scheme.schemePoints (CommRingCat.of k)).map g) : f = g := by
  let 𝒰 := Z.left.affineOpenCover
  refine Over.OverMorphism.ext (Scheme.Cover.hom_ext 𝒰.openCover _ _ fun i => ?_)
  let : Algebra k (𝒰.X i) := (Spec.preimage (𝒰.f i ≫ Z.hom)).hom.toAlgebra
  let x : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k (𝒰.X i))) ⟶ Z :=
    Over.homMk (𝒰.f i) (Spec.map_preimage _).symm
  exact congrArg CommaMorphism.left
    (ConcreteCategory.congr_hom (NatTrans.congr_app h (CommAlgCat.of k (𝒰.X i))) x)

/-- The functor of points of a functor ind-projective over the spectrum of a reduced algebra of
finite type, with universally left adjointable de Rham map to the points of the algebra. -/
theorem exists_points_of_isIndProjectiveOnAlgebras {R : CommAlgCat.{u} k}
    (hR : Algebra.FiniteType k R) (hR' : IsReduced R)
    {F : CommAlgCat.{u} k ⥤ Type (u + 1)}
    (p : F ⟶ (Scheme.schemePoints (CommRingCat.of k)).obj
      ((algSpec (CommRingCat.of k)).obj (op R)) ⋙ uliftFunctor.{u + 1})
    (hp : IsIndProjectiveOnAlgebras.{u, u + 1} (k := CommRingCat.of k) (F := F) p) :
    ∃ (G : CommAlgCat.{u} k ⥤ Type u) (π : G ⟶ coyoneda.obj (op R))
      (θ : ∀ A, F.obj A ≃ G.obj A),
      (∀ {A B : CommAlgCat.{u} k} (g : A ⟶ B) (a : F.obj A),
        θ B (F.map g a) = G.map g (θ A a)) ∧
      (∀ (A : CommAlgCat.{u} k) (a : F.obj A),
        π.app A (θ A a) = (coyonedaIsoSchemePoints R).inv.app A (p.app A a).down) ∧
      Prestack.IsUniversallyLeftAdjointable ((functorDeRham k).map π) ∧
      ∀ (A : CommAlgCat.{u} k), IsReduced A → ∀ a : F.obj A,
        ∃ (B : CommAlgCat.{u} k) (g : B ⟶ A) (b : F.obj B),
          Algebra.FiniteType k B ∧ IsReduced B ∧ F.map g b = a := by
  obtain ⟨J, _, _, Z, ι, hι, hproj⟩ := hp
  choose q hq hqι using hproj
  let h := Scheme.schemePoints (CommRingCat.of k)
  let G := colimit (Z ⋙ h)
  let η : Z ⟶ (Functor.const J).obj ((algSpec (CommRingCat.of k)).obj (op R)) :=
    { app := q
      naturality := fun i j f => by
        have hw : Functor.whiskerRight (h.map (Z.map f ≫ q j)) uliftFunctor.{u + 1} =
            Functor.whiskerRight (h.map (q i)) uliftFunctor.{u + 1} := by
          rw [h.map_comp, Functor.whiskerRight_comp, hqι, ← Category.assoc, hι.naturality, ← hqι]
        refine Eq.trans (eq_of_schemePoints_map_eq ?_) (Category.comp_id _).symm
        ext B x
        exact congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hw B) ⟨x⟩) }
  let π' : G ⟶ h.obj ((algSpec (CommRingCat.of k)).obj (op R)) :=
    colimit.desc (Z ⋙ h) (h.mapCocone (Cocone.mk _ η))
  have : IsNoetherianRing k := inferInstance
  have hfp : ∀ c, LocallyOfFinitePresentation (Z.obj c).hom := fun c =>
    ReducedPoints.locallyOfFinitePresentation_of_isProper (R := ⟨R, hR, hR'⟩) (q c)
      (isProper_of_isProjectiveOver (hq c))
  -- the bijection with the colimit
  have hcomp : ∀ {A : CommAlgCat.{u} k} {i j : J} (z : ((h.obj (Z.obj i)) ⋙ uliftFunctor).obj A)
      (z' : ((h.obj (Z.obj j)) ⋙ uliftFunctor).obj A), (ι i).app A z = (ι j).app A z' →
        (colimit.ι (Z ⋙ h) i).app A z.down = (colimit.ι (Z ⋙ h) j).app A z'.down := by
    intro A i j z z' e
    let l := IsFiltered.max i j
    have tr : ∀ {a : J} (f : a ⟶ l) (w : ((h.obj (Z.obj a)) ⋙ uliftFunctor).obj A),
        (ι l).app A ⟨(h.map (Z.map f)).app A w.down⟩ = (ι a).app A w ∧
        (colimit.ι (Z ⋙ h) l).app A ((h.map (Z.map f)).app A w.down) =
          (colimit.ι (Z ⋙ h) a).app A w.down := fun f w =>
      ⟨ConcreteCategory.congr_hom (NatTrans.congr_app (hι.naturality f) A) w,
        ConcreteCategory.congr_hom (NatTrans.congr_app (colimit.w (Z ⋙ h) f) A) w.down⟩
    rw [← (tr (IsFiltered.leftToMax i j) z).1, ← (tr (IsFiltered.rightToMax i j) z').1] at e
    rw [← (tr (IsFiltered.leftToMax i j) z).2, ← (tr (IsFiltered.rightToMax i j) z').2]
    exact congrArg ((colimit.ι (Z ⋙ h) l).app A) (congrArg ULift.down (hι.injective l A e))
  choose jj zz hzz using fun A x => hι.exists_preimage A x
  let θ₀ : ∀ A, F.obj A → G.obj A := fun A x => (colimit.ι (Z ⋙ h) (jj A x)).app A (zz A x).down
  have hθ : ∀ {A : CommAlgCat.{u} k} (j : J) (z : ((h.obj (Z.obj j)) ⋙ uliftFunctor).obj A),
      θ₀ A ((ι j).app A z) = (colimit.ι (Z ⋙ h) j).app A z.down := fun j z =>
    hcomp _ _ (hzz _ _)
  have hbij : ∀ A, Function.Bijective (θ₀ A) := fun A => by
    refine ⟨fun x y e => ?_, fun y => ?_⟩
    · let l := IsFiltered.max (jj A x) (jj A y)
      let zx : ((h.obj (Z.obj l)) ⋙ uliftFunctor).obj A :=
        ⟨(h.map (Z.map (IsFiltered.leftToMax (jj A x) (jj A y)))).app A (zz A x).down⟩
      let zy : ((h.obj (Z.obj l)) ⋙ uliftFunctor).obj A :=
        ⟨(h.map (Z.map (IsFiltered.rightToMax (jj A x) (jj A y)))).app A (zz A y).down⟩
      have hx : (ι l).app A zx = x := (ConcreteCategory.congr_hom
        (NatTrans.congr_app (hι.naturality _) A) (zz A x)).trans (hzz A x)
      have hy : (ι l).app A zy = y := (ConcreteCategory.congr_hom
        (NatTrans.congr_app (hι.naturality _) A) (zz A y)).trans (hzz A y)
      rw [← hx, ← hy] at e ⊢
      rw [hθ, hθ] at e
      exact congrArg _ (ULift.down_injective
        (Scheme.injective_colimit_ι Z (fun {a b} α => hι.isClosedImmersion α) l A e))
    · obtain ⟨j, z, rfl⟩ := Types.jointly_surjective_of_isColimit
        (Scheme.isColimitColimitPoints Z A) y
      exact ⟨(ι j).app A ⟨z⟩, hθ j ⟨z⟩⟩
  have hnat : ∀ {A B : CommAlgCat.{u} k} (g : A ⟶ B) (a : F.obj A),
      θ₀ B (F.map g a) = G.map g (θ₀ A a) := fun {A B} g a => by
    have h₁ : F.map g a = (ι (jj A a)).app B ⟨(h.obj (Z.obj (jj A a))).map g (zz A a).down⟩ := by
      conv_lhs => rw [← hzz A a]
      exact (NatTrans.naturality_apply (ι (jj A a)) g (zz A a)).symm
    refine (congrArg (θ₀ B) h₁).trans ((hθ _ _).trans ?_)
    exact NatTrans.naturality_apply (colimit.ι (Z ⋙ h) (jj A a)) g (zz A a).down
  refine ⟨G, π' ≫ (coyonedaIsoSchemePoints R).inv, fun A => Equiv.ofBijective _ (hbij A), hnat,
    fun A a => ?_, ?_, fun A hA a => ?_⟩
  · change (coyonedaIsoSchemePoints R).inv.app A (π'.app A (θ₀ A a)) = _
    refine congrArg _ ?_
    have h₁ := congrArg ULift.down (ConcreteCategory.congr_hom
      (NatTrans.congr_app (hqι (jj A a)) A) (zz A a))
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (colimit.ι_desc (h.mapCocone (Cocone.mk _ η)) (jj A a)) A) (zz A a).down).trans ?_
    refine Eq.trans h₁ (congrArg (fun x => (p.app A x).down) (hzz A a))
  · have := quasicategory_dgAlgebra k
    have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
    have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
    obtain ⟨_, _, _, _, _, _, _, _, _, _, -⟩ := Prestack.exists_triangulated_qcohHo (k := k)
    have U := Prestack.isUniversallyLeftAdjointable_functorDeRham_desc Z
      (isCoCartesianFamily_moduleFamilyProj k)
      (fun X' V' φ hφ U' g => hφ.isLeftAdjointableAt_field g)
      (fun R' X q hq => isUniversallyLeftAdjointable_functorDeRham_of_isProper R' X q hq)
      (fun {a b} α => hι.isClosedImmersion α) (R := ⟨R, hR, hR'⟩) η
      (fun a => isProper_of_isProjectiveOver (hq a))
    exact U.of_square (Prestack.isPointwiseEquivalence_id _)
      (isPointwiseEquivalence_functorDeRham_coyonedaIsoSchemePoints R) (by
        rw [Category.id_comp, ← Functor.map_comp, Category.assoc, Iso.inv_hom_id,
          Category.comp_id])
  · have : IsReduced A := hA
    obtain ⟨S, b, hb⟩ := Scheme.exists_subalgebra_colimit_point Z (θ₀ A a)
    obtain ⟨b', rfl⟩ := (hbij (CommAlgCat.of k S.1)).2 b
    exact ⟨_, CommAlgCat.ofHom S.1.val, b', ReducedPoints.finiteType_diagram _ S,
      ReducedPoints.isReduced_diagram _ S, (hbij A).1 ((hnat _ b').trans hb)⟩

end LanglandsSpectral
