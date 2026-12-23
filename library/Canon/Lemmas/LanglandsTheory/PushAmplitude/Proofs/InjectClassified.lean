import Canon.Lemmas.LanglandsTheory.FibreStages.Proofs.PresentedStages
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.ClassifiedAdjointable
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.ClassifiedDetect
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.ClassifiedSections
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.FibreDimPush
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.InjectFamilies

/-!
# Sections of a classified prestack inject in the top degree of the push

Let a prestack over the points of a domain `R` of dimension at most one be classified by a functor
presented by schemes projective over `Spec R`, and let finitely many sections differ at every
rational point.  If every family over a domain of finite type has an open part where the values of a
crystal off the sections vanish above `m - 2 r`, while its subfamilies of pairwise non-isomorphic
points over one point of `R` have dimension at most `r`, then in degree `m` the restrictions to the
sections inject into the push at every field point.  Without values off the sections they give the
whole push.

See more: Mirković and Vilonen (2007), Lemma 4.4.

## Main results

* `LanglandsTheory.classifiedProjection`: the map to the de Rham prestack of `Spec R`;
* `LanglandsTheory.classifiedSection`: a section of it;
* `LanglandsTheory.exists_stratum_of_classified`: the strata of a stage;
* `LanglandsTheory.injective_top_of_classified`: injectivity in the top degree;
* `LanglandsTheory.bijective_sum_of_classified`: the crystals concentrated on the sections.
-/

universe v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite SSet
  AlgebraicGeometry DerivedGeometry InfinityCat InfinityFoundations LanglandsSpectral

noncomputable section

namespace LanglandsTheory

open DerivedGeometry.Prestack Kashiwara

variable {k : Type u} [Field k] [CharZero k] {R : CommAlgCat.{u} k} {W : ClassicalPrestack k}

/-- The map to the de Rham prestack of `Spec R` of a prestack over the points of `R`. -/
abbrev classifiedProjection
    (P : W.toBasedCategory ⥤ᵇ (ClassicalPrestack.ofFunctor (coyoneda.obj (op R))).toBasedCategory) :
    W.deRham ⟶ (schemeDeRham k).obj ((algSpec (CommRingCat.of k)).obj (op R)) :=
  ClassicalPrestack.deRhamMap P ≫ (functorDeRham k).map (coyonedaIsoSchemePoints R).hom

/-- A section of the prestack as a map from the de Rham prestack of `Spec R`. -/
abbrev classifiedSection
    (G : (ClassicalPrestack.ofFunctor (coyoneda.obj (op R))).toBasedCategory ⥤ᵇ W.toBasedCategory) :
    (schemeDeRham k).obj ((algSpec (CommRingCat.of k)).obj (op R)) ⟶ W.deRham :=
  (functorDeRham k).map (coyonedaIsoSchemePoints R).inv ≫ ClassicalPrestack.deRhamMap G

omit [CharZero k] in
/-- A point over a field off a cut-out locus receives no point over a field from it. -/
theorem isEmpty_hom_of_mem_avoiding {S O : Set W.obj} (h : CutOut W S O) {b z : W.obj}
    (hb : IsField (W.p.obj b)) (hz : IsField (W.p.obj z)) (hbS : b ∈ S) (hzO : z ∈ O) :
    IsEmpty (b ⟶ z) := by
  refine ⟨fun φ => ?_⟩
  let _ := hb.toField
  let _ := hz.toField
  obtain ⟨t, ht⟩ := h z inferInstance
  have hzS := h.mem_of_hom φ inferInstance inferInstance hbS
  have h₀ := (ht z (𝟙 z) inferInstance).1.1 hzS
  have h₁ := (ht z (𝟙 z) inferInstance).2.1 hzO
  refine (bot_ne_top : (⊥ : Ideal (W.p.obj z)) ≠ ⊤) (top_le_iff.1 (h₁ ▸ Ideal.span_le.2 ?_))
  rintro _ ⟨x, hx, rfl⟩
  exact h₀ x hx

omit [CharZero k] in
/-- Two rational points of a family given by an immersion are equal as soon as they are the same
point of the scheme. -/
theorem eq_of_schemePoints_map_eq {X : Over (Spec (CommRingCat.of k))} {B A : CommAlgCat.{u} k}
    (x : ((Scheme.schemePoints (CommRingCat.of k)).obj X).obj B) [Mono x.left] {s s' : B ⟶ A}
    (h : ((Scheme.schemePoints (CommRingCat.of k)).obj X).map s x =
      ((Scheme.schemePoints (CommRingCat.of k)).obj X).map s' x) : s = s' := by
  have : Mono x := Over.mono_of_mono_left x
  have h' : (algSpec (CommRingCat.of k)).map s.op = (algSpec (CommRingCat.of k)).map s'.op :=
    (cancel_mono x).1 h
  exact Quiver.Hom.op_inj ((algSpec.fullyFaithful (R := CommRingCat.of k)).map_injective h')

omit [CharZero k] in
/-- Two maps of algebras after a point of `R` agree if the points under a family over it do. -/
theorem eq_of_natTrans {G H : CommAlgCat.{u} k ⥤ Type u} (Q : G ⟶ H)
    (I : H ⟶ coyoneda.obj (op R)) {B A : CommAlgCat.{u} k} {y : G.obj B} {v : R ⟶ B}
    (h : I.app B (Q.app B y) = v) (s s' : B ⟶ A)
    (hs : Q.app A (G.map s y) = Q.app A (G.map s' y)) : v ≫ s = v ≫ s' := by
  have key : ∀ t : B ⟶ A, v ≫ t = I.app A (Q.app A (G.map t y)) := fun t => by
    rw [NatTrans.naturality_apply Q, NatTrans.naturality_apply I, h]
    rfl
  rw [key, key, hs]

variable [IsAlgClosed k] {F : CommAlgCat.{u} k ⥤ Type (u + 1)}
  {p : F ⟶ (Scheme.schemePoints (CommRingCat.of k)).obj
    ((algSpec (CommRingCat.of k)).obj (op R)) ⋙ uliftFunctor.{u + 1}}
  {c : ∀ w : W.obj, F.obj (W.p.obj w)}
  (P : W.toBasedCategory ⥤ᵇ (ClassicalPrestack.ofFunctor (coyoneda.obj (op R))).toBasedCategory)
  (hc : ∀ {w w' : W.obj} (φ : w ⟶ w'), F.map (W.p.map φ) (c w) = c w')
  (hP : ∀ w : W.obj,
    (coyonedaIsoSchemePoints R).inv.app _ (p.app _ (c w)).down = ClassicalPrestack.valueAt P w)
  (hiso : ∀ {w w' : W.obj} (e : W.p.obj w = W.p.obj w'), _root_.IsReduced (W.p.obj w) →
    F.map (eqToHom e) (c w) = c w' → ∃! φ : w ⟶ w', W.p.map φ = eqToHom e)
  (hsurj : ∀ A : CommAlgCat.{u} k, _root_.IsReduced A → ∀ a : F.obj A,
    ∃ (w : W.obj) (e : W.p.obj w = A), F.map (eqToHom e) (c w) = a)

omit [CharZero k] [IsAlgClosed k] in
include hc hiso in
/-- A morphism to a point over a field with a given map of algebras, from its invariant. -/
theorem exists_hom_of_map_eq {a z : W.obj} (f : W.p.obj a ⟶ W.p.obj z)
    (hz : _root_.IsReduced (W.p.obj z)) (h : F.map f (c a) = c z) :
    ∃ φ : a ⟶ z, W.p.map φ = f := by
  obtain ⟨b, χ, hχ⟩ := W.exists_lift a f
  have e : W.p.obj b = W.p.obj z := @IsHomLift.codomain_eq _ _ _ _ W.p _ _ _ _ f χ hχ
  have hχ' : W.p.map χ = f ≫ eqToHom e.symm := by
    have := hχ
    simpa using IsHomLift.fac' W.p f χ
  have hb : F.map (eqToHom e) (c b) = c z := by
    rw [← hc χ, hχ', ← Functor.map_comp_apply, Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id, h]
  obtain ⟨θ, hθ, -⟩ := hiso e (e.symm ▸ hz) hb
  exact ⟨χ ≫ θ, by rw [W.p.map_comp, hθ, hχ']; simp⟩

include hc hP hiso hsurj in
/-- **The strata of a stage, from families of the classified prestack.** -/
theorem exists_stratum_of_classified {X : Over (Spec (CommRingCat.of k))}
    (q : X ⟶ (algSpec (CommRingCat.of k)).obj (op R)) [IsProper q.left]
    (hY : IsSeparatedFiniteType ((algSpec (CommRingCat.of k)).obj (op R)))
    (κ : (Scheme.schemePoints (CommRingCat.of k)).obj X ⋙ uliftFunctor.{u + 1} ⟶ F)
    (hκ : ∀ A, Function.Injective (κ.app A))
    (hqκ : Functor.whiskerRight ((Scheme.schemePoints (CommRingCat.of k)).map q)
      uliftFunctor.{u + 1} = κ ≫ p)
    (g : (schemeDeRham k).obj X ⟶ W.deRham)
    (hg : ∀ y : (dgPoints ((schemeDeRham k).obj X) : SSet.{u + 1}) _⦋0⦌,
      ∃ e : W.p.obj (ClassicalPrestack.classicalPointAt ((dgPointsMap g).app _ y)) =
          (ClassicalPrestack.classicalPointAt y).1,
        F.map (eqToHom e) (c (ClassicalPrestack.classicalPointAt ((dgPointsMap g).app _ y))) =
          κ.app _ ⟨(ClassicalPrestack.classicalPointAt y).2⟩)
    {ι : Type} {O : ι → Set W.obj} {M : qcohHo.obj (op W.deRham)} {m : ℤ}
    (hfam : ∀ a : W.obj, IsDomain (W.p.obj a) → Algebra.FiniteType k (W.p.obj a) →
      ∃ (g₀ : W.p.obj a) (r : ℕ), g₀ ≠ 0 ∧
        (∀ (z : W.obj) (φ : a ⟶ z), IsField (W.p.obj z) → (W.p.map φ).hom g₀ ≠ 0 →
          (∀ i, z ∈ O i) →
          ∀ (R' : {R : CommDGAlgCat.{u} k // IsSemifree R})
            (y : (dgPoints W.deRham : SSet.{u + 1}) _⦋0⦌),
            (dgPoints.algebra W.deRham).app _ y = algebraVertex R' → IsFieldAlgebra R' →
              ClassicalPrestack.classicalPointAt y = z → ∀ n, m - 2 * (r : ℤ) < n →
                ∀ i, ((valueTuple W.deRham M.as.as y).obj i).toDGModule.HomologyVanishes n) ∧
        ∀ b : W.obj, Algebra.FiniteType k (W.p.obj b) → _root_.IsReduced (W.p.obj b) →
          (∀ s : W.p.obj b ⟶ CommAlgCat.of k k, ∃ (z : W.obj) (φ : a ⟶ z) (ψ : b ⟶ z)
            (e : W.p.obj z = CommAlgCat.of k k),
            W.p.map ψ ≫ eqToHom e = s ∧ (W.p.map φ).hom g₀ ≠ 0) →
          (∀ s s' : W.p.obj b ⟶ CommAlgCat.of k k,
            ClassicalPrestack.valueAt P b ≫ s = ClassicalPrestack.valueAt P b ≫ s') →
          (∀ (z z' : W.obj) (ψ : b ⟶ z) (ψ' : b ⟶ z') (e : W.p.obj z = CommAlgCat.of k k)
            (e' : W.p.obj z' = CommAlgCat.of k k), Nonempty (z ⟶ z') →
            W.p.map ψ ≫ eqToHom e = W.p.map ψ' ≫ eqToHom e') →
          ringKrullDim (W.p.obj b) ≤ r)
    {Z : Set X.left} (hZ : IsClosed Z) (hZi : IsIrreducible Z) :
    ∃ (V : Set X.left) (r : ℕ), IsOpen V ∧ (Z ∩ V).Nonempty ∧
      (∀ y, IsClosed {y} → topologicalKrullDim ↥(Z ∩ V ∩ q.left ⁻¹' {y}) ≤ r) ∧
      ∀ (R' : {R : CommDGAlgCat.{u} k // IsSemifree R})
        (y : (dgPoints ((schemeDeRham k).obj X) : SSet.{u + 1}) _⦋0⦌),
        (dgPoints.algebra ((schemeDeRham k).obj X)).app _ y = algebraVertex R' →
          IsFieldAlgebra R' →
            ClosedSupport.pointRange (ClassicalPrestack.classicalPointAt y) ⊆ Z ∩ V →
              (∀ i, (dgPointsMap g).app _ y ∈ dgPointsIn
                ((Hom.points (𝟙 W.deRham)).app _ ⁻¹' deRhamSet W (O i))) →
                ∀ n, m - 2 * (r : ℤ) < n → ∀ a, ((valueTuple W.deRham M.as.as
                  ((dgPointsMap g).app _ y)).obj a).toDGModule.HomologyVanishes n := by
  refine exists_stratum_vanishesOffSections q hY g (fun a haD haft => ?_) hZ hZi
  obtain ⟨A, x⟩ := a
  obtain ⟨wa, ea, ha⟩ := hsurj A inferInstance (κ.app A ⟨x⟩)
  subst ea
  rw [eqToHom_refl, Functor.map_id_apply] at ha
  obtain ⟨g₀, r, hg₀, hval, hdim⟩ := hfam wa haD haft
  refine ⟨g₀, r, hg₀, ?_, ?_⟩
  · intro z hz φ hφ R' y hy hR' hyz hO n hn
    subst hyz
    obtain ⟨e, he⟩ := hg y
    have hred : _root_.IsReduced
        (W.p.obj (ClassicalPrestack.classicalPointAt ((dgPointsMap g).app _ y))) :=
      isReduced_obj_classicalPointAt _
    obtain ⟨φ', hφ'⟩ := exists_hom_of_map_eq hc hiso (φ.val ≫ eqToHom e.symm) hred <| by
      rw [Functor.map_comp_apply, ha, ← NatTrans.naturality_apply κ φ.val ⟨x⟩]
      refine (congrArg (fun v => F.map (eqToHom e.symm) (κ.app _ ⟨v⟩)) φ.prop).trans ?_
      refine (congrArg (F.map (eqToHom e.symm)) he.symm).trans ?_
      refine (F.map_comp_apply _ _ _).symm.trans ?_
      rw [eqToHom_trans, eqToHom_refl]
      exact F.map_id_apply _ _
    have hy' : (dgPoints.algebra W.deRham).app _ ((dgPointsMap g).app _ y) = algebraVertex R' :=
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (dgPointsMap_algebra g) (op ⦋0⦌)) y).trans hy
    have hz' : IsField
        (W.p.obj (ClassicalPrestack.classicalPointAt ((dgPointsMap g).app _ y))) :=
      isField_classicalPointAt hR' hy'
    have hne : (W.p.map φ').hom g₀ ≠ 0 := by
      rw [hφ']
      exact fun h => hφ ((ConcreteCategory.bijective_of_isIso (eqToHom e.symm)).1
        (h.trans (map_zero (eqToHom e.symm).hom).symm))
    exact hval _ φ' hz' hne hO R' _ hy' hR' rfl n hn
  · rintro ⟨B, y⟩ hBft hBred hy hspec hfib
    obtain ⟨wb, eb, hb⟩ := hsurj B hBred (κ.app B ⟨y⟩)
    subst eb
    rw [eqToHom_refl, Functor.map_id_apply] at hb
    have hmap : ∀ {A : CommAlgCat.{u} k} (s : W.p.obj wb ⟶ A), F.map s (c wb) =
        κ.app A ⟨((Scheme.schemePoints (CommRingCat.of k)).obj X).map s y⟩ := fun s => by
      rw [hb, ← NatTrans.naturality_apply κ s ⟨y⟩]
      rfl
    refine hdim wb hBft hBred (fun s => ?_) (fun s s' => ?_) fun z z' ψ ψ' e e' ⟨θ⟩ => ?_
    · obtain ⟨z, ψ, hψ⟩ := W.exists_lift wb s
      have e : W.p.obj z = CommAlgCat.of k k :=
        @IsHomLift.codomain_eq _ _ _ _ W.p _ _ _ _ s ψ hψ
      have hψ' : W.p.map ψ ≫ eqToHom e = s := by
        have := hψ
        simpa using (congrArg (· ≫ eqToHom e) (IsHomLift.fac' W.p s ψ))
      obtain ⟨φ, hφ⟩ := hspec s
      obtain ⟨φ', hφ'⟩ := exists_hom_of_map_eq hc hiso (φ.val ≫ eqToHom e.symm)
        (e.symm ▸ (inferInstance : _root_.IsReduced k)) <| by
          rw [Functor.map_comp_apply, ha, ← NatTrans.naturality_apply κ φ.val ⟨x⟩]
          refine (congrArg (fun v => F.map (eqToHom e.symm) (κ.app _ ⟨v⟩)) φ.prop).trans ?_
          rw [← hmap, ← hψ', ← Functor.map_comp_apply, Category.assoc, eqToHom_trans,
            eqToHom_refl, Category.comp_id, hc]
      refine ⟨z, φ', ψ, e, hψ', ?_⟩
      rw [hφ']
      exact fun h => hφ ((ConcreteCategory.bijective_of_isIso (eqToHom e.symm)).1
        (h.trans (map_zero (eqToHom e.symm).hom).symm))
    · have h₀ : (coyonedaIsoSchemePoints R).inv.app _
          (((Scheme.schemePoints (CommRingCat.of k)).map q).app _ y) =
            ClassicalPrestack.valueAt P wb := by
        refine Eq.trans ?_ (hP wb)
        rw [hb]
        exact congrArg _ (congrArg ULift.down (ConcreteCategory.congr_hom
          (NatTrans.congr_app hqκ _) ⟨y⟩))
      exact eq_of_natTrans ((Scheme.schemePoints (CommRingCat.of k)).map q)
        (coyonedaIsoSchemePoints R).inv h₀ s s' (hfib s s')
    · have : Mono y.left := inferInstance
      refine eq_of_schemePoints_map_eq y (congrArg ULift.down (hκ _ ?_))
      rw [← hmap, ← hmap]
      simp only [Functor.map_comp_apply, hc]
      rw [← hc θ, ← Functor.map_comp_apply]
      exact congrArg (fun f => F.map f (c z)) ((cancel_epi (eqToHom e.symm)).1
        (CommAlgCat.hom_ext (Subsingleton.elim (α := k →ₐ[k] k) _ _)))

omit [IsAlgClosed k] in
/-- The composite of the projection with a section is the identity on crystals. -/
theorem classifiedSection_comp_projection
    (G : (ClassicalPrestack.ofFunctor (coyoneda.obj (op R))).toBasedCategory ⥤ᵇ W.toBasedCategory)
    (hG : G.comp P = BasedFunctor.id _) :
    sheafPullback (classifiedProjection P) ⋙ sheafPullback (classifiedSection G) = 𝟭 _ := by
  have := quasicategory_dgAlgebra k
  rw [← sheafPullback_comp]
  refine (congrArg sheafPullback ?_).trans (sheafPullback_id _)
  have h : ClassicalPrestack.deRhamMap G ≫ ClassicalPrestack.deRhamMap P = 𝟙 _ := by
    rw [← deRhamMap_comp', hG]
    rfl
  have key : ∀ {A B C : Prestack k} {a : A ⟶ B} {g : B ⟶ C} {p : C ⟶ B} {b : B ⟶ A},
      g ≫ p = 𝟙 _ → a ≫ b = 𝟙 _ → (a ≫ g) ≫ p ≫ b = 𝟙 _ := fun hgp hab => by
    rw [Category.assoc, reassoc_of% hgp, hab]
  refine key h ?_
  exact ((functorDeRham k).map_comp _ _).symm.trans
    ((congrArg _ (coyonedaIsoSchemePoints R).inv_hom_id).trans ((functorDeRham k).map_id _))

variable {D : ULift.{u} ℕ ⥤ Over (Spec (CommRingCat.of k))}
  {κ : ∀ j, (Scheme.schemePoints (CommRingCat.of k)).obj (D.obj j) ⋙ uliftFunctor.{u + 1} ⟶ F}
  (hR : Algebra.FiniteType k R) [_root_.IsReduced R] (hκ : IsIndPresentation D κ)
  (q : ∀ j, D.obj j ⟶ (algSpec (CommRingCat.of k)).obj (op R))
  (hq : ∀ j, IsProjectiveOver (q j))
  (hqκ : ∀ j, Functor.whiskerRight ((Scheme.schemePoints (CommRingCat.of k)).map (q j))
    uliftFunctor.{u + 1} = κ j ≫ p)
  {ι : Type} [Fintype ι]
  (G : ι → ((ClassicalPrestack.ofFunctor (coyoneda.obj (op R))).toBasedCategory ⥤ᵇ
    W.toBasedCategory))
  (hG : ∀ i, (G i).comp P = BasedFunctor.id _)
  (hne : ∀ i j, i ≠ j → ∀ r : R ⟶ CommAlgCat.of k k,
    IsEmpty ((G i).obj ((coyoneda.obj (op R)).elementsMk _ r) ⟶
      (G j).obj ((coyoneda.obj (op R)).elementsMk _ r)))

include hc hP hiso hR hκ hq hqκ hG hne in
omit [Fintype ι] in
/-- The cut-out loci of the sections, in the form that the injectivity asks. -/
theorem exists_sectionLoci :
    ∃ S O : ι → Set W.obj, (∀ i, CutOut W (S i) (O i)) ∧ (∀ i j, i ≠ j → S i ⊆ O j) ∧
      (∀ i (x : (dgPoints ((schemeDeRham k).obj ((algSpec (CommRingCat.of k)).obj (op R))) :
          SSet.{u + 1}) _⦋0⦌),
        (dgPointsMap (classifiedSection (G i))).app _ x ∈ dgPointsIn
          ((Hom.points (𝟙 W.deRham)).app _ ⁻¹' deRhamSet W (S i))) ∧
      (∀ i (N : qcohHo.obj (op W.deRham)),
        (∀ y ∈ dgPointsIn ((Hom.points (𝟙 W.deRham)).app _ ⁻¹' deRhamSet W (O i)), ∀ (d : ℤ) a,
          ((valueTuple W.deRham N.as.as y).obj a).toDGModule.HomologyVanishes d) →
        ∀ X, Function.Bijective fun f : N ⟶ X =>
          (sheafPullback (classifiedSection (G i))).map f) ∧
      ∀ i (z : W.obj), IsField (W.p.obj z) → z ∈ O i →
        ∀ w : (ClassicalPrestack.ofFunctor (coyoneda.obj (op R))).obj, IsField w.1 →
          IsEmpty ((G i).obj w ⟶ z) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨S, O, h, hS, hmem, hbij⟩ := Hecke.exists_cutOut_sections P hR inferInstance
    ⟨ULift.{u} ℕ, inferInstance, inferInstance, D, κ, hκ, fun j => ⟨q j, hq j, hqκ j⟩⟩
    hc hP hiso G hG hne
  refine ⟨S, O, h, hS, fun i x => ?_, fun i N hN X => ?_, fun i z hz hzO w hw => ?_⟩
  · rw [show (dgPointsMap (classifiedSection (G i))).app _ x =
        (dgPointsMap (ClassicalPrestack.deRhamMap (G i))).app _
          ((dgPointsMap ((functorDeRham k).map (coyonedaIsoSchemePoints R).inv)).app _ x) by
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsMap_comp
        ((functorDeRham k).map (coyonedaIsoSchemePoints R).inv)
        (ClassicalPrestack.deRhamMap (G i))) (op ⦋0⦌)) x).trans ?_
      rfl]
    exact hmem i _
  · let E := CategoryTheory.Cat.equivOfIso (qcohHo.mapIso
      ((functorDeRham k).mapIso (coyonedaIsoSchemePoints R).symm).op)
    rw [show sheafPullback (classifiedSection (G i)) =
      sheafPullback (ClassicalPrestack.deRhamMap (G i)) ⋙
        sheafPullback ((functorDeRham k).map (coyonedaIsoSchemePoints R).inv) from
      sheafPullback_comp _ _]
    exact (Functor.FullyFaithful.map_bijective E.fullyFaithfulFunctor _ _).comp (hbij i N hN X)
  · obtain ⟨R', y, -, ψ, -, -, -⟩ := exists_fieldDGPoint
      (X := ClassicalPrestack.ofFunctor (coyoneda.obj (op R))) (b := w) hw
    have hy : (G i).obj (ClassicalPrestack.classicalPointAt y) ∈ S i := by
      have := hmem i y
      have e : ClassicalPrestack.classicalPointAt
          ((dgPointsMap (ClassicalPrestack.deRhamMap (G i))).app _ y) =
            (G i).obj (ClassicalPrestack.classicalPointAt y) :=
        congrArg nerveEquiv (ConcreteCategory.congr_hom (NatTrans.congr_app
          (ClassicalPrestack.dgPointsMap_classicalPoints (G i)) (op ⦋0⦌)) y)
      exact e ▸ this
    have hred : ∀ v : (ClassicalPrestack.ofFunctor (coyoneda.obj (op R))).obj,
        _root_.IsReduced v.1 → _root_.IsReduced (W.p.obj ((G i).obj v)) :=
      fun v hv => by rw [(G i).w_obj v]; exact hv
    let _ := hw.toField
    refine isEmpty_hom_of_mem_avoiding (h i) ?_ hz ((h i).mem_of_hom ((G i).map ψ)
      (hred _ (isReduced_obj_classicalPointAt y)) (hred _ inferInstance) hy) hzO
    rw [(G i).w_obj w]
    exact hw

include hc hP hiso hsurj hR hκ hq hqκ in
omit [IsAlgClosed k] in
/-- Crystals push along the map to the de Rham prestack of `Spec R`. -/
theorem exists_universalArrow_classifiedProjection (M : qcohHo.obj (op W.deRham)) :
    ∃ (N : qcohHo.obj (op ((schemeDeRham k).obj ((algSpec (CommRingCat.of k)).obj (op R)))))
      (η : M ⟶ (sheafPullback (classifiedProjection P)).obj N),
      (sheafPullback (classifiedProjection P)).IsUniversalArrowTo η := by
  have := quasicategory_dgAlgebra k
  have := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have hp : IsIndProjectiveOnAlgebras.{u, u + 1} (k := CommRingCat.of k) (F := F) p :=
    ⟨ULift.{u} ℕ, inferInstance, inferInstance, D, κ, hκ, fun j => ⟨q j, hq j, hqκ j⟩⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (functorDeRham k).map (coyonedaIsoSchemePoints R).inv := ⟨_, rfl⟩
  have hb' : IsIso b := hb ▸ inferInstance
  have : IsIso (Hom.points b) :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map b))
  have hadj : IsUniversallyLeftAdjointable (classifiedProjection P) :=
    (Hecke.isUniversallyLeftAdjointable_deRhamMap_of_classified P hR inferInstance hp hc hP hiso
      hsurj).of_square (isPointwiseEquivalence_id _) (isPointwiseEquivalence_of_rlp
        (MorphismProperty.of_isIso _ (Hom.points b)))
      (b := b) ((Category.id_comp _).trans ((Category.assoc _ _ _).trans (by
        refine (congrArg (ClassicalPrestack.deRhamMap P ≫ ·) ?_).trans (Category.comp_id _)
        rw [hb]
        exact ((functorDeRham k).map_comp _ _).symm.trans
          ((congrArg _ (coyonedaIsoSchemePoints R).hom_inv_id).trans
            ((functorDeRham k).map_id _)))).symm)
  obtain ⟨N, η, hη, -⟩ := hadj.exists_isKeptUniversal (isEquivalence_toAnimated k) M
  exact ⟨N, η, hη⟩

section Push

variable [HasShift (SSet.hoFunctor.obj (QCoh W.deRham : SSet.{u + 1})) ℤ]
  (φ : SuspensionIso (QCoh W.deRham : SSet.{u + 1})
    (shiftFunctor (SSet.hoFunctor.obj (QCoh W.deRham : SSet.{u + 1})) (1 : ℤ)))
  [HasZeroObject (SSet.hoFunctor.obj (QCoh W.deRham : SSet.{u + 1}))]
  [Preadditive (SSet.hoFunctor.obj (QCoh W.deRham : SSet.{u + 1}))]
  [∀ n : ℤ, (shiftFunctor (SSet.hoFunctor.obj (QCoh W.deRham : SSet.{u + 1})) n).Additive]
  [Pretriangulated (SSet.hoFunctor.obj (QCoh W.deRham : SSet.{u + 1}))]
  (hdist : ∀ T : Triangle (SSet.hoFunctor.obj (QCoh W.deRham : SSet.{u + 1})),
    T ∈ distTriang (SSet.hoFunctor.obj (QCoh W.deRham : SSet.{u + 1})) ↔ IsCofiberTriangle φ T)
  [HasShift (SSet.hoFunctor.obj (QCoh ((schemeDeRham k).obj
    ((algSpec (CommRingCat.of k)).obj (op R))) : SSet.{u + 1})) ℤ]
  [HasZeroObject (SSet.hoFunctor.obj (QCoh ((schemeDeRham k).obj
    ((algSpec (CommRingCat.of k)).obj (op R))) : SSet.{u + 1}))]
  [Preadditive (SSet.hoFunctor.obj (QCoh ((schemeDeRham k).obj
    ((algSpec (CommRingCat.of k)).obj (op R))) : SSet.{u + 1}))]
  [∀ n : ℤ, (shiftFunctor (SSet.hoFunctor.obj (QCoh ((schemeDeRham k).obj
    ((algSpec (CommRingCat.of k)).obj (op R))) : SSet.{u + 1})) n).Additive]
  [Pretriangulated (SSet.hoFunctor.obj (QCoh ((schemeDeRham k).obj
    ((algSpec (CommRingCat.of k)).obj (op R))) : SSet.{u + 1}))]
  {Q : SSet.hoFunctor.obj (QCoh ((schemeDeRham k).obj
      ((algSpec (CommRingCat.of k)).obj (op R))) : SSet.{u + 1}) ⥤
    SSet.hoFunctor.obj (QCoh W.deRham : SSet.{u + 1})}
  [Q.CommShift ℤ] [Q.IsTriangulated] (hQ : Q = sheafPullback (classifiedProjection P))
  {Ps : ι → (SSet.hoFunctor.obj (QCoh W.deRham : SSet.{u + 1}) ⥤
    SSet.hoFunctor.obj (QCoh ((schemeDeRham k).obj
      ((algSpec (CommRingCat.of k)).obj (op R))) : SSet.{u + 1}))}
  [∀ i, (Ps i).CommShift ℤ] [∀ i, (Ps i).IsTriangulated]
  (hPs : ∀ i, Ps i = sheafPullback (classifiedSection (G i))) (e : ∀ i, Q ⋙ Ps i = 𝟭 _)
  {M : SSet.hoFunctor.obj (QCoh W.deRham : SSet.{u + 1})}
  {N : SSet.hoFunctor.obj (QCoh ((schemeDeRham k).obj
    ((algSpec (CommRingCat.of k)).obj (op R))) : SSet.{u + 1})}
  {η : M ⟶ Q.obj N} (hη : Q.IsUniversalArrowTo η)

omit [_root_.IsReduced R] in
include hc hP hiso hsurj hR hκ hq hqκ hG hne φ hdist hQ hPs hη in
/-- **Sections of a classified prestack inject in the top degree of the push to a curve.** -/
theorem injective_top_of_classified [IsDomain R] (hdim : ringKrullDim R ≤ 1)
    {m : ℤ}
    (hfam : ∀ a : W.obj, IsDomain (W.p.obj a) → Algebra.FiniteType k (W.p.obj a) →
      ∃ (g₀ : W.p.obj a) (r : ℕ), g₀ ≠ 0 ∧
        (∀ (z : W.obj) (φ : a ⟶ z), IsField (W.p.obj z) → (W.p.map φ).hom g₀ ≠ 0 →
          (∀ (i : ι) (w : (ClassicalPrestack.ofFunctor (coyoneda.obj (op R))).obj), IsField w.1 →
            IsEmpty ((G i).obj w ⟶ z)) →
          ∀ (R' : {R : CommDGAlgCat.{u} k // IsSemifree R})
            (y : (dgPoints W.deRham : SSet.{u + 1}) _⦋0⦌),
            (dgPoints.algebra W.deRham).app _ y = algebraVertex R' → IsFieldAlgebra R' →
              ClassicalPrestack.classicalPointAt y = z → ∀ n, m - 2 * (r : ℤ) < n →
                ∀ i, ((valueTuple W.deRham M.as.as y).obj i).toDGModule.HomologyVanishes n) ∧
        ∀ b : W.obj, Algebra.FiniteType k (W.p.obj b) → _root_.IsReduced (W.p.obj b) →
          (∀ s : W.p.obj b ⟶ CommAlgCat.of k k, ∃ (z : W.obj) (φ : a ⟶ z) (ψ : b ⟶ z)
            (e : W.p.obj z = CommAlgCat.of k k),
            W.p.map ψ ≫ eqToHom e = s ∧ (W.p.map φ).hom g₀ ≠ 0) →
          (∀ s s' : W.p.obj b ⟶ CommAlgCat.of k k,
            ClassicalPrestack.valueAt P b ≫ s = ClassicalPrestack.valueAt P b ≫ s') →
          (∀ (z z' : W.obj) (ψ : b ⟶ z) (ψ' : b ⟶ z') (e : W.p.obj z = CommAlgCat.of k k)
            (e' : W.p.obj z' = CommAlgCat.of k k), Nonempty (z ⟶ z') →
            W.p.map ψ ≫ eqToHom e = W.p.map ψ' ≫ eqToHom e') →
          ringKrullDim (W.p.obj b) ≤ r)
    (φY : SuspensionIso (QCoh ((schemeDeRham k).obj
      ((algSpec (CommRingCat.of k)).obj (op R))) : SSet.{u + 1}) (shiftFunctor
        (SSet.hoFunctor.obj (QCoh ((schemeDeRham k).obj
          ((algSpec (CommRingCat.of k)).obj (op R))) : SSet.{u + 1})) (1 : ℤ)))
    (hdistY : ∀ T : Triangle (SSet.hoFunctor.obj (QCoh ((schemeDeRham k).obj
        ((algSpec (CommRingCat.of k)).obj (op R))) : SSet.{u + 1})),
      T ∈ distTriang (SSet.hoFunctor.obj (QCoh ((schemeDeRham k).obj
        ((algSpec (CommRingCat.of k)).obj (op R))) : SSet.{u + 1})) ↔ IsCofiberTriangle φY T)
    {R' : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {y : (dgPoints ((schemeDeRham k).obj ((algSpec (CommRingCat.of k)).obj (op R))) :
      SSet.{u + 1}) _⦋0⦌}
    (hy : (dgPoints.algebra _).app _ y = algebraVertex R') (hR' : IsFieldAlgebra R') :
    Function.Injective fun x : ∀ i, (valueHomologyGroup hy).obj (((Ps i).obj M)⟦-m⟧) =>
      ∑ i, (valueHomologyGroup hy).map (((Ps i).map η ≫
        eqToHom (CategoryTheory.Functor.congr_obj (e i) N))⟦-m⟧' ) (x i) := by
  have := quasicategory_dgAlgebra k
  let Y := (algSpec (CommRingCat.of k)).obj (op R)
  have hY : IsSeparatedFiniteType Y :=
    ⟨isSeparated_algSpec R, locallyOfFiniteType_algSpec R,
      inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap k R))))⟩
  have : IsIntegral Y.left := inferInstanceAs (IsIntegral (Spec (CommRingCat.of R)))
  have hY₁ : topologicalKrullDim Y.left ≤ 1 :=
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R).le.trans hdim
  have := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  obtain ⟨S, O, h, hS, hmem, hbij, hoff⟩ := exists_sectionLoci P hc hP hiso hR hκ q hq hqκ G hG hne
  obtain ⟨S', O', g, h', hS', hO', hcover, hg, hgP, hpush⟩ :=
    FibreStages.exists_properStages_of_presentation P hR inferInstance hκ q hq hqκ hc hP hiso hsurj
  have hproper : ∀ j, IsProper (q j).left := fun j => isProper_of_isProjectiveOver (hq j)
  have hp : IsIndProjectiveOnAlgebras.{u, u + 1} (k := CommRingCat.of k) (F := F) p :=
    ⟨ULift.{u} ℕ, inferInstance, inferInstance, D, κ, hκ, fun j => ⟨q j, hq j, hqκ j⟩⟩
  have hπ := exists_universalArrow_classifiedProjection P hc hP hiso hsurj hR hκ q hq hqκ
  exact injective_top_of_strata φ hdist e hPs h (𝟙 _) hS hmem
    (fun i N hN X => hPs i ▸ hbij i N hN X) (classifiedProjection P) hQ hπ
    (Hecke.isZero_of_forall_fieldBound_of_classified hR inferInstance hp hc hiso hsurj) hη hY hY₁
    h' hS' hO' (fun _ x _ _ => hcover x) (fun j => D.obj ⟨j⟩) (fun j => q ⟨j⟩) g hgP hpush
    (fun j Z hZ r hdim l => pushBound_of_fibreDim (q ⟨j⟩) hY hZ hdim l)
    (fun j Z hZ hZi => exists_stratum_of_classified P hc hP hiso hsurj (q ⟨j⟩) hY (κ ⟨j⟩)
      (hκ.injective ⟨j⟩) (hqκ ⟨j⟩) (g j) (hg j)
      (fun a ha ha' => by
        obtain ⟨g₀, r, hg₀, hval, hb⟩ := hfam a ha ha'
        exact ⟨g₀, r, hg₀, fun z φ hz hφ hzO =>
          hval z φ hz hφ fun i w hw => hoff i z hz (hzO i) w hw, hb⟩) hZ hZi)
    φY hdistY hy hR'

include hc hP hiso hsurj hR hκ hq hqκ hG hne φ hdist hQ hPs hη in
/-- **A crystal without values off the sections is pushed to the sum of its restrictions.** -/
theorem bijective_sum_of_classified
    (hoff : ∀ (R' : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (y : (dgPoints W.deRham : SSet.{u + 1}) _⦋0⦌),
      (dgPoints.algebra W.deRham).app _ y = algebraVertex R' → IsFieldAlgebra R' →
        (∀ (i : ι) (w : (ClassicalPrestack.ofFunctor (coyoneda.obj (op R))).obj), IsField w.1 →
          IsEmpty ((G i).obj w ⟶ ClassicalPrestack.classicalPointAt y)) →
        ∀ (d : ℤ) i, ((valueTuple W.deRham M.as.as y).obj i).toDGModule.HomologyVanishes d)
    (K : SSet.hoFunctor.obj (QCoh ((schemeDeRham k).obj
      ((algSpec (CommRingCat.of k)).obj (op R))) : SSet.{u + 1}) ⥤ AddCommGrpCat.{v})
    [K.IsHomological] (n : ℤ) :
    Function.Bijective fun x : ∀ i, K.obj (((Ps i).obj M)⟦n⟧) => ∑ i, K.map
      (((Ps i).map η ≫ eqToHom (CategoryTheory.Functor.congr_obj (e i) N))⟦n⟧' ) (x i) := by
  obtain ⟨S, O, h, hS, hmem, hbij, hO⟩ := exists_sectionLoci P hc hP hiso hR hκ q hq hqκ G hG hne
  have hp : IsIndProjectiveOnAlgebras.{u, u + 1} (k := CommRingCat.of k) (F := F) p :=
    ⟨ULift.{u} ℕ, inferInstance, inferInstance, D, κ, hκ, fun j => ⟨q j, hq j, hqκ j⟩⟩
  exact bijective_sum_of_zero_off_sections φ hdist e hPs h (𝟙 _) hS hmem
    (fun i N hN X => hPs i ▸ hbij i N hN X) (classifiedProjection P) hQ
    (exists_universalArrow_classifiedProjection P hc hP hiso hsurj hR hκ q hq hqκ)
    (Hecke.isZero_of_forall_fieldBound_of_classified hR inferInstance hp hc hiso hsurj) hη
    (fun R' y hy hR' hyO => hoff R' y hy hR' fun i w hw =>
      hO i _ (isField_classicalPointAt hR' hy) (hyO i) w hw) K n

end Push

end LanglandsTheory

end
