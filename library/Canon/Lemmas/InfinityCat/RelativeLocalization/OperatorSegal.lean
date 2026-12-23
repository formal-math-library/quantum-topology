import Canon.Lemmas.InfinityCat.CoCartesianTransformationUnique
import Canon.Lemmas.InfinityCat.CoCartesianTransport
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.LocalizationProducts
import Canon.Lemmas.InfinityCat.NerveProduct
import Canon.Lemmas.InfinityCat.RelativeLocalization.OverFinPtd

/-!
# Localization of a category of operators

Over `{*, 1, …, n}` a category of operators is the `n`-fold power of its fibre over `{*, 1}`,
and a finite product of localizations is a localization.  So the localization of a category of
operators at a stable class of vertical morphisms detected by the components of tuples is a
symmetric monoidal infinity-category.

## Main results

* `InfinityCat.RelativeLocalization.componentsFunctor`: the components, an equivalence.
* `InfinityCat.RelativeLocalization.exists_isSymmetricMonoidal_localization`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite SSet

noncomputable section

namespace InfinityCat.RelativeLocalization

open Operators CobordismGeneral.Localisation

variable {D : Type (u + 1)} [Category.{u} D] {P : D ⥤ FinPtd.{u + 1}}

/-- Transformations into the factors give one into a product. -/
theorem areNaturallyEquivalent_pi {ι : Type} {K : SSet.{u}} {Z : ι → SSet.{u}}
    {f g : ∀ i, K ⟶ Z i} (h : ∀ i, AreNaturallyEquivalent (f i) (g i)) :
    AreNaturallyEquivalent (Pi.lift f) (Pi.lift g) := by
  choose H h₀ h₁ hH using h
  refine ⟨Pi.lift H, Pi.hom_ext _ _ fun i => ?_, Pi.hom_ext _ _ fun i => ?_, fun k => ?_⟩
  · rw [Category.assoc, Pi.lift_π, h₀, Pi.lift_π]
  · rw [Category.assoc, Pi.lift_π, h₁, Pi.lift_π]
  · refine isInvertibleEdge_pi _ fun i => ?_
    refine isInvertibleEdge_of_edge_eq ?_ (hH i k)
    change _ = (Pi.π Z i).app _ _
    refine Eq.trans ?_ (SSet.yonedaEquiv_comp
      (lift (SSet.const k) (𝟙 Δ[1]) ≫ Pi.lift H) (Pi.π Z i))
    rw [Category.assoc, Pi.lift_π]
    rfl

/-- A morphism over a map after an equality is one over the map. -/
theorem isStronglyCocartesian_of_eqToHom_comp {R R' S : FinPtd.{u + 1}} (h : R = R') {f : R' ⟶ S}
    {a b : D} {φ : a ⟶ b} (hφ : P.IsStronglyCocartesian (eqToHom h ≫ f) φ) :
    P.IsStronglyCocartesian f φ := by
  subst h
  simpa using hφ

/-- A morphism over an equality is one over the identity. -/
theorem isHomLift_id_of_eqToHom {R S : FinPtd.{u + 1}} (h : R = S) {a b : D} {φ : a ⟶ b}
    (hφ : P.IsHomLift (eqToHom h) φ) : P.IsHomLift (𝟙 S) φ := by
  subst h
  exact hφ

section Tuples

variable (hP : IsOperatorCategory P)

/-- The member at position `i` of an object over `{*, 1, …, n}`. -/
def member {n : ℕ} (a : P.Fiber (FinPtd.of n)) (i : Fin n) : P.Fiber (FinPtd.of 1) :=
  ⟨(hP.exists_lift a.1 (eqToHom a.2 ≫ FinPtd.rho.{u + 1} n i)).choose,
    have := (hP.exists_lift a.1 (eqToHom a.2 ≫ FinPtd.rho.{u + 1} n i)).choose_spec.choose_spec
    IsHomLift.codomain_eq P (eqToHom a.2 ≫ FinPtd.rho.{u + 1} n i)
      (hP.exists_lift a.1 (eqToHom a.2 ≫ FinPtd.rho.{u + 1} n i)).choose_spec.choose⟩

/-- The projection to the member at position `i`. -/
def memberHom {n : ℕ} (a : P.Fiber (FinPtd.of n)) (i : Fin n) : a.1 ⟶ (member hP a i).1 :=
  (hP.exists_lift a.1 (eqToHom a.2 ≫ FinPtd.rho.{u + 1} n i)).choose_spec.choose

/-- The projections to the members form a tuple. -/
theorem isOperatorTuple_memberHom {n : ℕ} (a : P.Fiber (FinPtd.of n)) :
    IsOperatorTuple P fun i => memberHom hP a i := fun i => by
  have : P.IsStronglyCocartesian (eqToHom a.2 ≫ FinPtd.rho.{u + 1} n i) (memberHom hP a i) :=
    (hP.exists_lift a.1 (eqToHom a.2 ≫ FinPtd.rho.{u + 1} n i)).choose_spec.choose_spec
  exact isStronglyCocartesian_of_eqToHom_comp a.2 this

instance isStronglyCocartesian_memberHom {n : ℕ} (a : P.Fiber (FinPtd.of n)) (i : Fin n) :
    P.IsStronglyCocartesian (FinPtd.rho.{u + 1} n i) (memberHom hP a i) :=
  isOperatorTuple_memberHom hP a i

/-- The composite with a morphism of a fibre lies over the same map. -/
theorem isHomLift_fibre_comp {n : ℕ} {a b : P.Fiber (FinPtd.of n)} (f : a ⟶ b) (i : Fin n) :
    P.IsHomLift (FinPtd.rho.{u + 1} n i) (f.1 ≫ memberHom hP b i) :=
  have := f.2
  inferInstance

/-- The component of a morphism at position `i`. -/
def componentHom {n : ℕ} {a b : P.Fiber (FinPtd.of n)} (f : a ⟶ b) (i : Fin n) :
    member hP a i ⟶ member hP b i :=
  have := isHomLift_fibre_comp hP f i
  ⟨Functor.IsStronglyCocartesian.map P (FinPtd.rho.{u + 1} n i) (memberHom hP a i)
      (g := 𝟙 _) (Category.comp_id _).symm (f.1 ≫ memberHom hP b i),
    Functor.IsStronglyCocartesian.map_isHomLift P (FinPtd.rho.{u + 1} n i) (memberHom hP a i)
      (g := 𝟙 _) (Category.comp_id _).symm (f.1 ≫ memberHom hP b i)⟩

/-- The component commutes with the projections. -/
theorem memberHom_componentHom {n : ℕ} {a b : P.Fiber (FinPtd.of n)} (f : a ⟶ b) (i : Fin n) :
    memberHom hP a i ≫ (componentHom hP f i).1 = f.1 ≫ memberHom hP b i :=
  have := isHomLift_fibre_comp hP f i
  Functor.IsStronglyCocartesian.fac P (FinPtd.rho.{u + 1} n i) (memberHom hP a i)
    (g := 𝟙 _) (Category.comp_id _).symm (f.1 ≫ memberHom hP b i)

/-- Morphisms over the point out of a member are determined after the projection. -/
theorem member_hom_ext {n : ℕ} {a : P.Fiber (FinPtd.of n)} {i : Fin n}
    {y : P.Fiber (FinPtd.of 1)} {g g' : member hP a i ⟶ y}
    (h : memberHom hP a i ≫ g.1 = memberHom hP a i ≫ g'.1) : g = g' :=
  have := g.2
  have := g'.2
  Subtype.ext (Functor.IsStronglyCocartesian.ext P (FinPtd.rho.{u + 1} n i) (memberHom hP a i)
    (𝟙 _) h)

/-- The member at position `i`, as a functor. -/
def memberFunctor (n : ℕ) (i : Fin n) : P.Fiber (FinPtd.of n) ⥤ P.Fiber (FinPtd.of 1) where
  obj a := member hP a i
  map f := componentHom hP f i
  map_id a := member_hom_ext hP <| by
    rw [memberHom_componentHom]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  map_comp f g := member_hom_ext hP <| by
    rw [memberHom_componentHom]
    change (f.1 ≫ g.1) ≫ _ = _ ≫ (componentHom hP f i).1 ≫ (componentHom hP g i).1
    rw [← Category.assoc (memberHom _ _ _), memberHom_componentHom, Category.assoc,
      Category.assoc, memberHom_componentHom]

/-- The projections as a transformation. -/
def memberTrans (n : ℕ) (i : Fin n) :
    (Functor.Fiber.fiberInclusion : P.Fiber (FinPtd.of n) ⥤ D) ⟶
      memberFunctor hP n i ⋙ Functor.Fiber.fiberInclusion where
  app a := memberHom hP a i
  naturality _ _ f := (memberHom_componentHom hP f i).symm

/-- The members of an object over `{*, 1, …, n}`. -/
abbrev componentsFunctor (n : ℕ) :
    P.Fiber (FinPtd.of n) ⥤ ∀ _ : Fin n, P.Fiber (FinPtd.of 1) :=
  Functor.pi' fun i => memberFunctor hP n i

/-- A morphism over the identity is determined by its components. -/
theorem componentsFunctor_map_injective {n : ℕ} {a b : P.Fiber (FinPtd.of n)} {f g : a ⟶ b}
    (h : ∀ i, componentHom hP f i = componentHom hP g i) : f = g :=
  Subtype.ext ((isOperatorTuple_memberHom hP b).hom_ext hP b.2 fun i =>
    (memberHom_componentHom hP f i).symm.trans
      ((congrArg (fun k => memberHom hP a i ≫ k.1) (h i)).trans (memberHom_componentHom hP g i)))

/-- Components over the identity come from a morphism. -/
theorem exists_componentHom_eq {n : ℕ} {a b : P.Fiber (FinPtd.of n)}
    (g : ∀ i, member hP a i ⟶ member hP b i) :
    ∃ f : a ⟶ b, ∀ i, componentHom hP f i = g i := by
  have hg : ∀ i, P.IsHomLift ((eqToHom a.2) ≫ FinPtd.rho.{u + 1} n i)
      (memberHom hP a i ≫ (g i).1) := fun i => by
    have := (g i).2
    have : P.IsHomLift (FinPtd.rho.{u + 1} n i ≫ 𝟙 _) (memberHom hP a i ≫ (g i).1) :=
      inferInstance
    rw [Category.comp_id] at this
    infer_instance
  obtain ⟨f, ⟨hf, hfac⟩, -⟩ := hP.existsUnique_components _ b.2
    (isOperatorTuple_memberHom hP b) a.1 (eqToHom a.2) (fun i => memberHom hP a i ≫ (g i).1) hg
  have hf' : P.IsHomLift (𝟙 (FinPtd.of n)) f := isHomLift_id_of_eqToHom a.2 hf
  exact ⟨⟨f, hf'⟩, fun i => member_hom_ext hP ((memberHom_componentHom hP ⟨f, hf'⟩ i).trans
    (hfac i))⟩

/-- Every family of objects over the point is a family of members. -/
theorem exists_member_iso {n : ℕ} (x : Fin n → P.Fiber (FinPtd.of 1)) :
    ∃ a : P.Fiber (FinPtd.of n), ∀ i, Nonempty (member hP a i ≅ x i) := by
  obtain ⟨a, π, ha, hπ⟩ := hP.exists_tuple (fun i => (x i).1) fun i => (x i).2
  refine ⟨⟨a, ha⟩, fun i => ?_⟩
  have := hπ i
  let μ := memberHom hP ⟨a, ha⟩ i
  have : P.IsStronglyCocartesian (FinPtd.rho.{u + 1} n i) μ := isOperatorTuple_memberHom hP _ i
  let e : (member hP ⟨a, ha⟩ i).1 ≅ (x i).1 :=
    Functor.IsStronglyCocartesian.codomainIsoOfBaseIso (p := P) (g := Iso.refl (FinPtd.of 1))
      (Category.comp_id (FinPtd.rho.{u + 1} n i)).symm μ (π i)
  have he : P.IsHomLift (𝟙 (FinPtd.of 1)) e.hom :=
    Functor.IsStronglyCocartesian.map_isHomLift P (FinPtd.rho.{u + 1} n i) μ (g := 𝟙 _)
      (Category.comp_id _).symm (π i)
  exact ⟨{ hom := ⟨e.hom, he⟩
           inv := ⟨e.inv, inferInstance⟩
           hom_inv_id := Subtype.ext e.hom_inv_id
           inv_hom_id := Subtype.ext e.inv_hom_id }⟩

instance componentsFunctor_isEquivalence (n : ℕ) : (componentsFunctor hP n).IsEquivalence where
  faithful := ⟨fun h => componentsFunctor_map_injective hP fun i => congrFun h i⟩
  full := ⟨fun g => by
    obtain ⟨f, hf⟩ := exists_componentHom_eq hP fun i => g i
    exact ⟨f, funext hf⟩⟩
  essSurj := ⟨fun x => by
    obtain ⟨a, ha⟩ := exists_member_iso hP x
    exact ⟨a, ⟨Pi.isoMk fun i => (ha i).some⟩⟩⟩

end Tuples

/-- The transformation to the members lies over the map to the point at the position. -/
theorem nerveHomotopy_memberTrans (hP : IsOperatorCategory P) (n : ℕ) (i : Fin n) :
    nerveHomotopy (memberTrans hP n i) ≫ operatorProj P =
      snd _ _ ≫ SSet.yonedaEquiv.symm (NFin.rho.{u + 1} n i).edge := by
  have : NFin.{u + 1}.IsStrictSegal := inferInstanceAs (nerve FinPtd.{u + 1}).IsStrictSegal
  have hconst : ∀ m : ℕ, nerveMap (Functor.Fiber.fiberInclusion : P.Fiber (FinPtd.of m) ⥤ D) ≫
      operatorProj P = SSet.const (NFin.pt m) := fun m =>
    hom_ext_of_app_one fun z => by
      obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective z
      refine Eq.trans ?_ (InfinityCat.const_app_one (NFin.pt.{u + 1} m) _).symm
      refine ComposableArrows.ext₁ a.2 b.2 ?_
      have := f.2
      exact IsHomLift.fac' P (𝟙 (FinPtd.of m)) f.1
  refine cylinder_hom_ext ?_ ?_ fun x => ?_
  · exact (ι₀_nerveHomotopy_assoc _ _).trans ((hconst n).trans ((ι₀_snd_assoc _ _).trans
      ((const_comp _ _).trans (congrArg SSet.const
        (Edge.yonedaEquiv_symm_app_zero (NFin.rho.{u + 1} n i))))).symm)
  · exact (ι₁_nerveHomotopy_assoc _ _).trans
      (((congrArg (nerveMap (memberFunctor hP n i) ≫ ·) (hconst 1)).trans
        (comp_const _ _)).trans ((ι₁_snd_assoc _ _).trans
      ((const_comp _ _).trans (congrArg SSet.const
        (Edge.yonedaEquiv_symm_app_one (NFin.rho.{u + 1} n i))))).symm)
  · obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
    refine Eq.trans (congrArg ((operatorProj P).app (op ⦋1⦌))
      ((component_eq_app_σ (nerveHomotopy (memberTrans hP n i)) _).symm.trans
        (component_nerveHomotopy (memberTrans hP n i) a))) ?_
    refine Eq.trans ?_ (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm
    have := isStronglyCocartesian_memberHom hP a i
    refine ComposableArrows.ext₁ a.2 (member hP a i).2 ?_
    exact IsHomLift.fac' P (FinPtd.rho.{u + 1} n i) (memberHom hP a i)

/-- An isomorphism of a fibre is in a stable class. -/
theorem mem_of_isIso_fibre {W : MorphismProperty D} (hW : IsStableVertical P W)
    {m : FinPtd.{u + 1}} {a b : P.Fiber m} (f : a ⟶ b) [IsIso f] : W f.1 := by
  have : IsIso f.1 := Functor.Fiber.fiberInclusion.map_isIso f
  refine hW.iso f.1 ?_
  rw [show P.obj a.1 = m from a.2]
  exact f.2

/-- The components of a morphism of the class are in the class. -/
theorem componentHom_mem (hP : IsOperatorCategory P) {W : MorphismProperty D}
    (hW : IsStableVertical P W) {n : ℕ} {a b : P.Fiber (FinPtd.of n)} (f : a ⟶ b) (hf : W f.1)
    (i : Fin n) : W (componentHom hP f i).1 :=
  hW.transport (FinPtd.rho.{u + 1} n i) (memberHom hP a i) (memberHom hP b i) f.1
    (componentHom hP f i).1 (isOperatorTuple_memberHom hP a i) (isOperatorTuple_memberHom hP b i)
    (componentHom hP f i).2 (memberHom_componentHom hP f i) hf

/-- **A localization of a category of operators is symmetric monoidal** when the class is stable,
consists of vertical morphisms and is detected by the components of tuples. -/
theorem exists_isSymmetricMonoidal_localization (hP : IsOperatorCategory P)
    {W : MorphismProperty D} (hW : IsStableVertical P W)
    (hWc : ∀ {n : ℕ} {a b : P.Fiber (FinPtd.of n)} (f : a ⟶ b),
      (∀ i, W (componentHom hP f i).1) → W f.1) :
    ∃ (E : SSet.{u + 1}) (L : nerve D ⟶ E) (q : E ⟶ NFin.{u + 1}), Quasicategory E ∧
      IsSymmetricMonoidal q ∧ IsSymMonFunctor (operatorProj P) q L ∧
        IsLocalizationAt (nerveEdges W) L ∧
        ∀ n : ℕ, ∃ l : nerve (P.Fiber (FinPtd.of n)) ⟶ (fibre q (NFin.pt n) : SSet.{u + 1}),
          l ≫ (fibre q (NFin.pt n)).ι =
              nerveMap (Functor.Fiber.fiberInclusion : P.Fiber (FinPtd.of n) ⥤ D) ≫ L ∧
            IsLocalizationAt (nerveEdges (W.inverseImage Functor.Fiber.fiberInclusion)) l := by
  obtain ⟨E, L, q, hE, hq, hLq, hL, hfib⟩ :=
    exists_localization_over_finPtd hP.exists_lift hW
  refine ⟨E, L, q, hE, ⟨hq, fun n => ?_⟩, hLq, hL, hfib⟩
  have := hq.1
  choose F hF using fun i => hq.exists_isAssociatedFunctor (NFin.rho.{u + 1} n i)
  refine ⟨F, hF, ?_⟩
  obtain ⟨ln, hln, hlocn⟩ := hfib n
  obtain ⟨l₁, hl₁, hloc₁⟩ := hfib 1
  let T := componentsFunctor hP n
  let W₁ := W.inverseImage (Functor.Fiber.fiberInclusion : P.Fiber (FinPtd.of 1) ⥤ D)
  let S : MorphismProperty (∀ _ : Fin n, P.Fiber (FinPtd.of 1)) := fun x y g => ∀ i, W₁ (g i)
  have hid : ∀ {x y : P.Fiber (FinPtd.of 1)} (g : x ⟶ y) [IsIso g], W₁ g :=
    fun g _ => mem_of_isIso_fibre hW g
  have := isIso_pi_lift_nerveMap_eval fun _ : Fin n => P.Fiber (FinPtd.of 1)
  have hprod : IsLocalizationAt (nerveEdges S)
      ((asIso (Pi.lift fun i : Fin n =>
          nerveMap (Pi.eval (fun _ => P.Fiber (FinPtd.of 1)) i))).hom ≫
        Limits.Pi.map fun _ : Fin n => l₁) := by
    refine isLocalizationAt_iso_comp _ (fun e => forall_congr' fun i => ?_)
      (isLocalizationAt_piMap (fun _ => hloc₁) fun _ x => ?_)
    · rw [asIso_hom]
      exact Iff.of_eq (congrArg (fun φ : nerve (∀ _ : Fin n, P.Fiber (FinPtd.of 1)) ⟶
        nerve (P.Fiber (FinPtd.of 1)) => nerveEdges W₁ (φ.app _ e))
          (Pi.lift_π (fun i : Fin n => nerveMap (Pi.eval (fun _ => P.Fiber (FinPtd.of 1)) i)) i))
    · obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
      change W₁ (ComposableArrows.hom
        (((nerve (P.Fiber (FinPtd.of 1))).σ 0 (nerveEquiv.symm a)) : ComposableArrows _ 1))
      exact @hid a a (𝟙 a) inferInstance
  have hT : IsLocalizationAt
      (nerveEdges (W.inverseImage (Functor.Fiber.fiberInclusion : P.Fiber (FinPtd.of n) ⥤ D)))
      (nerveMap T ≫
        (asIso (Pi.lift fun i : Fin n =>
          nerveMap (Pi.eval (fun _ => P.Fiber (FinPtd.of 1)) i))).hom ≫
          Limits.Pi.map fun _ : Fin n => l₁) := by
    refine isLocalizationAt_nerveMap_comp_of_deformation hprod T T.asEquivalence.inverse
      (fun a b f hf i => componentHom_mem hP hW f hf i) (fun x y g hg => hWc _ fun i => ?_)
      T.asEquivalence.unit (fun a => @mem_of_isIso_fibre _ _ _ _ hW _ _ _ _
        (inferInstanceAs (IsIso (T.asEquivalence.unitIso.app a).hom)))
      T.asEquivalence.counitInv (fun x i => @hid _ _ _
        (inferInstanceAs (IsIso ((Pi.eval (fun _ : Fin n => P.Fiber (FinPtd.of 1)) i).map
          (T.asEquivalence.counitIso.app x).inv))))
    have h := congrFun (T.asEquivalence.fun_inv_map x y g) i
    change W (componentHom hP (T.asEquivalence.inverse.map g) i).1
    change componentHom hP (T.asEquivalence.inverse.map g) i = _ at h
    rw [h]
    exact hW.comp _ _ (@hid _ _ ((T.asEquivalence.counit.app x) i)
        (inferInstanceAs (IsIso ((Pi.eval (fun _ : Fin n => P.Fiber (FinPtd.of 1)) i).map
          (T.asEquivalence.counitIso.app x).hom))))
      (hW.comp _ _ (hg i) (@hid _ _ ((T.asEquivalence.counitInv.app y) i)
        (inferInstanceAs (IsIso ((Pi.eval (fun _ : Fin n => P.Fiber (FinPtd.of 1)) i).map
          (T.asEquivalence.counitIso.app y).inv)))))
  have hΛ : AreNaturallyEquivalent (ln ≫ Pi.lift F)
      (nerveMap T ≫
        (asIso (Pi.lift fun i : Fin n =>
          nerveMap (Pi.eval (fun _ => P.Fiber (FinPtd.of 1)) i))).hom ≫
          Limits.Pi.map fun _ : Fin n => l₁) := by
    have e₁ : ln ≫ Pi.lift F = Pi.lift fun i => ln ≫ F i :=
      Pi.hom_ext _ _ fun i => by simp
    have e₂ : (nerveMap T ≫
        (asIso (Pi.lift fun i : Fin n =>
          nerveMap (Pi.eval (fun _ => P.Fiber (FinPtd.of 1)) i))).hom ≫
          Limits.Pi.map fun _ : Fin n => l₁) =
        Pi.lift fun i => nerveMap (memberFunctor hP n i) ≫ l₁ :=
      Pi.hom_ext _ _ fun i => by
        simp only [asIso_hom, Category.assoc, Pi.map_π, Pi.lift_π, Pi.lift_π_assoc]
        rfl
    rw [e₁, e₂]
    refine areNaturallyEquivalent_pi fun i => ?_
    obtain ⟨h, ⟨hh, hc⟩, h₀, h₁⟩ := hF i
    refine hq.areNaturallyEquivalent_transport (NFin.rho.{u + 1} n i)
      (h := ln ▷ Δ[1] ≫ h) (h' := nerveHomotopy (memberTrans hP n i) ≫ L)
      ⟨(Category.assoc _ _ _).trans ((congrArg (ln ▷ Δ[1] ≫ ·) hh).trans
        (whiskerRight_snd_assoc _ _ _)), fun k => ?_⟩
      ⟨?_, fun k => ?_⟩ ?_ ?_ ?_
    · rw [lift_whiskerRight_assoc, const_comp]
      exact hc _
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hLq.1).trans
        (nerveHomotopy_memberTrans hP n i))
    · obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective k
      rw [← Category.assoc, SSet.yonedaEquiv_comp, component_nerveHomotopy (memberTrans hP n i) a]
      exact hLq.2 _ (isCoCartesianEdge_operatorProj _ (isOperatorTuple_memberHom hP a i))
    · rw [ι₀_comp_assoc, h₀, hln, ι₀_nerveHomotopy_assoc]
    · rw [ι₁_comp_assoc, h₁]
      exact (Category.assoc _ _ _).symm
    · rw [ι₁_nerveHomotopy_assoc]
      exact ((Category.assoc _ _ _).trans (congrArg (nerveMap (memberFunctor hP n i) ≫ ·) hl₁)).symm
  obtain ⟨T', hT', hlT'⟩ := exists_isEquivalence_of_isLocalizationAt hlocn hT
  exact hT'.of_areNaturallyEquivalent (areNaturallyEquivalent_of_natEquiv
    (natEquiv_of_comp hlocn inferInstance (natEquiv_trans hlT'
      (natEquiv_symm (natEquiv_of_areNaturallyEquivalent hΛ)))))

end InfinityCat.RelativeLocalization
