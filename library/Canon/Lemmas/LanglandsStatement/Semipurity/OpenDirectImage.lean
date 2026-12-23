import Canon.Lemmas.LanglandsStatement.ExtensionByZero.Stalks
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# Direct image from an open subset, and its adjunction with extension by zero

For an open `U` the sections `W ↦ M(U ⊓ W)` form a sheaf of modules, the direct image of the
restriction of `M` to `U`. It is right adjoint to the sections supported in `U`, which preserve
monomorphisms, so it preserves injective modules.

## Main results

* `LanglandsStatement.openDirectImageAdj`: the adjunction.
* `LanglandsStatement.injective_openDirectImage`: injectives go to injectives.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace LanglandsStatement

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

/-- Restricting to a smaller open along any proof gives the same map. -/
theorem restrictSection_self (M : SheafOfModules.{u} R) {W : Opens X} (s : M.val.obj (op W)) :
    restrictSection M (le_refl W) s = s :=
  ConcreteCategory.congr_hom (M.val.presheaf.map_id (op W)) s

/-- Restriction commutes with maps of sheaves. -/
theorem restrictSection_app {M N : SheafOfModules.{u} R} (f : M ⟶ N) {V W : Opens X} (h : V ≤ W)
    (s : M.val.obj (op W)) :
    restrictSection N h (f.val.app (op W) s) = f.val.app (op V) (restrictSection M h s) :=
  (PresheafOfModules.naturality_apply f.val (homOfLE h).op s).symm

/-- Intersection with an open, as a functor on opens. -/
def interFunctor (U : Opens X) : Opens X ⥤ Opens X where
  obj W := U ⊓ W
  map f := homOfLE (inf_le_inf_left U f.le)

/-- Restriction of scalars from `W` to `U ⊓ W`. -/
def interRing (U : Opens X) : R.obj ⟶ (interFunctor U).op ⋙ R.obj where
  app W := R.obj.map (homOfLE (inf_le_right : U ⊓ W.unop ≤ W.unop)).op
  naturality W W' f := by
    refine (R.obj.map_comp _ _).symm.trans ?_
    exact (congrArg R.obj.map (Subsingleton.elim _ _)).trans
      (R.obj.map_comp (homOfLE (inf_le_right : U ⊓ W.unop ≤ W.unop)).op ((interFunctor U).op.map f))

/-- The presheaf of sections over `U ⊓ W` is a sheaf. -/
theorem isSheaf_openDirectImage (U : Opens X) (M : SheafOfModules.{u} R) :
    Presheaf.IsSheaf (Opens.grothendieckTopology X)
      ((PresheafOfModules.pushforward (interRing U)).obj M.val).presheaf := by
  refine (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).2 ?_
  intro ι W sf hsf
  let F : TopCat.Sheaf AddCommGrpCat X := ⟨_, M.isSheaf⟩
  have key : ∀ {A B C : Opens X} (a : A ≤ B) (b : B ≤ C) (c : A ≤ C) (x : M.val.obj (op C)),
      restrictSection M a (restrictSection M b x) = restrictSection M c x :=
    fun a b _ x => restrictSection_restrictSection M a b x
  refine F.existsUnique_gluing' (fun i => U ⊓ W i) (U ⊓ iSup W)
    (fun i => homOfLE (inf_le_inf_left U (le_iSup W i))) ?_ sf fun i j => ?_
  · rintro x ⟨hxU, hxW⟩
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hxW
    exact Opens.mem_iSup.2 ⟨i, hxU, hi⟩
  · have h : (U ⊓ W i) ⊓ (U ⊓ W j) ≤ U ⊓ (W i ⊓ W j) := by
      rintro x ⟨⟨hU, hi⟩, ⟨-, hj⟩⟩
      exact ⟨hU, hi, hj⟩
    have e : restrictSection M (inf_le_inf_left U (inf_le_left : W i ⊓ W j ≤ W i)) (sf i) =
        restrictSection M (inf_le_inf_left U (inf_le_right : W i ⊓ W j ≤ W j)) (sf j) := hsf i j
    have := congrArg (restrictSection M h) e
    exact ((key h (inf_le_inf_left U inf_le_left) inf_le_left (sf i)).symm.trans this).trans
      (key h (inf_le_inf_left U inf_le_right) inf_le_right (sf j))

/-- The direct image of the restriction to an open: `W ↦ M(U ⊓ W)`. -/
def openDirectImage (U : Opens X) : SheafOfModules.{u} R ⥤ SheafOfModules.{u} R where
  obj M := ⟨(PresheafOfModules.pushforward (interRing U)).obj M.val, isSheaf_openDirectImage U M⟩
  map f := ⟨(PresheafOfModules.pushforward (interRing U)).map f.val⟩

/-- The restriction to `U ⊓ W` of a section over `W`, as a section supported in `U`. -/
def toSupported (U : Opens X) (A : SheafOfModules.{u} R) {W : Opens X} (s : A.val.obj (op W)) :
    (sectionsSupportedIn A U).val.obj (op (U ⊓ W)) :=
  ⟨restrictSection A inf_le_right s, fun _ hx hxU => absurd hx.1 hxU⟩

variable {U : Opens X} {A B : SheafOfModules.{u} R}

/-- The map to the direct image attached to a map out of the sections supported in `U`. -/
def toDirectImage (f : sectionsSupportedIn A U ⟶ B) : A ⟶ (openDirectImage U).obj B :=
  ⟨PresheafOfModules.homMk
    { app := fun W => AddCommGrpCat.ofHom
        { toFun := fun s => f.val.app (op (U ⊓ W.unop)) (toSupported U A s)
          map_zero' := (congrArg (f.val.app (op (U ⊓ W.unop))) (Subtype.ext (map_zero _))).trans
            (map_zero (f.val.app (op (U ⊓ W.unop))).hom)
          map_add' := fun s t => by
            refine Eq.trans ?_ ((f.val.app (op (U ⊓ W.unop))).hom.map_add _ _)
            exact congrArg _ (Subtype.ext (map_add _ s t)) }
      naturality := fun W W' g => by
        ext s
        refine Eq.trans ?_ (restrictSection_app f
          (inf_le_inf_left U g.unop.le) (toSupported U A s)).symm
        refine congrArg (f.val.app (op (U ⊓ W'.unop))) (Subtype.ext ?_)
        exact (restrictSection_restrictSection A _ _ s).trans
          (restrictSection_restrictSection A _ _ s).symm }
    fun W r s => by
      refine Eq.trans (congrArg (f.val.app (op (U ⊓ W.unop))) (Subtype.ext ?_))
        ((f.val.app (op (U ⊓ W.unop))).hom.map_smul
          (R.obj.map (homOfLE (inf_le_right : U ⊓ W.unop ≤ W.unop)).op r) (toSupported U A s))
      exact PresheafOfModules.map_smul A.val (homOfLE inf_le_right).op r s⟩

/-- A section glues a map to the direct image with zero off the open. -/
def IsGlued (g : A ⟶ (openDirectImage U).obj B) {W : Opens X} (s : A.val.obj (op W))
    (t : B.val.obj (op W)) : Prop :=
  restrictSection B (inf_le_right : U ⊓ W ≤ W) t = g.val.app (op W) s ∧
    t ∈ (supportedInSubmodule B U).obj (op W)

variable (g : A ⟶ (openDirectImage U).obj B)

/-- Restriction of a map to the direct image. -/
theorem app_restrictSection {V W : Opens X} (h : V ≤ W) (s : A.val.obj (op W)) :
    (g.val.app (op V) (restrictSection A h s) : B.val.obj (op (U ⊓ V))) =
      restrictSection B (inf_le_inf_left U h) (g.val.app (op W) s) :=
  (restrictSection_app g h s).symm

/-- A supported section has a unique glued image. -/
theorem existsUnique_isGlued {W : Opens X} (s : (sectionsSupportedIn A U).val.obj (op W)) :
    ∃! t, IsGlued g s.1 t := by
  let F : TopCat.Sheaf AddCommGrpCat X := ⟨_, B.isSheaf⟩
  let ι := Option {V : Opens X // ∃ h : V ≤ W, restrictSection A h s.1 = 0}
  let V : ι → Opens X := fun i => i.elim (U ⊓ W) Subtype.val
  let sf : ∀ i, B.val.obj (op (V i))
    | none => g.val.app (op W) s.1
    | some _ => 0
  have hle : ∀ i, V i ≤ W
    | none => inf_le_right
    | some T => T.2.1
  have hcov : W ≤ iSup V := fun x hx => by
    by_cases hxU : x ∈ U
    · exact Opens.mem_iSup.2 ⟨none, hxU, hx⟩
    · obtain ⟨T, hT, hxT, hsT⟩ := s.2 x hx hxU
      exact Opens.mem_iSup.2 ⟨some ⟨T, hT, hsT⟩, hxT⟩
  have hzero : ∀ (T : Opens X) (h : T ≤ W), restrictSection A h s.1 = 0 → ∀ (Q : Opens X)
      (h' : Q ≤ U ⊓ W), Q ≤ T →
      restrictSection B h' (g.val.app (op W) s.1 : B.val.obj (op (U ⊓ W))) = 0 := by
    intro T h h0 Q h' hQ
    have e0 : (g.val.app (op T) (restrictSection A h s.1) : B.val.obj (op (U ⊓ T))) = 0 :=
      (congrArg _ h0).trans (map_zero (g.val.app (op T)).hom)
    exact (restrictSection_restrictSection B (le_inf (h'.trans inf_le_left) hQ)
      (inf_le_inf_left U h) _).symm.trans ((congrArg (restrictSection B _)
        ((app_restrictSection g h s.1).symm.trans e0)).trans (map_zero _))
  have hcompat : TopCat.Presheaf.IsCompatible F.obj V sf := by
    rintro (_ | T) (_ | T')
    · rfl
    · exact (hzero T'.1 T'.2.1 T'.2.2 _ inf_le_left inf_le_right).trans (map_zero _).symm
    · exact (map_zero _).trans (hzero T.1 T.2.1 T.2.2 _ inf_le_right inf_le_left).symm
    · exact (map_zero _).trans (map_zero _).symm
  obtain ⟨t, ht, huniq⟩ := F.existsUnique_gluing' V W (fun i => homOfLE (hle i)) hcov sf hcompat
  refine ⟨t, ⟨ht none, fun x hx hxU => ?_⟩, fun t' ht' => ?_⟩
  · obtain ⟨T, hT, hxT, hsT⟩ := s.2 x hx hxU
    exact ⟨T, hT, hxT, ht (some ⟨T, hT, hsT⟩)⟩
  · refine TopCat.Presheaf.IsSheaf.section_ext B.isSheaf fun x hx => ?_
    by_cases hxU : x ∈ U
    · exact ⟨U ⊓ W, inf_le_right, ⟨hxU, hx⟩, ht'.1.trans (ht none).symm⟩
    · obtain ⟨T, hT, hxT, hsT⟩ := s.2 x hx hxU
      obtain ⟨T', hT', hxT', hsT'⟩ := ht'.2 x hx hxU
      refine ⟨T ⊓ T', inf_le_left.trans hT, ⟨hxT, hxT'⟩, ?_⟩
      exact ((restrictSection_restrictSection B inf_le_right hT' t').symm.trans
        ((congrArg (restrictSection B _) hsT').trans (map_zero _))).trans
        ((restrictSection_restrictSection B inf_le_left hT t).symm.trans
          ((congrArg (restrictSection B _) (ht (some ⟨T, hT, hsT⟩))).trans (map_zero _))).symm

/-- The glued image of a supported section. -/
def gluedImage {W : Opens X} (s : (sectionsSupportedIn A U).val.obj (op W)) : B.val.obj (op W) :=
  (existsUnique_isGlued g s).choose

theorem isGlued_gluedImage {W : Opens X} (s : (sectionsSupportedIn A U).val.obj (op W)) :
    IsGlued g s.1 (gluedImage g s) :=
  (existsUnique_isGlued g s).choose_spec.1

theorem eq_gluedImage {W : Opens X} (s : (sectionsSupportedIn A U).val.obj (op W))
    {t : B.val.obj (op W)} (h : IsGlued g s.1 t) : t = gluedImage g s :=
  (existsUnique_isGlued g s).choose_spec.2 t h

/-- The map out of the supported sections attached to a map to the direct image. -/
def ofDirectImage : sectionsSupportedIn A U ⟶ B :=
  ⟨PresheafOfModules.homMk
    { app := fun W => AddCommGrpCat.ofHom
        { toFun := fun s => gluedImage g s
          map_zero' := (eq_gluedImage g 0
            ⟨(map_zero _).trans (map_zero (g.val.app W).hom).symm, zero_mem _⟩).symm
          map_add' := fun s s' => (eq_gluedImage g (s + s')
            ⟨((restrictSection B _).map_add _ _).trans
              ((congrArg₂ (· + ·) (isGlued_gluedImage g s).1 (isGlued_gluedImage g s').1).trans
                ((g.val.app W).hom.map_add s.1 s'.1).symm),
              add_mem (isGlued_gluedImage g s).2 (isGlued_gluedImage g s').2⟩).symm }
      naturality := fun W W' f => by
        obtain ⟨W⟩ := W
        obtain ⟨W'⟩ := W'
        ext s
        refine (eq_gluedImage g _ ⟨?_, ?_⟩).symm
        · exact (restrictSection_restrictSection B inf_le_right f.unop.le (gluedImage g s)).trans
            ((restrictSection_restrictSection B (inf_le_inf_left U f.unop.le) inf_le_right
              (gluedImage g s)).symm.trans
              ((congrArg (restrictSection B _) (isGlued_gluedImage g s).1).trans
                (app_restrictSection g f.unop.le s.1).symm))
        · exact (supportedInSubmodule B U).map f (isGlued_gluedImage g s).2 }
    fun W r s => by
      refine (eq_gluedImage g (r • s) ⟨?_, Submodule.smul_mem _ r (isGlued_gluedImage g s).2⟩).symm
      refine (PresheafOfModules.map_smul B.val (homOfLE inf_le_right).op r _).trans ?_
      refine (congrArg (R.obj.map (homOfLE (inf_le_right : U ⊓ W.unop ≤ W.unop)).op r • ·)
        (isGlued_gluedImage g s).1).trans ?_
      exact ((g.val.app W).hom.map_smul r s.1).symm⟩

/-- Maps out of the sections supported in `U` are maps to the direct image from `U`. -/
def supportedHomEquiv (A B : SheafOfModules.{u} R) :
    (sectionsSupportedIn A U ⟶ B) ≃ (A ⟶ (openDirectImage U).obj B) where
  toFun := toDirectImage
  invFun := ofDirectImage
  left_inv f := by
    refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun W => ?_)
    obtain ⟨W⟩ := W
    ext s
    refine (eq_gluedImage (toDirectImage f) s ⟨?_, fun x hx hxU => ?_⟩).symm
    · exact restrictSection_app f _ s
    · obtain ⟨T, hT, hxT, hsT⟩ := s.2 x hx hxU
      refine ⟨T, hT, hxT, (restrictSection_app f hT s).trans ?_⟩
      exact (congrArg _ (Subtype.ext hsT)).trans (map_zero (f.val.app (op T)).hom)
  right_inv g := by
    refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun W => ?_)
    obtain ⟨W⟩ := W
    ext s
    have h := (isGlued_gluedImage g (toSupported U A s)).1
    have e := app_restrictSection g (inf_le_right : U ⊓ W ≤ W) s
    have hle : U ⊓ W ≤ U ⊓ (U ⊓ W) := le_inf inf_le_left le_rfl
    exact (restrictSection_self B _).symm.trans
      ((restrictSection_restrictSection B hle inf_le_right _).symm.trans
        ((congrArg (restrictSection B hle) (h.trans e)).trans
          ((restrictSection_restrictSection B hle _ _).trans (restrictSection_self B _))))

/-- The sections supported in an open are left adjoint to the direct image from it. -/
def openDirectImageAdj (U : Opens X) :
    sectionsSupportedInFunctor (R := R) U ⊣ openDirectImage U :=
  Adjunction.mkOfHomEquiv
    { homEquiv := supportedHomEquiv
      homEquiv_naturality_left_symm := fun {A A'} {B} f g => (supportedHomEquiv A B).injective <| by
        refine ((supportedHomEquiv A B).apply_symm_apply _).trans ?_
        refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun W => ?_)
        ext s
        refine (ConcreteCategory.congr_hom (congrArg (fun φ => φ.val.app W)
          ((supportedHomEquiv A' B).apply_symm_apply g)) (f.val.app W s)).symm.trans ?_
        refine congrArg (((supportedHomEquiv A' B).symm g).val.app (op (U ⊓ W.unop)))
          (Subtype.ext ?_)
        exact restrictSection_app f _ s
      homEquiv_naturality_right := fun f g => rfl }

instance (U : Opens X) : (openDirectImage (R := R) U).Additive where
  map_add := rfl

instance (U : Opens X) : (sectionsSupportedInFunctor (R := R) U).PreservesMonomorphisms where
  preserves {M N} f _ := by
    have : Mono (sectionsSupportedInMap f U ≫ sectionsSupportedInι N U) := by
      rw [sectionsSupportedInMap_ι]
      exact mono_comp _ _
    exact mono_of_mono (sectionsSupportedInMap f U) (sectionsSupportedInι N U)

instance (U : Opens X) : (sectionsSupportedInFunctor (R := R) U).Additive :=
  (openDirectImageAdj U).left_adjoint_additive

instance (U : Opens X) : (sectionsSupportedInFunctor (R := R) U).IsLeftAdjoint :=
  (openDirectImageAdj U).isLeftAdjoint

/-- The sections supported in an open are exact. -/
instance (U : Opens X) : PreservesFiniteLimits (sectionsSupportedInFunctor (R := R) U) :=
  have : (sectionsSupportedInFunctor (R := R) U).PreservesHomology :=
    Functor.preservesHomology_of_preservesMonos_and_cokernels _
  Functor.preservesFiniteLimits_of_preservesHomology _

/-- The direct image from an open of an injective module is injective. -/
theorem injective_openDirectImage (U : Opens X) (I : SheafOfModules.{u} R) [hI : Injective I] :
    Injective ((openDirectImage U).obj I) :=
  (openDirectImageAdj U).map_injective I hI

end LanglandsStatement
