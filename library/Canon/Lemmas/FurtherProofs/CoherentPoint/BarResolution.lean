import Canon.AlgebraicTopology.Quasicategory.MappingSpace
import Canon.Lemmas.FurtherProofs.CoherentPoint.Chains
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Homology.Functor
import Mathlib.AlgebraicTopology.ExtraDegeneracy
import Mathlib.CategoryTheory.Abelian.Projective.Ext
import Mathlib.CategoryTheory.Elements

/-!
# The cohomology of a category of elements as extensions of functors

Let `T` be a functor from a small category `C` to sets. The free abelian groups on the chains
`e₀ ← ⋯ ← eₙ` of elements of `T` with an arrow from `e₀` to an object of `C` form a projective
resolution of the functor of the free abelian groups on the values of `T`: a chain over `c` extends
by the element that it gives at `c`. Transformations from this resolution to a functor `G` are the
cochains of the category of elements with coefficients in `G`.

## Main definitions

* `CoherentPoint.overChains`: the chains of elements over the objects of `C`.
* `CoherentPoint.extraDegeneracy`: the extension of a chain over an object by an element there.
* `CoherentPoint.chainsResolution`: the projective resolution.

## Main results

* `CoherentPoint.cohomologyVanishes_elements`: the cohomology of the category of elements vanishes
  in the degrees in which the free abelian groups on `T` have no extensions.

Original citation: Gabriel, Zisman, Calculus of fractions and homotopy theory.
See more: Kırtışoğlu and Yalçın, Thomason cohomology and Quillen's Theorem A, arXiv:2503.14659,
Section 2.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology

universe w

namespace CoherentPoint

/-- The augmentation of a simplicial object of a functor category is a quasi-isomorphism if it is
one at every object. -/
theorem quasiIso_ε_of_evaluation {I A : Type*} [Category* I] [Category* A] [Abelian A]
    (X : SimplicialObject.Augmented (I ⥤ A))
    (h : ∀ i, QuasiIso (AlternatingFaceMapComplex.ε.app
      (((SimplicialObject.Augmented.whiskering _ _).obj ((evaluation I A).obj i)).obj X))) :
    QuasiIso (AlternatingFaceMapComplex.ε.app X) := by
  refine (HomologicalComplex.quasiIso_iff_evaluation _).2 fun i => ?_
  let F := (evaluation I A).obj i
  let Y := ((SimplicialObject.Augmented.whiskering _ _).obj F).obj X
  let ε : AlternatingFaceMapComplex.obj Y.left ⟶ (ChainComplex.single₀ A).obj Y.right :=
    AlternatingFaceMapComplex.ε.app Y
  have hε : QuasiIso ε := h i
  let e : (F.mapHomologicalComplex _).obj (AlternatingFaceMapComplex.obj X.left) ≅
      AlternatingFaceMapComplex.obj Y.left :=
    HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) fun a b hab => by
      obtain rfl : b + 1 = a := hab
      refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
      change (AlternatingFaceMapComplex.obj Y.left).d (b + 1) b =
        F.map ((AlternatingFaceMapComplex.obj X.left).d (b + 1) b)
      rw [AlternatingFaceMapComplex.obj_d_eq, AlternatingFaceMapComplex.obj_d_eq, F.map_sum]
      exact Finset.sum_congr rfl fun j _ => (F.map_zsmul (f := X.left.δ j)).symm
  let e' := (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.down ℕ) 0).app X.right
  have he : (F.mapHomologicalComplex _).map (AlternatingFaceMapComplex.ε.app X) ≫ e'.hom =
      e.hom ≫ ε := by
    refine HomologicalComplex.to_single_hom_ext ?_
    have h₀ : ε.f 0 = (X.hom.app (op ⦋0⦌)).app i :=
      (AlternatingFaceMapComplex.ε_app_f_zero Y).trans (Category.comp_id _)
    refine Eq.trans ?_ ((Category.id_comp (ε.f 0)).trans h₀).symm
    simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
      AlternatingFaceMapComplex.ε_app_f_zero, Iso.app_hom, e',
      HomologicalComplex.singleMapHomologicalComplex_hom_app_self, ChainComplex.single₀ObjXSelf,
      Iso.refl_hom, Iso.refl_inv]
    exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans (Category.comp_id _)
  have : QuasiIso ((F.mapHomologicalComplex _).map (AlternatingFaceMapComplex.ε.app X) ≫ e'.hom) :=
    he ▸ quasiIso_comp e.hom ε
  exact quasiIso_of_comp_right _ e'.hom

/-- The arrows of a longer chain from its new first object. -/
theorem precomp_map_zero {D : Type*} [Category* D] {n : ℕ} (s : ComposableArrows D n) {X : D}
    (F : X ⟶ s.left) (j : Fin (n + 1)) (f : (0 : Fin (n + 2)) ⟶ j.succ) :
    (s.precomp F).map f = F ≫ s.map (homOfLE (Fin.zero_le j)) := by
  induction j using Fin.cases with
  | zero => exact ((congrArg (F ≫ ·) (s.map_id _)).trans (Category.comp_id F)).symm
  | succ j => rfl

/-- Adding a first object to a chain commutes with the maps of ordinals that keep it. -/
theorem nerve_map_addBottom {D : Type*} [Category* D] {m n : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌)
    (s : ComposableArrows D n) {X : D} (F : X ⟶ s.left) :
    (nerve D).map (SimplexCategory.addBottom.map φ).op (s.precomp F) =
      ComposableArrows.precomp ((nerve D).map φ.op s)
        (F ≫ s.map (homOfLE (Fin.zero_le (φ.toOrderHom 0)))) := by
  refine Functor.hext (Fin.cases rfl fun _ => rfl) ?_
  intro i j f
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => rfl
    | succ j =>
      refine heq_of_eq (((precomp_map_zero s F (φ.toOrderHom j) (homOfLE (Fin.zero_le _))).trans
        ?_).trans (precomp_map_zero ((nerve D).map φ.op s)
          (F ≫ s.map (homOfLE (Fin.zero_le (φ.toOrderHom 0)))) j f).symm)
      exact (congrArg (F ≫ ·) (s.map_comp (homOfLE (Fin.zero_le (φ.toOrderHom 0)))
        (homOfLE (φ.toOrderHom.monotone (Fin.zero_le (n := m + 1) j))))).trans
          (Category.assoc _ _ _).symm
  | succ i =>
    induction j using Fin.cases with
    | zero => exact absurd (leOfHom f) (not_le.2 (Fin.succ_pos _))
    | succ j => rfl

variable {C : Type} [SmallCategory C] (T : C ⥤ Type)

/-- A chain of elements of `T` with an arrow from its first object to `c`. -/
structure OverChain (n : ℕ) (c : C) where
  /-- The chain. -/
  chain : ComposableArrows T.Elementsᵒᵖ n
  /-- The arrow from its first object. -/
  hom : chain.left.unop.1 ⟶ c

variable {T} in
theorem OverChain.mk_congr {n : ℕ} {c : C} {s : ComposableArrows T.Elementsᵒᵖ n}
    {f g : s.left.unop.1 ⟶ c} (h : f = g) : OverChain.mk s f = OverChain.mk s g :=
  congrArg _ h

variable {T} in
theorem OverChain.mk_congr_heq {n : ℕ} {c : C} {s t : ComposableArrows T.Elementsᵒᵖ n} (h : s = t)
    {f : s.left.unop.1 ⟶ c} {g : t.left.unop.1 ⟶ c} (h' : HEq f g) :
    OverChain.mk s f = OverChain.mk t g := by
  subst h h'
  rfl

/-- The chains of elements of `T` with an arrow from the first object to an object of `C`. -/
def overChains : SimplicialObject (C ⥤ Type) where
  obj n :=
    { obj c := OverChain T n.unop.len c
      map g := ↾fun x => ⟨x.chain, x.hom ≫ g⟩ }
  map φ :=
    { app c := ↾fun x => ⟨(nerve _).map φ x.chain,
        (x.chain.map (homOfLE (Fin.zero_le (φ.unop.toOrderHom 0)))).unop.1 ≫ x.hom⟩
      naturality c c' g := by
        ext x
        exact OverChain.mk_congr (Category.assoc _ _ _).symm }
  map_id n := by
    ext c x
    refine OverChain.mk_congr (s := x.chain) (Eq.trans ?_ (Category.id_comp x.hom))
    exact congrArg (fun h => h.unop.1 ≫ x.hom) (x.chain.map_id 0)
  map_comp φ ψ := by
    ext c x
    refine OverChain.mk_congr (Eq.trans ?_ (Category.assoc _ _ _))
    exact congrArg (fun h => h.unop.1 ≫ x.hom)
      (x.chain.map_comp (homOfLE (Fin.zero_le (φ.unop.toOrderHom 0))) (homOfLE
        (φ.unop.toOrderHom.monotone (Fin.zero_le (ψ.unop.toOrderHom 0)))))

/-- The element that a chain gives at an object does not change under maps of ordinals. -/
theorem map_element {n m : SimplexCategoryᵒᵖ} (φ : n ⟶ m) {c : C}
    (x : OverChain T n.unop.len c) :
    T.map (((overChains T).map φ).app c x).hom (((overChains T).map φ).app c x).chain.left.unop.2 =
      T.map x.hom x.chain.left.unop.2 :=
  (T.map_comp_apply _ _ _).trans (congrArg (T.map x.hom)
    (x.chain.map (homOfLE (Fin.zero_le (φ.unop.toOrderHom 0)))).unop.2)

/-- The chains of elements over objects, with the element that a chain gives at the object. -/
def augmentedOverChains : SimplicialObject.Augmented (C ⥤ Type) where
  left := overChains T
  right := T
  hom :=
    { app n :=
        { app c := ↾fun x : OverChain T n.unop.len c => T.map x.hom x.chain.left.unop.2
          naturality c c' g := by
            ext x
            exact T.map_comp_apply _ _ _ }
      naturality n m φ := by
        ext c x
        exact map_element T φ x }

variable {T}

/-- A chain over `c` extended by an element over `c`. -/
def OverChain.extend {n : ℕ} {c : C} (x : OverChain T n c) (t : T.obj c)
    (h : T.map x.hom x.chain.left.unop.2 = t) : OverChain T (n + 1) c :=
  ⟨x.chain.precomp (X := op ⟨c, t⟩) (Quiver.Hom.op ⟨x.hom, h⟩), 𝟙 c⟩

theorem OverChain.extend_congr {n : ℕ} {c : C} {x : OverChain T n c} {t t' : T.obj c}
    (h : T.map x.hom x.chain.left.unop.2 = t) (h' : T.map x.hom x.chain.left.unop.2 = t') :
    x.extend t h = x.extend t' h' := by
  subst h h'
  rfl

/-- Extending a chain commutes with the maps of ordinals that keep the new first object. -/
theorem map_extend {m n : ℕ} {c : C} (φ : ⦋m⦌ ⟶ ⦋n⦌) (x : OverChain T n c) (t : T.obj c)
    (h : T.map x.hom x.chain.left.unop.2 = t) :
    ((overChains T).map (SimplexCategory.addBottom.map φ).op).app c (x.extend t h) =
      OverChain.extend (((overChains T).map φ.op).app c x) t ((map_element T φ.op x).trans h) :=
  OverChain.mk_congr_heq (nerve_map_addBottom φ x.chain _) (heq_of_eq (Category.comp_id (𝟙 c)))

/-- The face of an extended object of `C` opposite to the old object. -/
theorem map_extend_zero {c : C} (x : OverChain T 0 c) (t : T.obj c)
    (h : T.map x.hom x.chain.left.unop.2 = t) :
    ((overChains T).map (SimplexCategory.δ (n := 0) 1).op).app c (x.extend t h) =
      (⟨ComposableArrows.mk₀ (op ⟨c, t⟩), 𝟙 c⟩ : OverChain T 0 c) :=
  OverChain.mk_congr_heq (s := (nerve _).map (SimplexCategory.δ (n := 0) 1).op (x.extend t h).chain)
    (t := ComposableArrows.mk₀ (op ⟨c, t⟩)) (ComposableArrows.ext₀ rfl)
    (heq_of_eq (Category.comp_id (𝟙 c)))

variable (T) in
/-- The chains of elements over one object. -/
abbrev chainsAt (c : C) : SimplicialObject.Augmented Type :=
  ((SimplicialObject.Augmented.whiskering _ _).obj ((evaluation C Type).obj c)).obj
    (augmentedOverChains T)

/-- A face of the old vertices keeps the new one. -/
theorem addBottom_map_δ {n : ℕ} (i : Fin (n + 2)) :
    SimplexCategory.addBottom.map (SimplexCategory.δ i) = SimplexCategory.δ i.succ := by
  ext j : 3
  induction j using Fin.cases with
  | zero => exact (Fin.succ_succAbove_zero i).symm
  | succ j => exact (Fin.succ_succAbove_succ i j).symm

/-- A degeneracy of the old vertices keeps the new one. -/
theorem addBottom_map_σ {n : ℕ} (i : Fin (n + 1)) :
    SimplexCategory.addBottom.map (SimplexCategory.σ i) = SimplexCategory.σ i.succ := by
  ext j : 3
  induction j using Fin.cases with
  | zero => exact (Fin.predAbove_right_zero (i := i.succ)).symm
  | succ j => exact (Fin.succ_predAbove_succ i j).symm

/-- Extending a chain over `c` by its element at `c` is an extra degeneracy. -/
def extraDegeneracy (c : C) : (chainsAt T c).ExtraDegeneracy where
  s' := ↾fun t : T.obj c => (⟨ComposableArrows.mk₀ (op ⟨c, t⟩), 𝟙 c⟩ : OverChain T 0 c)
  s n := ↾fun x : OverChain T n c => x.extend _ rfl
  s'_comp_ε := by
    ext t
    exact T.map_id_apply c t
  s₀_comp_δ₁ := by
    ext x
    exact map_extend_zero x _ rfl
  s_comp_δ₀ n := by
    ext x
    exact OverChain.mk_congr (Category.comp_id _)
  s_comp_δ n i := by
    ext x
    exact ((congrArg (fun φ : ⦋n + 1⦌ ⟶ ⦋n + 2⦌ => ((overChains T).map φ.op).app c
      (OverChain.extend x _ rfl)) (addBottom_map_δ i).symm).trans
        (map_extend (SimplexCategory.δ i) x _ rfl)).trans (OverChain.extend_congr _ _)
  s_comp_σ n i := by
    ext x
    exact ((congrArg (fun φ : ⦋n + 2⦌ ⟶ ⦋n + 1⦌ => ((overChains T).map φ.op).app c
      (OverChain.extend x _ rfl)) (addBottom_map_σ i).symm).trans
        (map_extend (SimplexCategory.σ i) x _ rfl)).trans (OverChain.extend_congr _ _)

variable (T) in
/-- The free abelian groups on the chains of elements over objects. -/
noncomputable abbrev freeChains : SimplicialObject.Augmented (C ⥤ AddCommGrpCat.{0}) :=
  ((SimplicialObject.Augmented.whiskering _ _).obj
    ((Functor.whiskeringRight C Type AddCommGrpCat).obj AddCommGrpCat.free)).obj
      (augmentedOverChains T)

variable {G : C ⥤ AddCommGrpCat.{0}} {n : ℕ}

/-- The value of a transformation at a chain over its own first object. -/
noncomputable def cochain (s : ComposableArrows T.Elementsᵒᵖ n) :
    ((freeChains T).left.obj (op ⦋n⦌) ⟶ G) →+ G.obj s.left.unop.1 :=
  AddMonoidHom.mk' (fun f => f.app _ (FreeAbelianGroup.of (⟨s, 𝟙 _⟩ : OverChain T n _)))
    fun _ _ => rfl

/-- A transformation is determined by its values at chains over their first objects. -/
theorem app_of (f : (freeChains T).left.obj (op ⦋n⦌) ⟶ G) {c : C} (x : OverChain T n c) :
    f.app c (FreeAbelianGroup.of x) = G.map x.hom (cochain x.chain f) := by
  have h := NatTrans.naturality_apply f x.hom
    (FreeAbelianGroup.of (⟨x.chain, 𝟙 _⟩ : OverChain T n _))
  refine Eq.trans (congrArg (f.app c) ?_) h
  refine Eq.trans ?_ (FreeAbelianGroup.map_of_apply _).symm
  exact congrArg FreeAbelianGroup.of (OverChain.mk_congr (Category.id_comp x.hom).symm)

theorem freeChains_hom_ext {f g : (freeChains T).left.obj (op ⦋n⦌) ⟶ G}
    (h : ∀ s, cochain s f = cochain s g) : f = g := by
  ext c : 2
  refine AddCommGrpCat.hom_ext (FreeAbelianGroup.lift_ext _ _ fun x => ?_)
  exact (app_of f x).trans ((congrArg (G.map x.hom) (h x.chain)).trans (app_of g x).symm)

/-- The transformation with given values at the chains. -/
noncomputable def ofCochain (b : ∀ s : ComposableArrows T.Elementsᵒᵖ n, G.obj s.left.unop.1) :
    (freeChains T).left.obj (op ⦋n⦌) ⟶ G where
  app c := AddCommGrpCat.ofHom
    (FreeAbelianGroup.lift fun x : OverChain T n c => G.map x.hom (b x.chain))
  naturality c c' g := AddCommGrpCat.hom_ext (FreeAbelianGroup.lift_ext _ _
    fun x : OverChain T n c =>
      ((congrArg (FreeAbelianGroup.lift fun x : OverChain T n c' => G.map x.hom (b x.chain))
        (FreeAbelianGroup.map_of_apply x)).trans (FreeAbelianGroup.lift_apply_of _ _)).trans
          ((G.map_comp_apply x.hom g (b x.chain)).trans
            (congrArg (G.map g) (FreeAbelianGroup.lift_apply_of _ _).symm)))

theorem cochain_ofCochain (b : ∀ s : ComposableArrows T.Elementsᵒᵖ n, G.obj s.left.unop.1)
    (s : ComposableArrows T.Elementsᵒᵖ n) : cochain s (ofCochain b) = b s :=
  (FreeAbelianGroup.lift_apply_of _ _).trans (G.map_id_apply _ _)

/-- The free abelian groups on the chains of one length are projective. -/
theorem projective_freeChains : Projective ((freeChains T).left.obj (op ⦋n⦌)) where
  factors {M N} f e _ := by
    have h (c : C) : Function.Surjective (e.app c) :=
      (AddCommGrpCat.epi_iff_surjective _).1 inferInstance
    choose b hb using fun s : ComposableArrows T.Elementsᵒᵖ n => h _ (cochain s f)
    refine ⟨ofCochain b, freeChains_hom_ext fun s => ?_⟩
    exact (congrArg (e.app _) (cochain_ofCochain b s)).trans (hb s)

variable (T) in
/-- The resolution of the free abelian groups on the elements of `T` by those on their chains. -/
noncomputable def chainsResolution : ProjectiveResolution (T ⋙ AddCommGrpCat.free) where
  complex := AlternatingFaceMapComplex.obj (freeChains T).left
  projective _ := projective_freeChains
  π := AlternatingFaceMapComplex.ε.app (freeChains T)
  quasiIso := quasiIso_ε_of_evaluation (freeChains T) fun c =>
    inferInstanceAs (QuasiIso ((extraDegeneracy c).map AddCommGrpCat.free).homotopyEquiv.hom)

/-- The values of the composite of a transformation with the boundary. -/
theorem cochain_d_comp (f : (freeChains T).left.obj (op ⦋n⦌) ⟶ G)
    (s : ComposableArrows T.Elementsᵒᵖ (n + 1)) :
    cochain s ((AlternatingFaceMapComplex.obj (freeChains T).left).d (n + 1) n ≫ f) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (CategoryOfElements.π T ⋙ G).map (faceHom s i)
        (cochain ((nerve T.Elementsᵒᵖ).δ i s) f) := by
  rw [AlternatingFaceMapComplex.obj_d_eq, Preadditive.sum_comp, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Preadditive.zsmul_comp, map_zsmul]
  refine congrArg (((-1 : ℤ) ^ (i : ℕ)) • ·) ?_
  refine (congrArg (f.app _) (FreeAbelianGroup.map_of_apply _)).trans ((app_of f _).trans ?_)
  exact congrArg (fun h => G.map h (cochain ((nerve T.Elementsᵒᵖ).δ i s) f)) (Category.comp_id _)

/-- If the free abelian groups on a functor to sets have no extensions of degree `n + 1` by `G`,
then the cohomology of the category of its elements with coefficients in `G` vanishes in this
degree. -/
theorem cohomologyVanishes_elements [HasExt.{w} (C ⥤ AddCommGrpCat.{0})] (T : C ⥤ Type)
    (G : C ⥤ AddCommGrpCat.{0}) (n : ℕ)
    (h : Subsingleton (Abelian.Ext.{w} (T ⋙ AddCommGrpCat.free) G (n + 1))) :
    CohomologyVanishes (CategoryOfElements.π T ⋙ G) n := by
  intro c hc
  let R := chainsResolution T
  let f : R.complex.X (n + 1) ⟶ G := ofCochain c
  have hf : R.complex.d (n + 2) (n + 1) ≫ f = 0 := freeChains_hom_ext fun s => by
    refine (cochain_d_comp f s).trans (Eq.trans ?_ ((hc s).trans (map_zero (cochain s)).symm))
    exact Finset.sum_congr rfl fun i _ => congrArg (fun x => (-1 : ℤ) ^ (i : ℕ) •
      (CategoryOfElements.π T ⋙ G).map (faceHom s i) x) (cochain_ofCochain c _)
  obtain ⟨g, hg⟩ := (R.extMk_eq_zero_iff f (n + 2) rfl hf n rfl).1 (Subsingleton.elim _ _)
  exact ⟨fun s => cochain s g, fun s => (cochain_d_comp g s).symm.trans
    ((congrArg (cochain s) hg).trans (cochain_ofCochain c s))⟩

end CoherentPoint
