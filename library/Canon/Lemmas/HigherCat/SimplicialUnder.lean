/-
Theorem B for simplicial groupoids.
-/
import Canon.Lemmas.AdditionalLemmas.PBordSegal.FibreInclusion
import Canon.Lemmas.AdditionalLemmas.PBordSegal.SharpPullback
import Canon.Lemmas.CobordismGeneral.GeneralLinear.ConstantChains
import Canon.Lemmas.FurtherTheory.AnimatedEquivalence.FibrantSheaf
import Canon.Lemmas.HigherCat.HomotopyPullbackPasting
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

/-!
# The homotopy fibre of a map of simplicial groupoids

Let `F : C ⟶ D` be a map of simplicial categories, and let `x` be an object of `D` over the point.
The objects `c` of `C` with an arrow from `x` to `F c`, where `x` stands for the constant object
over a simplex, form a simplicial category.  Suppose that the levels of `D` are groupoids, and that
every object over a simplex is isomorphic to a constant one.  Then the classifying space of these
arrows is the homotopy fibre of the classifying space of `F` at `x`: the arrows of `D` act on the
arrows from `x`, and so the latter lie over the objects by a sharp map.

## Main definitions and results

* `HigherCat.simplicialUnder`: the simplicial category of arrows from `x` to objects `F c`.
* `HigherCat.diagNerve`: the classifying space of a simplicial category.
* `HigherCat.isSharp_of_isPullback`: a space with a transitive action is sharp over the objects.
* `HigherCat.isHomotopyPullback_simplicialUnder`: the homotopy fibre.
* `HigherCat.isWeakEquivalence_toUnit_simplicialUnder`: the arrows from `x` are contractible.
-/

universe u

open CategoryTheory Opposite Simplicial Limits Published2.SharpMap
open AdditionalLemmas.PBordSegal FurtherTheory.AnimatedEquivalence
open MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

section Action

variable {M O P A : SSet.{u}} {s t : M ⟶ O} {q : P ⟶ O} {a : A ⟶ M} {σ τ : A ⟶ P}

/-- Let `M` act on `P` over `O`, strictly invertibly: the pairs of `A` are given by the point `σ` of
`P` and the element `a` of `M`, or by the result `τ` and the element.  If every simplex of `O` is
carried to a constant one by a simplex of `M`, then `P` lies over `O` by a sharp map. -/
theorem isSharp_of_isPullback (hs : IsPullback σ a q s) (ht : IsPullback τ a q t)
    (h : ∀ ⦃n : ℕ⦄ (b : Δ[n] ⟶ O), ∃ (ψ : Δ[n] ⟶ M) (c : (Δ[n] : SSet.{u}) ⟶ Δ[0]) (o : Δ[0] ⟶ O),
      ψ ≫ s = b ∧ ψ ≫ t = c ≫ o) : IsSharp q := by
  refine isSharp_of_vertex fun n b v F T t' ρ k r sq sqv => ?_
  obtain ⟨ψ, c, o, rfl, hψ⟩ := h b
  have hc : ∀ {Z : SSet.{u}} (f g : Z ⟶ Δ[0]), f = g := fun f g =>
    SSet.stdSimplex.isTerminalObj₀.hom_ext f g
  obtain ⟨e, he₁, he₂⟩ := hs.exists_lift t' (ρ ≫ ψ) (by rw [sq.w, Category.assoc])
  subst he₁
  have sq' : IsPullback (e ≫ τ) ρ q (ψ ≫ t) := (IsPullback.of_right sq he₂ hs).paste_horiz ht
  let θ : Δ[n] ⊗ T ⟶ T := sq'.lift (snd _ _ ≫ e ≫ τ) (fst _ _) (by
    rw [Category.assoc, sq'.w, hψ, ← Category.assoc, ← Category.assoc, ← Category.assoc,
      hc ((snd _ _ ≫ ρ) ≫ c) (fst _ _ ≫ c)])
  have hθ₁ : θ ≫ e ≫ τ = snd _ _ ≫ e ≫ τ := sq'.lift_fst _ _ _
  have hθ₂ : θ ≫ ρ = fst _ _ := sq'.lift_snd _ _ _
  refine isWeakEquivalence_of_transport θ hθ₂ (fst _ _) rfl (SSet.ι₀_fst _) ?_ sqv
  refine (SSet.ι₁_fst _).trans (sq'.hom_ext ?_ ?_)
  · rw [Category.assoc, hθ₁, lift_snd_assoc]
  · rw [Category.assoc, hθ₂, lift_fst, Category.id_comp]

end Action

section StructuredArrow

variable {K C D : Type*} [Category* K] [Category* C] [Category* D] {F : C ⥤ D} {x : D}

theorem structuredArrow_ext {a b : StructuredArrow x F} (h : a.right = b.right)
    (h' : a.hom ≍ b.hom) : a = b := by
  obtain ⟨⟨⟨⟩⟩, a, f⟩ := a
  obtain ⟨⟨⟨⟩⟩, b, g⟩ := b
  obtain rfl : a = b := h
  obtain rfl := eq_of_heq h'
  rfl

theorem structuredArrow_hom_heq {a b a' b' : StructuredArrow x F} (ha : a = a') (hb : b = b')
    {f : a ⟶ b} {g : a' ⟶ b'} (h : f.right ≍ g.right) : f ≍ g := by
  subst ha hb
  exact heq_of_eq (StructuredArrow.ext _ _ (eq_of_heq h))

/-- Functors to a category of structured arrows agree when their objects and arrows agree. -/
theorem structuredArrow_functor_ext {P Q : K ⥤ StructuredArrow x F}
    (h : P ⋙ StructuredArrow.proj x F = Q ⋙ StructuredArrow.proj x F)
    (h' : ∀ i, (P.obj i).hom ≍ (Q.obj i).hom) : P = Q :=
  have hobj i := structuredArrow_ext (Functor.congr_obj h i) (h' i)
  Functor.hext hobj fun i j f => structuredArrow_hom_heq (hobj i) (hobj j)
    (Functor.hcongr_hom h f)

/-- A functor to the structured arrows over `F`, from its two parts. -/
theorem existsUnique_structuredArrow_functor (c : K ⥤ C) (d : K ⥤ StructuredArrow x (𝟭 D))
    (h : c ⋙ F = d ⋙ StructuredArrow.proj x _) :
    ∃! p : K ⥤ StructuredArrow x F,
      p ⋙ StructuredArrow.proj x F = c ∧ p ⋙ StructuredArrow.pre x F (𝟭 D) = d := by
  have h₀ i : (𝟭 D).obj (d.obj i).right = F.obj (c.obj i) := (Functor.congr_obj h i).symm
  let p : K ⥤ StructuredArrow x F :=
    { obj i := StructuredArrow.mk (Y := c.obj i) ((d.obj i).hom ≫ eqToHom (h₀ i))
      map {i j} f := StructuredArrow.homMk (c.map f) (by
        have h₁ : F.map (c.map f) = eqToHom (h₀ i).symm ≫ (d.map f).right ≫ eqToHom (h₀ j) :=
          Functor.congr_hom h f
        have h₂ : (d.obj i).hom ≫ (d.map f).right = (d.obj j).hom := StructuredArrow.w (d.map f)
        change ((d.obj i).hom ≫ eqToHom (h₀ i)) ≫ F.map (c.map f) = _ ≫ eqToHom (h₀ j)
        rw [h₁, ← h₂]
        simp)
      map_id i := StructuredArrow.ext _ _ (c.map_id i)
      map_comp f g := StructuredArrow.ext _ _ (c.map_comp f g) }
  refine ⟨p, ⟨rfl, structuredArrow_functor_ext h fun i => comp_eqToHom_heq _ _⟩, ?_⟩
  rintro q ⟨hq, rfl⟩
  exact structuredArrow_functor_ext hq fun i => (comp_eqToHom_heq _ _).symm

theorem map_heq (F : C ⥤ D) {a b a' b' : C} (ha : a = a') (hb : b = b') {f : a ⟶ b} {g : a' ⟶ b'}
    (h : f ≍ g) : F.map f ≍ F.map g := by
  subst ha hb
  rw [eq_of_heq h]

theorem comp_heq {a b c a' b' c' : C} (ha : a = a') (hb : b = b') (hc : c = c') {f : a ⟶ b}
    {g : b ⟶ c} {f' : a' ⟶ b'} {g' : b' ⟶ c'} (hf : f ≍ f') (hg : g ≍ g') :
    f ≫ g ≍ f' ≫ g' := by
  subst ha hb hc
  rw [eq_of_heq hf, eq_of_heq hg]

variable (x) in
/-- The composite of an arrow from `x` with a second arrow. -/
def structuredArrowComp : StructuredArrow x (Arrow.leftFunc : Arrow D ⥤ D) ⥤
    StructuredArrow x (𝟭 D) where
  obj a := StructuredArrow.mk (Y := a.right.right) (a.hom ≫ a.right.hom)
  map {a b} f := StructuredArrow.homMk f.right.right (by
    let u : x ⟶ a.right.left := a.hom
    let v : x ⟶ b.right.left := b.hom
    have h₁ : u ≫ f.right.left = v := StructuredArrow.w f
    have h₂ : f.right.left ≫ b.right.hom = a.right.hom ≫ f.right.right := f.right.w
    change (u ≫ a.right.hom) ≫ f.right.right = v ≫ b.right.hom
    rw [← h₁, Category.assoc, Category.assoc, h₂])

/-- In a groupoid a composite and its second factor determine the first factor. -/
theorem existsUnique_structuredArrowComp [IsGroupoid D] (c : K ⥤ Arrow D)
    (d : K ⥤ StructuredArrow x (𝟭 D)) (h : c ⋙ Arrow.rightFunc = d ⋙ StructuredArrow.proj x _) :
    ∃! p : K ⥤ StructuredArrow x (Arrow.leftFunc : Arrow D ⥤ D),
      p ⋙ StructuredArrow.proj x _ = c ∧ p ⋙ structuredArrowComp x = d := by
  have h₀ i : (𝟭 D).obj (d.obj i).right = (c.obj i).right := (Functor.congr_obj h i).symm
  let g i : x ⟶ (c.obj i).left := ((d.obj i).hom ≫ eqToHom (h₀ i)) ≫ inv (c.obj i).hom
  have hg i : g i ≫ (c.obj i).hom = (d.obj i).hom ≫ eqToHom (h₀ i) := by simp [g]
  let p : K ⥤ StructuredArrow x (Arrow.leftFunc : Arrow D ⥤ D) :=
    { obj i := StructuredArrow.mk (Y := c.obj i) (g i)
      map {i j} f := StructuredArrow.homMk (c.map f) (by
        have h₁ : (c.map f).right = eqToHom (h₀ i).symm ≫ (d.map f).right ≫ eqToHom (h₀ j) :=
          Functor.congr_hom h f
        have h₂ : (d.obj i).hom ≫ (d.map f).right = (d.obj j).hom := StructuredArrow.w (d.map f)
        have h₃ : (c.map f).left ≫ (c.obj j).hom = (c.obj i).hom ≫ (c.map f).right := (c.map f).w
        change g i ≫ (c.map f).left = g j
        rw [← cancel_mono (c.obj j).hom, Category.assoc, h₃, ← Category.assoc, hg, hg, h₁, ← h₂]
        simp)
      map_id i := StructuredArrow.ext _ _ (c.map_id i)
      map_comp f g := StructuredArrow.ext _ _ (c.map_comp f g) }
  refine ⟨p, ⟨rfl, structuredArrow_functor_ext h fun i => ?_⟩, ?_⟩
  · exact (heq_of_eq (hg i)).trans (comp_eqToHom_heq _ _)
  · rintro q ⟨rfl, rfl⟩
    refine structuredArrow_functor_ext rfl fun i => heq_of_eq ?_
    refine (cancel_mono (q.obj i).right.hom).1 ?_
    refine Eq.trans ?_ (hg i).symm
    exact (Category.comp_id _).symm

end StructuredArrow

variable {C D : SimplexCategoryᵒᵖ ⥤ Cat.{u, u}}

/-- An object over the point, as a constant object over a simplex. -/
def constObj (x : D.obj (op ⦋0⦌)) (l : SimplexCategoryᵒᵖ) : D.obj l :=
  (D.map (SimplexCategory.const l.unop ⦋0⦌ 0).op).toFunctor.obj x

theorem map_constObj (x : D.obj (op ⦋0⦌)) {l m : SimplexCategoryᵒᵖ} (e : l ⟶ m) :
    (D.map e).toFunctor.obj (constObj x l) = constObj x m := by
  have h : (SimplexCategory.const m.unop ⦋0⦌ 0).op =
      (SimplexCategory.const l.unop ⦋0⦌ 0).op ≫ e :=
    Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
  unfold constObj
  rw [h, D.map_comp]
  rfl

variable (F : C ⟶ D) (x : D.obj (op ⦋0⦌))

/-- The structured arrows over a simplex, pulled back to another simplex. -/
def simplicialUnderMap {l m : SimplexCategoryᵒᵖ} (e : l ⟶ m) :
    StructuredArrow (constObj x l) (F.app l).toFunctor ⥤
      StructuredArrow (constObj x m) (F.app m).toFunctor :=
  StructuredArrow.map₂ (eqToHom (map_constObj x e).symm)
    (eqToHom (congrArg Cat.Hom.toFunctor (F.naturality e).symm))

/-- The arrow of a structured arrow pulled back to another simplex. -/
theorem simplicialUnderMap_obj_hom {l m : SimplexCategoryᵒᵖ} (e : l ⟶ m)
    (a : StructuredArrow (constObj x l) (F.app l).toFunctor) :
    ((simplicialUnderMap F x e).obj a).hom ≍ (D.map e).toFunctor.map a.hom := by
  simp [simplicialUnderMap, eqToHom_app]

theorem simplicialUnderMap_id (l : SimplexCategoryᵒᵖ) : simplicialUnderMap F x (𝟙 l) = 𝟭 _ := by
  refine structuredArrow_functor_ext (congrArg (fun G : C.obj l ⟶ C.obj l =>
    StructuredArrow.proj (constObj x l) (F.app l).toFunctor ⋙ G.toFunctor) (C.map_id l))
      fun a => (simplicialUnderMap_obj_hom F x _ a).trans ?_
  exact Functor.hcongr_hom (congrArg Cat.Hom.toFunctor (D.map_id l)) a.hom

theorem simplicialUnderMap_comp {l m k : SimplexCategoryᵒᵖ} (e : l ⟶ m) (e' : m ⟶ k) :
    simplicialUnderMap F x (e ≫ e') = simplicialUnderMap F x e ⋙ simplicialUnderMap F x e' := by
  refine structuredArrow_functor_ext (congrArg (fun G : C.obj l ⟶ C.obj k =>
    StructuredArrow.proj (constObj x l) (F.app l).toFunctor ⋙ G.toFunctor) (C.map_comp e e'))
      fun a => (simplicialUnderMap_obj_hom F x _ a).trans ?_
  refine HEq.trans ?_ (simplicialUnderMap_obj_hom F x e' _).symm
  refine (Functor.hcongr_hom (congrArg Cat.Hom.toFunctor (D.map_comp e e')) a.hom).trans ?_
  refine map_heq (D.map e').toFunctor (map_constObj x e) ?_
    (simplicialUnderMap_obj_hom F x e a).symm
  exact Functor.congr_obj (congrArg Cat.Hom.toFunctor (F.naturality e).symm) a.right

/-- The simplicial category of the objects `c` of `C` with a morphism from `x` to `F c`. -/
def simplicialUnder : SimplexCategoryᵒᵖ ⥤ Cat.{u, u} where
  obj l := Cat.of (StructuredArrow (constObj x l) (F.app l).toFunctor)
  map e := (simplicialUnderMap F x e).toCatHom
  map_id l := congrArg Functor.toCatHom (simplicialUnderMap_id F x l)
  map_comp e e' := congrArg Functor.toCatHom (simplicialUnderMap_comp F x e e')

/-- The objects of `C` under structured arrows. -/
def simplicialUnderProj : simplicialUnder F x ⟶ C where
  app l := (StructuredArrow.proj (constObj x l) (F.app l).toFunctor).toCatHom
  naturality _ _ _ := rfl

/-- The arrows of `D` given by structured arrows. -/
def simplicialUnderArrow : simplicialUnder F x ⟶ simplicialUnder (𝟙 D) x where
  app l := (StructuredArrow.pre (constObj x l) (F.app l).toFunctor (𝟭 _)).toCatHom
  naturality l m e := by
    refine congrArg Functor.toCatHom (structuredArrow_functor_ext (congrArg (fun G : C.obj l ⟶ _ =>
      StructuredArrow.proj (constObj x l) (F.app l).toFunctor ⋙ G.toFunctor) (F.naturality e))
        fun a => ?_)
    exact (simplicialUnderMap_obj_hom F x e a).trans
      (simplicialUnderMap_obj_hom (𝟙 D) x e (StructuredArrow.mk a.hom)).symm

/-- The diagonal of the nerves of the levels of a simplicial category, its classifying space. -/
def diagNerve : (SimplexCategoryᵒᵖ ⥤ Cat.{u, u}) ⥤ SSet.{u} :=
  (Functor.whiskeringRight _ _ _).obj nerveFunctor ⋙ CobordismProgram.Bisimplicial.diag

/-- Isomorphic objects lie in the same path component of the classifying space. -/
theorem mk_diagNerve_eq (G : SimplexCategoryᵒᵖ ⥤ Cat.{u, u}) {x y : G.obj (op ⦋0⦌)} (f : x ⟶ y) :
    (SSet.π₀.mk (ComposableArrows.mk₀ x) : SSet.π₀ (diagNerve.obj G)) =
      SSet.π₀.mk (ComposableArrows.mk₀ y) := by
  let s : (diagNerve.obj G) _⦋1⦌ :=
    ComposableArrows.mk₁ ((G.map (SimplexCategory.σ (0 : Fin 1)).op).toFunctor.map f)
  have h (i : Fin 2) (z) : (G.map (SimplexCategory.δ i).op).toFunctor.obj
      ((G.map (SimplexCategory.σ (0 : Fin 1)).op).toFunctor.obj z) = z := by
    have e : (SimplexCategory.σ (0 : Fin 1)).op ≫ (SimplexCategory.δ i).op = 𝟙 (op ⦋0⦌) :=
      congrArg Quiver.Hom.op (Subsingleton.elim (SimplexCategory.δ i ≫ SimplexCategory.σ 0) (𝟙 _))
    exact congrArg (fun F => F.toFunctor.obj z)
      ((G.map_comp _ _).symm.trans ((congrArg G.map e).trans (G.map_id _)))
  have h1 : (diagNerve.obj G).δ 1 s = ComposableArrows.mk₀ x := ComposableArrows.ext₀ (h 1 x)
  have h0 : (diagNerve.obj G).δ 0 s = ComposableArrows.mk₀ y := ComposableArrows.ext₀ (h 0 y)
  exact (congrArg SSet.π₀.mk h1).symm.trans
    ((SSet.π₀.sound (SSet.Edge.mk' s)).trans (congrArg SSet.π₀.mk h0))

/-- A square of simplicial categories gives a Cartesian square of classifying spaces when the chains
in its first corner are the pairs of chains with the same image. -/
theorem isPullback_diagNerve {P A B D : SimplexCategoryᵒᵖ ⥤ Cat.{u, u}} {α : P ⟶ A} {β : P ⟶ B}
    {f : A ⟶ D} {g : B ⟶ D} (w : α ≫ f = β ≫ g)
    (h : ∀ (l : SimplexCategoryᵒᵖ) (a : Fin (l.unop.len + 1) ⥤ A.obj l)
      (b : Fin (l.unop.len + 1) ⥤ B.obj l), a ⋙ (f.app l).toFunctor = b ⋙ (g.app l).toFunctor →
        ∃! p : Fin (l.unop.len + 1) ⥤ P.obj l,
          p ⋙ (α.app l).toFunctor = a ∧ p ⋙ (β.app l).toFunctor = b) :
    IsPullback (diagNerve.map α) (diagNerve.map β) (diagNerve.map f) (diagNerve.map g) := by
  have w' : diagNerve.map α ≫ diagNerve.map f = diagNerve.map β ≫ diagNerve.map g := by
    rw [← Functor.map_comp, ← Functor.map_comp, w]
  refine IsPullback.of_forall_isPullback_app fun l => (Types.isPullback_iff _ _ _ _).2
    ⟨congrArg (fun t => t.app l) w', fun p q hpq => ?_, fun a b hab => ?_⟩
  · exact (h l _ _ (congrArg (fun t : P ⟶ D => (q : Fin (l.unop.len + 1) ⥤ P.obj l) ⋙
      (t.app l).toFunctor) w)).unique hpq ⟨rfl, rfl⟩
  · exact (h l a b hab).exists

/-- The structured arrows over `F` are the pairs of an object of `C` and an arrow from `x` to its
image. -/
theorem isPullback_simplicialUnder : IsPullback (diagNerve.map (simplicialUnderProj F x))
    (diagNerve.map (simplicialUnderArrow F x)) (diagNerve.map F)
      (diagNerve.map (simplicialUnderProj (𝟙 D) x)) :=
  isPullback_diagNerve rfl fun _ c d h => existsUnique_structuredArrow_functor c d h

variable (D) in
/-- The simplicial category of arrows. -/
def simplicialArrows : SimplexCategoryᵒᵖ ⥤ Cat.{u, u} where
  obj l := Cat.of (Arrow (D.obj l))
  map e := (D.map e).toFunctor.mapArrow.toCatHom
  map_id l := congrArg (fun G : D.obj l ⟶ D.obj l => G.toFunctor.mapArrow.toCatHom) (D.map_id l)
  map_comp e e' := congrArg (fun G : D.obj _ ⟶ D.obj _ => G.toFunctor.mapArrow.toCatHom)
    (D.map_comp e e')

variable (D) in
/-- The sources of arrows. -/
def arrowSource : simplicialArrows D ⟶ D where
  app l := (Arrow.leftFunc : Arrow (D.obj l) ⥤ D.obj l).toCatHom
  naturality _ _ _ := rfl

variable (D) in
/-- The targets of arrows. -/
def arrowTarget : simplicialArrows D ⟶ D where
  app l := (Arrow.rightFunc : Arrow (D.obj l) ⥤ D.obj l).toCatHom
  naturality _ _ _ := rfl

/-- The composite of an arrow from `x` with a second arrow. -/
def simplicialUnderComp : simplicialUnder (arrowSource D) x ⟶ simplicialUnder (𝟙 D) x where
  app l := (structuredArrowComp (constObj x l)).toCatHom
  naturality l m e := by
    refine congrArg Functor.toCatHom (structuredArrow_functor_ext rfl fun a => ?_)
    refine HEq.trans ?_ (simplicialUnderMap_obj_hom (𝟙 D) x e _).symm
    refine HEq.trans ?_ (heq_of_eq ((D.map e).toFunctor.map_comp (Y := a.right.left) a.hom
      a.right.hom).symm)
    exact comp_heq (map_constObj x e).symm rfl rfl
      (simplicialUnderMap_obj_hom (arrowSource D) x e a) HEq.rfl

/-- In a simplicial groupoid a composite and its second factor determine the first factor. -/
theorem isPullback_simplicialUnderComp (hD : ∀ l, IsGroupoid (D.obj l)) :
    IsPullback (diagNerve.map (simplicialUnderProj (arrowSource D) x))
      (diagNerve.map (simplicialUnderComp x)) (diagNerve.map (arrowTarget D))
        (diagNerve.map (simplicialUnderProj (𝟙 D) x)) :=
  isPullback_diagNerve rfl fun l c d h =>
    have := hD l
    existsUnique_structuredArrowComp c d h

/-- The arrows from an object lie over the objects by a sharp map, if every object over a simplex is
isomorphic to a constant one. -/
theorem isSharp_simplicialUnderProj (hD : ∀ l, IsGroupoid (D.obj l))
    (hc : ∀ l (a : D.obj l), ∃ y, Nonempty (a ⟶ constObj y l)) :
    IsSharp (diagNerve.map (simplicialUnderProj (𝟙 D) x)) := by
  refine isSharp_of_isPullback (isPullback_simplicialUnder (arrowSource D) x).flip
    (isPullback_simplicialUnderComp x hD).flip fun n b => ?_
  have := hD (op ⦋n⦌)
  let p : Fin (n + 1) ⥤ D.obj (op ⦋n⦌) := SSet.yonedaEquiv b
  obtain ⟨y, ⟨θ⟩⟩ := hc _ (p.obj 0)
  let ψ : Fin (n + 1) ⥤ Arrow (D.obj (op ⦋n⦌)) :=
    { obj i := Arrow.mk (inv (p.map (homOfLE (Fin.zero_le i))) ≫ θ)
      map {i j} f := Arrow.homMk (p.map f) (𝟙 (constObj y _)) (by
        change p.map f ≫ inv (p.map (homOfLE (Fin.zero_le i) ≫ f)) ≫ θ = (inv (p.map _) ≫ θ) ≫ 𝟙 _
        simp)
      map_id i := Arrow.hom_ext _ _ (p.map_id i) rfl
      map_comp f g := Arrow.hom_ext _ _ (p.map_comp f g) (Category.comp_id _).symm }
  let o : Fin 1 ⥤ D.obj (op ⦋0⦌) := (Functor.const _).obj y
  refine ⟨SSet.yonedaEquiv.symm ψ, SSet.stdSimplex.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0),
    SSet.yonedaEquiv.symm o, SSet.yonedaEquiv.injective ?_, ?_⟩
  · rw [SSet.yonedaEquiv_comp]
    exact (congrArg _ (SSet.yonedaEquiv.apply_symm_apply _)).trans rfl
  · refine Eq.trans (SSet.yonedaEquiv.injective ?_) (SSet.yonedaEquiv_symm_naturality_left
      (X := diagNerve.obj D) (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) o).symm
    rw [SSet.yonedaEquiv_comp]
    refine (congrArg _ (SSet.yonedaEquiv.apply_symm_apply _)).trans
      (Eq.trans ?_ (SSet.yonedaEquiv.apply_symm_apply _).symm)
    refine CategoryTheory.Functor.ext (fun i => rfl) fun i j f => ?_
    refine Eq.trans ?_ (Category.id_comp _).symm
    refine Eq.trans ?_ (Category.comp_id _).symm
    exact ((D.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op).toFunctor.map_id y).symm

/-- The arrows from an object form a weakly contractible space. -/
theorem isWeakEquivalence_toUnit_simplicialUnder :
    IsWeakEquivalence (toUnit (diagNerve.obj (simplicialUnder (𝟙 D) x))) := by
  let α : simplicialUnder (𝟙 D) x ⋙ nerveFunctor ⟶ (Functor.const _).obj (𝟙_ SSet.{u}) :=
    { app _ := toUnit _, naturality _ _ _ := toUnit_unique _ _ }
  have h := (CobordismProgram.Bisimplicial.isWeakEquivalence_diag_map α fun l =>
    CobordismGeneral.isWeakEquivalence_toUnit_nerve_of_isInitial
      (StructuredArrow.mkIdInitial (Y := constObj x l) (T := 𝟭 (D.obj l)))).comp
        (isWeakEquivalence_of_isIso (diagConst _).hom)
  exact (toUnit_unique (toUnit (diagNerve.obj (simplicialUnder (𝟙 D) x))) _) ▸ h

/-- **Theorem B for simplicial groupoids.**  If every object over a simplex is isomorphic to a
constant one, the arrows from `x` to the images under `F` form the homotopy fibre of `F`. -/
theorem isHomotopyPullback_simplicialUnder (hD : ∀ l, IsGroupoid (D.obj l))
    (hc : ∀ l (a : D.obj l), ∃ y, Nonempty (a ⟶ constObj y l)) :
    IsHomotopyPullback (diagNerve.map (simplicialUnderProj F x))
      (diagNerve.map (simplicialUnderArrow F x)) (diagNerve.map F)
        (diagNerve.map (simplicialUnderProj (𝟙 D) x)) :=
  isHomotopyPullback_of_isSharp (isSharp_simplicialUnderProj x hD hc)
    (isPullback_simplicialUnder F x)

end HigherCat
