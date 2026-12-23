import Canon.Lemmas.CobordismGeneral.ClassifyingSpace.NerveValuedChange
import Canon.Lemmas.HigherCat.Discrete
import Canon.Lemmas.HigherFusion.Ribbon.SectionChain
import Canon.Lemmas.InfinityCat.CylinderNerve
import Mathlib.CategoryTheory.Functor.Currying

/-!
# Coherent transformations from sets into nerves of groupoids are pseudosections

For a diagram `P` of sets and a diagram `A` of groupoids, the coherent transformations from the
discrete spaces of `P` to the nerves of `A` are the nerve of the pseudosections of `A` over `P`:
the transformations are read on chains of length at most one, and every pseudosection extends
along the chains.

## Main definitions

* `HigherFusion.PseudoSection.toSections P A`: the pseudosections of the transformations.

## Main results

* `HigherFusion.PseudoSection.isIso_toSections`: it is an isomorphism.
* `HigherFusion.PseudoSection.toSections_eval`, `precomp_toSections`: values and naturality.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open HigherCat
open CobordismGeneral.NerveFamily

noncomputable section

namespace HigherFusion.PseudoSection

variable {D : Type} [SmallCategory D] {P : D ⥤ Type} {A : D ⥤ Cat.{0, 0}}

/-- An element as a vertex of its discrete space. -/
abbrev vertexOf {d : D} (x : P.obj d) : ((P ⋙ discrete).obj d) _⦋0⦌ := x

/-! ### The section of a family at a parameter -/

section Read

variable [∀ d, IsGroupoid (A.obj d)] {K : SSet.{0}}
  {φ : CoherentFamily (P ⋙ discrete) (A ⋙ nerveFunctor) K} (hφ : φ.IsCoherent)

include hφ

omit [∀ d, IsGroupoid (A.obj d)] in
/-- The passage along an arrow depends only on the arrow. -/
theorem transport_heq {d d' : D} {f f' : d ⟶ d'} (e : f = f') {x : P.obj d} {y y' : P.obj d'}
    (ey : y = y') (h : P.map f x = y) (h' : P.map f' x = y') (κ : K _⦋0⦌) :
    HEq (transport hφ (F := P ⋙ discrete) (x := x) (y := y) f h κ)
      (transport hφ (F := P ⋙ discrete) (x := x) (y := y') f' h' κ) := by
  subst e ey
  rfl

omit hφ in
/-- An isomorphism which composed with itself is itself is an identity, up to endpoints. -/
theorem heq_id_of_idem {C : Type*} [Category C] {a b a' c : C} (p : c = a) (q : b = a)
    (r : c = a') (t : a ⟶ b) [IsIso t] (t' : a' ⟶ b) (ht : HEq t' t)
    (e : (eqToHom p ≫ t ≫ eqToHom q) ≫ t = eqToHom r ≫ t') : HEq t (𝟙 b) := by
  subst q p r
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at e
  rw [_root_.eq_of_heq ht] at e
  exact heq_of_eq ((cancel_epi t).1 (e.trans (Category.comp_id t).symm))

/-- The passage along an identity is the identity. -/
theorem transport_id {d : D} (x : P.obj d) (h : P.map (𝟙 d) x = x) (κ : K _⦋0⦌) :
    HEq (transport hφ (F := P ⋙ discrete) (x := x) (y := x) (𝟙 d) h κ)
      (𝟙 (valueObj (componentMap φ d) (x, κ))) := by
  have hh : P.map (𝟙 d ≫ 𝟙 d) x = x := (congrArg (fun f => P.map f x) (Category.id_comp _)).trans h
  have e := transport_comp hφ (F := P ⋙ discrete) (x := x) (y := x) (z := x) (𝟙 d) (𝟙 d) h h hh κ
  have ht := Functor.congr_hom (congrArg Cat.Hom.toFunctor (A.map_id d))
    (transport hφ (F := P ⋙ discrete) (x := x) (y := x) (𝟙 d) h κ)
  rw [ht] at e
  exact heq_id_of_idem _ _ _ _ _ (transport_heq hφ (Category.id_comp _) rfl hh h κ) e

omit hφ in
/-- An identity is the morphism of an equality, up to endpoints. -/
theorem id_heq_eqToHom {C : Type*} [Category C] {a b b' : C} (h : a = b) (e : b' = b) :
    HEq (𝟙 b') (eqToHom h) := by
  subst h e
  rfl

omit hφ in
/-- A composite read up to endpoints. -/
theorem eq_comp_of_heq {C : Type*} [Category C] {a a' a'' m b b' : C} (p : a = a') {u : a ⟶ m}
    {v : m ⟶ b} {w : a' ⟶ b} (e : u ≫ v = eqToHom p ≫ w) {w' : a'' ⟶ b'} (hw : HEq w' w)
    (pa : a'' = a) (pb : b = b') : w' = eqToHom pa ≫ u ≫ v ≫ eqToHom pb := by
  subst pa pb p
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at e ⊢
  rw [e]
  exact _root_.eq_of_heq hw

/-- The pseudosection of a family at a parameter. -/
def sectionAt (κ : K _⦋0⦌) : PseudoSection P A where
  obj {d} x := valueObj (componentMap φ d) (vertexOf x, κ)
  iso {d d'} f x :=
    asIso (transport hφ (F := P ⋙ discrete) (x := x) (y := P.map f x) f rfl κ)
  iso_id {d} x := _root_.eq_of_heq <| (transport_heq hφ (f := 𝟙 d) (f' := 𝟙 d) (x := x)
      (y := P.map (𝟙 d) x) (y' := x) rfl (by simp) rfl (by simp) κ).trans
    ((transport_id hφ x (by simp) κ).trans
      (id_heq_eqToHom _ (congrArg (fun y => valueObj (componentMap φ d) (vertexOf y, κ))
        (show x = P.map (𝟙 d) x by simp))))
  iso_comp {d d' d''} f g x :=
    eq_comp_of_heq _ (transport_comp hφ (F := P ⋙ discrete) (x := x) (y := P.map f x)
      (z := P.map g (P.map f x)) f g rfl rfl (by simp) κ)
      (transport_heq hφ rfl (by simp) rfl (by simp) κ) _ _

/-- The morphism of sections of an edge of parameters. -/
def sectionHom {κ κ' : K _⦋0⦌} (k : Edge κ κ') : sectionAt hφ κ ⟶ sectionAt hφ κ' where
  app {d} x := valueHom (componentMap φ d) (prodEdge (Edge.id (vertexOf x)) k)
  naturality f x :=
    (transport_natural hφ (F := P ⋙ discrete) f (Edge.id (vertexOf x))
      (Edge.id (vertexOf (P.map f x))) rfl rfl rfl
      k).symm

/-- The section of a reparametrised family is that at the image. -/
theorem sectionAt_comap {K' : SSet.{0}} (χ : K' ⟶ K) (k : K' _⦋0⦌) :
    sectionAt (hφ.comap χ) k = sectionAt hφ (χ.app _ k) :=
  eq_of_obj_heq (fun _ => rfl) fun f x =>
    transport_comap_heq hφ χ f (x := vertexOf x) (y := vertexOf (P.map f x)) rfl k

/-- The sections and morphisms of a family with parameters in a simplex. -/
def readSimplex {m : ℕ} {φ : CoherentFamily (P ⋙ discrete) (A ⋙ nerveFunctor) Δ[m]}
    (hφ : φ.IsCoherent) : ComposableArrows (PseudoSection P A) m where
  obj i := sectionAt hφ (chainVertex m i)
  map {i j} h := sectionHom hφ (stdEdge h.le)
  map_id i := by
    refine hom_ext fun {d} x => ?_
    show valueHom (componentMap φ d) _ = _
    refine Eq.trans ?_ (valueHom_id (componentMap φ d) (vertexOf x, chainVertex m i))
    refine congrArg (valueHom (componentMap φ d)) (Edge.ext (Prod.ext rfl ?_))
    exact stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl
  map_comp {i j l} h h' := by
    refine hom_ext fun {d} x => ?_
    show valueHom (componentMap φ d) _ =
      valueHom (componentMap φ d) _ ≫ valueHom (componentMap φ d) _
    refine (valueHom_comp (componentMap φ d) ?_).symm
    refine prodCompStruct (Edge.CompStruct.idCompId (vertexOf x)) ?_
    exact Edge.CompStruct.mk (stdSimplex.triangle i j l h.le h'.le)
      (stdSimplex.ext _ _ fun r ↦ by fin_cases r <;> rfl)
      (stdSimplex.ext _ _ fun r ↦ by fin_cases r <;> rfl)
      (stdSimplex.ext _ _ fun r ↦ by fin_cases r <;> rfl)

end Read

variable (P A) in
/-- **The pseudosections of coherent transformations.** -/
def toSections [∀ d, IsGroupoid (A.obj d)] :
    coherentNat (P ⋙ discrete) (A ⋙ nerveFunctor) ⟶ nerve (PseudoSection P A) where
  app L := ↾fun φ => readSimplex φ.2
  naturality L L' g := by
    refine ConcreteCategory.hom_ext _ _ fun φ => ?_
    let χ := SSet.stdSimplex.map (g.unop)
    have hv : ∀ i, χ.app _ (chainVertex L'.unop.len i) =
        chainVertex L.unop.len (g.unop.toOrderHom i) := fun i =>
      stdSimplex.ext _ _ fun r => by fin_cases r; rfl
    have ho : ∀ i, sectionAt (φ.2.comap χ) (chainVertex L'.unop.len i) =
        sectionAt φ.2 (chainVertex L.unop.len (g.unop.toOrderHom i)) := fun i =>
      (sectionAt_comap φ.2 χ _).trans (congrArg (sectionAt φ.2) (hv i))
    refine CategoryTheory.Functor.hext ho fun i j h => hom_heq (ho i) (ho j) fun {d} x => ?_
    refine (valueHom_heq _ _).trans (HEq.trans ?_ (valueHom_heq _ _).symm)
    refine congr_arg_heq (fun u : ComposableArrows (A.obj d) 1 => u.hom)
      (congrArg (fun z => (componentMap φ.1 d).app (op ⦋1⦌) (vertexOf x, z)) ?_ :)
    exact stdSimplex.ext _ _ fun r => by fin_cases r <;> rfl

/-! ### The family of a simplex of sections -/

/-- A pseudosection along a chain. -/
def chainFunctor {n : ℕ} (σ : ComposableArrows D n) (x : P.obj σ.left) :
    PseudoSection P A ⥤ (Fin (n + 1) ⥤ A.obj σ.right) :=
  along (σ := σ) (fun i => σ.map (homOfLE (Fin.le_last i)))
    (fun _ => (σ.map_comp _ _).symm.trans (congrArg σ.map (Subsingleton.elim _ _)))
    (fun i => P.map (σ.map (homOfLE (Fin.zero_le i))) x)
    fun _ => (ConcreteCategory.congr_hom (P.map_comp _ _) x).symm.trans
      (congrArg (fun u => P.map u x) ((σ.map_comp _ _).symm.trans
        (congrArg σ.map (Subsingleton.elim _ _))))

/-- The values of a chain of sections on the chain of arrows. -/
def squareFunctor {n m : ℕ} (S : ComposableArrows (PseudoSection P A) m)
    (σ : ComposableArrows D n) (x : P.obj σ.left) :
    Fin (n + 1) × Fin (m + 1) ⥤ A.obj σ.right :=
  Functor.uncurry.obj (S ⋙ chainFunctor σ x).flip

/-- A family of functors on squares as a map into a nerve. -/
def squareMap {T C : Type} [SmallCategory C] {n m : ℕ}
    (F : T → (Fin (n + 1) × Fin (m + 1) ⥤ C)) :
    discrete.obj T ⊗ (Δ[n] ⊗ Δ[m]) ⟶ nerve C where
  app _ := ↾fun p => (stdSimplex.objEquiv p.2.1).toOrderHom.monotone.functor.prod'
    (stdSimplex.objEquiv p.2.2).toOrderHom.monotone.functor ⋙ F p.1
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- The coherent family of a chain of sections. -/
def ofSimplex {m : ℕ} (S : ComposableArrows (PseudoSection P A) m) :
    CoherentFamily (P ⋙ discrete) (A ⋙ nerveFunctor) Δ[m] :=
  fun _ σ => squareMap fun x => squareFunctor S σ x

/-- A chain restricted along an operator and pushed to the end has the restricted values. -/
theorem squareFunctor_restrict {k n m : ℕ} (S : ComposableArrows (PseudoSection P A) m)
    (θ : ⦋k⦌ ⟶ ⦋n⦌) (σ : ComposableArrows D n) (x : P.obj σ.left) :
    squareFunctor S ((nerve D).map θ.op σ)
        (P.map (σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))) x) ⋙
          (A.map (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k)))))).toFunctor =
      θ.toOrderHom.monotone.functor.prod (𝟭 (Fin (m + 1))) ⋙ squareFunctor S σ x := by
  let w := σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k))))
  have e : chainFunctor ((nerve D).map θ.op σ)
        (P.map (σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))) x) ⋙
          (Functor.whiskeringRight (Fin (k + 1)) _ _).obj (A.map w).toFunctor =
      chainFunctor σ x (A := A) ⋙
        (Functor.whiskeringLeft _ _ _).obj θ.toOrderHom.monotone.functor :=
    along_restrict (σ := σ) θ.toOrderHom.monotone.functor w _
      (fun _ => (σ.map_comp _ _).symm.trans (congrArg σ.map (Subsingleton.elim _ _))) _
      (fun _ => (σ.map_comp _ _).symm.trans (congrArg σ.map (Subsingleton.elim _ _)))
      (fun j => (σ.map_comp _ _).symm.trans (congrArg σ.map (Subsingleton.elim _ _))) _
      (fun _ => (ConcreteCategory.congr_hom (P.map_comp _ _) x).symm.trans
        (congrArg (fun u => P.map u x) ((σ.map_comp _ _).symm.trans
          (congrArg σ.map (Subsingleton.elim _ _))))) _
      (fun j => (ConcreteCategory.congr_hom (P.map_comp _ _) x).symm.trans
        (congrArg (fun u => P.map u x) ((σ.map_comp _ _).symm.trans
          (congrArg σ.map (Subsingleton.elim _ _)))))
      (fun {i j} f => (ConcreteCategory.congr_hom (P.map_comp _ _) _).symm.trans
        (congrArg (fun u => P.map u (P.map (σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))) x))
          ((σ.map_comp _ _).symm.trans (congrArg σ.map (Subsingleton.elim _ _)))))
  have e' := congrArg
    (fun E : Fin (m + 1) ⥤ (Fin (k + 1) ⥤ A.obj σ.right) => Functor.uncurry.obj E.flip)
    (congrArg (fun G => S ⋙ G) e)
  refine Eq.trans ?_ e'
  exact CategoryTheory.Functor.hext (fun _ => rfl) fun p q h =>
    heq_of_eq ((A.map w).toFunctor.map_comp _ _)

/-- It is coherent. -/
theorem isCoherent_ofSimplex {m : ℕ} (S : ComposableArrows (PseudoSection P A) m) :
    (ofSimplex S).IsCoherent := by
  intro k n θ σ
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun p => ?_
  exact congrArg
    (fun G => (stdSimplex.objEquiv p.2.1).toOrderHom.monotone.functor.prod'
      (stdSimplex.objEquiv p.2.2).toOrderHom.monotone.functor ⋙ G)
    (squareFunctor_restrict S θ σ p.1)

variable [∀ d, IsGroupoid (A.obj d)]

omit [∀ d, IsGroupoid (A.obj d)] in
/-- A morphism of sections at equal elements. -/
theorem app_heq {S T : PseudoSection P A} (a : S ⟶ T) {d : D} {x y : P.obj d} (e : x = y) :
    HEq (a.app x) (a.app y) := by
  subst e
  rfl

omit [∀ d, IsGroupoid (A.obj d)] in
/-- The isomorphism of a section at equal elements. -/
theorem iso_heq (S : PseudoSection P A) {d d' : D} (g : d ⟶ d') {x y : P.obj d} (e : x = y) :
    HEq (S.iso g x).hom (S.iso g y).hom := by
  subst e
  rfl

omit [∀ d, IsGroupoid (A.obj d)] in
/-- The values on an edge of the square over a chain of length one. -/
theorem squareFunctor_map_left {m : ℕ} (S : ComposableArrows (PseudoSection P A) m) {d d' : D}
    (g : d ⟶ d') (x : P.obj d) (i : Fin (m + 1)) :
    HEq ((squareFunctor S (ComposableArrows.mk₁ g) x).map
      ((homOfLE (Fin.zero_le 1), 𝟙 i) : ((0 : Fin 2), i) ⟶ (1, i)))
      ((S.obj i).iso g x).hom := by
  change HEq ((_ ≫ (A.map (𝟙 d')).toFunctor.map ((S.obj i).step g _)) ≫
    (A.map (𝟙 d')).toFunctor.map ((S.map (𝟙 i)).app _)) _
  refine (heq_of_eq ((congrArg (_ ≫ ·) ((congrArg (A.map (𝟙 d')).toFunctor.map
    (congrArg (fun a : S.obj i ⟶ S.obj i => a.app _) (S.map_id i))).trans
      ((A.map (𝟙 d')).toFunctor.map_id _))).trans (Category.comp_id _))).trans ?_
  refine (eqToHom_comp_heq _ _).trans ((map_id_heq _).trans ?_)
  refine (comp_eqToHom_heq _ _).trans (iso_heq _ g ?_)
  change P.map (𝟙 d) x = x
  simp

omit [∀ d, IsGroupoid (A.obj d)] in
/-- The values on an edge of the parameters over a chain of length zero. -/
theorem squareFunctor_map_right {m : ℕ} (S : ComposableArrows (PseudoSection P A) m) {d : D}
    (x : P.obj d) {i j : Fin (m + 1)} (h : i ⟶ j) :
    HEq ((squareFunctor S (ComposableArrows.mk₀ d) x).map
      ((𝟙 0, h) : ((0 : Fin 1), i) ⟶ (0, j)))
      ((S.map h).app x) := by
  change HEq (((chainFunctor (ComposableArrows.mk₀ d) x).obj (S.obj i)).map (𝟙 0) ≫
    (A.map (𝟙 d)).toFunctor.map ((S.map h).app (P.map (𝟙 d) x))) _
  refine (heq_of_eq ((congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
    (Category.id_comp _))).trans ?_
  exact (map_id_heq _).trans (app_heq _ (by simp))

/-- The sections of the family of a chain of sections are the chain. -/
theorem readSimplex_ofSimplex {m : ℕ} (S : ComposableArrows (PseudoSection P A) m) :
    readSimplex (isCoherent_ofSimplex S) = S := by
  have ho : ∀ i, sectionAt (isCoherent_ofSimplex S) (chainVertex m i) = S.obj i := fun i => by
    refine eq_of_obj_heq (fun {d} x => ?_) fun {d d'} g x => ?_
    · change (A.map (𝟙 d)).toFunctor.obj ((S.obj i).obj (P.map (𝟙 d) x)) = _
      simp
    · refine ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans ?_
      exact (valueHom_heq _ _).trans (squareFunctor_map_left S g x i)
  exact CategoryTheory.Functor.hext ho fun i j h => hom_heq (ho i) (ho j) fun {d} x =>
    (valueHom_heq _ _).trans (squareFunctor_map_right S x h)

omit [∀ d, IsGroupoid (A.obj d)] in
/-- Arrows with the same ends that are the same are equal. -/
theorem arrows_ext {C : Type} [SmallCategory C] {u v : ComposableArrows C 1}
    (hl : u.left = v.left) (hr : u.right = v.right) (h : HEq u.hom v.hom) : u = v := by
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective u
  obtain ⟨a', b', f', rfl⟩ := ComposableArrows.mk₁_surjective v
  change a = a' at hl
  change b = b' at hr
  subst hl hr
  exact congrArg ComposableArrows.mk₁ (_root_.eq_of_heq h)

/-- Families with the same sections are equal. -/
theorem eq_of_readSimplex {m : ℕ} {φ ψ : CoherentFamily (P ⋙ discrete) (A ⋙ nerveFunctor) Δ[m]}
    (hφ : φ.IsCoherent) (hψ : ψ.IsCoherent) (h : readSimplex hφ = readSimplex hψ) : φ = ψ := by
  have ho : ∀ a, sectionAt hφ (chainVertex m a) = sectionAt hψ (chainVertex m a) :=
    Functor.congr_obj h
  refine funext fun n => funext fun σ => ?_
  have : ((A ⋙ nerveFunctor).obj σ.right).IsStrictSegal :=
    inferInstanceAs (SSet.IsStrictSegal (nerve (A.obj σ.right)))
  refine InfinityCat.hom_ext_of_app_one ?_
  rintro ⟨x, α, β⟩
  let i := (stdSimplex.objEquiv α).toOrderHom 0
  let j := (stdSimplex.objEquiv α).toOrderHom 1
  let a := (stdSimplex.objEquiv β).toOrderHom 0
  let b := (stdSimplex.objEquiv β).toOrderHom 1
  have hij : i ≤ j := (stdSimplex.objEquiv α).toOrderHom.monotone (Fin.zero_le 1)
  have hab : a ≤ b := (stdSimplex.objEquiv β).toOrderHom.monotone (Fin.zero_le 1)
  let e₁ := chainEdge (vertexOf (P := P) (d := σ.left) x) (chainVertex m a) hij
  let e₂ := prodEdge (Edge.id (vertexOf (P := P) (d := σ.left) x))
    (prodEdge (Edge.id (chainVertex n j)) (stdEdge hab))
  let e := prodEdge (Edge.id (vertexOf (P := P) (d := σ.left) x))
    (prodEdge (stdEdge hij) (stdEdge hab))
  have he : e.edge = (x, α, β) := Prod.ext rfl (Prod.ext
    (stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
    (stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
  have t : Edge.CompStruct e₁ e₂ e := prodCompStruct (Edge.CompStruct.idCompId _)
    (prodCompStruct (Edge.CompStruct.compId _) (Edge.CompStruct.idComp _))
  let y : ∀ l, P.obj (σ.obj l) := fun l => P.map (σ.map (homOfLE (Fin.zero_le l))) x
  have hy : P.map (σ.map (homOfLE hij)) (y i) = y j :=
    (ConcreteCategory.congr_hom (P.map_comp _ _) x).symm.trans (congrArg (fun u => P.map u x)
      ((σ.map_comp _ _).symm.trans (congrArg σ.map (Subsingleton.elim _ _))))
  have hv : ∀ l c, valueObj (φ n σ) (vertexOf x, chainVertex n l, chainVertex m c) =
      valueObj (ψ n σ) (vertexOf x, chainVertex n l, chainVertex m c) := fun l c =>
    (apply_vertex hφ σ l (vertexOf x) (chainVertex m c)).trans
      ((congrArg (A.map (σ.map (homOfLE (Fin.le_last l)))).toFunctor.obj
        (congrArg (fun S : PseudoSection P A => S.obj (y l)) (ho c))).trans
          (apply_vertex hψ σ l (vertexOf x) (chainVertex m c)).symm)
  have h₁ : HEq (valueHom (φ n σ) e₁) (valueHom (ψ n σ) e₁) := by
    refine (apply_edge hφ σ hij (vertexOf x) _ (y := vertexOf (y i)) (z := vertexOf (y j)) rfl
        hy).trans
      (HEq.trans ?_ (apply_edge hψ σ hij (vertexOf x) _ (y := vertexOf (y i)) (z := vertexOf (y j))
        rfl
        hy).symm)
    refine map_heq_map _ ?_ ?_ ?_
    · exact congrArg (A.map (σ.map (homOfLE hij))).toFunctor.obj
        (congrArg (fun S : PseudoSection P A => S.obj (y i)) (ho a))
    · exact congrArg (fun S : PseudoSection P A => S.obj (y j)) (ho a)
    · exact (transport_heq hφ rfl hy.symm hy rfl _).trans ((congr_arg_heq
        (fun S : PseudoSection P A => (S.iso (σ.map (homOfLE hij)) (y i)).hom) (ho a)).trans
          (transport_heq hψ rfl hy rfl hy _))
  have h₂ : HEq (valueHom (φ n σ) e₂) (valueHom (ψ n σ) e₂) := by
    refine (apply_constEdge hφ σ j (Edge.id (vertexOf x)) (stdEdge hab) (Edge.id (vertexOf (y j)))
      rfl).trans (HEq.trans ?_ (apply_constEdge hψ σ j (Edge.id (vertexOf x)) (stdEdge hab)
        (Edge.id (vertexOf (y j))) rfl).symm)
    refine map_heq_map _ (congrArg (fun S : PseudoSection P A => S.obj (y j)) (ho a))
      (congrArg (fun S : PseudoSection P A => S.obj (y j)) (ho b)) ?_
    exact congr_arg_heq (fun F : ComposableArrows (PseudoSection P A) m =>
      (F.map (homOfLE hab)).app (y j)) h
  refine (congrArg ((φ n σ).app _) he.symm).trans (Eq.trans ?_ (congrArg ((ψ n σ).app _) he))
  refine arrows_ext ((valueObj_src _ e).trans ((hv i a).trans (valueObj_src _ e).symm))
    ((valueObj_tgt _ e).trans ((hv j b).trans (valueObj_tgt _ e).symm))
    ((valueHom_heq _ e).symm.trans (HEq.trans ?_ (valueHom_heq _ e)))
  exact (heq_of_eq (valueHom_comp (φ n σ) t).symm).trans
    ((heq_comp (hv i a) (hv j a) (hv j b) h₁ h₂).trans (heq_of_eq (valueHom_comp (ψ n σ) t)))

/-- **Coherent transformations into nerves of groupoids are pseudosections.** -/
theorem isIso_toSections : IsIso (toSections P A) :=
  have : ∀ L, IsIso ((toSections P A).app L) := fun _ => (isIso_iff_bijective _).2
    ⟨fun φ ψ h => Subtype.ext (eq_of_readSimplex φ.2 ψ.2 h),
      fun S => ⟨⟨ofSimplex S, isCoherent_ofSimplex S⟩, readSimplex_ofSimplex S⟩⟩
  NatIso.isIso_of_isIso_app _

/-- The value of a transformation at an element is that of its section. -/
theorem toSections_eval {d : D} (x : P.obj d) :
    toSections P A ≫ nerveMap (eval (K := A) x) =
      coherentNat.evalAt (F := P ⋙ discrete) (G := A ⋙ nerveFunctor) d x := by
  refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun φ => ?_
  obtain ⟨S, hS⟩ : ∃ S, S = readSimplex φ.2 := ⟨_, rfl⟩
  obtain rfl : φ = ⟨ofSimplex S, isCoherent_ofSimplex S⟩ :=
    Subtype.ext (eq_of_readSimplex φ.2 _ (hS.symm.trans (readSimplex_ofSimplex S).symm))
  change readSimplex (isCoherent_ofSimplex S) ⋙ eval x = _
  rw [readSimplex_ofSimplex]
  refine CategoryTheory.Functor.hext (fun i => ?_) fun i j h =>
    ((squareFunctor_map_right S x h).symm.trans ?_)
  · change _ = (A.map (𝟙 d)).toFunctor.obj ((S.obj i).obj (P.map (𝟙 d) x))
    simp [eval]
  · exact heq_of_eq rfl

omit [∀ d, IsGroupoid (A.obj d)] in
/-- The passage of a restricted family is that at the image element. -/
theorem transport_precomp_heq {F F' : D ⥤ SSet.{0}} (β : F' ⟶ F) {K : SSet.{0}}
    {φ : CoherentFamily F (A ⋙ nerveFunctor) K} (hφ : φ.IsCoherent) {d d' : D} (g : d ⟶ d')
    {x : (F'.obj d) _⦋0⦌} {y : (F'.obj d') _⦋0⦌} (h : (F'.map g).app _ x = y)
    (h' : (F.map g).app _ ((β.app d).app _ x) = (β.app d').app _ y) (k : K _⦋0⦌) :
    HEq (transport (hφ.precomp β) g h k) (transport hφ g h' k) := by
  unfold transport
  refine HEq.trans ?_ ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm
  refine ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).trans ?_
  let e := chainEdge (n := 1) ((β.app d).app _ x) k (Fin.zero_le (1 : Fin 2))
  have he : ((β.app d) ▷ (Δ[1] ⊗ K)).app (op ⦋1⦌)
      (chainEdge x k (Fin.zero_le (1 : Fin 2))).edge = e.edge :=
    Prod.ext (congrArg Edge.edge (Edge.map_id x (β.app d))) rfl
  exact (valueHom_heq _ _).trans ((congr_arg_heq
    (fun u : ComposableArrows (A.obj d') 1 => u.hom)
      (congrArg (fun z => (φ 1 (ComposableArrows.mk₁ g)).app (op ⦋1⦌) z) he)).trans
        (valueHom_heq _ e).symm)

/-- The sections are natural in the diagram of sets. -/
theorem precomp_toSections {Q : D ⥤ Type} (α : Q ⟶ P) :
    coherentNat.precomp (Functor.whiskerRight α discrete) (A ⋙ nerveFunctor) ≫ toSections Q A =
      toSections P A ≫ nerveMap (precomp α) := by
  refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun φ => ?_
  have ho : ∀ i, sectionAt (φ.2.precomp (Functor.whiskerRight α discrete))
      (chainVertex L.unop.len i) = (precomp α).obj (sectionAt φ.2 (chainVertex L.unop.len i)) :=
    fun i => by
      refine eq_of_obj_heq (fun {d} x => rfl) fun {d d'} f x => ?_
      have hn : P.map f (α.app d x) = α.app d' (Q.map f x) :=
        (NatTrans.naturality_apply α f x).symm
      have e₁ : HEq (transport (φ.2.precomp (Functor.whiskerRight α discrete)) f
          (x := vertexOf x) (y := vertexOf (Q.map f x)) rfl (chainVertex L.unop.len i))
          (transport φ.2 f (F := P ⋙ discrete) (x := vertexOf (α.app d x))
            (y := vertexOf (α.app d' (Q.map f x))) hn (chainVertex L.unop.len i)) :=
        transport_precomp_heq (Functor.whiskerRight α discrete) φ.2 f
          (x := vertexOf x) (y := vertexOf (Q.map f x)) rfl hn (chainVertex L.unop.len i)
      have e₂ : HEq (transport φ.2 f (F := P ⋙ discrete) (x := vertexOf (α.app d x))
            (y := vertexOf (α.app d' (Q.map f x))) hn (chainVertex L.unop.len i))
          ((sectionAt φ.2 (chainVertex L.unop.len i)).iso f (α.app d x)).hom :=
        transport_heq φ.2 rfl hn.symm hn rfl _
      exact e₁.trans (e₂.trans (comp_eqToHom_heq _ (congrArg
        (sectionAt φ.2 (chainVertex L.unop.len i)).obj hn)).symm)
  exact CategoryTheory.Functor.hext ho fun i j h => hom_heq (ho i) (ho j) fun {d} x =>
    (valueHom_heq _ _).trans (valueHom_heq _ _).symm

end HigherFusion.PseudoSection

end
