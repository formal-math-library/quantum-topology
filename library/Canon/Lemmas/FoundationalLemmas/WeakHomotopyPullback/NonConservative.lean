import Canon.AlgebraicTopology.Quasicategory.Comma
import Canon.Lemmas.SSet.MappingSpacePoint
import Canon.Lemmas.SSet.MappingSpaceVertex
import Mathlib.CategoryTheory.Adhesive.Basic
import Mathlib.CategoryTheory.SingleObj

/-!
# A strict pullback whose comparison functors are full and not conservative

Labelling every edge of a simplex freely gives, for each type of labels, a simplicial set whose
homotopy category is codiscrete, and so are those of its exponentials. The nerve of the monoid
`ℕ` embeds into the one with labels in `ℕ` by the composites of its edges. Glue two copies along
this nerve. The square is a pullback; its comparison functors are full, since the absorbing
element `0` gives a morphism between any two objects of the corner, and not conservative, since
`0` is no unit while all morphisms of the two copies are invertible.

* `FoundationalLemmas.NonConservative.edgeLabels`: the simplicial set of labellings of edges.
* `FoundationalLemmas.NonConservative.full_square`: fullness at every `A`.
* `FoundationalLemmas.NonConservative.not_reflectsIso`: failure to reflect isomorphisms at
  `A = Δ[0]`.
-/

open CategoryTheory SimplicialCategory Limits Simplicial Opposite SSet

namespace FoundationalLemmas.NonConservative

/-- The simplicial set whose `n`-simplices label the maps `⦋1⦌ ⟶ ⦋n⦌` by elements of `L`. -/
def edgeLabels (L : Type) : SSet.{0} where
  obj m := (⦋1⦌ ⟶ m.unop) → L
  map f := TypeCat.ofHom fun x e ↦ x (e ≫ f.unop)

/-- An edge of a standard simplex. -/
def arrow {n : ℕ} (i j : Fin (n + 1)) (h : i ≤ j) : ⦋1⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk ⟨![i, j], by
    rw [Fin.monotone_iff_le_succ]; intro l; fin_cases l; exact h⟩

/-- An edge of a standard simplex is given by its two ends. -/
theorem hom_ext₁ {n : SimplexCategory} {a b : ⦋1⦌ ⟶ n}
    (h₀ : a.toOrderHom 0 = b.toOrderHom 0) (h₁ : a.toOrderHom 1 = b.toOrderHom 1) : a = b := by
  ext l
  fin_cases l
  · exact congrArg Fin.val h₀
  · exact congrArg Fin.val h₁

section Homotopy

open SimplexCategory.Truncated SimplicialObject.Truncated

variable {L : Type}

/-- A chosen edge between two vertices of `edgeLabels L`. -/
def chosenEdge (x y : (edgeLabels L) _⦋0⦌) : SSet.Edge x y :=
  SSet.Edge.mk (fun a ↦ if a.toOrderHom 1 = 0 then x (SimplexCategory.const _ _ 0)
      else y (SimplexCategory.const _ _ 0))
    (by
      funext b
      obtain rfl : b = SimplexCategory.const _ _ 0 :=
        hom_ext₁ (Subsingleton.elim (α := Fin 1) _ _) (Subsingleton.elim (α := Fin 1) _ _)
      rfl)
    (by
      funext b
      obtain rfl : b = SimplexCategory.const _ _ 0 :=
        hom_ext₁ (Subsingleton.elim (α := Fin 1) _ _) (Subsingleton.elim (α := Fin 1) _ _)
      rfl)

/-- Any three edges between three vertices of `edgeLabels L` bound a triangle. -/
def triangle {x y z : (edgeLabels L) _⦋0⦌} (e₀₁ : SSet.Edge x y) (e₁₂ : SSet.Edge y z)
    (e₀₂ : SSet.Edge x z) : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂ :=
  SSet.Edge.CompStruct.mk
    (fun a ↦ ![![e₀₁.edge (arrow 0 0 le_rfl), e₀₁.edge (arrow 0 1 (by decide)),
        e₀₂.edge (arrow 0 1 (by decide))],
      ![e₀₁.edge (arrow 1 1 le_rfl), e₀₁.edge (arrow 1 1 le_rfl),
        e₁₂.edge (arrow 0 1 (by decide))],
      ![e₀₂.edge (arrow 1 1 le_rfl), e₀₂.edge (arrow 1 1 le_rfl),
        e₁₂.edge (arrow 1 1 le_rfl)]] (a.toOrderHom 0) (a.toOrderHom 1))
    (by
      funext b
      obtain ⟨i, j, h, rfl⟩ : ∃ i j h, b = arrow i j h :=
        ⟨_, _, b.toOrderHom.monotone (Fin.zero_le (1 : Fin 2)), hom_ext₁ rfl rfl⟩
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide))
    (by
      have h₁ : e₀₁.edge (arrow 1 1 le_rfl) = e₁₂.edge (arrow 0 0 le_rfl) := by
        have a := congrFun e₀₁.tgt_eq (SimplexCategory.const _ _ 0)
        have b := congrFun e₁₂.src_eq (SimplexCategory.const _ _ 0)
        refine ((congrArg e₀₁.edge ?_).trans a).trans (b.symm.trans (congrArg e₁₂.edge ?_)) <;>
          exact hom_ext₁ rfl rfl
      funext b
      obtain ⟨i, j, h, rfl⟩ : ∃ i j h, b = arrow i j h :=
        ⟨_, _, b.toOrderHom.monotone (Fin.zero_le (1 : Fin 2)), hom_ext₁ rfl rfl⟩
      fin_cases i <;> fin_cases j <;> first | rfl | exact h₁ | exact absurd h (by decide))
    (by
      have h₀ : e₀₁.edge (arrow 0 0 le_rfl) = e₀₂.edge (arrow 0 0 le_rfl) := by
        have a := congrFun e₀₁.src_eq (SimplexCategory.const _ _ 0)
        have b := congrFun e₀₂.src_eq (SimplexCategory.const _ _ 0)
        refine ((congrArg e₀₁.edge ?_).trans a).trans (b.symm.trans (congrArg e₀₂.edge ?_)) <;>
          exact hom_ext₁ rfl rfl
      have h₂ : e₁₂.edge (arrow 1 1 le_rfl) = e₀₂.edge (arrow 1 1 le_rfl) := by
        have a := congrFun e₁₂.tgt_eq (SimplexCategory.const _ _ 0)
        have b := congrFun e₀₂.tgt_eq (SimplexCategory.const _ _ 0)
        refine ((congrArg e₁₂.edge ?_).trans a).trans (b.symm.trans (congrArg e₀₂.edge ?_)) <;>
          exact hom_ext₁ rfl rfl
      funext b
      obtain ⟨i, j, h, rfl⟩ : ∃ i j h, b = arrow i j h :=
        ⟨_, _, b.toOrderHom.monotone (Fin.zero_le (1 : Fin 2)), hom_ext₁ rfl rfl⟩
      fin_cases i <;> fin_cases j <;>
        first | rfl | exact h₀ | exact h₂ | exact absurd h (by decide))

/-- Parallel edges of `edgeLabels L` are homotopic. -/
theorem homMk_eq {x y : (edgeLabels L) _⦋0⦌} (e e' : SSet.Edge x y) :
    Truncated.HomotopyCategory.homMk e.toTruncated =
      Truncated.HomotopyCategory.homMk e'.toTruncated := by
  have t := Truncated.HomotopyCategory.homMk_comp_homMk (triangle (SSet.Edge.id x) e e')
  exact ((Category.id_comp _).symm.trans ((congrArg (· ≫ Truncated.HomotopyCategory.homMk _)
    (Truncated.HomotopyCategory.homMk_id _).symm).trans t))

/-- The homotopy category of `edgeLabels L` has exactly one morphism between two objects. -/
theorem unique_hom (X Y : hoFunctor.obj (edgeLabels L)) : Nonempty (Unique (X ⟶ Y)) := by
  let V := (truncation 2).obj (edgeLabels L)
  let G : InducedCategory (Discrete PUnit.{1}) (fun _ : (edgeLabels L) _⦋0⦌ ↦ ⟨PUnit.unit⟩) ⥤
      V.HomotopyCategory :=
    { obj := fun x ↦ Truncated.HomotopyCategory.mk x
      map := fun {x y} _ ↦ Truncated.HomotopyCategory.homMk (chosenEdge x y).toTruncated
      map_id := fun (x : (edgeLabels L) _⦋0⦌) ↦
        (homMk_eq (chosenEdge x x) (SSet.Edge.id x)).trans
          (Truncated.HomotopyCategory.homMk_id (V := V) x)
      map_comp := fun {x y z} _ _ ↦ (Truncated.HomotopyCategory.homMk_comp_homMk
        (triangle (chosenEdge x y) (chosenEdge y z) (chosenEdge x z))).symm }
  let F : V.HomotopyCategory ⥤
      InducedCategory (Discrete PUnit.{1}) (fun _ : (edgeLabels L) _⦋0⦌ ↦ ⟨PUnit.unit⟩) :=
    Truncated.HomotopyCategory.lift (fun x ↦ x) (fun _ ↦ ⟨𝟙 _⟩)
      (fun _ ↦ InducedCategory.hom_ext (Subsingleton.elim _ _))
      (fun _ ↦ InducedCategory.hom_ext (Subsingleton.elim _ _))
  have hFG : F ⋙ G = 𝟭 _ := by
    refine Truncated.HomotopyCategory.functor_ext (fun _ ↦ rfl) fun x y e ↦ ?_
    simp only [Functor.id_map]
    exact homMk_eq (chosenEdge x y) (SSet.Edge.ofTruncated e)
  obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective (V := V) X
  obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective (V := V) Y
  have : (F ⋙ G).Faithful := hFG ▸ inferInstance
  have : F.Faithful := Functor.Faithful.of_comp F G
  exact ⟨⟨⟨Truncated.HomotopyCategory.homMk (chosenEdge x y).toTruncated⟩, fun _ ↦
    F.map_injective (InducedCategory.hom_ext (Subsingleton.elim _ _))⟩⟩

end Homotopy

/-- The maps out of `A` into labellings of edges are labellings of the edges of `A`: the
exponential of `edgeLabels L` by `A` is `edgeLabels (A _⦋1⦌ → L)`. -/
def sHomIso (A : SSet.{0}) (L : Type) : sHom A (edgeLabels L) ≅ edgeLabels (A _⦋1⦌ → L) where
  hom :=
    { app := fun _ ↦ TypeCat.ofHom fun x a σ ↦ x.app (op ⦋1⦌) a.op σ (𝟙 _) }
  inv :=
    { app := fun _ ↦ TypeCat.ofHom fun x ↦
        { app := fun c a ↦ TypeCat.ofHom fun t e ↦ x (e ≫ a.unop) (A.map e.op t)
          naturality := fun {c d} f a ↦ by
            ext t
            funext e
            show x (e ≫ f.unop ≫ a.unop) (A.map e.op (A.map f t)) =
              x ((e ≫ f.unop) ≫ a.unop) (A.map (e ≫ f.unop).op t)
            rw [Category.assoc, op_comp, CategoryTheory.Functor.map_comp]
            rfl } }
  hom_inv_id := by
    ext n x
    refine Functor.HomObj.ext ?_
    funext c a
    ext t
    funext e
    exact (congrFun (ConcreteCategory.congr_hom (x.naturality e.op a) t) (𝟙 _)).trans
      (congrArg (x.app c a t) (Category.id_comp e))
  inv_hom_id := by
    ext n x
    funext a σ
    show x (𝟙 _ ≫ a) (A.map (𝟙 (op ⦋1⦌)) σ) = x a σ
    rw [Category.id_comp, CategoryTheory.Functor.map_id]
    rfl

/-- The exponentials of `edgeLabels L` have codiscrete homotopy categories. -/
theorem unique_hom_sHom (A : SSet.{0}) (L : Type)
    (a b : hoFunctor.obj (sHom A (edgeLabels L))) : Nonempty (Unique (a ⟶ b)) := by
  let e := Cat.equivOfIso (hoFunctor.mapIso (sHomIso A L))
  obtain ⟨u⟩ := unique_hom (e.functor.obj a) (e.functor.obj b)
  exact ⟨⟨⟨e.functor.preimage u.default⟩, fun f ↦ e.functor.map_injective
    ((u.uniq _).trans (u.uniq _).symm)⟩⟩

/-- The composites of the edges of a simplex of the nerve of the monoid `ℕ`. -/
def label : nerve (SingleObj ℕ) ⟶ edgeLabels ℕ where
  app m := TypeCat.ofHom fun x e ↦
    (x.map (homOfLE (e.toOrderHom.monotone (Fin.zero_le (1 : Fin 2)))) : ℕ)

/-- A simplex of the nerve is given by the composites of its edges. -/
instance mono_label : Mono label := by
  have (n : SimplexCategoryᵒᵖ) : Mono (label.app n) := by
    refine (mono_iff_injective _).2 fun x y h ↦
      CategoryTheory.Functor.ext (fun _ ↦ rfl) fun i j g ↦ ?_
    have h' := congrFun h (arrow (n := n.unop.len) i j (leOfHom g))
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
    exact h'
  exact NatTrans.mono_of_mono_app _

/-- Two copies of the labellings glued along the nerve meet in the nerve. -/
theorem isPullback_label :
    IsPullback label label (pushout.inl label label) (pushout.inr label label) :=
  Adhesive.isPullback_of_isPushout_of_mono_left (IsPushout.of_hasPushout _ _)

/-- The composite over a pair of positions of the prism between two simplices of the nerve whose
crossing arrows are the absorbing element `0`. -/
def bridgeMap {n : ℕ} (x y : ComposableArrows (SingleObj ℕ) n) (a : Fin (n + 1) → Fin 2)
    {i j : Fin (n + 1)} (g : i ⟶ j) : ℕ :=
  if a i = a j then (if a i = 0 then x.map g else y.map g) else (0 : ℕ)

/-- The simplex of the nerve between two simplices with crossing arrows `0`. -/
def bridge {n : ℕ} (x y : ComposableArrows (SingleObj ℕ) n) (a : Fin (n + 1) →o Fin 2) :
    ComposableArrows (SingleObj ℕ) n where
  obj _ := SingleObj.star ℕ
  map g := bridgeMap x y a g
  map_id i := by
    show bridgeMap x y a (𝟙 i) = (1 : ℕ)
    rw [bridgeMap, if_pos rfl]
    split
    · exact x.map_id i
    · exact y.map_id i
  map_comp {i j k} f g := by
    show bridgeMap x y a (f ≫ g) = bridgeMap x y a g * bridgeMap x y a f
    rcases eq_or_ne (a i) (a j) with hij | hij
    · rcases eq_or_ne (a j) (a k) with hjk | hjk
      · rw [bridgeMap, bridgeMap, bridgeMap, if_pos (hij.trans hjk), if_pos hjk, if_pos hij, ← hij]
        split
        · exact x.map_comp f g
        · exact y.map_comp f g
      · rw [bridgeMap, bridgeMap, if_neg fun h ↦ hjk (hij.symm.trans h), if_neg hjk, Nat.zero_mul]
    · have h₁ := a.monotone (leOfHom f)
      have h₂ := a.monotone (leOfHom g)
      have hik : a i ≠ a k := fun h ↦ hij (le_antisymm h₁ (h ▸ h₂))
      rw [bridgeMap, if_neg hik]
      show 0 = bridgeMap x y a g * bridgeMap x y a f
      simp only [bridgeMap, if_neg hij, Nat.mul_zero]

/-- Between any two vertices of the exponential of the nerve of the monoid `ℕ` there is an
edge, whose arrows across are `0`. -/
theorem nonempty_edge (A : SSet.{0}) (z z' : (sHom A (nerve (SingleObj ℕ))) _⦋0⦌) :
    Nonempty (SSet.Edge z z') := by
  let p (c : SimplexCategoryᵒᵖ) : op ⦋0⦌ ⟶ c := (SimplexCategory.const c.unop ⦋0⦌ 0).op
  refine ⟨SSet.Edge.mk
    { app := fun c a ↦ TypeCat.ofHom fun t ↦
        bridge (z.app c (p c) t) (z'.app c (p c) t) a.unop.toOrderHom
      naturality := fun {c d} f a ↦ ?_ } ?_ ?_⟩
  · ext t
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun i j g ↦ ?_
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
    have hz := fun (w : (sHom A (nerve (SingleObj ℕ))) _⦋0⦌) ↦
      ConcreteCategory.congr_hom (w.naturality f (p c)) t
    have e : p c ≫ f = p d := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
    show bridgeMap (z.app d (p d) (A.map f t)) (z'.app d (p d) (A.map f t)) _ g =
      bridgeMap (z.app c (p c) t) (z'.app c (p c) t) a.unop.toOrderHom (homOfLE _)
    rw [← e]
    unfold bridgeMap
    refine if_congr Iff.rfl (if_congr Iff.rfl ?_ ?_) rfl
    · exact congrArg (fun s : ComposableArrows (SingleObj ℕ) _ ↦ (s.map g : ℕ)) (hz z)
    · exact congrArg (fun s : ComposableArrows (SingleObj ℕ) _ ↦ (s.map g : ℕ)) (hz z')
  · refine Functor.HomObj.ext ?_
    funext c b
    ext t
    have e : b = p c := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
    subst e
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun i j g ↦ ?_
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
    rfl
  · refine Functor.HomObj.ext ?_
    funext c b
    ext t
    have e : b = p c := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
    subst e
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun i j g ↦ ?_
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
    rfl

/-- **Fullness at every `A`.** -/
theorem full_square (A : SSet.{0}) {z z' : hoFunctor.obj (sHom A (nerve (SingleObj ℕ)))}
    (u : (hoEHomMap A label).obj z ⟶ (hoEHomMap A label).obj z')
    (v : (hoEHomMap A label).obj z ⟶ (hoEHomMap A label).obj z') :
    ∃ w : z ⟶ z', (hoEHomMap A label).map w = u ∧ (hoEHomMap A label).map w = v := by
  obtain ⟨a, rfl⟩ := Truncated.HomotopyCategory.mk_surjective
    (V := (truncation 2).obj (sHom A (nerve (SingleObj ℕ)))) z
  obtain ⟨b, rfl⟩ := Truncated.HomotopyCategory.mk_surjective
    (V := (truncation 2).obj (sHom A (nerve (SingleObj ℕ)))) z'
  obtain ⟨e⟩ := nonempty_edge A a b
  obtain ⟨hu⟩ := unique_hom_sHom A ℕ ((hoEHomMap A label).obj (Truncated.HomotopyCategory.mk a))
    ((hoEHomMap A label).obj (Truncated.HomotopyCategory.mk b))
  exact ⟨Truncated.HomotopyCategory.homMk e.toTruncated,
    (hu.uniq _).trans (hu.uniq _).symm, (hu.uniq _).trans (hu.uniq _).symm⟩

/-- **Conservativity fails at `A = Δ[0]`**: `0` is not invertible, its images are. -/
theorem not_reflectsIso :
    ¬ ∀ {z z' : hoFunctor.obj (sHom Δ[0] (nerve (SingleObj ℕ)))} (w : z ⟶ z'),
      IsIso ((hoEHomMap Δ[0] label).map w) → IsIso ((hoEHomMap Δ[0] label).map w) → IsIso w := by
  intro h
  let e := Cat.equivOfIso (hoSHomStdSimplexZeroNerveIso (SingleObj ℕ))
  let z := e.inverse.obj (SingleObj.star ℕ)
  obtain ⟨w, hw⟩ := e.functor.map_surjective (X := z) (Y := z) (0 : ℕ)
  have hiso : IsIso ((hoEHomMap Δ[0] label).map w) := by
    obtain ⟨h₁⟩ := unique_hom_sHom Δ[0] ℕ ((hoEHomMap Δ[0] label).obj z)
      ((hoEHomMap Δ[0] label).obj z)
    exact ((h₁.uniq _).trans (h₁.uniq _).symm : (hoEHomMap Δ[0] label).map w = 𝟙 _) ▸ inferInstance
  have := h w hiso hiso
  have hinv := IsIso.hom_inv_id (e.functor.map w)
  generalize inv (e.functor.map w) = r at hinv
  rw [hw] at hinv
  have h₀ : ∀ n : ℕ, n * 0 ≠ 1 := fun n ↦ by simp
  exact h₀ r hinv

end FoundationalLemmas.NonConservative
