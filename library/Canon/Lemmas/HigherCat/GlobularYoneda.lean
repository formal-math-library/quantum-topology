import Canon.HigherCat.NFold
import Canon.Lemmas.HigherCat.CoherentFibration
import Canon.Lemmas.HigherCat.CoherentPushout
import Canon.Lemmas.HigherCat.KanFibration

/-!
# The coherent Yoneda lemma for globular diagrams

Let `C` be a small category with an object `e` and `G` a diagram of Kan complexes on the product
of `C` with the multi-indices that is globular at `e`. Then homotopy coherent natural
transformations out of the product of the functor corepresented by `e` with the represented
n-uple simplicial set of `k`, collapsed over objects in the later directions, are weakly
equivalent to `G(e, k)` by evaluation at the universal pair.

The collapse is done at one vertex of one direction at a time, beginning with the last direction.
Collapsing at the vertex `c` of the direction `i` glues the represented object of
`(k₁, …, kᵢ₋₁, 0, …, 0)` along the part over `c`, which is the collapsed object of
`(k₁, …, kᵢ₋₁, 0, kᵢ₊₁, …, kₙ)`; globularity makes restriction along this gluing an
equivalence, and its base change along a fibration is one too.

## Main results

* `HigherCat.GlobularYoneda.isWeakEquivalence_evalAt_point`
-/

open CategoryTheory Simplicial MonoidalCategory Opposite HomotopicalAlgebra
open SSet.modelCategoryQuillen

namespace HigherCat.GlobularYoneda

variable {n : ℕ} {k k' : Fin n → SimplexCategory}

/-- Two morphisms to `k` are identified by the collapse at a set `A` of pairs of a direction and
a vertex when they are equal or, for a pair `(j, c)` in `A`, agree up to `j` and are constant at
`c` in the direction `j`. -/
def Collapse (A : Set (Σ j, Fin ((k j).len + 1))) {l : Fin n → SimplexCategory} (f g : l ⟶ k) :
    Prop :=
  f = g ∨ ∃ p ∈ A, (∀ j, j ≤ p.1 → f j = g j) ∧ f p.1 = (l p.1).const (k p.1) p.2

variable {A A' : Set (Σ j, Fin ((k j).len + 1))} {l l' : Fin n → SimplexCategory}

/-- A collapse is an equivalence relation. -/
theorem collapse_equivalence : Equivalence (Collapse A (l := l)) := by
  refine ⟨fun f => Or.inl rfl, ?_, ?_⟩
  · rintro f g (rfl | ⟨p, hp, hfg, hc⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨p, hp, fun j hj => (hfg j hj).symm, (hfg p.1 le_rfl).symm.trans hc⟩
  · rintro f g h (rfl | ⟨p, hp, hfg, hc⟩) (rfl | ⟨q, hq, hgh, hc'⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨q, hq, hgh, hc'⟩
    · exact Or.inr ⟨p, hp, hfg, hc⟩
    · rcases le_total p.1 q.1 with hpq | hpq
      · exact Or.inr ⟨p, hp, fun j hj => (hfg j hj).trans (hgh j (hj.trans hpq)), hc⟩
      · exact Or.inr ⟨q, hq, fun j hj => (hfg j (hj.trans hpq)).trans (hgh j hj),
          (hfg q.1 hpq).trans hc'⟩

/-- Morphisms with the same class are identified. -/
theorem collapse_of_eq {f g : l ⟶ k}
    (h : Quot.mk (Collapse A) f = Quot.mk (Collapse A) g) : Collapse A f g :=
  collapse_equivalence.eqvGen_iff.1 (Quot.eqvGen_exact h)

/-- A collapse is kept by composition on the side of the source. -/
theorem Collapse.comp_left (v : l' ⟶ l) {f g : l ⟶ k} (h : Collapse A f g) :
    Collapse A (v ≫ f) (v ≫ g) := by
  rcases h with rfl | ⟨p, hp, hfg, hc⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨p, hp, fun j hj => congrArg (v j ≫ ·) (hfg j hj),
      (congrArg (v p.1 ≫ ·) hc).trans rfl⟩

variable {C : Type} [SmallCategory C]

/-- The pairs of an arrow out of `e` and a class of morphisms to `k`. -/
def pairs (e : C) (k : Fin n → SimplexCategory) (A : Set (Σ j, Fin ((k j).len + 1))) :
    C × (Fin n → SimplexCategory)ᵒᵖ ⥤ Type where
  obj d := (e ⟶ d.1) × Quot (Collapse A (l := d.2.unop))
  map u := ↾fun p => (p.1 ≫ u.1, Quot.map (fun f => u.2.unop ≫ f)
    (fun _ _ h => h.comp_left u.2.unop) p.2)
  map_id d := by
    ext ⟨γ, ⟨f⟩⟩
    · exact Category.comp_id γ
    · exact congrArg (Quot.mk _) (Category.id_comp f)
  map_comp u v := by
    ext ⟨γ, ⟨f⟩⟩
    · exact (Category.assoc γ _ _).symm
    · exact congrArg (Quot.mk _) (Category.assoc _ _ f)

/-- The pair of the identities. -/
def point (e : C) (k : Fin n → SimplexCategory) (A : Set (Σ j, Fin ((k j).len + 1))) :
    (pairs e k A).obj (e, op k) :=
  (𝟙 e, Quot.mk _ (𝟙 k))

/-- The map of pairs of a morphism of multi-indices that respects the collapses. -/
def pairsMap (e : C) {A : Set (Σ j, Fin ((k j).len + 1))} {B : Set (Σ j, Fin ((k' j).len + 1))}
    (v : k ⟶ k') (h : ∀ {l} (f g : l ⟶ k), Collapse A f g → Collapse B (f ≫ v) (g ≫ v)) :
    pairs e k A ⟶ pairs e k' B where
  app d := ↾fun p => (p.1, Quot.map (fun f => f ≫ v) h p.2)
  naturality d d' u := by
    ext ⟨γ, ⟨f⟩⟩
    exact Prod.ext rfl (congrArg (Quot.mk _) (Category.assoc _ f v))

/-- The pair of the identities is universal when nothing is collapsed. -/
def pointUniversal (e : C) (k : Fin n → SimplexCategory)
    (A : Set (Σ j, Fin ((k j).len + 1)))
    (h : ∀ {l} (f g : l ⟶ k), Collapse A f g → f = g) :
    UniversalElement (pairs e k A) ((e, op k) : C × _) where
  elt := point e k A
  arrow {d} p := (p.1, (Quot.lift (fun f : d.2.unop ⟶ k => f) h p.2).op)
  map_arrow := by
    rintro d ⟨γ, ⟨f⟩⟩
    exact Prod.ext (Category.id_comp γ) (congrArg (Quot.mk _) (Category.comp_id f))
  arrow_map f := Prod.ext (Category.id_comp _) (Quiver.Hom.unop_inj (Category.comp_id _))

/-! ### The vertex inclusion -/

/-- The value of `freezeFunctor i k`. -/
theorem freeze_obj_apply (i j : Fin n) (k l : Fin n → SimplexCategory) :
    (freezeFunctor i k).obj l j = if j < i then k j else if j = i then ⦋0⦌ else l j := by
  show (if j < i then (Functor.const (Fin n → SimplexCategory)).obj (k j)
    else if j = i then (Functor.const (Fin n → SimplexCategory)).obj ⦋0⦌
    else Pi.eval (fun _ : Fin n => SimplexCategory) j).obj l = _
  split_ifs <;> rfl

/-- Morphisms into an object equal to `⦋0⦌` agree. -/
theorem hom_eq_of_eq_zero {x y : SimplexCategory} (h : y = ⦋0⦌) (f g : x ⟶ y) : f = g := by
  subst h
  exact SimplexCategory.isTerminalZero.hom_ext f g

/-- `freezeFunctor i k` is invertible in the directions up to `i` on every morphism. -/
theorem isIso_freeze_map {i j : Fin n} (h : j ≤ i) (k : Fin n → SimplexCategory)
    {l l' : Fin n → SimplexCategory} (v : l ⟶ l') : IsIso ((freezeFunctor i k).map v j) := by
  show IsIso ((if j < i then (Functor.const (Fin n → SimplexCategory)).obj (k j)
    else if j = i then (Functor.const (Fin n → SimplexCategory)).obj ⦋0⦌
    else Pi.eval (fun _ : Fin n => SimplexCategory) j).map v)
  rcases eq_or_lt_of_le h with rfl | h'
  · rw [if_neg (lt_irrefl _), if_pos rfl]
    exact inferInstanceAs (IsIso (𝟙 _))
  · rw [if_pos h']
    exact inferInstanceAs (IsIso (𝟙 _))

/-- `freezeFunctor i k` is the identity in the directions up to `i` on endomorphisms. -/
theorem freeze_map_endo {i j : Fin n} (h : j ≤ i) (k : Fin n → SimplexCategory)
    {l : Fin n → SimplexCategory} (v : l ⟶ l) : (freezeFunctor i k).map v j = 𝟙 _ := by
  show (if j < i then (Functor.const (Fin n → SimplexCategory)).obj (k j)
    else if j = i then (Functor.const (Fin n → SimplexCategory)).obj ⦋0⦌
    else Pi.eval (fun _ : Fin n => SimplexCategory) j).map v = 𝟙 _
  rcases eq_or_lt_of_le h with rfl | h'
  · rw [if_neg (lt_irrefl _), if_pos rfl]
    rfl
  · rw [if_pos h']
    rfl

variable (i : Fin n) (k : Fin n → SimplexCategory) {A : Set (Σ j, Fin ((k j).len + 1))}

/-- In the direction `i` the multi-index frozen at `i` has `0`. -/
theorem freeze_obj_at (l : Fin n → SimplexCategory) : (freezeFunctor i k).obj l i = ⦋0⦌ := by
  rw [freeze_obj_apply, if_neg (lt_irrefl i), if_pos rfl]

/-- Away from `i` the multi-index of `k` frozen at `i` has the entries of `k`. -/
theorem freeze_obj_ne {j : Fin n} (h : j ≠ i) : (freezeFunctor i k).obj k j = k j := by
  rw [freeze_obj_apply, if_neg h, ite_self]

/-- The inclusion of the part of `k` over the vertex `c` in the direction `i`. -/
def vertexIncl (c : Fin ((k i).len + 1)) : (freezeFunctor i k).obj k ⟶ k := fun j =>
  if h : j = i then SimplexCategory.const _ (k j) (Fin.cast (by rw [h]) c)
  else eqToHom (freeze_obj_ne i k h)

/-- In the direction `i` the vertex inclusion is constant at the vertex. -/
theorem vertexIncl_self (c : Fin ((k i).len + 1)) :
    vertexIncl i k c i = SimplexCategory.const _ (k i) c :=
  (dif_pos rfl).trans rfl

/-- Away from `i` the vertex inclusion is invertible. -/
theorem isIso_vertexIncl (c : Fin ((k i).len + 1)) {j : Fin n} (h : j ≠ i) :
    IsIso (vertexIncl i k c j) := by
  rw [vertexIncl, dif_neg h]
  infer_instance

/-- Morphisms into the part over a vertex are determined by their composites with the vertex
inclusion. -/
theorem eq_of_comp_vertexIncl (c : Fin ((k i).len + 1)) {j : Fin n}
    {f g : l ⟶ (freezeFunctor i k).obj k}
    (h : (f ≫ vertexIncl i k c) j = (g ≫ vertexIncl i k c) j) : f j = g j := by
  by_cases hj : j = i
  · subst hj
    exact hom_eq_of_eq_zero (freeze_obj_at _ k k) _ _
  · have := isIso_vertexIncl i k c hj
    exact (cancel_mono (vertexIncl i k c j)).1 h

/-- In the direction `i` every composite with the vertex inclusion is constant at the vertex. -/
theorem comp_vertexIncl_self (c : Fin ((k i).len + 1)) (f : l ⟶ (freezeFunctor i k).obj k) :
    (f ≫ vertexIncl i k c) i = (l i).const (k i) c := by
  show f i ≫ vertexIncl i k c i = _
  rw [vertexIncl_self]
  rfl

/-- A morphism that is constant at `c` in the direction `i` factors through the vertex
inclusion. -/
theorem exists_comp_vertexIncl (c : Fin ((k i).len + 1)) {f : l ⟶ k}
    (hf : f i = (l i).const (k i) c) : ∃ f', f' ≫ vertexIncl i k c = f := by
  refine ⟨fun j => if h : j = i then SimplexCategory.const _ _ 0
    else f j ≫ eqToHom (freeze_obj_ne i k h).symm, funext fun j => ?_⟩
  show (if h : j = i then SimplexCategory.const _ _ 0 else _) ≫ vertexIncl i k c j = f j
  by_cases hj : j = i
  · subst hj
    rw [dif_pos rfl, vertexIncl_self, hf]
    rfl
  · rw [dif_neg hj, vertexIncl, dif_neg hj, Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id]

/-- The pairs of the directions after `i`. -/
def later : Set (Σ j, Fin (((freezeFunctor i k).obj k j).len + 1)) := {p | i < p.1}

variable {e : C} {G : C × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}

/-- Evaluation at the pair of identities, out of the collapse at a set of pairs. -/
def Good (G : C × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) (e : C) (k : Fin n → SimplexCategory)
    (A : Set (Σ j, Fin ((k j).len + 1))) : Prop :=
  IsWeakEquivalence (coherentNat.evalAt (F := pairs e k A ⋙ discrete) (G := G)
    ((e, op k) : C × _) (point e k A))

/-- When nothing is collapsed, evaluation is an equivalence by the coherent Yoneda lemma. -/
theorem good_of_eq (h : ∀ {l} (f g : l ⟶ k), Collapse A f g → f = g) :
    ∀ {A' : Set (Σ j, Fin ((k j).len + 1))}, A' = A → Good G e k A' := by
  rintro _ rfl
  exact (pointUniversal e k _ h).isWeakEquivalence_evalAt G

/-- A section of the evaluation at a universal element, followed by evaluation at an element, is
the image of the arrow that classifies the element. -/
theorem coherentNatSection_evalAt_apply {D : Type} [SmallCategory D] {P : D ⥤ Type} {c d : D}
    (w : UniversalElement P c) (G : D ⥤ SSet.{0}) (x : P.obj d) :
    w.coherentNatSection G ≫ coherentNat.evalAt (F := P ⋙ discrete) d x = G.map (w.arrow x) := by
  ext Δ y
  change SSet.yonedaEquiv ((w.sect (G := G) (SSet.yonedaEquiv.symm y)).evalAt d x) = _
  have h : (w.sect (G := G) (SSet.yonedaEquiv.symm y)).evalAt d x =
      SSet.yonedaEquiv.symm y ≫ G.map (w.arrow x) := by
    refine (lift_const_lift (A := discrete.obj (P.obj d)) x _ _).trans ?_
    refine (congrArg (_ ≫ ·) (w.lift_const_sect _ 0 (ComposableArrows.mk₀ d) x)).trans ?_
    refine (CartesianMonoidalCategory.lift_snd_assoc _ _ _).trans ?_
    refine (Category.id_comp _).trans ?_
    exact congrArg (fun t => SSet.yonedaEquiv.symm y ≫ G.map t) (Category.comp_id _)
  rw [h]
  exact (SSet.yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply _ _))

variable (hK : ∀ d, SSet.KanComplex (G.obj d))
  (hG : ∀ (i : Fin n) (k l : Fin n → SimplexCategory),
    IsWeakEquivalence (G.map ((𝟙 e, ((freezeFunctor i k).map (toZero l)).op) :
      ((e, op ((freezeFunctor i k).obj (zeroIndex n))) : C × _) ⟶
        (e, op ((freezeFunctor i k).obj l)))))

include hK hG in
/-- Collapsing at one more vertex of the direction `i` keeps evaluation an equivalence. -/
theorem good_insert (c : Fin ((k i).len + 1)) (hle : ∀ p ∈ A, i ≤ p.1)
    (hlater : ∀ p : Σ j, Fin ((k j).len + 1), i < p.1 → p ∈ A)
    (hc : (⟨i, c⟩ : Σ j, Fin ((k j).len + 1)) ∉ A) (hA : Good G e k A)
    (hw : Good G e ((freezeFunctor i k).obj k) (later i k))
    {A' : Set (Σ j, Fin ((k j).len + 1))} (hA' : A' = insert ⟨i, c⟩ A) : Good G e k A' := by
  subst hA'
  let w := (freezeFunctor i k).obj k
  let z := (freezeFunctor i k).obj (zeroIndex n)
  let ι : w ⟶ k := vertexIncl i k c
  let u : w ⟶ z := (freezeFunctor i k).map (toZero k)
  let s₀ : zeroIndex n ⟶ k := fun j => SimplexCategory.const ⦋0⦌ (k j) 0
  let s : z ⟶ w := (freezeFunctor i k).map s₀
  have hsu : s ≫ u = 𝟙 z := by
    show (freezeFunctor i k).map s₀ ≫ (freezeFunctor i k).map (toZero k) = 𝟙 _
    rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact congrArg _ (funext fun _ => SimplexCategory.isTerminalZero.hom_ext _ _)
  have hus : ∀ j, j ≤ i → (u ≫ s) j = 𝟙 _ := fun j hj => by
    show ((freezeFunctor i k).map (toZero k) ≫ (freezeFunctor i k).map s₀) j = 𝟙 _
    rw [← Functor.map_comp]
    exact freeze_map_endo hj k _
  have hz : ∀ {l} {f g : l ⟶ w}, (∀ j, j ≤ i → f j = g j) → f ≫ u = g ≫ u := fun {l f g} h =>
    funext fun j => by
      by_cases hj : j ≤ i
      · exact congrArg (· ≫ u j) (h j hj)
      · refine hom_eq_of_eq_zero ?_ _ _
        show (freezeFunctor i k).obj (zeroIndex n) j = _
        rw [freeze_obj_apply, if_neg fun h' => hj h'.le, if_neg fun h' => hj h'.le]
  have hα : ∀ {l} (f g : l ⟶ w), Collapse (later i k) f g → Collapse A (f ≫ ι) (g ≫ ι) := by
    rintro l f g (rfl | ⟨⟨j, c'⟩, hj, hfg, hf⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨⟨j, (ι j).toOrderHom c'⟩, hlater _ hj,
        fun j' hj' => congrArg (· ≫ ι j') (hfg j' hj'), ?_⟩
      exact (congrArg (· ≫ ι j) hf).trans rfl
  have hπ : ∀ {l} (f g : l ⟶ w), Collapse (later i k) f g → Collapse ∅ (f ≫ u) (g ≫ u) := by
    rintro l f g (rfl | ⟨⟨j, c'⟩, hj, hfg, hf⟩)
    · exact Or.inl rfl
    · exact Or.inl (hz fun j' hj' => hfg j' (hj'.trans hj.le))
  have hβ : ∀ {l} (f g : l ⟶ k), Collapse A f g →
      Collapse (insert ⟨i, c⟩ A) (f ≫ 𝟙 k) (g ≫ 𝟙 k) := by
    rintro l f g (rfl | ⟨p, hp, h⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨p, Or.inr hp, by simpa only [Category.comp_id] using h⟩
  have hγ : ∀ {l} (f g : l ⟶ z), Collapse ∅ f g →
      Collapse (insert ⟨i, c⟩ A) (f ≫ s ≫ ι) (g ≫ s ≫ ι) := by
    rintro l f g (rfl | ⟨p, hp, -⟩)
    · exact Or.inl rfl
    · exact hp.elim
  let α : pairs e w (later i k) ⟶ pairs e k A := pairsMap e ι hα
  let π : pairs e w (later i k) ⟶ pairs e z ∅ := pairsMap e u hπ
  let β : pairs e k A ⟶ pairs e k (insert ⟨i, c⟩ A) := pairsMap e (𝟙 k) hβ
  let γ : pairs e z ∅ ⟶ pairs e k (insert ⟨i, c⟩ A) := pairsMap e (s ≫ ι) hγ
  have hsq : α ≫ β = π ≫ γ := by
    ext d ⟨a, ⟨f⟩⟩
    refine Prod.ext rfl (Quot.sound (Or.inr ⟨⟨i, c⟩, Or.inl rfl, fun j hj => ?_, ?_⟩))
    · have hid : u j ≫ s j = 𝟙 _ := hus j hj
      show (f j ≫ ι j) ≫ 𝟙 _ = (f j ≫ u j) ≫ s j ≫ ι j
      rw [Category.comp_id, Category.assoc, reassoc_of% hid]
    · show (f i ≫ ι i) ≫ 𝟙 _ = _
      rw [Category.comp_id]
      exact comp_vertexIncl_self i k c f
  have hβs : ∀ d, Function.Surjective (β.app d) := by
    rintro d ⟨a, ⟨f⟩⟩
    exact ⟨(a, Quot.mk _ f), Prod.ext rfl (congrArg (Quot.mk _) (Category.comp_id f))⟩
  have hπs : ∀ d, Function.Surjective (π.app d) := by
    rintro d ⟨a, ⟨f⟩⟩
    exact ⟨(a, Quot.mk _ (f ≫ s)), Prod.ext rfl (congrArg (Quot.mk _)
      ((Category.assoc _ _ _).trans ((congrArg (f ≫ ·) hsu).trans (Category.comp_id f))))⟩
  have hfib : ∀ d (x y : (pairs e k A).obj d), β.app d x = β.app d y →
      x = y ∨ ∃ p q, α.app d p = x ∧ α.app d q = y ∧ π.app d p = π.app d q := by
    rintro d ⟨a, ⟨f⟩⟩ ⟨b, ⟨g⟩⟩ h
    obtain rfl : a = b := congrArg Prod.fst h
    have h' : Collapse (insert ⟨i, c⟩ A) (f ≫ 𝟙 k) (g ≫ 𝟙 k) :=
      collapse_of_eq (congrArg Prod.snd h)
    rw [Category.comp_id, Category.comp_id] at h'
    rcases h' with rfl | ⟨p, hp, hfg, hf⟩
    · exact Or.inl rfl
    rcases hp with rfl | hp
    · obtain ⟨f', rfl⟩ := exists_comp_vertexIncl i k c hf
      obtain ⟨g', rfl⟩ := exists_comp_vertexIncl i k c ((hfg i le_rfl).symm.trans hf)
      exact Or.inr ⟨(a, Quot.mk _ f'), (a, Quot.mk _ g'), rfl, rfl,
        Prod.ext rfl (congrArg (Quot.mk _)
          (hz fun j hj => eq_of_comp_vertexIncl i k c (hfg j hj)))⟩
    · exact Or.inl (Prod.ext rfl (Quot.sound (Or.inr ⟨p, hp, hfg, hf⟩)))
  have : ∀ d, Mono ((Functor.whiskerRight α discrete).app d) := fun d => by
    refine (NatTrans.mono_iff_mono_app _).2 fun m => (mono_iff_injective _).2 ?_
    rintro ⟨a, ⟨f⟩⟩ ⟨b, ⟨g⟩⟩ h
    obtain rfl : a = b := congrArg Prod.fst h
    refine Prod.ext rfl ?_
    rcases collapse_of_eq (congrArg Prod.snd h) with h | ⟨⟨j, c'⟩, hp, hfg, hf⟩
    · exact congrArg (Quot.mk _) (funext fun j => eq_of_comp_vertexIncl i k c (congrFun h j))
    · rcases eq_or_lt_of_le (hle _ hp) with hj | hj
      · obtain rfl : i = j := hj
        have hcc : (d.2.unop i).const (k i) c = (d.2.unop i).const (k i) c' :=
          (comp_vertexIncl_self i k c f).symm.trans hf
        obtain rfl : c = c' := congrArg (fun t : d.2.unop i ⟶ k i => t.toOrderHom 0) hcc
        exact absurd hp hc
      · have := isIso_vertexIncl i k c hj.ne'
        refine Quot.sound (Or.inr ⟨⟨j, (inv (ι j)).toOrderHom c'⟩, hj,
          fun j' hj' => eq_of_comp_vertexIncl i k c (hfg j' hj'), ?_⟩)
        refine ((IsIso.eq_comp_inv (ι j)).2 hf).trans ?_
        rfl
  have := coherentNat.fibration_precomp_of_mono (Functor.whiskerRight α discrete) hK
  have hKan : ∀ {F : C × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{0}},
      SSet.KanComplex (coherentNat F G) := coherentNat.kanComplex_of_kanComplex hK
  have hπe : IsWeakEquivalence (coherentNat.precomp (Functor.whiskerRight π discrete) G) := by
    let U := pointUniversal e z ∅ (fun f g h => h.resolve_right fun ⟨_, hp, _⟩ => hp.elim)
    have hU := U.isWeakEquivalence_evalAt G
    have hS : IsWeakEquivalence (U.coherentNatSection G) := by
      refine IsWeakEquivalence.of_comp_right hU ?_
      rw [U.coherentNatSection_evalAt]
      exact isWeakEquivalence_id _
    refine IsWeakEquivalence.of_comp_right hw (IsWeakEquivalence.of_comp_left hS ?_)
    have hx : U.arrow (π.app ((e, op w) : C × _) (point e w (later i k))) =
        ((𝟙 e, u.op) : ((e, op z) : C × _) ⟶ (e, op w)) :=
      Prod.ext rfl (congrArg Quiver.Hom.op (Category.id_comp u))
    have key : U.coherentNatSection G ≫ coherentNat.precomp (Functor.whiskerRight π discrete) G ≫
        coherentNat.evalAt (F := pairs e w (later i k) ⋙ discrete) ((e, op w) : C × _)
          (point e w (later i k)) = G.map ((𝟙 e, u.op) : ((e, op z) : C × _) ⟶ (e, op w)) := by
      rw [coherentNat.precomp_evalAt, ← hx]
      exact coherentNatSection_evalAt_apply U G _
    rw [key]
    exact hG i k k
  obtain ⟨g, hg₁, hg₂⟩ := hπe.exists_homotopyInverse
  have hβe := isWeakEquivalence_of_isPullback_of_homotopyInverse g hg₁ hg₂
    (coherentNat.isPullback_precomp_of_glued α π β γ hsq hβs hπs hfib (G := G))
  have hpt : β.app ((e, op k) : C × _) (point e k A) = point e k (insert ⟨i, c⟩ A) :=
    Prod.ext rfl (congrArg (Quot.mk _) (Category.comp_id _))
  have h := hβe.comp hA
  rw [coherentNat.precomp_evalAt] at h
  rw [Good, ← hpt]
  exact h

include hK hG in
/-- Evaluation at the pair of identities is an equivalence out of the collapse at all pairs of
the last `d` directions, for every `d`. -/
theorem good_of_directions : ∀ (d : ℕ) (k : Fin n → SimplexCategory)
    {A : Set (Σ j, Fin ((k j).len + 1))}, A = {p | n ≤ p.1.val + d} → Good G e k A := by
  intro d
  induction d with
  | zero =>
    intro k A hA
    refine good_of_eq k (A := A) ?_ rfl
    rintro l f g (h | ⟨p, hp, -⟩)
    · exact h
    · subst hA
      exact absurd (show n ≤ p.1.val + 0 from hp) (by omega)
  | succ d ih =>
    intro k A hA
    by_cases hd : n ≤ d
    · exact ih k (hA.trans (Set.ext fun p => by simp only [Set.mem_ofPred_eq]; omega))
    let i : Fin n := ⟨n - (d + 1), by omega⟩
    have hlast : ∀ (k : Fin n → SimplexCategory),
        {p : Σ j, Fin ((k j).len + 1) | i < p.1} = {p | n ≤ p.1.val + d} := fun k =>
      Set.ext fun p => by simp only [Set.mem_ofPred_eq, Fin.lt_def, i]; omega
    have main : ∀ S : Finset ℕ, ∀ {A : Set (Σ j, Fin ((k j).len + 1))},
        A = {p | i < p.1 ∨ p.1 = i ∧ p.2.val ∈ S} → Good G e k A := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro A hA
        exact ih k (hA.trans ((Set.ext fun p => by simp).trans (hlast k)))
      | insert a S ha hS =>
        intro A hA
        by_cases hlt : a < (k i).len + 1
        · refine good_insert i k hK hG ⟨a, hlt⟩ (A := {p | i < p.1 ∨ p.1 = i ∧ p.2.val ∈ S})
            (fun p hp => hp.elim le_of_lt fun h => h.1.ge) (fun p hp => Or.inl hp) ?_ (hS rfl)
            (ih _ (hlast _)) (hA.trans (Set.ext ?_))
          · rintro (h | ⟨-, h⟩)
            exacts [lt_irrefl _ h, ha h]
          · rintro ⟨j, b⟩
            simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Finset.mem_insert, Sigma.mk.injEq]
            constructor
            · rintro (h | ⟨rfl, rfl | h⟩)
              exacts [Or.inr (Or.inl h), Or.inl ⟨rfl, HEq.rfl⟩, Or.inr (Or.inr ⟨rfl, h⟩)]
            · rintro (⟨rfl, h⟩ | h | ⟨rfl, h⟩)
              exacts [Or.inr ⟨rfl, Or.inl (congrArg Fin.val (eq_of_heq h))⟩, Or.inl h,
                Or.inr ⟨rfl, Or.inr h⟩]
        · refine hS (hA.trans (Set.ext fun ⟨j, b⟩ => ?_))
          simp only [Set.mem_ofPred_eq, Finset.mem_insert]
          refine or_congr Iff.rfl (and_congr_right fun hj => ⟨?_, Or.inr⟩)
          rintro (rfl | h)
          · subst hj
            exact absurd b.isLt hlt
          · exact h
    refine main (Finset.range ((k i).len + 1)) (hA.trans (Set.ext fun ⟨j, b⟩ => ?_))
    simp only [Set.mem_ofPred_eq, Finset.mem_range, Fin.lt_def, Fin.ext_iff, i]
    constructor
    · intro h
      by_cases hj : j.val = n - (d + 1)
      · obtain rfl : j = i := Fin.ext hj
        exact Or.inr ⟨hj, b.isLt⟩
      · exact Or.inl (by omega)
    · rintro (h | ⟨h, -⟩) <;> omega

include hK hG in
/-- Evaluation at the pair of identities is an equivalence out of the collapse at all pairs, for
every multi-index. -/
theorem isWeakEquivalence_evalAt_point :
    IsWeakEquivalence (coherentNat.evalAt (F := pairs e k Set.univ ⋙ discrete) (G := G)
      ((e, op k) : C × _) (point e k Set.univ)) :=
  good_of_directions hK hG n k (Set.ext fun p => by simp)

end HigherCat.GlobularYoneda
