/-
Commutative cubes are the functors on the finite subsets of the index set.
-/
import Canon.Khovanov.CommutativeCube
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Data.Finset.Sort

/-!
# Commutative cubes and functors on the lattice of subsets

A commutative `I`-cube gives the objects and the edges of a diagram on the finite subsets of `I`,
ordered by inclusion.  The commuting squares make the composite of the structure maps along a
chain of subsets `L ⊂ La ⊂ Lab ⊂ ⋯` independent of the order in which the elements are added, so
the cube extends, in exactly one way, to a functor `Finset I ⥤ B`.

## Main definitions

* `KhovanovB.CommutativeCube.ofFunctor F`: the cube of a functor `F : Finset I ⥤ B`.
* `KhovanovB.CommutativeCube.toFunctor V`: the functor that extends the cube `V`.
* `KhovanovB.CommutativeCube.equivFunctor`: the bijection between cubes and functors.
-/

namespace KhovanovB

universe u v w

namespace CommutativeCube

open CategoryTheory

variable {I : Type u} [DecidableEq I] {B : Type v} [Category.{w} B]

/-- The commutative cube of a functor on the finite subsets of `I`, ordered by inclusion: the
objects are the values of the functor, and the structure map at `(L, a)` is its value on the
inclusion of `L` into `insert a L`. -/
def ofFunctor (F : Finset I ⥤ B) : CommutativeCube I B where
  obj := F.obj
  map L a _ := F.map (homOfLE (Finset.subset_insert a L))
  comm L a b _ _ _ _ := by
    rw [← eqToHom_map F (Finset.insert_comm a b L), ← F.map_comp, ← F.map_comp, ← F.map_comp]
    exact congrArg F.map (Subsingleton.elim _ _)

/-- The objects of the cube of a functor are the values of the functor. -/
theorem ofFunctor_obj (F : Finset I ⥤ B) (L : Finset I) : (ofFunctor F).obj L = F.obj L := rfl

/-- The structure map at `(L, a)` of the cube of a functor `F` is the value of `F` on the inclusion
of `L` into `insert a L`. -/
theorem ofFunctor_map (F : Finset I ⥤ B) (L : Finset I) (a : I) (ha : a ∉ L) :
    (ofFunctor F).map L a ha = F.map (homOfLE (Finset.subset_insert a L)) := rfl

variable (V : CommutativeCube I B)

/-- If the list `a :: l` has no repetition and none of its elements lies in `L`, then no element of
`l` lies in `insert a L`. -/
private theorem notMem_insert_of_cons {a : I} {l : List I} {L : Finset I} (hn : (a :: l).Nodup)
    (hL : ∀ b ∈ a :: l, b ∉ L) : ∀ b ∈ l, b ∉ insert a L := fun b hb => by
  rw [Finset.mem_insert, not_or]
  exact ⟨fun h => (List.nodup_cons.1 hn).1 (h ▸ hb), hL b (List.mem_cons_of_mem a hb)⟩

/-- If `L` together with the elements of `a :: l` is `L'`, then `insert a L` together with the
elements of `l` is `L'` too. -/
private theorem union_cons {a : I} {l : List I} {L L' : Finset I}
    (h : L ∪ (a :: l).toFinset = L') : insert a L ∪ l.toFinset = L' := by
  rw [← h, List.toFinset_cons, Finset.insert_union, Finset.union_insert]

/-- The composite of the structure maps of `V` that add the elements of the list `l` to the
subset `L`, one at a time, in the order of the list; `L'` is the subset reached. -/
def chain : ∀ (l : List I) (L L' : Finset I), l.Nodup → (∀ a ∈ l, a ∉ L) →
    L ∪ l.toFinset = L' → (V.obj L ⟶ V.obj L')
  | [], _, _, _, _, h => eqToHom (congrArg V.obj (by simpa using h))
  | a :: l, L, L', hn, hL, h =>
    V.map L a (hL a List.mem_cons_self) ≫
      chain l (insert a L) L' (List.nodup_cons.1 hn).2 (notMem_insert_of_cons hn hL) (union_cons h)

/-- Changing the starting subset to an equal one changes the chain by the identification of the
two objects. -/
theorem eqToHom_chain (l : List I) {L₁ L₂ : Finset I} (e : L₁ = L₂) (L' : Finset I)
    (hn : l.Nodup) (hL₁ : ∀ a ∈ l, a ∉ L₁) (hL₂ : ∀ a ∈ l, a ∉ L₂)
    (h₁ : L₁ ∪ l.toFinset = L') (h₂ : L₂ ∪ l.toFinset = L') :
    eqToHom (congrArg V.obj e) ≫ V.chain l L₂ L' hn hL₂ h₂ = V.chain l L₁ L' hn hL₁ h₁ := by
  subst e
  simp

/-- The composite along a chain does not depend on the order in which the elements are added. -/
theorem chain_perm {l l' : List I} (hp : l.Perm l') : ∀ (L L' : Finset I) (hn : l.Nodup)
    (hn' : l'.Nodup) (hL : ∀ a ∈ l, a ∉ L) (hL' : ∀ a ∈ l', a ∉ L) (h : L ∪ l.toFinset = L')
    (h' : L ∪ l'.toFinset = L'), V.chain l L L' hn hL h = V.chain l' L L' hn' hL' h' := by
  induction hp with
  | nil => intro L L' hn hn' hL hL' h h'; rfl
  | cons a hp ih =>
    intro L L' hn hn' hL hL' h h'
    simp only [chain]
    rw [ih]
  | swap a b l =>
    intro L L' hn hn' hL hL' h h'
    have hab : a ≠ b := fun e => (List.nodup_cons.1 hn').1 (e ▸ List.mem_cons_self)
    have ha : a ∉ L := hL a (by simp)
    have hb : b ∉ L := hL b (by simp)
    have hab' : b ∉ insert a L := by simp [Finset.mem_insert, hb, Ne.symm hab]
    have hba' : a ∉ insert b L := by simp [Finset.mem_insert, ha, hab]
    simp only [chain]
    rw [← Category.assoc (V.map L a ha), V.comm L a b ha hb hab' hba']
    simp only [Category.assoc]
    rw [eqToHom_chain V l (Finset.insert_comm a b L)]
  | trans hp₁ hp₂ ih₁ ih₂ =>
    intro L L' hn hn' hL hL' h h'
    exact (ih₁ L L' hn (hp₁.nodup_iff.1 hn) hL (fun a ha => hL a (hp₁.mem_iff.2 ha)) h
      (by rw [← h, List.toFinset_eq_of_perm _ _ hp₁])).trans (ih₂ L L' _ hn' _ hL' _ h')

/-- The chain along a concatenated list is the composite of the two chains. -/
theorem chain_append : ∀ (l₁ l₂ : List I) (L L' L'' : Finset I) (hn : (l₁ ++ l₂).Nodup)
    (hL : ∀ a ∈ l₁ ++ l₂, a ∉ L) (h : L ∪ (l₁ ++ l₂).toFinset = L'') (hn₁ : l₁.Nodup)
    (hL₁ : ∀ a ∈ l₁, a ∉ L) (h₁ : L ∪ l₁.toFinset = L') (hn₂ : l₂.Nodup)
    (hL₂ : ∀ a ∈ l₂, a ∉ L') (h₂ : L' ∪ l₂.toFinset = L''),
    V.chain (l₁ ++ l₂) L L'' hn hL h = V.chain l₁ L L' hn₁ hL₁ h₁ ≫ V.chain l₂ L' L'' hn₂ hL₂ h₂
  | [], l₂, L, L', L'', hn, hL, h, hn₁, hL₁, h₁, hn₂, hL₂, h₂ => by
    obtain rfl : L = L' := by simpa using h₁
    simp [chain]
  | a :: l₁, l₂, L, L', L'', hn, hL, h, hn₁, hL₁, h₁, hn₂, hL₂, h₂ => by
    simp only [List.cons_append, chain, Category.assoc]
    rw [chain_append l₁ l₂ (insert a L) L' L'' _ _ _ (List.nodup_cons.1 hn₁).2
      (notMem_insert_of_cons hn₁ hL₁) (union_cons h₁) hn₂ hL₂ h₂]

/-- The functor on the finite subsets of `I` that extends the cube `V`: it has the objects of
`V`, and sends the inclusion of `L` into `L'` to the composite of the structure maps that add
the elements of `L' \ L` one at a time, in any order. -/
noncomputable def toFunctor : Finset I ⥤ B where
  obj := V.obj
  map {L L'} f := V.chain (L' \ L).toList L L' (Finset.nodup_toList _) (by simp)
    (by simp [Finset.union_sdiff_of_subset (leOfHom f)])
  map_id L := by
    have h : (L \ L).toList = [] := by simp
    have key : ∀ (l : List I) (hl : l = []) (hn : l.Nodup) (hL : ∀ a ∈ l, a ∉ L)
        (h : L ∪ l.toFinset = L), V.chain l L L hn hL h = 𝟙 _ := by
      intro l hl hn hL h; subst hl; simp [chain]
    exact key _ h _ _ _
  map_comp {L L' L''} f g := by
    have hLL' : L ⊆ L' := leOfHom f
    have hL'L'' : L' ⊆ L'' := leOfHom g
    have hd : ∀ a ∈ (L' \ L).toList, a ∉ (L'' \ L').toList := fun a ha ha' => by
      simp only [Finset.mem_toList, Finset.mem_sdiff] at ha ha'
      exact ha'.2 ha.1
    have hn : ((L' \ L).toList ++ (L'' \ L').toList).Nodup :=
      List.nodup_append.2 ⟨Finset.nodup_toList _, Finset.nodup_toList _,
        fun a ha b hb hab => hd a ha (hab ▸ hb)⟩
    have hp : (L'' \ L).toList.Perm ((L' \ L).toList ++ (L'' \ L').toList) := by
      refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hn).2 fun a => ?_
      simp only [Finset.mem_toList, Finset.mem_sdiff, List.mem_append]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases h3 : a ∈ L'
        · exact Or.inl ⟨h3, h2⟩
        · exact Or.inr ⟨h1, h3⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨hL'L'' h1, h2⟩
        · exact ⟨h1, fun h3 => h2 (hLL' h3)⟩
    have hmem : ∀ a ∈ (L' \ L).toList ++ (L'' \ L').toList, a ∉ L := fun a ha => by
      simp only [List.mem_append, Finset.mem_toList, Finset.mem_sdiff] at ha
      rcases ha with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact h2
      · exact fun h3 => h2 (hLL' h3)
    have hu : L ∪ ((L' \ L).toList ++ (L'' \ L').toList).toFinset = L'' := by
      rw [List.toFinset_append, Finset.toList_toFinset, Finset.toList_toFinset, ← Finset.union_assoc,
        Finset.union_sdiff_of_subset hLL', Finset.union_sdiff_of_subset hL'L'']
    rw [chain_perm V hp L L'' (Finset.nodup_toList _) hn (by simp) hmem
        (by simp [Finset.union_sdiff_of_subset (hLL'.trans hL'L'')]) hu,
      chain_append V _ _ L L' L'' hn hmem hu (Finset.nodup_toList _) (by simp)
        (by simp [Finset.union_sdiff_of_subset hLL']) (Finset.nodup_toList _) (by simp)
        (by simp [Finset.union_sdiff_of_subset hL'L''])]

/-- The values of the functor of a cube `V` on objects are the objects of `V`. -/
theorem toFunctor_obj (L : Finset I) : V.toFunctor.obj L = V.obj L := rfl

/-- The functor of a cube has the structure maps of the cube on the inclusions `L ⊆ La`. -/
theorem toFunctor_map_homOfLE (L : Finset I) (a : I) (ha : a ∉ L) :
    V.toFunctor.map (homOfLE (Finset.subset_insert a L)) = V.map L a ha := by
  have h : (insert a L \ L).toList = [a] := by
    rw [Finset.insert_sdiff_of_notMem _ ha, Finset.sdiff_self, Finset.insert_empty,
      Finset.toList_singleton]
  have key : ∀ (l : List I) (hl : l = [a]) (hn : l.Nodup) (hL : ∀ b ∈ l, b ∉ L)
      (h : L ∪ l.toFinset = insert a L), V.chain l L (insert a L) hn hL h = V.map L a ha := by
    intro l hl hn hL h; subst hl; simp [chain]
  exact key _ h _ _ _

/-- The cube of the functor of a cube is the cube. -/
theorem ofFunctor_toFunctor : ofFunctor V.toFunctor = V := by
  obtain ⟨obj, map, comm⟩ := V
  simp only [ofFunctor, mk.injEq]
  refine ⟨rfl, heq_of_eq ?_⟩
  funext L a ha
  exact toFunctor_map_homOfLE ⟨obj, map, comm⟩ L a ha

/-- In the cube of a functor, the composite along a chain is the value of the functor on the
inclusion. -/
theorem ofFunctor_chain (F : Finset I ⥤ B) : ∀ (l : List I) (L L' : Finset I) (hn : l.Nodup)
    (hL : ∀ a ∈ l, a ∉ L) (h : L ∪ l.toFinset = L'),
    (ofFunctor F).chain l L L' hn hL h = F.map (homOfLE (h ▸ Finset.subset_union_left))
  | [], L, L', hn, hL, h => by
    obtain rfl : L = L' := by simpa using h
    simp only [chain, eqToHom_refl]
    exact (F.map_id L).symm
  | a :: l, L, L', hn, hL, h => by
    simp only [chain]
    rw [ofFunctor_chain F l (insert a L) L' _ _ (union_cons h)]
    exact (F.map_comp _ _).symm.trans (congrArg F.map (Subsingleton.elim _ _))

/-- The functor of the cube of a functor is the functor. -/
theorem toFunctor_ofFunctor (F : Finset I ⥤ B) : (ofFunctor F).toFunctor = F := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun L L' f => heq_of_eq ?_
  exact (ofFunctor_chain F _ L L' _ _ _).trans (congrArg F.map (Subsingleton.elim _ _))

/-- Commutative `I`-cubes over `B` are the functors from the finite subsets of `I`, ordered by
inclusion, to `B`. -/
noncomputable def equivFunctor : CommutativeCube I B ≃ (Finset I ⥤ B) where
  toFun := toFunctor
  invFun := ofFunctor
  left_inv := ofFunctor_toFunctor
  right_inv := toFunctor_ofFunctor

end CommutativeCube

end KhovanovB
