import Canon.AlgebraicTopology.Operad.Colored.Tensor
import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic

/-!
# The associative operad and its category of operators

The coloured operad `Assoc` has one colour, and its operations on a finite set are the linear
orderings of the set; its category of operators is the category `Assoc^⊗` of finite pointed sets
and based maps with linearly ordered fibres.
-/

universe u

namespace LinearOrderings

open CategoryTheory

/-- The linear orderings of a set. -/
abbrev Ordering (I : Type) : Type := {r : I → I → Prop // IsLinearOrder I r}

namespace Ordering

variable {I J : Type}

/-- A linear ordering is reflexive. -/
theorem refl (φ : Ordering I) (i : I) : φ.1 i i := φ.2.refl i

/-- A linear ordering is transitive. -/
theorem trans (φ : Ordering I) {i j k : I} (h : φ.1 i j) (h' : φ.1 j k) : φ.1 i k :=
  φ.2.trans _ _ _ h h'

/-- A linear ordering is antisymmetric. -/
theorem antisymm (φ : Ordering I) {i j : I} (h : φ.1 i j) (h' : φ.1 j i) : i = j :=
  φ.2.antisymm _ _ h h'

/-- A linear ordering is total. -/
theorem total (φ : Ordering I) (i j : I) : φ.1 i j ∨ φ.1 j i := φ.2.total i j

/-- A linear ordering from its four laws. -/
def mk (r : I → I → Prop) (h₁ : ∀ i, r i i) (h₂ : ∀ i j k, r i j → r j k → r i k)
    (h₃ : ∀ i j, r i j → r j i → i = j) (h₄ : ∀ i j, r i j ∨ r j i) : Ordering I :=
  ⟨r, { refl := h₁, trans := h₂, antisymm := h₃, total := h₄ }⟩

/-- The ordering of the pairs: first by the ordering of the blocks, then within a block. -/
def blockRel {I : J → Type} (φ : ∀ j, Ordering (I j)) (ω : Ordering J) :
    (Σ j, I j) → (Σ j, I j) → Prop :=
  Sigma.Lex (fun j j' => ω.1 j j' ∧ j ≠ j') fun j => (φ j).1

/-- Within a block the pairs are ordered by the ordering of the block. -/
theorem blockRel_same {I : J → Type} (φ : ∀ j, Ordering (I j)) (ω : Ordering J) {j : J}
    (a b : I j) : blockRel φ ω ⟨j, a⟩ ⟨j, b⟩ ↔ (φ j).1 a b := by
  rw [blockRel, Sigma.lex_iff]
  simp

/-- Pairs of different blocks are ordered by their blocks. -/
theorem blockRel_ne {I : J → Type} (φ : ∀ j, Ordering (I j)) (ω : Ordering J)
    {p q : Σ j, I j} (h : p.1 ≠ q.1) : blockRel φ ω p q ↔ ω.1 p.1 q.1 := by
  rw [blockRel, Sigma.lex_iff]
  simp [h]

/-- The ordering of the pairs refines the ordering of their blocks. -/
theorem blockRel_le {I : J → Type} (φ : ∀ j, Ordering (I j)) (ω : Ordering J)
    {p q : Σ j, I j} (h : blockRel φ ω p q) : ω.1 p.1 q.1 := by
  obtain hpq | hpq := eq_or_ne p.1 q.1
  · rw [hpq]; exact ω.refl _
  · exact (blockRel_ne φ ω hpq).1 h

/-- The linear ordering of the pairs: first by the ordering of the blocks, then within a block. -/
def block {I : J → Type} (φ : ∀ j, Ordering (I j)) (ω : Ordering J) : Ordering (Σ j, I j) :=
  mk (blockRel φ ω) (fun p => (blockRel_same φ ω _ _).2 ((φ p.1).refl _))
    (fun p q r h h' => by
      obtain ⟨i, a⟩ := p
      obtain ⟨j, b⟩ := q
      obtain ⟨k, c⟩ := r
      have hω := ω.trans (blockRel_le φ ω h) (blockRel_le φ ω h')
      obtain rfl | hik := eq_or_ne i k
      · obtain rfl : i = j := ω.antisymm (blockRel_le φ ω h) (blockRel_le φ ω h')
        exact (blockRel_same φ ω _ _).2
          ((φ i).trans ((blockRel_same φ ω _ _).1 h) ((blockRel_same φ ω _ _).1 h'))
      · exact (blockRel_ne φ ω hik).2 hω)
    (fun p q h h' => by
      obtain ⟨i, a⟩ := p
      obtain ⟨j, b⟩ := q
      obtain rfl : i = j := ω.antisymm (blockRel_le φ ω h) (blockRel_le φ ω h')
      exact congrArg _
        ((φ i).antisymm ((blockRel_same φ ω _ _).1 h) ((blockRel_same φ ω _ _).1 h')))
    (fun p q => by
      obtain ⟨i, a⟩ := p
      obtain ⟨j, b⟩ := q
      obtain rfl | hij := eq_or_ne i j
      · exact ((φ i).total a b).imp (blockRel_same φ ω _ _).2 (blockRel_same φ ω _ _).2
      · exact (ω.total i j).imp (blockRel_ne φ ω hij).2 (blockRel_ne φ ω hij.symm).2)

/-- Two orderings with the same comparisons are equal. -/
theorem ext {φ ψ : Ordering I} (h : ∀ i j, φ.1 i j ↔ ψ.1 i j) : φ = ψ :=
  Subtype.ext (funext fun i => funext fun j => propext (h i j))

/-- Two orderings of pairs are equal if they agree within the blocks and between them. -/
theorem ext' {I : J → Type} {φ ψ : Ordering (Σ j, I j)}
    (h : ∀ j (a b : I j), φ.1 ⟨j, a⟩ ⟨j, b⟩ ↔ ψ.1 ⟨j, a⟩ ⟨j, b⟩)
    (h' : ∀ p q : Σ j, I j, p.1 ≠ q.1 → (φ.1 p q ↔ ψ.1 p q)) : φ = ψ :=
  ext fun p q => by
    obtain ⟨i, a⟩ := p
    obtain ⟨j, b⟩ := q
    obtain rfl | hij := eq_or_ne i j
    · exact h i a b
    · exact h' _ _ hij

end Ordering

/-- The associative operad: one colour, and the operations on a finite set are its linear
orderings; orderings of the blocks are composed with an ordering of the set of blocks
lexicographically. -/
def operad : ColoredOperad.{0, 0} where
  Color := PUnit
  Mul I _ _ _ := Ordering I
  str :=
    { relabel := fun e φ => .mk (fun i i' => φ.1 (e i) (e i')) (fun _ => φ.refl _)
        (fun _ _ _ => φ.trans) (fun _ _ h h' => e.injective (φ.antisymm h h'))
        fun _ _ => φ.total _ _
      id := fun _ => .mk (fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial)
        (fun _ _ _ _ => rfl) fun _ _ => .inl trivial
      comp := fun φ ω => .block φ ω
      relabel_refl := fun _ => rfl
      relabel_trans := fun _ _ _ => rfl
      id_comp := fun ω => Ordering.ext' (fun j _ _ => iff_of_true
        ((Ordering.blockRel_same _ ω _ _).2 trivial) (ω.refl j))
        fun _ _ h => Ordering.blockRel_ne _ ω h
      comp_id := fun φ => Ordering.ext' (fun _ _ _ => Ordering.blockRel_same _ _ _ _)
        fun _ _ h => absurd rfl h
      comp_assoc := fun φ χ ω => Ordering.ext' (fun k p q => by
          obtain ⟨i, a⟩ := p
          obtain ⟨j, b⟩ := q
          refine (Ordering.blockRel_same _ ω _ _).trans ?_
          obtain rfl | hij := eq_or_ne i j
          · exact (Ordering.blockRel_same (φ k) (χ k) a b).trans
              (Ordering.blockRel_same (fun q : Σ k, _ => φ q.1 q.2) (.block χ ω)
                (j := ⟨k, i⟩) a b).symm
          · exact (Ordering.blockRel_ne (φ k) (χ k) (p := ⟨i, a⟩) (q := ⟨j, b⟩) hij).trans
              ((Ordering.blockRel_ne (fun q : Σ k, _ => φ q.1 q.2) (.block χ ω)
                (p := ⟨⟨k, i⟩, a⟩) (q := ⟨⟨k, j⟩, b⟩) fun h => hij (by simpa using h)).trans
                (Ordering.blockRel_same χ ω i j)).symm)
        fun p q h => (Ordering.blockRel_ne (fun k => .block (φ k) (χ k)) ω h).trans
          ((Ordering.blockRel_ne (fun q : Σ k, _ => φ q.1 q.2) (.block χ ω)
            (p := ⟨⟨p.1, p.2.1⟩, p.2.2⟩) (q := ⟨⟨q.1, q.2.1⟩, q.2.2⟩)
            fun h' => h (Sigma.mk.inj_iff.1 h').1).trans (Ordering.blockRel_ne χ ω
              (p := ⟨p.1, p.2.1⟩) (q := ⟨q.1, q.2.1⟩) h)).symm
      comp_relabel_outer := fun e φ ω => Ordering.ext'
        (fun j a b => (Ordering.blockRel_same (fun j' => φ (e j')) _ a b).trans
          (Ordering.blockRel_same φ ω (j := e j) a b).symm)
        fun p q h => (Ordering.blockRel_ne _ _ h).trans
          (Ordering.blockRel_ne φ ω (p := ⟨e p.1, p.2⟩) (q := ⟨e q.1, q.2⟩)
            fun h' => h (e.injective h')).symm
      comp_relabel_inner := fun e φ ω => Ordering.ext'
        (fun j a b => (Ordering.blockRel_same _ ω a b).trans
          (Ordering.blockRel_same φ ω (e j a) (e j b)).symm)
        fun p q h => (Ordering.blockRel_ne _ ω h).trans
          (Ordering.blockRel_ne φ ω (p := ⟨p.1, e p.1 p.2⟩) (q := ⟨q.1, e q.1 q.2⟩) h).symm }

section Lists

variable {α : Type} [DecidableEq α] {p : α → Prop}

/-- A relation along a list holds from an earlier member to a later one. -/
theorem rel_of_idxOf_lt {l : List α} {S : α → α → Prop} (h : l.Pairwise S)
    {a b : α} (hb : b ∈ l) (hab : l.idxOf a < l.idxOf b) : S a b := by
  have hb' := List.idxOf_lt_length_of_mem hb
  have := List.pairwise_iff_getElem.1 h _ _ (hab.trans hb') hb' hab
  rwa [List.getElem_idxOf, List.getElem_idxOf] at this

/-- The ordering of the members of a list without repetitions, in the order of the list. -/
def ofList (l : List α) (h : ∀ a, a ∈ l ↔ p a) : Ordering {a // p a} :=
  .mk (fun a b => l.idxOf a.1 ≤ l.idxOf b.1) (fun _ => le_rfl) (fun _ _ _ => le_trans)
    (fun a _ h₁ h₂ => Subtype.ext
      ((List.idxOf_inj ((h _).2 a.2)).1 (le_antisymm h₁ h₂))) fun _ _ => le_total _ _

/-- A list without repetitions is increasing in its own ordering. -/
theorem pairwise_ofList {l : List α} (hl : l.Nodup) (h : ∀ a, a ∈ l ↔ p a) :
    l.Pairwise fun a b => ∀ ha hb, (ofList l h).1 ⟨a, ha⟩ ⟨b, hb⟩ :=
  List.pairwise_iff_getElem.2 fun i j hi hj hij _ _ => by
    change l.idxOf l[i] ≤ l.idxOf l[j]
    rw [hl.idxOf_getElem, hl.idxOf_getElem]
    exact hij.le

/-- An ordering in which a list is increasing is the ordering of the list. -/
theorem ofList_eq {l : List α} (h : ∀ a, a ∈ l ↔ p a) {s : Ordering {a // p a}}
    (hs : l.Pairwise fun a b => ∀ ha hb, s.1 ⟨a, ha⟩ ⟨b, hb⟩) : ofList l h = s := by
  have key (a b : {a // p a}) (hab : l.idxOf a.1 < l.idxOf b.1) : s.1 a b :=
    rel_of_idxOf_lt hs ((h _).2 b.2) hab a.2 b.2
  refine Ordering.ext fun a b => ⟨fun hab => ?_, fun hab => ?_⟩
  · obtain h' | h' := (show l.idxOf a.1 ≤ l.idxOf b.1 from hab).lt_or_eq
    · exact key a b h'
    · obtain rfl : a = b := Subtype.ext ((List.idxOf_inj ((h _).2 a.2)).1 h')
      exact s.refl a
  · by_contra hn
    obtain rfl := s.antisymm hab (key b a (not_le.1 hn))
    exact hn le_rfl

/-- A list without repetitions is determined by its ordering. -/
theorem ofList_injective {l l' : List α} (hl : l.Nodup) (hl' : l'.Nodup)
    (h : ∀ a, a ∈ l ↔ p a) (h' : ∀ a, a ∈ l' ↔ p a) (e : ofList l h = ofList l' h') : l = l' :=
  ((List.perm_ext_iff_of_nodup hl hl').2 fun a => (h a).trans (h' a).symm).eq_of_pairwise
    (fun a b ha hb hab hba => congrArg Subtype.val ((ofList l h).antisymm
      (hab ((h a).1 ha) ((h' b).1 hb)) (hba _ _)))
    (pairwise_ofList hl h) (e ▸ pairwise_ofList hl' h')

/-- Every linear ordering of a finite set is the ordering of a list. -/
theorem exists_ofList_eq [Finite α] (s : Ordering {a // p a}) :
    ∃ (l : List α) (_ : l.Nodup) (h : ∀ a, a ∈ l ↔ p a), ofList l h = s := by
  classical
  have := Fintype.ofFinite {a // p a}
  have := s.2
  have hl : ((Finset.univ.sort s.1).map Subtype.val).Nodup :=
    (Finset.sort_nodup _ _).map Subtype.val_injective
  refine ⟨(Finset.univ.sort s.1).map Subtype.val, hl, fun a => ?_, ofList_eq _ ?_⟩
  · simp
  · exact List.pairwise_map.2 ((Finset.pairwise_sort _ _).imp fun h _ _ => h)

end Lists

section Fibres

open ColoredOperad ColoredOperad.Tensor

/-- The ordering of a fibre of a based map with linearly ordered fibres. -/
def ofFibre {m n : ℕ} (f : Ass.Hom m n) (j : Fin n) : Ordering (fiber f.toFinPointed j) :=
  ofList (f.fibre j) fun i => f.mem_fibre i j

/-- The fibres of a composite are ordered lexicographically. -/
theorem pairwise_flatMap_fibre {l m n : ℕ} (f : Ass.Hom l m) (g : Ass.Hom m n) (k : Fin n) :
    ((g.fibre k).flatMap f.fibre).Pairwise fun a b => ∀ ha hb,
      Ordering.blockRel (fun j : fiber g.toFinPointed k => ofFibre f j.1) (ofFibre g k)
        (compFiberEquiv f.toFinPointed g.toFinPointed k ⟨a, ha⟩)
        (compFiberEquiv f.toFinPointed g.toFinPointed k ⟨b, hb⟩) := by
  have e {a : Fin l} {j : Fin m} ha (haj : a ∈ f.fibre j) (hj : j ∈ g.fibre k) :
      compFiberEquiv f.toFinPointed g.toFinPointed k ⟨a, ha⟩ =
        ⟨⟨j, (g.mem_fibre j k).1 hj⟩, ⟨a, (f.mem_fibre a j).1 haj⟩⟩ :=
    (compFiberEquiv f.toFinPointed g.toFinPointed k).apply_symm_apply
      ⟨⟨j, (g.mem_fibre j k).1 hj⟩, ⟨a, (f.mem_fibre a j).1 haj⟩⟩
  refine List.pairwise_flatMap.2 ⟨fun j hj => ?_, ?_⟩
  · refine (pairwise_ofList (f.nodup j) fun i => f.mem_fibre i j).imp_of_mem
      fun {a b} ha hb h ha' hb' => ?_
    rw [e ha' ha hj, e hb' hb hj]
    exact (Ordering.blockRel_same _ _ _ _).2 (h _ _)
  · refine ((pairwise_ofList (g.nodup k) fun i => g.mem_fibre i k).and
      (g.nodup k)).imp_of_mem fun {i j} hi hj h a ha b hb ha' hb' => ?_
    rw [e ha' ha hi, e hb' hb hj]
    exact (Ordering.blockRel_ne _ _ fun h' => h.2 (congrArg Subtype.val h')).2 (h.1 _ _)

/-- The fibres of a composite are ordered by the composite in the associative operad. -/
theorem ofFibre_comp {l m n : ℕ} (f : Ass.Hom l m) (g : Ass.Hom m n) (k : Fin n)
    (h : ∀ a, a ∈ (g.fibre k).flatMap f.fibre ↔
      (f.toFinPointed ≫ g.toFinPointed).hom.toFun (some a) = some k) :
    ofList ((g.fibre k).flatMap f.fibre) h =
      operad.str.relabel (X := fun _ => PUnit.unit) (Y := PUnit.unit)
        (compFiberEquiv f.toFinPointed g.toFinPointed k)
        (operad.str.comp (X := fun _ _ => PUnit.unit) (Y := fun _ => PUnit.unit) (Z := PUnit.unit)
          (fun j : fiber g.toFinPointed k => ofFibre f j.1) (ofFibre g k)) :=
  ofList_eq h (pairwise_flatMap_fibre f g k)

/-- A based map with linearly ordered fibres as a map of the category of operators of the
associative operad. -/
def toTensor : Assoc ⥤ Tensor operad where
  obj n := ⟨n, fun _ => PUnit.unit⟩
  map f := ⟨f.toFinPointed, ofFibre f⟩
  map_id n := Hom.ext' rfl fun j => heq_of_eq (Ordering.ext fun a b => by
    obtain rfl : a = b := Subtype.ext (Option.some_injective _ (a.2.trans b.2.symm))
    exact iff_of_true (Ordering.refl _ a) (Ordering.refl _ a))
  map_comp f g := Hom.ext' rfl fun k => heq_of_eq (ofFibre_comp f g k
    fun a => Ass.Hom.mem_fibre (f ≫ g) a k)

/-- Linear orderings of the fibres are operations of the associative operad, one for one. -/
theorem toTensor_map_bijective (m n : ℕ) :
    Function.Bijective (toTensor.map (X := m) (Y := n)) := by
  refine ⟨fun f g h => ?_, fun f => ?_⟩
  · obtain ⟨α, l, hl, hm⟩ := f
    obtain ⟨β, l', hl', hm'⟩ := g
    obtain rfl : α = β := congrArg Hom.base h
    have h' := eq_of_heq (Hom.mk.inj h).2
    exact Ass.Hom.ext rfl (funext fun j => ofList_injective (hl j) (hl' j) (fun i => hm i j)
      (fun i => hm' i j) (congrFun h' j))
  · choose l hl hm h using fun j : Fin n => exists_ofList_eq (Hom.mul f j)
    exact ⟨⟨Hom.base f, l, hl, fun i j => hm j i⟩, Hom.ext' rfl fun j => heq_of_eq (h j)⟩

/-- The inverse of `toTensor`. -/
noncomputable def ofTensor : Tensor operad ⥤ Assoc where
  obj X := X.len
  map {X Y} f := (Equiv.ofBijective _ (toTensor_map_bijective X.len Y.len)).symm f
  map_id X := (Equiv.symm_apply_eq _).2 (toTensor.map_id X.len).symm
  map_comp {X Y Z} f g := (Equiv.symm_apply_eq _).2 <| by
    refine Eq.trans ?_ (toTensor.map_comp _ _).symm
    exact congrArg₂ Tensor.Hom.comp
      (Equiv.ofBijective_apply_symm_apply _ (toTensor_map_bijective X.len Y.len) f).symm
      (Equiv.ofBijective_apply_symm_apply _ (toTensor_map_bijective Y.len Z.len) g).symm

/-- The category of finite pointed sets and based maps with linearly ordered fibres is isomorphic
to the category of operators of the associative operad. -/
noncomputable def isoTensor : Cat.of Assoc ≅ Cat.of (Tensor operad) where
  hom := toTensor.toCatHom
  inv := ofTensor.toCatHom
  hom_inv_id := congrArg Functor.toCatHom (Functor.hext (F := toTensor ⋙ ofTensor) (G := 𝟭 _)
    (fun _ => rfl) fun m n f => heq_of_eq
      (Equiv.ofBijective_symm_apply_apply _ (toTensor_map_bijective m n) f))
  inv_hom_id := congrArg Functor.toCatHom (Functor.hext (F := ofTensor ⋙ toTensor) (G := 𝟭 _)
    (fun _ => rfl) fun X Y f => heq_of_eq
      (Equiv.ofBijective_apply_symm_apply _ (toTensor_map_bijective X.len Y.len) f))

/-- The simplicial set `assNerve` is the nerve of the category of operators of the associative
operad, the coloured operad with one colour whose operations are the linear orderings, and
`assProj` is its projection to the finite pointed sets. -/
theorem exists_iso_assNerve : ∃ e : SSet.assNerve.{u} ≅
      SSet.uliftFunctor.{u}.obj (nerve (Tensor operad)),
    e.hom ≫ SSet.uliftFunctor.{u}.map (nerveMap Tensor.forget) = SSet.assProj :=
  ⟨SSet.uliftFunctor.mapIso (nerveFunctor.mapIso isoTensor),
    (SSet.uliftFunctor.map_comp _ _).symm.trans rfl⟩

end Fibres

end LinearOrderings
