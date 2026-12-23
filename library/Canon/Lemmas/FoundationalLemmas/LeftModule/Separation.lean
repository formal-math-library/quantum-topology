import Canon.Lemmas.FoundationalLemmas.LeftModule.MarkedFamilies
import Mathlib.Data.Finset.Card

/-!
# Maps that are nearly left module objects

In the types with the disjoint union there are maps to `LC^⊗` that satisfy weakened forms of the
conditions on a left module object and are not left module objects:

* `FoundationalLemmas.LeftModuleFamilies.exists_over_section`: one over a section that is not an
  algebra, with all the inclusions of intervals that keep the last vertex going to coCartesian
  edges;
* `FoundationalLemmas.LeftModuleFamilies.exists_short_only`: one over an algebra with this
  condition only for the intervals inside `[1]`;
* `FoundationalLemmas.LeftModuleFamilies.exists_over_one_of_two`: a section with this condition
  that lies over one of two different algebras.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

namespace FoundationalLemmas.LeftModuleFamilies

/-- The object `[n]` of the opposite of `Δ¹`. -/
abbrev interval (n : ℕ) : (DeltaN.{1} 1)ᵒᵖ :=
  op (DeltaN.of fun _ => SimplexCategory.mk n)

/-- The morphism of the opposite of `Δ¹` of a map of intervals. -/
abbrev intervalMap {m n : ℕ} (α : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    interval n ⟶ interval m :=
  Quiver.Hom.op (fun _ => α)

/-- The vertices of an interval. -/
def vertices : SimplexCategory ⥤ Type where
  obj a := Fin (a.len + 1)
  map α := ↾fun v => α.toOrderHom v

/-- The finite sets of vertices of an interval. -/
def vertexSets : SimplexCategory ⥤ Type where
  obj a := Finset (Fin (a.len + 1))
  map α := ↾fun s => s.image α.toOrderHom
  map_id a := by
    refine ConcreteCategory.hom_ext _ _ fun (s : Finset (Fin (a.len + 1))) => ?_
    exact Finset.image_id
  map_comp {a b c} α β := by
    refine ConcreteCategory.hom_ext _ _ fun (s : Finset (Fin (a.len + 1))) => ?_
    exact (Finset.image_image (s := s) (g := β.toOrderHom) (f := α.toOrderHom)).symm

/-- A vertex after the cell `i`. -/
def IsAfter (a : SimplexCategory) (i : ℕ) (v : vertices.obj a) : Prop :=
  i < ((show Fin (a.len + 1) from v) : ℕ)

variable {a b : SimplexCategory} {α : a ⟶ b} {i j : ℕ}

/-- Along an inclusion of an interval that keeps the last vertex a cell comes from its translate. -/
theorem eq_add_of_goes (hα : IsInertMap α)
    (hl : α.toOrderHom (Fin.last _) = Fin.last _) (hi : i ≤ b.len) (hj : j ≤ a.len)
    (h : Goes α i j) : i = (α.toOrderHom 0 : ℕ) + j ∧ b.len = (α.toOrderHom 0 : ℕ) + a.len := by
  have hl' := hα (Fin.last _)
  rw [hl] at hl'
  have hlen : b.len = (α.toOrderHom 0 : ℕ) + a.len := hl'
  refine ⟨?_, hlen⟩
  have h₁ := (h ⟨j, Nat.lt_succ_of_le hj⟩).1 le_rfl
  rw [hα ⟨j, _⟩] at h₁
  simp only at h₁
  by_cases hj' : j = a.len
  · omega
  · have h₂ := (h ⟨j + 1, by omega⟩).2 (Nat.lt_succ_self j)
    rw [hα ⟨j + 1, _⟩] at h₂
    simp only at h₂
    omega

/-- An inclusion of an interval is injective. -/
theorem injective_of_isInertMap (hα : IsInertMap α) : Function.Injective α.toOrderHom := by
  intro v w hvw
  have h := (hα v).symm.trans ((congrArg Fin.val hvw).trans (hα w))
  exact Fin.ext (by omega)

/-! ### A section that is not an algebra -/

/-- Vertices allowed at a cell: the ones after it. -/
theorem isCellwise_tail : IsCellwise vertices IsAfter fun _ _ => True :=
  fun a _ α i j _ _ h => ⟨fun _ => trivial, fun (v : Fin (a.len + 1))
      (hv : i < (α.toOrderHom v : ℕ)) => by
    change j < (v : ℕ)
    by_contra hv'
    exact absurd ((h v).1 (not_lt.1 hv')) (not_le.2 hv)⟩

/-- **Lying over a section.**  A map to `LC^⊗` that sends the inclusions of intervals that keep
the last vertex to coCartesian edges and lies over a section that is not an algebra. -/
theorem exists_over_section :
    ∃ (A : NDelta.{1} 1 ⟶ pullback TypeFam.proj (NDelta.cut.{1} 1))
      (M : NDelta.{1} 1 ⟶ (selfTensored (TypeFam.deltaProj 1) : SSet.{1})),
      A ≫ TypeFam.deltaProj 1 = 𝟙 _ ∧ M ≫ selfTensored.toOperad _ = A ∧
        (∀ e, NDelta.IsLastVertexEdge e →
          IsCoCartesianEdge (selfTensored.toBase (TypeFam.deltaProj 1)) (M.app _ e)) ∧
        ¬ IsDeltaAlg (𝟙 (NDelta.{1} 1)) (TypeFam.deltaProj 1) A := by
  let hc := isCellwise_tail
  refine ⟨plainSection hc, markedSection hc, plainSection_snd hc, markedSection_toOperad hc,
    fun e he => ?_, fun hA => ?_⟩
  · obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    have hα : IsInertMap (f.unop 0) := he.1 0
    have hl : (f.unop 0).toOrderHom (Fin.last _) = Fin.last _ := he.2
    refine isCoCartesianEdge_of_bijective hc f he fun i j hi hj h =>
      bijective_pull hc _ hi hj h (injective_of_isInertMap hα)
        fun _ => ⟨trivial, ?_, ?_⟩
    all_goals obtain ⟨h₁, h₂⟩ := eq_add_of_goes hα hl hi hj h
    · intro (v : Fin ((shape x).len + 1)) (hv : i < (v : ℕ))
      have hv₂ : (v : ℕ) < (shape x).len + 1 := v.2
      have h₂' : (shape x).len = ((f.unop 0).toOrderHom 0 : ℕ) + (shape y).len := h₂
      have hw : (v : ℕ) - ((f.unop 0).toOrderHom 0 : ℕ) < (shape y).len + 1 := by omega
      refine ⟨(⟨_, hw⟩ : Fin ((shape y).len + 1)), Fin.ext ?_⟩
      have e := hα ⟨_, hw⟩
      refine e.trans ?_
      change ((f.unop 0).toOrderHom 0 : ℕ) + ((v : ℕ) - ((f.unop 0).toOrderHom 0 : ℕ)) = v
      omega
    · intro (v : Fin ((shape y).len + 1)) (hv : j < (v : ℕ))
      change i < ((f.unop 0).toOrderHom v : ℕ)
      have e : ((f.unop 0).toOrderHom v : ℕ) = ((f.unop 0).toOrderHom 0 : ℕ) + v := hα v
      omega
  · let f : interval 2 ⟶ interval 1 := intervalMap (SimplexCategory.δ (2 : Fin 3))
    have hf : DeltaN.IsInert f.unop := fun _ v => by fin_cases v <;> rfl
    let j : Fin ((DeltaN.cut 1).obj (interval 1)).card := ⟨0, by decide⟩
    obtain ⟨i, hi, -⟩ := DeltaN.existsUnique_cut_map_eq_some_of_isInert hf j
    have hi0 : (i : ℕ) = 0 := by
      have h : (i : ℕ) < ((SimplexCategory.δ (2 : Fin 3)).toOrderHom 1 : ℕ) :=
        (goes_of_cut_map f hi (1 : Fin 2)).2 Nat.zero_lt_one
      change (i : ℕ) < 1 at h
      omega
    let g : Member vertices IsAfter (fun _ _ => True) (shape (interval 2)) i :=
      ⟨∅, trivial, fun _ h => h.elim⟩
    let g' : Member vertices IsAfter (fun _ _ => True) (shape (interval 2)) i :=
      ⟨({2} : Set (Fin 3)), trivial, fun (v : Fin 3) (hv : v = 2) => by
        subst hv
        exact hi0.trans_lt (show 0 < ((2 : Fin 3) : ℕ) by decide)⟩
    have hgg : g = g' := eq_of_isCoCartesianEdge_plain hc f
      (hA.2 _ (isCoCartesianEdge_id _) hf) hi (Set.ext fun v => ⟨fun h => h.elim, fun h => by
        change (SimplexCategory.δ (2 : Fin 3)).toOrderHom v = 2 at h
        revert v
        change ∀ v : Fin 2, (SimplexCategory.δ (2 : Fin 3)).toOrderHom v = 2 → False
        decide⟩)
    exact (Set.ext_iff.1 (congrArg Subtype.val hgg) (2 : Fin 3)).2 rfl

/-! ### The intervals inside `[1]` are not enough -/

/-- Sets of at least three vertices at the marked cell. -/
theorem isCellwise_threes :
    IsCellwise vertexSets (fun _ _ s => 3 ≤ Finset.card s) fun n i => i = n :=
  fun a b α i j _ hj h => ⟨fun hi => by
    by_contra hj'
    have h₂ := (h (Fin.last _)).2 (lt_of_le_of_ne hj hj')
    have h₃ := (α.toOrderHom (Fin.last _)).2
    omega, fun s hs => le_trans hs Finset.card_image_le⟩

/-- **Short intervals only.**  A map to `LC^⊗` over an algebra that sends the inclusions of
intervals that keep the last vertex of `[0]` or `[1]` to coCartesian edges, and not all of
them. -/
theorem exists_short_only :
    ∃ (A : NDelta.{1} 1 ⟶ pullback TypeFam.proj (NDelta.cut.{1} 1))
      (M : NDelta.{1} 1 ⟶ (selfTensored (TypeFam.deltaProj 1) : SSet.{1})),
      IsDeltaAlg (𝟙 (NDelta.{1} 1)) (TypeFam.deltaProj 1) A ∧
        M ≫ selfTensored.toOperad _ = A ∧
        (∀ e, NDelta.IsLastVertexEdge e →
          ((ComposableArrows.left e).unop.shape 0).len ≤ 1 →
          IsCoCartesianEdge (selfTensored.toBase (TypeFam.deltaProj 1)) (M.app _ e)) ∧
        ¬ ∀ e, NDelta.IsLastVertexEdge e →
          IsCoCartesianEdge (selfTensored.toBase (TypeFam.deltaProj 1)) (M.app _ e) := by
  let hc := isCellwise_threes
  refine ⟨plainSection hc, markedSection hc, isDeltaAlg_plainSection hc ?_,
    markedSection_toOperad hc, fun e he hlen => ?_, fun hM => ?_⟩
  · intro x y f hf i j hi hj h
    exact bijective_pull hc _ hi.le hj.le h (Finset.image_injective (injective_of_isInertMap hf))
      fun hq => absurd hq hj.ne
  · obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    change (shape x).len ≤ 1 at hlen
    refine isCoCartesianEdge_of_bijective hc f he fun i j hi hj h =>
      bijective_pull hc _ hi hj h (Finset.image_injective (injective_of_isInertMap (he.1 0)))
        fun hq => ⟨?_, fun s hs => ?_, fun s hs => ?_⟩
    · obtain ⟨h₁, h₂⟩ := eq_add_of_goes (he.1 0) he.2 hi hj h
      change j = (shape y).len at hq
      have h₂' : (shape x).len = ((f.unop 0).toOrderHom 0 : ℕ) + (shape y).len := h₂
      have h₁' : i = ((f.unop 0).toOrderHom 0 : ℕ) + j := h₁
      omega
    · have := (Finset.card_le_univ s).trans_eq (Fintype.card_fin _)
      omega
    · have := (Finset.card_image_of_injective s (injective_of_isInertMap (he.1 0))).symm
      exact le_trans hs this.le
  · let f : interval 2 ⟶ interval 0 :=
      intervalMap (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk 2) 2)
    have hl : NDelta.IsLastVertexEdge (ComposableArrows.mk₁ f : (NDelta.{1} 1) _⦋1⦌) :=
      ⟨fun _ v => by fin_cases v; rfl, rfl⟩
    let j : Fin (markedCut.obj (interval 0)).card := ⟨0, by decide⟩
    obtain ⟨i, hi, -⟩ := DeltaN.existsUnique_cut_map_eq_some_of_isInert
      (isInert_addMarked f (hl.1 0) hl.2) j
    have hi2 : (i : ℕ) = 2 := le_antisymm (markedCell_le i)
      ((goes_of_markedCut_map f hi (0 : Fin 1)).1 le_rfl)
    let g : Member vertexSets (fun _ _ s => 3 ≤ Finset.card s) (fun n i => i = n)
        (shape (interval 2)) i :=
      ⟨∅, hi2, fun _ h => h.elim⟩
    let g' : Member vertexSets (fun _ _ s => 3 ≤ Finset.card s) (fun n i => i = n)
        (shape (interval 2)) i :=
      ⟨{s | s = (Finset.univ : Finset (Fin 3))}, hi2, fun s (hs : s = Finset.univ) => by
        subst hs
        exact le_of_eq (Finset.card_univ.trans (Fintype.card_fin 3)).symm⟩
    have hgg : g = g' := eq_of_isCoCartesianEdge hc f (hM _ hl) hi
      (Set.ext fun s => ⟨fun h => h.elim, fun h => by
        let α := (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk 2) 2).toOrderHom
        let s' : Finset (Fin 1) := s
        have hcard : (Finset.image (β := Fin 3) α s').card = 3 :=
          (congrArg Finset.card (h : Finset.image (β := Fin 3) α s' = Finset.univ)).trans
            (Finset.card_univ.trans (Fintype.card_fin 3))
        have h₁ : (Finset.image (β := Fin 3) α s').card ≤ s'.card := Finset.card_image_le
        have h₂ : s'.card ≤ 1 := (Finset.card_le_univ s').trans_eq (Fintype.card_fin 1)
        omega⟩)
    exact (Set.ext_iff.1 (congrArg Subtype.val hgg) (Finset.univ : Finset (Fin 3))).2 rfl

/-! ### A section does not choose the algebra -/

/-- No vertex allowed, every cell occupied. -/
theorem isCellwise_point : IsCellwise vertices (fun _ _ _ => False) fun _ _ => True :=
  fun _ _ _ _ _ _ _ _ => ⟨fun _ => trivial, fun _ h => h⟩

/-- No vertex allowed, no cell occupied. -/
theorem isCellwise_empty : IsCellwise vertices (fun _ _ _ => False) fun _ _ => False :=
  fun _ _ _ _ _ _ _ _ => ⟨fun h => h, fun _ h => h⟩

/-- **Two algebras.**  A section of `LC^⊗` that sends the inclusions of intervals that keep the
last vertex to coCartesian edges and lies over one of two different algebras, so not over the
other. -/
theorem exists_over_one_of_two :
    ∃ (A A' : NDelta.{1} 1 ⟶ pullback TypeFam.proj (NDelta.cut.{1} 1))
      (M : NDelta.{1} 1 ⟶ (selfTensored (TypeFam.deltaProj 1) : SSet.{1})),
      IsDeltaAlg (𝟙 (NDelta.{1} 1)) (TypeFam.deltaProj 1) A ∧
        IsDeltaAlg (𝟙 (NDelta.{1} 1)) (TypeFam.deltaProj 1) A' ∧
        M ≫ selfTensored.toOperad _ = A ∧ M ≫ selfTensored.toBase _ = 𝟙 _ ∧
        (∀ e, NDelta.IsLastVertexEdge e →
          IsCoCartesianEdge (selfTensored.toBase (TypeFam.deltaProj 1)) (M.app _ e)) ∧
        A ≠ A' := by
  let hp := isCellwise_point
  let he := isCellwise_empty
  refine ⟨plainSection hp, plainSection he, markedSection hp, ?_, ?_,
    markedSection_toOperad hp, markedSection_toBase hp, fun e h => ?_, fun h => ?_⟩
  · exact isDeltaAlg_plainSection hp fun f hf i j hi hj h =>
      bijective_pull hp _ hi.le hj.le h (injective_of_isInertMap hf)
        fun _ => ⟨trivial, fun _ h => h.elim, fun _ h => h.elim⟩
  · exact isDeltaAlg_plainSection he fun f hf i j hi hj h =>
      bijective_pull he _ hi.le hj.le h (injective_of_isInertMap hf) fun h => h.elim
  · obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    exact isCoCartesianEdge_of_bijective hp f h fun i j hi hj hij =>
      bijective_pull hp _ hi hj hij (injective_of_isInertMap (h.1 0))
        fun _ => ⟨trivial, fun _ h => h.elim, fun _ h => h.elim⟩
  · have e := congrArg (fun A => (A ≫ TypeFam.deltaFst 1).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (interval 1))) h
    simp only [plainSection_fst] at e
    have e' : plainObj vertices (fun _ _ _ => False) (fun _ _ => True) (interval 1) =
        plainObj vertices (fun _ _ _ => False) (fun _ _ => False) (interval 1) :=
      congrArg (fun c : ComposableArrows TypeFam 0 => c.obj 0) e
    have e'' : Nonempty (plainObj vertices (fun _ _ _ => False) (fun _ _ => False)
        (interval 1)).total := e' ▸ ⟨⟨⟨0, by decide⟩, ⟨∅, trivial, fun _ h => h.elim⟩⟩⟩
    obtain ⟨⟨_, g⟩⟩ := e''
    exact g.2.1

end FoundationalLemmas.LeftModuleFamilies
