import Canon.AlgebraicTopology.Quasicategory.Operad.Algebra
import Canon.Lemmas.SSet.NerveCocartesianEdge
import Canon.Lemmas.SSet.NerveCocartesianLift

/-!
# The operators of the endomorphism operad of the truth values

The category of operators of the endomorphism operad of `Bool` has an object over each `[n]`; a
morphism to `[p]` over `φ : [p] → [n]` is a map `Bool ^ n → Bool ^ p` whose entry `j` depends
only on the entries in the segment from `φ j` to `φ (j + 1)`. Conjunction makes `Bool` an
algebra, a functor that splits the projection and sends inert maps to coCartesian morphisms, but
not the inner face `[1] → [2]`, as conjunction `Bool × Bool → Bool` is no bijection.

## Main definitions and results

* `FoundationalLemmas.PlanarModules.BoolOperators`, `boolOperatorsπ`, `conjunction`.
* `FoundationalLemmas.PlanarModules.isCocartesianEdge_conjunction_of_isInert`.
* `FoundationalLemmas.PlanarModules.not_isCocartesianEdge_conjunction_innerFace`.
-/

open CategoryTheory Simplicial Opposite SimplexCategory

noncomputable section

namespace FoundationalLemmas.PlanarModules

/-- The entry `i` of `[n]` lies in the segment of `j` under `φ`. -/
def InSegment {n p : ℕ} (φ : Fin (p + 1) →o Fin (n + 1)) (j : Fin p) (i : Fin n) : Prop :=
  (φ j.castSucc : ℕ) ≤ i ∧ (i : ℕ) < φ j.succ

/-- The segments of a composite are the unions of segments. -/
theorem inSegment_comp_iff {n p q : ℕ} (φ : Fin (p + 1) →o Fin (n + 1))
    (ψ : Fin (q + 1) →o Fin (p + 1)) (j : Fin q) (i : Fin n) :
    InSegment (φ.comp ψ) j i ↔ ∃ j', InSegment ψ j j' ∧ InSegment φ j' i := by
  constructor
  · rintro ⟨h₁, h₂⟩
    let s := Finset.univ.filter fun k : Fin (p + 1) => (φ k : ℕ) ≤ i
    have hs : ψ j.castSucc ∈ s := by simpa [s] using h₁
    let k := s.max' ⟨_, hs⟩
    have hk : (φ k : ℕ) ≤ i := (Finset.mem_filter.1 (s.max'_mem ⟨_, hs⟩)).2
    have hk' : k < ψ j.succ := by
      by_contra h
      have h' : (φ (ψ j.succ) : ℕ) ≤ φ k := φ.monotone (not_lt.1 h)
      change (i : ℕ) < φ (ψ j.succ) at h₂
      omega
    have hkp : (k : ℕ) < p := lt_of_lt_of_le hk' (Nat.lt_succ_iff.1 (ψ j.succ).isLt)
    refine ⟨⟨k, hkp⟩, ⟨Fin.le_def.1 (s.le_max' _ hs), hk'⟩, hk, not_le.1 fun h => ?_⟩
    have h' : (⟨k + 1, by omega⟩ : Fin (p + 1)) ≤ k :=
      s.le_max' _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    exact absurd (Fin.le_def.1 h') (by simp)
  · rintro ⟨j', ⟨h₁, h₂⟩, h₃, h₄⟩
    have h₅ : (φ (ψ j.castSucc) : ℕ) ≤ φ j'.castSucc := φ.monotone h₁
    have h₆ : (φ j'.succ : ℕ) ≤ φ (ψ j.succ) := φ.monotone h₂
    exact ⟨h₅.trans h₃, h₄.trans_le h₆⟩

/-- A map of tuples whose entries depend only on their segments. -/
def IsSegmentwise {n p : ℕ} (φ : Fin (p + 1) →o Fin (n + 1))
    (g : (Fin n → Bool) → Fin p → Bool) : Prop :=
  ∀ j x x', (∀ i, InSegment φ j i → x i = x' i) → g x j = g x' j

/-- The category of operators of the endomorphism operad of `Bool`: one object over each `[n]`. -/
structure BoolOperators where
  /-- The object of `Δᵒᵖ` under it. -/
  base : SimplexCategoryᵒᵖ

instance : Category.{0} BoolOperators where
  Hom A B := { f : (A.base ⟶ B.base) ×
      ((Fin A.base.unop.len → Bool) → Fin B.base.unop.len → Bool) //
    IsSegmentwise f.1.unop.toOrderHom f.2 }
  id A := ⟨(𝟙 _, id), fun j _ _ h => h j ⟨le_rfl, Nat.lt_succ_self _⟩⟩
  comp f g := ⟨(f.1.1 ≫ g.1.1, g.1.2 ∘ f.1.2), fun j _ _ h => g.2 j _ _ fun j' hj' =>
    f.2 j' _ _ fun i hi => h i ((inSegment_comp_iff _ _ j i).2 ⟨j', hj', hi⟩)⟩

/-- The projection to `Δᵒᵖ`. -/
def boolOperatorsπ : BoolOperators ⥤ SimplexCategoryᵒᵖ where
  obj A := A.base
  map f := f.1.1

/-- Conjunction over the segments. -/
def conj {n p : ℕ} (φ : Fin (p + 1) →o Fin (n + 1)) (x : Fin n → Bool) (j : Fin p) : Bool :=
  open scoped Classical in decide (∀ i, InSegment φ j i → x i = true)

/-- The algebra `Bool` under conjunction, a section of the projection. -/
def conjunction : SimplexCategoryᵒᵖ ⥤ BoolOperators where
  obj b := ⟨b⟩
  map f := ⟨(f, conj f.unop.toOrderHom), fun j x x' h => decide_eq_decide.2
    (forall₂_congr fun i hi => by rw [h i hi])⟩
  map_id b := Subtype.ext (Prod.ext rfl (funext fun x => funext fun j => by
    have hj : ∀ i, InSegment (𝟙 b : b ⟶ b).unop.toOrderHom j i ↔ i = j := fun i => by
      change ((j : ℕ) ≤ i ∧ (i : ℕ) < j + 1) ↔ i = j
      rw [Fin.ext_iff]
      omega
    simp only [conj, hj, forall_eq]
    exact Bool.decide_eq_true))
  map_comp f g := Subtype.ext (Prod.ext rfl (funext fun x => funext fun j => decide_eq_decide.2 (by
    change (∀ i, InSegment (f.unop.toOrderHom.comp g.unop.toOrderHom) j i → x i = true) ↔
      ∀ j', InSegment g.unop.toOrderHom j j' → conj f.unop.toOrderHom x j' = true
    simp only [inSegment_comp_iff, conj, decide_eq_true_eq]
    exact ⟨fun h j' hj' i hi => h i ⟨j', hj', hi⟩,
      fun h i ⟨j', hj', hi⟩ => h j' hj' i hi⟩)))

/-- Conjunction splits the projection. -/
theorem conjunction_comp_π : conjunction ⋙ boolOperatorsπ = 𝟭 _ :=
  rfl

/-- Conjunction sends inert maps to coCartesian morphisms: they select entries. -/
theorem isCocartesianEdge_conjunction_of_isInert {a b : SimplexCategoryᵒᵖ} (f : a ⟶ b)
    (hf : SimplexCategory.IsInert f.unop) :
    SSet.IsCocartesianEdge (SSet.uliftFunctor.{0}.map (nerveMap boolOperatorsπ))
      (ULift.up (ComposableArrows.mk₁ (conjunction.map f))) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  obtain ⟨c, hc, hc'⟩ := hf
  change c + b.len ≤ a.len at hc
  let φ := f.unop.toOrderHom
  have hφ : ∀ l, (φ l : ℕ) = l + c := fun l => by
    change ((f.unop.toOrderHom l : Fin _) : ℕ) = _
    rw [hc']
    rfl
  have hseg : ∀ (j : Fin b.len) (i : Fin a.len), InSegment φ j i ↔ (i : ℕ) = j + c := fun j i => by
    simp only [InSegment, hφ, Fin.val_castSucc, Fin.val_succ]
    omega
  have hconj : ∀ (x : Fin a.len → Bool) (j : Fin b.len),
      conj φ x j = x ⟨j + c, by have := j.isLt; omega⟩ := fun x j => by
    have h : (∀ i : Fin a.len, (i : ℕ) = j + c → x i = true) ↔
        x ⟨j + c, by have := j.isLt; omega⟩ = true :=
      ⟨fun h => h _ rfl, fun h i hi => (congrArg x (Fin.ext hi)).trans h⟩
    simp only [conj, hseg, h]
    exact Bool.decide_eq_true
  let extend : (Fin b.len → Bool) → Fin a.len → Bool := fun y i =>
    if h : c ≤ (i : ℕ) ∧ (i : ℕ) < c + b.len then y ⟨i - c, by omega⟩ else true
  have hextend : ∀ y, conj φ (extend y) = y := fun y => funext fun j => by
    rw [hconj]
    refine (dif_pos ⟨Nat.le_add_left _ _, by
      have : (j : ℕ) < b.len := j.isLt
      simp; omega⟩).trans ?_
    exact congrArg y (Fin.ext (by simp))
  refine SSet.isCocartesianEdge_uliftFunctor_nerveMap _ _ fun Z g w hw => ?_
  have hg : g.1.1.unop.toOrderHom = φ.comp w.unop.toOrderHom := by
    rw [show g.1.1 = f ≫ w from hw.symm]
    rfl
  refine ⟨⟨(w, g.1.2 ∘ extend), fun j y y' h => g.2 j _ _ fun i hi => ?_⟩,
    ⟨rfl, Subtype.ext (Prod.ext hw (funext fun x => funext fun j => g.2 j _ _ fun i hi => ?_))⟩,
    fun k hk => Subtype.ext (Prod.ext hk.1 (funext fun y => ?_))⟩
  · rw [hg] at hi
    replace hi := (inSegment_comp_iff φ w.unop.toOrderHom j i).1 hi
    obtain ⟨j', hj', hj''⟩ := hi
    replace hj'' := (hseg j' i).1 hj''
    have := j'.isLt
    simp only [extend]
    rw [dif_pos (by omega), dif_pos (by omega)]
    have e : (⟨(i : ℕ) - c, by omega⟩ : Fin b.len) = j' := Fin.ext (by simp; omega)
    rw [e]
    exact h j' hj'
  · rw [hg] at hi
    replace hi := (inSegment_comp_iff φ w.unop.toOrderHom j i).1 hi
    obtain ⟨j', -, hj''⟩ := hi
    replace hj'' := (hseg j' i).1 hj''
    have := j'.isLt
    change extend (conj φ x) i = x i
    simp only [extend]
    rw [dif_pos (by omega)]
    refine (hconj x ⟨(i : ℕ) - c, by omega⟩).trans ?_
    exact congrArg x (Fin.ext (by simp; omega))
  · have := congrFun (congrArg (fun m => m.1.2) hk.2) (extend y)
    change k.1.2 (conj φ (extend y)) = g.1.2 (extend y) at this
    exact (congrArg k.1.2 (hextend y)).symm.trans this

/-- Conjunction does not send the inner face `[1] → [2]` to a coCartesian morphism: the first
entry of a pair is no function of its conjunction. -/
theorem not_isCocartesianEdge_conjunction_innerFace :
    ¬ SSet.IsCocartesianEdge (SSet.uliftFunctor.{0}.map (nerveMap boolOperatorsπ))
      (ULift.up (ComposableArrows.mk₁
        (conjunction.map (SimplexCategory.δ (n := 1) 1).op))) := by
  intro hc
  let g : conjunction.obj (op ⦋2⦌) ⟶ conjunction.obj (op ⦋1⦌) :=
    ⟨((SimplexCategory.δ (n := 1) 1).op, fun x _ => x (0 : Fin 2)), fun j _ _ h =>
      h (0 : Fin 2) (by
        obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        change (0 : ℕ) ≤ 0 ∧ (0 : ℕ) < 2
        omega)⟩
  obtain ⟨k, hk, -⟩ := SSet.exists_lift_of_isCocartesianEdge_uliftFunctor_nerveMap _ _ hc g
    (𝟙 _) (Category.comp_id _)
  have h : ∀ x : Fin 2 → Bool,
      k.1.2 (conj (SimplexCategory.δ (n := 1) 1).toOrderHom x) (0 : Fin 1) = x 0 := fun x =>
    congrFun (congrFun (congrArg (fun m => m.1.2) hk) x) (0 : Fin 1)
  have hconj : conj (SimplexCategory.δ (n := 1) 1).toOrderHom (fun _ : Fin 2 => false) =
      conj (SimplexCategory.δ (n := 1) 1).toOrderHom (fun i : Fin 2 => decide (i = 0)) := by
    funext j
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    simp only [conj]
    exact decide_eq_decide.2 ⟨fun h' => absurd (h' 0 ⟨le_rfl, by decide⟩) (by decide),
      fun h' => absurd (h' 1 ⟨by decide, by decide⟩) (by decide)⟩
  have := (h fun _ => false).symm.trans ((congrArg (fun y => k.1.2 y (0 : Fin 1)) hconj).trans
    (h fun i => decide (i = 0)))
  exact absurd this (by decide)

end FoundationalLemmas.PlanarModules
