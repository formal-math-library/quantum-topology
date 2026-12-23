import Canon.Lemmas.InfinityCat.Operators.Homotopy

/-!
# Insertion of operations without inputs

In a category of operators let an object `a` consist of a part `b` and one more object `x`.  The
arrows into `a` are then pairs.  So an operation into `b` without inputs gives an arrow `x ⟶ a`, its
*insertion*, which is natural up to the action on `x`.

## Main definitions and results

* `InfinityCat.Operators.IsSplit P r l`
* `InfinityCat.Operators.isSplit_of_tuples`
* `InfinityCat.Operators.IsSplit.insertion_comp`
-/

universe w v u

open CategoryTheory

namespace InfinityCat.Operators

variable {E : Type u} [Category.{v} E] {P : E ⥤ FinPtd.{w}}

variable (P) in
/-- The object `a` consists of `b` and `x`: arrows into it are determined by their components, and
operations into `b` without inputs can be inserted. -/
structure IsSplit {a b x : E} (r : a ⟶ b) (l : a ⟶ x) : Prop where
  hom_ext {c : E} {h h' : c ⟶ a} : h ≫ r = h' ≫ r → h ≫ l = h' ≫ l → h = h'
  exists_insertion {o : E} (ho : P.obj o = FinPtd.of 0) (u : x ⟶ o) (w : o ⟶ b) :
    ∃ e : x ⟶ a, e ≫ l = 𝟙 x ∧ e ≫ r = u ≫ w

variable (hP : IsOperatorCategory P)
include hP

/-- There is at most one arrow to an object over `{*}`. -/
theorem hom_ext_of_empty {b o : E} (ho : P.obj o = FinPtd.of 0) (u u' : b ⟶ o) : u = u' :=
  IsOperatorTuple.hom_ext (P := P) (x := fun i : Fin 0 => i.elim0) (π := fun i => i.elim0)
    (fun i => i.elim0) hP ho fun i => i.elim0

/-- **Insertions are natural** up to the action on the last object. -/
theorem IsSplit.insertion_comp {a b x a' b' o : E} {r : a ⟶ b} {r' : a' ⟶ b'} {l' : a' ⟶ x}
    (h : IsSplit P r' l') (ho : P.obj o = FinPtd.of 0) {u : x ⟶ o} {w : o ⟶ b} {ρ : b ⟶ b'}
    {g : a ⟶ a'} (hg : g ≫ r' = r ≫ ρ) {e : x ⟶ a} (he : e ≫ r = u ≫ w) {e' : x ⟶ a'}
    (hl : e' ≫ l' = 𝟙 x) (hr : e' ≫ r' = u ≫ w ≫ ρ) : e ≫ g = (e ≫ g ≫ l') ≫ e' := by
  refine h.hom_ext ?_ ?_
  · rw [Category.assoc, hg, reassoc_of% he, Category.assoc, hr, ← Category.assoc _ u,
      hom_ext_of_empty hP ho ((e ≫ g ≫ l') ≫ u) u]
  · simp only [Category.assoc, hl, Category.comp_id]

/-- An object with one member more than another consists of this and the last member. -/
theorem isSplit_of_tuples {n : ℕ} {a b : E} {x : Fin (n + 1) → E} {π : ∀ i, a ⟶ x i}
    (hπ : IsOperatorTuple P π) (ha : P.obj a = FinPtd.of (n + 1))
    {π' : ∀ i, b ⟶ x (Fin.castSucc i)} (hπ' : IsOperatorTuple P π') (hb : P.obj b = FinPtd.of n)
    (r : a ⟶ b) (hr : ∀ i, r ≫ π' i = π i.castSucc) :
    IsSplit P r (π (Fin.last n)) where
  hom_ext {c h h'} e₁ e₂ := hπ.hom_ext hP ha fun i => by
    induction i using Fin.lastCases with
    | last => exact e₂
    | cast i => rw [← hr, reassoc_of% e₁]
  exists_insertion {o} ho u w := by
    have hx := hπ.obj_member (Fin.last n)
    let g : FinPtd.of.{w} 1 ⟶ FinPtd.of (n + 1) := fun _ => some (Fin.last n)
    obtain ⟨e, ⟨-, he⟩, -⟩ := hP.existsUnique_components π ha hπ (x (Fin.last n))
      (eqToHom hx ≫ g) (Fin.lastCases (𝟙 _) fun i => u ≫ w ≫ π' i) fun i => by
        induction i using Fin.lastCases with
        | last =>
          rw [Fin.lastCases_last]
          have hg : g ≫ FinPtd.rho.{w} (n + 1) (Fin.last n) = 𝟙 _ := funext fun i => by
            obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
            exact if_pos rfl
          exact IsHomLift.of_fac' P _ _ rfl hx (by
            simp only [Category.assoc, reassoc_of% hg]
            simp)
        | cast i =>
          rw [Fin.lastCases_castSucc]
          have comp {A B C : FinPtd.{w}} (f : A ⟶ B) (g : B ⟶ C) (k) : (f ≫ g) k = (f k).bind g :=
            rfl
          have hg : g ≫ FinPtd.rho.{w} (n + 1) i.castSucc = fun _ => none := funext fun _ =>
            if_neg (Fin.castSucc_lt_last i).ne'
          have : IsEmpty (Fin (P.obj o).card) := by
            rw [ho]
            exact Fin.isEmpty'
          have hg' : (eqToHom hx ≫ g) ≫ FinPtd.rho.{w} (n + 1) i.castSucc = fun _ => none := by
            rw [Category.assoc, hg]
            funext k
            rw [comp]
            exact Option.bind_fun_none _
          refine IsHomLift.of_fac' P _ _ rfl (hπ'.obj_member i) ?_
          rw [hg']
          refine funext fun k => Eq.trans (b := none) ?_ ?_
          · rw [P.map_comp, comp]
            rcases P.map u k with _ | y
            · rfl
            · exact isEmptyElim y
          · rw [comp]
            exact (Option.bind_fun_none _).symm
    refine ⟨e, (he _).trans Fin.lastCases_last, ?_⟩
    refine hπ'.hom_ext hP hb fun i => ?_
    rw [Category.assoc, hr, he, Fin.lastCases_castSucc, Category.assoc]

end InfinityCat.Operators
