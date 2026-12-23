import Canon.Lemmas.InfinityCat.DeltaCut
import Canon.InfinityCat.DeltaMonoidal
import Mathlib.CategoryTheory.Pi.Basic

/-!
# Selecting entries of a multi-index

For a map `ρ` from `Fin q` to `Option (Fin p)` the functor `HigherCat.selectIndex ρ` makes a
multi-index of length `q` out of one of length `p`: its entry `i` is the entry `ρ i`, and `⦋1⦌`
where `ρ i` is `none`.  Taking some of the entries and inserting entries `⦋1⦌` are of this form.

The number of cells of a multi-index, and the numbering of the cells, do not see a last entry
`⦋1⦌`: this is `HigherCat.op_comp_cut_succ`.

## Main definitions and results

* `HigherCat.selectIndex ρ`, `HigherCat.selectIndex_comp`.
* `HigherCat.op_comp_cut_succ`: the cut functor of a multi-index with last entry `⦋1⦌` is the
  cut functor of the multi-index without it.
-/

open CategoryTheory Simplicial Opposite

namespace HigherCat

open InfinityCat

variable {A : Type} [SmallCategory A] {p q r : ℕ}

/-- The multi-index of length `q` with entry `ρ i` of a given one at `i`, and `⦋1⦌` where `ρ i`
is `none`, as a functor of the multi-index of length `p`. -/
def selectIndex (ρ : Fin q → Option (Fin p)) :
    (Fin p → SimplexCategory) ⥤ (Fin q → SimplexCategory) :=
  Functor.pi' fun i =>
    (ρ i).elim ((Functor.const _).obj ⦋1⦌) (Pi.eval fun _ : Fin p => SimplexCategory)

/-- The entries of `selectIndex ρ`. -/
theorem selectIndex_comp_eval (ρ : Fin q → Option (Fin p)) (i : Fin q) :
    selectIndex ρ ⋙ Pi.eval (fun _ : Fin q => SimplexCategory) i =
      (ρ i).elim ((Functor.const _).obj ⦋1⦌) (Pi.eval fun _ : Fin p => SimplexCategory) :=
  Functor.pi'_eval _ i

/-- Selecting twice is selecting along the composite. -/
theorem selectIndex_comp (ρ : Fin q → Option (Fin p)) (σ : Fin r → Option (Fin q)) :
    selectIndex ρ ⋙ selectIndex σ = selectIndex fun i => (σ i).bind ρ := by
  refine Functor.pi_ext _ _ fun i => ?_
  rw [Functor.assoc, selectIndex_comp_eval, selectIndex_comp_eval]
  cases σ i with
  | none => rfl
  | some j => exact selectIndex_comp_eval ρ j

/-- The multi-index without its last entry. -/
def dropLastIndex (p : ℕ) : (Fin (p + 1) → SimplexCategory) ⥤ (Fin p → SimplexCategory) :=
  selectIndex fun i => some i.castSucc

/-- An identity of objects of the simplex category keeps the values. -/
theorem val_eqToHom_toOrderHom {a b : SimplexCategory} (h : a = b) (x : Fin (a.len + 1)) :
    ((eqToHom h).toOrderHom x : ℕ) = (x : ℕ) := by
  subst h
  rfl

/-- A morphism of multi-indices into whose last entry nothing happens: a functor whose last
entry is constant at `⦋1⦌` keeps the values there. -/
theorem val_map_last (Q : A ⥤ (Fin (p + 1) → SimplexCategory))
    (hQ : Q ⋙ Pi.eval _ (Fin.last p) = (Functor.const A).obj ⦋1⦌) {a b : A} (g : a ⟶ b)
    (x : Fin ((Q.obj a (Fin.last p)).len + 1)) :
    ((Q.map g (Fin.last p)).toOrderHom x : ℕ) = (x : ℕ) := by
  have h' : ∀ {u v : SimplexCategory} (e₁ : u = ⦋1⦌) (e₂ : ⦋1⦌ = v) (y : Fin (u.len + 1)),
      (((eqToHom e₁ ≫ 𝟙 _ ≫ eqToHom e₂) : u ⟶ v).toOrderHom y : ℕ) = (y : ℕ) := by
    intro u v e₁ e₂ y
    rw [Category.id_comp, eqToHom_trans]
    exact val_eqToHom_toOrderHom _ y
  exact (congrArg (fun t : Q.obj a (Fin.last p) ⟶ Q.obj b (Fin.last p) =>
    (t.toOrderHom x : ℕ)) (Functor.congr_hom hQ g)).trans (h' _ _ x)

/-- A morphism of pointed finite sets that is an identity of objects keeps the numbers. -/
theorem finPtd_eqToHom_apply {a b : FinPtd.{0}} (h : a = b) (i : Fin a.card) :
    (eqToHom h : a ⟶ b) i = some (Fin.cast (congrArg FinPtd.card h) i) := by
  subst h
  rfl

/-- The number of cells does not see a last entry of length one. -/
theorem numCells_dropLast {I : Fin (p + 1) → SimplexCategory} (h : (I (Fin.last p)).len = 1) :
    DeltaN.numCells I = DeltaN.numCells ((dropLastIndex p).obj I) := by
  simp only [DeltaN.numCells]
  rw [Fin.prod_univ_castSucc, h, mul_one]
  rfl

/-- The number of a cell does not see a last coordinate of length one. -/
theorem cellEquiv_val_dropLast {I : Fin (p + 1) → SimplexCategory}
    (h : (I (Fin.last p)).len = 1) (c : DeltaN.Cell I) :
    (DeltaN.cellEquiv I c : ℕ) =
      DeltaN.cellEquiv ((dropLastIndex p).obj I) fun i => c i.castSucc := by
  refine (DeltaN.cellEquiv_val I c).trans (Eq.trans ?_
    (DeltaN.cellEquiv_val ((dropLastIndex p).obj I) fun i => c i.castSucc).symm)
  rw [Fin.sum_univ_succ]
  have h0 : ((c (Fin.rev 0) : Fin _) : ℕ) = 0 := by
    have := (c (Fin.last p)).isLt
    rw [Fin.rev_zero]
    omega
  rw [h0, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hr : Fin.rev i.succ = (Fin.rev i).castSucc := Fin.rev_succ i
  congr 1
  · exact congrArg (fun j => ((c j : Fin _) : ℕ)) hr
  · refine (Fin.prod_univ_succ (n := (i : ℕ)) _).trans ?_
    have h1 : (I (Fin.rev (Fin.castLE i.succ.is_lt.le (0 : Fin ((i : ℕ) + 1))))).len = 1 :=
      (congrArg (fun j => (I j).len) (by simp [Fin.rev_zero])).trans h
    rw [h1, one_mul]
    refine Finset.prod_congr rfl fun j _ => congrArg (fun j => (I j).len) ?_
    ext
    simp only [Fin.val_rev, Fin.val_castLE, Fin.val_succ, Fin.val_castSucc]
    omega

/-- The cut functor of a multi-index whose last entry is `⦋1⦌` is the cut functor of the
multi-index without that entry. -/
theorem op_comp_cut_succ (Q : A ⥤ (Fin (p + 1) → SimplexCategory))
    (hQ : Q ⋙ Pi.eval _ (Fin.last p) = (Functor.const A).obj ⦋1⦌) :
    (Q ⋙ DeltaN.lift.{0} (p + 1)).op ⋙ DeltaN.cut.{0} (p + 1) =
      (Q ⋙ dropLastIndex p ⋙ DeltaN.lift.{0} p).op ⋙ DeltaN.cut.{0} p := by
  have hl : ∀ a, (Q.obj a (Fin.last p)).len = 1 :=
    fun a => congrArg SimplexCategory.len (Functor.congr_obj hQ a)
  refine CategoryTheory.Functor.ext
    (fun a => congrArg ULift.up (numCells_dropLast (hl a.unop))) fun a b f => ?_
  funext i
  obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv (Q.obj a.unop)).surjective i
  let X : DeltaN.{0} (p + 1) := DeltaN.of (Q.obj b.unop)
  let Y : DeltaN.{0} (p + 1) := DeltaN.of (Q.obj a.unop)
  let φ : X ⟶ Y := Q.map f.unop
  let ψ : DeltaN.of.{0} ((dropLastIndex p).obj (Q.obj b.unop)) ⟶
      DeltaN.of ((dropLastIndex p).obj (Q.obj a.unop)) := (dropLastIndex p).map (Q.map f.unop)
  change (DeltaN.cut (p + 1)).map φ.op (DeltaN.cellEquiv Y.shape c) = _
  have hcast : ∀ e, (eqToHom e :
      (DeltaN.cut (p + 1)).obj (op Y) ⟶
        (DeltaN.cut.{0} p).obj (op (DeltaN.of ((dropLastIndex p).obj (Q.obj a.unop)))))
      (DeltaN.cellEquiv Y.shape c) =
      some (DeltaN.cellEquiv _ fun i : Fin p => c i.castSucc) := fun e =>
    (finPtd_eqToHom_apply e _).trans
      (congrArg some (Fin.ext (cellEquiv_val_dropLast (hl a.unop) c)))
  change _ = ((eqToHom _ : (DeltaN.cut (p + 1)).obj (op Y) ⟶
    (DeltaN.cut.{0} p).obj (op (DeltaN.of ((dropLastIndex p).obj (Q.obj a.unop)))))
      (DeltaN.cellEquiv Y.shape c)).bind
    fun j => ((DeltaN.cut p).map ψ.op j).bind _
  refine Eq.trans ?_ (congrArg (fun o => Option.bind o _) (hcast _)).symm
  change _ = ((DeltaN.cut p).map ψ.op
    (DeltaN.cellEquiv ((dropLastIndex p).obj (Q.obj a.unop)) fun i => c i.castSucc)).bind _
  cases hc : (DeltaN.cut (p + 1)).map φ.op (DeltaN.cellEquiv Y.shape c) with
  | none =>
    have hn : (DeltaN.cut p).map ψ.op
        (DeltaN.cellEquiv ((dropLastIndex p).obj (Q.obj a.unop)) fun i => c i.castSucc) =
          none := by
      refine (DeltaN.cut_map_eq_none_iff ψ _).2 fun d hd => ?_
      let d' : DeltaN.Cell X.shape :=
        Fin.lastCases (motive := fun k => Fin (Q.obj b.unop k).len)
          ⟨0, (hl b.unop).symm ▸ Nat.one_pos⟩ d
      refine (DeltaN.cut_map_eq_none_iff φ c).1 hc d' fun k => ?_
      induction k using Fin.lastCases with
      | cast k =>
        have e : d' k.castSucc = d k := Fin.lastCases_castSucc ..
        rw [e]
        exact hd k
      | last =>
        have h₁ : (c (Fin.last p) : ℕ) < (Q.obj a.unop (Fin.last p)).len := (c (Fin.last p)).isLt
        have h₃ : (d' (Fin.last p) : ℕ) < (Q.obj b.unop (Fin.last p)).len := (d' _).isLt
        have h₂ := hl a.unop
        have h₄ := hl b.unop
        refine ⟨Fin.le_def.2 (le_of_eq_of_le (val_map_last Q hQ f.unop _) ?_),
          Fin.le_def.2 (le_of_le_of_eq ?_ (val_map_last Q hQ f.unop _).symm)⟩ <;>
        · simp only [Fin.val_castSucc, Fin.val_succ]
          omega
    exact (congrArg (fun o => Option.bind o _) hn).symm
  | some j =>
    obtain ⟨d, rfl⟩ := (DeltaN.cellEquiv X.shape).surjective j
    have hd := (DeltaN.cut_map_eq_some_iff φ c d).1 hc
    refine Eq.trans ?_ (congrArg (fun o => Option.bind o _)
      ((DeltaN.cut_map_eq_some_iff ψ (fun i : Fin p => c i.castSucc)
        (fun i : Fin p => d i.castSucc)).2 fun k => hd k.castSucc)).symm
    have e := congrArg (ULift.up.{0}) (numCells_dropLast (hl b.unop))
    refine ((finPtd_eqToHom_apply e.symm _).trans ?_).symm
    exact congrArg some (Fin.ext (cellEquiv_val_dropLast (hl b.unop) d).symm)

end HigherCat
