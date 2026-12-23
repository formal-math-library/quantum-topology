import Canon.Lemmas.Coxeter.ArtinKPiOne.Subsystem
import Canon.Lemmas.GarsideBaxter.NonCrossing.Parabolic

/-!
# Forms and orderings of a subsystem

For a set `T` of indices extension by zero (`GarsideBaxter.extendRoot`) respects the forms and
the Euler forms of compatible orderings.

* `GarsideBaxter.restrictList`: the ordering that a list induces on `T`.
* `GarsideBaxter.cartanForm_extendRoot`, `GarsideBaxter.eulerForm_extendRoot`.
* `GarsideBaxter.restrictHom_wordProd`: the product of a word of the subsystem.
-/

namespace GarsideBaxter

open CoxeterSystem

variable {B : Type*} (M : CoxeterMatrix B) (T : Set B)

open Classical in
/-- The ordering of `T` induced by a list. -/
noncomputable def restrictList (l : List B) : List T :=
  l.filterMap fun b => if h : b ∈ T then some ⟨b, h⟩ else none

/-- The members of the induced ordering. -/
theorem mem_restrictList {l : List B} {a : T} : a ∈ restrictList T l ↔ (a : B) ∈ l := by
  classical
  simp [restrictList, List.mem_filterMap, Subtype.ext_iff]

/-- The induced ordering has no repetition. -/
theorem nodup_restrictList {l : List B} (hl : l.Nodup) : (restrictList T l).Nodup :=
  hl.filterMap fun x y b hx hy => by
    classical
    simp only [Option.mem_def, Option.dite_none_right_eq_some, Option.some.injEq] at hx hy
    obtain ⟨_, rfl⟩ := hx
    obtain ⟨_, h⟩ := hy
    exact (congrArg Subtype.val h).symm

/-- The induced ordering, as a list of indices of `B`. -/
theorem map_val_restrictList [DecidablePred (· ∈ T)] (l : List B) :
    (restrictList T l).map Subtype.val = l.filter (fun b => decide (b ∈ T)) := by
  classical
  induction l with
  | nil => rfl
  | cons b l ih => by_cases hb : b ∈ T <;> simp [restrictList, hb, ← ih]

/-- The induced ordering orders `T` as the list does. -/
theorem idxOf_restrictList_lt_iff [DecidableEq B] {l : List B} {a b : T}
    (ha : (a : B) ∈ l) (hb : (b : B) ∈ l) :
    (restrictList T l).idxOf a < (restrictList T l).idxOf b ↔
      l.idxOf (a : B) < l.idxOf (b : B) := by
  classical
  induction l with
  | nil => simp at ha
  | cons c l ih =>
    by_cases hc : c ∈ T
    · have hcons : restrictList T (c :: l) = ⟨c, hc⟩ :: restrictList T l := by
        simp [restrictList, hc]
      rw [hcons]
      by_cases hac : (a : B) = c <;> by_cases hbc : (b : B) = c
      · simp [List.idxOf_cons, hac, hbc]
      · simp [List.idxOf_cons, hac, Ne.symm hbc, Subtype.ext_iff]
      · simp [List.idxOf_cons, Ne.symm hac, hbc, Subtype.ext_iff]
      · simpa [List.idxOf_cons, Ne.symm hac, Ne.symm hbc, Subtype.ext_iff] using
          ih ((List.mem_cons.1 ha).resolve_left hac) ((List.mem_cons.1 hb).resolve_left hbc)
    · have hcons : restrictList T (c :: l) = restrictList T l := by simp [restrictList, hc]
      have hne : ∀ x : T, c ≠ (x : B) := fun x h => hc (h ▸ x.2)
      rw [hcons, List.idxOf_cons_ne l (hne a), List.idxOf_cons_ne l (hne b),
        Nat.succ_lt_succ_iff]
      exact ih ((List.mem_cons.1 ha).resolve_left (hne a).symm)
        ((List.mem_cons.1 hb).resolve_left (hne b).symm)

variable [Fintype B] [DecidableEq B] [Fintype T]

/-- Extension by zero respects the forms. -/
@[simp] theorem cartanForm_extendRoot (x y : T → ℝ) :
    cartanForm M (extendRoot T x) (extendRoot T y) = cartanForm (M.restrict T) x y := by
  have key : (cartanForm M).compl₁₂ (extendRoot T) (extendRoot T) = cartanForm (M.restrict T) :=
    LinearMap.ext_basis (Pi.basisFun ℝ T) (Pi.basisFun ℝ T) fun a b => by
      simp [extendRoot_single, cartanForm_single, M.geometricCartanMatrix_restrict]
  exact LinearMap.congr_fun₂ key x y

/-- Extension by zero respects the Euler forms of compatible orderings. -/
theorem eulerForm_extendRoot {l : List B} (hmem : ∀ b, b ∈ l) (x y : T → ℝ) :
    eulerForm M l (extendRoot T x) (extendRoot T y) =
      eulerForm (M.restrict T) (restrictList T l) x y := by
  have key : (eulerForm M l).compl₁₂ (extendRoot T) (extendRoot T) =
      eulerForm (M.restrict T) (restrictList T l) :=
    LinearMap.ext_basis (Pi.basisFun ℝ T) (Pi.basisFun ℝ T) fun a b => by
      simp [extendRoot_single, eulerForm_single, eulerMatrix, Subtype.ext_iff,
        M.geometricCartanMatrix_restrict]
      by_cases hab : (a : B) = b
      · simp [hab]
      · simp only [if_neg hab]
        refine if_congr ?_ rfl rfl
        convert (idxOf_restrictList_lt_iff T (hmem a) (hmem b)).symm
  exact LinearMap.congr_fun₂ key x y

omit [Fintype B] [DecidableEq B] [Fintype T] in
/-- The product of the induced ordering maps to the product of its letters. -/
theorem restrictHom_wordProd (ω : List T) :
    M.toCoxeterSystem.restrictHom T ((M.restrict T).toCoxeterSystem.wordProd ω) =
      M.toCoxeterSystem.wordProd (ω.map Subtype.val) := by
  induction ω with
  | nil => simp
  | cons a ω ih =>
    rw [wordProd_cons, map_mul, ih, List.map_cons, wordProd_cons,
      CoxeterMatrix.toCoxeterSystem_simple, CoxeterMatrix.toCoxeterSystem_simple,
      M.restrictHom_simple]

end GarsideBaxter
