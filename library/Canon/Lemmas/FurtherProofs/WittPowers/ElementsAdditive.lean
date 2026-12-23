import Canon.Lemmas.HigherCat.GammaMonoid
import Canon.Lemmas.HigherCat.GammaOfFun
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.Elements
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fin.VecNotation

/-!
# Additive functors on the tuples of elements of a group

The tuples of elements of a commutative group `M` form a category: a morphism is a map of pointed
sets along which the first tuple is pushed forward to the second. A functor `H` from it to
commutative groups is *additive* if its value at a tuple is the product of its values at the
entries. The values of an additive functor do not depend on the entries: `H` is isomorphic to its
composite with the replacement of all entries by zero. So it is the restriction of an additive
functor on the category of pointed sets.

For an element `x` of `H(a)`, where `a` has length one, and any `c`, there is a unique element of
`H(a, c - a)` whose entries are `x` and zero; the sum `(a, c - a) ⟶ c` sends it to an element of
`H(c)`. This is the translation `Tuples.shift`. A morphism to a tuple of length one acts on an
element with a single entry other than zero by a translation, so that translations compose and are
natural.

## Main definitions

* `HigherCat.Tuples`: the category of tuples of elements of a commutative group.
* `HigherCat.Tuples.IsAdditive`: additive functors to commutative groups.
* `HigherCat.Tuples.zeros`: the tuples of zeros, as a functor on pointed sets.

## Main results

* `HigherCat.Tuples.isoZeros`: an additive functor is the restriction of a functor on pointed sets.
* `HigherCat.Tuples.bijective_zeros`: that functor is additive.
-/

universe w u

open CategoryTheory

namespace HigherCat

/-- The category of tuples of elements of a commutative group. -/
abbrev Tuples (M : Type u) [AddCommGroup M] : Type u :=
  (gammaSet.obj (AddCommMonCat.of M)).Elements

namespace Tuples

variable {M : Type u} [AddCommGroup M]

/-- A tuple, as an object. -/
abbrev mk {m : ℕ} (a : Fin m → M) : Tuples M := ⟨m, a⟩

/-- An element, as a tuple of length one. -/
abbrev one (c : M) : Tuples M := mk fun _ : Fin 1 => c

section Morphisms

variable {m k : ℕ} {a : Fin m → M} {b : Fin k → M}

/-- The morphism of tuples with given values; zero stands for the base point. -/
def ofFun (f : Fin m → Fin (k + 1)) (h : ∀ j, (∑ i, if f i = j.succ then a i else 0) = b j) :
    mk a ⟶ mk b :=
  ⟨SegalGamma.ofFun f, funext h⟩

/-- The value of a morphism of tuples; zero stands for the base point. -/
def val (f : mk a ⟶ mk b) (i : Fin m) : Fin (k + 1) :=
  f.1.hom.toFun i.succ

theorem hom_ext {f g : mk a ⟶ mk b} (h : ∀ i, val f i = val g i) : f = g :=
  Subtype.ext (SegalGamma.hom_ext (Fin.cases (f.1.hom.map_point.trans g.1.hom.map_point.symm) h))

theorem sum_val (f : mk a ⟶ mk b) (j : Fin k) : (∑ i, if val f i = j.succ then a i else 0) = b j :=
  congrFun f.2 j

@[simp]
theorem val_ofFun (f : Fin m → Fin (k + 1))
    (h : ∀ j, (∑ i, if f i = j.succ then a i else 0) = b j) : val (ofFun f h) = f :=
  rfl

theorem val_comp {l : ℕ} {c : Fin l → M} (f : mk a ⟶ mk b) (g : mk b ⟶ mk c) (i : Fin m) :
    val (f ≫ g) i = Fin.cases 0 (val g) (val f i) := by
  change g.1.hom.toFun (val f i) = _
  cases val f i using Fin.cases with
  | zero => exact g.1.hom.map_point
  | succ j => rfl

/-- The projection of a tuple to an entry. -/
def proj (a : Fin m → M) (i : Fin m) {c : M} (h : a i = c := by rfl) : mk a ⟶ one c :=
  ⟨SegalGamma.segalMorphism m i, funext fun j => by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    change gammaPush _ _ _ = _
    simp [gammaPush, SegalGamma.segalMorphism, Fin.val_inj, h]⟩

theorem val_proj (a : Fin m → M) (i : Fin m) {c : M} (h : a i = c) (j : Fin m) :
    val (proj a i h) j = if j = i then 1 else 0 := by
  simp [val, proj, SegalGamma.segalMorphism, Fin.val_inj]

theorem val_comp_proj_eq_one_iff {f : mk a ⟶ mk b} {j : Fin k} {c : M} {h : b j = c} {i : Fin m} :
    val (f ≫ proj b j h) i = 1 ↔ val f i = j.succ := by
  rw [val_comp]
  cases val f i using Fin.cases with
  | zero => simp [(Fin.succ_ne_zero j).symm]
  | succ l => simp [val_proj]

/-- The morphism from a tuple to the sum of its entries. -/
def total (a : Fin m → M) (c : M) (h : ∑ i, a i = c := by simp) : mk a ⟶ one c :=
  ofFun (fun _ => 1) fun j => by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simpa using h

theorem val_total {c : M} (h : ∑ i, a i = c) (i : Fin m) : val (total a c h) i = 1 :=
  rfl

end Morphisms

/-- A functor from tuples to commutative groups is additive if its value at a tuple is the product
of its values at the entries. -/
def IsAdditive (H : Tuples M ⥤ AddCommGrpCat.{w}) : Prop :=
  ∀ ⦃m : ℕ⦄ (a : Fin m → M), Function.Bijective fun (x : H.obj (mk a)) (i : Fin m) =>
    (H.map (proj a i)).hom x

theorem map_map (H : Tuples M ⥤ AddCommGrpCat.{w}) {X Y Z : Tuples M} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : H.obj X) : (H.map g).hom ((H.map f).hom x) = (H.map (f ≫ g)).hom x := by
  rw [H.map_comp, AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply]

variable {H : Tuples M ⥤ AddCommGrpCat.{w}} (hH : IsAdditive H) {m : ℕ} {a : Fin m → M}

/-- An element of the value of an additive functor is the tuple of its entries. -/
noncomputable def entries (a : Fin m → M) : H.obj (mk a) ≃+ ∀ i : Fin m, H.obj (one (a i)) :=
  AddEquiv.ofBijective (AddMonoidHom.pi fun i => (H.map (proj a i)).hom) (hH a)

theorem entries_apply (x : H.obj (mk a)) (i : Fin m) :
    entries hH a x i = (H.map (proj a i)).hom x :=
  rfl

include hH in
/-- A morphism that forgets every entry acts by zero. -/
theorem map_eq_zero_of_val {c : M} {g : mk a ⟶ one c} (hg : ∀ i, val g i = 0) (x : H.obj (mk a)) :
    (H.map g).hom x = 0 := by
  let k : mk a ⟶ mk (Fin.elim0 : Fin 0 → M) := ofFun (fun _ => 0) fun j => j.elim0
  let l : mk (Fin.elim0 : Fin 0 → M) ⟶ one c := ofFun (fun _ => 0) fun j => by
    rw [← sum_val g j]
    simp [hg, (Fin.succ_ne_zero j).symm]
  have e : g = k ≫ l := hom_ext fun i => by simp [hg, val_comp, k]
  have := (hH (Fin.elim0 : Fin 0 → M)).1.subsingleton
  rw [e, ← map_map, Subsingleton.elim ((H.map k).hom x) 0, map_zero]

include hH in
/-- A morphism to a tuple of length one acts by zero on an element if it forgets the entries of the
element other than zero. -/
theorem map_eq_zero {c : M} {g : mk a ⟶ one c} {x : H.obj (mk a)}
    (hx : ∀ i, val g i = 1 → (H.map (proj a i)).hom x = 0) : (H.map g).hom x = 0 := by
  let b (i : Fin m) : M := if val g i = 1 then a i else 0
  let k : mk a ⟶ mk b := ofFun (fun i => if val g i = 1 then i.succ else 0) fun j => by
    rw [Finset.sum_eq_single j]
    · by_cases h : val g j = 1 <;> simp [b, h, (Fin.succ_ne_zero j).symm]
    · intro i _ hij
      by_cases h : val g i = 1 <;> simp [h, hij, (Fin.succ_ne_zero j).symm]
    · simp
  let l : mk b ⟶ one c := ofFun (val g) fun j => by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (sum_val g 0)
    by_cases h : val g i = 1 <;> simp [b, h]
  have hk (i) : val k i = if val g i = 1 then i.succ else 0 := rfl
  have e : g = k ≫ l := hom_ext fun i => by
    rw [val_comp, hk]
    split_ifs with h
    · rfl
    · change val g i = 0
      lia
  have h0 : (H.map k).hom x = 0 := (hH b).1 (funext fun i => by
    simp only [map_map, map_zero]
    by_cases h : val g i = 1
    · have e' : k ≫ proj b i = proj a i ≫ total _ _ (by simp [b, h]) := hom_ext fun j => by
        rw [val_comp, val_comp, val_proj, hk]
        split_ifs with hj hij hij
        · exact (val_proj _ _ _ _).trans (if_pos hij)
        · exact (val_proj _ _ _ _).trans (if_neg hij)
        · exact absurd (hij ▸ h) hj
        · rfl
      rw [e', ← map_map, hx i h, map_zero]
    · refine map_eq_zero_of_val hH (fun j => ?_) x
      rw [val_comp, hk]
      split_ifs with hj
      · exact (val_proj _ _ _ _).trans (if_neg fun e : j = i => h (e ▸ hj))
      · rfl)
  rw [e, ← map_map, h0, map_zero]

/-- The translation of the value of an additive functor at an element to its value at another. -/
noncomputable def shift (a c : M) : H.obj (one a) →+ H.obj (one c) :=
  (H.map (total ![a, c - a] c)).hom.comp ((entries hH ![a, c - a]).symm.toAddMonoidHom.comp
    ((AddMonoidHom.single (fun i => H.obj (one (![a, c - a] i))) 0).comp
      (H.map (proj (fun _ => a) 0)).hom))

/-- A morphism to a tuple of length one acts by a translation on an element with a single entry
other than zero, if it does not forget this entry. -/
theorem map_eq_shift {b c : M} {g : mk a ⟶ one c} {i : Fin m} (hg : val g i = 1) {x : H.obj (mk a)}
    (hx : ∀ j ≠ i, (H.map (proj a j)).hom x = 0) (h : a i = b) :
    (H.map g).hom x = shift hH b c ((H.map (proj a i h)).hom x) := by
  let k : mk a ⟶ mk ![b, c - b] :=
    ofFun (fun j => if j = i then 1 else if val g j = 1 then 2 else 0) fun j => by
      have hi : (∑ l, if l = i then a l else 0) = b := by simp [h]
      cases j using Fin.cases with
      | zero =>
        refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) hi
        by_cases hl : l = i <;> by_cases hl' : val g l = 1 <;> simp [hl, hl']
      | succ j =>
        obtain rfl : j = 0 := Subsingleton.elim _ _
        refine eq_sub_of_add_eq (((congrArg _ hi.symm).trans (Finset.sum_add_distrib.symm.trans
          (Finset.sum_congr rfl fun l _ => ?_))).trans (sum_val g 0))
        by_cases hl : l = i
        · simp [hl, hg]
        · by_cases hl' : val g l = 1 <;> simp [hl, hl']
  have hk (j) : val k j = if j = i then 1 else if val g j = 1 then 2 else 0 := rfl
  have e : k ≫ total ![b, c - b] c = g := hom_ext fun j => by
    rw [val_comp, hk]
    split_ifs with hj hj'
    · exact hj ▸ hg.symm
    · exact hj'.symm
    · change 0 = val g j
      lia
  have h0 : entries hH _ ((H.map k).hom x) =
      AddMonoidHom.single (fun j => H.obj (one (![b, c - b] j))) 0
        ((H.map (proj (fun _ => b) 0)).hom ((H.map (proj a i h)).hom x)) := by
    refine funext fun j => ?_
    rw [entries_apply, map_map, map_map]
    cases j using Fin.cases with
    | zero =>
      have e' : k ≫ proj ![b, c - b] 0 = proj a i h ≫ proj (fun _ => b) 0 := hom_ext fun j => by
        rw [val_comp, val_comp, val_proj, hk]
        split_ifs with hj hj' <;> rfl
      rw [e', AddMonoidHom.single_apply, Pi.single_eq_same]
    | succ j =>
      obtain rfl : j = 0 := Subsingleton.elim _ _
      rw [AddMonoidHom.single_apply, Pi.single_eq_of_ne (by decide)]
      refine map_eq_zero hH fun l hl => hx l ?_
      rintro rfl
      rw [val_comp_proj_eq_one_iff, hk, if_pos rfl] at hl
      exact absurd hl (by decide)
  rw [← e, ← map_map, ← (entries hH _).symm_apply_apply ((H.map k).hom x), h0]
  rfl

include hH in
/-- Every element of the value at an entry is an entry of an element whose other entries vanish. -/
theorem exists_entry {i : Fin m} {b : M} (h : a i = b) (y : H.obj (one b)) :
    ∃ x : H.obj (mk a), (H.map (proj a i h)).hom x = y ∧
      ∀ j ≠ i, (H.map (proj a j)).hom x = 0 := by
  subst h
  refine ⟨(entries hH a).symm (Pi.single i y), ?_, fun j hj => ?_⟩
  · rw [← entries_apply hH, AddEquiv.apply_symm_apply, Pi.single_eq_same]
  · rw [← entries_apply hH, AddEquiv.apply_symm_apply, Pi.single_eq_of_ne hj]

include hH in
/-- Two homomorphisms are equal if they agree on the elements with a single entry other than
zero. -/
theorem addMonoidHom_ext {N : Type*} [AddCommMonoid N] {φ ψ : H.obj (mk a) →+ N}
    (h : ∀ i x, (∀ j ≠ i, (H.map (proj a j)).hom x = 0) → φ x = ψ x) : φ = ψ := by
  refine (AddMonoidHom.cancel_right (f := (entries hH a).symm.toAddMonoidHom)
    (entries hH a).symm.surjective).1 <| AddMonoidHom.functions_ext _ _ _ fun i y =>
      h i _ fun j hj => ?_
  exact (congrFun ((entries hH a).apply_symm_apply _) j).trans (Pi.single_eq_of_ne hj _)

theorem shift_self (a : M) (y : H.obj (one a)) : shift hH a a y = y := by
  obtain ⟨x, rfl, hx⟩ := exists_entry hH (a := fun _ : Fin 1 => a) (i := 0) rfl y
  exact (map_eq_shift hH rfl hx rfl).symm

theorem shift_shift (a b c : M) (y : H.obj (one a)) :
    shift hH b c (shift hH a b y) = shift hH a c y := by
  let f : mk ![a, b - a, c - b] ⟶ mk ![b, c - b] := ofFun ![1, 1, 2] (by simp [Fin.sum_univ_succ])
  have h : ∑ i, ![a, b - a, c - b] i = c := by simp [Fin.sum_univ_succ]
  have e : f ≫ total ![b, c - b] c = total _ c h := hom_ext fun j => by fin_cases j <;> rfl
  have h₁ : ![a, b - a, c - b] 0 = a := rfl
  have h₂ : ![b, c - b] 0 = b := rfl
  obtain ⟨x, rfl, hx⟩ := exists_entry hH h₁ y
  have hx' : ∀ j ≠ 0, (H.map (proj ![b, c - b] j)).hom ((H.map f).hom x) = 0 := fun j hj => by
    obtain rfl : j = 1 := by lia
    rw [map_map]
    refine map_eq_zero hH fun l hl => hx l ?_
    rintro rfl
    exact absurd (show (0 : Fin 2) = 1 from hl) (by decide)
  rw [← map_eq_shift hH (g := f ≫ proj ![b, c - b] 0 h₂) rfl hx h₁, ← map_map,
    ← map_eq_shift hH (val_total (by simp) 0) hx' h₂, map_map, e,
    map_eq_shift hH (val_total h 0) hx h₁]

variable (M) in
/-- The tuples of zeros, as a functor on pointed sets. -/
abbrev zeros : SegalGamma ⥤ Tuples M where
  obj m := mk fun _ : Fin m => 0
  map f := ⟨f, funext fun j => by
    change gammaPush _ _ _ = _
    simp [gammaPush]⟩

/-- The value of an additive functor at a tuple does not depend on the entries. -/
noncomputable def toZeros (a : Fin m → M) : H.obj (mk a) ≃+ H.obj (mk fun _ : Fin m => (0 : M)) :=
  (entries hH a).trans ((AddEquiv.piCongrRight fun i =>
    ({ shift hH (a i) 0 with
        invFun := shift hH 0 (a i)
        left_inv := fun y => (shift_shift hH _ _ _ y).trans (shift_self hH _ y)
        right_inv := fun y => (shift_shift hH _ _ _ y).trans (shift_self hH _ y) } :
      H.obj (one (a i)) ≃+ H.obj (one 0))).trans (entries hH fun _ : Fin m => 0).symm)

theorem map_proj_toZeros (x : H.obj (mk a)) (i : Fin m) :
    (H.map (proj (fun _ => 0) i)).hom (toZeros hH a x) =
      shift hH (a i) 0 ((H.map (proj a i)).hom x) :=
  congrFun ((entries hH _).apply_symm_apply _) i

theorem toZeros_naturality {k : ℕ} {b : Fin k → M} (f : mk a ⟶ mk b) :
    (toZeros hH b).toAddMonoidHom.comp (H.map f).hom =
      (H.map ((zeros M).map f.1)).hom.comp (toZeros hH a).toAddMonoidHom := by
  refine addMonoidHom_ext hH fun i x hx => (entries hH _).injective (funext fun j => ?_)
  have hx' (l) (hl : l ≠ i) : (H.map (proj (fun _ => 0) l)).hom (toZeros hH a x) = 0 := by
    rw [map_proj_toZeros, hx l hl, map_zero]
  change (H.map _).hom (toZeros hH b _) = (H.map _).hom ((H.map _).hom (toZeros hH a x))
  rw [map_proj_toZeros, map_map, map_map]
  by_cases hf : val f i = j.succ
  · rw [map_eq_shift hH (val_comp_proj_eq_one_iff.2 hf) hx rfl, shift_shift,
      map_eq_shift hH (g := (zeros M).map f.1 ≫ proj _ j) (val_comp_proj_eq_one_iff.2 hf) hx' rfl,
      shift_self, map_proj_toZeros]
  · rw [map_eq_zero hH fun l hl => hx l ?_, map_zero, map_eq_zero hH fun l hl => hx' l ?_]
    all_goals
      rintro rfl
      exact hf ((val_comp_proj_eq_one_iff (h := rfl)).1 hl)

/-- An additive functor on tuples is the restriction of a functor on pointed sets. -/
noncomputable def isoZeros : H ≅ CategoryOfElements.π _ ⋙ zeros M ⋙ H :=
  NatIso.ofComponents (fun X => (toZeros hH X.2).toAddCommGrpIso) fun {X Y} f =>
    AddCommGrpCat.hom_ext (toZeros_naturality hH (a := X.2) (b := Y.2) f)

include hH in
/-- The functor on pointed sets of which an additive functor on tuples is the restriction is
additive. -/
theorem bijective_zeros (m : ℕ) :
    Function.Bijective fun (x : (zeros M ⋙ H).obj m) (i : Fin m) =>
      (zeros M ⋙ H).map (SegalGamma.segalMorphism m i) x :=
  hH fun _ => 0

end Tuples

end HigherCat
