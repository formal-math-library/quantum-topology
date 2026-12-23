import Canon.Lemmas.InfinityCat.KanExtension.Cone
import Canon.Lemmas.InfinityCat.KanExtension.StairPairing
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

/-!
# The cones over outside objects in the product with a simplex

Let `Y` be a class of objects of a category `Q`.  A chain `π` of `Q × [k]` that starts at an
outside object `b` of time `0` spans the cone `(Y ↓ b) ⋆ [r] ⥤ Q × [k]`, with the objects of
`Y` over `b` at the time `0`.  A chain whose first outside object has time `0` comes from the
cone over its part from that object on, and only from there if this part is nondegenerate.
These are the cells that extend a map from the late chains to all of them in Lurie, *Higher
topos theory*, Proposition 4.3.2.15.

## Main definitions and results

* `InfinityCat.KanExtension.coneFunctor`: the cone spanned by a chain.
* `InfinityCat.KanExtension.filtration`: the union of the late chains, a given part and the
  cones over chains of bounded length.
* `InfinityCat.KanExtension.mem_filtration_of_missing`: a cell meets it in its rim.
* `InfinityCat.KanExtension.eq_of_app_eq`: cells are disjoint outside it.
-/

universe v u

open CategoryTheory Simplicial SSet Opposite
open InfinityCat.NerveChain InfinityCat.Stair

namespace InfinityCat.KanExtension

variable {Q : Type (max u v)} [Category.{v} Q] {Y : Q → Prop} {k p r : ℕ}

/-- The objects of `Y` over an object. -/
abbrev Below (Y : Q → Prop) (b : Q) := CostructuredArrow (ObjectProperty.ι Y) b

variable (Y) in
/-- The cone spanned by a chain: the objects of `Y` over its first object at the time `0`,
followed by the chain. -/
def coneFunctor (π : ComposableArrows (Q × Fin (k + 1)) r) :
    Join (Below Y (π.obj 0).1) (Fin (r + 1)) ⥤ Q × Fin (k + 1) :=
  Join.mkFunctor
    (Functor.prod' (CostructuredArrow.proj _ _ ⋙ ObjectProperty.ι Y) ((Functor.const _).obj 0))
    π
    { app := fun x ↦ (x.1.hom ≫ (π.map (homOfLE (Fin.zero_le x.2))).1,
        homOfLE (Fin.zero_le _))
      naturality := fun x z f ↦ by
        refine Prod.ext ?_ (Subsingleton.elim _ _)
        change f.1.left.hom ≫ z.1.hom ≫ (π.map (homOfLE (Fin.zero_le z.2))).1 =
          (x.1.hom ≫ (π.map (homOfLE (Fin.zero_le x.2))).1) ≫ (π.map f.2).1
        have hf : f.1.left.hom ≫ z.1.hom = x.1.hom := CostructuredArrow.w f.1
        have h : π.map (homOfLE (Fin.zero_le x.2)) ≫ π.map f.2 =
            π.map (homOfLE (Fin.zero_le z.2)) := by
          rw [← π.map_comp]; exact congrArg π.map (Subsingleton.elim _ _)
        rw [reassoc_of% hf, Category.assoc]
        exact congrArg (x.1.hom ≫ ·) (congrArg Prod.fst h).symm }

/-- An object of the left part lies in `Y`, at the time `0`. -/
theorem coneFunctor_obj_left (π : ComposableArrows (Q × Fin (k + 1)) r)
    (a : Below Y (π.obj 0).1) : (coneFunctor Y π).obj (.left a) = (a.left.obj, 0) :=
  rfl

/-- The chain itself is the right part. -/
theorem coneFunctor_obj_right (π : ComposableArrows (Q × Fin (k + 1)) r) (a : Fin (r + 1)) :
    (coneFunctor Y π).obj (.right a) = π.obj a :=
  rfl

/-- Conjugating by identifications does not change the image of an arrow. -/
theorem mk_map_conj (π : ComposableArrows (Q × Fin (k + 1)) r)
    {A A' B B' : Join (Below Y (π.obj 0).1) (Fin (r + 1))} (hA : A = A') (f : A' ⟶ B')
    (hB : B' = B) :
    Arrow.mk ((coneFunctor Y π).map (eqToHom hA ≫ f ≫ eqToHom hB)) =
      Arrow.mk ((coneFunctor Y π).map f) := by
  subst hA hB; simp

/-- The arrows between objects of the right part are those of the chain. -/
theorem mk_coneFunctor_map (π : ComposableArrows (Q × Fin (k + 1)) r)
    {A B : Join (Below Y (π.obj 0).1) (Fin (r + 1))} (f : A ⟶ B) {a b : Fin (r + 1)}
    (hA : A = .right a) (hB : B = .right b) :
    ∃ h, Arrow.mk ((coneFunctor Y π).map f) = arr π a b h := by
  subst hA hB
  cases f with
  | right _ _ g => exact ⟨leOfHom g, congrArg Arrow.mk (congrArg π.map (Subsingleton.elim _ _))⟩

/-- The cone functor is faithful. -/
theorem coneFunctor_map_injective (π : ComposableArrows (Q × Fin (k + 1)) r)
    {A B : Join (Below Y (π.obj 0).1) (Fin (r + 1))} (f g : A ⟶ B)
    (h : (coneFunctor Y π).map f = (coneFunctor Y π).map g) : f = g := by
  rcases A with a | a <;> rcases B with b | b
  · refine ULift.ext _ _ (CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ ?_))
    exact congrArg Prod.fst h
  · exact Subsingleton.elim _ _
  · exact (f : PEmpty).elim
  · exact ULift.ext _ _ (Subsingleton.elim _ _)

/-- The chain `π` gives the part of `c` from the position `β` on, through `θ`. -/
def Factors (c : ComposableArrows (Q × Fin (k + 1)) p) (β : Fin (p + 1))
    (π : ComposableArrows (Q × Fin (k + 1)) r) (θ : Fin (p + 1) →o Fin (r + 1)) : Prop :=
  ∀ (i j : Fin (p + 1)) (h : i ≤ j), β ≤ i → arr c i j h = arr π (θ i) (θ j) (θ.monotone h)

/-- The chain from a position on. -/
def shift (β : Fin (p + 1)) : ⦋p - β⦌ ⟶ ⦋p⦌ :=
  SimplexCategory.mkHom ⟨fun i ↦ ⟨β + i, by
    have : (i : ℕ) < p - β + 1 := i.isLt
    have := β.isLt
    omega⟩,
    fun i j h ↦ Fin.le_def.2 (Nat.add_le_add_left h _)⟩

/-- The part of a chain from a position on. -/
def tail (c : ComposableArrows (Q × Fin (k + 1)) p) (β : Fin (p + 1)) :
    ComposableArrows (Q × Fin (k + 1)) (p - β) :=
  (nerve (Q × Fin (k + 1))).map (shift β).op c

/-- The arrows of the part from a position on. -/
theorem arr_tail (c : ComposableArrows (Q × Fin (k + 1)) p) (β : Fin (p + 1))
    (i j : Fin (p - β + 1)) (h : i ≤ j) :
    arr (tail c β) i j h =
      arr c ((shift β).toOrderHom i) ((shift β).toOrderHom j) ((shift β).toOrderHom.monotone h) :=
  rfl

/-- The first object of the part from a position on. -/
theorem tail_obj_zero (c : ComposableArrows (Q × Fin (k + 1)) p) (β : Fin (p + 1)) :
    (tail c β).obj 0 = c.obj β :=
  rfl

/-- A position of the chain, seen in the part from `β` on. -/
def unshift (β : Fin (p + 1)) : Fin (p + 1) →o Fin (p - β + 1) :=
  ⟨fun i ↦ ⟨i - β, by have := i.isLt; have := β.isLt; omega⟩,
    fun i j h ↦ Fin.le_def.2 (Nat.sub_le_sub_right h _)⟩

/-- From `β` on, shifting back and forth is the identity. -/
theorem shift_unshift {β i : Fin (p + 1)} (h : β ≤ i) :
    (shift β).toOrderHom (unshift β i) = i :=
  Fin.ext (by
    have := Fin.le_def.1 h
    change (β : ℕ) + (i - β) = i
    omega)

/-- A chain is given by its part from `β` on. -/
theorem factors_tail (c : ComposableArrows (Q × Fin (k + 1)) p) (β : Fin (p + 1)) :
    Factors c β (tail c β) (unshift β) := fun i j h hi ↦ by
  rw [arr_tail]
  exact arr_congr c (shift_unshift hi).symm (shift_unshift (hi.trans h)).symm _ _

/-- A factorisation composes with an operator. -/
theorem Factors.comp {c : ComposableArrows (Q × Fin (k + 1)) p} {β : Fin (p + 1)}
    {π : ComposableArrows (Q × Fin (k + 1)) r} {θ : Fin (p + 1) →o Fin (r + 1)}
    (hfac : Factors c β π θ) {s : ℕ} (π' : ComposableArrows (Q × Fin (k + 1)) s)
    (σ : ⦋r⦌ ⟶ ⦋s⦌) (hπ : (nerve (Q × Fin (k + 1))).map σ.op π' = π) :
    Factors c β π' (σ.toOrderHom.comp θ) := fun i j h hi ↦ by
  subst hπ
  exact hfac i j h hi

/-- A factorisation gives the part from `β` on. -/
theorem Factors.tail_eq {c : ComposableArrows (Q × Fin (k + 1)) p} {β : Fin (p + 1)}
    {π : ComposableArrows (Q × Fin (k + 1)) r} {θ : Fin (p + 1) →o Fin (r + 1)}
    (hfac : Factors c β π θ) :
    tail c β = (nerve (Q × Fin (k + 1))).map
      (SimplexCategory.mkHom (θ.comp (shift β).toOrderHom) : ⦋p - β⦌ ⟶ ⦋r⦌).op π := by
  refine ComposableArrows.ext (fun i ↦ ?_) fun i hi ↦ ?_
  · have h := hfac ((shift β).toOrderHom i) ((shift β).toOrderHom i) le_rfl
      (Fin.le_def.2 (Nat.le_add_right _ _))
    exact congrArg Comma.left h
  · have hi' : i < p - β := hi
    have h := hfac ((shift β).toOrderHom ⟨i, by simp only; omega⟩)
      ((shift β).toOrderHom ⟨i + 1, by simp only; omega⟩)
      ((shift β).toOrderHom.monotone (Fin.le_def.2 (Nat.le_succ i)))
      (Fin.le_def.2 (Nat.le_add_right _ _))
    exact ((Arrow.mk_eq_mk_iff _ _).1 h).2.2

/-- A chain given from a time `0` position on by a chain starting there, with objects of `Y`
before, comes from its cone. -/
theorem exists_app_eq_of_factors (c : ComposableArrows (Q × Fin (k + 1)) p) {β : Fin (p + 1)}
    (hY : ∀ i < β, Y (c.obj i).1) (h₀ : (c.obj β).2 = 0)
    (π : ComposableArrows (Q × Fin (k + 1)) r) (θ : Fin (p + 1) →o Fin (r + 1))
    (hθ : θ β = 0) (hfac : Factors c β π θ) :
    ∃ x : ComposableArrows (Join (Below Y (π.obj 0).1) (Fin (r + 1))) p,
      (nerveMap (coneFunctor Y π)).app (op ⦋p⦌) x = c := by
  classical
  have hb : (π.obj 0).1 = (c.obj β).1 := by
    have h := congrArg (fun f : Arrow (Q × Fin (k + 1)) ↦ f.left.1) (hfac β β le_rfl le_rfl)
    simp only [arr, Arrow.mk_left] at h
    rw [h, hθ]
  let L : ∀ i, i < β → Below Y (π.obj 0).1 := fun i hi ↦
    CostructuredArrow.mk (Y := (⟨(c.obj i).1, hY i hi⟩ : ObjectProperty.FullSubcategory Y))
      ((c.map (homOfLE hi.le)).1 ≫ eqToHom hb.symm)
  let obj : Fin (p + 1) → Join (Below Y (π.obj 0).1) (Fin (r + 1)) := fun i ↦
    if hi : i < β then .left (L i hi) else .right (θ i)
  have hl : ∀ i (hi : i < β), obj i = .left (L i hi) := fun i hi ↦ dif_pos hi
  have hr : ∀ i, ¬ i < β → obj i = .right (θ i) := fun i hi ↦ dif_neg hi
  let step : ∀ i : Fin p, obj i.castSucc ⟶ obj i.succ := fun i ↦
    if hi : i.succ < β then
      eqToHom (hl _ (Fin.castSucc_lt_succ.trans hi)) ≫
        (Join.inclLeft _ _).map (CostructuredArrow.homMk (f := L _ (Fin.castSucc_lt_succ.trans hi))
          (f' := L _ hi)
          (ObjectProperty.homMk (c.map (homOfLE i.castSucc_le_succ)).1 :
            (⟨(c.obj i.castSucc).1, hY _ (Fin.castSucc_lt_succ.trans hi)⟩ :
              ObjectProperty.FullSubcategory Y) ⟶ ⟨(c.obj i.succ).1, hY _ hi⟩) (by
            change (c.map (homOfLE i.castSucc_le_succ)).1 ≫
              (c.map (homOfLE hi.le)).1 ≫ eqToHom hb.symm =
                (c.map (homOfLE (Fin.castSucc_lt_succ.trans hi).le)).1 ≫ eqToHom hb.symm
            rw [← Category.assoc, ← CategoryTheory.prod_comp_fst, ← c.map_comp]
            rfl)) ≫ eqToHom (hl _ hi).symm
    else if hi' : i.castSucc < β then
      eqToHom (hl _ hi') ≫ Join.edge _ _ ≫ eqToHom (hr _ hi).symm
    else
      eqToHom (hr _ hi') ≫ (Join.inclRight _ _).map (homOfLE (θ.monotone i.castSucc_le_succ)) ≫
        eqToHom (hr _ hi).symm
  refine ⟨ComposableArrows.mkOfObjOfMapSucc obj step, ?_⟩
  have hobj : ∀ i, (coneFunctor Y π).obj (obj i) = c.obj i := fun i ↦ by
    by_cases hi : i < β
    · rw [hl i hi]
      refine Prod.ext rfl (le_antisymm (Fin.zero_le _) ?_)
      exact (time_mono c hi.le).trans_eq h₀
    · rw [hr i hi]
      exact (congrArg Comma.left (hfac i i le_rfl (not_lt.1 hi))).symm
  refine ComposableArrows.ext hobj fun i hi ↦ ?_
  change (coneFunctor Y π).map ((ComposableArrows.mkOfObjOfMapSucc obj step).map'
    i (i + 1)) = _
  rw [ComposableArrows.mkOfObjOfMapSucc_map_succ obj step i hi]
  refine ((Arrow.mk_eq_mk_iff _ _).1 (?_ : Arrow.mk ((coneFunctor Y π).map (step ⟨i, hi⟩)) =
    arr c (Fin.castSucc ⟨i, hi⟩) (Fin.succ ⟨i, hi⟩) (Fin.castSucc_le_succ _))).2.2
  generalize (⟨i, hi⟩ : Fin p) = i
  have ht : ∀ j ≤ β, (c.obj j).2 = 0 := fun j hj ↦
    le_antisymm ((time_mono c hj).trans_eq h₀) (Fin.zero_le _)
  by_cases h₁ : i.succ < β
  · simp only [step, dif_pos h₁]
    exact (mk_map_conj π _ _ _).trans (arrow_ext rfl
      (ht _ (Fin.castSucc_lt_succ.trans h₁).le).symm (ht _ h₁.le).symm)
  · by_cases h₂ : i.castSucc < β
    · simp only [step, dif_neg h₁, dif_pos h₂]
      refine (mk_map_conj π _ _ _).trans (arrow_ext ?_ (ht _ h₂.le).symm
        (congrArg (fun f : Arrow (Q × Fin (k + 1)) ↦ f.left.2)
          (hfac i.succ i.succ le_rfl (not_lt.1 h₁))).symm)
      have hβ : β = i.succ := le_antisymm (not_lt.1 h₁) (Fin.castSucc_lt_iff_succ_le.1 h₂)
      subst hβ
      change Arrow.mk (((c.map (homOfLE h₂.le)).1 ≫ eqToHom hb.symm) ≫
        (π.map (homOfLE (Fin.zero_le (θ i.succ)))).1) = _
      have hid : Arrow.mk (π.map (homOfLE (Fin.zero_le (θ i.succ)))).1 =
          Arrow.mk (𝟙 (π.obj 0).1) :=
        congrArg (fun f : Arrow (Q × Fin (k + 1)) ↦ Arrow.mk f.hom.1)
          ((arr_congr π rfl hθ (Fin.zero_le _) le_rfl).trans (arr_self π 0))
      rw [Category.assoc, arrow_comp_congr (f' := (c.map (homOfLE h₂.le)).1)
        (g' := 𝟙 _) rfl ?_, Category.comp_id]
      rw [Arrow.arrow_mk_eqToHom_comp, hid, hb]
    · simp only [step, dif_neg h₁, dif_neg h₂]
      exact (mk_map_conj π _ _ _).trans (hfac i.castSucc i.succ _ (not_lt.1 h₂)).symm

/-- The chain `π` starts at an outside object of time `0`. -/
def IsStart (Y : Q → Prop) (π : ComposableArrows (Q × Fin (k + 1)) r) : Prop :=
  ¬ Y (π.obj 0).1 ∧ (π.obj 0).2 = 0

variable (Y) in
/-- The late chains, a given part and the cones over chains of length less than `r`. -/
def filtration (R : (nerve (Q × Fin (k + 1))).Subcomplex) (r : ℕ) :
    (nerve (Q × Fin (k + 1))).Subcomplex :=
  (late Q Y k ⊔ R) ⊔ ⨆ (σ : {σ : Σ s : ℕ, ComposableArrows (Q × Fin (k + 1)) s //
    σ.1 < r ∧ IsStart Y σ.2}), Subcomplex.range (nerveMap (coneFunctor Y σ.1.2))

variable {R : (nerve (Q × Fin (k + 1))).Subcomplex}

/-- A cone over a chain of length less than `r` lies in the filtration. -/
theorem range_le_filtration {π : ComposableArrows (Q × Fin (k + 1)) p} (hp : p < r)
    (hπ : IsStart Y π) : Subcomplex.range (nerveMap (coneFunctor Y π)) ≤ filtration Y R r :=
  le_trans (le_iSup (fun σ : {σ : Σ s : ℕ, ComposableArrows (Q × Fin (k + 1)) s //
    σ.1 < r ∧ IsStart Y σ.2} ↦ Subcomplex.range (nerveMap (coneFunctor Y σ.1.2)))
      ⟨⟨p, π⟩, hp, hπ⟩) le_sup_right

/-- The filtration increases. -/
theorem filtration_mono {r' : ℕ} (h : r ≤ r') : filtration Y R r ≤ filtration Y R r' :=
  sup_le le_sup_left (iSup_le fun σ ↦ range_le_filtration (σ.2.1.trans_le h) σ.2.2)

/-- A chain with first outside object of time `0` given from there by a short chain lies in the
filtration. -/
theorem mem_filtration_of_factors {c : ComposableArrows (Q × Fin (k + 1)) p} {β : Fin (p + 1)}
    (hβ : IsFirstOutside Y c β) (h₀ : (c.obj β).2 = 0) {s : ℕ}
    {π : ComposableArrows (Q × Fin (k + 1)) s} {θ : Fin (p + 1) →o Fin (s + 1)} (hs : s < r)
    (hfac : Factors c β π θ) :
    (c : (nerve (Q × Fin (k + 1))) _⦋p⦌) ∈ (filtration Y R r).obj (op ⦋p⦌) := by
  let q := θ β
  let θ' : Fin (p + 1) →o Fin (s - q + 1) := (unshift q).comp θ
  have hfac' : Factors c β (tail π q) θ' := fun i j h hi ↦ by
    rw [hfac i j h hi, arr_tail]
    exact arr_congr π (shift_unshift (θ.monotone hi)).symm
      (shift_unshift (θ.monotone (hi.trans h))).symm _ _
  have hθ' : θ' β = 0 := Fin.ext (Nat.sub_self _)
  obtain ⟨x, hx⟩ := exists_app_eq_of_factors c hβ.2 h₀ (tail π q) θ' hθ' hfac'
  have e : c.obj β = (tail π q).obj 0 := by
    have := congrArg Comma.left (hfac' β β le_rfl le_rfl)
    exact this.trans (congrArg (tail π q).obj hθ')
  refine range_le_filtration ((Nat.sub_le _ _).trans_lt hs) ⟨?_, ?_⟩ _ ⟨x, hx⟩
  · rw [← e]; exact hβ.1
  · rw [← e]; exact h₀

/-- Every chain lies in the filtration beyond its length. -/
theorem mem_filtration_self (hR : IsStairClosed Y R) (c : ComposableArrows (Q × Fin (k + 1)) p) :
    (c : (nerve (Q × Fin (k + 1))) _⦋p⦌) ∈ (filtration Y R (p + 1)).obj (op ⦋p⦌) := by
  classical
  by_cases h : ∃ i, ¬ Y (c.obj i).1
  · let s := Finset.univ.filter fun i ↦ ¬ Y (c.obj i).1
    have hs : s.Nonempty := h.elim fun i hi ↦ ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
    have hb : IsFirstOutside Y c (s.min' hs) :=
      ⟨(Finset.mem_filter.1 (s.min'_mem hs)).2, fun i hi ↦ by
        by_contra hY
        exact not_lt.2 (s.min'_le _ (Finset.mem_filter.2 ⟨Finset.mem_univ i, hY⟩)) hi⟩
    by_cases h₀ : (c.obj (s.min' hs)).2 = 0
    · exact mem_filtration_of_factors hb h₀ (Nat.lt_succ_of_le (Nat.sub_le _ _))
        (factors_tail c _)
    · refine Or.inl (Or.inl fun i hi e ↦ h₀ (le_antisymm ?_ (Fin.zero_le _)))
      exact e ▸ time_mono c (s.min'_le _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩))
  · exact Or.inl (Or.inr (hR.mem_of_forall c fun i ↦ not_not.1 fun hi ↦ h ⟨i, hi⟩))

/-- A chain of a cone is late or given, or its first outside object has time `0` and it is given
from there by the chain spanning the cone. -/
theorem mem_or_factors (hR : IsStairClosed Y R) (π : ComposableArrows (Q × Fin (k + 1)) r)
    (x : ComposableArrows (Join (Below Y (π.obj 0).1) (Fin (r + 1))) p) :
    (nerveMap (coneFunctor Y π)).app (op ⦋p⦌) x ∈ (late Q Y k ⊔ R).obj (op ⦋p⦌) ∨
      ∃ (β : Fin (p + 1)) (θ : Fin (p + 1) →o Fin (r + 1)),
        IsFirstOutside Y (x ⋙ coneFunctor Y π) β ∧ ((x ⋙ coneFunctor Y π).obj β).2 = 0 ∧
          (∀ i, β ≤ i → x.obj i = .right (θ i)) ∧ Factors (x ⋙ coneFunctor Y π) β π θ := by
  classical
  let c : ComposableArrows (Q × Fin (k + 1)) p := x ⋙ coneFunctor Y π
  by_cases h : ∃ i, ¬ Y (c.obj i).1
  swap
  · exact Or.inl (Or.inr (hR.mem_of_forall c fun i ↦ not_not.1 fun hi ↦ h ⟨i, hi⟩))
  let s := Finset.univ.filter fun i ↦ ¬ Y (c.obj i).1
  have hs : s.Nonempty := h.elim fun i hi ↦ ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
  let β := s.min' hs
  have hb : IsFirstOutside Y c β :=
    ⟨(Finset.mem_filter.1 (s.min'_mem hs)).2, fun i hi ↦ by
      by_contra hY
      exact not_lt.2 (s.min'_le _ (Finset.mem_filter.2 ⟨Finset.mem_univ i, hY⟩)) hi⟩
  by_cases h₀ : (c.obj β).2 = 0
  swap
  · refine Or.inl (Or.inl fun i hi e ↦ h₀ (le_antisymm ?_ (Fin.zero_le _)))
    exact e ▸ time_mono c (s.min'_le _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩))
  let idx : Join (Below Y (π.obj 0).1) (Fin (r + 1)) → Fin (r + 1) := fun j ↦
    match j with
    | .left _ => 0
    | .right a => a
  have hidx : ∀ {A B : Join (Below Y (π.obj 0).1) (Fin (r + 1))}, (A ⟶ B) → idx A ≤ idx B := by
    intro A B f
    cases f with
    | left => exact le_rfl
    | right _ _ g => exact leOfHom g
    | edge => exact Fin.zero_le _
  let θ : Fin (p + 1) →o Fin (r + 1) :=
    ⟨fun i ↦ idx (x.obj i), fun i j hij ↦ hidx (x.map (homOfLE hij))⟩
  have hright : ∀ i, β ≤ i → x.obj i = .right (θ i) := fun i hi ↦ by
    rcases hxi : x.obj i with a | a
    · refine absurd ?_ hb.1
      rcases hxb : x.obj β with a' | a'
      · change Y ((coneFunctor Y π).obj (x.obj β)).1
        rw [hxb]; exact a'.left.property
      · exact ((hxb ▸ hxi ▸ x.map (homOfLE hi) : Join.right a' ⟶ Join.left a) : PEmpty).elim
    · change Join.right a = Join.right (idx (x.obj i))
      rw [hxi]
  refine Or.inr ⟨β, θ, hb, h₀, hright, fun i j hij hi ↦ ?_⟩
  obtain ⟨_, e⟩ := mk_coneFunctor_map π (x.map (homOfLE hij)) (hright i hi)
    (hright j (hi.trans hij))
  exact e

/-- A chain of a cone over a degenerate chain lies in the filtration. -/
theorem range_le_filtration_of_degenerate (hR : IsStairClosed Y R)
    {π : ComposableArrows (Q × Fin (k + 1)) r}
    (hπ : (π : (nerve (Q × Fin (k + 1))) _⦋r⦌) ∈ (nerve (Q × Fin (k + 1))).degenerate r) :
    Subcomplex.range (nerveMap (coneFunctor Y π)) ≤ filtration Y R r := by
  rintro ⟨⟨p⟩⟩ _ ⟨x, rfl⟩
  rcases mem_or_factors hR π x with h | ⟨β, θ, hb, h₀, -, hfac⟩
  · exact Or.inl h
  · obtain ⟨m, hm, σ, _, y, hy⟩ := (SSet.mem_degenerate_iff _ _).1 hπ
    exact mem_filtration_of_factors hb h₀ hm (hfac.comp y σ hy)

/-- A chain of a cone that misses a vertex of the chain spanning it lies in the filtration. -/
theorem mem_filtration_of_missing (hR : IsStairClosed Y R)
    {π : ComposableArrows (Q × Fin (k + 1)) r}
    (x : (nerve (Join (Below Y (π.obj 0).1) (Fin (r + 1)))) _⦋p⦌)
    (hx : x ∈ (NerveCone.rim (Below Y (π.obj 0).1) r).obj (op ⦋p⦌)) :
    (nerveMap (coneFunctor Y π)).app (op ⦋p⦌) x ∈ (filtration Y R r).obj (op ⦋p⦌) := by
  rcases mem_or_factors hR π x with h | ⟨β, θ, hb, h₀, hright, hfac⟩
  · exact Or.inl h
  obtain ⟨l, hl⟩ := hx
  obtain _ | r := r
  · exact absurd ((hright β le_rfl).trans (congrArg Join.right (Fin.ext (by omega) : θ β = l))) (hl β)
  let ψ : Fin (r + 2) →o Fin (r + 1) := ⟨fun a ↦ ⟨if (a : ℕ) ≤ l ∧ (a : ℕ) < r + 1 then a else a - 1,
      by have := a.isLt; split_ifs <;> omega⟩, fun a b h ↦ by
    simp only [Fin.le_def] at h ⊢
    split_ifs <;> omega⟩
  have hψ : ∀ i, β ≤ i → l.succAbove (ψ (θ i)) = θ i := fun i hi ↦ by
    have hne : (θ i : ℕ) ≠ l := fun e ↦
      hl i ((hright i hi).trans (congrArg Join.right (Fin.ext e)))
    refine Fin.ext ?_
    have := (θ i).isLt
    have := l.isLt
    have hval : (ψ (θ i) : ℕ) =
        if (θ i : ℕ) ≤ l ∧ (θ i : ℕ) < r + 1 then (θ i : ℕ) else (θ i : ℕ) - 1 := rfl
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
    split_ifs at hval <;> split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> omega
  refine mem_filtration_of_factors hb h₀ (π := (nerve (Q × Fin (k + 1))).δ l π)
    (θ := ψ.comp θ) (Nat.lt_succ_self r) fun i j h hi ↦ ?_
  refine (hfac i j h hi).trans ?_
  exact arr_congr π (hψ i hi).symm (hψ j (hi.trans h)).symm _ _

/-- The cones over nondegenerate chains are disjoint outside the filtration. -/
theorem eq_of_app_eq (hR : IsStairClosed Y R) {π π' : ComposableArrows (Q × Fin (k + 1)) r}
    (hπ : (π : (nerve (Q × Fin (k + 1))) _⦋r⦌) ∈ (nerve (Q × Fin (k + 1))).nonDegenerate r)
    (hπ' : (π' : (nerve (Q × Fin (k + 1))) _⦋r⦌) ∈ (nerve (Q × Fin (k + 1))).nonDegenerate r)
    (hstart : IsStart Y π)
    (x : (nerve (Join (Below Y (π.obj 0).1) (Fin (r + 1)))) _⦋p⦌)
    (x' : (nerve (Join (Below Y (π'.obj 0).1) (Fin (r + 1)))) _⦋p⦌)
    (hx : (nerveMap (coneFunctor Y π)).app (op ⦋p⦌) x ∉ (filtration Y R r).obj (op ⦋p⦌))
    (h : (nerveMap (coneFunctor Y π)).app (op ⦋p⦌) x =
      (nerveMap (coneFunctor Y π')).app (op ⦋p⦌) x') :
    ∃ e : π = π', e ▸ x = x' := by
  classical
  have hall : ∀ l, ∃ i, (x : ComposableArrows _ p).obj i = .right l := fun l ↦ by
    by_contra hl
    exact hx (mem_filtration_of_missing hR x ⟨l, fun i hi ↦ hl ⟨i, hi⟩⟩)
  rcases mem_or_factors hR π x with h' | ⟨β, θ, hb, h₀, hright, hfac⟩
  · exact absurd (Or.inl h') hx
  rcases mem_or_factors hR π' x' with h' | ⟨β', θ', hb', -, hright', hfac'⟩
  · exact absurd (Or.inl (h ▸ h')) hx
  have h' : (x ⋙ coneFunctor Y π : ComposableArrows (Q × Fin (k + 1)) p) =
      x' ⋙ coneFunctor Y π' := h
  rw [h'] at hb hfac
  obtain rfl := hb.eq hb'
  -- the chains spanning the cones are the nondegenerate part of the chain from `β` on
  let σ : ⦋p - β⦌ ⟶ ⦋r⦌ := SimplexCategory.mkHom (θ.comp (shift β).toOrderHom)
  let σ' : ⦋p - β⦌ ⟶ ⦋r⦌ := SimplexCategory.mkHom (θ'.comp (shift β).toOrderHom)
  have hβ₀ : θ β = 0 := by
    obtain ⟨i, hi⟩ := hall 0
    by_cases hiβ : β ≤ i
    · have := θ.monotone hiβ
      rw [show θ i = 0 from by injection ((hright i hiβ).symm.trans hi)] at this
      exact le_antisymm this (Fin.zero_le _)
    · exfalso
      have hYi := hb.2 i (not_le.1 hiβ)
      rw [← h'] at hYi
      change Y ((coneFunctor Y π).obj ((x : ComposableArrows _ p).obj i)).1 at hYi
      rw [hi] at hYi
      exact hstart.1 hYi
  have hsurj : Function.Surjective σ.toOrderHom := fun l ↦ by
    obtain ⟨i, hi⟩ := hall l
    by_cases hiβ : β ≤ i
    · refine ⟨unshift β i, ?_⟩
      change θ ((shift β).toOrderHom (unshift β i)) = l
      rw [shift_unshift hiβ]
      injection ((hright i hiβ).symm.trans hi)
    · refine ⟨0, ?_⟩
      change θ ((shift β).toOrderHom 0) = l
      rw [show (shift β).toOrderHom 0 = β from Fin.ext (Nat.add_zero _), hβ₀]
      obtain ⟨f⟩ : Nonempty ((Join.right l : Join (Below Y (π.obj 0).1) _) ⟶ .right (θ β)) :=
        ⟨hi ▸ hright β le_rfl ▸ (x : ComposableArrows _ p).map (homOfLE (not_le.1 hiβ).le)⟩
      have := leOfHom f.down
      rw [hβ₀] at this
      exact le_antisymm (Fin.zero_le _) this
  have : Epi σ := SimplexCategory.epi_iff_surjective.2 hsurj
  have e₁ := hfac.tail_eq
  have e₂ := hfac'.tail_eq
  obtain rfl : π = π' := congrArg
    (Subtype.val : (nerve (Q × Fin (k + 1))).nonDegenerate r → _)
    (SSet.unique_nonDegenerate_simplex (X := nerve (Q × Fin (k + 1))) _ σ ⟨π, hπ⟩ e₁ σ'
      ⟨π', hπ'⟩ e₂)
  have hσ : σ = σ' := SSet.unique_nonDegenerate_map (X := nerve (Q × Fin (k + 1))) _ σ ⟨π, hπ⟩
    e₁ σ' ⟨π, hπ'⟩ e₂
  refine ⟨rfl, ?_⟩
  have hθ : ∀ i, β ≤ i → θ i = θ' i := fun i hi ↦ by
    have := congrArg (fun τ : ⦋p - β⦌ ⟶ ⦋r⦌ ↦ τ.toOrderHom (unshift β i)) hσ
    change θ ((shift β).toOrderHom (unshift β i)) = θ' ((shift β).toOrderHom (unshift β i)) at this
    rwa [shift_unshift hi] at this
  let x₁ : ComposableArrows (Join (Below Y (π.obj 0).1) (Fin (r + 1))) p := x
  let x₂ : ComposableArrows (Join (Below Y (π.obj 0).1) (Fin (r + 1))) p := x'
  have hleft : ∀ (z : ComposableArrows (Join (Below Y (π.obj 0).1) (Fin (r + 1))) p)
      (η : Fin (p + 1) →o Fin (r + 1)), η β = 0 → z.obj β = .right (η β) →
      IsFirstOutside Y (z ⋙ coneFunctor Y π) β → ∀ i, ∀ hi : i < β, ∃ a, z.obj i = .left a ∧
        Arrow.mk a.hom = fstArr (z ⋙ coneFunctor Y π) i β hi.le := by
    intro z η hη hzβ hz i hi
    rcases hzi : z.obj i with a | a
    · refine ⟨a, rfl, ?_⟩
      have key : ∀ {A B : Join (Below Y (π.obj 0).1) (Fin (r + 1))} (f : A ⟶ B),
          A = .left a → B = .right 0 →
            Arrow.mk ((coneFunctor Y π).map f).1 = Arrow.mk a.hom := by
        intro A B f hA hB
        subst hA hB
        cases f
        change Arrow.mk (a.hom ≫ (π.map (homOfLE le_rfl)).1) = _
        rw [show π.map (homOfLE (le_refl 0)) = 𝟙 _ from π.map_id 0, CategoryTheory.prod_id_fst,
          Category.comp_id]
      exact (key (z.map (homOfLE hi.le)) hzi (hzβ.trans (congrArg Join.right hη))).symm
    · have hY := hz.2 i hi
      have f : (Join.right a : Join (Below Y (π.obj 0).1) _) ⟶ .right (η β) :=
        hzi ▸ hzβ ▸ z.map (homOfLE hi.le)
      have ha := leOfHom f.down
      rw [hη] at ha
      obtain rfl := le_antisymm ha (Fin.zero_le _)
      change Y ((coneFunctor Y π).obj (z.obj i)).1 at hY
      rw [hzi] at hY
      exact absurd hY hstart.1
  have hobj : ∀ i, x₁.obj i = x₂.obj i := fun i ↦ by
    by_cases hi : β ≤ i
    · exact (hright i hi).trans ((congrArg Join.right (hθ i hi)).trans (hright' i hi).symm)
    · have hb₁ : IsFirstOutside Y (x₁ ⋙ coneFunctor Y π) β := h' ▸ hb
      obtain ⟨a, ha, ha'⟩ := hleft x₁ θ hβ₀ (hright β le_rfl) hb₁ i (not_le.1 hi)
      obtain ⟨b, hb₂, hb'⟩ := hleft x₂ θ' ((hθ β le_rfl).symm.trans hβ₀) (hright' β le_rfl) hb
        i (not_le.1 hi)
      rw [ha, hb₂]
      have e : Arrow.mk a.hom = Arrow.mk b.hom :=
        (ha'.trans (congrArg (fun z : ComposableArrows (Q × Fin (k + 1)) p ↦
          fstArr z i β (le_of_lt (not_le.1 hi))) h')).trans hb'.symm
      obtain ⟨⟨q, hq⟩, ⟨⟨⟩⟩, f⟩ := a
      obtain ⟨⟨q', hq'⟩, ⟨⟨⟩⟩, g⟩ := b
      obtain rfl : q = q' := congrArg Comma.left e
      obtain rfl : f = g := Arrow.mk_injective _ _ e
      rfl
  refine ComposableArrows.ext hobj fun i hi ↦ ?_
  refine coneFunctor_map_injective π _ _ ?_
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact ((Arrow.mk_eq_mk_iff _ _).1 (congrArg (fun z : ComposableArrows (Q × Fin (k + 1)) p ↦
    Arrow.mk (z.map' i (i + 1))) h')).2.2

end InfinityCat.KanExtension
