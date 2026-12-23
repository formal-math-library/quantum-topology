/-
The retraction of a complex onto the summands that are left by cancelling triples.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# Cancelling triples

A complex is here an object of a preadditive category with an endomorphism of square zero, given by
matrices.  Some of its summands come in triples of which the differential embeds the first into the
second and the second onto the third.  A `cap` back to the first and a `birth` back to the second
give a homotopy, and with it the complex retracts onto the other summands.

## Main definitions and results

* `ClarkMorrisonWalker.summandIncl`, `ClarkMorrisonWalker.summandProj`: some summands of a matrix.
* `ClarkMorrisonWalker.Triples`: caps and births at the triples.
* `ClarkMorrisonWalker.Triples.contraction`: the homotopy.
* `ClarkMorrisonWalker.Triples.toRest`, `ClarkMorrisonWalker.Triples.ofRest`: the maps to the other
  summands and from them.
* `ClarkMorrisonWalker.Triples.toRest_comp_ofRest`, `ClarkMorrisonWalker.Triples.ofRest_comp_toRest`
-/

noncomputable section

namespace ClarkMorrisonWalker

open CategoryTheory

variable {C : Type*} [Category C] [Preadditive C]

section Formula

variable {B E : C} {d : B ⟶ B} {i : E ⟶ B} {r : B ⟶ E} {k : E ⟶ E}

/-- With a contraction of a part of a complex that is exact up to products, the complex retracts
onto the rest. -/
theorem retract_formula (hd : d ≫ d = 0) (hir : i ≫ r = 𝟙 E) (hk : k ≫ k = 0)
    (h : (𝟙 E - k ≫ i ≫ d ≫ r) ≫ (𝟙 E - (i ≫ d ≫ r) ≫ k) = 0) {H K : B ⟶ B} (hH : H = r ≫ k ≫ i)
    (hK : K = 𝟙 B - r ≫ i) :
    (𝟙 B - H ≫ d) ≫ K ≫ (𝟙 B - d ≫ H) = 𝟙 B - (d ≫ H + H ≫ d) ∧
      (K ≫ (𝟙 B - d ≫ H)) ≫ (𝟙 B - H ≫ d) ≫ K = K := by
  subst hH hK
  have h₁ := congrArg (fun f => r ≫ f ≫ i) h
  simp only [Preadditive.comp_sub, Preadditive.sub_comp, Category.comp_id, Category.id_comp,
    Category.assoc, Limits.zero_comp, Limits.comp_zero] at h₁
  constructor
  · simp only [Preadditive.comp_sub, Preadditive.sub_comp, Category.comp_id, Category.id_comp,
      Category.assoc, reassoc_of% hd, Limits.zero_comp, Limits.comp_zero]
    refine sub_eq_zero.1 (Eq.trans ?_ (neg_eq_zero.2 h₁))
    abel
  · have hir' : ∀ {Z : C} (f : E ⟶ Z), i ≫ r ≫ f = f := fun f => by
      rw [← Category.assoc, hir, Category.id_comp]
    have hk' : ∀ {Z : C} (f : E ⟶ Z), k ≫ k ≫ f = 0 := fun f => by
      rw [← Category.assoc, hk, Limits.zero_comp]
    simp only [Preadditive.comp_sub, Preadditive.sub_comp, Category.comp_id, Category.id_comp,
      Category.assoc, hir', hk', Limits.comp_zero]
    abel

end Formula

section Summands

variable {M K : Mat_ C} {J : Type} [Fintype J] (q : J → M.ι)

/-- The inclusion of the summands with the given indices. -/
def summandIncl : Mat_.mk J (fun x => M.X (q x)) ⟶ M := fun x y => (𝟙 M : M ⟶ M) (q x) y

/-- The projection to the summands with the given indices. -/
def summandProj : M ⟶ Mat_.mk J (fun x => M.X (q x)) := fun x y => (𝟙 M : M ⟶ M) x (q y)

variable {q}

theorem summandIncl_comp_apply (f : M ⟶ K) (x : J) (y : K.ι) :
    (summandIncl q ≫ f) x y = f (q x) y :=
  congrFun (congrFun (Category.id_comp f) (q x)) y

theorem comp_summandProj_apply (f : K ⟶ M) (x : K.ι) (y : J) :
    (f ≫ summandProj q) x y = f x (q y) :=
  congrFun (congrFun (Category.comp_id f) x) (q y)

/-- The inclusion of some summands followed by the projection to them is the identity. -/
theorem summandIncl_comp_summandProj (hq : Function.Injective q) :
    summandIncl q ≫ summandProj q = 𝟙 _ := by
  ext x y
  refine (comp_summandProj_apply _ x y).trans ?_
  by_cases h : x = y
  · subst h
    exact (Mat_.id_apply_self M _).trans (Mat_.id_apply_self (.mk J fun x => M.X (q x)) x).symm
  · exact (Mat_.id_apply_of_ne M _ _ fun e => h (hq e)).trans (Mat_.id_apply_of_ne _ _ _ h).symm

end Summands

section Triples

variable {M : Mat_ C} {Ω : Type} [Fintype Ω]

/-- **Caps and births at triples of summands** of a complex: `cap` undoes the differential from the
first summand to the second, `birth` that from the second to the third, and between triples the
differential only joins summands of one kind. -/
structure Triples (d : M ⟶ M) (q : Fin 3 × Ω → M.ι) where
  /-- Back from the second summand to the first. -/
  cap (o : Ω) : M.X (q (1, o)) ⟶ M.X (q (0, o))
  /-- Back from the third summand to the second. -/
  birth (o : Ω) : M.X (q (2, o)) ⟶ M.X (q (1, o))
  edge_cap (o : Ω) : d (q (0, o)) (q (1, o)) ≫ cap o = 𝟙 _
  birth_edge (o : Ω) : birth o ≫ d (q (1, o)) (q (2, o)) = 𝟙 _
  birth_cap (o : Ω) : birth o ≫ cap o = 0
  birth_edge_cap (o o' : Ω) : birth o ≫ d (q (1, o)) (q (1, o')) ≫ cap o' = 0
  /-- What the birth kills comes from the first summand. -/
  cap_edge_comp (o : Ω) {Z : C} (v : M.X (q (1, o)) ⟶ Z) (hv : birth o ≫ v = 0) :
    cap o ≫ d (q (0, o)) (q (1, o)) ≫ v = v
  injective : Function.Injective q
  edge_eq_zero (x y : Fin 3 × Ω) (h : x.1 ≠ y.1) (h' : ¬ (x.2 = y.2 ∧ y.1.val = x.1.val + 1)) :
    d (q x) (q y) = 0

namespace Triples

variable {d : M ⟶ M} {q : Fin 3 × Ω → M.ι} (T : Triples d q)

/-- The summands of the triples. -/
abbrev part (q : Fin 3 × Ω → M.ι) : Mat_ C := .mk (Fin 3 × Ω) fun x => M.X (q x)

theorem three : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide

/-- The caps and births as a matrix. -/
def back : part q ⟶ part q := fun x y => match x with
  | (0, _) => 0
  | (1, o) => T.cap o ≫ (𝟙 (part q) : part q ⟶ part q) (0, o) y
  | (2, o) => T.birth o ≫ (𝟙 (part q) : part q ⟶ part q) (1, o) y

theorem id_comp_apply {K : Mat_ C} (f : part q ⟶ K) {Z : C} {x : Fin 3 × Ω}
    (c : Z ⟶ M.X (q x)) (y) :
    ∑ z, (c ≫ (𝟙 (part q) : part q ⟶ part q) x z) ≫ f z y = c ≫ f x y := by
  simp only [Category.assoc]
  exact (Preadditive.comp_sum _ _ _).symm.trans
    (congrArg (c ≫ ·) (congrFun (congrFun (Category.id_comp f) x) y))

theorem back_comp {K : Mat_ C} (f : part q ⟶ K) (o : Ω) (y) : (T.back ≫ f) (0, o) y = 0 ∧
    (T.back ≫ f) (1, o) y = T.cap o ≫ f (0, o) y ∧
      (T.back ≫ f) (2, o) y = T.birth o ≫ f (1, o) y :=
  ⟨Finset.sum_eq_zero fun _ _ => Limits.zero_comp, id_comp_apply f _ y, id_comp_apply f _ y⟩

/-- The differential between the summands of the triples. -/
theorem edge_apply (x y : Fin 3 × Ω) :
    (summandIncl q ≫ d ≫ summandProj q) x y = d (q x) (q y) :=
  (summandIncl_comp_apply (q := q) (d ≫ summandProj q) x y).trans
    (comp_summandProj_apply (q := q) d (q x) y)

include T in
theorem comp_edge_apply {K : Mat_ C} {v : part q ⟶ K} (hv : T.back ≫ v = 0) (o : Ω) (y) :
    v (0, o) y = 0 ∧ T.cap o ≫ ∑ z, d (q (0, o)) (q z) ≫ v z y = v (1, o) y ∧
      T.birth o ≫ ∑ z, d (q (1, o)) (q z) ≫ v z y = v (2, o) y := by
  have h₀ : ∀ o, v (0, o) y = 0 := fun o => by
    have := ((T.back_comp v o y).2.1.symm.trans (congrFun (congrFun hv (1, o)) y))
    rw [← Category.id_comp (v (0, o) y), ← T.edge_cap o, Category.assoc, this]
    exact Limits.comp_zero
  have h₁ : ∀ o, T.cap o ≫ d (q (0, o)) (q (1, o)) ≫ v (1, o) y = v (1, o) y := fun o =>
    T.cap_edge_comp o _ ((T.back_comp v o y).2.2.symm.trans (congrFun (congrFun hv (2, o)) y))
  refine ⟨h₀ o, ?_, ?_⟩
  · rw [Finset.sum_eq_single (1, o) ?_ (by simp), h₁]
    rintro ⟨i, o'⟩ - hne
    obtain rfl | hi : i = 0 ∨ i ≠ 0 := eq_or_ne i 0
    · rw [h₀, Limits.comp_zero]
    · rw [T.edge_eq_zero (0, o) (i, o') hi.symm fun e => hne
        (Prod.ext (Fin.ext e.2) e.1.symm), Limits.zero_comp]
  · rw [Preadditive.comp_sum, Finset.sum_eq_single (2, o) ?_ (by simp), ← Category.assoc,
      T.birth_edge, Category.id_comp]
    rintro ⟨i, o'⟩ - hne
    obtain rfl | rfl | rfl := three i
    · rw [h₀, Limits.comp_zero, Limits.comp_zero]
    · rw [← h₁, ← Category.assoc, ← Category.assoc, Category.assoc (T.birth o), T.birth_edge_cap,
        Limits.zero_comp]
    · rw [T.edge_eq_zero (1, o) (2, o') (by simp) fun e => hne (Prod.ext rfl e.1.symm),
        Limits.zero_comp, Limits.comp_zero]

theorem back_comp_back : T.back ≫ T.back = 0 := by
  ext ⟨i, o⟩ y
  obtain rfl | rfl | rfl := three i
  · exact (T.back_comp _ o y).1
  · exact (T.back_comp _ o y).2.1.trans Limits.comp_zero
  · refine (T.back_comp _ o y).2.2.trans ?_
    show T.birth o ≫ T.cap o ≫ _ = 0
    rw [← Category.assoc, T.birth_cap, Limits.zero_comp]

theorem back_comp_edge_comp {K : Mat_ C} {v : part q ⟶ K} (hv : T.back ≫ v = 0) :
    T.back ≫ (summandIncl q ≫ d ≫ summandProj q) ≫ v = v := by
  have e : ∀ x y, ((summandIncl q ≫ d ≫ summandProj q) ≫ v) x y =
      ∑ z, d (q x) (q z) ≫ v z y := fun x y =>
    Finset.sum_congr rfl fun z _ => congrArg (· ≫ _) (edge_apply x z)
  ext ⟨i, o⟩ y
  obtain ⟨h₀, h₁, h₂⟩ := T.comp_edge_apply hv o y
  obtain ⟨e₀, e₁, e₂⟩ := T.back_comp ((summandIncl q ≫ d ≫ summandProj q) ≫ v) o y
  obtain rfl | rfl | rfl := three i
  · exact e₀.trans h₀.symm
  · exact e₁.trans ((congrArg _ (e _ _)).trans h₁)
  · exact e₂.trans ((congrArg _ (e _ _)).trans h₂)

theorem sub_comp_sub : (𝟙 _ - T.back ≫ summandIncl q ≫ d ≫ summandProj q) ≫
    (𝟙 _ - (summandIncl q ≫ d ≫ summandProj q) ≫ T.back) = 0 := by
  have h := T.back_comp_edge_comp (v := 𝟙 _ - (summandIncl q ≫ d ≫ summandProj q) ≫ T.back) (by
    rw [Preadditive.comp_sub, Category.comp_id, T.back_comp_edge_comp T.back_comp_back, sub_self])
  rw [Preadditive.sub_comp, Category.id_comp]
  exact sub_eq_zero.2 (h.symm.trans (Category.assoc _ _ _).symm)

/-- **The homotopy** of the caps and births. -/
def contraction : M ⟶ M := summandProj q ≫ T.back ≫ summandIncl q

variable (q) in
/-- The summands outside the triples. -/
def rest : M ⟶ M := 𝟙 M - summandProj q ≫ summandIncl q

/-- **The map onto the summands outside the triples.** -/
def toRest : M ⟶ M := (𝟙 M - T.contraction ≫ d) ≫ rest q

/-- **The map from the summands outside the triples.** -/
def ofRest : M ⟶ M := rest q ≫ (𝟙 M - d ≫ T.contraction)

include T in
theorem rest_comp_rest : rest q ≫ rest q = rest q := by
  have h : ∀ {K : Mat_ C} (f : part q ⟶ K), summandIncl q ≫ summandProj q ≫ f = f := fun f => by
    rw [← Category.assoc, summandIncl_comp_summandProj T.injective, Category.id_comp]
  simp [rest, Preadditive.comp_sub, h]

/-- **The complex retracts onto the summands outside the triples.** -/
theorem toRest_comp_ofRest (hd : d ≫ d = 0) :
    T.toRest ≫ T.ofRest = 𝟙 M - (d ≫ T.contraction + T.contraction ≫ d) := by
  refine Eq.trans ?_ (retract_formula hd (summandIncl_comp_summandProj T.injective)
    T.back_comp_back T.sub_comp_sub rfl rfl).1
  rw [toRest, ofRest, Category.assoc, ← Category.assoc (rest q), T.rest_comp_rest]
  rfl

theorem ofRest_comp_toRest (hd : d ≫ d = 0) : T.ofRest ≫ T.toRest = rest q :=
  (retract_formula hd (summandIncl_comp_summandProj T.injective) T.back_comp_back
    T.sub_comp_sub rfl rfl).2

theorem comp_back {K : Mat_ C} (f : K ⟶ part q) (x) (o : Ω) :
    (f ≫ T.back) x (0, o) = f x (1, o) ≫ T.cap o ∧
      (f ≫ T.back) x (1, o) = f x (2, o) ≫ T.birth o ∧ (f ≫ T.back) x (2, o) = 0 := by
  have off : ∀ {z w : Fin 3 × Ω} {Z : C} (c : Z ⟶ M.X (q z)), z ≠ w →
      c ≫ (𝟙 (part q) : part q ⟶ part q) z w = 0 := fun c h =>
    (congrArg (c ≫ ·) (Mat_.id_apply_of_ne (part q) _ _ h)).trans Limits.comp_zero
  have on : ∀ {z : Fin 3 × Ω} {Z : C} (c : Z ⟶ M.X (q z)),
      c ≫ (𝟙 (part q) : part q ⟶ part q) z z = c := fun c =>
    (congrArg (c ≫ ·) (Mat_.id_apply_self (part q) _)).trans (Category.comp_id c)
  have zero : ∀ {z w : Fin 3 × Ω}, (∀ i, z = (i + 1, w.2) → w.1 ≠ i ∨ i = 2) →
      T.back z w = 0 := by
    rintro ⟨i, o'⟩ w h
    obtain rfl | rfl | rfl := three i
    · rfl
    · exact off _ fun e => (h 0 (by rw [← e]; rfl)).elim (fun h => h (by rw [← e])) (by decide)
    · exact off _ fun e => (h 1 (by rw [← e]; rfl)).elim (fun h => h (by rw [← e])) (by decide)
  refine ⟨?_, ?_, ?_⟩
  · exact (Finset.sum_eq_single (1, o) (fun z _ hz => (congrArg (f x z ≫ ·)
      (zero fun i e => .inl fun h => hz (e.trans (h ▸ rfl)))).trans Limits.comp_zero)
        (by simp)).trans (congrArg (f x (1, o) ≫ ·) (on (T.cap o)))
  · exact (Finset.sum_eq_single (2, o) (fun z _ hz => (congrArg (f x z ≫ ·)
      (zero fun i e => .inl fun h => hz (e.trans (h ▸ rfl)))).trans Limits.comp_zero)
        (by simp)).trans (congrArg (f x (2, o) ≫ ·) (on (T.birth o)))
  · exact Finset.sum_eq_zero fun z _ => (congrArg (f x z ≫ ·)
      (zero fun i _ => (ne_or_eq 2 i).imp_right Eq.symm)).trans Limits.comp_zero

/-- The homotopy before a matrix. -/
theorem contraction_comp {K : Mat_ C} (f : M ⟶ K) (y) :
    (∀ o, (T.contraction ≫ f) (q (0, o)) y = 0 ∧
      (T.contraction ≫ f) (q (1, o)) y = T.cap o ≫ f (q (0, o)) y ∧
        (T.contraction ≫ f) (q (2, o)) y = T.birth o ≫ f (q (1, o)) y) ∧
    ∀ x, (∀ z, q z ≠ x) → (T.contraction ≫ f) x y = 0 := by
  have e : T.contraction ≫ f = summandProj q ≫ T.back ≫ summandIncl q ≫ f := by
    simp only [contraction, Category.assoc]
  have h : ∀ z, (T.contraction ≫ f) (q z) y = (T.back ≫ summandIncl q ≫ f) z y := fun z => by
    refine (summandIncl_comp_apply (q := q) _ z y).symm.trans (congrFun (congrFun ?_ z) y)
    rw [e, ← Category.assoc, summandIncl_comp_summandProj T.injective, Category.id_comp]
  refine ⟨fun o => ?_, fun x hx => ?_⟩
  · obtain ⟨h₀, h₁, h₂⟩ := T.back_comp (summandIncl q ≫ f) o y
    rw [summandIncl_comp_apply] at h₁ h₂
    exact ⟨(h _).trans h₀, (h _).trans h₁, (h _).trans h₂⟩
  · rw [e]
    exact Finset.sum_eq_zero fun z _ => (congrArg (· ≫ _)
      (Mat_.id_apply_of_ne M _ _ (hx z).symm)).trans Limits.zero_comp

/-- The homotopy after a matrix. -/
theorem comp_contraction {K : Mat_ C} (f : K ⟶ M) (x) :
    (∀ o, (f ≫ T.contraction) x (q (0, o)) = f x (q (1, o)) ≫ T.cap o ∧
      (f ≫ T.contraction) x (q (1, o)) = f x (q (2, o)) ≫ T.birth o ∧
        (f ≫ T.contraction) x (q (2, o)) = 0) ∧
    ∀ y, (∀ z, q z ≠ y) → (f ≫ T.contraction) x y = 0 := by
  have e : f ≫ T.contraction = ((f ≫ summandProj q) ≫ T.back) ≫ summandIncl q := by
    simp only [contraction, Category.assoc]
  have h : ∀ z, (f ≫ T.contraction) x (q z) = ((f ≫ summandProj q) ≫ T.back) x z := fun z => by
    refine (comp_summandProj_apply (q := q) _ x z).symm.trans (congrFun (congrFun ?_ x) z)
    rw [e, Category.assoc, summandIncl_comp_summandProj T.injective, Category.comp_id]
  refine ⟨fun o => ?_, fun y hy => ?_⟩
  · obtain ⟨h₀, h₁, h₂⟩ := T.comp_back (f ≫ summandProj q) x o
    rw [comp_summandProj_apply] at h₀ h₁
    exact ⟨(h _).trans h₀, (h _).trans h₁, (h _).trans h₂⟩
  · rw [e]
    exact Finset.sum_eq_zero fun z _ => (congrArg (_ ≫ ·)
      (Mat_.id_apply_of_ne M _ _ (hy z))).trans Limits.comp_zero

theorem rest_comp_apply {K : Mat_ C} (f : M ⟶ K) (y) : (∀ x, (∀ z, q z ≠ x) →
    (rest q ≫ f) x y = f x y) ∧ ∀ z, Function.Injective q → (rest q ≫ f) (q z) y = 0 := by
  have e : rest q ≫ f = f - summandProj q ≫ summandIncl q ≫ f := by simp [rest]
  refine ⟨fun x hx => ?_, fun z hq => ?_⟩
  · refine (congrFun (congrFun e x) y).trans (sub_eq_self.2 ?_)
    exact Finset.sum_eq_zero fun z _ => (congrArg (· ≫ _)
      (Mat_.id_apply_of_ne M _ _ (hx z).symm)).trans Limits.zero_comp
  · refine (summandIncl_comp_apply (q := q) _ z y).symm.trans
      (congrFun (congrFun (show _ = (0 : part q ⟶ K) from ?_) z) y)
    rw [e, Preadditive.comp_sub, ← Category.assoc, summandIncl_comp_summandProj hq,
      Category.id_comp, sub_self]

theorem comp_rest_apply {K : Mat_ C} (f : K ⟶ M) (x) : (∀ y, (∀ z, q z ≠ y) →
    (f ≫ rest q) x y = f x y) ∧ ∀ z, Function.Injective q → (f ≫ rest q) x (q z) = 0 := by
  have e : f ≫ rest q = f - (f ≫ summandProj q) ≫ summandIncl q := by
    simp [rest, Preadditive.comp_sub]
  refine ⟨fun y hy => ?_, fun z hq => ?_⟩
  · refine (congrFun (congrFun e x) y).trans (sub_eq_self.2 ?_)
    exact Finset.sum_eq_zero fun z _ => (congrArg (_ ≫ ·)
      (Mat_.id_apply_of_ne M _ _ (hy z))).trans Limits.comp_zero
  · refine (comp_summandProj_apply (q := q) _ x z).symm.trans
      (congrFun (congrFun (show _ = (0 : K ⟶ part q) from ?_) x) z)
    rw [e, Preadditive.sub_comp, Category.assoc, summandIncl_comp_summandProj hq,
      Category.comp_id, sub_self]

/-- A matrix after the inclusion of the rest. -/
theorem ofRest_comp_apply {K : Mat_ C} (f : M ⟶ K) {x} (hx : ∀ z, q z ≠ x) (y) :
    (T.ofRest ≫ f) x y = f x y - ∑ o, (d x (q (1, o)) ≫ T.cap o ≫ f (q (0, o)) y +
      d x (q (2, o)) ≫ T.birth o ≫ f (q (1, o)) y) := by
  rw [ofRest, Category.assoc, (rest_comp_apply _ y).1 x hx, Preadditive.sub_comp, Category.id_comp]
  refine congrArg (f x y - ·) ?_
  have e : (d ≫ T.contraction) ≫ f = (d ≫ summandProj q) ≫ T.back ≫ summandIncl q ≫ f := by
    simp only [contraction, Category.assoc]
  rw [e]
  refine (Fintype.sum_prod_type_right _).trans (Finset.sum_congr rfl fun o _ => ?_)
  obtain ⟨h₀, h₁, h₂⟩ := T.back_comp (summandIncl q ≫ f) o y
  rw [summandIncl_comp_apply] at h₁ h₂
  rw [Fin.sum_univ_three, h₀, h₁, h₂, Limits.comp_zero, zero_add]
  exact congrArg₂ (· + ·) (congrArg (· ≫ _) (comp_summandProj_apply (q := q) d x (1, o)))
    (congrArg (· ≫ _) (comp_summandProj_apply (q := q) d x (2, o)))

/-- A matrix before the projection to the rest. -/
theorem comp_toRest_apply {K : Mat_ C} (f : K ⟶ M) (x) {y} (hy : ∀ z, q z ≠ y) :
    (f ≫ T.toRest) x y = f x y - ∑ o, (f x (q (1, o)) ≫ T.cap o ≫ d (q (0, o)) y +
      f x (q (2, o)) ≫ T.birth o ≫ d (q (1, o)) y) := by
  rw [toRest, ← Category.assoc, (comp_rest_apply _ x).1 y hy, Preadditive.comp_sub,
    Category.comp_id]
  refine congrArg (f x y - ·) ?_
  have e : f ≫ T.contraction ≫ d = (f ≫ summandProj q) ≫ T.back ≫ summandIncl q ≫ d := by
    simp only [contraction, Category.assoc]
  rw [e]
  refine (Fintype.sum_prod_type_right _).trans (Finset.sum_congr rfl fun o _ => ?_)
  obtain ⟨h₀, h₁, h₂⟩ := T.back_comp (summandIncl q ≫ d) o y
  rw [summandIncl_comp_apply] at h₁ h₂
  rw [Fin.sum_univ_three, h₀, h₁, h₂, Limits.comp_zero, zero_add]
  exact congrArg₂ (· + ·) (congrArg (· ≫ _) (comp_summandProj_apply (q := q) f x (1, o)))
    (congrArg (· ≫ _) (comp_summandProj_apply (q := q) f x (2, o)))

/-- The entries of the projection to the rest. -/
theorem toRest_apply {y} (hy : ∀ z, q z ≠ y) : (∀ x, (∀ z, q z ≠ x) →
    T.toRest x y = (𝟙 M : M ⟶ M) x y) ∧ ∀ o, T.toRest (q (0, o)) y = 0 ∧
      T.toRest (q (1, o)) y = - T.cap o ≫ d (q (0, o)) y ∧
        T.toRest (q (2, o)) y = - T.birth o ≫ d (q (1, o)) y := by
  have e : ∀ x, T.toRest x y = (𝟙 M : M ⟶ M) x y - (T.contraction ≫ d) x y := fun x =>
    (comp_rest_apply _ x).1 y hy
  obtain ⟨h, h'⟩ := T.contraction_comp d y
  have off : ∀ z, (𝟙 M : M ⟶ M) (q z) y = 0 := fun z => Mat_.id_apply_of_ne M _ _ (hy z)
  refine ⟨fun x hx => by rw [e, h' x hx, sub_zero], fun o => ?_⟩
  obtain ⟨h₀, h₁, h₂⟩ := h o
  rw [e, e, e, h₀, h₁, h₂, off, off, off, sub_zero, zero_sub, zero_sub]
  simp

/-- The entries of the inclusion of the rest. -/
theorem ofRest_apply {x} (hx : ∀ z, q z ≠ x) : (∀ y, (∀ z, q z ≠ y) →
    T.ofRest x y = (𝟙 M : M ⟶ M) x y) ∧ ∀ o, T.ofRest x (q (2, o)) = 0 ∧
      T.ofRest x (q (0, o)) = - d x (q (1, o)) ≫ T.cap o ∧
        T.ofRest x (q (1, o)) = - d x (q (2, o)) ≫ T.birth o := by
  have e : ∀ y, T.ofRest x y = (𝟙 M : M ⟶ M) x y - (d ≫ T.contraction) x y := fun y =>
    (rest_comp_apply _ y).1 x hx
  obtain ⟨h, h'⟩ := T.comp_contraction d x
  have off : ∀ z, (𝟙 M : M ⟶ M) x (q z) = 0 := fun z => Mat_.id_apply_of_ne M _ _ (hx z).symm
  refine ⟨fun y hy => by rw [e, h' y hy, sub_zero], fun o => ?_⟩
  obtain ⟨h₀, h₁, h₂⟩ := h o
  rw [e, e, e, h₀, h₁, h₂, off, off, off, sub_zero, zero_sub, zero_sub]
  simp

/-- Nothing leads from the triples or to them in the retract. -/
theorem toRest_apply_part (x z) : T.toRest x (q z) = 0 :=
  (comp_rest_apply _ x).2 z T.injective

theorem ofRest_apply_part (z y) : T.ofRest (q z) y = 0 :=
  (rest_comp_apply _ y).2 z T.injective

end Triples

end Triples

end ClarkMorrisonWalker
