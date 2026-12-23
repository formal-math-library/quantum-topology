import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.DiagramCocone

/-!
# Two-simplices of the differential graded nerve

A simplex of dimension two is three cycles of degree `0` and an element of degree `1` whose
differential is the composite of the first two less the third.

## Main definitions and results

* `InfinityCat.DGNerve.triangle`: the simplex of these data.
* `InfinityCat.DGNerve.exists_eq_triangle`: every simplex of dimension two is one.
* `InfinityCat.DGNerve.triangleValues`: its values.
-/

universe w v u

open CategoryTheory

noncomputable section

namespace InfinityCat.DGNerve

open EnrichedDGCategory Simplex

variable {k : Type w} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C] {a b c : C}

/-- The identity is a cycle. -/
theorem d_id (X : C) : ((hom (k := k) X X).d 0 (-1)).hom (EnrichedDGCategory.id (k := k) X) = 0 :=
  LinearMap.mem_ker.1 (Subtype.property (𝟙 (ZeroCycles.mk X : ZeroCycles k C)))

/-- The vertices of a triangle. -/
abbrev triangleVertices (a b c : C) (i : Fin 3) : C :=
  match i with
  | 0 => a
  | 1 => b
  | 2 => c

/-- The values of degree `0` of a triangle. -/
def triangleEdges (φ : (hom (k := k) a b).X 0) (ψ : (hom (k := k) b c).X 0)
    (χ : (hom (k := k) a c).X 0) : ∀ i j : Fin 3,
      (hom (k := k) (triangleVertices a b c i) (triangleVertices a b c j)).X 0 :=
  fun i j => match i, j with
  | 0, 0 => EnrichedDGCategory.id (k := k) a
  | 1, 1 => EnrichedDGCategory.id (k := k) b
  | 2, 2 => EnrichedDGCategory.id (k := k) c
  | 0, 1 => φ
  | 1, 2 => ψ
  | 0, 2 => χ
  | 1, 0 => 0
  | 2, 0 => 0
  | 2, 1 => 0

/-- The values of degree `1` of a triangle. -/
def triangleCell (H : (hom (k := k) a c).X 1) : ∀ (i : Fin 3) (_ : Fin 3) (j : Fin 3),
    (hom (k := k) (triangleVertices a b c i) (triangleVertices a b c j)).X 1 :=
  fun i x j => match i, x, j with
  | 0, 1, 2 => H
  | _, _, _ => 0

/-- The values of a triangle. -/
def triangleValues (φ : (hom (k := k) a b).X 0) (ψ : (hom (k := k) b c).X 0)
    (χ : (hom (k := k) a c).X 0) (H : (hom (k := k) a c).X 1) :
    ∀ (m : ℕ) (i j : Fin 3) (_ : Fin m → Fin 3),
      (hom (k := k) (triangleVertices a b c i) (triangleVertices a b c j)).X (m : ℤ) :=
  fun m i j e => match m, i, j, e with
  | 0, i, j, _ => triangleEdges φ ψ χ i j
  | 1, i, j, e => triangleCell H i (e 0) j
  | _ + 2, _, _, _ => 0

/-- A strictly increasing tuple in `0, 1, 2` with an interior entry is `0, 1, 2`. -/
theorem eq_of_isStrictChain_three {m : ℕ} {i j : Fin (2 + 1)} {e : Fin (m + 1) → Fin (2 + 1)}
    (hs : IsStrictChain i j e) : m = 0 ∧ i = 0 ∧ e 0 = 1 ∧ j = 2 := by
  obtain rfl : m = 0 := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · exact h0
    · exact absurd ⟨hs.left_lt ⟨0, by omega⟩, hs.strictMono (show (⟨0, by omega⟩ : Fin (m + 1)) <
        ⟨1, by omega⟩ from Fin.mk_lt_mk.2 Nat.zero_lt_one), hs.lt_right ⟨1, by omega⟩⟩
        ((show ∀ i x y j : Fin 3, ¬ (i < x ∧ x < y ∧ y < j) by decide) i _ _ j)
  exact ⟨rfl, (show ∀ i x j : Fin 3, i < x → x < j → i = 0 ∧ x = 1 ∧ j = 2 by decide) i (e 0) j
    (hs.left_lt 0) (hs.lt_right 0)⟩

/-- **The triangle** of three cycles and a homotopy. -/
def triangle (φ : (hom (k := k) a b).X 0) (ψ : (hom (k := k) b c).X 0)
    (χ : (hom (k := k) a c).X 0) (H : (hom (k := k) a c).X 1)
    (hφ : ((hom (k := k) a b).d 0 (-1)).hom φ = 0) (hψ : ((hom (k := k) b c).d 0 (-1)).hom ψ = 0)
    (hχ : ((hom (k := k) a c).d 0 (-1)).hom χ = 0)
    (hH : ((hom (k := k) a c).d 1 0).hom H = comp (k := k) 0 0 0 (add_zero 0) ψ φ - χ) :
    Simplex k C 2 where
  obj := triangleVertices a b c
  f m i j e _ := triangleValues φ ψ χ H m i j e
  f_self i e _ := by
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
  f_eq_zero m i j e h hn := by
    obtain _ | m := m
    · show triangleCell H i (e 0) j = 0
      have : ¬ (i = 0 ∧ e 0 = 1 ∧ j = 2) := fun ⟨h₁, h₂, h₃⟩ =>
        hn ⟨h₁ ▸ h₃ ▸ by decide,
          fun s t hst => absurd hst (Fin.subsingleton_one.elim s t ▸ lt_irrefl _),
          fun t => by rw [Fin.fin_one_eq_zero t, h₁, h₂]; decide,
          fun t => by rw [Fin.fin_one_eq_zero t, h₃, h₂]; decide⟩
      generalize e 0 = x at this ⊢
      match i, x, j, this with
      | 0, 1, 2, this => exact absurd ⟨rfl, rfl, rfl⟩ this
      | 1, _, _, _ => rfl
      | 2, _, _, _ => rfl
      | 0, 0, _, _ => rfl
      | 0, 2, _, _ => rfl
      | 0, 1, 0, _ => rfl
      | 0, 1, 1, _ => rfl
    · rfl
  d_f_zero i j _ _ _ := by
    change ((hom (k := k) _ _).d 0 (-1)).hom (triangleEdges φ ψ χ i j) = 0
    match i, j with
    | 0, 0 => exact d_id a
    | 1, 1 => exact d_id b
    | 2, 2 => exact d_id c
    | 0, 1 => exact hφ
    | 1, 2 => exact hψ
    | 0, 2 => exact hχ
    | 1, 0 => exact map_zero _
    | 2, 0 => exact map_zero _
    | 2, 1 => exact map_zero _
  d_f_succ m i j e _ hs := by
    obtain ⟨rfl, rfl, he, rfl⟩ := eq_of_isStrictChain_three hs
    obtain rfl : e = fun _ => 1 := funext fun t => by rw [Fin.fin_one_eq_zero t]; exact he
    refine hH.trans (Eq.trans ?_ (Fin.sum_univ_one _).symm)
    refine ((neg_sub _ _).symm.trans ?_)
    rw [show ((0 + 1 - ((0 : Fin 1) : ℕ) : ℕ) : ℤ) = 1 from rfl, Int.negOnePow_one, Units.neg_smul,
      one_smul]
    rfl

variable {φ : (hom (k := k) a b).X 0} {ψ : (hom (k := k) b c).X 0}
  {χ : (hom (k := k) a c).X 0} {H : (hom (k := k) a c).X 1}

/-- A simplex of dimension one is determined by its vertices and one value. -/
theorem edge_ext {x y : Simplex k C 1} (hobj : x.obj = y.obj)
    (h : HEq (x.rawValue 0 0 1 Fin.elim0) (y.rawValue 0 0 1 Fin.elim0)) : x = y := by
  refine Simplex.ext_rawValue hobj fun m i j e he => ?_
  rcases m with _ | m
  · obtain rfl : e = Fin.elim0 := funext fun s => s.elim0
    have hle := he.le
    match i, j, hle, he with
    | 0, 1, _, _ => exact h
    | 1, 0, h, _ => exact absurd h (by decide)
    | 0, 0, _, he | 1, 1, _, he =>
      rw [rawValue_eq _ he, rawValue_eq _ he, x.f_self, y.f_self]
      exact congr_arg_heq (fun X => EnrichedDGCategory.id (k := k) X) (congrFun hobj _)
  · have hst : ¬ IsStrictChain i j e := fun hs =>
      (show ∀ i x j : Fin 2, ¬ (i < x ∧ x < j) by decide) i (e 0) j ⟨hs.left_lt 0, hs.lt_right 0⟩
    rw [rawValue_eq _ he, rawValue_eq _ he, x.f_eq_zero m i j e he hst,
      y.f_eq_zero m i j e he hst]
    exact zero_heq (congrFun hobj i) (congrFun hobj j) rfl

/-- A simplex of dimension two is determined by its vertices and four values. -/
theorem triangle_ext {x y : Simplex k C 2} (hobj : x.obj = y.obj)
    (h₁ : HEq (x.rawValue 0 0 1 Fin.elim0) (y.rawValue 0 0 1 Fin.elim0))
    (h₂ : HEq (x.rawValue 0 1 2 Fin.elim0) (y.rawValue 0 1 2 Fin.elim0))
    (h₃ : HEq (x.rawValue 0 0 2 Fin.elim0) (y.rawValue 0 0 2 Fin.elim0))
    (h₄ : HEq (x.rawValue 1 0 2 fun _ => 1) (y.rawValue 1 0 2 fun _ => 1)) : x = y := by
  refine Simplex.ext_rawValue hobj fun m i j e he => ?_
  rcases m with _ | m
  · obtain rfl : e = Fin.elim0 := funext fun s => s.elim0
    have hle := he.le
    match i, j, hle, he with
    | 0, 1, _, _ => exact h₁
    | 1, 2, _, _ => exact h₂
    | 0, 2, _, _ => exact h₃
    | 1, 0, h, _ => exact absurd h (by decide)
    | 2, 0, h, _ => exact absurd h (by decide)
    | 2, 1, h, _ => exact absurd h (by decide)
    | 0, 0, _, he | 1, 1, _, he | 2, 2, _, he =>
      rw [rawValue_eq _ he, rawValue_eq _ he, x.f_self, y.f_self]
      exact congr_arg_heq (fun X => EnrichedDGCategory.id (k := k) X) (congrFun hobj _)
  · by_cases hst : IsStrictChain i j e
    · obtain ⟨rfl, rfl, he₀, rfl⟩ := eq_of_isStrictChain_three hst
      obtain rfl : e = fun _ => 1 := funext fun t => by rw [Fin.fin_one_eq_zero t]; exact he₀
      exact h₄
    · rw [rawValue_eq _ he, rawValue_eq _ he, x.f_eq_zero m i j e he hst,
        y.f_eq_zero m i j e he hst]
      exact zero_heq (congrFun hobj i) (congrFun hobj j) rfl

/-- **Every simplex of dimension two is a triangle.** -/
theorem exists_eq_triangle (t : Simplex k C 2) (ha : t.obj 0 = a) (hb : t.obj 1 = b)
    (hc : t.obj 2 = c) : ∃ (φ : (hom (k := k) a b).X 0) (ψ : (hom (k := k) b c).X 0)
      (χ : (hom (k := k) a c).X 0) (H : (hom (k := k) a c).X 1), ∃ hφ hψ hχ hH,
      t = triangle φ ψ χ H hφ hψ hχ hH := by
  subst ha hb hc
  have h01 : IsChain (n := 2) 0 1 (Fin.elim0 : Fin 0 → Fin 3) :=
    ⟨by decide, fun s => s.elim0, fun s => s.elim0, fun s => s.elim0⟩
  have h12 : IsChain (n := 2) 1 2 (Fin.elim0 : Fin 0 → Fin 3) :=
    ⟨by decide, fun s => s.elim0, fun s => s.elim0, fun s => s.elim0⟩
  have h02 : IsChain (n := 2) 0 2 (Fin.elim0 : Fin 0 → Fin 3) :=
    ⟨by decide, fun s => s.elim0, fun s => s.elim0, fun s => s.elim0⟩
  have h012 : IsChain (n := 2) 0 2 (fun _ : Fin 1 => (1 : Fin 3)) :=
    ⟨by decide, fun _ _ _ => le_rfl, fun _ => by decide, fun _ => by decide⟩
  refine ⟨t.f 0 0 1 _ h01, t.f 0 1 2 _ h12, t.f 0 0 2 _ h02, t.f 1 0 2 _ h012,
    t.d_f_zero' _ _ _ h01, t.d_f_zero' _ _ _ h12, t.d_f_zero' _ _ _ h02, ?_, ?_⟩
  · refine (t.d_f_succ' 0 0 2 _ h012).trans ?_
    rw [Fin.sum_univ_one, show ((0 + 1 - ((0 : Fin 1) : ℕ) : ℕ) : ℤ) = 1 from rfl,
      Int.negOnePow_one, Units.neg_smul, one_smul, neg_sub]
    exact congrArg₂ (· - ·) (congrArg₂ (fun a b => comp (k := k) 0 0 0 (add_zero 0) a b)
      (t.f_zero_congr 1 2 _ _ _ _) (t.f_zero_congr 0 1 _ _ _ _)) (t.f_zero_congr 0 2 _ _ _ _)
  refine triangle_ext (funext fun i => by fin_cases i <;> rfl) ?_ ?_ ?_ ?_
  · exact (heq_of_eq (rawValue_eq t h01)).trans
      (heq_of_eq (rawValue_eq _ h01).symm)
  · exact (heq_of_eq (rawValue_eq t h12)).trans
      (heq_of_eq (rawValue_eq _ h12).symm)
  · exact (heq_of_eq (rawValue_eq t h02)).trans
      (heq_of_eq (rawValue_eq _ h02).symm)
  · exact (heq_of_eq (rawValue_eq t h012)).trans
      (heq_of_eq (rawValue_eq _ h012).symm)

end InfinityCat.DGNerve
