/-
Chains of an order complex.
-/
import Canon.Lemmas.Links2.OrderedSimplexChains
import Canon.Published2.OrderComplex.Ordered

/-!
# Chains of an order complex

## Main definitions

* `Published2.OrderComplex.ofStrictMono`: the simplex of the order complex with given vertices.
* `Published2.OrderComplex.cone`: the cone over a chain of the order complex.
* `Published2.OrderComplex.aboveLinearEquiv`: the chains of the elements above a given one.

## Main results

* `Published2.OrderComplex.d_cone_succ`, `Published2.OrderComplex.d_cone_vertex`: the boundary of a
  cone.
-/

universe u v

namespace Published2.OrderComplex

open OrderedSimplex

variable {P : Type u} [PartialOrder P] {R : Type v} [Ring R]

/-- The simplex of the order complex with the given vertices. -/
def ofStrictMono {j : ℕ} (t : Fin (j + 1) → P) (ht : StrictMono t) :
    (orderedComplex P).OrderedSimplex j :=
  ⟨t, fun _ _ h => ht h, Finset.univ.map ⟨t, ht.injective⟩,
    ⟨⟨t 0, by simp⟩, by
      intro a ha b hb _
      obtain ⟨i, rfl⟩ : ∃ i, t i = a := by simpa using ha
      obtain ⟨k, rfl⟩ : ∃ i, t i = b := by simpa using hb
      exact (le_total i k).imp (ht.monotone ·) (ht.monotone ·)⟩, by simp⟩

theorem strictMono {j : ℕ} (t : (orderedComplex P).OrderedSimplex j) : StrictMono t.1 :=
  fun i k h => t.2.1 i k h

/-- The simplex of the order complex with one more vertex below the others. -/
def cons (s : P) {j : ℕ} (u : (orderedComplex P).OrderedSimplex j) (h : s < u.1 0) :
    (orderedComplex P).OrderedSimplex (j + 1) :=
  ofStrictMono (Matrix.vecCons s u.1) (strictMono_vecCons.2 ⟨h, strictMono u⟩)

theorem face_cons_zero (s : P) {j : ℕ} (u : (orderedComplex P).OrderedSimplex j)
    (h : s < u.1 0) : face (cons s u h) 0 = u :=
  Subtype.ext (funext fun _ => rfl)

theorem face_cons_succ (s : P) {j : ℕ} (u : (orderedComplex P).OrderedSimplex (j + 1))
    (h : s < u.1 0) (i : Fin (j + 2)) :
    face (cons s u h) i.succ =
      cons s (face u i) (h.trans_le ((strictMono u).monotone (Fin.zero_le _))) := by
  refine Subtype.ext (funext fun k => ?_)
  refine Fin.cases rfl (fun k => ?_) k
  show Matrix.vecCons s u.1 (i.succ.succAbove k.succ) = _
  rw [Fin.succ_succAbove_succ]
  rfl

theorem lt_face_zero {j : ℕ} (t : (orderedComplex P).OrderedSimplex (j + 1)) :
    t.1 0 < (face t 0).1 0 :=
  strictMono t (Fin.succ_pos 0)

/-- A simplex of the order complex is the cone over its face opposite to the first vertex. -/
theorem cons_face {j : ℕ} (t : (orderedComplex P).OrderedSimplex (j + 1)) :
    cons (t.1 0) (face t 0) (lt_face_zero t) = t :=
  Subtype.ext (funext fun k => Fin.cases rfl (fun _ => rfl) k)

open Classical in
/-- The cone with the apex `s` over a chain of the order complex above `s`. -/
noncomputable def cone (s : P) (j : ℕ) :
    ((orderedComplex P).OrderedSimplex j →₀ R) →ₗ[R]
      ((orderedComplex P).OrderedSimplex (j + 1) →₀ R) :=
  Finsupp.linearCombination R fun u =>
    if h : s < u.1 0 then Finsupp.single (cons s u h) 1 else 0

open Classical in
theorem cone_apply (s : P) {j : ℕ} (c : (orderedComplex P).OrderedSimplex j →₀ R)
    (t : (orderedComplex P).OrderedSimplex (j + 1)) :
    cone s j c t = if t.1 0 = s then c (face t 0) else 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, Finsupp.add_apply, hf, hg]
    split_ifs <;> simp
  | single u a =>
    rw [cone, Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul]
    by_cases hu : t.1 0 = s ∧ u = face t 0
    · obtain ⟨rfl, rfl⟩ := hu
      rw [dif_pos (lt_face_zero t), cons_face, if_pos rfl, Finsupp.single_eq_same,
        Finsupp.single_eq_same, mul_one]
    · have h1 : (if t.1 0 = s then Finsupp.single u a (face t 0) else 0) = 0 := by
        split_ifs with h
        · exact Finsupp.single_eq_of_ne' fun h1 => hu ⟨h, h1⟩
        · rfl
      rw [h1]
      split_ifs with h
      · rw [Finsupp.single_eq_of_ne', mul_zero]
        rintro rfl
        exact hu ⟨rfl, (face_cons_zero s u h).symm⟩
      · exact mul_zero a

variable (R)

/-- The boundary map of the order complex. -/
noncomputable def d (P : Type u) [PartialOrder P] (j : ℕ) :
    ((orderedComplex P).OrderedSimplex (j + 1) →₀ R) →ₗ[R]
      ((orderedComplex P).OrderedSimplex j →₀ R) :=
  ((chainComplex (orderedComplex P) R).d (j + 1) j).hom

variable {R}

theorem d_single {j : ℕ} (t : (orderedComplex P).OrderedSimplex (j + 1)) :
    d R P j (Finsupp.single t 1) =
      ∑ i : Fin (j + 2), ((-1) ^ (i : ℕ) : ℤ) • Finsupp.single (face t i) (1 : R) :=
  chainComplex_d_single (orderedComplex P) R t

theorem map_eq_of_support {α M : Type*} [AddCommGroup M] [Module R M] {f g : (α →₀ R) →ₗ[R] M}
    {c : α →₀ R} (h : ∀ u ∈ c.support, f (Finsupp.single u 1) = g (Finsupp.single u 1)) :
    f c = g c := by
  have hc : c = ∑ u ∈ c.support, c u • Finsupp.single u (1 : R) := by
    conv_lhs => rw [← c.sum_single, Finsupp.sum]
    simp
  rw [hc, map_sum, map_sum]
  exact Finset.sum_congr rfl fun u hu => by rw [map_smul, map_smul, h u hu]

/-- The boundary of a cone over a chain of positive dimension. -/
theorem d_cone_succ (s : P) {j : ℕ} {c : (orderedComplex P).OrderedSimplex (j + 1) →₀ R}
    (hc : ∀ u ∈ c.support, s < u.1 0) :
    d R P (j + 1) (cone s (j + 1) c) = c - cone s j (d R P j c) := by
  refine map_eq_of_support (f := d R P (j + 1) ∘ₗ cone s (j + 1))
    (g := LinearMap.id - cone s j ∘ₗ d R P j) fun u hu => ?_
  have h1 (k : ℕ) (t : (orderedComplex P).OrderedSimplex k) (ht : s < t.1 0) :
      cone s k (Finsupp.single t (1 : R)) = Finsupp.single (cons s t ht) 1 := by
    rw [cone, Finsupp.linearCombination_single, one_smul, dif_pos ht]
  rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
    h1 _ u (hc u hu), d_single, d_single, Fin.sum_univ_succ, map_sum, face_cons_zero]
  simp only [Fin.val_zero, pow_zero, one_smul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [face_cons_succ, map_zsmul, h1, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]

/-- The vertex of the order complex given by an element. -/
def vertex (s : P) : (orderedComplex P).OrderedSimplex 0 :=
  ofStrictMono (fun _ => s) (Subsingleton.strictMono (α := Fin 1) _)

/-- The boundary of a cone over a vertex. -/
theorem d_cone_vertex {s w : P} (h : s < w) :
    d R P 0 (cone s 0 (Finsupp.single (vertex w) 1)) =
      Finsupp.single (vertex w) 1 - Finsupp.single (vertex s) 1 := by
  rw [cone, Finsupp.linearCombination_single, one_smul, dif_pos (show s < (vertex w).1 0 from h),
    d_single, Fin.sum_univ_two, face_cons_zero]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, sub_eq_add_neg]
  congr 3
  exact Subtype.ext (funext fun i => by rw [Subsingleton.elim (α := Fin 1) i 0]; rfl)

/-- The simplices of the order complex of the elements above `s`. -/
def aboveEquiv (s : P) (j : ℕ) : (orderedComplex (Set.Ioi s)).OrderedSimplex j ≃
    {t : (orderedComplex P).OrderedSimplex j | ∀ i, s < t.1 i} where
  toFun t := ⟨ofStrictMono (fun i => (t.1 i).1) (strictMono t), fun i => (t.1 i).2⟩
  invFun t := ofStrictMono (fun i => ⟨t.1.1 i, t.2 i⟩) (strictMono t.1)
  left_inv _ := rfl
  right_inv _ := rfl

variable (R) in
/-- The chains of the order complex of the elements above `s`. -/
noncomputable def aboveLinearEquiv (s : P) (j : ℕ) :
    ((orderedComplex (Set.Ioi s)).OrderedSimplex j →₀ R) ≃ₗ[R]
      Finsupp.supported R R {t : (orderedComplex P).OrderedSimplex j | ∀ i, s < t.1 i} :=
  (Finsupp.domLCongr (aboveEquiv s j)).trans (Finsupp.supportedEquivFinsupp _).symm

theorem aboveLinearEquiv_single (s : P) {j : ℕ}
    (t : (orderedComplex (Set.Ioi s)).OrderedSimplex j) :
    (aboveLinearEquiv R s j (Finsupp.single t 1)).1 = Finsupp.single (aboveEquiv s j t).1 1 := by
  rw [aboveLinearEquiv, LinearEquiv.trans_apply, Finsupp.domLCongr_single]
  exact Finsupp.supportedEquivFinsupp_symm_single _ _ _

theorem aboveLinearEquiv_d (s : P) {j : ℕ}
    (c : (orderedComplex (Set.Ioi s)).OrderedSimplex (j + 1) →₀ R) :
    (aboveLinearEquiv R s j (d R _ j c)).1 = d R P j (aboveLinearEquiv R s (j + 1) c).1 := by
  let e (j : ℕ) : ((orderedComplex (Set.Ioi s)).OrderedSimplex j →₀ R) →ₗ[R]
      ((orderedComplex P).OrderedSimplex j →₀ R) :=
    (Submodule.subtype _) ∘ₗ (aboveLinearEquiv R s j).toLinearMap
  have he {j : ℕ} (t : (orderedComplex (Set.Ioi s)).OrderedSimplex j) :
      e j (Finsupp.single t 1) = Finsupp.single (aboveEquiv s j t).1 1 :=
    aboveLinearEquiv_single s t
  refine map_eq_of_support (f := e j ∘ₗ d R _ j) (g := d R P j ∘ₗ e (j + 1)) fun t _ => ?_
  show e j (d R _ j (Finsupp.single t 1)) = d R P j (e (j + 1) (Finsupp.single t 1))
  rw [he, d_single, d_single, map_sum]
  exact Finset.sum_congr rfl fun i _ => (map_zsmul _ _ _).trans (congrArg _ (he (face t i)))

end Published2.OrderComplex
