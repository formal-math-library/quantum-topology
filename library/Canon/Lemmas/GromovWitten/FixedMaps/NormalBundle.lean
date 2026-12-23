/-
The virtual normal bundle of the fixed maps with one numbered graph.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.DomainEuler

/-!
# The virtual normal bundle of the fixed maps

The tangent bundle of the resolved conifold `X` is the sum of the line bundles `O(2)`, `O(-1)` and
`O(-1)` on the sphere.  At a stable map `f` from a curve `C` to the sphere the virtual tangent space
of the space of stable maps is `H⁰(C, f^*TX) - H¹(C, f^*TX) + Def C - Aut C`.  If the torus fixes
`f`, the part of weight `0` is the tangent space of the space of the fixed maps.  The rest is the
fibre of the virtual normal bundle, whose Euler class is a quotient of those of the four bundles.

## Main definitions

* `GromovWitten.FixedMaps.conifoldSections`: the bundle of the spaces `H⁰(C, f^*TX)`.
* `GromovWitten.FixedMaps.conifoldObstructions`: the bundle of the spaces `H¹(C, f^*TX)`.
* `GromovWitten.FixedMaps.graphClass`: the integrand of the virtual localisation formula.

## Main results

* `GromovWitten.FixedMaps.integral_eq_graphClass`: the integral over a fixed locus is that of
  `graphClass`.
-/

open Finset FurtherTheory FurtherNotions GromovWitten.TorusKnotBrane StableMappingClass.Moduli

noncomputable section

namespace GromovWitten.FixedMaps

open StableNodalCurve (Moduli)

variable {g d h n a b e : ℕ} (Γ : FixedGraph g d h a b e) (m : Fin n → Fin a ⊕ Fin b)

/-- The degrees of the line bundles on the sphere into which the tangent bundle of the resolved
conifold splits: the tangent bundle of the sphere and the two line bundles of the normal bundle. -/
def lineDegree : Fin 3 → ℤ :=
  ![2, -1, -1]

/-- The weights of the torus on the tangent space of the resolved conifold at the image of a vertex,
if they are `α` at `0`. -/
def conifoldWeight (t : ℂ) (α : Fin 3 → ℂ) (v : Fin a ⊕ Fin b) (i : Fin 3) : ℂ :=
  frameWeight t (α i) (lineDegree i) v.isRight

/-- The weights of the torus on the tangent lines of the sphere. -/
theorem conifoldWeight_zero {t : ℂ} {α : Fin 3 → ℂ} (hα : α 0 = t) (v : Fin a ⊕ Fin b) :
    conifoldWeight t α v 0 = if v.isRight then -t else t := by
  rw [conifoldWeight, hα, frameWeight]
  congr 1
  change t - ((2 : ℤ) : ℂ) * t = -t
  push_cast
  ring

/-- The **bundle of the sections `H⁰(C, f^*TX)`** of the tangent bundle of the resolved conifold,
for the weights `α` of the torus at `0`.  A line bundle of negative degree has sections only if the
maps are constant. -/
def conifoldSections (t : ℂ) (α : Fin 3 → ℂ) :
    TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m) :=
  .pi fun i : {i : Fin 3 // e = 0 ∨ 0 < lineDegree i} => sectionBundle Γ m t (α i) (lineDegree i)

/-- The **bundle of the obstructions `H¹(C, f^*TX)`**, for the weights `α` of the torus at `0`. -/
def conifoldObstructions (t : ℂ) (α : Fin 3 → ℂ) :
    TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m) :=
  (tangentObstruction Γ m t).sum
    ((obstructionBundle Γ m t (α 1) (-1)).sum (obstructionBundle Γ m t (α 2) (-1)))

open Classical in
/-- The Euler class of the sections of one pulled back line bundle that the torus moves. -/
theorem eulerClass_moving_sectionBundle {t w : ℂ} {l : ℤ}
    (hW : ∀ v : Fin a ⊕ Fin b, frameWeight t w l v.isRight ≠ 0) :
    (sectionBundle Γ m t w l).moving.eulerClass (two_lt_numPoints Γ m) =
      (∏ v : Fin a ⊕ Fin b, algebraMap ℂ _ (frameWeight t w l v.isRight)) *
        ∏ k, algebraMap ℂ _ (∏ r ∈ (Ioo (0 : ℤ) (l * (Γ.degree k : ℕ))).filter
          fun r : ℤ => w - (r : ℂ) * (t / (Γ.degree k : ℕ)) ≠ 0,
            (w - r * (t / (Γ.degree k : ℕ)))) := by
  rw [sectionBundle, TorusBundle.eulerClass_moving_sum]
  simp only [TorusBundle.eulerClass_moving_pi, TorusBundle.eulerClass_moving_line]
  congr 1
  · exact prod_congr rfl fun v _ => congrArg _ (if_neg (hW v))
  · refine prod_congr rfl fun k _ => ?_
    rw [← map_prod, prod_filter]
    refine congrArg _ ((prod_coe_sort (Ioo (0 : ℤ) (l * (Γ.degree k : ℕ))) fun r : ℤ =>
      if w - r * (t / (Γ.degree k : ℕ)) = 0 then (1 : ℂ) else
        w - r * (t / (Γ.degree k : ℕ))).trans (prod_congr rfl fun r _ => ?_))
    rw [ite_not]

open Classical in
/-- The Euler class of the sections that the torus moves. -/
theorem eulerClass_conifoldSections {t : ℂ} (ht : t ≠ 0) {α : Fin 3 → ℂ} (hα : α 0 = t)
    (hW : e = 0 → ∀ (v : Fin a ⊕ Fin b) i, conifoldWeight t α v i ≠ 0) :
    (conifoldSections Γ m t α).moving.eulerClass (two_lt_numPoints Γ m) =
      (∏ v : Fin a ⊕ Fin b, algebraMap ℂ _ (conifoldWeight t α v 0 *
        if e = 0 then conifoldWeight t α v 1 * conifoldWeight t α v 2 else 1)) *
      ∏ k, algebraMap ℂ _ (∏ r ∈ (Ioo (0 : ℤ) (2 * (Γ.degree k : ℕ))).filter
        fun r : ℤ => t - (r : ℂ) * (t / (Γ.degree k : ℕ)) ≠ 0,
          (t - r * (t / (Γ.degree k : ℕ)))) := by
  have h1 (i : Fin 3) (hi : ∀ v : Fin a ⊕ Fin b, conifoldWeight t α v i ≠ 0) :
      (sectionBundle Γ m t (α i) (lineDegree i)).moving.eulerClass
        (two_lt_numPoints Γ m) = (∏ v : Fin a ⊕ Fin b, algebraMap ℂ _ (conifoldWeight t α v i)) *
        ∏ k, algebraMap ℂ _ (∏ r ∈ (Ioo (0 : ℤ) (lineDegree i * (Γ.degree k : ℕ))).filter
          fun r : ℤ => α i - (r : ℂ) * (t / (Γ.degree k : ℕ)) ≠ 0,
            (α i - r * (t / (Γ.degree k : ℕ)))) :=
    eulerClass_moving_sectionBundle Γ m hi
  have h0 (v : Fin a ⊕ Fin b) : conifoldWeight t α v 0 ≠ 0 := by
    rw [conifoldWeight_zero hα]
    split_ifs
    exacts [neg_ne_zero.2 ht, ht]
  have h2 : 0 < lineDegree 0 := two_pos
  have h3 : ¬ 0 < lineDegree 1 := by decide
  have h4 : ¬ 0 < lineDegree 2 := by decide
  rw [conifoldSections, TorusBundle.eulerClass_moving_pi, prod_coe_eq (fun i : Fin 3 => e = 0 ∨
    0 < lineDegree i) fun i => (sectionBundle Γ m t (α i) (lineDegree i)).moving.eulerClass
      (two_lt_numPoints Γ m), Fin.prod_univ_three, h1 0 h0]
  simp only [h2, h3, h4, or_true, or_false, if_true]
  by_cases he : e = 0
  · rw [if_pos he, if_pos he, h1 1 fun v => hW he v 1, h1 2 fun v => hW he v 2]
    subst he
    simp only [if_true, univ_eq_empty, prod_empty, mul_one, map_mul, prod_mul_distrib, mul_assoc]
  · simp only [if_neg he, mul_one, hα]
    rfl

open Classical in
/-- The part of a vertex in the Euler class of the obstructions, for the weights `W` there. -/
def obstructionTerm (W : Fin 3 → ℂ) (v : Fin a ⊕ Fin b) :
    evenRing (∀ v, Moduli (Γ.genus v) (numPoints Γ m v)) :=
  if IsPoint Γ m v then algebraMap ℂ _ (if (coverEnds Γ m v).card = 2 then W 1 * W 2 else 1)
  else algebraMap ℂ _ ((W 1 * W 2) ^ ((coverEnds Γ m v).card - 1)) *
    ∏ l, atVertex Γ m v (dualHodgeClass _ _ (W l))

/-- The Euler class of the obstructions. -/
theorem eulerClass_conifoldObstructions {t : ℂ} {α : Fin 3 → ℂ} (hα : α 0 = t) :
    (conifoldObstructions Γ m t α).eulerClass (two_lt_numPoints Γ m) =
      (∏ v : Fin a ⊕ Fin b, obstructionTerm Γ m (conifoldWeight t α v) v) *
        ∏ k, algebraMap ℂ _ ((∏ r ∈ Ioo (0 : ℤ) (- -1 * (Γ.degree k : ℕ)),
          (α 1 + r * (t / (Γ.degree k : ℕ)))) * ∏ r ∈ Ioo (0 : ℤ) (- -1 * (Γ.degree k : ℕ)),
            (α 2 + r * (t / (Γ.degree k : ℕ)))) := by
  classical
  rw [conifoldObstructions, TorusBundle.eulerClass_sum, TorusBundle.eulerClass_sum,
    eulerClass_tangentObstruction, eulerClass_obstructionBundle, eulerClass_obstructionBundle]
  have h0 (v : Fin a ⊕ Fin b) : conifoldWeight t α v 0 = frameWeight t t 2 v.isRight :=
    congrArg (frameWeight t · 2 v.isRight) hα
  have h2 (v : Fin a ⊕ Fin b) : obstructionTerm Γ m (conifoldWeight t α v) v =
      (if IsPoint Γ m v then 1 else
        atVertex Γ m v (dualHodgeClass _ _ (frameWeight t t 2 v.isRight))) *
      ((if IsPoint Γ m v then algebraMap ℂ _ (if (coverEnds Γ m v).card = 2 then
          frameWeight t (α 1) (-1) v.isRight else 1)
        else algebraMap ℂ _ (frameWeight t (α 1) (-1) v.isRight ^ ((coverEnds Γ m v).card - 1)) *
          atVertex Γ m v (dualHodgeClass _ _ (frameWeight t (α 1) (-1) v.isRight))) *
      if IsPoint Γ m v then algebraMap ℂ _ (if (coverEnds Γ m v).card = 2 then
          frameWeight t (α 2) (-1) v.isRight else 1)
        else algebraMap ℂ _ (frameWeight t (α 2) (-1) v.isRight ^ ((coverEnds Γ m v).card - 1)) *
          atVertex Γ m v (dualHodgeClass _ _ (frameWeight t (α 2) (-1) v.isRight))) := by
    rw [obstructionTerm, Fin.prod_univ_three]
    split_ifs
    · rw [one_mul, ← map_mul]
      rfl
    · rw [one_mul, ← map_mul, one_mul]
    · rw [mul_pow, map_mul, h0]
      change _ * _ * (atVertex Γ m v (dualHodgeClass _ _ (frameWeight t t 2 v.isRight)) *
        atVertex Γ m v (dualHodgeClass _ _ (frameWeight t (α 1) (-1) v.isRight)) *
        atVertex Γ m v (dualHodgeClass _ _ (frameWeight t (α 2) (-1) v.isRight))) = _
      ring!
  rw [prod_congr rfl fun v _ => h2 v]
  simp only [map_mul, prod_mul_distrib]
  ring

/-- The part of a cover of the sphere, without the tangent lines at its ends. -/
theorem coverClass_sphere_mul {t : ℂ} (ht : t ≠ 0) {d : ℕ} (hd : 0 < d) :
    coverClass t ![t] ![2] d * (t * -t) =
      (∏ r ∈ (Ioo (0 : ℤ) (2 * d)).filter fun r : ℤ => t - (r : ℂ) * (t / d) ≠ 0,
        (t - r * (t / d)))⁻¹ := by
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  have h1 : Ioo (2 * d : ℤ) 0 = ∅ := Ioo_eq_empty (by omega)
  have h3 : Icc (0 : ℤ) (2 * d) = insert 0 (insert (2 * d : ℤ) (Ioo (0 : ℤ) (2 * d))) := by
    ext r
    simp only [mem_Icc, mem_insert, mem_Ioo]
    omega
  have h4 : t - ((2 * d : ℤ) : ℂ) * (t / d) = -t := by
    push_cast
    field_simp
    ring
  rw [coverClass_eq_prod, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, h1, h3, prod_empty]
  rw [filter_insert, if_pos (by simpa using ht), filter_insert, if_pos (by rw [h4]; simpa using ht),
    prod_insert (by simp; omega), prod_insert (by simp), h4, Int.cast_zero, zero_mul, sub_zero]
  field_simp

/-- The part of a cover, without the tangent lines of the sphere at its ends. -/
theorem coverClass_mul_eq {t : ℂ} (ht : t ≠ 0) {α : Fin 3 → ℂ} (hα : α 0 = t) {d : ℕ}
    (hd : 0 < d) : coverClass (α 0) α ![2, -1, -1] d * (t * -t) =
      (∏ r ∈ Ioo (0 : ℤ) (- -1 * d), (α 1 + r * (t / d))) *
        (∏ r ∈ Ioo (0 : ℤ) (- -1 * d), (α 2 + r * (t / d))) /
          ∏ r ∈ (Ioo (0 : ℤ) (2 * d)).filter fun r : ℤ => t - (r : ℂ) * (t / d) ≠ 0,
            (t - r * (t / d)) := by
  have h2 : Icc (0 : ℤ) (-1 * d) = ∅ := Icc_eq_empty (by omega)
  have h6 (w : ℂ) : ∏ r ∈ Ioo (-1 * d : ℤ) 0, (w - r * (t / d)) =
      ∏ r ∈ Ioo (0 : ℤ) (- -1 * d), (w + r * (t / d)) :=
    prod_nbij' Neg.neg Neg.neg (by simp +contextual [neg_lt]) (by simp +contextual) (by simp)
      (by simp) fun r _ => by
        push_cast
        ring
  rw [div_eq_inv_mul, ← coverClass_sphere_mul ht hd, mul_right_comm, coverClass_eq_prod,
    coverClass_eq_prod, Fin.prod_univ_three, Fin.prod_univ_one, hα]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h2, prod_empty,
    filter_empty, div_one, h6, mul_assoc]
  rfl

variable (x : Fin h → ℂ)

variable {Γ m} in
/-- The parts of the covers and vertices are the quotient of the Euler classes. -/
theorem prod_vertexTerm_mul (hpt : ∀ v, IsPoint Γ m v → ∃ s, slotVertex Γ m (.inl s) = v) {t : ℂ}
    (ht : t ≠ 0) {α : Fin 3 → ℂ} (hα : α 0 = t)
    (hW : e = 0 → ∀ (v : Fin a ⊕ Fin b) i, conifoldWeight t α v i ≠ 0) (hx : ∀ i, x i ≠ 0)
    (κ : Fin n → ℕ) :
    algebraMap ℂ _ (∏ k, coverClass (α 0) α ![2, -1, -1] (Γ.degree k)) *
      (∏ v, atVertex Γ m v (vertexTerm (Γ.genus v) (numPoints Γ m v) (conifoldWeight t α v)
        (weightsAt Γ (conifoldWeight t α) x v) ((marksAt m v).map κ))) *
      ((conifoldSections Γ m t α).moving.eulerClass (two_lt_numPoints Γ m) *
        (defBundle Γ m t).eulerClass (two_lt_numPoints Γ m)) =
    (conifoldObstructions Γ m t α).eulerClass (two_lt_numPoints Γ m) *
      (autBundle Γ m t).eulerClass (two_lt_numPoints Γ m) *
        ∏ v, markTerm Γ m (conifoldWeight t α) x t κ v := by
  classical
  have hW0 := conifoldWeight_zero (a := a) (b := b) hα
  have hv (v : Fin a ⊕ Fin b) : atVertex Γ m v (vertexTerm (Γ.genus v) (numPoints Γ m v)
      (conifoldWeight t α v) (weightsAt Γ (conifoldWeight t α) x v) ((marksAt m v).map κ)) *
      (algebraMap ℂ _ (conifoldWeight t α v 0 * if e = 0 then
        conifoldWeight t α v 1 * conifoldWeight t α v 2 else 1) * defTerm Γ m t v) =
      algebraMap ℂ _ (conifoldWeight t α v 0 ^ (coverEnds Γ m v).card) *
        (obstructionTerm Γ m (conifoldWeight t α v) v * algebraMap ℂ _
          (if IsPoint Γ m v ∧ (slots Γ m v).length = 1 then ∑ s ∈ coverEnds Γ m v, endWeight Γ t s
            else 1)) * markTerm Γ m (conifoldWeight t α) x t κ v := by
    by_cases h : IsPoint Γ m v
    · obtain ⟨s, hs⟩ := hpt v h
      have h1 := vertexTerm_mul_of_isPoint Γ m (conifoldWeight t α) x ht hW0 h
        ⟨s, by simpa [coverEnds] using hs⟩ κ
      rw [defTerm, if_pos h, if_neg s.1.pos.ne', mul_one, ← map_mul, h1, obstructionTerm, if_pos h]
      simp only [h, true_and, map_mul]
    · have h1 := vertexTerm_mul_of_not_isPoint Γ m (conifoldWeight t α) x ht hW0 hW hx h κ
      rw [defTerm, if_neg h, h1, obstructionTerm, if_neg h]
      simp only [h, false_and, if_false, map_one, mul_one]
  have hends : ∏ v, conifoldWeight t α v 0 ^ (coverEnds Γ m v).card = ∏ k : Fin e, (t * -t) := by
    have h1 (v : Fin a ⊕ Fin b) : conifoldWeight t α v 0 ^ (coverEnds Γ m v).card =
        ∏ s with slotVertex Γ m (.inl s) = v, if s.2 then -t else t := by
      rw [← prod_const]
      refine prod_congr rfl fun s hs => ?_
      rw [hW0, ← isRight_slotVertex (Γ := Γ) (m := m) s, (mem_filter.1 hs).2]
    rw [prod_congr rfl fun v _ => h1 v, prod_fiberwise, Fintype.prod_prod_type]
    exact prod_congr rfl fun k _ => by rw [Fintype.prod_bool, mul_comm]; rfl
  have hk (k : Fin e) : coverClass (α 0) α ![2, -1, -1] (Γ.degree k) * (t * -t) *
      (∏ r ∈ (Ioo (0 : ℤ) (2 * (Γ.degree k : ℕ))).filter fun r : ℤ =>
        t - (r : ℂ) * (t / (Γ.degree k : ℕ)) ≠ 0, (t - r * (t / (Γ.degree k : ℕ)))) =
      (∏ r ∈ Ioo (0 : ℤ) (- -1 * (Γ.degree k : ℕ)), (α 1 + r * (t / (Γ.degree k : ℕ)))) *
        ∏ r ∈ Ioo (0 : ℤ) (- -1 * (Γ.degree k : ℕ)), (α 2 + r * (t / (Γ.degree k : ℕ))) := by
    rw [coverClass_mul_eq ht hα (Γ.degree_pos k)]
    exact div_mul_cancel₀ _ (prod_ne_zero_iff.2 fun r hr => (mem_filter.1 hr).2)
  rw [eulerClass_conifoldSections Γ m ht hα hW, eulerClass_defBundle, eulerClass_autBundle hpt,
    eulerClass_conifoldObstructions Γ m hα, ← prod_congr rfl fun k _ => congrArg _ (hk k)]
  have h2 := prod_congr (s₁ := univ) rfl fun v _ => hv v
  rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, prod_mul_distrib,
    ← map_prod (algebraMap ℂ _) fun v => conifoldWeight t α v 0 ^ (coverEnds Γ m v).card, hends]
    at h2
  have h3 (c s : Fin e → ℂ) : ∏ k, algebraMap ℂ
      (evenRing (∀ v, Moduli (Γ.genus v) (numPoints Γ m v))) (c k * (t * -t) * s k) =
      algebraMap ℂ _ (∏ k, c k) * algebraMap ℂ _ (∏ k : Fin e, (t * -t)) *
        ∏ k, algebraMap ℂ _ (s k) := by
    rw [← map_prod, ← map_prod, ← map_mul, ← map_mul, ← prod_mul_distrib, ← prod_mul_distrib]
  rw [h3]
  linear_combination algebraMap ℂ _ (∏ k, coverClass (α 0) α ![2, -1, -1] (Γ.degree k)) *
    (∏ k, algebraMap ℂ _ (∏ r ∈ (Ioo (0 : ℤ) (2 * (Γ.degree k : ℕ))).filter fun r : ℤ =>
        t - (r : ℂ) * (t / (Γ.degree k : ℕ)) ≠ 0, (t - r * (t / (Γ.degree k : ℕ))))) * h2

/-- The Euler class of the moving sections and deformations is invertible. -/
theorem isUnit_eulerClass {t : ℂ} (ht : t ≠ 0) {α : Fin 3 → ℂ} (hα : α 0 = t)
    (hW : e = 0 → ∀ (v : Fin a ⊕ Fin b) i, conifoldWeight t α v i ≠ 0) :
    IsUnit ((conifoldSections Γ m t α).moving.eulerClass (two_lt_numPoints Γ m) *
        (defBundle Γ m t).eulerClass (two_lt_numPoints Γ m)) := by
  classical
  have hu {z : ℂ} (hz : z ≠ 0) : IsUnit (algebraMap ℂ
      (evenRing (∀ v, Moduli (Γ.genus v) (numPoints Γ m v))) z) := (IsUnit.mk0 z hz).map _
  rw [eulerClass_conifoldSections Γ m ht hα hW, eulerClass_defBundle]
  refine IsUnit.mul (IsUnit.mul (IsUnit.prod_univ_iff.2 fun v => hu ?_)
    (IsUnit.prod_univ_iff.2 fun k => hu (prod_ne_zero_iff.2 fun r hr => (mem_filter.1 hr).2)))
      (IsUnit.prod_univ_iff.2 fun v => ?_)
  · rw [conifoldWeight_zero hα]
    refine mul_ne_zero ?_ ?_
    · split_ifs
      exacts [neg_ne_zero.2 ht, ht]
    · split_ifs with he
      exacts [mul_ne_zero (hW he v 1) (hW he v 2), one_ne_zero]
  · rw [defTerm]
    split_ifs with hv h2
    · exact hu (sum_endWeight_ne_zero Γ m ht (card_pos.1 (h2 ▸ two_pos)))
    · exact hu one_ne_zero
    · refine IsUnit.prod_iff.2 fun s _ => ?_
      rw [← AlgHom.commutes (atVertex Γ m v), ← map_sub]
      exact (isUnit_sub_slotClass Γ m (endWeight_ne_zero Γ ht s) v _).map _

theorem prod_markTerm (t : ℂ) (α : Fin 3 → ℂ) (κ : Fin n → ℕ) :
    ∏ v, markTerm Γ m (conifoldWeight t α) x t κ v =
      (∏ i, algebraMap ℂ _ (∏ l, α l) * Ring.inverse (algebraMap ℂ _ (x i) +
        (markBundle Γ m t (i.castAdd n)).eulerClass (two_lt_numPoints Γ m))) *
      ∏ y, (-(markBundle Γ m t (y.natAdd h)).eulerClass (two_lt_numPoints Γ m)) ^ κ y := by
  have h1 (v : Fin a ⊕ Fin b) : markTerm Γ m (conifoldWeight t α) x t κ v =
      (∏ i with .inl (Γ.leg i) = v, algebraMap ℂ _ (∏ l, α l) * Ring.inverse (algebraMap ℂ _ (x i) +
        (markBundle Γ m t (i.castAdd n)).eulerClass (two_lt_numPoints Γ m))) *
      ∏ y with m y = v,
        (-(markBundle Γ m t (y.natAdd h)).eulerClass (two_lt_numPoints Γ m)) ^ κ y :=
    congrArg (· * _) (prod_congr rfl fun i hi => by rw [← (mem_filter.1 hi).2]; rfl)
  rw [prod_congr rfl fun v _ => h1 v, prod_mul_distrib]
  exact congrArg₂ (· * ·) (prod_fiberwise univ (fun i => Sum.inl (Γ.leg i)) _)
    (prod_fiberwise univ m _)

/-- The **integrand of the virtual localisation formula** on the space of the fixed maps with a
numbered graph: `e(H¹(C, f^*TX)) e(Aut C) / (e(H⁰(C, f^*TX)) e(Def C))`, where `H⁰`, `Def` and `Aut`
stand for the parts that the torus moves, times the powers `κ` of the cotangent line classes at the
`n` marked points.  The part of `H¹` that it does not move gives the virtual class.  At the first
`h` marked points discs are joined to `C`, whose tangent lines there have the weights `x`.  For such
a node there is the Euler class of the tangent space of `X` at `0`, on whose vectors the sections
agree, over that of the smoothing of the node. -/
def graphClass (t : ℂ) (α : Fin 3 → ℂ) (κ : Fin n → ℕ) :
    evenRing (∀ v, Moduli (Γ.genus v) (numPoints Γ m v)) :=
  have hg := two_lt_numPoints Γ m
  (conifoldObstructions Γ m t α).eulerClass hg * (autBundle Γ m t).eulerClass hg *
    Ring.inverse ((conifoldSections Γ m t α).moving.eulerClass hg *
      (defBundle Γ m t).eulerClass hg) *
    ((∏ i, algebraMap ℂ _ (∏ l, α l) * Ring.inverse
      (algebraMap ℂ _ (x i) + (markBundle Γ m t (i.castAdd n)).eulerClass hg)) *
      ∏ y, (-(markBundle Γ m t (y.natAdd h)).eulerClass hg) ^ κ y)

variable {Γ m} in
/-- The **integral over the fixed maps** with a numbered graph is that of the powers of the
cotangent line classes over the Euler class of the virtual normal bundle.  A map with this graph has
the automorphisms of the covers besides those of the curves at the vertices. -/
theorem integral_eq_graphClass (hpt : ∀ v, IsPoint Γ m v → ∃ s, slotVertex Γ m (.inl s) = v) {t : ℂ}
    (ht : t ≠ 0) {α : Fin 3 → ℂ} (hα : α 0 = t)
    (hW : e = 0 → ∀ (v : Fin a ⊕ Fin b) i, conifoldWeight t α v i ≠ 0) (hx : ∀ i, x i ≠ 0)
    (κ : Fin n → ℕ) :
    FixedLocus.integral (fun i => Γ.genus (finSumFinEquiv.symm i))
      (fun i => conifoldWeight t α (finSumFinEquiv.symm i))
      (fun j s => (finSumFinEquiv (bif s then .inr (Γ.ends j).2 else .inl (Γ.ends j).1), 0))
      (fun _ => ![2, -1, -1]) (fun j => Γ.degree j)
      (fun i => (marksAt m (finSumFinEquiv.symm i)).map κ)
      (fun i => (discsAt Γ (finSumFinEquiv.symm i)).map x) =
    graphIntegral (fun v => Γ.genus v) (numPoints Γ m) (graphClass Γ m x t α κ).1 /
      ∏ k, ((Γ.degree k : ℕ) : ℂ) := by
  have hU := isUnit_eulerClass Γ m ht hα hW
  have h1 := prod_vertexTerm_mul x hpt ht hα hW hx κ
  rw [prod_markTerm] at h1
  have h2 : graphClass Γ m x t α κ = algebraMap ℂ _ (∏ k, coverClass (α 0) α ![2, -1, -1]
      (Γ.degree k)) * ∏ v, atVertex Γ m v (vertexTerm (Γ.genus v) (numPoints Γ m v)
        (conifoldWeight t α v) (weightsAt Γ (conifoldWeight t α) x v) ((marksAt m v).map κ)) := by
    have h3 := Ring.mul_inverse_cancel _ hU
    rw [graphClass]
    linear_combination algebraMap ℂ _ (∏ k, coverClass (α 0) α ![2, -1, -1] (Γ.degree k)) *
      (∏ v, atVertex Γ m v (vertexTerm (Γ.genus v) (numPoints Γ m v) (conifoldWeight t α v)
        (weightsAt Γ (conifoldWeight t α) x v) ((marksAt m v).map κ))) * h3 -
      Ring.inverse ((conifoldSections Γ m t α).moving.eulerClass (two_lt_numPoints Γ m) *
        (defBundle Γ m t).eulerClass (two_lt_numPoints Γ m)) * h1
  refine (integral_eq_graphIntegral (conifoldWeight t α) x hpt κ).trans (congrArg (· / _) ?_)
  rw [h2, ← Algebra.smul_def, Subalgebra.coe_smul, map_smul]
  rfl

end GromovWitten.FixedMaps
