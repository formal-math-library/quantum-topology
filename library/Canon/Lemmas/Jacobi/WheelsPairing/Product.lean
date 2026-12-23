import Canon.Aarhus.LensPairing
import Canon.Lemmas.Aarhus.ThetaExp
import Canon.Lemmas.Jacobi.Wheeling.WheelingValues
import Canon.Lemmas.Jacobi.WheelsPairing.Step

/-!
# The pairing of a product of wheels elements

For wheels elements at colours whose struts form a forest, in the order of the factors, the
pairing is the product of an exponential of the theta graph for every factor and of the pairing
of two wheels elements for every pair of factors.

## Main results

* `Jacobi.component_wheelsPairing`: the pairing of two wheels elements, term by term.
* `Aarhus.pairingSeries_prod_wheelsColour`: the pairing of a product of wheels elements.
* `Aarhus.pairingSeries_wheelsColour_sq`, `Aarhus.pairingSeries_wheelsColour_sq_mul`: two
  repeated colours.
-/

noncomputable section

namespace Jacobi

open TangleSpace GaussianParts GradedCompletion Diagram

variable {k : Type*} [Field k] [CharZero k] {q : ℕ}

/-- The term of degree zero of the wheels element paired with itself is the empty graph. -/
theorem FullOpenSpace.wheelsNorm_zero : FullOpenSpace.wheelsNorm k 0 = 1 := by
  rw [FullOpenSpace.wheelsNorm, FullOpenSpace.component_zero_wheels, FullOpenSpace.diffOp_one,
    ← FullOpenSpace.ofSpace_empty_one, FullOpenSpace.closedPart_ofSpace]

/-- The term of degree zero of the wheels element at a colour is the empty diagram. -/
theorem component_zero_wheelsColour (c : Colour q) :
    component _ 0 (wheelsColour k c) = 1 := by
  rw [component_wheelsColour, component_zero_wheelsElement, OpenSpace.one_def,
    colouredOpenAlgebra.one_def, union_of_of]
  exact (of_iso (TangleDiagram.iso_empty_unionAt c (TangleDiagram.empty (Colour q)))).symm

/-- The empty diagram pairs to the empty graph. -/
theorem strutPairing_one_eq (A : Matrix (Colour q) (Colour q) k) : strutPairing A 1 = 1 := by
  rw [colouredOpenAlgebra.one_def, of_eq_openClass, strutPairing_openClass_cls,
    if_pos (TangleDiagram.empty (Colour q)).linked_leg, glueThroughStruts_eq_sum]
  have : IsEmpty (TangleDiagram.empty (Colour q)).L := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty (TangleDiagram.empty (Colour q)).V := inferInstanceAs (IsEmpty Empty)
  rw [Fintype.sum_subsingleton _ (noPairs _), closeUp_of_isEmpty, Space.relabelLegs_cls,
    Space.one_def]
  have h : pairWeight (symEntry (-A) (TangleDiagram.empty (Colour q)).site)
      (noPairs (TangleDiagram.empty (Colour q)).L).1 = 1 := by
    simp [pairWeight, movedPairs, noPairs]
  rw [h, one_smul, ← Diagram.cls_relabel _ (Equiv.equivOfIsEmpty
    (TangleDiagram.empty (Colour q)).V (Fin 0))]
  exact congrArg (Diagram.cls k) (Diagram.eq_of_isEmpty _ _)

variable {A : Matrix (Colour q) (Colour q) k} {u w : Colour q}

/-- The step when `u` is joined to no colour of the rest: only the struts at `u` occur. -/
theorem strutPairing_component_wheelsColour_mul_single (hA : A.IsSymm) {S : Set (Colour q)}
    (hu : ∀ c ∈ S, A u c = 0) {T : TangleSpace k (colourKinds q)} {e : ℕ}
    (hT : T ∈ strutlessPart k S e) (i : ℕ) :
    strutPairing A (component _ i (wheelsColour k u) * T) =
      ∑ s ∈ Finset.range (i / 2 + 1), if i = 2 * s then
        ((-A u u) ^ s / ((48 : k) ^ s * (s.factorial : k))) •
          (Diagram.theta.cls k ^ s * strutPairing A T) else 0 := by
  have h := strutPairing_component_wheelsColour_mul (w := u) hA hu hT i 0
  rw [component_zero_wheelsColour, one_mul] at h
  refine h.trans (Finset.sum_congr rfl fun s hs => ?_)
  have hs' : 2 * s ≤ i := by
    have := Finset.mem_range.mp hs
    omega
  by_cases hi : i = 2 * s
  · subst hi
    rw [if_pos (by omega), if_pos rfl, Nat.sub_self, pow_zero, mul_one, Nat.sub_self,
      component_zero_wheelsColour, one_mul, FullOpenSpace.wheelsNorm_zero, mul_one]
  · rw [if_neg (by omega), if_neg hi]

/-- **The pairing of two wheels elements**, term by term. -/
theorem component_wheelsPairing (t : k) (n : ℕ) :
    component (Space.degreePart k) n (wheelsPairing k t) =
      (-t) ^ n • FullOpenSpace.wheelsNorm k n := by
  set A : Matrix (Colour 2) (Colour 2) k := !![0, t; t, 0]
  have hA : A.IsSymm := Matrix.IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl
  have hP : ∀ d, component _ d (wheelsColour k (0 : Colour 2) * wheelsColour k (1 : Colour 2)) ∈
      strutlessPart k {c | c ∈ [(0 : Colour 2), 1]} d := fun d => by
    simpa using component_prod_wheelsColour_mem (k := k) [(0 : Colour 2), 1] d
  rw [wheelsPairing, component_pairingSeries_of_mem A hP, component_mul, map_sum]
  have hone : ∀ j, strutPairing A (component _ j (wheelsColour k (1 : Colour 2))) =
      if j = 0 then 1 else 0 := fun j => by
    have h := strutPairing_component_wheelsColour_mul_single (u := (1 : Colour 2)) hA
      (S := ∅) (by simp) (one_mem_strutlessPart ∅) j
    rw [mul_one, strutPairing_one_eq] at h
    rw [h]
    split_ifs with hj
    · subst hj
      simp
    · refine Finset.sum_eq_zero fun s _ => ?_
      split_ifs with hs
      · rcases s with - | s
        · omega
        · simp [A]
      · rfl
  have hterm : ∀ p : ℕ × ℕ, strutPairing A (component _ p.1 (wheelsColour k (0 : Colour 2)) *
      component _ p.2 (wheelsColour k (1 : Colour 2))) =
      if p.1 = p.2 then (-t) ^ p.1 • FullOpenSpace.wheelsNorm k p.1 else 0 := fun p => by
    have h := strutPairing_component_wheelsColour_mul (u := (0 : Colour 2)) (w := (1 : Colour 2))
      hA (S := ∅) (by simp) (one_mem_strutlessPart ∅) p.1 p.2
    simp only [mul_one] at h
    rw [h, Finset.sum_eq_single 0 (fun s _ hs => ?_) (fun h0 => absurd (Finset.mem_range.mpr
      (Nat.succ_pos _)) h0)]
    · simp only [mul_zero, Nat.sub_zero, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one,
        div_one, hone]
      by_cases hp : p.1 = p.2
      · simp [hp, A]
      · rw [if_neg hp]
        split_ifs with h1 h2
        · omega
        · simp
        · rfl
    · split_ifs
      · simp [A, hs]
      · rfl
  rw [Finset.sum_congr rfl fun p _ => hterm p, Finset.sum_eq_single (n, n)]
  · rw [if_pos rfl]
  · intro p hp hne
    refine if_neg fun e => hne (Prod.ext ?_ ?_) <;>
      have := Finset.mem_antidiagonal.mp hp <;> simp only <;> omega
  · exact fun h => absurd (Finset.mem_antidiagonal.mpr (by omega)) h

/-- Two wheels elements that no strut joins pair to one. -/
theorem wheelsPairing_zero_eq_one : wheelsPairing k (0 : k) = 1 := by
  refine GradedCompletion.ext fun n => ?_
  rw [component_wheelsPairing, neg_zero, component_one]
  rcases n with - | n <;> simp [FullOpenSpace.wheelsNorm_zero]

/-- The terms of a wheels element times a strutless series are strutless. -/
theorem component_wheelsColour_mul_mem {c : Colour q} {S : Set (Colour q)}
    {R : GradedCompletion (TangleSpace.degreePart k (colourKinds q))}
    (hR : ∀ d, component _ d R ∈ strutlessPart k S d) (d : ℕ) :
    component _ d (wheelsColour k c * R) ∈ strutlessPart k (insert c S) d := by
  rw [component_mul]
  refine Submodule.sum_mem _ fun p hp => ?_
  rw [← Finset.mem_antidiagonal.mp hp]
  exact mul_mem_strutlessPart
    (strutlessPart_mono (by simp) _ (component_wheelsColour_mem c p.1))
    (strutlessPart_mono (Set.subset_insert c S) _ (hR p.2))

/-- **The step for series**: `E` is the exponential of `-A u u / 48` times `θ`, and the rest is
any strutless series with no leg at a colour joined to `u`. -/
theorem pairingSeries_wheelsColour_mul (hA : A.IsSymm) {S : Set (Colour q)}
    {R : GradedCompletion (TangleSpace.degreePart k (colourKinds q))}
    (hR : ∀ d, component _ d R ∈ strutlessPart k S d)
    (hu : ∀ c ∈ S, A u c = 0) (E : Space.Completed k)
    (hE : ∀ s, component (Space.degreePart k) s E =
      ((-A u u) ^ s / ((48 : k) ^ s * (s.factorial : k))) • Diagram.theta.cls k ^ s) :
    pairingSeries A (wheelsColour k u * (wheelsColour k w * R)) =
      E * (wheelsPairing k (A u w) * pairingSeries A (wheelsColour k w * R)) := by
  classical
  have h₁ : ∀ d, component _ d (wheelsColour k w * R) ∈ strutlessPart k (insert w S) d :=
    component_wheelsColour_mul_mem hR
  have h₂ : ∀ d, component _ d (wheelsColour k u * (wheelsColour k w * R)) ∈
      strutlessPart k (insert u (insert w S)) d :=
    component_wheelsColour_mul_mem h₁
  refine GradedCompletion.ext fun n => ?_
  rw [component_pairingSeries_of_mem A h₂, component_mul, component_mul, map_sum]
  simp only [component_mul, Finset.mul_sum, map_sum, hE, component_wheelsPairing,
    component_pairingSeries_of_mem A h₁]
  simp only [strutPairing_component_wheelsColour_mul hA hu (hR _), ← Finset.sum_filter,
    smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij'
    (fun x _ => ⟨⟨(x.2, n - x.2), x.1.1.1 - 2 * x.2, n - x.2 - (x.1.1.1 - 2 * x.2)⟩,
      x.1.2.1 - (x.1.1.1 - 2 * x.2), x.1.2.2⟩)
    (fun y _ => ⟨⟨(2 * y.1.1.1 + y.1.2.1, 2 * n - (2 * y.1.1.1 + y.1.2.1)),
      y.1.2.1 + y.2.1, y.2.2⟩, y.1.1.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨⟨i, r⟩, j, e⟩, s⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_filter,
      Finset.mem_range] at hx ⊢
    omega
  · rintro ⟨⟨⟨s, r⟩, l, m⟩, j, e⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_filter,
      Finset.mem_range] at hy ⊢
    omega
  · rintro ⟨⟨⟨i, r⟩, j, e⟩, s⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_filter,
      Finset.mem_range] at hx
    simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq, and_true]
    omega
  · rintro ⟨⟨⟨s, r⟩, l, m⟩, j, e⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hy
    simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq, and_true, true_and]
    omega
  · rintro ⟨⟨⟨i, r⟩, j, e⟩, s⟩ _
    simp only [mul_assoc]
    congr 1
    ring

/-- The step for series when `u` is joined to no other factor. -/
theorem pairingSeries_wheelsColour_mul_single (hA : A.IsSymm) (cols : List (Colour q))
    (hu : ∀ c ∈ cols, A u c = 0) (E : Space.Completed k)
    (hE : ∀ s, component (Space.degreePart k) s E =
      ((-A u u) ^ s / ((48 : k) ^ s * (s.factorial : k))) • Diagram.theta.cls k ^ s) :
    pairingSeries A (wheelsColour k u * (cols.map (wheelsColour k)).prod) =
      E * pairingSeries A (cols.map (wheelsColour k)).prod := by
  classical
  set R := (cols.map (wheelsColour k)).prod
  have hR : ∀ d, component _ d R ∈ strutlessPart k {c | c ∈ cols} d :=
    component_prod_wheelsColour_mem cols
  have h₁ : ∀ d, component _ d (wheelsColour k u * R) ∈ strutlessPart k {c | c ∈ u :: cols} d := by
    simpa [R] using component_prod_wheelsColour_mem (k := k) (u :: cols)
  refine GradedCompletion.ext fun n => ?_
  rw [component_pairingSeries_of_mem A h₁, component_mul, component_mul, map_sum]
  simp only [hE, component_pairingSeries_of_mem A hR,
    strutPairing_component_wheelsColour_mul_single hA hu (hR _), ← Finset.sum_filter,
    smul_mul_assoc]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => (x.2, n - x.2))
    (fun y _ => ⟨(2 * y.1, 2 * y.2), y.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨i, e⟩, s⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_filter,
      Finset.mem_range] at hx ⊢
    omega
  · rintro ⟨s, m⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_filter,
      Finset.mem_range, and_true] at hy ⊢
    omega
  · rintro ⟨⟨i, e⟩, s⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_filter,
      Finset.mem_range] at hx
    simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq, and_true]
    omega
  · rintro ⟨s, m⟩ hy
    simp only [Finset.mem_antidiagonal] at hy
    simp only [Prod.mk.injEq, true_and]
    omega
  · rintro ⟨⟨i, e⟩, s⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_filter,
      Finset.mem_range] at hx
    obtain rfl : e = 2 * (n - s) := by omega
    rfl

end Jacobi

namespace Aarhus

open Jacobi GradedCompletion

/-- The term of degree `s` of the exponential of `-a / 48` times `θ`. -/
theorem component_thetaExp_neg_div (a : ℂ) (s : ℕ) :
    component (Space.degreePart ℂ) s (thetaExp (-a / 48)) =
      ((-a) ^ s / ((48 : ℂ) ^ s * (s.factorial : ℂ))) • Diagram.theta.cls ℂ ^ s := by
  rw [thetaExp, component_exp_ofHomogeneous_one, smul_pow, smul_smul, map_inv₀, map_natCast,
    inv_mul_eq_div, div_pow, div_div]

/-- The series of coloured open diagrams commute. -/
theorem commute_coloured {m : ℕ}
    (x y : GradedCompletion (TangleSpace.degreePart ℂ (colourKinds m))) : Commute x y :=
  GradedCompletion.ext fun d => by
    rw [component_mul, component_mul, ← Finset.Nat.sum_antidiagonal_swap]
    exact Finset.sum_congr rfl fun i _ => colouredOpenAlgebra.mul_comm ℂ m _ _

/-- The empty product pairs to one. -/
theorem pairingSeries_one {q : ℕ} (A : Matrix (Colour q) (Colour q) ℂ) :
    pairingSeries A 1 = 1 := by
  refine GradedCompletion.ext fun n => ?_
  rw [component_pairingSeries_of_mem A (S := {c | c ∈ ([] : List (Colour q))})
    (fun d => by simpa using component_prod_wheelsColour_mem (k := ℂ) ([] : List (Colour q)) d) n,
    component_one, component_one]
  rcases n with - | n <;> simp [strutPairing_one_eq]

/-- **The pairing of a product of wheels elements.** When every factor is joined by a strut to at
most one later factor, the pairing is the product of an exponential of `θ` for every factor and
of a pairing of two wheels elements for every pair of factors. -/
theorem pairingSeries_prod_wheelsColour {q r : ℕ} (A : Matrix (Colour q) (Colour q) ℂ)
    (hA : A.IsSymm) (col : Fin r → Colour q)
    (hforest : ∀ u v w, u < v → u < w → A (col u) (col v) ≠ 0 → A (col u) (col w) ≠ 0 → v = w) :
    pairingSeries A ((List.finRange r).map fun u => wheelsColour ℂ (col u)).prod =
      (∏ u, thetaExp (-(A (col u) (col u)) / 48)) *
        ∏ u, ∏ v ∈ Finset.Ioi u, wheelsPairing ℂ (A (col u) (col v)) := by
  classical
  induction r with
  | zero => simp [pairingSeries_one]
  | succ r ih =>
    have hlist : ((List.finRange (r + 1)).map fun u => wheelsColour ℂ (col u)) =
        wheelsColour ℂ (col 0) :: ((List.finRange r).map fun u => wheelsColour ℂ (col u.succ)) := by
      simp [List.finRange_succ]
    have ih' := ih (fun u => col u.succ) fun u v w hv hw h h' =>
      Fin.succ_injective _ (hforest u.succ v.succ w.succ (Fin.succ_lt_succ_iff.mpr hv)
        (Fin.succ_lt_succ_iff.mpr hw) h h')
    have hprod : ∀ u : Fin r, ∏ v ∈ Finset.Ioi u.succ, wheelsPairing ℂ (A (col u.succ) (col v)) =
        ∏ v ∈ Finset.Ioi u, wheelsPairing ℂ (A (col u.succ) (col v.succ)) := fun u => by
      rw [← Fin.map_succEmb_Ioi, Finset.prod_map]
      rfl
    rw [hlist, List.prod_cons, Fin.prod_univ_succ, Fin.prod_univ_succ,
      Fin.Ioi_zero_eq_map, Finset.prod_map]
    simp only [hprod, Fin.coe_succEmb]
    rw [mul_mul_mul_comm, ← ih']
    by_cases h : ∃ i : Fin r, A (col 0) (col i.succ) ≠ 0
    · obtain ⟨i, hi⟩ := h
      have hrest : ∀ j, j ≠ i → A (col 0) (col j.succ) = 0 := fun j hj => by_contra fun hne =>
        hj (Fin.succ_injective _ (hforest 0 j.succ i.succ (Fin.succ_pos j) (Fin.succ_pos i) hne hi))
      have hperm := (List.perm_cons_erase (List.mem_finRange i)).map
        fun u => wheelsColour ℂ (col u.succ)
      rw [List.Perm.prod_eq' hperm (List.pairwise_of_forall fun _ _ => commute_coloured _ _),
        List.map_cons, List.prod_cons]
      have hmap : ((List.finRange r).erase i).map (fun u => wheelsColour ℂ (col u.succ)) =
          (((List.finRange r).erase i).map fun u => col u.succ).map (wheelsColour ℂ) :=
        by rw [List.map_map]; rfl
      rw [hmap, pairingSeries_wheelsColour_mul hA
        (component_prod_wheelsColour_mem (((List.finRange r).erase i).map fun u => col u.succ))
        (fun c hc => ?_) _ (component_thetaExp_neg_div _), Finset.prod_eq_single i (fun j _ hj => ?_)
        (fun h' => absurd (Finset.mem_univ i) h'), mul_assoc]
      · rw [hrest j hj, wheelsPairing_zero_eq_one]
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
        exact hrest j ((List.nodup_finRange r).mem_erase_iff.mp hj).1
    · push Not at h
      have hmap : (List.finRange r).map (fun u => wheelsColour ℂ (col u.succ)) =
          ((List.finRange r).map fun u => col u.succ).map (wheelsColour ℂ) :=
        by rw [List.map_map]; rfl
      rw [hmap, pairingSeries_wheelsColour_mul_single hA _ (fun c hc => ?_) _
        (component_thetaExp_neg_div _),
        Finset.prod_eq_one (fun j _ => by rw [h j, wheelsPairing_zero_eq_one]), mul_one]
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hc
      exact h j

/-- Two wheels elements at one colour. -/
theorem pairingSeries_wheelsColour_sq {q : ℕ} (A : Matrix (Colour q) (Colour q) ℂ)
    (hA : A.IsSymm) (c : Colour q) :
    pairingSeries A (wheelsColour ℂ c * wheelsColour ℂ c) =
      thetaExp (-(2 * A c c) / 48) * wheelsPairing ℂ (A c c) := by
  have h := pairingSeries_prod_wheelsColour A hA ![c, c] fun u v w hv hw _ _ => by
    simp only [Fin.lt_def] at hv hw
    exact Fin.ext (by omega)
  have hIoi : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have hIoi' : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, Fin.prod_univ_two, hIoi, hIoi', Finset.prod_singleton,
    Finset.prod_empty] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ,
    Matrix.cons_val_fin_one] at h
  rw [h, ← thetaExp_add]
  congr 2
  ring

/-- Two wheels elements at one colour without struts, and one at a second colour. -/
theorem pairingSeries_wheelsColour_sq_mul {q : ℕ} (A : Matrix (Colour q) (Colour q) ℂ)
    (hA : A.IsSymm) (u v : Colour q) (hu : A u u = 0) :
    pairingSeries A (wheelsColour ℂ u * wheelsColour ℂ u * wheelsColour ℂ v) =
      thetaExp (-(A v v) / 48) * wheelsPairing ℂ (A u v) ^ 2 := by
  have h := pairingSeries_prod_wheelsColour A hA ![u, u, v] fun a b c hb hc h h' => by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
  have hIoi : Finset.Ioi (0 : Fin 3) = {1, 2} := by decide
  have hIoi' : Finset.Ioi (1 : Fin 3) = {2} := by decide
  have hIoi'' : Finset.Ioi (2 : Fin 3) = ∅ := by decide
  simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, Fin.prod_univ_three, hIoi, hIoi', hIoi'', Finset.prod_singleton,
    Finset.prod_empty, Finset.prod_pair (show (1 : Fin 3) ≠ 2 by decide)] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ,
    Matrix.cons_val, Matrix.cons_val_fin_one, hu, neg_zero, zero_div,
    thetaExp_zero, one_mul, wheelsPairing_zero_eq_one] at h
  rw [mul_assoc, h, sq]

end Aarhus

end
