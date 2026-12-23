import Canon.Lemmas.Jacobi.GaussianParts.GlueSteps
import Canon.Lemmas.Jacobi.GaussianParts.TwoColours

/-!
# Wheels elements under a diagonal change of the weights and under proportional rows

Changing the weight of a colour to itself takes an exponential of `θ` out of the pairing of a
wheels element at that colour, and a colour whose row is a multiple of that of another colour may
be replaced by the other with its wheels element scaled.

## Main results

* `Jacobi.GaussianParts.pairingSeries_congr`: only the weights at the colours present matter.
* `Jacobi.GaussianParts.strutPairing_component_wheelsColour_mul_self`: the diagonal weight.
* `Jacobi.GaussianParts.pairingSeries_wheelsColour_mul_of_row`: the proportional rows.
-/

noncomputable section

namespace Jacobi

namespace GaussianParts

open Diagram TangleSpace TangleDiagram GradedCompletion

variable {k : Type*} [Field k] [CharZero k] {q : ℕ} {A A' : Matrix (Colour q) (Colour q) k}

omit [CharZero k] in
/-- Gluing through struts sees the weights at the colours of the legs alone. -/
theorem glueThroughStruts_congr {L : Type} [Fintype L] [DecidableEq L] {col : L → Colour q}
    (h : ∀ l l', A (col l) (col l') = A' (col l) (col l')) :
    glueThroughStruts A col = glueThroughStruts A' col := by
  simp only [glueThroughStruts, h]

/-- Only the weights at the colours present matter. -/
theorem pairingSeries_congr {S : Set (Colour q)}
    {P : GradedCompletion (degreePart k (colourKinds q))}
    (hP : ∀ d, component _ d P ∈ strutlessPart k S d)
    (h : ∀ c ∈ S, ∀ c' ∈ S, A c c' = A' c c') : pairingSeries A P = pairingSeries A' P := by
  refine GradedCompletion.ext fun n => ?_
  rw [component_pairingSeries_of_mem A hP, component_pairingSeries_of_mem A' hP]
  have hmem := hP (2 * n)
  generalize component _ (2 * n) P = x at hmem ⊢
  induction hmem using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, -, -, hS, rfl⟩ := hx
    rw [of_eq_openClass, strutPairing_openClass_cls, strutPairing_openClass_cls,
      glueThroughStruts_congr fun l l' => h _ (hS l) _ (hS l')]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
  | smul r a _ ha => rw [map_smul, map_smul, ha]

/-- A wheels term beside a diagram without struts, as a gluing with that diagram. -/
theorem strutPairing_component_wheelsColour_mul_of (u : Colour q) (i : ℕ)
    {D : TangleDiagram (Colour q)} (hD : D.graph.LegsOnVertices) :
    strutPairing A (component _ i (wheelsColour k u) * of k _ D) =
      glueWith A u D.site (D.graph.cls k)
        (component (FullOpenSpace.degreePart k) i (FullOpenSpace.wheels k)) := by
  have h := glueWith_mul_ofOpen (A := A) (w := u) hD 1
    (OpenSpace.component_wheelsElement_mem_wheelsSpan k i)
  rw [FullOpenSpace.ofSpace_empty_one, one_mul, one_mul,
    FullOpenSpace.ofOpen_component_wheelsElement, ← component_wheelsColour] at h
  exact h.symm

variable {u : Colour q} {δ : k}

/-- A change of the weight of `u` to itself glues the legs at `u` to one another. -/
theorem glueWith_cls_diagonal (hA : A.IsSymm) (hA' : A'.IsSymm) (hu : A u u = A' u u + δ)
    (hne : ∀ c c', (c ≠ u ∨ c' ≠ u) → A c c' = A' c c') {LG VG : Type} [Fintype LG]
    [DecidableEq LG] [Fintype VG] [DecidableEq VG] {G : Diagram VG LG} (hG : G.LegsOnVertices)
    {col : LG → Colour q} (hcol : ∀ l, col l ≠ u) {V L : Type} [Fintype V] [DecidableEq V]
    [Fintype L] [DecidableEq L] {D : Diagram V L} (hD : D.LegsOnVertices) :
    glueWith A u col (G.cls k) (FullOpenSpace.cls k D) =
      glueWith A' u col (G.cls k) (selfGlue (-δ) 1 (FullOpenSpace.cls k D)) := by
  classical
  set cl : L ⊕ LG → Colour q := Sum.elim (fun _ : L => u) col with hcl
  let w₁ : Sym2 (L ⊕ LG) → k := fun z => if ∀ x ∈ z, x.isLeft then -δ else 0
  let w₂ : Sym2 (L ⊕ LG) → k := symEntry (-A') cl
  have hW : symEntry (-A) cl = fun z => w₁ z + w₂ z := funext fun z => by
    induction z using Sym2.ind with
    | _ a b =>
      refine (symEntry_mk hA.neg cl a b).trans ?_
      change -A (cl a) (cl b) = w₁ s(a, b) + symEntry (-A') cl s(a, b)
      rw [symEntry_mk hA'.neg, Matrix.neg_apply]
      rcases a with a | a <;> rcases b with b | b <;> simp only [w₁, cl, Sum.elim_inl, Sum.elim_inr]
      · rw [if_pos (by simp), hu]
        ring
      · rw [if_neg (by simp), hne _ _ (Or.inr (hcol b)), zero_add]
      · rw [if_neg (by simp), hne _ _ (Or.inl (hcol a)), zero_add]
      · rw [if_neg (by simp), hne _ _ (Or.inl (hcol a)), zero_add]
  rw [← FullOpenSpace.ofSpace_cls, glueWith_ofSpace, Space.union_cls_cls, ← pairSum_symEntry, hW,
    pairSum_two_stage (hD.sum hG) w₁ w₂, selfGlue_ofSpace, selfGlueAt_cls hD]
  simp only [map_sum, map_smul]
  refine (Fintype.sum_of_injective (fun m => sumPairs m (noPairs LG)) (fun a b h =>
    Subtype.ext (funext fun l => Sum.inl_injective
      (congrFun (congrArg Subtype.val h) (Sum.inl l)))) _ _ (fun m hm => ?_) fun m => ?_).symm
  · suffices h : pairWeight w₁ m.1 = 0 by rw [h, zero_smul]
    by_contra hw
    apply hm
    have hleft : ∀ x, m.1 x ≠ x → x.isLeft ∧ (m.1 x).isLeft := fun x hx => by_contra fun h =>
      hw (pairWeight_eq_zero w₁ m hx (if_neg fun h' =>
        h ⟨h' x (Sym2.mem_mk_left _ _), h' _ (Sym2.mem_mk_right _ _)⟩))
    have hl : ∀ l, ∃ l', m.1 (Sum.inl l) = Sum.inl l' := fun l => by
      by_cases hx : m.1 (Sum.inl l) = Sum.inl l
      · exact ⟨l, hx⟩
      · exact Sum.isLeft_iff.mp (hleft _ hx).2
    choose f hf using hl
    refine ⟨⟨f, fun l => Sum.inl_injective (by rw [← hf, ← hf, m.2])⟩,
      Subtype.ext (funext fun x => ?_)⟩
    rcases x with l | y
    · exact (hf l).symm
    · exact (by_contra fun h => Bool.false_ne_true (hleft _ (Ne.symm h)).1 : Sum.inr y = _)
  · have hpw : pairWeight w₁ (sumPairs m (noPairs LG)).1 = (-δ) ^ (movedPairs m.1).card := by
      rw [pairWeight_sumPairs]
      have h0 : movedPairs (noPairs LG).1 = ∅ := by simp [movedPairs, noPairs]
      simp only [pairWeight, h0, Finset.prod_empty, mul_one]
      refine (Finset.prod_congr rfl fun z _ => ?_).trans (Finset.prod_const _)
      induction z using Sym2.ind with
      | _ a b => exact if_pos (by simp)
    rw [hpw, one_pow, mul_one]
    congr 1
    have hg : ((D.sum G).glue (sumPairs m (noPairs LG)).1
        ((D.sum G).glueValid_of_involutive (sumPairs m (noPairs LG)).2)).cls k =
        Space.relabelLegs k (sumPairsFixed m (noPairs LG))
          (Space.relabelLegs k (Equiv.sumCongr (Equiv.refl _) (noPairsFree LG))
            (((D.glue m.1 (D.glueValid_of_involutive m.2)).sum G).cls k)) := by
      rw [glue_sumPairs, glue_noPairs, Space.relabelLegs_cls, Space.relabelLegs_cls,
        ← Diagram.map_refl (D.glue m.1 _), Diagram.sum_map]
      simp only [Diagram.relabelLegs, Diagram.map_map]
      congr 2
      ext (⟨v | v, i⟩ | (l | l)) <;> rfl
    rw [hg, pairSum_relabelLegs _ (fun z => w₂ (Sym2.map Subtype.val (Sym2.map
        (sumPairsFixed m (noPairs LG)) z))) _ (fun z => rfl),
      pairSum_relabelLegs _ (fun z => w₂ (Sym2.map (Sum.map Subtype.val id) z)) _ (fun z => by
        induction z using Sym2.ind with
        | _ a b => rcases a with a | a <;> rcases b with b | b <;> rfl),
      ← FullOpenSpace.ofSpace_cls, glueWith_ofSpace, Space.union_cls_cls, ← pairSum_symEntry]
    refine congrArg (fun v => pairSum v _) (funext fun z => ?_)
    induction z using Sym2.ind with
    | _ a b =>
      refine (symEntry_mk hA'.neg _ _ _).trans (Eq.trans ?_ (symEntry_mk hA'.neg cl _ _).symm)
      rcases a with a | a <;> rcases b with b | b <;> rfl

/-- **A change of the weight of a colour to itself** at a wheels element. -/
theorem strutPairing_component_wheelsColour_mul_self (hA : A.IsSymm) (hA' : A'.IsSymm)
    (hu : A u u = A' u u + δ) (hne : ∀ c c', (c ≠ u ∨ c' ≠ u) → A c c' = A' c c')
    {S : Set (Colour q)} (huS : u ∉ S) {T : TangleSpace k (colourKinds q)} {e : ℕ}
    (hT : T ∈ strutlessPart k S e) (i : ℕ) :
    strutPairing A (component _ i (wheelsColour k u) * T) =
      ∑ s ∈ Finset.range (i / 2 + 1), ((-δ) ^ s / ((48 : k) ^ s * (s.factorial : k))) •
        (Diagram.theta.cls k ^ s *
          strutPairing A' (component _ (i - 2 * s) (wheelsColour k u) * T)) := by
  induction hT using Submodule.span_induction with
  | mem T hT =>
    obtain ⟨D, hD, -, hS, rfl⟩ := hT
    have hcol : ∀ l, D.site l ≠ u := fun l h => huS (h ▸ hS l)
    have key : ∀ x ∈ FullOpenSpace.wheelsPart k i, glueWith A u D.site (D.graph.cls k) x =
        glueWith A' u D.site (D.graph.cls k) (selfGlue (-δ) 1 x) := fun x hx => by
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨C, hC, rfl⟩ := hx
        rw [← FullOpenSpace.cls_fin]
        exact glueWith_cls_diagonal hA hA' hu hne hD hcol hC
      | zero => simp
      | add a b _ _ ha hb => simp only [map_add, ha, hb]
      | smul r a _ ha => simp only [map_smul, ha]
    rw [strutPairing_component_wheelsColour_mul_of u i hD,
      key _ (FullOpenSpace.component_wheels_mem k i), selfGlue_component_wheels, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, one_pow, mul_one, mul_comm _ (FullOpenSpace.ofSpace k Empty _),
      ← FullOpenSpace.ofOpen_component_wheelsElement,
      glueWith_mul_ofOpen hD _ (OpenSpace.component_wheelsElement_mem_wheelsSpan k _),
      component_wheelsColour]
  | zero => simp
  | add a b _ _ ha hb => simp only [mul_add, map_add, ha, hb, smul_add, Finset.sum_add_distrib]
  | smul r a _ ha => simp only [mul_smul_comm, map_smul, ha, Finset.smul_sum, smul_comm r]

/-- A colour whose row is a multiple of another row is replaced by it. -/
theorem glueWith_cls_of_row (hA : A.IsSymm) {u w : Colour q} {r : k}
    (hr : ∀ c, A u c = r * A w c) {LG VG : Type} [Fintype LG] [DecidableEq LG] [Fintype VG]
    [DecidableEq VG] (G : Diagram VG LG) {col : LG → Colour q} (hcol : ∀ l, col l ≠ u)
    {n : ℕ} (D : Diagram (Fin n) (Fin n)) :
    glueWith A u col (G.cls k) (FullOpenSpace.cls k D) =
      r ^ n • glueWith A w col (G.cls k) (FullOpenSpace.cls k D) := by
  classical
  set U : Matrix (Colour q) (Colour q) k :=
    Matrix.of fun c d => if c = u then (if d = w then r else 0) else if d = c then 1 else 0
  have hU : U * A * Matrix.transpose U = A := by
    ext c d
    have h1 : ∀ c d, (U * A) c d = A c d := fun c d => by
      rw [Matrix.mul_apply]
      by_cases hc : c = u
      · simp [U, hc, hr, ite_mul]
      · simp [U, hc, ite_mul]
    rw [Matrix.mul_apply]
    by_cases hd : d = u
    · simp only [h1, Matrix.transpose_apply, U, Matrix.of_apply, if_pos hd, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [hd, hA.apply u c, hA.apply w c, hr, mul_comm]
    · simp [h1, U, hd, mul_ite]
  rw [← FullOpenSpace.ofSpace_cls, glueWith_ofSpace, glueWith_ofSpace]
  set f : Fin n ⊕ LG → Colour q := Sum.elim (fun _ => w) col with hf
  conv_lhs => rw [← hU, glueThroughStruts_subst]
  rw [Finset.sum_eq_single f (fun b _ hb => ?_) (fun h => absurd (Finset.mem_univ f) h)]
  · congr 1
    rw [Fintype.prod_sum_type]
    simp [U, f, hcol]
  · obtain ⟨l, hl⟩ := Function.ne_iff.mp hb
    rw [Finset.prod_eq_zero (Finset.mem_univ l) ?_, zero_smul]
    rcases l with l | l
    · simp [U, f] at hl ⊢
      exact fun h => absurd h hl
    · simp [U, f, hcol] at hl ⊢
      exact hl

/-- A wheels element at a colour whose row is a multiple of the row of another. -/
theorem pairingSeries_wheelsColour_mul_of_row (hA : A.IsSymm) {u w : Colour q} {r : k}
    (hr : ∀ c, A u c = r * A w c) {S : Set (Colour q)} (huS : u ∉ S)
    {R : GradedCompletion (degreePart k (colourKinds q))}
    (hR : ∀ d, component _ d R ∈ strutlessPart k S d) :
    pairingSeries A (wheelsColour k u * R) = pairingSeries A (scaledWheelsColour r w * R) := by
  have hterm : ∀ (i : ℕ) {e : ℕ} {T}, T ∈ strutlessPart k S e →
      strutPairing A (component _ i (wheelsColour k u) * T) =
        strutPairing A (component _ i (scaledWheelsColour r w) * T) := by
    intro i e T hT
    rw [component_scaledWheelsColour, smul_mul_assoc, map_smul]
    induction hT using Submodule.span_induction with
    | mem T hT =>
      obtain ⟨D, hD, -, hS, rfl⟩ := hT
      rw [strutPairing_component_wheelsColour_mul_of u i hD,
        strutPairing_component_wheelsColour_mul_of w i hD]
      have hx := FullOpenSpace.component_wheels_mem k i
      generalize component (FullOpenSpace.degreePart k) i (FullOpenSpace.wheels k) = x at hx ⊢
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨C, -, rfl⟩ := hx
        rw [← FullOpenSpace.cls_fin]
        exact glueWith_cls_of_row hA hr _ (fun l h => huS (by rw [← h]; exact hS l)) C
      | zero => simp
      | add a b _ _ ha hb => rw [map_add, map_add, ha, hb, smul_add]
      | smul t a _ ha => rw [map_smul, map_smul, ha, smul_comm]
    | zero => simp
    | add a b _ _ ha hb => simp only [mul_add, map_add, ha, hb, smul_add]
    | smul t a _ ha => simp only [mul_smul_comm, map_smul, ha, smul_comm t]
  have hmem : ∀ {X : GradedCompletion (degreePart k (colourKinds q))} {c : Colour q},
      (∀ d, component _ d X ∈ strutlessPart k {c} d) →
      ∀ d, component _ d (X * R) ∈ strutlessPart k (insert c S) d := fun {X c} hX d => by
    rw [component_mul]
    refine Submodule.sum_mem _ fun x hx => ?_
    rw [← Finset.mem_antidiagonal.mp hx]
    exact mul_mem_strutlessPart (strutlessPart_mono (by simp) _ (hX x.1))
      (strutlessPart_mono (Set.subset_insert c S) _ (hR x.2))
  refine GradedCompletion.ext fun n => ?_
  rw [component_pairingSeries_of_mem A (hmem (component_wheelsColour_mem u)),
    component_pairingSeries_of_mem A (hmem (component_scaledWheelsColour_mem r w)),
    component_mul, component_mul, map_sum, map_sum]
  exact Finset.sum_congr rfl fun x _ => hterm _ (hR _)

/-- **A change of the weight of a colour to itself** takes an exponential of `θ` out. -/
theorem pairingSeries_wheelsColour_mul_self (hA : A.IsSymm) (hA' : A'.IsSymm)
    (hu : A u u = A' u u + δ) (hne : ∀ c c', (c ≠ u ∨ c' ≠ u) → A c c' = A' c c')
    {S : Set (Colour q)} (huS : u ∉ S) {R : GradedCompletion (degreePart k (colourKinds q))}
    (hR : ∀ d, component _ d R ∈ strutlessPart k S d) (E : Space.Completed k)
    (hE : ∀ s, component (Space.degreePart k) s E =
      ((-δ) ^ s / ((48 : k) ^ s * (s.factorial : k))) • Diagram.theta.cls k ^ s) :
    pairingSeries A (wheelsColour k u * R) = E * pairingSeries A' (wheelsColour k u * R) := by
  have hP := component_wheelsColour_mul_mem (c := u) hR
  refine GradedCompletion.ext fun n => ?_
  rw [component_mul, component_pairingSeries_of_mem A hP, component_mul, map_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [strutPairing_component_wheelsColour_mul_self hA hA' hu hne huS (hR _), hE,
    component_pairingSeries_of_mem A' hP, component_mul, map_sum, smul_mul_assoc, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => (⟨(x.2, n - x.2), (x.1 - 2 * x.2, 2 * n - x.1)⟩ :
      (_ : ℕ × ℕ) × (ℕ × ℕ))) (fun y _ => (⟨y.2.1 + 2 * y.1.1, y.1.1⟩ : (_ : ℕ) × ℕ))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i, s⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at h ⊢
    omega
  · rintro ⟨⟨s, m⟩, a, b⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at h ⊢
    omega
  · rintro ⟨i, s⟩ h
    simp only [Finset.mem_sigma, Finset.mem_range] at h
    simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
    omega
  · rintro ⟨⟨s, m⟩, a, b⟩ h
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h
    simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq, true_and]
    omega
  · rintro ⟨i, s⟩ h
    rfl

end GaussianParts

end Jacobi

end
