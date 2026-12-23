/-
The Hennings algorithm on a diagram with one more component, drawn apart from the others.
-/
import Canon.Hennings.Bead
import Canon.Hennings.Reading
import Canon.Lemmas.Diagram.ConsKnot
import Canon.Lemmas.Diagram.PresentsLinking
import Canon.Lemmas.Hennings.Bracket
import Canon.Lemmas.Hopf.RibbonCurl
import Canon.Lemmas.ReshetikhinTuraev.SplitKink

/-!
# The Hennings algorithm and a separate new component

Let a knot diagram with one crossing be drawn apart from a link diagram
(`Diagram.PlaneDiagram.consKnot`).

* `Hennings.IsRotationalGaussCode.consKnot`: the rotational Gauss code of the diagram with the
  new component consists of the code of the knot diagram and of the code of the link diagram.
* `Hennings.bracket_cons`: the scalar of such a code is the product of the scalars of the two
  codes.
* `Hennings.posInertia_linkingMatrix_consKnot`, `Hennings.negInertia_linkingMatrix_consKnot`:
  if the diagrams are vertical projections of a knot and of a link, the new component has
  linking number zero with the others, and the linking matrix has the eigenvalues of the linking
  matrix of the link and the framing of the new component.
-/

open scoped Manifold

namespace Hennings

open HopfAlgebra Real Diagram

/-! ### The scalar -/

section Bracket

variable {k : Type*} [CommRing k] {H : Type*} [Ring H] [HopfAlgebra k H] {ι : Type*} {n m : ℕ}

/-- The word of a list of passages through the crossings of the other components, read in the
code with one more crossing, is the word read in the code without it. -/
theorem word_map_succ (G : Hˣ) (s t : ι → H) (p₀ : Bool) (pos : Fin m → Bool)
    (f : Fin (m + 1) → ι) (l : List (Fin m × Bool × ℤ)) :
    word k G s t (Fin.cons p₀ pos : Fin (m + 1) → Bool) f (l.map fun p => (p.1.succ, p.2)) =
      word k G s t pos (fun c => f c.succ) l := by
  simp only [word, ← List.map_reverse, List.map_map]
  congr 1

/-- The word of a list of passages through the new crossing is the word of the same passages
in a code with this crossing alone. -/
theorem word_map_zero (G : Hˣ) (s t : ι → H) (p₀ : Bool) (pos : Fin m → Bool)
    (f : Fin (m + 1) → ι) (l : List (Fin 1 × Bool × ℤ)) :
    word k G s t (Fin.cons p₀ pos : Fin (m + 1) → Bool) f
        (l.map fun p => ((0 : Fin (m + 1)), p.2)) =
      word k G s t (fun _ : Fin 1 => p₀) (fun _ => f 0) l := by
  simp only [word, ← List.map_reverse, List.map_map]
  congr 1

/-- The scalar of a code with one more component, all of whose passages are through one more
crossing that no other component passes, is the product of the scalar of the new component alone
and of the scalar of the others. -/
theorem bracket_cons [Fintype ι] (lam : H →ₗ[k] k) (G : Hˣ) (s t : ι → H) (p₀ : Bool)
    (pos : Fin m → Bool) (W₀ : ℤ) (W : Fin n → ℤ) (l₀ : List (Fin 1 × Bool × ℤ))
    (code : Fin n → List (Fin m × Bool × ℤ)) :
    bracket lam G s t (Fin.cons p₀ pos : Fin (m + 1) → Bool) (Fin.cons W₀ W : Fin (n + 1) → ℤ)
        (Fin.cons (l₀.map fun p => ((0 : Fin (m + 1)), p.2))
          fun i => (code i).map fun p => (p.1.succ, p.2)) =
      bracket lam G s t (fun _ : Fin 1 => p₀) (fun _ : Fin 1 => W₀) (fun _ => l₀) *
        bracket lam G s t pos W code := by
  unfold bracket
  rw [Hopf.sum_fun_fin_one, Finset.sum_mul_sum,
    ← Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (m + 1) => ι) _ _ fun _ => rfl,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun f _ => ?_
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, word_map_succ, word_map_zero, Fin.consEquiv_apply,
    Finset.univ_unique, Finset.prod_singleton]

end Bracket

/-! ### The rotational Gauss code -/

section Code

variable {n m : ℕ}

/-- The passages through a crossing of the other components, among the passages of a component
renumbered for one more crossing: the same numbers of half-turns. -/
theorem sum_filter_map_succ (l : List (Fin m × Bool × ℤ)) (c : Fin m) :
    (((l.map fun p => (p.1.succ, p.2)).filter fun p => p.1 = c.succ).map fun p => p.2.2).sum =
      ((l.filter fun p => p.1 = c).map fun p => p.2.2).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : a.1 = c
    · simp [ha, ih]
    · simp [ha, ih]

/-- A component renumbered for one more crossing does not pass through the new crossing. -/
theorem filter_map_succ_zero (l : List (Fin m × Bool × ℤ)) :
    ((l.map fun p => (p.1.succ, p.2)).filter fun p => p.1 = 0) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [Fin.succ_ne_zero, ih]

/-- The new component does not pass through the crossings of the others. -/
theorem filter_map_zero_succ (l : List (Fin 1 × Bool × ℤ)) (c : Fin m) :
    ((l.map fun p => ((0 : Fin (m + 1)), p.2)).filter fun p => p.1 = c.succ) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [(Fin.succ_ne_zero c).symm, ih]

/-- The passages of the new component through the new crossing: the same numbers of
half-turns as in its own code. -/
theorem sum_filter_map_zero (l : List (Fin 1 × Bool × ℤ)) :
    (((l.map fun p => ((0 : Fin (m + 1)), p.2)).filter fun p => p.1 = 0).map fun p => p.2.2).sum =
      ((l.filter fun p => p.1 = 0).map fun p => p.2.2).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [Subsingleton.elim a.1 0, ih]

/-- The rotational Gauss code of a diagram with one more component, drawn apart from the
others with one crossing: the code of the new component, its crossing being the crossing `0`,
and the codes of the others, their crossings renumbered from `1`. -/
theorem IsRotationalGaussCode.consKnot {E : PlaneDiagram 1} {w : EuclideanSpace ℝ (Fin 2)}
    {D : PlaneDiagram n} (h : ∀ i s t, E 0 s + w ≠ D i t) {b₀ : Fin 1 → ℝ} {pos₀ : Fin 1 → Bool}
    {W₀ : Fin 1 → ℤ} {code₀ : Fin 1 → List (Fin 1 × Bool × ℤ)}
    (hE : IsRotationalGaussCode E b₀ pos₀ W₀ code₀) {b : Fin n → ℝ} {pos : Fin m → Bool}
    {W : Fin n → ℤ} {code : Fin n → List (Fin m × Bool × ℤ)}
    (hD : IsRotationalGaussCode D b pos W code) :
    IsRotationalGaussCode (E.consKnot w D h) (Fin.cons (b₀ 0) b : Fin (n + 1) → ℝ)
      (Fin.cons (pos₀ 0) pos : Fin (m + 1) → Bool) (Fin.cons (W₀ 0) W : Fin (n + 1) → ℤ)
      (Fin.cons ((code₀ 0).map fun p => ((0 : Fin (m + 1)), p.2))
        fun i => (code i).map fun p => (p.1.succ, p.2)) := by
  obtain ⟨θ₀, pt₀, par₀, hθ₀, -, hrange₀, hpar₀, hpos₀⟩ := hE
  obtain ⟨θ, pt, par, hθ, hinj, hrange, hpar, hpos⟩ := hD
  have hE0 : E.crossings = {pt₀ 0} := by rw [← hrange₀, Set.range_unique]; rfl
  have hcr : (E.consKnot w D h).crossings = insert (pt₀ 0 + w) D.crossings := by
    rw [PlaneDiagram.crossings_consKnot, hE0, Set.image_singleton, Set.singleton_union]
  -- the moved crossing of the knot diagram is not a crossing of the given diagram
  have hsep : pt₀ 0 + w ∉ D.crossings := by
    rintro ⟨i, j, s, t, h1, -, -⟩
    have h0 : pt₀ 0 ∈ E.crossings := hE0 ▸ Set.mem_singleton _
    obtain ⟨i', j', s', t', h1', -, -⟩ := h0
    rw [Subsingleton.elim i' 0] at h1'
    exact h i s' s (by rw [h1', h1])
  refine ⟨Fin.cons (θ₀ 0) θ, Fin.cons (pt₀ 0 + w) pt, Fin.cons (par₀ 0) par, ?_, ?_, ?_, ?_, ?_⟩
  · refine Fin.cases ?_ fun i => ?_
    · simp only [Fin.cons_zero]
      refine ⟨⟨(hθ₀ 0).1.1, fun t => ?_⟩, (hθ₀ 0).2⟩
      rw [PlaneDiagram.consKnot_zero, deriv_add_const]
      exact (hθ₀ 0).1.2 t
    · simp only [Fin.cons_succ, PlaneDiagram.consKnot_succ]
      exact hθ i
  · intro c c' hcc
    obtain rfl | ⟨c, rfl⟩ := Fin.eq_zero_or_eq_succ c <;>
      obtain rfl | ⟨c', rfl⟩ := Fin.eq_zero_or_eq_succ c' <;>
      simp only [Fin.cons_zero, Fin.cons_succ] at hcc
    · rfl
    · exact absurd (hcc ▸ hrange ▸ Set.mem_range_self c') hsep
    · exact absurd (hcc ▸ hrange ▸ Set.mem_range_self c) hsep
    · rw [hinj hcc]
  · rw [Fin.range_cons, hrange, hcr]
  · refine Fin.cases ?_ fun i => ?_
    · simp only [Fin.cons_zero]
      refine ⟨(hpar₀ 0).1, fun u => ?_, ?_⟩
      · rw [(hpar₀ 0).2.1 u, hcr, PlaneDiagram.consKnot_zero, hE0]
        simp only [Set.mem_insert_iff, add_left_inj, Set.mem_singleton_iff]
        refine and_congr_right fun _ => and_congr_right fun _ => ⟨Or.inl, ?_⟩
        rintro (h1 | h1)
        · exact h1
        · obtain ⟨i, j, s, t, h1', -, -⟩ := h1
          exact absurd h1'.symm (h i u s)
      · rw [List.forall₂_map_right_iff]
        refine (hpar₀ 0).2.2.imp fun u p hp => ⟨?_, ?_, hp.2.2⟩
        · rw [PlaneDiagram.consKnot_zero]
          simp only [Fin.cons_zero, hp.1, Subsingleton.elim p.1 0]
        · rw [PlaneDiagram.consKnot_isOver_zero]
          exact hp.2.1
    · simp only [Fin.cons_succ, PlaneDiagram.consKnot_succ]
      refine ⟨(hpar i).1, fun u => ?_, ?_⟩
      · rw [(hpar i).2.1 u, hcr]
        refine and_congr_right fun _ => and_congr_right fun _ => ⟨Or.inr, ?_⟩
        rintro (h1 | h1)
        · obtain ⟨i', j', s', t', h1', -, -⟩ := (hE0 ▸ Set.mem_singleton _ : pt₀ 0 ∈ E.crossings)
          rw [Subsingleton.elim i' 0] at h1'
          exact absurd (by rw [h1', h1]) (h i s' u)
        · exact h1
      · rw [List.forall₂_map_right_iff]
        refine (hpar i).2.2.imp fun u p hp => ⟨?_, ?_, hp.2.2⟩
        · simp only [Fin.cons_succ, hp.1]
        · rw [PlaneDiagram.consKnot_isOver_succ]
          exact hp.2.1
  · refine Fin.cases ?_ fun c => ?_
    · have h0 : pt₀ 0 ∈ E.crossings := hE0 ▸ Set.mem_singleton _
      simp only [Fin.cons_zero, Fin.sum_univ_succ, Fin.cons_succ, filter_map_succ_zero,
        sum_filter_map_zero, List.map_nil, List.sum_nil, Finset.sum_const_zero, add_zero,
        PlaneDiagram.localWrithe_consKnot_add E w D h h0]
      simpa using hpos₀ 0
    · have hc : pt c ∈ D.crossings := hrange ▸ Set.mem_range_self c
      simp only [Fin.cons_zero, Fin.sum_univ_succ, Fin.cons_succ, filter_map_zero_succ,
        sum_filter_map_succ, List.map_nil, List.sum_nil, zero_add,
        PlaneDiagram.localWrithe_consKnot E w D h hc]
      exact hpos c

end Code

/-! ### The linking matrix -/

variable {n : ℕ}

/-- The numbers `0, …, n` as the number `0` and the numbers `1, …, n`. -/
def finSuccSumEquiv (n : ℕ) : Fin (n + 1) ≃ Fin 1 ⊕ Fin n where
  toFun := Fin.cases (Sum.inl 0) Sum.inr
  invFun := Sum.elim (fun _ => 0) Fin.succ
  left_inv := by
    refine Fin.cases ?_ fun i => ?_ <;> simp
  right_inv := by
    rintro (j | i)
    · simp [Subsingleton.elim j 0]
    · simp

section Linking

variable {E : PlaneDiagram 1}
  {J : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hE : E.IsProjectionOf J)
  {D : PlaneDiagram n} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  (hD : D.IsProjectionOf K) (a : EuclideanSpace ℝ (Fin 3))
  (h2 : ∀ i s t, E 0 s + vertProj a ≠ D i t) (h3 : ∀ i s t, J 0 s + a ≠ K i t)

include hE hD h2 in
/-- A knot whose vertical projection, moved, does not meet the projection of a link has linking
number zero with every component of the link. -/
theorem linkingNumber_consKnot_zero_succ (j : Fin n) :
    (J.consKnot a K h3).linkingNumber 0 j.succ = 0 := by
  have key := (hE.consKnot hD a h2 h3).two_mul_linkingNumber_eq (i := 0) (j := j.succ)
    (Fin.succ_ne_zero j).symm
  have hempty : (E.consKnot (vertProj a) D h2).crossings ∩
      (Set.range (E.consKnot (vertProj a) D h2 0) ∩
        Set.range (E.consKnot (vertProj a) D h2 j.succ)) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro p ⟨-, ⟨s, hs⟩, ⟨t, ht⟩⟩
    rw [PlaneDiagram.consKnot_zero] at hs
    rw [PlaneDiagram.consKnot_succ] at ht
    exact h2 j s t (hs.trans ht.symm)
  rw [hempty, finsum_mem_empty] at key
  omega

/-- The components of the given link keep their linking numbers when the new component is
added. -/
theorem linkingNumber_consKnot_succ_succ (i j : Fin n) :
    (J.consKnot a K h3).linkingNumber i.succ j.succ = K.linkingNumber i j := by
  conv_rhs => rw [← Knot.Link.sublink_consKnot J a K h3]
  rw [Knot.Link.linkingNumber_sublink]
  rfl

include hE hD h2 in
/-- The linking matrix of the link with the new component, under the splitting of the numbers
of the components into `0` and the others, is the block matrix of the framing of the new
component and of the linking matrix of the given link. -/
theorem linkingMatrix_consKnot (f₀ : ℤ) (f : Fin n → ℤ) (x y : Fin (n + 1)) :
    (J.consKnot a K h3).toSphere.linkingMatrix (Fin.cons f₀ f) x y =
      Matrix.fromBlocks (J.toSphere.linkingMatrix fun _ => f₀) 0 0
        (K.toSphere.linkingMatrix f) (finSuccSumEquiv n x) (finSuccSumEquiv n y) := by
  have h0 : ∀ j : Fin n, (J.consKnot a K h3).toSphere.linkingMatrix (Fin.cons f₀ f) 0 j.succ =
      0 := fun j => by
    rw [Knot.Link.linkingMatrix_apply_of_ne _ _ (Fin.succ_ne_zero j).symm,
      Knot.Link.sphereLinkingNumber_toSphere, linkingNumber_consKnot_zero_succ hE hD a h2 h3]
  obtain rfl | ⟨i, rfl⟩ := Fin.eq_zero_or_eq_succ x <;>
    obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ y
  · simp [finSuccSumEquiv]
  · simpa [finSuccSumEquiv] using h0 j
  · rw [((J.consKnot a K h3).toSphere.linkingMatrix_isSymm _).apply]
    simpa [finSuccSumEquiv] using h0 i
  · by_cases hij : i = j
    · subst hij
      simp [finSuccSumEquiv]
    · rw [Knot.Link.linkingMatrix_apply_of_ne _ _ fun h => hij (Fin.succ_injective n h),
        Knot.Link.sphereLinkingNumber_toSphere, linkingNumber_consKnot_succ_succ]
      simp [finSuccSumEquiv, Knot.Link.linkingMatrix_apply_of_ne _ _ hij]

include hE hD h2 in
/-- The linking matrix of the link with the new component has the positive eigenvalues of the
linking matrix of the given link and one more if the framing of the new component is
positive. -/
theorem posInertia_linkingMatrix_consKnot (f₀ : ℤ) (f : Fin n → ℤ) :
    (((J.consKnot a K h3).toSphere.linkingMatrix (Fin.cons f₀ f)).map
        (Int.cast : ℤ → ℝ)).posInertia =
      (if 0 < f₀ then 1 else 0) +
        ((K.toSphere.linkingMatrix f).map (Int.cast : ℤ → ℝ)).posInertia := by
  rw [Matrix.posInertia_map_intCast_eq_of_equiv (finSuccSumEquiv n) _ _
    (linkingMatrix_consKnot hE hD a h2 h3 f₀ f), Matrix.fromBlocks_map, Matrix.map_zero _ (by simp),
    Matrix.map_zero _ (by simp), Matrix.posInertia_fromBlocks_zero]
  congr 1
  exact posInertia_linkingMatrix_fin_one ⟨J.toSphere, fun _ => f₀⟩

include hE hD h2 in
/-- The linking matrix of the link with the new component has the negative eigenvalues of the
linking matrix of the given link and one more if the framing of the new component is
negative. -/
theorem negInertia_linkingMatrix_consKnot (f₀ : ℤ) (f : Fin n → ℤ) :
    (((J.consKnot a K h3).toSphere.linkingMatrix (Fin.cons f₀ f)).map
        (Int.cast : ℤ → ℝ)).negInertia =
      (if f₀ < 0 then 1 else 0) +
        ((K.toSphere.linkingMatrix f).map (Int.cast : ℤ → ℝ)).negInertia := by
  rw [Matrix.negInertia_map_intCast_eq_of_equiv (finSuccSumEquiv n) _ _
    (linkingMatrix_consKnot hE hD a h2 h3 f₀ f), Matrix.fromBlocks_map, Matrix.map_zero _ (by simp),
    Matrix.map_zero _ (by simp), Matrix.negInertia_fromBlocks_zero]
  congr 1
  exact negInertia_linkingMatrix_fin_one ⟨J.toSphere, fun _ => f₀⟩

end Linking

end Hennings
