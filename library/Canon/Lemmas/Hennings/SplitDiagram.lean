/-
The Hennings algorithm on two diagrams drawn beside each other.
-/
import Canon.Hennings.Bead
import Canon.Hennings.Reading
import Canon.Lemmas.Diagram.ConsKnot
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Knot.LinkUnion

/-!
# The Hennings algorithm on two diagrams beside each other

## Main results

* `Diagram.PlaneDiagram.IsProjectionOf.exists_beside`: diagrams of two links, one of them moved
  away, form a diagram of a link with these parts.
* `Hennings.IsRotationalGaussCode.append`: codes of the two diagrams give a code of the union.
* `Hennings.bracket_append`: the bead sum of this code is the product of the two bead sums.
-/

open scoped Manifold

namespace Diagram.PlaneDiagram

variable {n n' : ℕ}

/-- Vertical projections of two links, the second moved away by a vector, form the vertical
projection of a link whose parts are the first link and a link isotopic to the second. -/
theorem IsProjectionOf.exists_beside {E : PlaneDiagram n} {E' : PlaneDiagram n'}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n'}
    (hE : E.IsProjectionOf K) (hE' : E'.IsProjectionOf K') :
    ∃ (J : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n + n'))
      (D : PlaneDiagram (n + n')) (w : EuclideanSpace ℝ (Fin 2)), D.IsProjectionOf J ∧
      K.IsotopicB (J.sublink (Fin.castAddEmb n')) ∧ K'.IsotopicB (J.sublink (Fin.natAddEmb n)) ∧
      (∀ i t, D (Fin.castAdd n' i) t = E i t) ∧ (∀ i t, D (Fin.natAdd n i) t = E' i t + w) ∧
      (∀ i t, D.IsOver (Fin.castAdd n' i) t ↔ E.IsOver i t) ∧
      (∀ i t, D.IsOver (Fin.natAdd n i) t ↔ E'.IsOver i t) ∧
      ∀ i j s t, E i s ≠ E' j t + w := by
  obtain ⟨R, -, hR⟩ := K.exists_forall_norm_le
  obtain ⟨R', -, hR'⟩ := K'.exists_forall_norm_le
  let q : EuclideanSpace ℝ (Fin 3) := !₂[-(R + R' + 1), 0, 0]
  obtain ⟨K₁, hiso, hK₁⟩ := K'.exists_isotopic_translate q
  have hsep : ∀ i j s t, vertProj (K i s) ≠ vertProj (K₁ j t) := fun i j s t h => by
    have h0 := congrFun (congrArg (⇑) h) 0
    have h1 := (abs_le.1 ((PiLp.norm_apply_le (K i s) 0).trans (hR i s))).2
    have h2 := (abs_le.1 ((PiLp.norm_apply_le (K' j t) 0).trans (hR' j t))).1
    simp [vertProj, hK₁, q] at h0
    linarith
  let J := K.append K₁ fun i j s t h => hsep i j s t (congrArg vertProj h)
  have hl : ∀ i t, vertProj (J (Fin.castAdd n' i) t) = E i t := fun i t => by
    rw [Knot.Link.append_castAdd, hE.1]
  have hr : ∀ j t, vertProj (J (Fin.natAdd n j) t) = E' j t + vertProj (-q) := fun j t => by
    rw [Knot.Link.append_natAdd, hE'.1, hK₁, sub_eq_add_neg, vertProj_add]
  have hd : ∀ k t, vertProj (deriv (J k) t) = deriv (fun s => vertProj (J k s)) t := fun k t =>
    (deriv_vertProj_comp ((J.contDiff k).differentiable (by simp) t)).symm
  have hdl : ∀ i t, vertProj (deriv (J (Fin.castAdd n' i)) t) = deriv (E i) t := fun i t => by
    rw [hd, funext (hl i)]
  have hdr : ∀ j t, vertProj (deriv (J (Fin.natAdd n j)) t) = deriv (E' j) t := fun j t => by
    rw [hd, funext (hr j), deriv_add_const]
  have hlr : ∀ i j s t, vertProj (J (Fin.castAdd n' i) s) ≠ vertProj (J (Fin.natAdd n j) t) :=
    fun i j s t => by
      rw [Knot.Link.append_castAdd, Knot.Link.append_natAdd]
      exact hsep i j s t
  have hsl : ∀ {i j : Fin n} {s t}, SameParam (Fin.castAdd n' i) (Fin.castAdd n' j) s t ↔
      SameParam i j s t := by simp [SameParam]
  have hsr : ∀ {i j : Fin n'} {s t}, SameParam (Fin.natAdd n i) (Fin.natAdd n j) s t ↔
      SameParam i j s t := by simp [SameParam]
  refine ⟨J, ofLink J (fun k t => ?_) (fun k l s t h hne => ?_) (fun k l m s t u h h' => ?_),
    vertProj (-q), isProjectionOf_ofLink _ _ _ _, ?_, ?_, hl, hr, fun i s => ?_, fun j s => ?_, ?_⟩
  · induction k using Fin.addCases with
    | left i => rw [hdl]; exact E.deriv_ne_zero i t
    | right j => rw [hdr]; exact E'.deriv_ne_zero j t
  · induction k using Fin.addCases with
    | left i =>
      induction l using Fin.addCases with
      | left j =>
        rw [hl, hl] at h
        rw [hdl, hdl]
        exact E.transversal h fun h' => hne (hsl.2 h')
      | right j => exact absurd h (hlr i j s t)
    | right i =>
      induction l using Fin.addCases with
      | left j => exact absurd h.symm (hlr j i t s)
      | right j =>
        rw [hr, hr] at h
        rw [hdr, hdr]
        exact E'.transversal (add_right_cancel h) fun h' => hne (hsr.2 h')
  · induction k using Fin.addCases with
    | left i =>
      induction l using Fin.addCases with
      | right j => exact absurd h (hlr i j s t)
      | left j =>
        induction m using Fin.addCases with
        | right x => exact absurd h' (hlr j x t u)
        | left x =>
          rw [hl, hl] at h h'
          simpa only [hsl] using E.no_triple h h'
    | right i =>
      induction l using Fin.addCases with
      | left j => exact absurd h.symm (hlr j i t s)
      | right j =>
        induction m using Fin.addCases with
        | left x => exact absurd h'.symm (hlr x j u t)
        | right x =>
          rw [hr, hr] at h h'
          simpa only [hsr] using E'.no_triple (add_right_cancel h) (add_right_cancel h')
  · rw [Knot.Link.sublink_castAddEmb_append]
    exact Knot.Link.IsotopicB.refl K
  · rw [Knot.Link.sublink_natAddEmb_append]
    exact hiso
  · rw [isOver_ofLink_iff]
    constructor
    · rintro ⟨l, t, h, hne, hlt⟩
      induction l using Fin.addCases with
      | right j => exact absurd h (hlr i j s t)
      | left j =>
        rw [hl, hl] at h
        rw [Knot.Link.append_castAdd, Knot.Link.append_castAdd] at hlt
        exact (hE.2 i j s t h fun h' => hne (hsl.2 h')).2 hlt
    · intro ho
      obtain ⟨j, t, h, hne⟩ := E.isOver_crossing ho
      refine ⟨Fin.castAdd n' j, t, by rw [hl, hl, h], fun h' => hne (hsl.1 h'), ?_⟩
      rw [Knot.Link.append_castAdd, Knot.Link.append_castAdd]
      exact (hE.2 i j s t h hne).1 ho
  · rw [isOver_ofLink_iff]
    constructor
    · rintro ⟨l, t, h, hne, hlt⟩
      induction l using Fin.addCases with
      | left i => exact absurd h.symm (hlr i j t s)
      | right i =>
        rw [hr, hr] at h
        rw [Knot.Link.append_natAdd, Knot.Link.append_natAdd, hK₁, hK₁] at hlt
        exact (hE'.2 j i s t (add_right_cancel h) fun h' => hne (hsr.2 h')).2
          (by simpa using hlt)
    · intro ho
      obtain ⟨i, t, h, hne⟩ := E'.isOver_crossing ho
      refine ⟨Fin.natAdd n i, t, by rw [hr, hr, h], fun h' => hne (hsr.1 h'), ?_⟩
      rw [Knot.Link.append_natAdd, Knot.Link.append_natAdd, hK₁, hK₁]
      simpa using (hE'.2 j i s t h hne).1 ho
  · exact fun i j s t h => hlr i j s t (by rw [hl, hr, h])

end Diagram.PlaneDiagram

namespace Hennings

open HopfAlgebra Real Diagram

/-! ### The bead sum -/

section Bracket

variable {k : Type*} [CommRing k] {H : Type*} [Ring H] [HopfAlgebra k H] {ι : Type*}
  {n n' m m' : ℕ}

/-- The word of a list of passages read in a code with more crossings. -/
theorem word_map (G : Hˣ) (s t : ι → H) (pos : Fin m → Bool) (f : Fin m → ι) (e : Fin m' → Fin m)
    (l : List (Fin m' × Bool × ℤ)) :
    word k G s t pos f (l.map fun p => (e p.1, p.2)) = word k G s t (pos ∘ e) (f ∘ e) l := by
  simp only [word, ← List.map_reverse, List.map_map]
  congr 1

/-- The bead sum of a code in two parts without common crossings is the product of the bead sums
of the parts. -/
theorem bracket_append [Fintype ι] (lam : H →ₗ[k] k) (G : Hˣ) (s t : ι → H)
    (pos : Fin m → Bool) (pos' : Fin m' → Bool) (W : Fin n → ℤ) (W' : Fin n' → ℤ)
    (code : Fin n → List (Fin m × Bool × ℤ)) (code' : Fin n' → List (Fin m' × Bool × ℤ)) :
    bracket lam G s t (Fin.append pos pos') (Fin.append W W')
        (Fin.append (fun i => (code i).map fun p => (Fin.castAdd m' p.1, p.2))
          fun i => (code' i).map fun p => (Fin.natAdd m p.1, p.2)) =
      bracket lam G s t pos W code * bracket lam G s t pos' W' code' := by
  unfold bracket
  rw [Finset.sum_mul_sum, ← (Fin.appendEquiv m m').sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun f' _ => ?_
  have h1 : Fin.append pos pos' ∘ Fin.castAdd m' = pos := funext fun c => Fin.append_left ..
  have h2 : Fin.append pos pos' ∘ Fin.natAdd m = pos' := funext fun c => Fin.append_right ..
  have h3 : Fin.appendEquiv m m' (f, f') ∘ Fin.castAdd m' = f := funext fun c => Fin.append_left ..
  have h4 : Fin.appendEquiv m m' (f, f') ∘ Fin.natAdd m = f' := funext fun c => Fin.append_right ..
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, word_map, h1, h2, h3, h4]

end Bracket

/-! ### The rotational Gauss code -/

section Code

variable {n n' m m' : ℕ}

/-- The passages through a crossing in a list renumbered for more crossings. -/
theorem filter_map_map {a b : ℕ} {e : Fin a → Fin b} (he : Function.Injective e)
    (l : List (Fin a × Bool × ℤ)) (c : Fin a) :
    ((l.map fun p => (e p.1, p.2)).filter fun p => p.1 = e c) =
      (l.filter fun p => p.1 = c).map fun p => (e p.1, p.2) := by
  simp [List.filter_map, Function.comp_def, he.eq_iff]

/-- No passage of a list renumbered for more crossings is through a crossing outside. -/
theorem filter_map_eq_nil {a b : ℕ} {e : Fin a → Fin b} (l : List (Fin a × Bool × ℤ)) {c : Fin b}
    (hc : c ∉ Set.range e) : ((l.map fun p => (e p.1, p.2)).filter fun p => p.1 = c) = [] := by
  simp only [List.filter_eq_nil_iff, List.mem_map, decide_eq_true_eq]
  rintro - ⟨p, -, rfl⟩ rfl
  exact hc ⟨_, rfl⟩

/-- Let a diagram consist of the curves of a diagram and of the curves of another, moved by a
vector, that do not meet them. Codes of the two diagrams, their crossings numbered one after the
other, form a code of it. -/
theorem IsRotationalGaussCode.append {D : PlaneDiagram (n + n')} {E : PlaneDiagram n}
    {E' : PlaneDiagram n'} {w : EuclideanSpace ℝ (Fin 2)}
    (hE : ∀ i t, D (Fin.castAdd n' i) t = E i t) (hE' : ∀ i t, D (Fin.natAdd n i) t = E' i t + w)
    (ho : ∀ i t, D.IsOver (Fin.castAdd n' i) t ↔ E.IsOver i t)
    (ho' : ∀ i t, D.IsOver (Fin.natAdd n i) t ↔ E'.IsOver i t)
    (hd : ∀ i j s t, E i s ≠ E' j t + w) {b : Fin n → ℝ} {pos : Fin m → Bool} {W : Fin n → ℤ}
    {code : Fin n → List (Fin m × Bool × ℤ)} (hc : IsRotationalGaussCode E b pos W code)
    {b' : Fin n' → ℝ} {pos' : Fin m' → Bool} {W' : Fin n' → ℤ}
    {code' : Fin n' → List (Fin m' × Bool × ℤ)} (hc' : IsRotationalGaussCode E' b' pos' W' code') :
    IsRotationalGaussCode D (Fin.append b b') (Fin.append pos pos') (Fin.append W W')
      (Fin.append (fun i => (code i).map fun p => (Fin.castAdd m' p.1, p.2))
        fun i => (code' i).map fun p => (Fin.natAdd m p.1, p.2)) := by
  obtain ⟨θ, pt, par, hθ, hinj, hrange, hpar, hpos⟩ := hc
  obtain ⟨θ', pt', par', hθ', hinj', hrange', hpar', hpos'⟩ := hc'
  have hl : Function.Injective (Fin.castAdd n' : Fin n → Fin (n + n')) :=
    Fin.castAdd_injective n n'
  have hr : Function.Injective (Fin.natAdd n : Fin n' → Fin (n + n')) := Fin.natAdd_injective n' n
  have hEc : ∀ {p}, p ∈ E.crossings → p ∈ D.crossings := fun {p} hp => by
    simpa using PlaneDiagram.add_mem_crossings_of_inside (D' := D) (w := 0) hl
      (fun i t => by rw [hE, add_zero]) hp
  have hEc' : ∀ {p}, p ∈ E'.crossings → p + w ∈ D.crossings := fun {p} hp =>
    PlaneDiagram.add_mem_crossings_of_inside hr hE' hp
  have hw : ∀ {p}, p ∈ E.crossings → D.localWrithe p = E.localWrithe p := fun {p} hp => by
    simpa using PlaneDiagram.localWrithe_add_of_inside (D' := D) (w := 0) hl
      (fun i t => by rw [hE, add_zero]) ho hp
  have hw' : ∀ {p}, p ∈ E'.crossings → D.localWrithe (p + w) = E'.localWrithe p := fun {p} hp =>
    PlaneDiagram.localWrithe_add_of_inside hr hE' ho' hp
  -- a crossing of the diagram on one part is a crossing of this part
  have hmem : ∀ {i t}, E i t ∈ D.crossings → E i t ∈ E.crossings := by
    rintro i t ⟨x, y, u, v, h1, h2, hne⟩
    induction x using Fin.addCases with
    | right x => exact absurd (h1.symm.trans (hE' x u)) (hd i x t u)
    | left x =>
      induction y using Fin.addCases with
      | right y => exact absurd (h2.symm.trans (hE' y v)) (hd i y t v)
      | left y => exact ⟨x, y, u, v, by rw [← hE, h1], by rw [← hE, h2],
          fun h => hne ⟨congrArg _ h.1, h.2⟩⟩
  have hmem' : ∀ {i t}, E' i t + w ∈ D.crossings → E' i t ∈ E'.crossings := by
    rintro i t ⟨x, y, u, v, h1, h2, hne⟩
    induction x using Fin.addCases with
    | left x => exact absurd ((hE x u).symm.trans h1) (hd x i u t)
    | right x =>
      induction y using Fin.addCases with
      | left y => exact absurd ((hE y v).symm.trans h2) (hd y i v t)
      | right y => exact ⟨x, y, u, v, add_right_cancel ((hE' x u).symm.trans h1),
          add_right_cancel ((hE' y v).symm.trans h2), fun h => hne ⟨congrArg _ h.1, h.2⟩⟩
  have hsep : ∀ {p q}, p ∈ E.crossings → q ∈ E'.crossings → p ≠ q + w := by
    rintro p q ⟨i, -, s, -, h1, -⟩ ⟨i', -, s', -, h1', -⟩ rfl
    exact hd i i' s s' (by rw [h1, h1'])
  have hpt : ∀ c, pt c ∈ E.crossings := fun c => hrange ▸ Set.mem_range_self c
  have hpt' : ∀ c, pt' c ∈ E'.crossings := fun c => hrange' ▸ Set.mem_range_self c
  refine ⟨Fin.append θ θ', Fin.append pt fun c => pt' c + w, Fin.append par par', fun i => ?_,
    fun c c' h => ?_, ?_, fun i => ?_, fun c => ?_⟩
  · induction i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left]
      rw [show D (Fin.castAdd n' i) = E i from funext (hE i)]
      exact hθ i
    | right i =>
      simp only [Fin.append_right]
      rw [show D (Fin.natAdd n i) = fun t => E' i t + w from funext (hE' i)]
      refine ⟨⟨(hθ' i).1.1, fun t => ?_⟩, (hθ' i).2⟩
      rw [deriv_add_const]
      exact (hθ' i).1.2 t
  · induction c using Fin.addCases with
    | left c =>
      induction c' using Fin.addCases with
      | left c' =>
        rw [Fin.append_left, Fin.append_left] at h
        rw [hinj h]
      | right c' =>
        rw [Fin.append_left, Fin.append_right] at h
        exact absurd h (hsep (hpt c) (hpt' c'))
    | right c =>
      induction c' using Fin.addCases with
      | left c' =>
        rw [Fin.append_left, Fin.append_right] at h
        exact absurd h.symm (hsep (hpt c') (hpt' c))
      | right c' =>
        rw [Fin.append_right, Fin.append_right] at h
        rw [hinj' (add_right_cancel h)]
  · refine Set.Subset.antisymm ?_ fun p hp => ?_
    · rintro - ⟨c, rfl⟩
      induction c using Fin.addCases with
      | left c => rw [Fin.append_left]; exact hEc (hpt c)
      | right c => rw [Fin.append_right]; exact hEc' (hpt' c)
    · obtain ⟨x, -, u, -, h1, -⟩ := id hp
      induction x using Fin.addCases with
      | left x =>
        rw [hE] at h1
        subst h1
        obtain ⟨c, hc⟩ := hrange ▸ hmem hp
        exact ⟨Fin.castAdd m' c, by rw [Fin.append_left, hc]⟩
      | right x =>
        rw [hE'] at h1
        subst h1
        obtain ⟨c, hc⟩ := hrange' ▸ hmem' hp
        exact ⟨Fin.natAdd m c, by rw [Fin.append_right, hc]⟩
  · induction i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left, hE, List.forall₂_map_right_iff, ho]
      exact ⟨(hpar i).1, fun u => ((hpar i).2.1 u).trans
        ⟨fun h => ⟨h.1, h.2.1, hEc h.2.2⟩, fun h => ⟨h.1, h.2.1, hmem h.2.2⟩⟩, (hpar i).2.2⟩
    | right i =>
      simp only [Fin.append_right, hE', List.forall₂_map_right_iff, ho', add_left_inj]
      exact ⟨(hpar' i).1, fun u => ((hpar' i).2.1 u).trans
        ⟨fun h => ⟨h.1, h.2.1, hEc' h.2.2⟩, fun h => ⟨h.1, h.2.1, hmem' h.2.2⟩⟩, (hpar' i).2.2⟩
  · induction c using Fin.addCases with
    | left c =>
      have h0 : Fin.castAdd m' c ∉ Set.range (Fin.natAdd m : Fin m' → Fin (m + m')) := by
        rintro ⟨j, hj⟩
        have := congrArg Fin.val hj
        simp at this
        omega
      simp only [Fin.append_left, Fin.append_right, Fin.sum_univ_add, filter_map_eq_nil _ h0,
        filter_map_map (Fin.castAdd_injective m m'), List.map_map, Function.comp_def,
        List.map_nil, List.sum_nil, Finset.sum_const_zero, add_zero, hw (hpt c)]
      exact hpos c
    | right c =>
      have h0 : Fin.natAdd m c ∉ Set.range (Fin.castAdd m' : Fin m → Fin (m + m')) := by
        rintro ⟨j, hj⟩
        have := congrArg Fin.val hj
        simp at this
        omega
      simp only [Fin.append_left, Fin.append_right, Fin.sum_univ_add, filter_map_eq_nil _ h0,
        filter_map_map (Fin.natAdd_injective m' m), List.map_map, Function.comp_def,
        List.map_nil, List.sum_nil, Finset.sum_const_zero, zero_add, hw' (hpt' c)]
      exact hpos' c

end Code

end Hennings
