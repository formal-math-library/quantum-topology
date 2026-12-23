import Canon.Lemmas.FoamCategories.ColouredKR.CrossingRows
import Canon.Lemmas.FoamCategories.ColouredKR.KoszulLift
import Canon.Lemmas.FoamCategories.ColouredKR.TriangularRegular

/-!
# The rows of a web of a crossing form a regular sequence

The rows are taken vertex by vertex, the bottom right one first, then the bottom left, the top
left and the top right one.  In each, either the segment that is alone on its side is a linear
variable absent from the rows before, or, after replacing a row by its sum with one before, an
elementary symmetric polynomial of alphabets absent from the rows before minus a constant.  So
the lowering part of the factorization is exact away from the empty set, also after setting the
variables of the bottom corners to zero.

## Main results

* `FoamCat.CrossingRowMap.isExact`: exactness.
-/

open MvPolynomial

namespace FoamCat

open ElementarySyzygy in
/-- More variables allow more polynomials. -/
theorem coeffSub_mono {ι k : Type*} [CommRing k] {S T : Set ι} (h : S ⊆ T)
    {p : Polynomial (MvPolynomial ι k)} (hp : p ∈ coeffSub (k := k) S) :
    p ∈ coeffSub (k := k) T := by
  rw [← p.sum_monomial_eq]
  refine Subalgebra.sum_mem _ fun n _ => ⟨Polynomial.monomial n
    ⟨p.coeff n, supported_mono h (coeff_mem_of_mem_coeffSub hp n)⟩, by simp⟩

namespace MarkedWeb

variable {B : Type} {col : B → ℕ} (W : MarkedWeb B col) {K : Type} [Field K] [CharZero K]
  [DecidableEq (B ⊕ W.Inner)]

omit [CharZero K] [DecidableEq (B ⊕ W.Inner)] in
/-- A generating polynomial involves only the variables of its segment. -/
theorem segmentPoly_mem_coeffSub {V : Set W.Var} (s : B ⊕ W.Inner)
    (hV : ∀ v : W.Var, v.1 = s → v ∈ V) :
    segmentPoly W.colour K s ∈ ElementarySyzygy.coeffSub (k := K) V :=
  add_mem (one_mem _) (sum_mem fun _ _ =>
    mul_mem (ElementarySyzygy.C_X_mem_coeffSub (hV _ rfl))
      (pow_mem (ElementarySyzygy.X_mem_coeffSub V) _))

omit [CharZero K] [DecidableEq (B ⊕ W.Inner)] in
/-- The variables of a segment minus polynomials free of them are regular modulo polynomials free
of them. -/
theorem mem_span_of_segment (s : B ⊕ W.Inner) {m : ℕ} (hm : m = W.colour s)
    {Q : Polynomial (MvPolynomial W.Var K)}
    (hQ : Q ∈ ElementarySyzygy.coeffSub (k := K) {v : W.Var | v.1 ≠ s})
    {G : Set (MvPolynomial W.Var K)} (hG : G ⊆ supported K {v : W.Var | v.1 ≠ s}) (j : Fin m)
    (q : MvPolynomial W.Var K) :
    let D : Fin m → MvPolynomial W.Var K :=
      fun i => (segmentPoly W.colour K s - Q).coeff ((i : ℕ) + 1)
    D j * q ∈ Ideal.span (G ∪ D '' {i | i < j}) → q ∈ Ideal.span (G ∪ D '' {i | i < j}) := by
  subst hm
  intro D
  have hD : D = fun i => X (⟨s, i⟩ : W.Var) - Q.coeff ((i : ℕ) + 1) := by
    funext i
    show (segmentPoly W.colour K s - Q).coeff ((i : ℕ) + 1) = _
    rw [Polynomial.coeff_sub, coeff_succ_segmentPoly, dif_pos i.isLt]
  rw [hD]
  have hsub : supported K {v : W.Var | v.1 ≠ s} ≤
      supported K (Set.range fun i : Fin (W.colour s) => (⟨s, i⟩ : W.Var))ᶜ :=
    supported_mono fun v hv ⟨i, e⟩ => hv (congrArg Sigma.fst e).symm
  exact mem_span_of_linear (fun i i' h => by simpa using h)
    (fun i => hsub (ElementarySyzygy.coeff_mem_of_mem_coeffSub hQ _))
    (fun g hg => hsub (hG hg)) j q

/-- The elementary symmetric polynomials of a union of alphabets minus polynomials free of them
are regular modulo polynomials free of them. -/
theorem mem_span_of_union {l : List (B ⊕ W.Inner)} (hl : l.Nodup) {m : ℕ}
    (hm : (l.map W.colour).sum = m) {Q : Polynomial (MvPolynomial W.Var K)} (hQ0 : Q.coeff 0 = 1)
    (hQ : Q ∈ ElementarySyzygy.coeffSub (k := K) {v : W.Var | v.1 ∉ l})
    {G : Set (MvPolynomial W.Var K)} (hG : G ⊆ supported K {v : W.Var | v.1 ∉ l}) (j : Fin m)
    (q : MvPolynomial W.Var K) :
    let D : Fin m → MvPolynomial W.Var K :=
      fun i => (W.unionPoly K l - Q).coeff ((i : ℕ) + 1)
    D j * q ∈ Ideal.span (G ∪ D '' {i | i < j}) → q ∈ Ideal.span (G ∪ D '' {i | i < j}) := by
  intro D hq
  subst hm
  set ψ := W.rootsOf (K := K) l with hψ
  let z : Fin (l.map W.colour).sum → W.Var :=
    fun i => (W.rootList l)[(i : ℕ)]'(by rw [length_rootList]; exact i.isLt)
  have hz : Function.Injective z := fun i i' h =>
    Fin.ext ((W.nodup_rootList hl).getElem_inj_iff.1 h)
  have hsub : supported K {v : W.Var | v.1 ∉ l} ≤ supported K (Set.range z)ᶜ :=
    supported_mono fun v hv ⟨i, e⟩ => hv (e ▸ W.fst_mem_of_mem_rootList (List.getElem_mem _))
  let E : Fin (l.map W.colour).sum → MvPolynomial W.Var K :=
    fun i => (Q - ∏ j, ElementarySyzygy.lin (z j)).coeff ((i : ℕ) + 1)
  have hprod : (W.unionPoly K l).map ψ.toRingHom = ∏ i, ElementarySyzygy.lin (z i) := by
    rw [hψ, W.map_unionPoly_rootsOf hl]
    exact Fintype.prod_equiv (finCongr (W.length_rootList l)) _ _ fun i => rfl
  have hψD : ∀ i, ψ (D i) = -E i := fun i => by
    show ψ ((W.unionPoly K l - Q).coeff ((i : ℕ) + 1)) =
      -((Q - ∏ j, ElementarySyzygy.lin (z j)).coeff ((i : ℕ) + 1))
    rw [Polynomial.coeff_sub, Polynomial.coeff_sub, map_sub, neg_sub, ← hprod,
      Polynomial.coeff_map, W.rootsOf_eq_self (ElementarySyzygy.coeff_mem_of_mem_coeffSub hQ _)]
    rfl
  have himage : Ideal.span (ψ '' (G ∪ D '' {i | i < j})) =
      Ideal.span (G ∪ E '' {i | i < j}) := by
    rw [Set.image_union, Set.image_image, Ideal.span_union, Ideal.span_union]
    congr 1
    · congr 1
      exact (Set.image_congr fun g hg => W.rootsOf_eq_self (hG hg)).trans (Set.image_id' G)
    · refine le_antisymm ?_ ?_ <;> rw [Ideal.span_le] <;> rintro _ ⟨i, hi, rfl⟩
      · show ψ (D i) ∈ Ideal.span (E '' {i | i < j})
        rw [hψD]
        exact neg_mem (Ideal.subset_span ⟨i, hi, rfl⟩)
      · rw [← neg_neg (E i), ← hψD]
        exact neg_mem (Ideal.subset_span ⟨i, hi, rfl⟩)
  refine W.mem_span_of_rootsOf_mem l ?_
  have hq' : ψ (D j * q) ∈ Ideal.span (ψ '' (G ∪ D '' {i | i < j})) := by
    rw [← Ideal.map_span]
    exact Ideal.mem_map_of_mem _ hq
  rw [himage] at hq' ⊢
  rw [map_mul, hψD, neg_mul, neg_mem_iff] at hq'
  exact mem_span_of_elementary hz hQ0
    (fun n => hsub (ElementarySyzygy.coeff_mem_of_mem_coeffSub hQ n))
    (fun g hg => hsub (hG hg)) j (ψ q) hq'

/-- The difference of the generating polynomials at a vertex, after a ring map. -/
noncomputable def vertexDifference {A : Type*} [CommRing A]
    (θ : MvPolynomial W.Var K →+* A) (v : Fin W.numVertices) : Polynomial A :=
  (W.unionPoly K (W.outs v)).map θ - (W.unionPoly K (W.ins v)).map θ

/-- The rows of a vertex after a ring map, as coefficients. -/
noncomputable def vertexRow {A : Type*} [CommRing A] (θ : MvPolynomial W.Var K →+* A)
    (v : Fin W.numVertices) (i : Fin (W.size v)) : A :=
  (W.vertexDifference θ v).coeff ((i : ℕ) + 1)

/-- The rows of the vertices of a smaller place. -/
def rowsBefore {A : Type*} [CommRing A] (θ : MvPolynomial W.Var K →+* A)
    (pri : Fin W.numVertices → ℕ) (v : Fin W.numVertices) : Set A :=
  ⋃ v' ∈ {v' | pri v' < pri v}, Set.range (W.vertexRow θ v')

/-- The rows at a vertex are regular modulo those of the vertices of a smaller place and those
before them. -/
def RegularAt {A : Type*} [CommRing A] (θ : MvPolynomial W.Var K →+* A)
    (pri : Fin W.numVertices → ℕ) (v : Fin W.numVertices) : Prop :=
  ∀ (j : Fin (W.size v)) (q : A),
    W.vertexRow θ v j * q ∈ Ideal.span (W.rowsBefore θ pri v ∪ W.vertexRow θ v '' {i | i < j}) →
      q ∈ Ideal.span (W.rowsBefore θ pri v ∪ W.vertexRow θ v '' {i | i < j})

omit [CharZero K] [DecidableEq (B ⊕ W.Inner)] in
/-- Exactness, when at each vertex the rows are regular modulo the vertices before it and the rows
before. -/
theorem isExact_of_vertices (θ : MvPolynomial W.Var K →+* MvPolynomial W.Var K)
    (pri : Fin W.numVertices → ℕ) (hpri : Function.Injective pri)
    (key : ∀ v, W.RegularAt θ pri v) :
    Koszul.IsExact fun r => θ (W.rowRight K r) := by
  let D : ∀ v, Fin (W.size v) → MvPolynomial W.Var K := W.vertexRow θ
  have hrow : ∀ v i, θ (W.rowRight K (W.rowAt v i)) = D v i := fun v i => by
    rw [rowRight_rowAt, ← Polynomial.coeff_map, Polynomial.map_sub]
    rfl
  let M := W.numRows + 1
  let ordAt : (Σ v, Fin (W.size v)) → ℕ := fun x => pri x.1 * M + x.2
  let ord : Fin W.numRows → ℕ := fun r => ordAt (W.row r)
  have hordAt : ∀ v i, ord (W.rowAt v i) = pri v * M + (i : ℕ) :=
    fun v i => congrArg ordAt (W.row_rowAt v i)
  have hbound : ∀ v (i : Fin (W.size v)), (i : ℕ) < M := fun v i =>
    lt_of_lt_of_le i.isLt ((Finset.single_le_sum (f := W.size) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ v)).trans (Nat.le_succ _))
  have hlt : ∀ v (i : Fin (W.size v)) v' (i' : Fin (W.size v')),
      pri v' * M + (i' : ℕ) < pri v * M + i ↔
        pri v' < pri v ∨ (v' = v ∧ (i' : ℕ) < i) := by
    intro v i v' i'
    have hi := hbound v i
    have hi' := hbound v' i'
    rcases lt_trichotomy (pri v') (pri v) with h | h | h
    · simp only [h, true_or, iff_true]
      nlinarith
    · simp [hpri h]
    · refine iff_of_false (fun hn => by nlinarith) ?_
      rintro (h' | ⟨rfl, -⟩) <;> omega
  have hsurj : ∀ r, ∃ v i, W.rowAt v i = r := fun r => ⟨_, _, W.rowAt_row r⟩
  have hord : Function.Injective ord := fun r r' h => by
    obtain ⟨v, i, rfl⟩ := hsurj r
    obtain ⟨v', i', rfl⟩ := hsurj r'
    rw [hordAt, hordAt] at h
    have hi := hbound v i
    have hi' := hbound v' i'
    obtain rfl : v = v' := by
      refine hpri ?_
      rcases lt_trichotomy (pri v) (pri v') with h' | h' | h'
      · nlinarith
      · exact h'
      · nlinarith
    rw [Fin.ext (Nat.add_left_cancel h)]
  refine Koszul.exists_lowering_eq _ ord hord fun r q hq => ?_
  obtain ⟨v, i, rfl⟩ := hsurj r
  have hset : (fun r => θ (W.rowRight K r)) '' {s | ord s < ord (W.rowAt v i)} =
      (⋃ v' ∈ {v' | pri v' < pri v}, Set.range (D v')) ∪ D v '' {l | l < i} := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Set.mem_range,
      exists_prop]
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨v', i', rfl⟩ := hsurj s
      rw [hordAt, hordAt, hlt] at hs
      rcases hs with hs | ⟨rfl, hs⟩
      · exact Or.inl ⟨v', hs, i', (hrow v' i').symm⟩
      · exact Or.inr ⟨i', hs, (hrow v' i').symm⟩
    · rintro (⟨v', hv', i', rfl⟩ | ⟨i', hi', rfl⟩)
      · exact ⟨W.rowAt v' i', by rw [hordAt, hordAt, hlt]; exact Or.inl hv', hrow v' i'⟩
      · exact ⟨W.rowAt v i', by rw [hordAt, hordAt, hlt]; exact Or.inr ⟨rfl, hi'⟩, hrow v i'⟩
  rw [hset] at hq ⊢
  exact key v i q (show D v i * q ∈ _ by rwa [← hrow])

end MarkedWeb

variable {K : Type} [Field K] [CharZero K] {a b : ℕ}

/-- The places of the vertices of a web of a crossing in the order of their rows: bottom right,
bottom left, top left, top right. -/
def vertexPlace : Fin 4 → ℕ :=
  ![1, 0, 2, 3]

/-- Different segments have different variables. -/
theorem segment_ne_of_decide {t : CrossingState a b} (v : (crossingWeb a b t).Var)
    {s s' : Fin 4 ⊕ Fin 4} (h : decide (s = s') = false) (e : v.1 = s) : v.1 ≠ s' :=
  fun e' => of_decide_eq_false h (e.symm.trans e')

/-- A segment outside two others has variables outside theirs. -/
theorem segment_notMem_of_decide {t : CrossingState a b} (v : (crossingWeb a b t).Var)
    {s s' s'' : Fin 4 ⊕ Fin 4} (h : decide (s = s') = false) (h' : decide (s = s'') = false)
    (e : v.1 = s) : v.1 ∉ [s', s''] := fun hv =>
  (List.mem_cons.1 hv).elim (segment_ne_of_decide v h e)
    fun e' => segment_ne_of_decide v h' e (List.mem_singleton.1 e')

variable (t : CrossingState a b)

/-- What is assumed of the ring map in the proof of exactness. -/
structure CrossingRowMap
    (θ : MvPolynomial (crossingWeb a b t).Var K →+* MvPolynomial (crossingWeb a b t).Var K) :
    Prop where
  /-- The inner segments and the top corners are fixed. -/
  map_eq : ∀ s, s ≠ Sum.inl 0 → s ≠ Sum.inl 1 →
    (crossingPoly K t s).map θ = crossingPoly K t s
  /-- The bottom left corner stays within its variables. -/
  map_mem : (crossingPoly K t (Sum.inl 0)).map θ ∈ ElementarySyzygy.coeffSub (k := K)
    {v : (crossingWeb a b t).Var | v.1 = Sum.inl 0}
  /-- The bottom right corner is fixed or killed. -/
  map_cases : (crossingPoly K t (Sum.inl 1)).map θ = crossingPoly K t (Sum.inl 1) ∨
    (crossingPoly K t (Sum.inl 1)).map θ = 1

variable {t} {θ : MvPolynomial (crossingWeb a b t).Var K →+* MvPolynomial (crossingWeb a b t).Var K}

namespace CrossingRowMap

omit [CharZero K] in
/-- The differences at the four vertices. -/
theorem vertexDifference_eq (hθ : CrossingRowMap t θ) :
    (crossingWeb a b t).vertexDifference θ (0 : Fin 4) = crossingPoly K t (Sum.inr 1) -
        (crossingPoly K t (Sum.inl 0)).map θ * crossingPoly K t (Sum.inr 0) ∧
      (crossingWeb a b t).vertexDifference θ (1 : Fin 4) =
        crossingPoly K t (Sum.inr 0) * crossingPoly K t (Sum.inr 2) -
          (crossingPoly K t (Sum.inl 1)).map θ ∧
      (crossingWeb a b t).vertexDifference θ (2 : Fin 4) =
        crossingPoly K t (Sum.inl 2) * crossingPoly K t (Sum.inr 3) -
          crossingPoly K t (Sum.inr 1) ∧
      (crossingWeb a b t).vertexDifference θ (3 : Fin 4) = crossingPoly K t (Sum.inl 3) -
        crossingPoly K t (Sum.inr 3) * crossingPoly K t (Sum.inr 2) := by
  have hfix : ∀ i : Fin 4,
      (crossingPoly K t (Sum.inr i)).map θ = crossingPoly K t (Sum.inr i) :=
    fun i => hθ.map_eq _ Sum.inr_ne_inl Sum.inr_ne_inl
  have hone : ∀ x, (crossingWeb a b t).unionPoly K [x] = crossingPoly K t x :=
    fun x => (crossingWeb a b t).unionPoly_singleton K x
  have hpair : ∀ x y, ((crossingWeb a b t).unionPoly K [x, y]).map θ =
      (crossingPoly K t x).map θ * (crossingPoly K t y).map θ := fun x y =>
    (congrArg (Polynomial.map θ) ((crossingWeb a b t).unionPoly_pair K x y)).trans
      (Polynomial.map_mul θ)
  exact ⟨congrArg₂ (· - ·) ((congrArg (Polynomial.map θ) (hone _)).trans (hfix 1))
      ((hpair _ _).trans (congrArg _ (hfix 0))),
    congrArg₂ (· - ·) ((hpair _ _).trans (congrArg₂ (· * ·) (hfix 0) (hfix 2)))
      (congrArg (Polynomial.map θ) (hone _)),
    congrArg₂ (· - ·) ((hpair _ _).trans
      (congrArg₂ (· * ·) (hθ.map_eq _ (by decide) (by decide)) (hfix 3)))
      ((congrArg (Polynomial.map θ) (hone _)).trans (hfix 1)),
    congrArg₂ (· - ·) ((congrArg (Polynomial.map θ) (hone _)).trans
        (hθ.map_eq _ (by decide) (by decide)))
      ((hpair _ _).trans (congrArg₂ (· * ·) (hfix 3) (hfix 2)))⟩

omit [CharZero K] in
/-- The generating polynomial of a segment in a set of variables that has all of its own. -/
theorem mem_coeffSub {V : Set (crossingWeb a b t).Var} (s : Fin 4 ⊕ Fin 4)
    (hV : ∀ v : (crossingWeb a b t).Var, v.1 = s → v ∈ V) :
    crossingPoly K t s ∈ ElementarySyzygy.coeffSub (k := K) V :=
  (crossingWeb a b t).segmentPoly_mem_coeffSub s hV

omit [CharZero K] in
/-- The image of the bottom left corner in a set of variables that has all of its own. -/
theorem mem_coeffSub₀ (hθ : CrossingRowMap t θ) {V : Set (crossingWeb a b t).Var}
    (hV : ∀ v : (crossingWeb a b t).Var, v.1 = Sum.inl 0 → v ∈ V) :
    (crossingPoly K t (Sum.inl 0)).map θ ∈ ElementarySyzygy.coeffSub (k := K) V :=
  coeffSub_mono hV hθ.map_mem

omit [CharZero K] in
/-- The image of the bottom right corner in a set of variables that has all of its own. -/
theorem mem_coeffSub₁ (hθ : CrossingRowMap t θ) {V : Set (crossingWeb a b t).Var}
    (hV : ∀ v : (crossingWeb a b t).Var, v.1 = Sum.inl 1 → v ∈ V) :
    (crossingPoly K t (Sum.inl 1)).map θ ∈ ElementarySyzygy.coeffSub (k := K) V := by
  rcases hθ.map_cases with h | h <;> rw [h]
  · exact mem_coeffSub _ hV
  · exact one_mem _

omit [CharZero K] in
/-- The rows of a vertex in a set of variables. -/
theorem range_vertexRow_subset {V : Set (crossingWeb a b t).Var}
    {v : Fin (crossingWeb a b t).numVertices}
    (h : (crossingWeb a b t).vertexDifference θ v ∈ ElementarySyzygy.coeffSub (k := K) V) :
    Set.range ((crossingWeb a b t).vertexRow θ v) ⊆ supported K V := by
  rintro _ ⟨i, rfl⟩
  exact ElementarySyzygy.coeff_mem_of_mem_coeffSub h _

omit [CharZero K] in
/-- The rows of the bottom left vertex are free of the segments away from it. -/
theorem range_vertexRow₀ (hθ : CrossingRowMap t θ) {s : Fin 4 ⊕ Fin 4}
    (h₁ : decide (Sum.inr 1 = s) = false) (h₀ : decide (Sum.inl 0 = s) = false)
    (hr : decide (Sum.inr 0 = s) = false) :
    Set.range ((crossingWeb a b t).vertexRow θ (0 : Fin 4)) ⊆
      supported K {v : (crossingWeb a b t).Var | v.1 ≠ s} :=
  range_vertexRow_subset (hθ.vertexDifference_eq.1 ▸ sub_mem
    (mem_coeffSub _ fun v => segment_ne_of_decide v h₁)
    (mul_mem (hθ.mem_coeffSub₀ fun v => segment_ne_of_decide v h₀)
      (mem_coeffSub _ fun v => segment_ne_of_decide v hr)))

omit [CharZero K] in
/-- The rows of the bottom right vertex are free of the segments away from it. -/
theorem range_vertexRow₁ (hθ : CrossingRowMap t θ) {s : Fin 4 ⊕ Fin 4}
    (hr : decide (Sum.inr 0 = s) = false) (hw : decide (Sum.inr 2 = s) = false)
    (h₁ : decide (Sum.inl 1 = s) = false) :
    Set.range ((crossingWeb a b t).vertexRow θ (1 : Fin 4)) ⊆
      supported K {v : (crossingWeb a b t).Var | v.1 ≠ s} :=
  range_vertexRow_subset (hθ.vertexDifference_eq.2.1 ▸ sub_mem
    (mul_mem (mem_coeffSub _ fun v => segment_ne_of_decide v hr)
      (mem_coeffSub _ fun v => segment_ne_of_decide v hw))
    (hθ.mem_coeffSub₁ fun v => segment_ne_of_decide v h₁))

omit [CharZero K] in
/-- The rows of the top left vertex are free of the segments away from it. -/
theorem range_vertexRow₂ (hθ : CrossingRowMap t θ) {s : Fin 4 ⊕ Fin 4}
    (h₂ : decide (Sum.inl 2 = s) = false) (hu : decide (Sum.inr 3 = s) = false)
    (hs : decide (Sum.inr 1 = s) = false) :
    Set.range ((crossingWeb a b t).vertexRow θ (2 : Fin 4)) ⊆
      supported K {v : (crossingWeb a b t).Var | v.1 ≠ s} :=
  range_vertexRow_subset (hθ.vertexDifference_eq.2.2.1 ▸ sub_mem
    (mul_mem (mem_coeffSub _ fun v => segment_ne_of_decide v h₂)
      (mem_coeffSub _ fun v => segment_ne_of_decide v hu))
    (mem_coeffSub _ fun v => segment_ne_of_decide v hs))

/-- The vertices of a smaller place. -/
theorem place_lt : ∀ x : Fin 4, (vertexPlace x < vertexPlace 0 → x = 1) ∧
    ¬ vertexPlace x < vertexPlace 1 ∧ (vertexPlace x < vertexPlace 2 → x = 0 ∨ x = 1) ∧
      (vertexPlace x < vertexPlace 3 → x = 0 ∨ x = 1 ∨ x = 2) := by
  decide

omit [CharZero K] in
/-- At the bottom left vertex the left middle is linear. -/
theorem regularAt_bottomLeft (hθ : CrossingRowMap t θ) :
    (crossingWeb a b t).RegularAt θ vertexPlace (0 : Fin 4) := by
  have hG : (crossingWeb a b t).rowsBefore θ vertexPlace (0 : Fin 4) ⊆
      supported K {v : (crossingWeb a b t).Var | v.1 ≠ Sum.inr (1 : Fin 4)} := by
    refine Set.iUnion₂_subset fun v hv => ?_
    obtain rfl := (place_lt v).1 hv
    exact hθ.range_vertexRow₁ rfl rfl rfl
  have hrow : (crossingWeb a b t).vertexRow θ (0 : Fin 4) =
      fun i : Fin ((crossingWeb a b t).size (0 : Fin 4)) =>
        (segmentPoly (crossingWeb a b t).colour K (Sum.inr (1 : Fin 4)) -
        (crossingPoly K t (Sum.inl 0)).map θ * crossingPoly K t (Sum.inr 0)).coeff
          ((i : ℕ) + 1) := by
    funext i
    show Polynomial.coeff _ ((i : ℕ) + 1) = Polynomial.coeff _ ((i : ℕ) + 1)
    rw [hθ.vertexDifference_eq.1]
    rfl
  intro j q
  rw [hrow]
  exact (crossingWeb a b t).mem_span_of_segment (Sum.inr (1 : Fin 4))
    (m := (crossingWeb a b t).size (0 : Fin 4)) (add_zero _)
    (mul_mem (hθ.mem_coeffSub₀ fun v => segment_ne_of_decide v rfl)
      (mem_coeffSub _ fun v => segment_ne_of_decide v rfl)) hG j q

/-- At the bottom right vertex the corner is linear or, killed, leaves the union of the lower rung
and the right middle. -/
theorem regularAt_bottomRight (hθ : CrossingRowMap t θ) :
    (crossingWeb a b t).RegularAt θ vertexPlace (1 : Fin 4) := by
  have hG : (crossingWeb a b t).rowsBefore θ vertexPlace (1 : Fin 4) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
    obtain ⟨v, hv, -⟩ := Set.mem_iUnion₂.1 hx
    exact (place_lt v).2.1 hv
  intro j q
  rw [hG]
  rcases hθ.map_cases with h | h
  · let D : Fin ((crossingWeb a b t).size (1 : Fin 4)) →
        MvPolynomial (crossingWeb a b t).Var K := fun i =>
      (segmentPoly (crossingWeb a b t).colour K (Sum.inl 1) -
        crossingPoly K t (Sum.inr 0) * crossingPoly K t (Sum.inr 2)).coeff ((i : ℕ) + 1)
    have hE : (crossingWeb a b t).vertexRow θ (1 : Fin 4) = fun i => -D i := funext fun i => by
      show Polynomial.coeff _ ((i : ℕ) + 1) = -Polynomial.coeff _ ((i : ℕ) + 1)
      rw [hθ.vertexDifference_eq.2.1, h, ← Polynomial.coeff_neg, neg_sub]
      rfl
    have hspan : ∀ S, Ideal.span ((crossingWeb a b t).vertexRow θ (1 : Fin 4) '' S) =
        Ideal.span (D '' S) := fun S => by
      rw [hE]
      refine le_antisymm ?_ ?_ <;> rw [Ideal.span_le] <;> rintro _ ⟨i, hi, rfl⟩
      · exact neg_mem (Ideal.subset_span ⟨i, hi, rfl⟩)
      · rw [← neg_neg (D i)]
        exact neg_mem (Ideal.subset_span ⟨i, hi, rfl⟩)
    rw [Set.empty_union, hspan, congrFun hE j, neg_mul, neg_mem_iff, ← Set.empty_union (D '' _)]
    exact (crossingWeb a b t).mem_span_of_segment (Sum.inl 1)
      (m := (crossingWeb a b t).size (1 : Fin 4))
      (((crossingWeb a b t).sum_ins_eq_size (1 : Fin 4)).symm.trans (add_zero _))
      (mul_mem (mem_coeffSub _ fun v => segment_ne_of_decide v rfl)
        (mem_coeffSub _ fun v => segment_ne_of_decide v rfl))
      (Set.empty_subset _) j q
  · have hE : (crossingWeb a b t).vertexRow θ (1 : Fin 4) =
        fun i : Fin ((crossingWeb a b t).size (1 : Fin 4)) => ((crossingWeb a b t).unionPoly
          K [Sum.inr (0 : Fin 4), Sum.inr (2 : Fin 4)] - 1).coeff ((i : ℕ) + 1) :=
      funext fun i => by
      show Polynomial.coeff _ ((i : ℕ) + 1) = Polynomial.coeff _ ((i : ℕ) + 1)
      rw [hθ.vertexDifference_eq.2.1, h, MarkedWeb.unionPoly_pair]
      rfl
    rw [hE]
    exact (crossingWeb a b t).mem_span_of_union
      (l := [Sum.inr (0 : Fin 4), Sum.inr (2 : Fin 4)])
      (show [(Sum.inr 0 : Fin 4 ⊕ Fin 4), Sum.inr 2].Nodup by decide)
      (m := (crossingWeb a b t).size (1 : Fin 4)) rfl Polynomial.coeff_one_zero (one_mem _)
      (Set.empty_subset _) j q

/-- At the top left vertex, after adding the bottom left, the union of the top left corner and the
upper rung is new. -/
theorem regularAt_topLeft (hθ : CrossingRowMap t θ) :
    (crossingWeb a b t).RegularAt θ vertexPlace (2 : Fin 4) := by
  intro j q hq
  have hsz : (crossingWeb a b t).size (2 : Fin 4) = (crossingWeb a b t).size (0 : Fin 4) :=
    ((crossingWeb a b t).sum_ins_eq_size (2 : Fin 4)).symm
  set G := (crossingWeb a b t).rowsBefore θ vertexPlace (2 : Fin 4)
  have hG₂ : G ⊆ supported K {v : (crossingWeb a b t).Var | v.1 ≠ Sum.inl 2} := by
    refine Set.iUnion₂_subset fun v hv => ?_
    obtain rfl | rfl := (place_lt v).2.2.1 hv
    · exact hθ.range_vertexRow₀ rfl rfl rfl
    · exact hθ.range_vertexRow₁ rfl rfl rfl
  have hG₃ : G ⊆ supported K {v : (crossingWeb a b t).Var | v.1 ≠ Sum.inr (3 : Fin 4)} := by
    refine Set.iUnion₂_subset fun v hv => ?_
    obtain rfl | rfl := (place_lt v).2.2.1 hv
    · exact hθ.range_vertexRow₀ rfl rfl rfl
    · exact hθ.range_vertexRow₁ rfl rfl rfl
  have hG : G ⊆ supported K {v : (crossingWeb a b t).Var |
      v.1 ∉ [Sum.inl 2, Sum.inr (3 : Fin 4)]} := fun x hx => by
    refine mem_supported.2 fun v hv hv' => ?_
    rcases List.mem_cons.1 hv' with e | e
    · exact (mem_supported.1 (hG₂ hx) hv) e
    · exact (mem_supported.1 (hG₃ hx) hv) (List.mem_singleton.1 e)
  let Q : Polynomial (MvPolynomial (crossingWeb a b t).Var K) :=
    (crossingPoly K t (Sum.inl 0)).map θ * crossingPoly K t (Sum.inr 0)
  let D : Fin ((crossingWeb a b t).size (2 : Fin 4)) → MvPolynomial (crossingWeb a b t).Var K :=
    fun i => ((crossingWeb a b t).unionPoly K [Sum.inl 2, Sum.inr (3 : Fin 4)] -
      Q).coeff ((i : ℕ) + 1)
  set E := (crossingWeb a b t).vertexRow θ (2 : Fin 4) with hE
  have hD' : ∀ i, D i - E i ∈ Ideal.span G := fun i => by
    have e : D i - E i = (crossingWeb a b t).vertexRow θ (0 : Fin 4) (Fin.cast hsz i) := by
      have hp : (crossingWeb a b t).unionPoly K [Sum.inl 2, Sum.inr (3 : Fin 4)] =
          crossingPoly K t (Sum.inl 2) * crossingPoly K t (Sum.inr 3) :=
        (crossingWeb a b t).unionPoly_pair K _ _
      show Polynomial.coeff _ ((i : ℕ) + 1) - Polynomial.coeff _ ((i : ℕ) + 1) =
        Polynomial.coeff _ ((i : ℕ) + 1)
      rw [hθ.vertexDifference_eq.1, hθ.vertexDifference_eq.2.2.1, hp, ← Polynomial.coeff_sub]
      congr 1
      simp only [Q]
      ring
    rw [e]
    exact Ideal.subset_span
      (Set.mem_iUnion₂.2 ⟨(0 : Fin 4), (by decide : (1 : ℕ) < 2), _, rfl⟩)
  have hspan : Ideal.span (G ∪ E '' {i | i < j}) = Ideal.span (G ∪ D '' {i | i < j}) := by
    have hle : ∀ S : Set (MvPolynomial (crossingWeb a b t).Var K),
        Ideal.span G ≤ Ideal.span (G ∪ S) :=
      fun S => Ideal.span_mono Set.subset_union_left
    refine le_antisymm ?_ ?_ <;> rw [Ideal.span_le] <;> rintro x (hx | ⟨i, hi, rfl⟩)
    · exact Ideal.subset_span (Or.inl hx)
    · rw [SetLike.mem_coe, ← sub_sub_cancel (D i) (E i)]
      exact sub_mem (Ideal.subset_span (Or.inr ⟨i, hi, rfl⟩)) (hle _ (hD' i))
    · exact Ideal.subset_span (Or.inl hx)
    · rw [SetLike.mem_coe, ← sub_add_cancel (D i) (E i)]
      exact add_mem (hle _ (hD' i)) (Ideal.subset_span (Or.inr ⟨i, hi, rfl⟩))
  have h1 : D j * q ∈ Ideal.span (G ∪ E '' {i | i < j}) := by
    rw [← sub_add_cancel (D j) (E j), add_mul]
    exact add_mem (Ideal.mul_mem_right _ _
      (Ideal.span_mono Set.subset_union_left (hD' j))) hq
  rw [hspan] at h1 ⊢
  refine (crossingWeb a b t).mem_span_of_union (l := [Sum.inl 2, Sum.inr (3 : Fin 4)])
    (show [(Sum.inl 2 : Fin 4 ⊕ Fin 4), Sum.inr 3].Nodup by decide)
    (m := (crossingWeb a b t).size (2 : Fin 4)) rfl (Q := Q) ?_
    (mul_mem (hθ.mem_coeffSub₀ fun v => segment_notMem_of_decide v rfl rfl)
      (mem_coeffSub _ fun v => segment_notMem_of_decide v rfl rfl)) hG j q h1
  have e : ∀ s, (crossingPoly K t s).coeff 0 = 1 := fun s => coeff_zero_segmentPoly _ _ _
  rw [Polynomial.mul_coeff_zero, Polynomial.coeff_map, e, e, map_one, one_mul]

omit [CharZero K] in
/-- At the top right vertex the corner is linear. -/
theorem regularAt_topRight (hθ : CrossingRowMap t θ) :
    (crossingWeb a b t).RegularAt θ vertexPlace (3 : Fin 4) := by
  have hG : (crossingWeb a b t).rowsBefore θ vertexPlace (3 : Fin 4) ⊆
      supported K {v : (crossingWeb a b t).Var | v.1 ≠ Sum.inl 3} := by
    refine Set.iUnion₂_subset fun v hv => ?_
    obtain rfl | rfl | rfl := (place_lt v).2.2.2 hv
    · exact hθ.range_vertexRow₀ rfl rfl rfl
    · exact hθ.range_vertexRow₁ rfl rfl rfl
    · exact hθ.range_vertexRow₂ rfl rfl rfl
  have hrow : (crossingWeb a b t).vertexRow θ (3 : Fin 4) =
      fun i : Fin ((crossingWeb a b t).size (3 : Fin 4)) =>
        (segmentPoly (crossingWeb a b t).colour K (Sum.inl 3) -
        crossingPoly K t (Sum.inr 3) * crossingPoly K t (Sum.inr 2)).coeff ((i : ℕ) + 1) := by
    funext i
    show Polynomial.coeff _ ((i : ℕ) + 1) = Polynomial.coeff _ ((i : ℕ) + 1)
    rw [hθ.vertexDifference_eq.2.2.2]
    rfl
  intro j q
  rw [hrow]
  exact (crossingWeb a b t).mem_span_of_segment (Sum.inl 3)
    (m := (crossingWeb a b t).size (3 : Fin 4)) (add_zero _)
    (mul_mem (mem_coeffSub _ fun v => segment_ne_of_decide v rfl)
      (mem_coeffSub _ fun v => segment_ne_of_decide v rfl)) hG j q

/-- **The rows are regular.**  The lowering part of the factorization of a web of a crossing is
exact away from the empty set, also after setting the variables at the bottom to zero. -/
theorem isExact (hθ : CrossingRowMap t θ) :
    Koszul.IsExact fun r => θ ((crossingWeb a b t).rowRight K r) := by
  refine (crossingWeb a b t).isExact_of_vertices θ vertexPlace
    (show Function.Injective vertexPlace by decide) ?_
  show ∀ v : Fin 4, (crossingWeb a b t).RegularAt θ vertexPlace v
  intro v
  fin_cases v
  exacts [hθ.regularAt_bottomLeft, hθ.regularAt_bottomRight, hθ.regularAt_topLeft,
    hθ.regularAt_topRight]

end CrossingRowMap

end FoamCat
