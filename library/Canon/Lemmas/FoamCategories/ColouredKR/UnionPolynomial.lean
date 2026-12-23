import Canon.FoamCategories.MarkedWeb
import Canon.Lemmas.FoamCategories.ColouredKR.RootSubstitution
import Canon.Lemmas.FoamCategories.ColouredKR.PowerSum

/-!
# The rows of a web through generating polynomials

The elementary symmetric polynomials of a union of alphabets are the coefficients of the product
of their generating polynomials, so a ring map kills the rows of a web exactly if it takes the
products over the segments leaving and entering each vertex to the same polynomial.  The power
sum of a union is the sum of those of the alphabets, by adjoining the roots.

## Main results

* `FoamCat.MarkedWeb.map_rowRight_eq_zero_iff`: the rows through generating polynomials.
* `FoamCat.MarkedWeb.aeval_powerSum_unionPoly`: additivity of the power sums.
-/

open MvPolynomial

namespace FoamCat

/-- A list of elements evaluates the power sum in the elementary symmetric polynomials. -/
theorem aeval_powerSumInElementary_of_roots (k : Type*) [CommRing k] {A : Type*} [CommRing A]
    [Algebra k A] (N : ℕ) {m : ℕ} (x : Fin m → A) :
    aeval (fun i : Fin m =>
        (∏ l : Fin m, ((1 : Polynomial A) + Polynomial.C (x l) * Polynomial.X)).coeff ((i : ℕ) + 1))
      (powerSumInElementary k m N) = ∑ l, x l ^ (N + 1) := by
  have h := congrArg (aeval x) (aeval_esymm_powerSum k N m)
  rw [← AlgHom.comp_apply, comp_aeval] at h
  have hprod : ∀ j, aeval x (esymm (Fin m) k j) =
      (∏ l : Fin m, ((1 : Polynomial A) + Polynomial.C (x l) * Polynomial.X)).coeff j := fun j => by
    rw [← coeff_prod_lin_univ]
    rw [← AlgHom.coe_toRingHom, ← Polynomial.coeff_map, Polynomial.map_prod]
    simp [ElementarySyzygy.lin]
  simp only [hprod] at h
  rw [h]
  simp [psum]

namespace MarkedWeb

variable {B : Type} {col : B → ℕ} (W : MarkedWeb B col) (k : Type) [CommRing k]

/-- The generating polynomial of the union of the alphabets of a list of segments. -/
noncomputable def unionPoly (l : List (B ⊕ W.Inner)) : Polynomial (MvPolynomial W.Var k) :=
  (l.map (segmentPoly W.colour k)).prod

/-- The elementary symmetric polynomials of a union are the coefficients of its generating
polynomial. -/
theorem esymmUnion_eq (l : List (B ⊕ W.Inner)) (j : ℕ) :
    W.esymmUnion k l j = (W.unionPoly k l).coeff j :=
  rfl

/-- The constant coefficient of the generating polynomial of a union is one. -/
theorem coeff_zero_unionPoly (l : List (B ⊕ W.Inner)) : (W.unionPoly k l).coeff 0 = 1 := by
  induction l with
  | nil => simp [unionPoly]
  | cons s l ih =>
    rw [unionPoly, List.map_cons, List.prod_cons, Polynomial.mul_coeff_zero,
      coeff_zero_segmentPoly, one_mul]
    exact ih

/-- The degree of the generating polynomial of a union is at most its size. -/
theorem natDegree_unionPoly_le (l : List (B ⊕ W.Inner)) :
    (W.unionPoly k l).natDegree ≤ (l.map W.colour).sum := by
  induction l with
  | nil => simp [unionPoly]
  | cons s l ih =>
    rw [unionPoly, List.map_cons, List.prod_cons, List.map_cons, List.sum_cons]
    exact Polynomial.natDegree_mul_le.trans
      (Nat.add_le_add (natDegree_segmentPoly_le W.colour k s) ih)

/-- The generating polynomial of one alphabet. -/
theorem unionPoly_singleton (s : B ⊕ W.Inner) :
    W.unionPoly k [s] = segmentPoly W.colour k s := by
  simp [unionPoly]

/-- The generating polynomial of two alphabets. -/
theorem unionPoly_pair (s s' : B ⊕ W.Inner) :
    W.unionPoly k [s, s'] = segmentPoly W.colour k s * segmentPoly W.colour k s' := by
  simp [unionPoly]

/-- The colours entering a vertex add up to its size. -/
theorem sum_ins_eq_size (v : Fin W.numVertices) : ((W.ins v).map W.colour).sum = W.size v :=
  (W.balanced v).symm

/-- The row of a vertex and a position. -/
noncomputable def rowAt (v : Fin W.numVertices) (i : Fin (W.size v)) : Fin W.numRows :=
  finSigmaFinEquiv ⟨v, i⟩

/-- The vertex and the position of `rowAt`. -/
theorem row_rowAt (v : Fin W.numVertices) (i : Fin (W.size v)) : W.row (W.rowAt v i) = ⟨v, i⟩ :=
  finSigmaFinEquiv.symm_apply_apply _

/-- Every row is the row of its vertex and position. -/
theorem rowAt_row (r : Fin W.numRows) : W.rowAt (W.row r).1 (W.row r).2 = r :=
  finSigmaFinEquiv.apply_symm_apply _

/-- The second entry of a row as a coefficient. -/
theorem rowRight_rowAt (v : Fin W.numVertices) (i : Fin (W.size v)) :
    W.rowRight k (W.rowAt v i) =
      (W.unionPoly k (W.outs v) - W.unionPoly k (W.ins v)).coeff ((i : ℕ) + 1) := by
  rw [rowRight, row_rowAt, Polynomial.coeff_sub]
  rfl

/-- The second entries of the rows at a vertex. -/
theorem rowRight_eq (r : Fin W.numRows) :
    W.rowRight k r = (W.unionPoly k (W.outs (W.row r).1) -
      W.unionPoly k (W.ins (W.row r).1)).coeff (((W.row r).2 : ℕ) + 1) := by
  rw [← W.rowRight_rowAt, rowAt_row]

/-- A ring map kills the rows of a web exactly if it takes the generating polynomials of the
segments leaving and entering each vertex to the same polynomial. -/
theorem map_rowRight_eq_zero_iff {A : Type*} [CommRing A] (φ : MvPolynomial W.Var k →+* A) :
    (∀ r, φ (W.rowRight k r) = 0) ↔
      ∀ v, (W.unionPoly k (W.outs v)).map φ = (W.unionPoly k (W.ins v)).map φ := by
  refine ⟨fun h v => Polynomial.ext fun j => ?_, fun h r => ?_⟩
  · rw [Polynomial.coeff_map, Polynomial.coeff_map]
    rcases j with _ | j
    · rw [coeff_zero_unionPoly, coeff_zero_unionPoly]
    by_cases hj : j < W.size v
    · have h' := h (W.rowAt v ⟨j, hj⟩)
      rwa [rowRight_rowAt, Polynomial.coeff_sub, map_sub, sub_eq_zero] at h'
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt, Polynomial.coeff_eq_zero_of_natDegree_lt]
      · exact lt_of_le_of_lt (W.natDegree_unionPoly_le k _) (by rw [sum_ins_eq_size]; omega)
      · exact lt_of_le_of_lt (W.natDegree_unionPoly_le k _) (by rw [size] at hj; omega)
  · rw [rowRight_eq, Polynomial.coeff_sub, map_sub, ← Polynomial.coeff_map, ← Polynomial.coeff_map,
      h, sub_self]

/-- The power sum of the alphabet of one segment. -/
noncomputable def segmentPower (N : ℕ) (s : B ⊕ W.Inner) : MvPolynomial W.Var k :=
  aeval (fun i : Fin (W.colour s) => X ⟨s, i⟩) (powerSumInElementary k (W.colour s) N)

variable {K : Type} [Field K] [CharZero K] [DecidableEq (B ⊕ W.Inner)]

/-- The substitution of roots for the alphabets of a list of segments. -/
noncomputable def rootsOf :
    List (B ⊕ W.Inner) → MvPolynomial W.Var K →ₐ[K] MvPolynomial W.Var K
  | [] => AlgHom.id K _
  | s :: l => (rootHom W.colour K s).comp (rootsOf l)

/-- The substitution of roots is injective. -/
theorem rootsOf_injective :
    ∀ l, Function.Injective (W.rootsOf (K := K) l)
  | [] => Function.injective_id
  | s :: l => (rootHom_injective s).comp (rootsOf_injective l)

omit [CharZero K] in
/-- The substitution of roots fixes the alphabets outside the list. -/
theorem rootsOf_X_of_notMem :
    ∀ (l : List (B ⊕ W.Inner)) (v : W.Var), v.1 ∉ l → W.rootsOf (K := K) l (X v) = X v
  | [], v, _ => rfl
  | s :: l, v, h => by
    rw [List.mem_cons, not_or] at h
    rw [rootsOf, AlgHom.comp_apply, rootsOf_X_of_notMem l v h.2, rootHom_X_of_ne h.1]

omit [CharZero K] in
/-- The substitution of roots factors the alphabets of the list. -/
theorem map_segmentPoly_rootsOf :
    ∀ (l : List (B ⊕ W.Inner)), l.Nodup → ∀ s ∈ l,
      (segmentPoly W.colour K s).map (W.rootsOf l).toRingHom =
        ∏ i : Fin (W.colour s), ElementarySyzygy.lin (⟨s, i⟩ : W.Var)
  | [], _, _, h => absurd h List.not_mem_nil
  | a :: l, hl, s, hs => by
    rw [List.nodup_cons] at hl
    rw [rootsOf, AlgHom.toRingHom_eq_coe, AlgHom.comp_toRingHom, ← Polynomial.map_map]
    rcases List.mem_cons.1 hs with rfl | hs
    · rw [show (segmentPoly W.colour K s).map ((W.rootsOf l : _ →ₐ[K] _) : _ →+* _) =
          segmentPoly W.colour K s from map_segmentPoly _ s (coeff_zero_segmentPoly _ _ _)
        (natDegree_segmentPoly_le _ _ _) fun i => by
          rw [RingHom.coe_coe, rootsOf_X_of_notMem W l ⟨s, i⟩ hl.1, coeff_succ_segmentPoly,
            dif_pos i.isLt]]
      exact map_segmentPoly_rootHom s
    · have hne : s ≠ a := fun e => hl.1 (e ▸ hs)
      have h := map_segmentPoly_rootsOf l hl.2 s hs
      rw [AlgHom.toRingHom_eq_coe] at h
      rw [h, Polynomial.map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [ElementarySyzygy.lin, rootHom_X_of_ne (v := (⟨s, i⟩ : W.Var)) hne]

/-- The variables that stand for the roots of the alphabets of a list of segments. -/
def rootList (l : List (B ⊕ W.Inner)) : List W.Var :=
  l.flatMap fun s => List.ofFn fun i : Fin (W.colour s) => (⟨s, i⟩ : W.Var)

omit [DecidableEq (B ⊕ W.Inner)] in
/-- There are as many roots as the colours add up to. -/
theorem length_rootList (l : List (B ⊕ W.Inner)) :
    (W.rootList l).length = (l.map W.colour).sum := by
  simp [rootList, List.length_flatMap]

omit [DecidableEq (B ⊕ W.Inner)] in
/-- The roots of the alphabets of a list are those of its segments. -/
theorem fst_mem_of_mem_rootList {l : List (B ⊕ W.Inner)} {v : W.Var} (h : v ∈ W.rootList l) :
    v.1 ∈ l := by
  obtain ⟨s, hs, hv⟩ := List.mem_flatMap.1 h
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hv
  exact hs

omit [DecidableEq (B ⊕ W.Inner)] in
/-- The roots of different alphabets are different. -/
theorem nodup_rootList {l : List (B ⊕ W.Inner)} (hl : l.Nodup) : (W.rootList l).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun s _ => List.nodup_ofFn.2 fun i j h => by simpa using h, ?_⟩
  refine hl.imp fun {s s'} hne v hv hv' => hne ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hv
  obtain ⟨j, hj⟩ := List.mem_ofFn.1 hv'
  exact (congrArg Sigma.fst hj).symm

omit [CharZero K] in
/-- The substitution of roots factors the generating polynomial of a union. -/
theorem map_unionPoly_rootsOf {l : List (B ⊕ W.Inner)} (hl : l.Nodup) :
    (W.unionPoly K l).map (W.rootsOf l).toRingHom =
      ∏ i : Fin (W.rootList l).length, ElementarySyzygy.lin ((W.rootList l)[(i : ℕ)]) := by
  rw [Fin.prod_univ_fun_getElem (W.rootList l) (ElementarySyzygy.lin (k := K))]
  simp only [rootList, unionPoly, List.map_flatMap, Polynomial.map_list_prod, List.map_map]
  rw [List.flatMap, List.prod_flatten, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun s hs => ?_)
  rw [Function.comp_apply, Function.comp_apply, W.map_segmentPoly_rootsOf l hl s hs,
    List.map_ofFn, List.prod_ofFn]
  rfl

omit [CharZero K] in
/-- The substitution of roots fixes the polynomials free of the alphabets of the list. -/
theorem rootsOf_eq_self {l : List (B ⊕ W.Inner)} {p : MvPolynomial W.Var K}
    (hp : p ∈ supported K {v : W.Var | v.1 ∉ l}) : W.rootsOf l p = p := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    exact W.rootsOf_X_of_notMem l v hv
  | algebraMap c => exact AlgHom.commutes _ c
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

/-- An element lies in an ideal if its image with roots lies in the ideal of the images. -/
theorem mem_span_of_rootsOf_mem :
    ∀ (l : List (B ⊕ W.Inner)) {G : Set (MvPolynomial W.Var K)} {p : MvPolynomial W.Var K},
      W.rootsOf l p ∈ Ideal.span (W.rootsOf l '' G) → p ∈ Ideal.span G
  | [], G, p, h => by simpa [rootsOf] using h
  | s :: l, G, p, h => by
    refine mem_span_of_rootsOf_mem l (mem_span_of_rootHom_mem s ?_)
    rw [Set.image_image]
    simpa [rootsOf] using h

/-- **The power sums are additive.**  The power sum of a union of different alphabets is the sum
of those of the alphabets. -/
theorem aeval_powerSum_unionPoly (N : ℕ) {l : List (B ⊕ W.Inner)} (hl : l.Nodup) {m : ℕ}
    (hm : (l.map W.colour).sum = m) :
    aeval (fun i : Fin m => W.esymmUnion K l ((i : ℕ) + 1)) (powerSumInElementary K m N) =
      (l.map (W.segmentPower K N)).sum := by
  apply W.rootsOf_injective l
  let ψ := W.rootsOf (K := K) l
  subst hm
  rw [← W.length_rootList l]
  have hprod : (W.unionPoly K l).map ψ.toRingHom = ∏ i : Fin (W.rootList l).length,
      ((1 : Polynomial (MvPolynomial W.Var K)) +
        Polynomial.C (X ((W.rootList l)[(i : ℕ)])) * Polynomial.X) :=
    W.map_unionPoly_rootsOf hl
  have hseg : ∀ s ∈ l, ψ (W.segmentPower K N s) =
      ∑ i : Fin (W.colour s), (X (⟨s, i⟩ : W.Var) : MvPolynomial W.Var K) ^ (N + 1) := by
    intro s hs
    rw [segmentPower, ← AlgHom.comp_apply, comp_aeval,
      ← aeval_powerSumInElementary_of_roots K N fun i : Fin (W.colour s) =>
        (X (⟨s, i⟩ : W.Var) : MvPolynomial W.Var K)]
    refine congrArg (fun g => aeval g _) (_root_.funext fun i => ?_)
    have h := congrArg (fun P => Polynomial.coeff P ((i : ℕ) + 1))
      (W.map_segmentPoly_rootsOf (K := K) l hl s hs)
    simp only [Polynomial.coeff_map, coeff_succ_segmentPoly, dif_pos i.isLt] at h
    exact h
  have hcoeff : (fun i : Fin (W.rootList l).length => ψ (W.esymmUnion K l ((i : ℕ) + 1))) =
      fun i => (∏ j : Fin (W.rootList l).length, ((1 : Polynomial (MvPolynomial W.Var K)) +
        Polynomial.C (X ((W.rootList l)[(j : ℕ)])) * Polynomial.X)).coeff ((i : ℕ) + 1) := by
    funext i
    rw [← hprod, Polynomial.coeff_map, esymmUnion_eq]
    rfl
  rw [map_list_sum, List.map_map, ← AlgHom.comp_apply, comp_aeval, hcoeff,
    aeval_powerSumInElementary_of_roots K N
      (fun i : Fin (W.rootList l).length => X ((W.rootList l)[(i : ℕ)])),
    List.map_congr_left (f := ⇑(W.rootsOf l) ∘ W.segmentPower K N) (g := fun s =>
      ∑ i : Fin (W.colour s), (X (⟨s, i⟩ : W.Var) : MvPolynomial W.Var K) ^ (N + 1))
      (fun s hs => hseg s hs)]
  rw [Fin.sum_univ_fun_getElem (W.rootList l)
    (fun v => (X v : MvPolynomial W.Var K) ^ (N + 1))]
  simp only [rootList, List.map_flatMap]
  rw [List.flatMap, List.sum_flatten, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun s _ => by simp [List.sum_ofFn])

end MarkedWeb

end FoamCat
