import Canon.Lemmas.FoamCategories.ColouredKR.CrossingMaps
import Canon.Lemmas.FoamCategories.ColouredKR.HomogeneousPart
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Tactic.NormNum

/-!
# The degree of a step of a crossing and the composite of two

The maps of rings of a step are linear over the ring of the corners and homogeneous of the weight
that gives their extensions the degree `1`.  Two steps in a row compose to zero: the polynomial
reduced at the two roots is symmetric in them.

## Main results

* `FoamCat.downMap_downMap`, `FoamCat.upMap_upMap`: the composites vanish.
-/

open Polynomial

namespace FoamCat

variable {a b : ℕ} {k : Type} [CommRing k]

/-- The shift of the factorization of a web of a crossing. -/
theorem shift_crossingWeb (t : CrossingState a b) :
    (crossingWeb a b t).shift = ((b : ℤ) - (t.1 : ℕ)) ^ 2 - a * b := by
  have hb : (t.1 : ℕ) ≤ b := Nat.lt_succ_iff.1 t.1.isLt
  show -∑ v : Fin 4, ((MarkedWeb.pairProductSum
    (((crossingWeb a b t).outs v).map (crossingWeb a b t).colour) : ℕ) : ℤ) = _
  rw [Fin.sum_univ_four]
  simp [crossingWeb, MarkedWeb.pairProductSum, MarkedWeb.colour, cornerColour,
    Nat.cast_sub hb, Nat.cast_sub t.2]
  ring

/-- The coefficients of the generating polynomial of a segment are homogeneous. -/
theorem isWeightedHomogeneous_crossingPoly (t : CrossingState a b) (s : Fin 4 ⊕ Fin 4) (j : ℕ) :
    MvPolynomial.IsWeightedHomogeneous MarkedWeb.varDegree ((crossingPoly k t s).coeff j)
      (2 * (j : ℤ)) := by
  have h := isGradedPoly_segmentPoly (crossingWeb a b t).colour k s j
  rw [zero_sub, ← neg_mul, neg_neg] at h
  exact h

/-- The coefficients of a corner in a step are homogeneous. -/
theorem isGradedPoly_corner (t : CrossingState a b) (s : Fin 4 ⊕ Fin 4) (j : ℕ) :
    IsGradedPoly MarkedWeb.varDegree 2 (((crossingPoly k t s).map C).coeff j) (2 * (j : ℤ)) := by
  rw [coeff_map]
  exact isGradedPoly_C (isWeightedHomogeneous_crossingPoly t s j)

/-- The coefficients of a segment with a root added are homogeneous. -/
theorem isGradedPoly_addRoot (t : CrossingState a b) (s : Fin 4 ⊕ Fin 4) (j : ℕ) :
    IsGradedPoly MarkedWeb.varDegree 2 ((addRoot (k := k) t s).coeff (j + 1))
      (2 * (((j + 1 : ℕ)) : ℤ)) := by
  rw [addRoot, mul_add, mul_one, ← mul_assoc, mul_comm ((crossingPoly k t s).map C) (C X),
    mul_assoc, coeff_add, coeff_C_mul, coeff_mul_X]
  refine (isGradedPoly_corner t s _).add ?_
  rw [Nat.cast_succ, mul_add, mul_one, add_comm]
  exact isGradedPoly_X.mul (isGradedPoly_corner t s _)

/-- The coefficients of a segment with a root taken out are homogeneous. -/
theorem isGradedPoly_removeRoot (t : CrossingState a b) (s : Fin 4 ⊕ Fin 4) (m j : ℕ) :
    IsGradedPoly MarkedWeb.varDegree 2 ((removeRoot (k := k) t s m).coeff j) (2 * (j : ℤ)) := by
  rw [removeRoot, truncPoly, finsetSum_coeff]
  refine IsGradedPoly.sum fun i _ => ?_
  rw [coeff_C_mul_X_pow]
  split_ifs with h
  · subst h
    exact isGradedPoly_dropRoot
      (fun l => isGradedPoly_C (isWeightedHomogeneous_crossingPoly t s l)) j
  · exact isGradedPoly_zero _

/-- A map of rings given by homogeneous coefficients respects weights. -/
theorem isGradedPoly_segmentHom {t t' : CrossingState a b}
    {Q : Fin 4 ⊕ Fin 4 → (MvPolynomial (crossingWeb a b t').Var k)[X][X]}
    (hQ : ∀ s j, IsGradedPoly MarkedWeb.varDegree 2 ((Q s).coeff (j + 1))
      (2 * (((j + 1 : ℕ)) : ℤ)))
    {p : MvPolynomial (crossingWeb a b t).Var k} {e : ℤ}
    (hp : MvPolynomial.IsWeightedHomogeneous MarkedWeb.varDegree p e) :
    IsGradedPoly MarkedWeb.varDegree 2 (segmentHom (k := k) t Q p) e :=
  isGradedPoly_aeval (fun v => by simpa [MarkedWeb.varDegree] using hQ v.1 v.2) hp

/-- The root polynomial of a segment is homogeneous. -/
theorem isGradedPoly_segmentRoots [Nontrivial k] (t : CrossingState a b) (s : Fin 4 ⊕ Fin 4) :
    IsGradedPoly MarkedWeb.varDegree 2 (segmentRoots k t s)
        (2 * ((segmentRoots k t s).natDegree : ℤ)) ∧
      (segmentRoots k t s).natDegree = (crossingWeb a b t).colour s := by
  have h : (segmentRoots k t s).natDegree = (crossingWeb a b t).colour s :=
    natDegree_rootPoly (coeff_zero_crossingPoly t s) _
  rw [h]
  exact ⟨isGradedPoly_rootPoly (isWeightedHomogeneous_crossingPoly t s) _, rfl⟩

/-- The weight of a step downwards. -/
theorem isWeightedHomogeneous_downMap [Nontrivial k] (t t' : CrossingState a b)
    {p : MvPolynomial (crossingWeb a b t).Var k} {e : ℤ}
    (hp : MvPolynomial.IsWeightedHomogeneous MarkedWeb.varDegree p e) :
    MvPolynomial.IsWeightedHomogeneous MarkedWeb.varDegree (downMap k t t' p)
      (e - 2 * ((b - t.1 : ℕ) : ℤ)) := by
  refine isWeightedHomogeneous_topCoeff (monic_segmentRoots t' _)
    (isGradedPoly_segmentRoots t' _).1 (isGradedPoly_segmentHom (fun s j => ?_) hp) _
  rcases s with i | i
  · exact isGradedPoly_corner t' _ _
  · fin_cases i
    · exact isGradedPoly_addRoot t' _ j
    · exact isGradedPoly_addRoot t' _ j
    · exact isGradedPoly_removeRoot t' _ _ _
    · exact isGradedPoly_addRoot t' _ j

/-- The weight of a step upwards. -/
theorem isWeightedHomogeneous_upMap [Nontrivial k] (t t' : CrossingState a b)
    {p : MvPolynomial (crossingWeb a b t).Var k} {e : ℤ}
    (hp : MvPolynomial.IsWeightedHomogeneous MarkedWeb.varDegree p e) :
    MvPolynomial.IsWeightedHomogeneous MarkedWeb.varDegree (upMap k t t' p)
      (e + 2 * (b : ℤ) - 2 * ((t.1 : ℕ) : ℤ)) := by
  obtain ⟨hM, hd⟩ := isGradedPoly_segmentRoots (k := k) t' (Sum.inl 2)
  rw [hd] at hM
  change IsGradedPoly MarkedWeb.varDegree 2 _ (2 * (b : ℤ)) at hM
  refine isWeightedHomogeneous_topCoeff (monic_segmentRoots t' _)
    (isGradedPoly_segmentRoots t' _).1 ((isGradedPoly_segmentHom (fun s j => ?_) hp).mul hM) _
  rcases s with i | i
  · exact isGradedPoly_corner t' _ _
  · fin_cases i
    · exact isGradedPoly_removeRoot t' _ _ _
    · exact isGradedPoly_removeRoot t' _ _ _
    · exact isGradedPoly_addRoot t' _ j
    · exact isGradedPoly_removeRoot t' _ _ _

/-- A map of rings that fixes the corners is linear over their ring. -/
theorem segmentHom_boundaryInclusion (t t' : CrossingState a b)
    {Q : Fin 4 ⊕ Fin 4 → (MvPolynomial (crossingWeb a b t').Var k)[X][X]}
    (hQ : ∀ i, Q (Sum.inl i) = (crossingPoly k t' (Sum.inl i)).map C)
    (q : MvPolynomial (crossingWeb a b t).BoundaryVar k) :
    segmentHom (k := k) t Q ((crossingWeb a b t).boundaryInclusion k q) =
      C ((crossingWeb a b t').boundaryInclusion k q) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [segmentHom, MarkedWeb.boundaryInclusion]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp]
    congr 1
    simp only [segmentHom, MarkedWeb.boundaryInclusion, MvPolynomial.rename_X,
      MvPolynomial.aeval_X]
    show (Q (Sum.inl v.1)).coeff ((v.2 : ℕ) + 1) = _
    rw [hQ, coeff_map]
    congr 1
    exact (coeff_succ_segmentPoly (crossingWeb a b t').colour k (Sum.inl v.1) v.2).trans
      (dif_pos v.2.isLt)

/-- A step downwards is linear over the ring of the corners. -/
theorem downMap_boundaryInclusion (t t' : CrossingState a b)
    (q : MvPolynomial (crossingWeb a b t).BoundaryVar k)
    (p : MvPolynomial (crossingWeb a b t).Var k) :
    downMap k t t' ((crossingWeb a b t).boundaryInclusion k q * p) =
      (crossingWeb a b t').boundaryInclusion k q * downMap k t t' p := by
  simp only [downMap, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul,
    LinearMap.restrictScalars_apply]
  rw [segmentHom_boundaryInclusion t t' fun i => rfl, topCoeff_C_mul]

/-- A step upwards is linear over the ring of the corners. -/
theorem upMap_boundaryInclusion (t t' : CrossingState a b)
    (q : MvPolynomial (crossingWeb a b t).BoundaryVar k)
    (p : MvPolynomial (crossingWeb a b t).Var k) :
    upMap k t t' ((crossingWeb a b t).boundaryInclusion k q * p) =
      (crossingWeb a b t').boundaryInclusion k q * upMap k t t' p := by
  simp only [upMap, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul,
    LinearMap.restrictScalars_apply, LinearMap.mulRight_apply]
  rw [segmentHom_boundaryInclusion t t' fun i => rfl, mul_assoc, topCoeff_C_mul]

section Two

variable {A : Type*} [CommRing A] {t : CrossingState a b}

/-- A segment with a root taken out, after a map of rings. -/
theorem map_removeRoot (ψ : (MvPolynomial (crossingWeb a b t).Var k)[X] →+* A)
    (s : Fin 4 ⊕ Fin 4) (m : ℕ) :
    (removeRoot t s m).map ψ =
      truncPoly (dropRoot (ψ X) fun i => ψ (C ((crossingPoly k t s).coeff i))) (m + 1) := by
  rw [removeRoot, truncPoly, truncPoly, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, map_dropRoot]
  rfl

/-- The coefficients of a generating polynomial of the first members of a sequence. -/
theorem coeff_truncPoly {e : ℕ → A} {m i : ℕ} (h : i < m) : (truncPoly e m).coeff i = e i := by
  rw [truncPoly, finsetSum_coeff, Finset.sum_eq_single i
    (fun j _ hj => by rw [coeff_C_mul_X_pow, if_neg hj.symm])
    (fun hi => absurd (Finset.mem_range.2 h) hi), coeff_C_mul_X_pow, if_pos rfl]

/-- A map of rings is fixed by the exchange of two roots if its values at the generating
polynomials are. -/
theorem swap_map_segmentHom {t' t'' : CrossingState a b}
    {Q : Fin 4 ⊕ Fin 4 → (MvPolynomial (crossingWeb a b t').Var k)[X][X]}
    {Q' : Fin 4 ⊕ Fin 4 → (MvPolynomial (crossingWeb a b t'').Var k)[X][X]}
    (h : ∀ s, ((Q s).map (mapRingHom (segmentHom (k := k) t' Q').toRingHom)).map
        (Bivariate.swap (R := MvPolynomial (crossingWeb a b t'').Var k)).toRingHom =
      (Q s).map (mapRingHom (segmentHom (k := k) t' Q').toRingHom))
    (p : MvPolynomial (crossingWeb a b t).Var k) :
    Bivariate.swap ((segmentHom (k := k) t Q p).map (segmentHom (k := k) t' Q').toRingHom) =
      (segmentHom (k := k) t Q p).map (segmentHom (k := k) t' Q').toRingHom := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [show segmentHom (k := k) t Q (MvPolynomial.C c) = C (MvPolynomial.C c) from
        (segmentHom (k := k) t Q).commutes c, map_C,
      show (segmentHom (k := k) t' Q').toRingHom (MvPolynomial.C c) = C (MvPolynomial.C c) from
        (segmentHom (k := k) t' Q').commutes c]
    exact Bivariate.swap_C_C _
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, Polynomial.map_mul, map_mul, hp]
    congr 1
    have := congrArg (coeff · ((v.2 : ℕ) + 1)) (h v.1)
    simpa [segmentHom, coeff_map] using this

/-- A corner is fixed by the exchange. -/
theorem swap_corner {t' t'' : CrossingState a b}
    {Q' : Fin 4 ⊕ Fin 4 → (MvPolynomial (crossingWeb a b t'').Var k)[X][X]} (i : Fin 4)
    (hQ' : (crossingPoly k t' (Sum.inl i)).map (segmentHom (k := k) t' Q').toRingHom =
      (crossingPoly k t'' (Sum.inl i)).map C) :
    (((crossingPoly k t' (Sum.inl i)).map C).map
        (mapRingHom (segmentHom (k := k) t' Q').toRingHom)).map
      (Bivariate.swap (R := MvPolynomial (crossingWeb a b t'').Var k)).toRingHom =
    ((crossingPoly k t' (Sum.inl i)).map C).map
      (mapRingHom (segmentHom (k := k) t' Q').toRingHom) := by
  ext1 j
  have h := congrArg (coeff · j) hQ'
  simp only [coeff_map] at h ⊢
  rw [coe_mapRingHom, map_C]
  exact (congrArg (fun x => Bivariate.swap (C x)) h).trans
    ((Bivariate.swap_C_C _).trans (congrArg C h.symm))

/-- A segment with two roots added is fixed by their exchange. -/
theorem swap_addRoot {t' t'' : CrossingState a b}
    {Q' : Fin 4 ⊕ Fin 4 → (MvPolynomial (crossingWeb a b t'').Var k)[X][X]} (s : Fin 4 ⊕ Fin 4)
    (hQ' : (crossingPoly k t' s).map (segmentHom (k := k) t' Q').toRingHom = addRoot t'' s) :
    ((addRoot t' s).map (mapRingHom (segmentHom (k := k) t' Q').toRingHom)).map
      (Bivariate.swap (R := MvPolynomial (crossingWeb a b t'').Var k)).toRingHom =
    (addRoot t' s).map (mapRingHom (segmentHom (k := k) t' Q').toRingHom) := by
  have e : (addRoot t' s).map (mapRingHom (segmentHom (k := k) t' Q').toRingHom) =
      (crossingPoly k t'' s).map (C.comp C) * (1 + C (C X) * X) * (1 + C X * X) := by
    refine (map_addRoot (A := (MvPolynomial (crossingWeb a b t'').Var k)[X][X])
      (mapRingHom (segmentHom (k := k) t' Q').toRingHom) s).trans ?_
    rw [mapRingHom_comp_C, ← Polynomial.map_map, hQ', coe_mapRingHom, map_X]
    congr 1
    exact map_addRoot (A := (MvPolynomial (crossingWeb a b t'').Var k)[X][X]) C s
  refine (congrArg _ e).trans (Eq.trans ?_ e.symm)
  rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_map]
  simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul, map_C, map_X]
  rw [show (Bivariate.swap (R := MvPolynomial (crossingWeb a b t'').Var k)).toRingHom.comp
      (C.comp C) = C.comp C from RingHom.ext fun r => Bivariate.swap_C_C r]
  simp [Bivariate.swap_X, Bivariate.swap_Y]
  ring

/-- A segment with two roots taken out is fixed by their exchange. -/
theorem swap_removeRoot {t' t'' : CrossingState a b}
    {Q' : Fin 4 ⊕ Fin 4 → (MvPolynomial (crossingWeb a b t'').Var k)[X][X]} (s : Fin 4 ⊕ Fin 4)
    {m : ℕ}
    (hQ' : (crossingPoly k t' s).map (segmentHom (k := k) t' Q').toRingHom =
      removeRoot t'' s (m + 1)) :
    ((removeRoot t' s m).map (mapRingHom (segmentHom (k := k) t' Q').toRingHom)).map
      (Bivariate.swap (R := MvPolynomial (crossingWeb a b t'').Var k)).toRingHom =
    (removeRoot t' s m).map (mapRingHom (segmentHom (k := k) t' Q').toRingHom) := by
  set e : ℕ → (MvPolynomial (crossingWeb a b t'').Var k)[X][X] :=
    fun i => C (C ((crossingPoly k t'' s).coeff i)) with he
  have hfix : (removeRoot t' s m).map (mapRingHom (segmentHom (k := k) t' Q').toRingHom) =
      truncPoly (dropRoot X (dropRoot (C X) e)) (m + 1) := by
    refine (map_removeRoot (A := (MvPolynomial (crossingWeb a b t'').Var k)[X][X])
      (mapRingHom (segmentHom (k := k) t' Q').toRingHom) s m).trans ?_
    simp only [coe_mapRingHom, map_X, map_C]
    refine Finset.sum_congr rfl fun i hi => ?_
    congr 2
    refine dropRoot_congr _ i fun j hj => ?_
    rw [Finset.mem_range] at hi
    have h := congrArg (coeff · j) hQ'
    simp only [coeff_map, removeRoot, coeff_truncPoly (show j < m + 1 + 1 by omega)] at h
    exact (congrArg C h).trans (map_dropRoot C X _ j)
  refine (congrArg _ hfix).trans (Eq.trans ?_ hfix.symm)
  rw [truncPoly, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X]
  congr 2
  refine (map_dropRoot (A := (MvPolynomial (crossingWeb a b t'').Var k)[X][X])
    (B := (MvPolynomial (crossingWeb a b t'').Var k)[X][X]) _ _ _ i).trans ?_
  rw [show _ ∘ dropRoot (C X) e = dropRoot X e from funext fun l =>
    (map_dropRoot (A := (MvPolynomial (crossingWeb a b t'').Var k)[X][X])
      (B := (MvPolynomial (crossingWeb a b t'').Var k)[X][X])
      (Bivariate.swap (R := MvPolynomial (crossingWeb a b t'').Var k)).toRingHom
      (C X) e l).trans (by simp [he, Function.comp_def, Bivariate.swap_X, Bivariate.swap_C_C])]
  simp [dropRoot_comm, Bivariate.swap_Y]

/-- The modulus of the first of two reductions is the quotient of that of the second. -/
theorem sub_mul_segmentRoots {t' t'' : CrossingState a b}
    {Q' : Fin 4 ⊕ Fin 4 → (MvPolynomial (crossingWeb a b t'').Var k)[X][X]} (s : Fin 4 ⊕ Fin 4)
    {n : ℕ} (hn : (crossingWeb a b t').colour s = n + 1)
    (hn' : (crossingWeb a b t'').colour s = n + 2)
    (hQ' : (crossingPoly k t' s).map (segmentHom (k := k) t' Q').toRingHom =
      removeRoot t'' s (n + 1)) :
    (X - C X) * (segmentRoots k t' s).map (segmentHom (k := k) t' Q').toRingHom =
      (segmentRoots k t'' s).map C - C (segmentRoots k t'' s) := by
  set e : ℕ → (MvPolynomial (crossingWeb a b t'').Var k)[X] :=
    fun i => C ((crossingPoly k t'' s).coeff i) with he
  have hW : rootPoly e (n + 2) = (segmentRoots k t'' s).map C := by
    rw [segmentRoots, map_rootPoly, hn']
    rfl
  have hV : (segmentRoots k t' s).map (segmentHom (k := k) t' Q').toRingHom =
      rootPoly (dropRoot X e) (n + 1) := by
    rw [segmentRoots, map_rootPoly, hn]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have h := congrArg (coeff · i) hQ'
    simp only [coeff_map] at h
    congr 3
    exact h.trans (coeff_truncPoly (by omega))
  rw [hV, sub_mul_rootPoly_dropRoot, hW, eval_map, eval₂_C_X]

end Two

variable {K : Type} [Field K] [CharZero K]

/-- **Two steps downwards compose to zero.** -/
theorem downMap_downMap {t t' t'' : CrossingState a b} (h : (t'.1 : ℕ) + 1 = t.1)
    (h' : (t''.1 : ℕ) + 1 = t'.1) (p : MvPolynomial (crossingWeb a b t).Var K) :
    downMap K t' t'' (downMap K t t' p) = 0 := by
  have hb : (t.1 : ℕ) ≤ b := Nat.lt_succ_iff.1 t.1.isLt
  have hσ := map_crossingPoly_down (k := K) h'
  set σ := (segmentHom (k := K) t' (downImage K t' t'')).toRingHom with hσdef
  simp only [downMap, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    LinearMap.restrictScalars_apply]
  rw [show segmentHom (k := K) t' (downImage K t' t'') _ = σ _ from rfl,
    map_topCoeff σ (monic_segmentRoots t' _), show b - t'.1 = b - t.1 + 1 by omega]
  refine topCoeff_topCoeff_eq_zero ((monic_segmentRoots t' _).map σ) ?_
    (monic_segmentRoots t'' _) ?_ ?_ ?_
  · refine degree_map_le.trans ((monic_rootPoly (coeff_zero_crossingPoly t' _) _).2.trans ?_)
    exact_mod_cast (show b - t'.1 ≤ b - t.1 + 1 by omega)
  · rw [(isGradedPoly_segmentRoots t'' _).2]
    show b - t''.1 = b - t.1 + 2
    omega
  · refine sub_mul_segmentRoots _ (show b - t'.1 = b - t.1 + 1 by omega)
      (show b - t''.1 = b - t.1 + 2 by omega) ((hσ _).trans ?_)
    rw [show b - t.1 + 1 = b - t'.1 by omega]
    rfl
  · refine swap_map_segmentHom (fun s => ?_) p
    rcases s with i | i
    · exact swap_corner i (hσ _)
    · fin_cases i
      · exact swap_addRoot _ (hσ _)
      · exact swap_addRoot _ (hσ _)
      · exact swap_removeRoot _ ((hσ _).trans (by
          rw [show b - t.1 + 1 = b - t'.1 by omega]; rfl))
      · exact swap_addRoot _ (hσ _)

/-- **Two steps upwards compose to zero.** -/
theorem upMap_upMap {t t' t'' : CrossingState a b} (h : (t.1 : ℕ) + 1 = t'.1)
    (h' : (t'.1 : ℕ) + 1 = t''.1) (p : MvPolynomial (crossingWeb a b t).Var K) :
    upMap K t' t'' (upMap K t t' p) = 0 := by
  have hat := t.2
  have hb : (t''.1 : ℕ) ≤ b := Nat.lt_succ_iff.1 t''.1.isLt
  have hσ := map_crossingPoly_up (k := K) h'
  set σ := (segmentHom (k := K) t' (upImage K t' t'')).toRingHom with hσdef
  simp only [upMap, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    LinearMap.restrictScalars_apply, LinearMap.mulRight_apply]
  rw [show segmentHom (k := K) t' (upImage K t' t'') _ = σ _ from rfl,
    map_topCoeff σ (monic_segmentRoots t' _), mul_comm _ (segmentRoots K t'' (Sum.inl 2)),
    ← topCoeff_C_mul, show (t'.1 : ℕ) = t.1 + 1 by omega]
  refine topCoeff_topCoeff_eq_zero ((monic_segmentRoots t' _).map σ) ?_
    (monic_segmentRoots t'' _) ?_ ?_ ?_
  · refine degree_map_le.trans ((monic_rootPoly (coeff_zero_crossingPoly t' _) _).2.trans ?_)
    exact_mod_cast (show (t'.1 : ℕ) ≤ t.1 + 1 by omega)
  · rw [(isGradedPoly_segmentRoots t'' _).2]
    show (t''.1 : ℕ) = t.1 + 2
    omega
  · refine sub_mul_segmentRoots _ (show (t'.1 : ℕ) = t.1 + 1 by omega)
      (show (t''.1 : ℕ) = t.1 + 2 by omega) ((hσ _).trans ?_)
    rw [show (t.1 : ℕ) + 1 = t'.1 by omega]
    rfl
  · have hM : (segmentRoots K t' (Sum.inl 2)).map σ = (segmentRoots K t'' (Sum.inl 2)).map C := by
      rw [segmentRoots, segmentRoots, map_rootPoly, map_rootPoly]
      congr 1
      funext j
      have := congrArg (coeff · j) (hσ (Sum.inl 2))
      simpa [coeff_map, upImage] using this
    rw [Polynomial.map_mul, hM, map_mul, map_mul, Bivariate.swap_C, Bivariate.swap_map_C]
    rw [swap_map_segmentHom (fun s => ?_) p]
    · simp only [hσdef]
      ring
    rcases s with i | i
    · exact swap_corner i (hσ _)
    · fin_cases i
      · exact swap_removeRoot _ ((hσ _).trans (by
          rw [show (t.1 : ℕ) + 1 = t'.1 by omega]; rfl))
      · exact swap_removeRoot _ ((hσ _).trans (by
          rw [show a + t.1 + 1 = a + t'.1 by omega]; rfl))
      · exact swap_addRoot _ (hσ _)
      · exact swap_removeRoot _ ((hσ _).trans (by
          rw [show a + t.1 - b + 1 = a + t'.1 - b by omega]; rfl))

end FoamCat
