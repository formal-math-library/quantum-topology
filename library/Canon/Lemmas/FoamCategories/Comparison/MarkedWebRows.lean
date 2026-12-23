/-
Potentials, exactness and contractibility of the factorizations of layered marked webs.
-/
import Canon.Lemmas.FoamCategories.ColouredKR.CrossingRegular
import Canon.Lemmas.FoamCategories.ColouredKR.HomogeneousPart
import Canon.Lemmas.FoamCategories.Comparison.Contraction
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-!
# The rows of layered webs

The rows of a web add up to the power sums of the segments that leave a vertex minus those of the
segments that enter one, so only the boundary remains.  If the segments have ranks that are
constant on those leaving a vertex and larger on those entering it, then at each vertex, taken in
the order of decreasing rank, the elementary symmetric polynomials of the segments leaving it are
new, so the rows are regular, also after a substitution in the boundary alphabets that enter.  At
a vertex of more than `N` strands the raising entry of the row `N + 1` is `± (N + 1)`, so in
characteristic zero the web is contractible.

## Main definitions

* `FoamCat.boundaryPower`: the power sum of a boundary alphabet.
* `FoamCat.MarkedWeb.stabilisation`: the factorization of a web over the ring of its boundary.

## Main results

* `FoamCat.MarkedWeb.sum_rowLeft_mul_rowRight_eq_flatten`: the potential.
* `FoamCat.MarkedWeb.isExact_of_rank`: exactness.
* `FoamCat.coeff_single_powerSumInElementary`: the linear coefficient of the power sum.
* `FoamCat.MarkedWeb.isNullHomotopic_id_of_size`: contractibility.
* `FoamCat.MarkedWeb.subsingleton_homology_of_size`: the homology is then zero.
-/

open MvPolynomial

noncomputable section

namespace FoamCat

/-- The power sum of the alphabet of a boundary segment, in the ring of the boundary. -/
def boundaryPower (k : Type*) [CommRing k] {B : Type*} (col : B → ℕ) (N : ℕ) (b : B) :
    MvPolynomial (Σ b, Fin (col b)) k :=
  aeval (fun j : Fin (col b) => X ⟨b, j⟩) (powerSumInElementary k (col b) N)

/-- The power sum in the elementary symmetric polynomials vanishes at zero. -/
theorem coeff_zero_powerSumInElementary (k : Type*) [CommRing k] (r N : ℕ) :
    coeff 0 (powerSumInElementary k r N) = 0 :=
  (isWeightedHomogeneous_powerSumInElementary k r N).coeff_eq_zero 0 (by rw [map_zero]; omega)

/-- **The linear coefficient of the power sum** at the elementary symmetric polynomial of its own
degree is the degree up to a sign. -/
theorem coeff_single_powerSumInElementary (k : Type*) [CommRing k] {r N : ℕ} (h : N < r) :
    coeff (Finsupp.single ⟨N, h⟩ 1) (powerSumInElementary k r N) =
      (-1) ^ N * ((N + 1 : ℕ) : k) := by
  classical
  let e : ℕ → MvPolynomial (Fin r) k := fun i => if hi : i - 1 < r then X ⟨i - 1, hi⟩ else 0
  have he : ∀ i, 1 ≤ i → i ≤ r →
      aeval (fun j : Fin r => esymm (Fin r) k ((j : ℕ) + 1)) (e i) = esymm (Fin r) k i :=
    fun i h₁ h₂ => by
      simp only [e, dif_pos (show i - 1 < r by omega), aeval_X]
      congr 1
      omega
  rw [powerSumInElementary_unique k (n := N) (P := C ((-1) ^ N * ((N + 1 : ℕ) : k)) * e (N + 1) -
      ∑ a ∈ Finset.HasAntidiagonal.antidiagonal (N + 1) with a.1 ∈ Set.Ioo 0 (N + 1),
        C ((-1) ^ a.1) * e a.1 * powerSumInElementary k r (a.2 - 1))]
  · have hzero : ∀ (a : ℕ × ℕ), coeff (Finsupp.single (⟨N, h⟩ : Fin r) 1)
        (C ((-1 : k) ^ a.1) * e a.1 * powerSumInElementary k r (a.2 - 1)) = 0 := fun a => by
      rw [mul_assoc, coeff_C_mul]
      simp only [e]
      split_ifs with ha
      · rw [coeff_X_mul']
        split_ifs with hs
        · simp only [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hs
          rw [hs, tsub_self, coeff_zero_powerSumInElementary, mul_zero]
        · rw [mul_zero]
      · rw [zero_mul, coeff_zero, mul_zero]
    rw [coeff_sub, coeff_sum, Finset.sum_eq_zero fun a _ => hzero a, sub_zero, coeff_C_mul]
    simp [e, h]
  · rw [map_sub, map_sum, psum_eq_mul_esymm_sub_sum _ _ (N + 1) (Nat.succ_pos N), map_mul,
      he (N + 1) (Nat.succ_pos N) h]
    congr 1
    · simp only [aeval_C]
      simp [pow_add]
    · refine Finset.sum_congr rfl fun a ha => ?_
      simp only [Finset.mem_filter, Finset.mem_antidiagonal, Set.mem_Ioo] at ha
      rw [map_mul, map_mul, he a.1 ha.2.1 (by omega), aeval_C, aeval_esymm_powerSum,
        show a.2 - 1 + 1 = a.2 by omega]
      simp

/-- The value at zero of the derivative in one variable is the linear coefficient. -/
theorem coeff_one_aeval_single {k : Type*} [CommRing k] {σ : Type*} [DecidableEq σ] (i : σ)
    (p : MvPolynomial σ k) :
    (aeval (Pi.single i (Polynomial.X : Polynomial k)) p).coeff 1 =
      coeff (Finsupp.single i 1) p := by
  induction p using MvPolynomial.induction_on' with
  | monomial μ c =>
    rw [aeval_monomial, coeff_monomial, ← Polynomial.C_eq_algebraMap, Polynomial.coeff_C_mul]
    by_cases hμ : ∀ j, j ≠ i → μ j = 0
    · obtain ⟨d, rfl⟩ : ∃ d, μ = Finsupp.single i d := ⟨μ i, Finsupp.ext fun j => by
        rcases eq_or_ne j i with rfl | hj
        · simp
        · simp [hμ j hj, Finsupp.single_eq_of_ne hj]⟩
      rw [Finsupp.prod_single_index (h := fun j e => Pi.single (M := fun _ => Polynomial k) i
        Polynomial.X j ^ e) (pow_zero _), Pi.single_eq_same, Polynomial.coeff_X_pow]
      simp only [mul_ite, mul_one, mul_zero]
      exact if_congr ⟨fun e => by rw [e], fun e => by
        simpa using (congrArg (fun f => f i) e).symm⟩ rfl rfl
    · simp only [not_forall] at hμ
      obtain ⟨j, hj, hj'⟩ := hμ
      rw [Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hj')
        (by rw [Pi.single_eq_of_ne hj, zero_pow hj']), Polynomial.coeff_zero, mul_zero, if_neg]
      rintro rfl
      exact hj' (Finsupp.single_eq_of_ne hj)
  | add p q hp hq => rw [map_add, Polynomial.coeff_add, hp, hq, coeff_add]

namespace MarkedWeb

variable {B : Type} {col : B → ℕ} (W : MarkedWeb B col)

/-- The power sum of a boundary alphabet in the ring of all segments. -/
theorem boundaryInclusion_boundaryPower (k : Type) [CommRing k] (N : ℕ) (b : B) :
    W.boundaryInclusion k (boundaryPower k col N b) = W.segmentPower k N (Sum.inl b) := by
  rw [boundaryPower, segmentPower, ← AlgHom.comp_apply, comp_aeval]
  simp [boundaryInclusion]
  rfl

variable (K : Type) [Field K] [CharZero K]

/-- **The potential of a web**: the power sums of the segments that leave a vertex minus those of
the segments that enter one. -/
theorem sum_rowLeft_mul_rowRight_eq_flatten (N : ℕ) :
    ∑ r, W.rowLeft K N r * W.rowRight K r =
      ((List.ofFn W.outs).flatten.map (W.segmentPower K N)).sum -
        ((List.ofFn W.ins).flatten.map (W.segmentPower K N)).sum := by
  classical
  rw [sum_rowLeft_mul_rowRight_eq, List.map_flatten, List.sum_flatten, List.map_flatten,
    List.sum_flatten, List.map_ofFn, List.map_ofFn, List.map_ofFn, List.map_ofFn, List.sum_ofFn,
    List.sum_ofFn, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => congrArg₂ (· - ·) ?_ ?_
  · exact W.aeval_powerSum_unionPoly N
      ((List.nodup_flatten.1 W.outs_nodup).1 _ (List.mem_ofFn.2 ⟨v, rfl⟩)) rfl
  · exact W.aeval_powerSum_unionPoly N
      ((List.nodup_flatten.1 W.ins_nodup).1 _ (List.mem_ofFn.2 ⟨v, rfl⟩)) (W.sum_ins_eq_size v)

variable {K}

/-- **Exactness of the rows of a layered web.**  The segments have ranks, constant on those that
leave a vertex and larger on those that enter it, and the substitution `θ` fixes the segments
that leave a vertex and keeps the others within their alphabets. -/
theorem isExact_of_rank (θ : MvPolynomial W.Var K →+* MvPolynomial W.Var K)
    (ρ : B ⊕ W.Inner → ℕ) (hout : ∀ v, ∀ s ∈ W.outs v, ∀ t ∈ W.outs v, ρ s = ρ t)
    (hlt : ∀ v, ∀ s ∈ W.outs v, ∀ t ∈ W.ins v, ρ s < ρ t)
    (hfix : ∀ v, ∀ s ∈ W.outs v,
      (segmentPoly W.colour K s).map θ = segmentPoly W.colour K s)
    (hmem : ∀ s, (segmentPoly W.colour K s).map θ ∈
      ElementarySyzygy.coeffSub (k := K) {v : W.Var | v.1 = s}) :
    Koszul.IsExact fun r => θ (W.rowRight K r) := by
  classical
  let ρv : Fin W.numVertices → ℕ := fun v => ((W.outs v).map ρ).headD 0
  have hρ : ∀ v, ∀ s ∈ W.outs v, ρ s = ρv v := fun v s hs => by
    obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hs)
    simpa [ρv, hl] using hout v s hs a (by simp [hl])
  set M := Finset.univ.sup ρv with hM
  let pri : Fin W.numVertices → ℕ := fun v => (M - ρv v) * W.numVertices + v
  have hpri : Function.Injective pri := fun v v' h => Fin.ext (by
    have h' := congrArg (· % W.numVertices) h
    simpa [pri, Nat.mul_add_mod_of_lt v.isLt, Nat.mul_add_mod_of_lt v'.isLt] using h')
  have hle : ∀ v v', pri v' < pri v → ρv v ≤ ρv v' := fun v v' h => by
    have h₁ : ρv v ≤ M := Finset.le_sup (Finset.mem_univ v)
    by_contra hc
    simp only [pri] at h
    have h₂ : (M - ρv v + 1) * W.numVertices ≤ (M - ρv v') * W.numVertices :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h₂
    have := v.isLt
    omega
  have hU : ∀ (l : List (B ⊕ W.Inner)) (V : Set W.Var), (∀ u : W.Var, u.1 ∈ l → u ∈ V) →
      (W.unionPoly K l).map θ ∈ ElementarySyzygy.coeffSub (k := K) V := fun l V hV => by
    rw [unionPoly, Polynomial.map_list_prod, List.map_map]
    refine list_prod_mem fun x hx => ?_
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
    exact coeffSub_mono (fun u hu => hV u (by rw [show u.1 = s from hu]; exact hs)) (hmem s)
  have hrow : ∀ v, W.vertexRow θ v = fun i : Fin (W.size v) =>
      (W.unionPoly K (W.outs v) - (W.unionPoly K (W.ins v)).map θ).coeff ((i : ℕ) + 1) :=
    fun v => by
    funext i
    rw [vertexRow, vertexDifference]
    congr 2
    rw [unionPoly, Polynomial.map_list_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun s hs => hfix v s hs)
  have hdisj : ∀ v v', v' ≠ v → ∀ s ∈ W.outs v', s ∉ W.outs v := fun v v' hne s hs hs' => by
    have h := List.pairwise_ofFn.1 (List.nodup_flatten.1 W.outs_nodup).2
    rcases lt_or_gt_of_ne hne with hv | hv
    · exact h hv hs hs'
    · exact h hv hs' hs
  refine W.isExact_of_vertices θ pri hpri fun v j q hq => ?_
  rw [hrow] at hq ⊢
  refine W.mem_span_of_union
    ((List.nodup_flatten.1 W.outs_nodup).1 _ (List.mem_ofFn.2 ⟨v, rfl⟩)) rfl
    (by rw [Polynomial.coeff_map, coeff_zero_unionPoly, map_one])
    (hU _ _ fun u hu (hu' : u.1 ∈ W.outs v) => lt_irrefl _ (hlt v u.1 hu' u.1 hu))
    ?_ j q hq
  refine Set.iUnion₂_subset fun v' hv' => ?_
  rintro _ ⟨i, rfl⟩
  have hv'' : v' ≠ v := fun e => lt_irrefl _ (e ▸ hv' : pri v < pri v)
  refine ElementarySyzygy.coeff_mem_of_mem_coeffSub (sub_mem ?_ ?_) _
  · exact hU _ _ fun u hu => hdisj v v' hv'' _ hu
  · refine hU _ _ fun u hu hu' => ?_
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ fun e : W.outs v' = [] => by
      have hi := i.isLt
      simp [size, e] at hi
    have h₁ := hlt v' s hs u.1 hu
    rw [hρ v' s hs, hρ v u.1 hu'] at h₁
    exact absurd (hle v v' hv') (by omega)

omit [CharZero K] in
/-- At a vertex of more than `N` strands the raising entry of the row `N + 1` is `± (N + 1)`. -/
theorem rowLeft_of_lt_size (N : ℕ) (v : Fin W.numVertices) (hv : N < W.size v) :
    W.rowLeft K N (W.rowAt v ⟨N, hv⟩) = C ((-1) ^ N * ((N + 1 : ℕ) : K)) := by
  classical
  have hpos : ∀ u : W.Var, (0 : ℤ) < varDegree u := fun u => by
    simp only [varDegree]
    omega
  have hdeg := W.isWeightedHomogeneous_rowLeft K N (W.rowAt v ⟨N, hv⟩)
  rw [row_rowAt, sub_self] at hdeg
  have hC : W.rowLeft K N (W.rowAt v ⟨N, hv⟩) =
      C (constantCoeff (W.rowLeft K N (W.rowAt v ⟨N, hv⟩))) := by
    ext μ
    rw [coeff_C, constantCoeff_eq]
    split_ifs with hμ
    · rw [hμ]
    · refine hdeg.coeff_eq_zero μ fun h0 => hμ ?_
      by_contra hne
      obtain ⟨u, hu⟩ := Finsupp.ne_iff.1 (Ne.symm hne)
      have : (0 : ℤ) < Finsupp.weight varDegree μ := by
        rw [Finsupp.weight_apply]
        refine Finset.sum_pos (fun x hx => ?_) ⟨u, Finsupp.mem_support_iff.2 hu⟩
        exact nsmul_pos (hpos x) (Finsupp.mem_support_iff.1 hx)
      omega
  have he : ∀ (l : List (B ⊕ W.Inner)) (i : ℕ),
      constantCoeff (W.esymmUnion K l (i + 1)) = 0 := fun l i =>
    (W.isWeightedHomogeneous_esymmUnion K l (i + 1)).coeff_eq_zero 0 (by rw [map_zero]; omega)
  rw [hC, ← coeff_single_powerSumInElementary K hv, ← coeff_one_aeval_single]
  congr 1
  rw [rowLeft, row_rowAt, telescopingQuotient]
  set mix : Fin (W.size v) → Polynomial (MvPolynomial W.Var K) := fun j =>
    if j < ⟨N, hv⟩ then Polynomial.C (W.esymmUnion K (W.ins v) ((j : ℕ) + 1))
    else if j = ⟨N, hv⟩ then Polynomial.X
    else Polynomial.C (W.esymmUnion K (W.outs v) ((j : ℕ) + 1)) with hmix
  have hmap : ((aeval mix (powerSumInElementary K (W.size v) N)).map constantCoeff) =
      aeval (Pi.single (⟨N, hv⟩ : Fin (W.size v)) (Polynomial.X : Polynomial K))
        (powerSumInElementary K (W.size v) N) := by
    rw [← Polynomial.coe_mapRingHom, map_aeval]
    refine Eq.trans ?_ (aeval_def _ _).symm
    refine congrArg₂ (fun f g => eval₂ f g _) (RingHom.ext fun c => ?_) (_root_.funext fun j => ?_)
    · simp
    · simp only [hmix, Polynomial.coe_mapRingHom, apply_ite (Polynomial.map constantCoeff),
        Polynomial.map_C, Polynomial.map_X, he, map_zero, Pi.single_apply]
      split_ifs <;> first | rfl | omega
  rw [← hmap, Polynomial.coeff_map, differenceQuotient_eq_sum, map_sum]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro i _ hi
    rw [map_mul, map_sum]
    rcases Nat.lt_or_gt_of_ne hi with h | h
    · obtain rfl : i = 0 := by omega
      simp
    · rw [Finset.sum_eq_zero, mul_zero]
      intro j _
      rw [map_mul, map_pow, map_pow, he, he]
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp [show i - 1 ≠ 0 by omega]
      · simp [zero_pow hj.ne']
  · intro h
    simp [Polynomial.notMem_support_iff.1 h]

/-- The row `N + 1` of a vertex of more than `N` strands has a unit as its raising entry. -/
theorem isUnit_rowLeft (N : ℕ) (v : Fin W.numVertices) (hv : N < W.size v) :
    IsUnit (W.rowLeft K N (W.rowAt v ⟨N, hv⟩)) := by
  rw [W.rowLeft_of_lt_size N v hv]
  exact (IsUnit.mk0 _ (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
    (Nat.cast_ne_zero.2 N.succ_ne_zero))).map C

/-- **Contractibility.**  The factorization of a web with a vertex of more than `N` strands is
null-homotopic. -/
theorem isNullHomotopic_id_of_size (N : ℕ) (v : Fin W.numVertices) (hv : N < W.size v) :
    IsNullHomotopic N (LinearMap.id : W.Space K →ₗ[K] W.Space K) 0 := by
  set r := W.rowAt v ⟨N, hv⟩
  set c : K := (-1) ^ N * ((N + 1 : ℕ) : K)
  have hc : c ≠ 0 := mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
    (Nat.cast_ne_zero.2 N.succ_ne_zero)
  let h : W.Space K →ₗ[K] W.Space K := c⁻¹ • (Koszul.contract r).restrictScalars K
  refine ⟨h, fun p x => ?_, fun ε j x hx => ?_, LinearMap.ext fun x => ?_⟩
  · simp only [h, LinearMap.smul_apply, LinearMap.restrictScalars_apply, map_smul]
    rw [smul_comm]
  · refine (W.piece K N _ _).smul_mem c⁻¹ ?_
    simp only [LinearMap.restrictScalars_apply]
    refine piece_induction (P := fun y => Koszul.contract r y ∈
      W.piece K N (ε + 1) (j + (0 - ((N : ℤ) + 1)))) ?_ (fun x y hx hy => ?_)
      (fun S p hS hp => ?_) hx
    · rw [map_zero]
      exact Submodule.zero_mem _
    · rw [map_add]
      exact Submodule.add_mem _ hx hy
    · rw [Koszul.contract, Finsupp.linearCombination_single]
      split_ifs with hr
      · rw [Finsupp.smul_single, smul_eq_mul]
        refine single_mem_piece ?_ ?_
        · rw [← hS, ← Finset.card_erase_add_one hr, Nat.cast_add, Nat.cast_one, add_assoc,
            show (1 : ZMod 2) + 1 = 0 from rfl, add_zero]
        · have hd : W.rowDegree N r = N + 1 := by
            rw [rowDegree, show ((W.row r).2 : ℕ) = N from
              congrArg (fun z : Σ v, Fin (W.size v) => (z.2 : ℕ)) (W.row_rowAt v ⟨N, hv⟩)]
            ring
          rw [show j + (0 - ((N : ℤ) + 1)) - W.genDegree N (S.erase r) =
              j - W.genDegree N S + 0 by
            rw [genDegree, genDegree, ← Finset.add_sum_erase S _ hr, hd]
            ring]
          refine hp.mul ?_
          rw [Koszul.placeSign]
          simpa using (IsWeightedHomogeneous.pow (m := (0 : ℤ))
            (show IsWeightedHomogeneous varDegree (-1 : MvPolynomial W.Var K) 0 by
              simpa using isWeightedHomogeneous_C varDegree (-1 : K)) _)
      · rw [smul_zero]
        exact Submodule.zero_mem _
  · simp only [h, LinearMap.id_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, LinearMap.restrictScalars_apply, map_smul, ← smul_add]
    rw [show W.differential K N = Koszul.differential (W.rowLeft K N) (W.rowRight K) from rfl,
      Koszul.contract_differential_add, W.rowLeft_of_lt_size N v hv, ← algebraMap_eq,
      algebraMap_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- The factorization of a web as a stabilisation over the ring of its boundary. -/
def stabilisation (N : ℕ) (w : MvPolynomial W.BoundaryVar K)
    (hexact : Koszul.IsExact (W.rowRight K))
    (hw : ∑ r, W.rowLeft K N r * W.rowRight K r = W.boundaryInclusion K w) :
    Koszul.Stabilisation w where
  P := MvPolynomial W.Var K
  algebra := (W.boundaryInclusion K).toRingHom.toAlgebra
  free := W.free_boundary K
  rows := W.numRows
  left := W.rowLeft K N
  right := W.rowRight K
  sum_eq := hw
  exact := hexact

/-- **The homology of a web with a vertex of more than `N` strands is zero.** -/
theorem subsingleton_homology_of_size {N : ℕ} {w : MvPolynomial W.BoundaryVar K}
    (hexact : Koszul.IsExact (W.rowRight K))
    (hw : ∑ r, W.rowLeft K N r * W.rowRight K r = W.boundaryInclusion K w)
    (J : Ideal (MvPolynomial W.BoundaryVar K)) (v : Fin W.numVertices) (hv : N < W.size v) :
    Subsingleton ((W.stabilisation N w hexact hw).homology J) :=
  Koszul.Stabilisation.subsingleton_homology (W.stabilisation N w hexact hw) J
    (r := W.rowAt v ⟨N, hv⟩) (W.isUnit_rowLeft N v hv)

end MarkedWeb

end FoamCat

end
