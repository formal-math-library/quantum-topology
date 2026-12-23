/-
The rank of the differential of an edge system against that of the top annular matrix.
-/
import Canon.Lemmas.Dowlin.FilteredRank
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.EdgeScalars
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The rank of an edge system

An edge system acts on the functions on the generators of degree `n`, a polynomial over a state
going to its products with the edges into the states with the meetings apart.  Grade a generator
by twice the number of labels `x`, less the numbers of circles and of ones of its state: the
differential does not lower the grading, and its part of grading zero is conjugate by the gauge
to the top matrix.  So its rank is at least that of the top matrix.

## Main results

* `FloerLinks.GrigsbyNi.Seam.StrandCode.IsEdgeSystem.exists_differential`.
* `FloerLinks.GrigsbyNi.Seam.StrandCode.IsEdgeSystem.rank_topMatrix_le`.
-/

open KhovanovB KhovanovB.CubeCommutes KhovanovB.CubeDegree Function MvPolynomial Module

noncomputable section

namespace FloerLinks.GrigsbyNi.Seam.StrandCode

variable {n m : ℕ} {S : StrandCode n m} {K : Type*} [Field K]

/-- A homogeneous polynomial is read on the generators with as many labels `x` as its degree. -/
theorem topPoly_eq_zero_of_isHomogeneous {s : Fin m → Bool} {f : MvPolynomial (Node n m) K}
    {k : ℕ} (hf : f.IsHomogeneous k) {x : S.TopGen} (hx : S.xCount x ≠ k) :
    S.topPoly K s f x = 0 := by
  classical
  rw [f.as_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun d hd => ?_
  rw [topPoly_monomial, if_neg]
  rintro ⟨-, hl⟩
  refine hx ?_
  rw [← degree_eq_xCount hl]
  by_contra hne
  exact (mem_support_iff.1 hd) (hf.coeff_eq_zero hne)

/-- The circles and the ones of a state. -/
def stateSize (S : StrandCode n m) (s : Fin m → Bool) : ℕ :=
  Fintype.card (S.Circle s) + (Finset.univ.filter fun c => s c = true).card

/-- A state has at most as many circles and ones as segments and crossings. -/
theorem stateSize_le (s : Fin m → Bool) : stateSize S s ≤ Fintype.card (Node n m) + m := by
  refine add_le_add (Fintype.card_le_of_surjective _ (S.circ_surjective s)) ?_
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)

/-- The grading of a generator. -/
def topHeight (x : S.TopGen) : ℕ :=
  2 * S.xCount x + (Fintype.card (Node n m) + m - stateSize S x.1.1)

/-- An edge raises the circles and the ones together by twice the degree of its factor. -/
theorem stateSize_update {s : Fin m → Bool} {c : Fin m} (hc : s c = false)
    (hms : S.IsMergeOrSplit s c) :
    stateSize S (update s c true) = stateSize S s + 2 * IsEdgeSystem.factorDegree S s c := by
  classical
  have hone : (Finset.univ.filter fun d => update s c true d = true) =
      insert c (Finset.univ.filter fun d => s d = true) := by
    ext d
    rcases eq_or_ne d c with rfl | hd <;> simp [*]
  unfold stateSize IsEdgeSystem.factorDegree
  rw [hone, Finset.card_insert_of_notMem (by simp [hc])]
  have key : ∀ {u v : Fin m → Bool},
      Refines (S.circ u) (S.circ v) (S.segIn c) (segOut c) →
      (Fintype.card (S.Circle v) : ℤ) + 1 = Fintype.card (S.Circle u) := fun {u v} hr => by
    have := Refines.sum_label hr (S.circ_surjective u) (S.circ_surjective v)
      (fun _ => (1 : ℤ)) (fun _ => 1) fun _ _ _ => rfl
    simp at this
    omega
  split_ifs with hsp
  · have := key (hms.split hsp)
    omega
  · have := key (hms.merge hsp)
    omega

/-- A polynomial homogeneous of the number of labels of a generator that reads as that
generator. -/
theorem exists_genPoly (x : S.TopGen) :
    ∃ e : MvPolynomial (Node n m) K,
      e.IsHomogeneous (S.xCount x) ∧ S.topPoly K x.1.1 e = Pi.single x 1 := by
  classical
  have hmem : (Pi.single x 1 : S.TopGen → K) ∈
      {v : S.TopGen → K | ∀ y : S.TopGen, y.1.1 ≠ x.1.1 → v y = 0} :=
    fun y hy => Pi.single_eq_of_ne (fun e => hy (by rw [e])) _
  rw [← range_topPoly] at hmem
  obtain ⟨f, hf⟩ := hmem
  refine ⟨homogeneousComponent (S.xCount x) f, homogeneousComponent_isHomogeneous _ _,
    funext fun y => ?_⟩
  have hsplit : f = homogeneousComponent (S.xCount x) f +
      (f - homogeneousComponent (S.xCount x) f) := by ring
  by_cases hy : S.xCount y = S.xCount x
  · have h0 : S.topPoly K x.1.1 (f - homogeneousComponent (S.xCount x) f) y = 0 := by
      rw [MvPolynomial.as_sum (f - homogeneousComponent (S.xCount x) f), map_sum,
        Finset.sum_apply]
      refine Finset.sum_eq_zero fun d hd => ?_
      rw [topPoly_monomial, if_neg]
      rintro ⟨-, hl⟩
      refine mem_support_iff.1 hd ?_
      rw [coeff_sub, coeff_homogeneousComponent, if_pos ((degree_eq_xCount hl).trans hy),
        sub_self]
    rw [← hf, map_sub, Pi.sub_apply, sub_eq_zero] at *
    exact h0.symm
  · rw [topPoly_eq_zero_of_isHomogeneous (homogeneousComponent_isHomogeneous _ _) hy,
      Pi.single_eq_of_ne fun e => hy (congrArg _ e)]

namespace IsEdgeSystem

variable {z z' : (Fin m → Bool) → Fin m → MvPolynomial (Node n m) K} {κ : Fin m → K}

open scoped Classical in
/-- The image of a polynomial over a state under the edges out of it. -/
def edgeImage (S : StrandCode n m) (z : (Fin m → Bool) → Fin m → MvPolynomial (Node n m) K)
    (s : Fin m → Bool) (f : MvPolynomial (Node n m) K) : S.TopGen → K :=
  ∑ c ∈ Finset.univ.filter fun c => s c = false ∧ S.IsTopState (update s c true),
    S.topPoly K (update s c true) (f * z s c)

/-- The image is linear. -/
theorem edgeImage_sum {ι : Type*} (t : Finset ι) (a : ι → K)
    (g : ι → MvPolynomial (Node n m) K) (s : Fin m → Bool) :
    edgeImage S z s (∑ i ∈ t, a i • g i) = ∑ i ∈ t, a i • edgeImage S z s (g i) := by
  simp only [edgeImage, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, Finset.smul_sum]
  exact Finset.sum_comm

variable (h : S.IsEdgeSystem z z' κ)
include h

/-- The image depends on the polynomial through its reading only. -/
theorem edgeImage_eq_of_topPoly_eq (hS : S.IsBounded) {s : Fin m → Bool} (hs : S.IsTopState s)
    {f g : MvPolynomial (Node n m) K} (hfg : S.topPoly K s f = S.topPoly K s g) :
    edgeImage S z s f = edgeImage S z s g := by
  classical
  have hker : f - g ∈ S.topIdeal K s := by
    have : f - g ∈ LinearMap.ker (S.topPoly K s) := by
      rw [LinearMap.mem_ker, map_sub, hfg, sub_self]
    rwa [ker_topPoly hS hs] at this
  refine Finset.sum_congr rfl fun c hc => ?_
  obtain ⟨hc, ht⟩ := (Finset.mem_filter.1 hc).2
  rw [← sub_eq_zero, ← map_sub, ← sub_mul]
  exact topPoly_eq_zero_of_mem hS (h.map_mem s c hc hs ht _ hker)

/-- **The differential of an edge system** on the functions on the generators of degree `n`. -/
theorem exists_differential (hS : S.IsBounded) :
    ∃ D : (S.TopGen → K) →ₗ[K] (S.TopGen → K), ∀ s, S.IsTopState s → ∀ f,
      D (S.topPoly K s f) = edgeImage S z s f := by
  classical
  choose e he using fun x : S.TopGen => (exists_genPoly (K := K) x).imp fun _ he => he.2
  refine ⟨(Pi.basisFun K S.TopGen).constr K fun x => edgeImage S z x.1.1 (e x), fun s hs f => ?_⟩
  rw [Basis.constr_apply_fintype]
  simp only [Basis.equivFun_apply, Pi.basisFun_repr]
  have hsum : S.topPoly K s (∑ x ∈ Finset.univ.filter fun x : S.TopGen => x.1.1 = s,
      S.topPoly K s f x • e x) = S.topPoly K s f := by
    rw [map_sum]
    funext y
    rw [Finset.sum_apply]
    by_cases hy : y.1.1 = s
    · rw [Finset.sum_eq_single y (fun x hx hne => ?_) (fun hx => absurd
        (Finset.mem_filter.2 ⟨Finset.mem_univ y, hy⟩) hx), map_smul, Pi.smul_apply]
      · rw [show S.topPoly K s (e y) = Pi.single y 1 from hy ▸ he y, Pi.single_eq_same,
          smul_eq_mul, mul_one]
      · rw [map_smul, Pi.smul_apply,
          show S.topPoly K s (e x) = Pi.single x 1 from (Finset.mem_filter.1 hx).2 ▸ he x,
          Pi.single_eq_of_ne hne.symm, smul_zero]
    · rw [topPoly_eq_zero_of_ne hy]
      exact Finset.sum_eq_zero fun x _ => topPoly_eq_zero_of_ne hy _
  rw [← h.edgeImage_eq_of_topPoly_eq hS hs hsum, edgeImage_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs with hx
  · rw [hx]
  · rw [topPoly_eq_zero_of_ne hx, zero_smul]

open scoped Classical in
/-- **The rank of the differential is at least that of the top matrix.** -/
theorem rank_topMatrix_le (hS : S.IsBounded) (D : (S.TopGen → K) →ₗ[K] (S.TopGen → K))
    (hD : ∀ s, S.IsTopState s → ∀ f, D (S.topPoly K s f) = edgeImage S z s f) :
    (S.topMatrix.map fun a => (a : K)).rank ≤ finrank K (LinearMap.range D) := by
  obtain ⟨η, hη0, hη⟩ := h.exists_gauge hS
  choose e he using fun x : S.TopGen => exists_genPoly (K := K) x
  have htop : ∀ x : S.TopGen, S.IsTopState x.1.1 := fun x => ((S.deg_eq_iff hS x.1).1 x.2).1
  set N : Matrix S.TopGen S.TopGen K := Matrix.of fun x y => D (Pi.single x 1) y with hN
  set M := S.topMatrix.map fun a => (a : K) with hM
  -- rows at a neighbouring state
  have hedge : ∀ x y : S.TopGen, ∀ c, x.1.1 c = false → y.1.1 = update x.1.1 c true →
      N x y = S.topPoly K (update x.1.1 c true) (e x * z x.1.1 c) y ∧
      M x y = (edgeSign x.1.1 c : K) *
        S.topPoly K (update x.1.1 c true) (e x * S.edgeFactor K x.1.1 c) y := by
    intro x y c hc hy
    have hmem : c ∈ Finset.univ.filter fun d => x.1.1 d = false ∧
        S.IsTopState (update x.1.1 d true) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hc, hy ▸ htop y⟩
    have hother : ∀ d, d ≠ c → x.1.1 d = false → ∀ g : MvPolynomial (Node n m) K,
        S.topPoly K (update x.1.1 d true) g y = 0 := fun d hd hd0 g =>
      topPoly_eq_zero_of_ne (fun e' => by
        have := congrFun (hy.symm.trans e') d
        rw [update_of_ne hd, update_self, hd0] at this
        exact Bool.noConfusion this) g
    constructor
    · rw [hN, Matrix.of_apply, ← (he x).2, hD _ (htop x), edgeImage, Finset.sum_apply,
        Finset.sum_eq_single c (fun d hd hne => hother d hne (Finset.mem_filter.1 hd).2.1 _)
          fun hn => absurd hmem hn]
    · have hrow := topPoly_vecMul_injective hS x.1.1
        (fun d hd hdi => h.mergeOrSplit _ d hd (htop x) hdi) (e x)
      rw [(he x).2, Matrix.single_one_vecMul] at hrow
      rw [show M x y = M.row x y from rfl, hrow, Finset.sum_apply]
      rw [Finset.sum_eq_single c]
      · rw [Pi.smul_apply, smul_eq_mul]
      · intro d hd hne
        rw [Pi.smul_apply, hother d hne (Finset.mem_filter.1 hd).2.1, smul_zero]
      · exact fun hn => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc, hy ▸ htop y⟩) hn
  -- rows elsewhere
  have hfar : ∀ x y : S.TopGen, (∀ c, x.1.1 c = false → y.1.1 ≠ update x.1.1 c true) →
      N x y = 0 ∧ M x y = 0 := by
    intro x y hxy
    constructor
    · rw [hN, Matrix.of_apply, ← (he x).2, hD _ (htop x), edgeImage, Finset.sum_apply]
      exact Finset.sum_eq_zero fun d hd =>
        topPoly_eq_zero_of_ne (hxy d (Finset.mem_filter.1 hd).2.1) _
    · have hrow := topPoly_vecMul_injective hS x.1.1
        (fun d hd hdi => h.mergeOrSplit _ d hd (htop x) hdi) (e x)
      rw [(he x).2, Matrix.single_one_vecMul] at hrow
      rw [show M x y = M.row x y from rfl, hrow, Finset.sum_apply]
      exact Finset.sum_eq_zero fun d hd => by
        rw [Pi.smul_apply, topPoly_eq_zero_of_ne (hxy d (Finset.mem_filter.1 hd).2.1), smul_zero]
  -- the three ranges of the number of labels
  have hcases : ∀ x y : S.TopGen,
      (N x y ≠ 0 → topHeight x ≤ topHeight y) ∧
      Matrix.heightPart topHeight topHeight 0 N x y = (η x.1.1)⁻¹ * M x y * η y.1.1 := by
    intro x y
    rw [Matrix.heightPart_apply]
    by_cases hxy : ∃ c, x.1.1 c = false ∧ y.1.1 = update x.1.1 c true
    swap
    · simp only [not_exists, not_and] at hxy
      obtain ⟨h1, h2⟩ := hfar x y hxy
      simp [h1, h2]
    obtain ⟨c, hc, hy⟩ := hxy
    obtain ⟨h1, h2⟩ := hedge x y c hc hy
    have ht : S.IsTopState (update x.1.1 c true) := hy ▸ htop y
    set δ := factorDegree S x.1.1 c with hδ
    have hsize := stateSize_update hc (h.mergeOrSplit _ c hc (htop x) ht)
    rw [← hy, ← hδ] at hsize
    have hbx := stateSize_le (S := S) x.1.1
    have hby := stateSize_le (S := S) y.1.1
    have hhom : (e x * S.edgeFactor K x.1.1 c).IsHomogeneous (S.xCount x + δ) := by
      refine (he x).1.mul ?_
      rw [edgeFactor_eq, hδ, factorDegree]
      split_ifs
      · exact (isHomogeneous_X _ _).add (isHomogeneous_X _ _)
      · exact isHomogeneous_one _ _
    have hdeep : S.topPoly K (update x.1.1 c true)
        (e x * (z x.1.1 c - C (η (update x.1.1 c true) / η x.1.1 * (edgeSign x.1.1 c : K)) *
          S.edgeFactor K x.1.1 c)) y = 0 ∨ S.xCount x + δ < S.xCount y := by
      refine or_iff_not_imp_right.2 fun hle => ?_
      refine (mem_deepIdeal_iff hS ht).1 ?_ y hy (not_lt.1 hle)
      obtain ⟨p, hp, g, hg, hpg⟩ := Submodule.mem_sup.1 (hη x.1.1 c hc (htop x) ht)
      rw [← hpg, mul_add]
      refine add_mem (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ hp)) (Ideal.mem_sup_right ?_)
      rw [Nat.add_assoc, pow_add]
      exact Ideal.mul_mem_mul ((mem_pow_idealOfVars_iff _ _).2 fun d hd =>
        le_of_eq ((he x).1.degree_eq_sum_deg_support hd)) hg
    have hexp : N x y = S.topPoly K (update x.1.1 c true)
        (e x * (z x.1.1 c - C (η (update x.1.1 c true) / η x.1.1 * (edgeSign x.1.1 c : K)) *
          S.edgeFactor K x.1.1 c)) y + (η x.1.1)⁻¹ * M x y * η y.1.1 := by
      have hM' : (η x.1.1)⁻¹ * M x y * η y.1.1 = S.topPoly K (update x.1.1 c true)
          ((η (update x.1.1 c true) / η x.1.1 * (edgeSign x.1.1 c : K)) •
            (e x * S.edgeFactor K x.1.1 c)) y := by
        rw [h2, map_smul, Pi.smul_apply, smul_eq_mul, hy]
        ring
      rw [h1, hM', ← Pi.add_apply, ← map_add, smul_eq_C_mul]
      refine congrArg (fun f => S.topPoly K (update x.1.1 c true) f y) ?_
      ring
    have hzero : S.xCount y ≠ S.xCount x + δ → M x y = 0 := fun hne => by
      rw [h2, topPoly_eq_zero_of_isHomogeneous hhom hne, mul_zero]
    unfold topHeight
    refine ⟨fun hne => ?_, ?_⟩
    · rcases hdeep with hd | hd
      · rw [hexp, hd, zero_add] at hne
        have : S.xCount y = S.xCount x + δ := by
          by_contra h'
          exact hne (by rw [hzero h', mul_zero, zero_mul])
        omega
      · omega
    · split_ifs with heq
      · have hle : ¬ S.xCount x + δ < S.xCount y := by omega
        rw [hexp, hdeep.resolve_right hle, zero_add]
      · rw [hzero (by omega), mul_zero, zero_mul]
  have hDN : D = N.vecMulLinear := (Pi.basisFun K S.TopGen).ext fun x => by
    funext y
    rw [Pi.basisFun_apply, Matrix.vecMulLinear_apply, Matrix.single_one_vecMul]
    rfl
  have hL : Matrix.heightPart topHeight topHeight 0 N =
      Matrix.diagonal (fun x : S.TopGen => (η x.1.1)⁻¹) * M *
        Matrix.diagonal (fun y : S.TopGen => η y.1.1) := by
    ext x y
    rw [(hcases x y).2, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hrank : M.rank = (Matrix.heightPart topHeight topHeight 0 N).rank := by
    rw [hL, Matrix.rank_mul_eq_left_of_isUnit_det, Matrix.rank_mul_eq_right_of_isUnit_det]
    · rw [Matrix.det_diagonal]
      exact (Finset.prod_ne_zero_iff.2 fun x _ => inv_ne_zero (hη0 _)).isUnit
    · rw [Matrix.det_diagonal]
      exact (Finset.prod_ne_zero_iff.2 fun x _ => hη0 _).isUnit
  have hv : ∀ A : Matrix S.TopGen S.TopGen K,
      A.rank = finrank K (LinearMap.range A.vecMulLinear) := fun A => by
    rw [← Matrix.rank_transpose, Matrix.rank]
    rw [Matrix.mulVecLin_transpose]
  rw [hrank, hv, hDN]
  exact le_trans (Submodule.finrank_mono le_sup_left)
    (Matrix.finrank_sup_map_ker_le (hI := topHeight) (hJ := topHeight) fun x y => (hcases x y).1)

end IsEdgeSystem

end FloerLinks.GrigsbyNi.Seam.StrandCode

end
