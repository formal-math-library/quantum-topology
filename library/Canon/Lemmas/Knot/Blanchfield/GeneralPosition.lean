/-
Chains in general position exist in the infinite cyclic covering of a knot complement.
-/
import Canon.Lemmas.Knot.Blanchfield.DeckTranslate
import Canon.Lemmas.Knot.Blanchfield.RadialMeeting
import Canon.Lemmas.SingularHomology.Subdivision
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Admissible data for the Blanchfield pairing

In an infinite cyclic covering of a knot complement, let `Δ` kill the class `b`.  Subdivide cycles
in the classes and a chain whose boundary is the translate of the second one by `Δ`, replace the
small simplices by lifts of radial simplices and move the finitely many ends of the first cycle
into general position: then all clauses of `Knot.IsBlanchfieldValue` hold.

## Main results

* `Knot.exists_generalPosition`: the chains for given `Δ`.
* `Knot.exists_isBlanchfieldValue`: a value exists on torsion classes.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology LaurentPolynomial Metric
  SingularSubdivision RadialStraightening
open scoped Manifold Topology

noncomputable section

namespace Knot

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {E : Type} [TopologicalSpace E] {p : E → K.complement} {t : E ≃ₜ E}

/-- The inclusion of the complement in Euclidean space. -/
def complementInclusion (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    C(K.complement, EuclideanSpace ℝ (Fin 4)) :=
  ⟨fun x => ((x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)),
    continuous_subtype_val.comp continuous_subtype_val⟩

/-- The inclusion of the complement is an embedding. -/
theorem isEmbedding_complementInclusion : Topology.IsEmbedding (complementInclusion K) :=
  Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal

/-- Points of the complement are unit vectors. -/
theorem norm_complementInclusion (x : K.complement) : ‖complementInclusion K x‖ = 1 :=
  norm_eq_of_mem_sphere _

/-- The vectors over the complement form an open set. -/
theorem isOpen_setOf_radial_mem :
    IsOpen {u | u ≠ 0 ∧ radial u ∈ Set.range (complementInclusion K)} := by
  let C : Set (EuclideanSpace ℝ (Fin 4)) := Subtype.val '' K.carrier
  have hC : IsClosed C := (K.isCompact_carrier.image continuous_subtype_val).isClosed
  have h : {u | u ≠ 0 ∧ radial u ∈ Set.range (complementInclusion K)} =
      {u | u ≠ 0} ∩ radial ⁻¹' Cᶜ := by
    ext u
    refine and_congr_right fun hu => ⟨?_, fun hC' => ?_⟩
    · rintro ⟨x, hx⟩ ⟨y, hy, hyu⟩
      obtain rfl : y = x.1 := Subtype.ext (hyu.trans hx.symm)
      exact x.2 hy
    · have hmem : radial u ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
        simp [radial, norm_smul, hu]
      exact ⟨⟨⟨radial u, hmem⟩, fun h' => hC' ⟨_, h', rfl⟩⟩, rfl⟩
  rw [h]
  refine ContinuousOn.isOpen_inter_preimage ?_ isOpen_ne hC.isOpen_compl
  exact ((continuous_norm.continuousOn).inv₀ fun u hu => norm_ne_zero_iff.2 hu).smul
    continuousOn_id

/-- The boundary of finitely supported chains, on continuous maps from simplices. -/
theorem chainEquiv_singularChainBoundary (n : ℕ) (c : singularChain E (n + 1)) :
    SingularSubdivision.chainEquiv (TopCat.of E) n (singularChainBoundary E (n + 1) c) =
      sbdry E n (SingularSubdivision.chainEquiv (TopCat.of E) (n + 1) c) :=
  chainEquiv_intBoundary (TopCat.of E) n c

/-- Translates, on continuous maps from simplices. -/
theorem chainEquiv_polynomialTranslate (f : ℤ[T;T⁻¹]) {n : ℕ} (z : singularChain E n) :
    SingularSubdivision.chainEquiv (TopCat.of E) n (polynomialTranslate t f z) =
      f.coeff.sum fun k m => m • Finsupp.mapDomain
        (fun τ => ((t ^ k : E ≃ₜ E) : C(E, E)).comp τ)
        (SingularSubdivision.chainEquiv (TopCat.of E) n z) := by
  rw [polynomialTranslate, map_finsuppSum]
  refine Finsupp.sum_congr fun k _ => ?_
  rw [map_zsmul]
  congr 1
  simp only [SingularSubdivision.chainEquiv, Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_eq_mapDomain, ← Finsupp.mapDomain_comp]
  rfl

/-- A linear map that commutes with the covering translations commutes with translation. -/
theorem map_sum_smul_mapDomain {n : ℕ} (Φ : SChain E n →ₗ[ℤ] SChain E n)
    (hΦ : ∀ (k : ℤ) c, Φ (Finsupp.mapDomain (fun τ => ((t ^ k : E ≃ₜ E) : C(E, E)).comp τ) c) =
      Finsupp.mapDomain (fun τ => ((t ^ k : E ≃ₜ E) : C(E, E)).comp τ) (Φ c))
    (f : ℤ[T;T⁻¹]) (c : SChain E n) :
    Φ (f.coeff.sum fun k m => m • Finsupp.mapDomain
        (fun τ => ((t ^ k : E ≃ₜ E) : C(E, E)).comp τ) c) =
      f.coeff.sum fun k m => m • Finsupp.mapDomain
        (fun τ => ((t ^ k : E ≃ₜ E) : C(E, E)).comp τ) (Φ c) := by
  rw [map_finsuppSum]
  exact Finsupp.sum_congr fun k _ => by rw [map_zsmul, hΦ]

/-- Cycles that differ by a boundary have the same class. -/
theorem cycleClass_eq_of_sbdry_eq {z z' : singularChain E 1}
    (hz : singularChainBoundary E 1 z = 0) (hz' : singularChainBoundary E 1 z' = 0) {w : SChain E 2}
    (hw : sbdry E 1 w = SingularSubdivision.chainEquiv (TopCat.of E) 1 z' -
      SingularSubdivision.chainEquiv (TopCat.of E) 1 z) :
    cycleClass ℤ (singularChainComplexB ℤ E) 1
        ((singularChainLinearEquivFinsupp ℤ E 1).symm z') =
      cycleClass ℤ (singularChainComplexB ℤ E) 1
        ((singularChainLinearEquivFinsupp ℤ E 1).symm z) := by
  let w' : singularChain E 2 := (SingularSubdivision.chainEquiv (TopCat.of E) 2).symm w
  have h : singularChainBoundary E 2 w' = z' - z := by
    apply (SingularSubdivision.chainEquiv (TopCat.of E) 1).injective
    exact (chainEquiv_singularChainBoundary 1 w').trans (by
      rw [LinearEquiv.apply_symm_apply, hw, map_sub])
  have h1 := cycleClass_d ℤ (K := singularChainComplexB ℤ E) 1
    ((singularChainLinearEquivFinsupp ℤ E 2).symm w')
  rw [← singularChainLinearEquivFinsupp_symm_singularChainBoundary, h, map_sub,
    cycleClass_sub ℤ 1 _ _ (isCycle_of_boundary_eq_zero hz') (isCycle_of_boundary_eq_zero hz),
    sub_eq_zero] at h1
  exact h1

/-- Far iterated subdivisions of a chain consist of small simplices. -/
theorem exists_smallSupp_Sd_iterate {X : Type*} [TopologicalSpace X] {𝒰 : Set (Set X)}
    (h𝒰 : ⋃ U ∈ 𝒰, interior U = Set.univ) {n : ℕ} (c : SChain X n) :
    ∃ N, ∀ i, N ≤ i → SmallSupp 𝒰 ((Sd X n)^[i] c) := by
  induction c using Finsupp.induction_linear with
  | zero => exact ⟨0, fun i _ => by rw [iterate_map_zero]; exact smallSupp_zero⟩
  | add c d hc hd =>
    obtain ⟨N, hN⟩ := hc
    obtain ⟨N', hN'⟩ := hd
    refine ⟨max N N', fun i hi => ?_⟩
    rw [iterate_map_add]
    exact (hN i (le_of_max_le_left hi)).add (hN' i (le_of_max_le_right hi))
  | single σ m =>
    refine ⟨depth 𝒰 σ, fun i hi => ?_⟩
    rw [show (Finsupp.single σ m : SChain X n) = m • Finsupp.single σ 1 by simp, iterate_map_zsmul]
    exact (smallSupp_Sd_iterate h𝒰 σ hi).zsmul m

/-- In the standard coordinates a radial simplex has the velocities of its vertices, up to a
factor and multiples of the point. -/
theorem exists_fderiv_simplexInCoordinates {m : ℕ} (q : E → EuclideanSpace ℝ (Fin 4))
    (σ : (TopCat.toSSet.obj (TopCat.of E)) _⦋m⦌) (u : Fin (m + 1) → EuclideanSpace ℝ (Fin 4))
    (hσ : ∀ x, q (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋m⦌) σ x) =
      radial (∑ i, x.1 i • u i))
    (x : stdSimplex ℝ (Fin (m + 1))) (hpos : ∀ i, 0 < x.1 i) (hne : ∑ i, x.1 i • u i ≠ 0) :
    ∃ L : Fin m → ℝ, ∀ j, fderiv ℝ (simplexInCoordinates q σ) (Fin.tail x.1) (Pi.single j 1) =
      ‖∑ i, x.1 i • u i‖⁻¹ • (u j.succ - u 0) + L j • ∑ i, x.1 i • u i := by
  let A : (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    ∑ j, (ContinuousLinearMap.proj j).smulRight (u j.succ - u 0)
  have hsum : ∀ a : Fin m → ℝ,
      ∑ i, (Fin.cons (1 - ∑ j, a j) a : Fin (m + 1) → ℝ) i • u i = u 0 + A a := fun a => by
    simp [A, Fin.sum_univ_succ, sub_smul, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
    abel
  have hx : x.1 = Fin.cons (1 - ∑ j, Fin.tail x.1 j) (Fin.tail x.1) := by
    have h := x.2.2
    rw [Fin.sum_univ_succ] at h
    funext i
    refine Fin.cases ?_ (fun j => rfl) i
    simp only [Fin.cons_zero, Fin.tail]
    linarith
  have hS : ∑ i, x.1 i • u i = u 0 + A (Fin.tail x.1) := by rw [← hsum, ← hx]
  obtain ⟨L, hL⟩ := exists_hasFDerivAt_radial (hS ▸ hne : u 0 + A (Fin.tail x.1) ≠ 0)
  have hd := HasFDerivAt.comp (f := fun a => u 0 + A a) (Fin.tail x.1) hL
    (A.hasFDerivAt.const_add (u 0))
  have hev : simplexInCoordinates q σ =ᶠ[𝓝 (Fin.tail x.1)] fun a => radial (u 0 + A a) := by
    have hopen : IsOpen (⋂ i : Fin (m + 1), (fun a : Fin m → ℝ =>
        (Fin.cons (1 - ∑ j, a j) a : Fin (m + 1) → ℝ) i) ⁻¹' Set.Ioi 0) := by
      refine isOpen_iInter_of_finite fun i => isOpen_Ioi.preimage ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [Pi.sub_def] using (continuous_const (y := (1 : ℝ))).sub (continuous_finsetSum
          Finset.univ
          fun (j : Fin m) _ => continuous_apply (A := fun _ : Fin m => ℝ) j)
      · simpa using continuous_apply (A := fun _ : Fin m => ℝ) j
    refine Filter.eventuallyEq_of_mem (hopen.mem_nhds (Set.mem_iInter.2 fun i => by
      rw [Set.mem_preimage, ← hx]; exact hpos i)) fun a ha => ?_
    rw [Set.mem_iInter] at ha
    have hmem : Fin.cons (1 - ∑ j, a j) a ∈ stdSimplex ℝ (Fin (m + 1)) :=
      ⟨fun i => (ha i).le, by simp [Fin.sum_univ_succ]⟩
    simp only [simplexInCoordinates, dif_pos hmem, hσ, hsum]
  refine ⟨fun j => L (u j.succ - u 0), fun j => ?_⟩
  rw [(hd.congr_of_eventuallyEq hev).fderiv, ← hS]
  simp [A, Pi.single_apply]

/-- The frame at a meeting of a generic radial edge and a radial triangle is nonsingular. -/
theorem crossingDet_ne_zero (q : E → EuclideanSpace ℝ (Fin 4))
    (σ : (TopCat.toSSet.obj (TopCat.of E)) _⦋1⦌) (τ : (TopCat.toSSet.obj (TopCat.of E)) _⦋2⦌)
    {v : Fin 2 → EuclideanSpace ℝ (Fin 4)} {w : Fin 3 → EuclideanSpace ℝ (Fin 4)}
    (hg : IsGeneric v w)
    (hσ : ∀ x, q (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋1⦌) σ x) =
      radial (∑ i, x.1 i • v i))
    (hτ : ∀ y, q (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋2⦌) τ y) =
      radial (∑ a, y.1 a • w a))
    (x : stdSimplex ℝ (Fin 2)) (y : stdSimplex ℝ (Fin 3)) (hne : ∑ i, x.1 i • v i ≠ 0)
    (hne' : ∑ a, y.1 a • w a ≠ 0)
    (hxy : radial (∑ i, x.1 i • v i) = radial (∑ a, y.1 a • w a)) :
    crossingDet q σ τ x y ≠ 0 := by
  obtain ⟨hxp, hyp⟩ := hg.pos_of_radial_eq x.2.1 y.2.1 hne hxy
  obtain ⟨L, hL⟩ := exists_fderiv_simplexInCoordinates q σ v hσ x hxp hne
  obtain ⟨L', hL'⟩ := exists_fderiv_simplexInCoordinates q τ w hτ y hyp hne'
  obtain ⟨κ, -, hκ⟩ := exists_pos_smul_eq hne' hxy.symm
  set S := ∑ i, x.1 i • v i
  set S' := ∑ a, y.1 a • w a
  intro hdet
  obtain ⟨r, hr, hr0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
  have hrow : r 0 • q (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋1⦌) σ x) +
      r 1 • fderiv ℝ (simplexInCoordinates q σ) (Fin.tail x.1) (Pi.single 0 1) +
      r 2 • fderiv ℝ (simplexInCoordinates q τ) (Fin.tail y.1) (Pi.single 0 1) +
      r 3 • fderiv ℝ (simplexInCoordinates q τ) (Fin.tail y.1) (Pi.single 1 1) = 0 := by
    ext i
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_four] using congrFun hr0 i
  rw [hσ, hL, hL', hL', radial] at hrow
  have hcomb : (r 0 * ‖S‖⁻¹ + r 1 * L 0 + (r 2 * L' 0 + r 3 * L' 1) * κ) • S +
      (r 1 * ‖S‖⁻¹) • (v 1 - v 0) + (r 2 * ‖S'‖⁻¹) • (w 1 - w 0) +
      (r 3 * ‖S'‖⁻¹) • (w 2 - w 0) = 0 := by
    rw [← hrow, show (Fin.succ 0 : Fin 2) = 1 from rfl, show (Fin.succ 0 : Fin 3) = 1 from rfl,
      show (Fin.succ 1 : Fin 3) = 2 from rfl]
    change _ = r 0 • ‖S‖⁻¹ • S + r 1 • (‖S‖⁻¹ • (v 1 - v 0) + L 0 • S) +
      r 2 • (‖S'‖⁻¹ • (w 1 - w 0) + L' 0 • S') + r 3 • (‖S'‖⁻¹ • (w 2 - w 0) + L' 1 • S')
    rw [hκ]
    module
  have h := hg.linearIndependent_frame (r := ![r 0 * ‖S‖⁻¹ + r 1 * L 0 +
    (r 2 * L' 0 + r 3 * L' 1) * κ, r 1 * ‖S‖⁻¹, r 2 * ‖S'‖⁻¹, r 3 * ‖S'‖⁻¹]) y.2.2 hne hxy
    hcomb x.2.2
  have hn : ‖S‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 hne)
  have hn' : ‖S'‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 hne')
  have e1 : r 1 = 0 := (mul_eq_zero.1 (congrFun h 1)).resolve_right hn
  have e2 : r 2 = 0 := (mul_eq_zero.1 (congrFun h 2)).resolve_right hn'
  have e3 : r 3 = 0 := (mul_eq_zero.1 (congrFun h 3)).resolve_right hn'
  have e0 : r 0 = 0 := by simpa [e1, e2, e3, hn] using congrFun h 0
  exact hr (funext fun i => by fin_cases i <;> simp [e0, e1, e2, e3])

/-- Torsion provides cycles and a chain bounding a translate of the second one. -/
theorem exists_cycles_translate (a b : t.homologyModule) {Δ : ℤ[T;T⁻¹]} (hb : Δ • b = 0) :
    ∃ (α β : singularChain E 1) (c : singularChain E 2),
    singularChainBoundary E 1 α = 0 ∧
    cycleClass ℤ (singularChainComplexB ℤ E) 1 ((singularChainLinearEquivFinsupp ℤ E 1).symm α)
      = a ∧
    singularChainBoundary E 1 β = 0 ∧
    cycleClass ℤ (singularChainComplexB ℤ E) 1 ((singularChainLinearEquivFinsupp ℤ E 1).symm β)
      = b ∧
    singularChainBoundary E 2 c = polynomialTranslate t Δ β := by
  obtain ⟨xa, hxa, hxa'⟩ := exists_cycleClass ℤ (K := singularChainComplexB ℤ E) 1
    (show (singularChainComplexB ℤ E).homology 1 from a)
  obtain ⟨xb, hxb, hxb'⟩ := exists_cycleClass ℤ (K := singularChainComplexB ℤ E) 1
    (show (singularChainComplexB ℤ E).homology 1 from b)
  have hzero : ∀ x : (singularChainComplexB ℤ E).X 1,
      IsCycle ℤ (singularChainComplexB ℤ E) 1 x →
        singularChainBoundary E 1 (singularChainLinearEquivFinsupp ℤ E 1 x) = 0 := by
    intro x hx
    apply (singularChainLinearEquivFinsupp ℤ E 0).symm.injective
    refine (singularChainLinearEquivFinsupp_symm_singularChainBoundary 0 _).trans ?_
    rw [LinearEquiv.symm_apply_apply, map_zero]
    exact (isCycle_succ_iff ℤ 0 x).1 hx
  have hb' : cycleClass ℤ (singularChainComplexB ℤ E) 1
      ((singularChainLinearEquivFinsupp ℤ E 1).symm (singularChainLinearEquivFinsupp ℤ E 1 xb))
        = b :=
    (congrArg _ (LinearEquiv.symm_apply_apply _ xb)).trans hxb'
  obtain ⟨y, hy⟩ := exists_d_eq_of_cycleClass_eq_zero ℤ 1
    ((singularChainLinearEquivFinsupp ℤ E 1).symm
      (polynomialTranslate t Δ (singularChainLinearEquivFinsupp ℤ E 1 xb)))
    (isCycle_of_boundary_eq_zero (by
      rw [singularChainBoundary_polynomialTranslate, hzero xb hxb]
      simp [polynomialTranslate]))
    ((smul_cycleClass_eq t Δ (hzero xb hxb) b hb'.symm).symm.trans hb)
  refine ⟨_, _, singularChainLinearEquivFinsupp ℤ E 2 y, hzero xa hxa,
    (congrArg _ (LinearEquiv.symm_apply_apply _ xa)).trans hxa', hzero xb hxb, hb',
    (singularChainLinearEquivFinsupp ℤ E 1).symm.injective
      ((singularChainLinearEquivFinsupp_symm_singularChainBoundary 1 _).trans ?_)⟩
  rw [LinearEquiv.symm_apply_apply]
  exact hy

/-- Subdivision of small chains gives small chains. -/
theorem smallSupp_Sd_iterate_of_smallSupp {X : Type*} [TopologicalSpace X] {𝒰 : Set (Set X)}
    {n : ℕ} {c : SChain X n} (hc : SmallSupp 𝒰 c) (i : ℕ) : SmallSupp 𝒰 ((Sd X n)^[i] c) := by
  induction i with
  | zero => exact hc
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    refine ih.apply _ fun σ hσ => ?_
    rw [Sd_single]
    exact smallSupp_real σ _ fun w _ => hσ.comp _

/-- Far subdivisions of a chain that avoids a closed set consist of simplices in balls lying over
the complement, whose radial projections avoid that set. -/
theorem exists_ball_Sd_iterate (cov : IsCoveringMap p) {n : ℕ} (z : SChain E n)
    {C : Set (EuclideanSpace ℝ (Fin 4))} (hC : IsClosed C)
    (hz : ∀ τ ∈ z.support, ∀ x, complementInclusion K (p (τ x)) ∉ C) :
    ∃ N, ∀ i, N ≤ i → ∀ τ ∈ ((Sd E n)^[i] z).support,
      ∃ u r, ball u r ⊆ {v | v ≠ 0 ∧ radial v ∈ Set.range (complementInclusion K)} ∧
        (∀ v ∈ ball u r, radial v ∉ C) ∧ ∀ x, complementInclusion K (p (τ x)) ∈ ball u r := by
  let q : E → EuclideanSpace ℝ (Fin 4) := fun e => complementInclusion K (p e)
  have hq : Continuous q := (complementInclusion K).continuous.comp cov.continuous
  let Q : Set (EuclideanSpace ℝ (Fin 4)) := ⋃ τ ∈ z.support, Set.range fun x => q (τ x)
  have hQ : IsClosed Q := (z.support.isCompact_biUnion fun τ _ =>
    isCompact_range (hq.comp τ.continuous)).isClosed
  let 𝒰 : Set (Set E) := {U | ∃ u r, ball u r ⊆
    {v | v ≠ 0 ∧ radial v ∈ Set.range (complementInclusion K)} ∧
      ((∀ v ∈ ball u r, radial v ∉ C) ∨ Disjoint (ball u r) Q) ∧ U = q ⁻¹' ball u r}
  have h𝒰 : ⋃ U ∈ 𝒰, interior U = Set.univ := by
    refine Set.eq_univ_of_forall fun e => ?_
    have h1 := norm_complementInclusion (p e)
    have h0 : q e ≠ 0 := norm_ne_zero_iff.1 (h1.trans_ne one_ne_zero)
    obtain ⟨r, hr, hr'⟩ := Metric.isOpen_iff.1 isOpen_setOf_radial_mem (q e)
      ⟨h0, ⟨p e, (radial_of_norm_one h1).symm⟩⟩
    obtain ⟨s, hs, hs'⟩ : ∃ s > 0, (∀ v ∈ ball (q e) s, v ≠ 0 → radial v ∉ C) ∨
        Disjoint (ball (q e) s) Q := by
      by_cases he : q e ∈ C
      · have heQ : q e ∉ Q := by
          simp only [Q, Set.mem_iUnion, Set.mem_range]
          rintro ⟨τ, hτ, x, hx⟩
          exact hz τ hτ x (by rwa [show complementInclusion K (p (τ x)) = q e from hx])
        obtain ⟨s, hs, hs'⟩ := Metric.isOpen_iff.1 hQ.isOpen_compl _ heQ
        exact ⟨s, hs, Or.inr (Set.disjoint_left.2 fun v hv hv' => hs' hv hv')⟩
      · obtain ⟨s, hs, hs'⟩ := Metric.mem_nhds_iff.1
          ((contDiffAt_radial h0).continuousAt.preimage_mem_nhds (hC.isOpen_compl.mem_nhds
            (show radial (q e) ∈ Cᶜ by rwa [radial_of_norm_one h1])))
        exact ⟨s, hs, Or.inl fun v hv _ => hs' hv⟩
    have hsub : ball (q e) (min r s) ⊆ ball (q e) r := ball_subset_ball (min_le_left _ _)
    refine Set.mem_iUnion₂.2 ⟨q ⁻¹' ball (q e) (min r s),
      ⟨q e, min r s, hsub.trans hr', ?_, rfl⟩, ?_⟩
    · refine hs'.imp (fun h v hv => h v (ball_subset_ball (min_le_right _ _) hv) ?_) fun h =>
        h.mono_left (ball_subset_ball (min_le_right _ _))
      exact (hr' (hsub hv)).1
    · rw [(isOpen_ball.preimage hq).interior_eq]
      exact mem_ball_self (lt_min hr hs)
  obtain ⟨N, hN⟩ := exists_smallSupp_Sd_iterate h𝒰 z
  have hzQ : SmallSupp {q ⁻¹' Q} z := fun τ hτ => ⟨q ⁻¹' Q, rfl, by
    rintro _ ⟨x, rfl⟩
    exact Set.mem_biUnion hτ ⟨x, rfl⟩⟩
  refine ⟨N, fun i hi τ hτ => ?_⟩
  obtain ⟨_, ⟨u, r, hsub, hor, rfl⟩, hU⟩ := hN i hi τ hτ
  obtain ⟨V, hV', hV⟩ := smallSupp_Sd_iterate_of_smallSupp hzQ i τ hτ
  obtain rfl : V = q ⁻¹' Q := Set.mem_singleton_iff.1 hV'
  refine ⟨u, r, hsub, hor.resolve_right fun hd => ?_, fun x => hU ⟨x, rfl⟩⟩
  exact Set.disjoint_left.1 hd (hU ⟨stdSimplex.vertex 0, rfl⟩) (hV ⟨stdSimplex.vertex 0, rfl⟩)

/-- Subdividing and straightening a cycle gives a cycle in the same class. -/
theorem straighten_Sd_iterate_cycle (cov : IsCoveringMap p)
    {f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)} {N : ℕ} {z : singularChain E 1}
    (hz : singularChainBoundary E 1 z = 0)
    (hst : ∀ τ ∈ ((Sd E 1)^[N] (SingularSubdivision.chainEquiv (TopCat.of E) 1 z)).support,
      ∃ H, IsStraightening (fun e => complementInclusion K (p e)) f τ H) :
    singularChainBoundary E 1 ((SingularSubdivision.chainEquiv (TopCat.of E) 1).symm
      (straightenChain (fun e => complementInclusion K (p e)) f 1
        ((Sd E 1)^[N] (SingularSubdivision.chainEquiv (TopCat.of E) 1 z)))) = 0 ∧
    cycleClass ℤ (singularChainComplexB ℤ E) 1 ((singularChainLinearEquivFinsupp ℤ E 1).symm
      ((SingularSubdivision.chainEquiv (TopCat.of E) 1).symm
        (straightenChain (fun e => complementInclusion K (p e)) f 1
          ((Sd E 1)^[N] (SingularSubdivision.chainEquiv (TopCat.of E) 1 z))))) =
      cycleClass ℤ (singularChainComplexB ℤ E) 1
        ((singularChainLinearEquivFinsupp ℤ E 1).symm z) := by
  set z₁ := SingularSubdivision.chainEquiv (TopCat.of E) 1 z with hz₁
  have h0 : sbdry E 0 z₁ = 0 := by
    rw [hz₁, ← chainEquiv_singularChainBoundary, hz]
    exact map_zero _
  have h0' : sbdry E 0 ((Sd E 1)^[N] z₁) = 0 := by
    rw [sbdry_Sd_iterate, h0, iterate_map_zero]
  have hcyc : singularChainBoundary E 1 ((SingularSubdivision.chainEquiv (TopCat.of E) 1).symm
      (straightenChain (fun e => complementInclusion K (p e)) f 1 ((Sd E 1)^[N] z₁))) = 0 := by
    apply (SingularSubdivision.chainEquiv (TopCat.of E) 0).injective
    exact (chainEquiv_singularChainBoundary 0 _).trans (by
      rw [LinearEquiv.apply_symm_apply,
        sbdry_straightenChain cov isEmbedding_complementInclusion hst, h0', map_zero, map_zero])
  obtain ⟨w, hw⟩ := exists_sbdry_eq_straighten_sub cov isEmbedding_complementInclusion h0' hst
  have hD := sbdry_Dsum N z₁
  rw [h0, map_zero, add_zero] at hD
  refine ⟨hcyc, cycleClass_eq_of_sbdry_eq hz hcyc (w := w - Dsum E 1 N z₁) ?_⟩
  rw [map_sub, hw, hD, LinearEquiv.apply_symm_apply, ← hz₁]
  abel

/-- Subdivision and straightening commute with translation by a Laurent polynomial. -/
theorem boundary_straighten_Sd_iterate (cov : IsCoveringMap p)
    (hpk : ∀ (k : ℤ) e, p ((t ^ k) e) = p e)
    (Δ : ℤ[T;T⁻¹]) {N : ℕ} {β : singularChain E 1} {c : singularChain E 2}
    (hc : singularChainBoundary E 2 c = polynomialTranslate t Δ β)
    (hst : ∀ τ ∈ ((Sd E 2)^[N] (SingularSubdivision.chainEquiv (TopCat.of E) 2 c)).support,
      ∃ H, IsStraightening (fun e => complementInclusion K (p e)) id τ H) :
    singularChainBoundary E 2 ((SingularSubdivision.chainEquiv (TopCat.of E) 2).symm
      (straightenChain (fun e => complementInclusion K (p e)) id 2
        ((Sd E 2)^[N] (SingularSubdivision.chainEquiv (TopCat.of E) 2 c)))) =
      polynomialTranslate t Δ ((SingularSubdivision.chainEquiv (TopCat.of E) 1).symm
        (straightenChain (fun e => complementInclusion K (p e)) id 1
          ((Sd E 1)^[N] (SingularSubdivision.chainEquiv (TopCat.of E) 1 β)))) := by
  apply (SingularSubdivision.chainEquiv (TopCat.of E) 1).injective
  refine (chainEquiv_singularChainBoundary 1 _).trans ?_
  rw [LinearEquiv.apply_symm_apply, chainEquiv_polynomialTranslate, LinearEquiv.apply_symm_apply,
    sbdry_straightenChain cov isEmbedding_complementInclusion hst, sbdry_Sd_iterate,
    ← chainEquiv_singularChainBoundary, hc, chainEquiv_polynomialTranslate]
  have hSd : ∀ (k : ℤ) c, ((Sd E 1) ^ N)
      (Finsupp.mapDomain (fun τ => ((t ^ k : E ≃ₜ E) : C(E, E)).comp τ) c) =
      Finsupp.mapDomain (fun τ => ((t ^ k : E ≃ₜ E) : C(E, E)).comp τ) (((Sd E 1) ^ N) c) := by
    intro k c
    rw [Module.End.coe_pow]
    exact (Function.Commute.iterate_left (f := Sd E 1) (g := Finsupp.mapDomain
      fun τ => ((t ^ k : E ≃ₜ E) : C(E, E)).comp τ) (fun c => Sd_mapDomain _ c) N) c
  have h1 := map_sum_smul_mapDomain ((Sd E 1) ^ N) hSd Δ
    (SingularSubdivision.chainEquiv (TopCat.of E) 1 β)
  rw [Module.End.coe_pow] at h1
  rw [h1]
  exact map_sum_smul_mapDomain _ (fun k c => straightenChain_mapDomain cov
    isEmbedding_complementInclusion c (t ^ k) (hpk k)) Δ _

/-- The simplices of a straightened chain are radial. -/
theorem exists_apply_eq_radial {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {q : E → V}
    {f : V → V} {n : ℕ} {z : SChain E n} (h : ∀ τ ∈ z.support, ∃ H, IsStraightening q f τ H)
    {σ : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌}
    (hσ : σ ∈ ((SingularSubdivision.chainEquiv (TopCat.of E) n).symm
      (straightenChain q f n z)).support) :
    ∃ τ ∈ z.support, ∀ x, q (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋n⦌) σ x) =
      radial (∑ i, x.1 i • f (q (τ (stdSimplex.vertex i)))) := by
  classical
  rw [mem_support_chainEquiv (TopCat.of E), LinearEquiv.apply_symm_apply] at hσ
  obtain ⟨τ, hτ, hτσ⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hσ)
  exact ⟨τ, hτ, fun x => (congrArg (fun f : C(Splx n, E) => q (f x)) hτσ.symm).trans
    (apply_straighten (h τ hτ) x)⟩

/-- Finitely many edges can be moved within given balls to be generic with respect to a finite
set. -/
theorem exists_generic_move {I : Type*} [Finite I] (v : I → Fin 2 → EuclideanSpace ℝ (Fin 4))
    (ctr : I → EuclideanSpace ℝ (Fin 4)) (rad : I → ℝ) (hball : ∀ e i, v e i ∈ ball (ctr e) (rad e))
    (F : Finset (EuclideanSpace ℝ (Fin 4))) :
    ∃ g : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4),
      (∀ e i, g (v e i) ∈ ball (ctr e) (rad e)) ∧
      ∀ e (w : Fin 3 → EuclideanSpace ℝ (Fin 4)), (∀ i, w i ∈ F) →
        IsGeneric (fun i => g (v e i)) w := by
  classical
  have := Fintype.ofFinite I
  let nbd : EuclideanSpace ℝ (Fin 4) → Set (EuclideanSpace ℝ (Fin 4)) := fun u =>
    ⋂ e : I, ⋂ (_ : u ∈ Set.range (v e)), ball (ctr e) (rad e)
  obtain ⟨g, hg⟩ := exists_forall_notMem_span (by rw [finrank_euclideanSpace_fin]; norm_num) F
    (Finset.univ.biUnion fun e => Finset.univ.image (v e)) nbd fun u _ =>
      ⟨isOpen_iInter_of_finite fun e => isOpen_iInter_of_finite fun _ => isOpen_ball, u,
        Set.mem_iInter₂.2 fun e ⟨i, hi⟩ => hi ▸ hball e i⟩
  have hmem : ∀ e i, v e i ∈ Finset.univ.biUnion fun e => Finset.univ.image (v e) := fun e i =>
    Finset.mem_biUnion.2 ⟨e, Finset.mem_univ e, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  refine ⟨g, fun e i => Set.mem_iInter₂.1 (hg _ (hmem e i)).1 e ⟨i, rfl⟩, fun e w hw =>
    ⟨fun i => ?_, ?_⟩⟩
  · have := (hg _ (hmem e i)).2 (Finset.univ.image w)
      (Finset.card_image_le.trans (by simp)) (by
        rintro u hu
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hu
        exact Or.inl (hw k))
    rwa [Finset.coe_image, Finset.coe_univ, Set.image_univ] at this
  · by_cases heq : v e 0 = v e 1
    · exact Or.inl (congrArg g heq)
    refine Or.inr fun k l => ?_
    have := (hg _ (hmem e 1)).2 {g (v e 0), w k, w l} Finset.card_le_three (by
      intro u hu
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl
      · exact Or.inr ⟨_, ⟨hmem e 0, heq⟩, rfl⟩
      · exact Or.inl (hw k)
      · exact Or.inl (hw l))
    simpa only [Finset.coe_insert, Finset.coe_singleton] using this

/-- A generic radial edge misses the other radial edges. -/
theorem disjoint_of_isGeneric {σ ρ : (TopCat.toSSet.obj (TopCat.of E)) _⦋1⦌}
    {v w : Fin 2 → EuclideanSpace ℝ (Fin 4)} (hg : IsGeneric v ![w 0, w 1, w 1])
    (hne : ∀ x : stdSimplex ℝ (Fin 2), ∑ i, x.1 i • v i ≠ 0)
    (hσ : ∀ x, complementInclusion K (p (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋1⦌) σ x)) =
      radial (∑ i, x.1 i • v i))
    (hρ : ∀ x, complementInclusion K (p (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋1⦌) ρ x)) =
      radial (∑ i, x.1 i • w i)) :
    Disjoint (p '' Set.range (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋1⦌) σ))
      (p '' Set.range (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋1⦌) ρ)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩ ⟨_, ⟨y, rfl⟩, hxy⟩
  have heq : radial (∑ i, x.1 i • v i) =
      radial (∑ a, ![y.1 0, y.1 1, 0] a • ![w 0, w 1, w 1] a) := by
    refine ((hσ x).symm.trans ((congrArg _ hxy).symm.trans (hρ y))).trans ?_
    simp [Fin.sum_univ_two, Fin.sum_univ_three]
  refine lt_irrefl (0 : ℝ) ((hg.pos_of_radial_eq x.2.1 (fun a => ?_) (hne x) heq).2 2)
  fin_cases a <;> simp [y.2.1 0, y.2.1 1]

/-- A generic radial edge meets the translates of a radial triangle once, inside and
transversally. -/
theorem finite_translateMeetings_of_isGeneric (hpk : ∀ (k : ℤ) e, p ((t ^ k) e) = p e)
    (hfree : ∀ (n : ℤ) (e : E), (t ^ n) e = e → n = 0)
    {σ : (TopCat.toSSet.obj (TopCat.of E)) _⦋1⦌} {ρ : (TopCat.toSSet.obj (TopCat.of E)) _⦋2⦌}
    {v : Fin 2 → EuclideanSpace ℝ (Fin 4)} {w : Fin 3 → EuclideanSpace ℝ (Fin 4)}
    (hg : IsGeneric v w) (hne : ∀ x : stdSimplex ℝ (Fin 2), ∑ i, x.1 i • v i ≠ 0)
    (hne' : ∀ y : stdSimplex ℝ (Fin 3), ∑ a, y.1 a • w a ≠ 0)
    (hσ : ∀ x, complementInclusion K (p (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋1⦌) σ x)) =
      radial (∑ i, x.1 i • v i))
    (hρ : ∀ y, complementInclusion K (p (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋2⦌) ρ y)) =
      radial (∑ a, y.1 a • w a)) :
    (translateMeetings t σ ρ).Finite ∧ ∀ z ∈ translateMeetings t σ ρ,
      (∀ i, 0 < z.2.1.1 i) ∧ (∀ i, 0 < z.2.2.1 i) ∧
        crossingDet (fun e => complementInclusion K (p e)) σ ρ z.2.1 z.2.2 ≠ 0 := by
  have hmeet : ∀ (k : ℤ) (x : stdSimplex ℝ (Fin 2)) (y : stdSimplex ℝ (Fin 3)),
      (k, x, y) ∈ translateMeetings t σ ρ →
        radial (∑ i, x.1 i • v i) = radial (∑ a, y.1 a • w a) := fun k x y hz =>
    (hσ x).symm.trans ((congrArg (fun e => complementInclusion K (p e)) hz).trans
      ((congrArg (complementInclusion K) (hpk k _)).trans (hρ y)))
  refine ⟨Set.Subsingleton.finite ?_, fun ⟨k, x, y⟩ hz => ?_⟩
  · rintro ⟨k, x, y⟩ hz ⟨k', x', y'⟩ hz'
    obtain ⟨hxx, hyy⟩ := hg.eq_of_radial_eq x.2.2 y.2.2 x'.2.2 y'.2.2 (hne x) (hne x')
      (hmeet k x y hz) (hmeet k' x' y' hz')
    obtain rfl := Subtype.ext hxx
    obtain rfl := Subtype.ext hyy
    have heq := (show _ = (t ^ k) _ from hz).symm.trans (show _ = (t ^ k') _ from hz')
    obtain rfl : k = k' := by
      have h0 := hfree (-k' + k) (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋2⦌) ρ y) (by
        rw [zpow_add, show ∀ (f h : E ≃ₜ E) e, (f * h) e = f (h e) from fun _ _ _ => rfl, heq,
          ← show ∀ (f h : E ≃ₜ E) e, (f * h) e = f (h e) from fun _ _ _ => rfl, ← zpow_add,
          neg_add_cancel, zpow_zero]
        rfl)
      omega
    rfl
  · obtain ⟨hx, hy⟩ := hg.pos_of_radial_eq x.2.1 y.2.1 (hne x) (hmeet k x y hz)
    exact ⟨hx, hy, crossingDet_ne_zero _ σ ρ hg hσ hρ x y (hne x) (hne' y) (hmeet k x y hz)⟩

/-- **Chains in general position.**  In an infinite cyclic covering of a knot complement, for
classes `a` and `b` with `Δ • b = 0` there are a cycle in `a`, a disjoint cycle `β` in `b` and a
chain with boundary `Δ β` in general position with respect to the translates of the first. -/
theorem exists_generalPosition (hp : IsInfiniteCyclicCovering p t) (a b : t.homologyModule)
    {Δ : ℤ[T;T⁻¹]} (hb : Δ • b = 0) :
    ∃ (α β : singularChain E 1) (c : singularChain E 2),
    singularChainBoundary E 1 α = 0 ∧
    cycleClass ℤ (singularChainComplexB ℤ E) 1 ((singularChainLinearEquivFinsupp ℤ E 1).symm α)
      = a ∧
    singularChainBoundary E 1 β = 0 ∧
    cycleClass ℤ (singularChainComplexB ℤ E) 1 ((singularChainLinearEquivFinsupp ℤ E 1).symm β)
      = b ∧
    (∀ σ ∈ α.support, ∀ ρ ∈ β.support,
      Disjoint (p '' Set.range (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋1⦌) σ))
        (p '' Set.range (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋1⦌) ρ))) ∧
    singularChainBoundary E 2 c = polynomialTranslate t Δ β ∧
    InGeneralPosition (fun e => ((p e : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4))) t α c := by
  classical
  obtain ⟨cov, -, -, hfib, hfree⟩ := hp
  have hpk : ∀ (k : ℤ) e, p ((t ^ k) e) = p e := fun k e => ((hfib e _).2 ⟨k, rfl⟩).symm
  let q : E → EuclideanSpace ℝ (Fin 4) := fun e => complementInclusion K (p e)
  obtain ⟨α₀, β₀, c₀, hα₀, hαa, hβ₀, hβb, hc₀⟩ := exists_cycles_translate a b hb
  obtain ⟨Na, hNa⟩ := exists_ball_Sd_iterate cov
    (SingularSubdivision.chainEquiv (TopCat.of E) 1 α₀) isClosed_empty fun _ _ _ => id
  obtain ⟨Nb, hNb⟩ := exists_ball_Sd_iterate cov
    (SingularSubdivision.chainEquiv (TopCat.of E) 1 β₀) isClosed_empty fun _ _ _ => id
  obtain ⟨Nc, hNc⟩ := exists_ball_Sd_iterate cov
    (SingularSubdivision.chainEquiv (TopCat.of E) 2 c₀) isClosed_empty fun _ _ _ => id
  obtain ⟨N, hN⟩ : ∃ N, Na ≤ N ∧ Nb ≤ N ∧ Nc ≤ N := ⟨Na + Nb + Nc, by omega, by omega, by omega⟩
  choose ctr rad hsub _ hball using hNa N hN.1
  have hstb : ∀ {n : ℕ} {z : SChain E n}, (∀ τ ∈ z.support, ∃ u r, ball u r ⊆
      {v | v ≠ 0 ∧ radial v ∈ Set.range (complementInclusion K)} ∧
        (∀ v ∈ ball u r, radial v ∉ (∅ : Set (EuclideanSpace ℝ (Fin 4)))) ∧
        ∀ x, q (τ x) ∈ ball u r) →
      ∀ τ ∈ z.support, ∃ H, IsStraightening q id τ H := by
    intro n z hz τ hτ
    obtain ⟨u, r, hsub, -, hmem⟩ := hz τ hτ
    exact exists_isStraightening cov isEmbedding_complementInclusion norm_complementInclusion
      (convex_ball u r) (fun v hv => hsub hv) hmem fun i => hmem _
  obtain ⟨g, hgball, hgen⟩ := exists_generic_move
    (fun (e : {τ // τ ∈ ((Sd E 1)^[N] (SingularSubdivision.chainEquiv (TopCat.of E) 1 α₀)).support})
      i => q (e.1 (stdSimplex.vertex i)))
    (fun e => ctr e.1 e.2) (fun e => rad e.1 e.2) (fun e i => hball e.1 e.2 _)
    (((Sd E 1)^[N] (SingularSubdivision.chainEquiv (TopCat.of E) 1 β₀)).support.biUnion
      (fun τ : C(Splx 1, E) => Finset.univ.image fun i => q (τ (stdSimplex.vertex i))) ∪
    ((Sd E 2)^[N] (SingularSubdivision.chainEquiv (TopCat.of E) 2 c₀)).support.biUnion
      fun τ : C(Splx 2, E) => Finset.univ.image fun i => q (τ (stdSimplex.vertex i)))
  have hstA : ∀ τ ∈ ((Sd E 1)^[N] (SingularSubdivision.chainEquiv (TopCat.of E) 1 α₀)).support,
      ∃ H, IsStraightening q g τ H := fun τ hτ =>
    exists_isStraightening cov isEmbedding_complementInclusion norm_complementInclusion
      (convex_ball _ _) (fun v hv => hsub τ hτ hv) (hball τ hτ) fun i => hgball ⟨τ, hτ⟩ i
  have hne : ∀ (τ : C(Splx 1, E))
      (_ : τ ∈ ((Sd E 1)^[N] (SingularSubdivision.chainEquiv (TopCat.of E) 1 α₀)).support)
      (x : Splx 1), ∑ i, x.1 i • g (q (τ (stdSimplex.vertex i))) ≠ 0 := fun τ hτ x =>
    (hsub τ hτ ((convex_ball _ _).sum_mem (fun i _ => x.2.1 i) x.2.2
      fun i _ => hgball ⟨τ, hτ⟩ i)).1
  have hne2 : ∀ τ ∈ ((Sd E 2)^[N] (SingularSubdivision.chainEquiv (TopCat.of E) 2 c₀)).support,
      ∀ y : Splx 2, ∑ i, y.1 i • q (τ (stdSimplex.vertex i)) ≠ 0 := by
    intro τ hτ y
    obtain ⟨u, r, hsub', -, hmem⟩ := hNc N hN.2.2 τ hτ
    exact (hsub' ((convex_ball _ _).sum_mem (fun i _ => y.2.1 i) y.2.2 fun i _ => hmem _)).1
  have hA := straighten_Sd_iterate_cycle cov hα₀ hstA
  have hB := straighten_Sd_iterate_cycle cov hβ₀ (hstb (hNb N hN.2.1))
  refine ⟨_, _, _, hA.1, hA.2.trans hαa, hB.1, hB.2.trans hβb, fun σ hσ ρ hρ => ?_,
    boundary_straighten_Sd_iterate cov hpk Δ hc₀ (hstb (hNc N hN.2.2)), ?_, ?_, ?_⟩
  · obtain ⟨τ, hτ, hqτ⟩ := exists_apply_eq_radial hstA hσ
    obtain ⟨π, hπ, hqπ⟩ := exists_apply_eq_radial (hstb (hNb N hN.2.1)) hρ
    refine disjoint_of_isGeneric (hgen ⟨τ, hτ⟩ _ fun i => ?_) (hne τ hτ) hqτ hqπ
    fin_cases i <;> exact Finset.mem_union_left _
      (Finset.mem_biUnion.2 ⟨π, hπ, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
  · intro σ hσ
    obtain ⟨τ, hτ, hqτ⟩ := exists_apply_eq_radial hstA hσ
    exact isSmoothOnSimplex_radial _ _ (hne τ hτ) hqτ
  · intro σ hσ
    obtain ⟨τ, hτ, hqτ⟩ := exists_apply_eq_radial (hstb (hNc N hN.2.2)) hσ
    exact isSmoothOnSimplex_radial _ _ (hne2 τ hτ) hqτ
  · intro σ hσ ρ hρ
    obtain ⟨τ, hτ, hqτ⟩ := exists_apply_eq_radial hstA hσ
    obtain ⟨π, hπ, hqπ⟩ := exists_apply_eq_radial (hstb (hNc N hN.2.2)) hρ
    exact finite_translateMeetings_of_isGeneric hpk hfree (hgen ⟨τ, hτ⟩ _ fun i =>
      Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨π, hπ, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)) (hne τ hτ) (hne2 π hπ) hqτ hqπ

/-- A value of the Blanchfield pairing exists on torsion classes. -/
theorem exists_isBlanchfieldValue (hp : IsLinkingNumberCovering K p t) (a b : t.homologyModule)
    (htor : Module.IsTorsion ℤ[T;T⁻¹] t.homologyModule) : ∃ v, IsBlanchfieldValue hp a b v := by
  obtain ⟨Δ, hΔ⟩ := @htor b
  obtain ⟨α, β, c, h1, h2, h3, h4, h5, h6, h7⟩ := exists_generalPosition hp.1 a b hΔ
  exact ⟨_, α, β, Δ, c, h1, h2, h3, h4, h5, nonZeroDivisors.coe_ne_zero Δ, h6, h7, rfl⟩

end Knot
