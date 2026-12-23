import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoreClass
import Canon.Published2.SimplicialPair.RelativeChains

/-!
# The faces off a subcomplex span the relative chains

`Canon.BasedChainComplex.offComplex` is the based complex of those faces, among finitely many graded
faces with incidence numbers, that satisfy a predicate.  For the simplices of a finite simplicial
complex `K` outside a subcomplex `L`, with the signs of the ordered faces as incidence numbers, it
is the official chain complex of the pair `(K, L)`.

## Main definitions

* `Published2.Links.SimplicialPair.incidence`: the coefficients of the simplicial boundary.
* `Published2.Links.SimplicialPair.coefficients`: the coefficients of a relative chain.

## Main results

* `Published2.Links.SimplicialPair.isSquareZero_incidence`
* `Published2.Links.SimplicialPair.coefficients_d`
-/

open Finset AbstractSimplicialComplex Canon.BasedChainComplex Published2.SimplicialPair

noncomputable section

namespace Published2.Links.SimplicialPair

variable {V : Type*} [LinearOrder V] {K : AbstractSimplicialComplex V}

/-- The coefficient of the simplex `r` in the boundary of the simplex `s`. -/
def incidence (r s : Σ q, K.Simplex q) : ℤ :=
  ∑ m : Fin (s.1 + 1),
    if s.2.vertices.erase (s.2.vertex m) = r.2.vertices then (-1) ^ (m : ℕ) else 0

/-- The incidence numbers are the coefficients of the simplicial boundary. -/
theorem simplicialBoundaryMap_single {q : ℕ} (s : K.Simplex (q + 1)) (r : K.Simplex q) :
    K.simplicialBoundaryMap ℝ q (Finsupp.single s 1) r = incidence ⟨q, r⟩ ⟨q + 1, s⟩ := by
  classical
  rw [simplicialBoundaryMap, Finsupp.linearCombination_single, one_smul, Finsupp.finsetSum_apply,
    incidence, Int.cast_sum]
  refine sum_congr rfl fun m _ => ?_
  have h : s.deleteVertex m = r ↔ s.vertices.erase (s.vertex m) = r.vertices := Simplex.ext_iff
  simp only [Finsupp.smul_apply, Finsupp.single_apply, h]
  split_ifs <;> simp

theorem simplicialBoundaryMap_apply {q : ℕ} (c : K.Simplex (q + 1) →₀ ℝ) (r : K.Simplex q) :
    K.simplicialBoundaryMap ℝ q c r = c.sum fun s a => a * incidence ⟨q, r⟩ ⟨q + 1, s⟩ := by
  conv_lhs => rw [← c.sum_single, map_finsuppSum, Finsupp.sum_apply]
  refine Finsupp.sum_congr fun s _ => ?_
  rw [← simplicialBoundaryMap_single, ← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply,
    smul_eq_mul]

variable [Fintype (Σ q, K.Simplex q)]

/-- The incidence numbers of simplices square to zero. -/
theorem isSquareZero_incidence :
    IsSquareZero (fun s : Σ q, K.Simplex q => s.1) fun r s => (incidence r s : ℝ) := by
  rintro ⟨q, r⟩ ⟨_, s⟩ rfl
  let c := K.simplicialBoundaryMap ℝ (q + 1) (Finsupp.single s 1)
  have h := simplicialBoundaryMap_apply c r
  rw [← LinearMap.comp_apply, simplicialBoundaryMap_comp] at h
  refine Eq.trans ?_ h.symm
  have hc (t : K.Simplex (q + 1)) : c t = incidence ⟨q + 1, t⟩ ⟨q + 2, s⟩ :=
    simplicialBoundaryMap_single s t
  refine (sum_subset (s₁ := c.support.map (Function.Embedding.sigmaMk (q + 1))) ?_ ?_).symm.trans
    ((sum_map _ _ _).trans (sum_congr rfl fun t _ => ?_))
  · intro t ht
    obtain ⟨t, -, rfl⟩ := mem_map.1 ht
    exact mem_filter.2 ⟨mem_univ _, rfl⟩
  · rintro ⟨n, t⟩ ht ht'
    obtain rfl : n = q + 1 := (mem_filter.1 ht).2
    have h0 : c t = 0 := by
      by_contra h0
      exact ht' (mem_map_of_mem _ (Finsupp.mem_support_iff.2 h0))
    rw [hc] at h0
    exact mul_eq_zero_of_right _ h0
  · rw [hc]
    exact mul_comm _ _

variable (K) (L : PreAbstractSimplicialComplex V)
  [DecidablePred fun s : Σ q, K.Simplex q => s.2.vertices ∉ L]

omit [Fintype (Σ q, K.Simplex q)] [DecidablePred fun s : Σ q, K.Simplex q => s.2.vertices ∉ L] in
variable {K} in
/-- The simplices round a simplex outside `L` are outside `L`. -/
theorem notMem_of_incidence_ne_zero {r s : Σ q, K.Simplex q} (hr : r.2.vertices ∉ L)
    (h : (incidence r s : ℝ) ≠ 0) : s.2.vertices ∉ L := by
  intro hs
  obtain ⟨m, -, hm⟩ := exists_ne_zero_of_sum_ne_zero (Int.cast_ne_zero.1 h)
  have hm : s.2.vertices.erase (s.2.vertex m) = r.2.vertices := by_contra fun h => hm (if_neg h)
  exact hr ((L.isRelLowerSet_faces hs).2 (hm ▸ erase_subset _ _)
    (K.isRelLowerSet_faces r.2.mem).1)

/-- The incidence numbers of the simplices outside `L` square to zero. -/
theorem isSquareZero_off :
    IsSquareZero (fun s : {s : Σ q, K.Simplex q // s.2.vertices ∉ L} => s.1.1)
      fun r s => (incidence r.1 s.1 : ℝ) :=
  isSquareZero_incidence.restrict fun _ _ _ hr _ h _ => notMem_of_incidence_ne_zero L hr h

/-- The based complex of the simplices of `K` outside `L`. -/
abbrev basedComplex : Canon.BasedChainComplex ℝ :=
  offComplex (isSquareZero_off K L)

/-- The `q`-simplices of `K` outside `L`, in the order of the based complex. -/
def simplexEquiv (q : ℕ) : Fin ((basedComplex K L).rank q) ≃ {s : K.Simplex q // s.vertices ∉ L} :=
  (faceEquiv (fun s : {s : Σ q, K.Simplex q // s.2.vertices ∉ L} => s.1.1) q).trans
    { toFun s := ⟨⟨s.1.1.2.vertices, s.1.1.2.mem, s.1.1.2.card_eq.trans (congrArg (· + 1) s.2)⟩,
        s.1.2⟩
      invFun s := ⟨⟨⟨q, s.1⟩, s.2⟩, rfl⟩
      left_inv := by
        rintro ⟨⟨⟨_, s⟩, hs⟩, rfl⟩
        rfl
      right_inv _ := rfl }

/-- The differentials of the based complex are the matrices of incidence numbers. -/
theorem basedComplex_differential (q : ℕ) (k : Fin ((basedComplex K L).rank q))
    (j : Fin ((basedComplex K L).rank (q + 1))) : (basedComplex K L).differential q k j =
      incidence ⟨q, (simplexEquiv K L q k).1⟩ ⟨q + 1, (simplexEquiv K L (q + 1) j).1⟩ := by
  have h (q : ℕ) (s : {s : {s : Σ q, K.Simplex q // s.2.vertices ∉ L} // s.1.1 = q}) : s.1.1 =
      ⟨q, s.1.1.2.vertices, s.1.1.2.mem, s.1.1.2.card_eq.trans (congrArg (· + 1) s.2)⟩ := by
    obtain ⟨⟨⟨_, s⟩, hs⟩, rfl⟩ := s
    rfl
  exact congrArg₂ (fun r s => (incidence r s : ℝ)) (h q _) (h (q + 1) _)

/-- The coefficients of a relative `q`-chain of the pair `(K, L)` at the `q`-simplices outside `L`
identify the relative chains with the chains of the based complex. -/
def coefficients (q : ℕ) :
    (relativeChainComplex K L ℝ).X q ≃ₗ[ℝ] (basedComplex K L).Chains q :=
  let f : (K.simplicialChainComplex ℝ).X q →ₗ[ℝ] (basedComplex K L).Chains q :=
    LinearMap.pi fun k => Finsupp.lapply (simplexEquiv K L q k).1
  have hf : LinearMap.ker f = subcomplexChains K L ℝ q := by
    ext (c : K.Simplex q →₀ ℝ)
    refine (LinearMap.mem_ker.trans funext_iff).trans ⟨fun h s hs => ?_, fun h k => ?_⟩
    · by_contra hL
      refine Finsupp.mem_support_iff.1 hs ?_
      exact (congrArg (fun s => c s.1) ((simplexEquiv K L q).apply_symm_apply ⟨s, hL⟩)).symm.trans
        (h _)
    · by_contra hs
      exact (simplexEquiv K L q k).2 (h (Finsupp.mem_support_iff.2 hs))
  (Submodule.quotEquivOfEq _ _ hf.symm).trans <| f.quotKerEquivOfSurjective fun z =>
    ⟨∑ k, Finsupp.single (simplexEquiv K L q k).1 (z k), by
      ext k
      change (∑ j, Finsupp.single _ (z j) : K.Simplex q →₀ ℝ) _ = z k
      rw [Finsupp.finsetSum_apply, sum_eq_single k]
      · exact Finsupp.single_eq_same
      · exact fun j _ hj => Finsupp.single_eq_of_ne fun h =>
          hj ((simplexEquiv K L q).injective (Subtype.ext h)).symm
      · simp⟩

omit [Fintype (Σ q, K.Simplex q)] [DecidablePred fun s : Σ q, K.Simplex q => s.2.vertices ∉ L] in
/-- The differential of the pair is induced by the boundary map of `K`. -/
theorem relativeChainComplex_d_mk (q : ℕ) (c : K.Simplex (q + 1) →₀ ℝ) :
    (relativeChainComplex K L ℝ).d (q + 1) q (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk (K.simplicialBoundaryMap ℝ q c) := by
  refine (congrArg (fun f => f.hom (Submodule.Quotient.mk c)) (ChainComplex.of_d
    (fun q => ModuleCat.of ℝ ((K.simplicialChainComplex ℝ).X q ⧸ subcomplexChains K L ℝ q))
    _ q)).trans ?_
  exact congrArg Submodule.Quotient.mk (congrArg (fun f => f.hom c) (ChainComplex.of_d
    (fun q => ModuleCat.of ℝ (K.Simplex q →₀ ℝ)) _ q))

/-- **The faces off a subcomplex span the relative chains.**  For a finite simplicial complex `K`
and a subcomplex `L`, the differential of the official relative chains of `(K, L)` is that of the
based complex `offComplex` of the simplices outside `L`. -/
theorem coefficients_d (q : ℕ) (x : (relativeChainComplex K L ℝ).X (q + 1)) :
    coefficients K L q ((relativeChainComplex K L ℝ).d (q + 1) q x) =
      (basedComplex K L).d q (coefficients K L (q + 1) x) := by
  obtain ⟨(c : K.Simplex (q + 1) →₀ ℝ), rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [relativeChainComplex_d_mk]
  funext k
  change K.simplicialBoundaryMap ℝ q c (simplexEquiv K L q k).1 =
    ∑ j, (basedComplex K L).differential q k j * c (simplexEquiv K L (q + 1) j).1
  simp only [basedComplex_differential]
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' h h' =>
    rw [map_add]
    simp only [Finsupp.add_apply, mul_add, sum_add_distrib]
    exact congrArg₂ (· + ·) h h'
  | single s a =>
    rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, simplicialBoundaryMap_single]
    by_cases hs : s.vertices ∈ L
    · have h0 : (incidence ⟨q, (simplexEquiv K L q k).1⟩ ⟨q + 1, s⟩ : ℝ) = 0 :=
        by_contra fun h => notMem_of_incidence_ne_zero L (simplexEquiv K L q k).2 h hs
      rw [sum_eq_zero fun j _ => ?_, h0, smul_zero]
      rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne fun h => ?_, smul_zero, mul_zero]
      exact (simplexEquiv K L (q + 1) j).2 (h ▸ hs)
    · have hj := (simplexEquiv K L (q + 1)).apply_symm_apply ⟨s, hs⟩
      rw [sum_eq_single ((simplexEquiv K L (q + 1)).symm ⟨s, hs⟩) (fun j _ h => ?_) (by simp), hj]
      · simp [mul_comm]
      · rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne fun h' => h ?_, smul_zero, mul_zero]
        exact (Equiv.eq_symm_apply _).2 (Subtype.ext h')

end Published2.Links.SimplicialPair
