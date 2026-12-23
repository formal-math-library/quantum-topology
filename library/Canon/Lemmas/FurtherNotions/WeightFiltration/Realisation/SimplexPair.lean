/-
The cohomology of a space times a simplex, relative to the boundary of the simplex.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Realisation.Attach
import Canon.Lemmas.FurtherNotions.WeightFiltration.Realisation.SimplexBoundary

/-!
# A space times a simplex, relative to the boundary

The slant product with the simplex is an isomorphism `H^(s + q)(E × Δ^s, E × ∂Δ^s) → H^q(E)`, and
the relative cohomology vanishes in the degrees below `s`.  The proof is by induction on `s`, with
the connecting homomorphism of the triple of `Δ^(s + 1)`, its boundary, and the faces through the
first vertex.

## Main results

* `FurtherNotions.WeightFiltration.mem_relativeCoboundaries_of_slant`: injectivity.
* `FurtherNotions.WeightFiltration.exists_slant_sub_mem`: surjectivity.
-/

open Topology Set AlgebraicTopology
open CategoryTheory Simplicial Opposite

universe u v w

namespace FurtherNotions.WeightFiltration

variable (R : Type w) [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]
  {E X Y : Type u} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Representatives -/

/-- Surjectivity on relative cohomology, for cocycles. -/
theorem exists_sub_mem_of_bijective {S : Set X} {T : Set Y} {n : ℕ} {f : C(X, Y)}
    {hf : MapsTo f S T} (h : Function.Bijective (relativeCohomology.map R A n f hf))
    {ψ : singularCochain X A n} (hψ : ψ ∈ relativeCocycles R X A S n) :
    ∃ φ ∈ relativeCocycles R Y A T n,
      singularCochainMap R A n f φ - ψ ∈ relativeCoboundaries R X A S n := by
  obtain ⟨z, hz⟩ := h.2 (Submodule.Quotient.mk ⟨ψ, hψ⟩)
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [relativeCohomology.map_mk, relativeCohomology.mk_eq_mk_iff] at hz
  exact ⟨φ, φ.2, hz⟩

/-- Injectivity on relative cohomology, for cocycles. -/
theorem mem_relativeCoboundaries_of_bijective {S : Set X} {T : Set Y} {n : ℕ} {f : C(X, Y)}
    {hf : MapsTo f S T} (h : Function.Bijective (relativeCohomology.map R A n f hf))
    {φ : singularCochain Y A n} (hφ : φ ∈ relativeCocycles R Y A T n)
    (hφ' : singularCochainMap R A n f φ ∈ relativeCoboundaries R X A S n) :
    φ ∈ relativeCoboundaries R Y A T n := by
  have h1 : relativeCohomology.map R A n f hf (Submodule.Quotient.mk ⟨φ, hφ⟩) = 0 := by
    rw [relativeCohomology.map_mk, relativeCohomology.mk_eq_zero_iff]
    exact hφ'
  exact (relativeCohomology.mk_eq_zero_iff ⟨φ, hφ⟩).1 (h.1 (h1.trans (map_zero _).symm))

/-- The pull-back of a relative cocycle along a map of pairs. -/
theorem singularCochainMap_mem_relativeCocycles {S : Set X} {T : Set Y} {n : ℕ} {f : C(X, Y)}
    (hf : MapsTo f S T) {φ : singularCochain Y A n} (hφ : φ ∈ relativeCocycles R Y A T n) :
    singularCochainMap R A n f φ ∈ relativeCocycles R X A S n := by
  refine mem_relativeCocycles_iff.2
    ⟨singularCochainMap_mem_relativeCochains_of_mapsTo R A n f hf hφ.1, ?_⟩
  rw [← singularCochainMap_singularCoboundary, (mem_relativeCocycles_iff.1 hφ).2, map_zero]

/-- The connecting homomorphism is the coboundary of the extension by zero. -/
theorem relativeCocycleConnecting_coe {S : Set X} {T : Set ↥S} {n : ℕ}
    (ψ : relativeCocycles R ↥S A T n) :
    (relativeCocycleConnecting R A S T n ψ : singularCochain X A (n + 1)) =
      singularCoboundary R X A n
        (singularCochainExtend R A n ((ContinuousMap.id X).restrict S) ψ) :=
  rfl

/-! ### The slant product of a relative coboundary -/

/-- The slant product of the coboundary of a cochain that vanishes on the images of the faces. -/
theorem slant_coboundary_mem {n s q : ℕ} (h : s + q = n + 1)
    (c : C(E × stdSimplex ℝ (Fin (s + 1)), Y)) {B : Set Y} (hc : MapsTo c (boundary E s) B)
    {η : singularCochain Y A n} (hη : η ∈ relativeCochains R Y A B n) :
    slant R (n + 1) s q c (singularCoboundary R Y A n η) ∈ singularCoboundariesB R E A q := by
  rcases s with _ | s
  · obtain rfl : q = n + 1 := by omega
    rw [slant_coboundary_zero_left]
    exact ⟨_, rfl⟩
  have h0 : ∀ (q : ℕ) (j : Fin (s + 2)), slant R n s q (faceMap c j) η = 0 := fun q j =>
    slant_eq_zero R n s q _ hη fun x =>
      hc ⟨j, simplexMap_apply_of_ne (fun i => Fin.succAbove_ne j i) x.2⟩
  rcases q with _ | q
  · obtain rfl : n = s := by omega
    rw [slant_coboundary_zero_right]
    simp [h0]
  · rw [slant_coboundary R (by omega)]
    simp only [h0, smul_zero, Finset.sum_const_zero, zero_add]
    exact Submodule.smul_of_tower_mem _ _ ⟨_, rfl⟩

/-- The slant product of a relative coboundary. -/
theorem slant_mem_of_mem_relativeCoboundaries {n s q : ℕ} (h : s + q = n)
    (c : C(E × stdSimplex ℝ (Fin (s + 1)), Y)) {B : Set Y} (hc : MapsTo c (boundary E s) B)
    {φ : singularCochain Y A n} (hφ : φ ∈ relativeCoboundaries R Y A B n) :
    slant R n s q c φ ∈ singularCoboundariesB R E A q := by
  rcases n with _ | n
  · rw [mem_relativeCoboundaries_zero_iff.1 hφ, map_zero]
    exact Submodule.zero_mem _
  · obtain ⟨η, hη, rfl⟩ := mem_relativeCoboundaries_succ_iff.1 hφ
    exact slant_coboundary_mem R h c hc hη

/-! ### The horn -/

variable (E) in
/-- The union of the faces of `Δ^(s + 1)` through the first vertex, times `E`. -/
def horn (s : ℕ) : Set (E × stdSimplex ℝ (Fin (s + 2))) := {x | ∃ j : Fin (s + 1), x.2 j.succ = 0}

omit [TopologicalSpace E] in
/-- The horn is part of the boundary. -/
theorem horn_subset_boundary (s : ℕ) : horn E s ⊆ boundary E (s + 1) :=
  fun _ ⟨j, hj⟩ => ⟨j.succ, hj⟩

/-- The contraction of the simplex to its first vertex. -/
noncomputable def contractSimplex (s : ℕ) :
    C(unitInterval × stdSimplex ℝ (Fin (s + 2)), stdSimplex ℝ (Fin (s + 2))) where
  toFun p := ⟨fun j => (1 - (p.1 : ℝ)) * p.2 j + p.1 * (Pi.single 0 1 : Fin (s + 2) → ℝ) j, by
    refine ⟨fun j => add_nonneg (mul_nonneg (sub_nonneg.2 p.1.2.2) (stdSimplex.zero_le p.2 j))
      (mul_nonneg p.1.2.1 (by rw [Pi.single_apply]; split_ifs <;> norm_num)), ?_⟩
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, stdSimplex.sum_eq_one]
    simp⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
    have := (continuous_coord j).comp (continuous_snd (X := unitInterval))
    have h2 : Continuous fun p : unitInterval × stdSimplex ℝ (Fin (s + 2)) => p.2 j := this
    fun_prop

/-- The coordinates during the contraction. -/
theorem contractSimplex_apply (s : ℕ) (p : unitInterval × stdSimplex ℝ (Fin (s + 2)))
    (j : Fin (s + 2)) :
    contractSimplex s p j = (1 - (p.1 : ℝ)) * p.2 j + p.1 * (Pi.single 0 1 : Fin (s + 2) → ℝ) j :=
  rfl

/-- The cohomology relative to the horn vanishes. -/
theorem subsingleton_horn (s n : ℕ) :
    Subsingleton (relativeCohomology R (E × stdSimplex ℝ (Fin (s + 2))) A (horn E s) n) := by
  refine relativeCohomology.subsingleton_of_homotopy R A n
    ⟨fun p => (p.2.1, contractSimplex s (p.1, p.2.2)), by fun_prop⟩ ?_ ?_ ?_
  · intro x
    refine Prod.ext rfl (Subtype.ext (funext fun j => ?_))
    change contractSimplex s (0, x.2) j = x.2 j
    rw [contractSimplex_apply]
    simp
  · rintro t x ⟨j, hj⟩
    refine ⟨j, ?_⟩
    change contractSimplex s (t, x.2) j.succ = 0
    rw [contractSimplex_apply]
    simp [hj]
  · intro x
    refine ⟨0, ?_⟩
    change contractSimplex s (1, x.2) (Fin.succ 0) = 0
    rw [contractSimplex_apply]
    simp

variable (E) in
/-- The face opposite to the first vertex, as a map to the boundary. -/
noncomputable def firstFace (s : ℕ) : C(E × stdSimplex ℝ (Fin (s + 1)), ↥(boundary E (s + 1))) where
  toFun x := ⟨(x.1, simplexMap (0 : Fin (s + 2)).succAbove x.2), 0,
    simplexMap_apply_of_ne (fun i => Fin.succAbove_ne 0 i) x.2⟩
  continuous_toFun := by fun_prop

/-- The first face meets the horn in its boundary. -/
theorem firstFace_mem_horn_iff {s : ℕ} (x : E × stdSimplex ℝ (Fin (s + 1))) :
    firstFace E s x ∈ (Subtype.val ⁻¹' horn E s : Set ↥(boundary E (s + 1))) ↔
      x ∈ boundary E s := by
  change (∃ j : Fin (s + 1), simplexMap (0 : Fin (s + 2)).succAbove x.2 j.succ = 0) ↔ ∃ j, x.2 j = 0
  refine exists_congr fun j => ?_
  rw [← Fin.succAbove_zero_apply, simplexMap_apply Fin.succAbove_right_injective]

/-- The boundary relative to the horn is the first face relative to its boundary. -/
theorem bijective_map_firstFace (s n : ℕ)
    (hm : MapsTo (firstFace E s) (boundary E s) (Subtype.val ⁻¹' horn E s)) :
    Function.Bijective (relativeCohomology.map R A n (firstFace E s) hm) := by
  have hinj : Function.Injective (firstFace E s) := fun x x' h =>
     Prod.ext (congrArg (fun y => y.1.1) h)
      (simplexMap_injective Fin.succAbove_right_injective (congrArg (fun y => y.1.2) h))
  refine bijective_map_of_attach R A (cofibred_boundary s) (firstFace E s) ?_
    firstFace_mem_horn_iff (fun x x' h => Or.inl (hinj h)) n hm
  have hcl : IsClosed (horn E s) := by
    rw [horn, ofPred_exists]
    exact isClosed_iUnion_of_finite fun j =>
      isClosed_eq ((continuous_coord j.succ).comp continuous_snd) continuous_const
  refine IsClosedMap.isQuotientMap (IsClosedMap.sumElim ?_ ?_) (by fun_prop) ?_
  · exact (hcl.preimage continuous_subtype_val).isClosedMap_subtype_val
  · refine IsClosedMap.codRestrict (f := Prod.map id (simplexMap (0 : Fin (s + 2)).succAbove)) ?_ _
    exact (IsClosedEmbedding.id.prodMap
      (isClosedEmbedding_simplexMap Fin.succAbove_right_injective)).isClosedMap
  · rintro ⟨x, j, hj⟩
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
    · obtain ⟨t, ht⟩ := exists_simplexMap_succAbove hj
      exact ⟨Sum.inr (x.1, t), Subtype.ext (Prod.ext rfl ht)⟩
    · exact ⟨Sum.inl ⟨⟨x, _⟩, i, hj⟩, rfl⟩

/-! ### The case of a point -/

/-- The slant product with a point is the pull-back. -/
theorem slant_zero {n : ℕ} (c : C(E × stdSimplex ℝ (Fin 1), Y)) (φ : singularCochain Y A n) :
    slant R n 0 n c φ = singularCochainMap R A n
      (c.comp ((ContinuousMap.id E).prodMk (ContinuousMap.const E default))) φ := by
  funext σ
  rw [slant_apply, Finset.powersetCard_zero, Finset.sum_singleton, singularCochainMap_apply]
  have h1 : ChainFactorization.EilenbergZilber.EZ.sgn 0 ∅ = 1 := by
    simp [ChainFactorization.EilenbergZilber.EZ.sgn]
  rw [h1, one_smul]
  refine congrArg φ (SingularSimplex.ext_toMap fun t => ?_)
  rw [toMap_prism, toMap_toSSet_map]
  refine congrArg c (Prod.ext ?_ (Subsingleton.elim _ _))
  have h2 : SingularSimplex.clamp n n
      (fun x => x - ChainFactorization.EilenbergZilber.EZ.lv ∅ x) = id := by
    funext i
    apply Fin.ext
    rw [SingularSimplex.clamp_val]
    simp [ChainFactorization.EilenbergZilber.EZ.lv, Nat.lt_succ_iff.1 i.isLt]
  rw [h2]
  exact congrArg (SingularSimplex.toMap σ) (stdSimplex.map_id_apply t)

/-! ### The induction -/

/-- The faces of the extension by zero of a cochain of the boundary. -/
theorem sum_slant_extend {s m q : ℕ} {ψ : singularCochain ↥(boundary E (s + 1)) A m}
    (hψ : ψ ∈ relativeCochains R ↥(boundary E (s + 1)) A (Subtype.val ⁻¹' horn E s) m) :
    ∑ j : Fin (s + 2), (-1 : ℤ) ^ j.val • slant R m s q (faceMap (ContinuousMap.id _) j)
        (singularCochainExtend R A m ((ContinuousMap.id _).restrict (boundary E (s + 1))) ψ) =
      slant R m s q (ContinuousMap.id _) (singularCochainMap R A m (firstFace E s) ψ) := by
  have hχ := extend_mem_relativeCochains (R := R) (T := horn E s) hψ
  rw [Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero]
  · rw [slant_singularCochainMap]
    simp only [Fin.val_zero, pow_zero, one_smul]
    conv_rhs => rw [← singularCochainMap_singularCochainExtend (R := R) m
      ((ContinuousMap.id _).restrict (boundary E (s + 1))) (restrict_id_injective _) ψ]
    rfl
  · intro j _
    rw [slant_eq_zero R m s q _ hχ fun x => ?_, smul_zero]
    exact ⟨j, simplexMap_apply_of_ne (fun i => Fin.succAbove_ne j.succ i) x.2⟩

/-- The slant product and the connecting homomorphism. -/
theorem slant_extend_sub_mem {s m q : ℕ} (h : s + q = m)
    {ψ : singularCochain ↥(boundary E (s + 1)) A m}
    (hψ : ψ ∈ relativeCochains R ↥(boundary E (s + 1)) A (Subtype.val ⁻¹' horn E s) m) :
    slant R (m + 1) (s + 1) q (ContinuousMap.id _) (singularCoboundary R _ A m
        (singularCochainExtend R A m ((ContinuousMap.id _).restrict (boundary E (s + 1))) ψ)) -
      slant R m s q (ContinuousMap.id _) (singularCochainMap R A m (firstFace E s) ψ) ∈
        singularCoboundariesB R E A q := by
  rw [← sum_slant_extend R hψ]
  rcases q with _ | q
  · obtain rfl : m = s := by omega
    rw [slant_coboundary_zero_right, sub_self]
    exact Submodule.zero_mem _
  · rw [slant_coboundary R (by omega), add_sub_cancel_left]
    exact Submodule.smul_of_tower_mem _ _ ⟨_, rfl⟩

/-- The coboundaries relative to the empty set. -/
theorem relativeCoboundaries_of_eq_empty {S : Set X} (hS : S = ∅) (n : ℕ) :
    relativeCoboundaries R X A S n = singularCoboundariesB R X A n := by
  rcases n with _ | n
  · rfl
  · have h1 : relativeCochains R X A S n = ⊤ := by
      refine eq_top_iff.2 fun φ _ => mem_relativeCochains_iff_forall.2 fun σ hσ => ?_
      exact absurd (hσ (stdSimplex.vertex 0)) (by rw [hS]; exact notMem_empty _)
    change (relativeCochains R X A S n).map _ = _
    rw [h1, Submodule.map_top]
    rfl

/-- The pull-back of a coboundary is a coboundary. -/
theorem singularCochainMap_mem_singularCoboundariesB {n : ℕ} (f : C(X, Y))
    {φ : singularCochain Y A n} (hφ : φ ∈ singularCoboundariesB R Y A n) :
    singularCochainMap R A n f φ ∈ singularCoboundariesB R X A n := by
  rcases n with _ | n
  · change φ = 0 at hφ
    rw [hφ, map_zero]
    exact Submodule.zero_mem _
  · obtain ⟨η, rfl⟩ := hφ
    exact ⟨_, (singularCochainMap_singularCoboundary R A n f η).symm⟩

/-- **The slant product with the simplex is injective** on the cohomology of `(E × Δ^s, E × ∂Δ^s)`,
which vanishes in the degrees below `s`. -/
theorem mem_relativeCoboundaries_of_slant (s : ℕ) :
    ∀ {n : ℕ} {φ : singularCochain (E × stdSimplex ℝ (Fin (s + 1))) A n},
      φ ∈ relativeCocycles R _ A (boundary E s) n →
      (∀ q, s + q = n → slant R n s q (ContinuousMap.id _) φ ∈ singularCoboundariesB R E A q) →
      φ ∈ relativeCoboundaries R _ A (boundary E s) n := by
  induction s with
  | zero =>
    intro n φ hφ h
    have h1 := h n (zero_add n)
    rw [slant_zero] at h1
    rw [relativeCoboundaries_of_eq_empty R boundary_zero]
    have h2 := singularCochainMap_mem_singularCoboundariesB R
      (ContinuousMap.fst : C(E × stdSimplex ℝ (Fin 1), E)) h1
    rw [← LinearMap.comp_apply, ← singularCochainMap_comp] at h2
    convert h2
    have h3 : ((ContinuousMap.id (E × stdSimplex ℝ (Fin 1))).comp
        ((ContinuousMap.id E).prodMk (ContinuousMap.const E default))).comp
          (ContinuousMap.fst : C(E × stdSimplex ℝ (Fin 1), E)) = ContinuousMap.id _ :=
      ContinuousMap.ext fun x => Prod.ext rfl (Subsingleton.elim _ _)
    rw [h3, singularCochainMap_id]
    rfl
  | succ s ih =>
    intro n φ hφ h
    have hΛ := subsingleton_horn R (A := A) (E := E) s
    rcases n with _ | m
    · have h1 : φ ∈ relativeCocycles R _ A (horn E s) 0 :=
        ⟨relativeCochains_le_of_subset (horn_subset_boundary s) 0 hφ.1, hφ.2⟩
      have := hΛ 0
      exact mem_relativeCoboundaries_zero_iff.2
        (mem_relativeCoboundaries_zero_iff.1 (mem_relativeCoboundaries_of_subsingleton h1))
    obtain ⟨z, hz⟩ := (relativeCohomology.bijective_connecting_of_subsingleton R A
      (horn_subset_boundary (E := E) s) hΛ m).2 (Submodule.Quotient.mk ⟨φ, hφ⟩)
    obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    suffices hψ : (ψ : singularCochain ↥(boundary E (s + 1)) A m) ∈
        relativeCoboundaries R _ A (Subtype.val ⁻¹' horn E s) m by
      rw [(relativeCohomology.mk_eq_zero_iff ψ).2 hψ, map_zero] at hz
      exact (relativeCohomology.mk_eq_zero_iff ⟨φ, hφ⟩).1 hz.symm
    have hm : MapsTo (firstFace E s) (boundary E s) (Subtype.val ⁻¹' horn E s) :=
      fun x hx => (firstFace_mem_horn_iff x).2 hx
    refine mem_relativeCoboundaries_of_bijective R (bijective_map_firstFace R s m hm) ψ.2 ?_
    refine ih (singularCochainMap_mem_relativeCocycles R hm ψ.2) fun q hq => ?_
    rw [relativeCohomology.connecting_mk, relativeCohomology.mk_eq_mk_iff] at hz
    obtain ⟨η, hη, hηφ⟩ := mem_relativeCoboundaries_succ_iff.1 hz
    have h1 := slant_coboundary_mem R (show s + 1 + q = m + 1 by omega) (ContinuousMap.id _)
      (fun _ hx => hx) hη
    rw [hηφ, map_sub] at h1
    have h2 := Submodule.add_mem _ h1 (h q (by omega))
    rw [sub_add_cancel] at h2
    have h3 := Submodule.sub_mem _ h2 (slant_extend_sub_mem R hq ψ.2.1)
    rwa [relativeCocycleConnecting_coe, sub_sub_cancel] at h3

/-- **The slant product with the simplex is surjective** from the cohomology of
`(E × Δ^s, E × ∂Δ^s)` to that of `E`. -/
theorem exists_slant_sub_mem (s : ℕ) :
    ∀ {n q : ℕ} (_ : s + q = n) {ξ : singularCochain E A q}, ξ ∈ singularCocyclesB R E A q →
      ∃ φ ∈ relativeCocycles R (E × stdSimplex ℝ (Fin (s + 1))) A (boundary E s) n,
        slant R n s q (ContinuousMap.id _) φ - ξ ∈ singularCoboundariesB R E A q := by
  induction s with
  | zero =>
    intro n q h ξ hξ
    obtain rfl : q = n := by omega
    refine ⟨singularCochainMap R A q ContinuousMap.fst ξ, mem_relativeCocycles_iff.2 ⟨?_, ?_⟩, ?_⟩
    · refine mem_relativeCochains_iff_forall.2 fun σ hσ => ?_
      exact absurd (hσ (stdSimplex.vertex 0)) (by rw [boundary_zero]; exact notMem_empty _)
    · rw [← singularCochainMap_singularCoboundary, show singularCoboundary R E A q ξ = 0 from hξ,
        map_zero]
    · rw [slant_zero, ← LinearMap.comp_apply, ← singularCochainMap_comp]
      have h3 : (ContinuousMap.fst : C(E × stdSimplex ℝ (Fin 1), E)).comp
          ((ContinuousMap.id (E × stdSimplex ℝ (Fin 1))).comp
            ((ContinuousMap.id E).prodMk (ContinuousMap.const E default))) = ContinuousMap.id _ :=
        rfl
      rw [h3, singularCochainMap_id, LinearMap.id_apply, sub_self]
      exact Submodule.zero_mem _
  | succ s ih =>
    intro n q h ξ hξ
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨s + q, by omega⟩
    have hm : MapsTo (firstFace E s) (boundary E s) (Subtype.val ⁻¹' horn E s) :=
      fun x hx => (firstFace_mem_horn_iff x).2 hx
    have hq : s + q = m := by omega
    obtain ⟨φ, hφ, hφξ⟩ := ih hq hξ
    obtain ⟨ψ, hψ, hψφ⟩ := exists_sub_mem_of_bijective R (bijective_map_firstFace R s m hm) hφ
    have h1 := slant_mem_of_mem_relativeCoboundaries R hq (ContinuousMap.id _) (fun _ hx => hx) hψφ
    rw [map_sub] at h1
    refine ⟨relativeCocycleConnecting R A _ _ m ⟨ψ, hψ⟩, Subtype.property _, ?_⟩
    have h2 := Submodule.add_mem _ (slant_extend_sub_mem R hq hψ.1) (Submodule.add_mem _ h1 hφξ)
    rwa [sub_add_sub_cancel, sub_add_sub_cancel] at h2

end FurtherNotions.WeightFiltration
