/-
Products of Grassmannians as closed subsets of a Grassmannian.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Pairs.Regular
import Mathlib.LinearAlgebra.Quotient.Pi

/-!
# Products of closed sets of pairs

A family of subspaces of finitely many spaces is stored as the product of its members, a subspace of
the product of the spaces.  The products of subspaces of given codimensions form a closed subset of
the Grassmannian, whose projections to the factors are regular, so a product of closed sets of pairs
of subspaces is one closed set of pairs.

## Main definitions

* `FurtherNotions.WeightFiltration.productPoint E W`: the product of the subspaces `W i`.
* `FurtherNotions.WeightFiltration.productPair E X x`: the pair of subspaces that stands for a family
  `x` of members of the sets `X i`.
* `FurtherNotions.WeightFiltration.factor E X`: the members of the family.

## Main results

* `FurtherNotions.WeightFiltration.IsRegularMap.comap`: inverse images under linear maps are regular.
* `FurtherNotions.WeightFiltration.isRegularMap_productPoint`: maps to a product are regular when their
  components are.
* `FurtherNotions.WeightFiltration.isRegularPairMap_factor`: the projections are regular.
* `FurtherNotions.WeightFiltration.isZariskiClosedPair_range_productPair`: products are closed.
-/

open Module MvPolynomial Module.Grassmannian Set

namespace FurtherNotions.WeightFiltration

section Minors

variable {K : Type*} [Field K] {U : Type*} [AddCommGroup U] [Module K U] {N : Submodule K U} {d : ℕ}

/-- Forms that vanish on `N` and have a non-zero determinant at `d` vectors bound the codimension of
`N` from below. -/
theorem le_finrank_of_pluckerCoord_ne_zero [Module.Finite K (U ⧸ N)] {f : Fin d → Dual K U}
    (hf : ∀ k, ∀ x ∈ N, f k x = 0) {v : Fin d → U} (hv : pluckerCoord f v ≠ 0) :
    d ≤ finrank K (U ⧸ N) := by
  have h : LinearIndependent K fun j => N.mkQ (v j) := by
    refine Fintype.linearIndependent_iff.2 fun c hc => congrFun
      (Matrix.eq_zero_of_mulVec_eq_zero hv (funext fun k => ?_))
    have hmem : ∑ j, c j • v j ∈ N := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum, ← hc]
      exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
    have := hf k _ hmem
    rw [map_sum] at this
    simpa [Matrix.mulVec, dotProduct, mul_comm] using this
  simpa using h.fintype_card_le_finrank

/-- Forms with the common kernel `N` have a non-zero determinant of each size up to the codimension
of `N`. -/
theorem exists_pluckerCoord_ne_zero_of_le_finrank {ι : Type*} [Finite ι] {f : ι → Dual K U}
    (hf : ∀ x, (∀ i, f i x = 0) → x ∈ N) (hd : d ≤ finrank K (U ⧸ N)) :
    ∃ (I : Fin d → ι) (v : Fin d → U), pluckerCoord (f ∘ I) v ≠ 0 := by
  obtain ⟨q, hq⟩ := exists_linearIndependent_of_le_finrank hd
  choose v hv using fun j => N.mkQ_surjective (q j)
  let r : ι → Fin d → K := fun i j => f i (v j)
  have hspan : Submodule.span K (range r) = ⊤ := by
    by_contra hne
    obtain ⟨g, hg, hgr⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    refine hg (LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_)
    refine Fintype.linearIndependent_iff.1 hq (fun j => g (Pi.single j 1)) ?_ j
    have hmem : ∑ j, g (Pi.single j 1) • v j ∈ N := hf _ fun i => by
      have h1 : g (r i) = 0 := hgr (Submodule.subset_span ⟨i, rfl⟩)
      rw [← Finset.univ_sum_single (r i), map_sum] at h1
      rw [map_sum, ← h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul,
        mul_one]
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum] at hmem
    rw [← hmem]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hv]
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' K r
  have := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have hcard : Fintype.card κ = d := by
    rw [← finrank_eq_card_basis (Basis.mk hli (hsp.trans hspan).ge), finrank_fin_fun]
  let e : Fin d ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, v, ?_⟩
  have h := (hli.comp e e.injective)
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 h)).ne_zero

end Minors

section Comap

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] {a b : ℕ}
  {V' : Type*} [AddCommGroup V'] [Module K V'] {c d : ℕ} {U : Type*} [AddCommGroup U] [Module K U]
  {S : Set (Grassmannian K V a × Grassmannian K V b)}

/-- The inverse image of a point of a Grassmannian has finite codimension. -/
theorem finite_quotient_comap (s : U →ₗ[K] V') (W : Grassmannian K V' c) :
    Module.Finite K (U ⧸ W.toSubmodule.comap s) :=
  Module.Finite.of_injective (Submodule.mapQ _ W.toSubmodule s le_rfl)
    (LinearMap.ker_eq_bot.1 (by rw [Submodule.ker_mapQ, Submodule.mkQ_map_self]))

/-- Inverse images of regular families of subspaces are regular when their codimension is
constant. -/
theorem IsRegularMap.comap {π : S → Grassmannian K V' c} (hπ : IsRegularMap π) (s : U →ₗ[K] V')
    {π' : S → Grassmannian K U d} (h : ∀ y, (π' y).toSubmodule = (π y).toSubmodule.comap s) :
    IsRegularMap π' := by
  intro x
  obtain ⟨χ₀, Φ, hχ₀, hΦ⟩ := hπ x
  obtain ⟨I, v, hv⟩ := exists_pluckerCoord_ne_zero_of_le_finrank (N := (π' x).toSubmodule)
    (f := fun i => (χ₀ i).comp s) (fun u hu => by rw [h]; exact hχ₀.mem_iff.2 hu)
    (finrank_quotient (π' x)).ge
  refine ⟨fun k => (χ₀ (I k)).comp s, fun k u => Φ (I k) (s u),
    isCoframe_of_pluckerCoord_ne_zero (fun k u hu => ?_) hv, fun y φ ψ hφ hψ => ?_⟩
  · rw [h] at hu
    exact hχ₀.mem_iff.1 hu (I k)
  · obtain ⟨χ, hχ, hχ0, hχx⟩ := hΦ y φ ψ hφ hψ
    refine ⟨fun k => (χ (I k)).comp s, fun k u => hχ _ _, fun k u hu => ?_, fun hyx k => ?_⟩
    · rw [h] at hu
      exact hχ0 (I k) _ hu
    · obtain ⟨l, hl, hl'⟩ := hχx hyx (I k)
      exact ⟨l, hl, congrArg (fun f : Dual K V' => f.comp s) hl'⟩

/-- The points whose image has an inverse image of codimension at most `d` form a closed set. -/
theorem IsRegularMap.isZariskiClosedPair_finrank_le (hS : IsZariskiClosedPair S)
    {π : S → Grassmannian K V' c} (hπ : IsRegularMap π) (s : U →ₗ[K] V') (d : ℕ) :
    IsZariskiClosedPair
      {W | ∃ h : W ∈ S, finrank K (U ⧸ (π ⟨W, h⟩).toSubmodule.comap s) ≤ d} := by
  obtain ⟨P, hP⟩ := hS
  choose χ₀ Φ hχ₀ hΦ using hπ
  refine ⟨P ∪ {p | ∃ (x : S) (I : Fin (d + 1) → Fin c) (v : Fin (d + 1) → U),
    p = (Matrix.of fun k j => Φ x (I k) (s (v j))).det}, fun W φ ψ hφ hψ => ⟨?_, fun H => ?_⟩⟩
  · rintro ⟨hW, hd⟩ p (hp | ⟨x, I, v, rfl⟩)
    · exact (hP W φ ψ hφ hψ).1 hW p hp
    obtain ⟨χ, hχ, hχ0, -⟩ := hΦ x ⟨W, hW⟩ φ ψ hφ hψ
    rw [eval_det_eq_pluckerCoord (Φ := fun k u => Φ x (I k) (s u))
      (χ := fun k => (χ (I k)).comp s) fun k u => hχ _ _]
    by_contra hne
    have := finite_quotient_comap s (π ⟨W, hW⟩)
    have := le_finrank_of_pluckerCoord_ne_zero (N := (π ⟨W, hW⟩).toSubmodule.comap s)
      (fun k u hu => hχ0 (I k) _ hu) hne
    omega
  · have hW : W ∈ S := (hP W φ ψ hφ hψ).2 fun p hp => H p (Or.inl hp)
    refine ⟨hW, not_lt.1 fun hd => ?_⟩
    obtain ⟨I, v, hv⟩ := exists_pluckerCoord_ne_zero_of_le_finrank
      (N := (π ⟨W, hW⟩).toSubmodule.comap s) (f := fun i => (χ₀ ⟨W, hW⟩ i).comp s)
      (fun u hu => (hχ₀ ⟨W, hW⟩).mem_iff.2 hu) hd
    obtain ⟨χ, hχ, hχ0, hχx⟩ := hΦ ⟨W, hW⟩ ⟨W, hW⟩ φ ψ hφ hψ
    obtain ⟨k, hk, hk'⟩ := exists_pluckerCoord_eq_mul (φ := fun k => (χ₀ ⟨W, hW⟩ (I k)).comp s)
      (χ := fun k => (χ (I k)).comp s) fun k => by
        obtain ⟨l, hl, hl'⟩ := hχx rfl (I k)
        exact ⟨l, hl, congrArg (fun f : Dual K V' => f.comp s) hl'⟩
    have := H _ (Or.inr ⟨⟨W, hW⟩, I, v, rfl⟩)
    rw [eval_det_eq_pluckerCoord (Φ := fun k u => Φ ⟨W, hW⟩ (I k) (s u))
      (χ := fun k => (χ (I k)).comp s) fun k u => hχ _ _, hk'] at this
    exact mul_ne_zero hk hv this

end Comap

section Product

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {U : ι → Type*}
  [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)] {V' : Type*} [AddCommGroup V'] [Module K V']
  (E : V' ≃ₗ[K] ∀ i, U i) {c : ι → ℕ}

/-- The members of the families of sizes `c i` in one sequence. -/
noncomputable def finSumEquivSigma (c : ι → ℕ) : Fin (∑ i, c i) ≃ Σ i, Fin (c i) :=
  (Fintype.equivFinOfCardEq (by simp)).symm

/-- The codimension of a product of subspaces is the sum of the codimensions. -/
theorem finrank_quotient_pi (N : ∀ i, Submodule K (U i)) [∀ i, Module.Finite K (U i ⧸ N i)] :
    Module.rank K (V' ⧸ (Submodule.pi univ N).comap E.toLinearMap) =
      (∑ i, finrank K (U i ⧸ N i) : ℕ) := by
  have e : (V' ⧸ (Submodule.pi univ N).comap E.toLinearMap) ≃ₗ[K] ∀ i, U i ⧸ N i :=
    (Submodule.Quotient.equiv _ _ E (Submodule.map_comap_eq_of_surjective E.surjective _)).trans
      (Submodule.quotientPi N)
  have := Module.Finite.equiv e.symm
  rw [← finrank_eq_rank, e.finrank_eq, finrank_pi_fintype]

/-- The product of subspaces is a point of a Grassmannian. -/
theorem exists_productPoint (W : ∀ i, Grassmannian K (U i) (c i)) :
    ∃ P : Grassmannian K V' (∑ i, c i),
      P.toSubmodule = (Submodule.pi univ fun i => (W i).toSubmodule).comap E.toLinearMap := by
  refine exists_toSubmodule_eq _ ((finrank_quotient_pi E _).trans ?_)
  simp only [finrank_quotient]

/-- The product of subspaces of the factors of `V'`. -/
noncomputable def productPoint (W : ∀ i, Grassmannian K (U i) (c i)) :
    Grassmannian K V' (∑ i, c i) :=
  (exists_productPoint E W).choose

/-- A vector belongs to the product of subspaces if each of its components belongs to the factor. -/
theorem mem_productPoint {W : ∀ i, Grassmannian K (U i) (c i)} {x : V'} :
    x ∈ (productPoint E W).toSubmodule ↔ ∀ i, E x i ∈ (W i).toSubmodule := by
  rw [productPoint, (exists_productPoint E W).choose_spec]
  simp

/-- The inclusion of a factor. -/
noncomputable def factorInclusion (i : ι) : U i →ₗ[K] V' :=
  E.symm.toLinearMap ∘ₗ LinearMap.single K U i

/-- The inverse image of the product under the inclusion of a factor is the subspace of this factor.
-/
theorem comap_factorInclusion_productPoint (W : ∀ i, Grassmannian K (U i) (c i)) (i : ι) :
    (productPoint E W).toSubmodule.comap (factorInclusion E i) = (W i).toSubmodule := by
  ext u
  rw [Submodule.mem_comap, mem_productPoint]
  simp only [factorInclusion, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, LinearMap.coe_single]
  refine ⟨fun h => by simpa using h i, fun h j => ?_⟩
  by_cases hj : j = i
  · subst hj
    simpa using h
  · rw [Pi.single_eq_of_ne hj]
    exact zero_mem _

/-- A family of subspaces is determined by its product. -/
theorem productPoint_injective : Function.Injective (productPoint E (c := c)) := fun W W' h =>
  funext fun i => Grassmannian.ext (by
    rw [← comap_factorInclusion_productPoint E W, h, comap_factorInclusion_productPoint])

/-- Points of a Grassmannian that contain each other are equal. -/
theorem eq_of_toSubmodule_le {d : ℕ} {W W' : Grassmannian K V' d}
    (h : W.toSubmodule ≤ W'.toSubmodule) : W = W' := by
  obtain ⟨φ, hφ⟩ := exists_isCoframe W'
  obtain ⟨v, hv⟩ := hφ.exists_pluckerCoord_ne_zero
  have h' := isCoframe_of_pluckerCoord_ne_zero (fun i x hx => hφ.mem_iff.1 (h hx) i) hv
  exact Grassmannian.ext (h'.symm.trans hφ)

/-- A subspace whose inverse images in the factors have small codimension is their product. -/
theorem exists_productPoint_eq {P : Grassmannian K V' (∑ i, c i)}
    (hP : ∀ i, finrank K (U i ⧸ P.toSubmodule.comap (factorInclusion E i)) ≤ c i) :
    ∃ W : ∀ i, Grassmannian K (U i) (c i), productPoint E W = P := by
  have hfin := fun i => finite_quotient_comap (factorInclusion E i) P
  let N := fun i => P.toSubmodule.comap (factorInclusion E i)
  have hle : (Submodule.pi univ N).comap E.toLinearMap ≤ P.toSubmodule := fun x hx => by
    have hsum : x = ∑ i, factorInclusion E i (E x i) := by
      refine E.injective ?_
      rw [map_sum, ← Finset.univ_sum_single (E x)]
      exact Finset.sum_congr rfl fun i _ => by simp [factorInclusion]
    rw [hsum]
    exact sum_mem fun i _ => hx i (mem_univ i)
  have hrank := finrank_quotient_pi E N
  have : Module.Finite K (V' ⧸ (Submodule.pi univ N).comap E.toLinearMap) :=
    rank_lt_aleph0_iff.1 (hrank ▸ Cardinal.natCast_lt_aleph0)
  have hsum : ∑ i, c i ≤ ∑ i, finrank K (U i ⧸ N i) := by
    rw [← finrank_eq_of_rank_eq hrank]
    refine (finrank_quotient P).symm.le.trans ?_
    exact LinearMap.finrank_le_finrank_of_surjective (Submodule.factor_surjective hle)
  have heq := (Finset.sum_eq_sum_iff_of_le fun i _ => hP i).1
    (le_antisymm (Finset.sum_le_sum fun i _ => hP i) hsum)
  choose W hW using fun i => exists_toSubmodule_eq (l := c i) (N i)
    ((finrank_eq_rank K _).symm.trans (congrArg Nat.cast (heq i (Finset.mem_univ i))))
  refine ⟨W, eq_of_toSubmodule_le fun x hx => hle fun i _ => ?_⟩
  exact (hW i).le ((mem_productPoint E).1 hx i)

/-- A member of a family of forms on a factor, as a form on the product. -/
noncomputable def productForm (χ : ∀ i, Fin (c i) → Dual K (U i)) (p : Σ i, Fin (c i)) :
    Dual K V' :=
  (χ p.1 p.2).comp (LinearMap.proj p.1 ∘ₗ E.toLinearMap)

/-- The members of the coframes of the factors, in one sequence. -/
noncomputable def productCoframe (χ : ∀ i, Fin (c i) → Dual K (U i)) (m : Fin (∑ i, c i)) :
    Dual K V' :=
  productForm E χ (finSumEquivSigma c m)

/-- The coframes of the factors together are a coframe of the product. -/
theorem isCoframe_productCoframe {W : ∀ i, Grassmannian K (U i) (c i)}
    {χ : ∀ i, Fin (c i) → Dual K (U i)} (h : ∀ i, (W i).IsCoframe (χ i)) :
    (productPoint E W).IsCoframe (productCoframe E χ) := by
  ext x
  rw [mem_productPoint, Submodule.mem_iInf]
  simp only [LinearMap.mem_ker, (h _).mem_iff]
  refine ⟨fun hx i k => ?_, fun hx m => hx _ _⟩
  obtain ⟨m, hm⟩ := (finSumEquivSigma c).surjective ⟨i, k⟩
  have h := hx m
  rwa [productCoframe, hm] at h

variable {V : Type*} [AddCommGroup V] [Module K V] {a b : ℕ}
  {S : Set (Grassmannian K V a × Grassmannian K V b)}

/-- A map to a product is regular when its components are. -/
theorem isRegularMap_productPoint {π : ∀ i, S → Grassmannian K (U i) (c i)}
    (hπ : ∀ i, IsRegularMap (π i)) : IsRegularMap fun y => productPoint E fun i => π i y := by
  intro x
  choose χ₀ Φ hχ₀ hΦ using fun i => hπ i x
  refine ⟨productCoframe E χ₀, fun m v => Φ _ (finSumEquivSigma c m).2 (E v _),
    isCoframe_productCoframe E hχ₀, fun y φ ψ hφ hψ => ?_⟩
  choose χ hχ hχ0 hχx using fun i => hΦ i y φ ψ hφ hψ
  refine ⟨productCoframe E χ, fun m v => hχ _ _ _,
    fun m v hv => hχ0 _ _ _ ((mem_productPoint E).1 hv _), fun hyx m => ?_⟩
  obtain ⟨k, hk, h⟩ := hχx _ hyx (finSumEquivSigma c m).2
  exact ⟨k, hk, congrArg (fun f => LinearMap.comp f _) h⟩

end Product

section ProductSet

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι] {U : ι → Type*}
  [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)] {V' : Type*} [AddCommGroup V'] [Module K V']
  (E : V' ≃ₗ[K] ∀ i, U i) {a b : ι → ℕ}
  (X : ∀ i, Set (Grassmannian K (U i) (a i) × Grassmannian K (U i) (b i)))

/-- The pair of the products of the first and of the second components. -/
noncomputable def productPair (x : ∀ i, X i) :
    Grassmannian K V' (∑ i, a i) × Grassmannian K V' (∑ i, b i) :=
  (productPoint E fun i => (x i).1.1, productPoint E fun i => (x i).1.2)

/-- A family of pairs of subspaces is determined by its pair of products. -/
theorem productPair_injective : Function.Injective (productPair E X) := fun _ _ h =>
  funext fun i => Subtype.ext <| Prod.ext
    (congrFun (productPoint_injective E (congrArg Prod.fst h)) i)
    (congrFun (productPoint_injective E (congrArg Prod.snd h)) i)

/-- The components of a point of the product. -/
noncomputable def factor (y : range (productPair E X)) : ∀ i, X i :=
  y.2.choose

/-- The components of a point of the product have this point as their pair of products. -/
theorem productPair_factor (y : range (productPair E X)) : productPair E X (factor E X y) = y.1 :=
  y.2.choose_spec

/-- The components of a pair of products are the given family. -/
theorem factor_productPair (x : ∀ i, X i) : factor E X ⟨productPair E X x, x, rfl⟩ = x :=
  productPair_injective E X (productPair_factor E X _)

/-- The projections of a product are regular. -/
theorem isRegularPairMap_factor (i : ι) :
    IsRegularPairMap (range (productPair E X)) (X i) fun y => factor E X y i :=
  isRegularPairMap_iff.2
    ⟨isRegularMap_fst.comap (factorInclusion E i) fun y => by
      rw [← productPair_factor E X y]
      exact (comap_factorInclusion_productPoint E (fun i => (factor E X y i).1.1) i).symm,
    isRegularMap_snd.comap (factorInclusion E i) fun y => by
      rw [← productPair_factor E X y]
      exact (comap_factorInclusion_productPoint E (fun i => (factor E X y i).1.2) i).symm⟩

/-- The product of closed sets is closed. -/
theorem isZariskiClosedPair_range_productPair (hX : ∀ i, IsZariskiClosedPair (X i)) :
    IsZariskiClosedPair (range (productPair E X)) := by
  -- the pairs of products of subspaces of the right codimensions
  have hR : IsZariskiClosedPair (range (productPair E fun i =>
      (univ : Set (Grassmannian K (U i) (a i) × Grassmannian K (U i) (b i))))) := by
    have h := isZariskiClosedPair_inter (a := ∑ i, a i) (b := ∑ i, b i)
      (isZariskiClosedPair_iInter fun i => isRegularMap_fst.isZariskiClosedPair_finrank_le
        isZariskiClosedPair_univ (factorInclusion E i) (a i))
      (isZariskiClosedPair_iInter fun i => isRegularMap_snd.isZariskiClosedPair_finrank_le
        isZariskiClosedPair_univ (factorInclusion E i) (b i))
    convert h using 1
    ext W
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq, mem_univ, exists_true_left]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨fun i => by
        rw [productPair, comap_factorInclusion_productPoint, finrank_quotient], fun i => by
        rw [productPair, comap_factorInclusion_productPoint, finrank_quotient]⟩
    · rintro ⟨h₁, h₂⟩
      obtain ⟨W₁, hW₁⟩ := exists_productPoint_eq E h₁
      obtain ⟨W₂, hW₂⟩ := exists_productPoint_eq E h₂
      exact ⟨fun i => ⟨(W₁ i, W₂ i), mem_univ _⟩, Prod.ext hW₁ hW₂⟩
  have h := isZariskiClosedPair_inter hR (isZariskiClosedPair_iInter fun i =>
    isZariskiClosedPair_preimage (isRegularPairMap_factor E _ i) hR (hX i))
  convert h using 1
  ext W
  simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨⟨fun i => ⟨(x i).1, mem_univ _⟩, rfl⟩,
      fun i => ⟨⟨fun i => ⟨(x i).1, mem_univ _⟩, rfl⟩, ?_⟩⟩
    exact (congrArg (· ∈ X i) (congrArg Subtype.val (congrFun (factor_productPair E (fun _ => univ)
      fun i => ⟨(x i).1, mem_univ _⟩) i))).mpr (x i).2
  · rintro ⟨⟨x, rfl⟩, h⟩
    refine ⟨fun i => ⟨(x i).1, ?_⟩, rfl⟩
    obtain ⟨_, h⟩ := h i
    exact (congrArg (· ∈ X i) (congrArg Subtype.val (congrFun (factor_productPair E (fun _ => univ)
      x) i))).mp h

end ProductSet

end FurtherNotions.WeightFiltration
