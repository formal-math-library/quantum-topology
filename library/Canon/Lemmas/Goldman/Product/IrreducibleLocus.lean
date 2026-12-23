/-
The absolutely irreducible representations: an open set with a free and proper action.
-/
import Canon.Goldman.RepresentationSpace
import Canon.Lemmas.Goldman.Product.AbsolutelyIrreducible
import Canon.Lemmas.Goldman.Product.Infinitesimal
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Maps.Proper.Basic

/-!
# The absolutely irreducible locus

The absolutely irreducible representations in `GL(n, K)` form an invariant open set on which the
centraliser is the centre and `GL(n, K)` modulo its centre acts freely and properly.  For the
properness a conjugating matrix is recovered, up to a scalar, as a continuous function of the two
representations: the automorphism it induces is fixed by finitely many values.

## Main results

* `Goldman.isOpen_absolutelyIrreducible`, `Goldman.IsAbsolutelyIrreducible.conj`.
* `Goldman.IsAbsolutelyIrreducible.mem_minimal`: the centraliser is the centre.
* `Goldman.actsFreelyProperlyModCenter_absolutelyIrreducible`: free and proper action.
-/

open Set Filter Topology
open scoped Matrix.Norms.Operator Manifold

noncomputable section

namespace Matrix

/-- Summing `E i p * A * E q i` over `i` gives the entry `A p q` times the identity. -/
theorem sum_single_mul_mul_single {R : Type*} [CommSemiring R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι R) (p q : ι) :
    ∑ i, single i p 1 * A * single q i 1 = A p q • (1 : Matrix ι ι R) := by
  simp only [single_mul_mul_single, one_mul, mul_one]
  rw [smul_one_eq_diagonal]
  exact sum_single_eq_diagonal fun _ => A p q

end Matrix

namespace Goldman

variable {K : Type} [RCLike K] {n : ℕ} {π : Type} [Group π]

/-- The linear map that carries a basis of matrices to the values of a representation. -/
def valueMap {ι : Type*} [Finite ι] (b : Module.Basis ι K (Matrix (Fin n) (Fin n) K)) (γ : ι → π)
    (φ : π →* (Matrix (Fin n) (Fin n) K)ˣ) :
    Matrix (Fin n) (Fin n) K →L[K] Matrix (Fin n) (Fin n) K :=
  LinearMap.toContinuousLinearMap (b.constr K fun k => (φ (γ k) : Matrix (Fin n) (Fin n) K))

/-- The value map sends basis vectors to values. -/
@[simp] theorem valueMap_basis {ι : Type*} [Finite ι]
    (b : Module.Basis ι K (Matrix (Fin n) (Fin n) K)) (γ : ι → π)
    (φ : π →* (Matrix (Fin n) (Fin n) K)ˣ) (k : ι) :
    valueMap b γ φ (b k) = (φ (γ k) : Matrix (Fin n) (Fin n) K) := by
  simp [valueMap]

/-- The value of a representation depends continuously on it. -/
theorem continuous_coe_apply (δ : π) :
    letI := homTopology π (Matrix (Fin n) (Fin n) K)ˣ
    Continuous fun φ : π →* (Matrix (Fin n) (Fin n) K)ˣ => (φ δ : Matrix (Fin n) (Fin n) K) := by
  let _ := homTopology π (Matrix (Fin n) (Fin n) K)ˣ
  exact Units.continuous_val.comp ((continuous_apply δ).comp continuous_induced_dom)

/-- The value map depends continuously on the representation. -/
theorem continuous_valueMap {ι : Type*} [Finite ι]
    (b : Module.Basis ι K (Matrix (Fin n) (Fin n) K)) (γ : ι → π) :
    letI := homTopology π (Matrix (Fin n) (Fin n) K)ˣ
    Continuous (valueMap b γ) := by
  let _ := homTopology π (Matrix (Fin n) (Fin n) K)ˣ
  have : Fintype ι := Fintype.ofFinite ι
  let L : (ι → Matrix (Fin n) (Fin n) K) →ₗ[K]
      (Matrix (Fin n) (Fin n) K →L[K] Matrix (Fin n) (Fin n) K) :=
    LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
      (b.constr K (M' := Matrix (Fin n) (Fin n) K)).toLinearMap
  exact L.continuous_of_finiteDimensional.comp
    (continuous_pi fun k => continuous_coe_apply (γ k))

namespace IsAbsolutelyIrreducible

variable {φ : π →* (Matrix (Fin n) (Fin n) K)ˣ}

/-- Finitely many values form a basis of the matrices. -/
theorem exists_valueBasis (hφ : IsAbsolutelyIrreducible φ) :
    ∃ (m : ℕ) (b : Module.Basis (Fin m) K (Matrix (Fin n) (Fin n) K)) (γ : Fin m → π),
      valueMap b γ φ = 1 := by
  let b₀ := Module.Basis.ofSpan hφ.span_eq_top.ge
  have : Fintype _ := Module.Basis.fintypeIndexOfRankLtAleph0 b₀
    (Module.rank_lt_aleph0 K (Matrix (Fin n) (Fin n) K))
  let b := b₀.reindex (Fintype.equivFin _)
  have h : ∀ k, b k ∈ range fun γ => (φ γ : Matrix (Fin n) (Fin n) K) := fun k => by
    rw [Module.Basis.reindex_apply]
    exact Module.Basis.ofSpan_subset hφ.span_eq_top.ge ⟨_, rfl⟩
  choose γ hγ using h
  refine ⟨_, b, γ, ?_⟩
  ext1 A
  show b.constr K (fun k => (φ (γ k) : Matrix (Fin n) (Fin n) K)) A = A
  rw [show (fun k => (φ (γ k) : Matrix (Fin n) (Fin n) K)) = ⇑b from funext hγ]
  exact LinearMap.congr_fun (b.constr_self K LinearMap.id) A

/-- A conjugate of an absolutely irreducible representation is absolutely irreducible. -/
theorem conj (hφ : IsAbsolutelyIrreducible φ) (g : (Matrix (Fin n) (Fin n) K)ˣ) :
    IsAbsolutelyIrreducible ((MulAut.conj g).toMonoidHom.comp φ) := by
  obtain ⟨hn, hspan⟩ := (isAbsolutelyIrreducible_iff_span φ).1 hφ
  refine (isAbsolutelyIrreducible_iff_span _).2 ⟨hn, ?_⟩
  let c : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    LinearMap.mulLeftRight K (g.1, (g⁻¹).1)
  have hc : LinearMap.range c = ⊤ := LinearMap.range_eq_top.2 fun A =>
    ⟨(g⁻¹).1 * A * g.1, by simp [c, LinearMap.mulLeftRight_apply, mul_assoc]⟩
  rw [← hc, LinearMap.range_eq_map, ← hspan, Submodule.map_span, ← Set.range_comp]
  refine congrArg _ (congrArg _ (funext fun γ => ?_))
  simp [c, LinearMap.mulLeftRight_apply]

/-- Matrices commuting with the values are central. -/
theorem commute_of_commute_values (hφ : IsAbsolutelyIrreducible φ)
    {X : Matrix (Fin n) (Fin n) K}
    (hX : ∀ γ, (φ γ : Matrix (Fin n) (Fin n) K) * X = X * (φ γ : Matrix (Fin n) (Fin n) K))
    (A : Matrix (Fin n) (Fin n) K) : A * X = X * A :=
  LinearMap.congr_fun (LinearMap.ext_on_range hφ.span_eq_top (f := LinearMap.mulRight K X)
    (g := LinearMap.mulLeft K X) fun γ => hX γ) A

/-- An intertwiner out of an absolutely irreducible representation is zero or invertible. -/
theorem isUnit_of_intertwines (hφ : IsAbsolutelyIrreducible φ) {X : Matrix (Fin n) (Fin n) K}
    {ψ : π → Matrix (Fin n) (Fin n) K}
    (hX : ∀ γ, X * (φ γ : Matrix (Fin n) (Fin n) K) = ψ γ * X) (h0 : X ≠ 0) : IsUnit X := by
  refine Matrix.mulVec_injective_iff_isUnit.1 ?_
  refine (injective_iff_map_eq_zero (Matrix.mulVecLin X)).2 fun v hv => ?_
  by_contra hv0
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv0
  let L : Matrix (Fin n) (Fin n) K →ₗ[K] (Fin n → K) :=
    { toFun := fun A => (X * A).mulVec v
      map_add' := fun A B => by rw [mul_add, Matrix.add_mulVec]
      map_smul' := fun a A => by rw [Matrix.mul_smul, Matrix.smul_mulVec, RingHom.id_apply] }
  have hL : L = 0 := LinearMap.ext_on_range hφ.span_eq_top fun γ => by
    show (X * _).mulVec v = 0
    rw [hX, ← Matrix.mulVec_mulVec, show X.mulVec v = 0 from hv, Matrix.mulVec_zero]
  refine h0 (Matrix.ext fun r i => ?_)
  have h := congrFun (LinearMap.congr_fun hL (Matrix.single i j 1)) r
  simpa [L, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Matrix.single, ite_and,
    show v j ≠ 0 from hj] using h

-- `Units.instChartedSpace` for matrices needs this option.
set_option backward.isDefEq.respectTransparency false in
/-- The infinitesimal centraliser is the centre. -/
theorem mem_minimal (hφ : IsAbsolutelyIrreducible φ) :
    φ ∈ minimalInfinitesimalCentralizer 𝓘(K, Matrix (Fin n) (Fin n) K)
      (Matrix (Fin n) (Fin n) K)ˣ π := by
  refine mem_minimal_of_finrank_centralizer φ ?_
  have h : Subalgebra.centralizer K (range fun γ => (φ γ : Matrix (Fin n) (Fin n) K)) =
      Subalgebra.center K (Matrix (Fin n) (Fin n) K) := SetLike.ext fun X => by
    rw [Subalgebra.mem_centralizer_iff, Subalgebra.mem_center_iff]
    exact ⟨fun h A => hφ.commute_of_commute_values (fun γ => h _ ⟨γ, rfl⟩) A,
      fun h A _ => h A⟩
  rw [h]

/-- Only central elements fix an absolutely irreducible representation. -/
theorem mem_center_of_conj_eq (hφ : IsAbsolutelyIrreducible φ)
    (g : (Matrix (Fin n) (Fin n) K)ˣ) (h : (MulAut.conj g).toMonoidHom.comp φ = φ) :
    g ∈ Subgroup.center (Matrix (Fin n) (Fin n) K)ˣ := by
  refine Subgroup.mem_center_iff.2 fun A => Units.ext ?_
  refine hφ.commute_of_commute_values (X := g.1) (fun γ => ?_) A.1
  have h1 : g * φ γ * g⁻¹ = φ γ := DFunLike.congr_fun h γ
  rw [mul_inv_eq_iff_eq_mul] at h1
  exact (congrArg Units.val h1).symm

end IsAbsolutelyIrreducible

-- The product of endomorphisms of the matrices is continuous only with this option.
set_option backward.isDefEq.respectTransparency false in
/-- The absolutely irreducible representations form an open set. -/
theorem isOpen_absolutelyIrreducible :
    IsOpen[homTopology π (Matrix (Fin n) (Fin n) K)ˣ]
      {φ : π →* (Matrix (Fin n) (Fin n) K)ˣ | IsAbsolutelyIrreducible φ} := by
  let _ := homTopology π (Matrix (Fin n) (Fin n) K)ˣ
  refine isOpen_iff_mem_nhds.2 fun φ hφ => ?_
  obtain ⟨m, b, γ, hb⟩ := hφ.exists_valueBasis
  have hev : ∀ᶠ ψ in 𝓝 φ, IsUnit (valueMap b γ ψ) :=
    (continuous_valueMap b γ).continuousAt.preimage_mem_nhds
      (Units.isOpen.mem_nhds (x := valueMap b γ φ) (by rw [hb]; exact isUnit_one))
  refine Filter.mem_of_superset hev fun ψ hψ => (isAbsolutelyIrreducible_iff_span ψ).2
    ⟨((isAbsolutelyIrreducible_iff_span φ).1 hφ).1, eq_top_iff.2 fun A _ => ?_⟩
  have hA : valueMap b γ ψ (Ring.inverse (valueMap b γ ψ) A) = A :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ hψ) A
  rw [← hA, show valueMap b γ ψ _ = _ from b.constr_apply_fintype K _ _]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ k, rfl⟩)

-- The product of endomorphisms of the matrices is continuous only with this option.
set_option backward.isDefEq.respectTransparency false in
/-- The action is free and proper modulo the centre. -/
theorem actsFreelyProperlyModCenter_absolutelyIrreducible :
    ActsFreelyProperlyModCenter
      {φ : π →* (Matrix (Fin n) (Fin n) K)ˣ | IsAbsolutelyIrreducible φ} := by
  set U := {φ : π →* (Matrix (Fin n) (Fin n) K)ˣ | IsAbsolutelyIrreducible φ}
  have hmem : ∀ (q : (Matrix (Fin n) (Fin n) K)ˣ ⧸ Subgroup.center _), ∀ φ ∈ U,
      conjModCenter q φ ∈ U := by
    intro q
    induction q using Quotient.inductionOn' with
    | h g => exact fun φ hφ => hφ.conj g
  refine ⟨hmem, fun g φ hφ h => hφ.mem_center_of_conj_eq g h, ?_⟩
  let _ := homTopology π (Matrix (Fin n) (Fin n) K)ˣ
  set F := fun x : ((Matrix (Fin n) (Fin n) K)ˣ ⧸ Subgroup.center _) × U =>
    ((⟨conjModCenter x.1 x.2.1, hmem x.1 x.2.1 x.2.2⟩, x.2) : U × U)
  have hcont : Continuous F := by
    rw [← (QuotientGroup.isOpenQuotientMap_mk.prodMap
      (IsOpenQuotientMap.id (X := U))).continuous_comp_iff]
    refine Continuous.prodMk (Continuous.subtype_mk (continuous_induced_rng.2
      (continuous_pi fun δ => ?_)) _) continuous_snd
    have hev : Continuous fun φ : U => φ.1 δ :=
      (continuous_apply δ).comp (continuous_induced_dom.comp continuous_subtype_val)
    exact (continuous_fst.mul (hev.comp continuous_snd)).mul continuous_fst.inv
  have hinj : Function.Injective F := by
    rintro ⟨q, φ⟩ ⟨q', φ'⟩ h
    obtain ⟨h1, rfl⟩ : (⟨conjModCenter q φ.1, _⟩ : U) = ⟨conjModCenter q' φ'.1, _⟩ ∧ φ = φ' :=
      Prod.mk.injEq _ _ _ _ ▸ h
    refine Prod.ext ?_ rfl
    induction q using Quotient.inductionOn' with
    | h g =>
    induction q' using Quotient.inductionOn' with
    | h g' =>
    refine QuotientGroup.eq.2 (φ.2.mem_center_of_conj_eq _ (MonoidHom.ext fun δ => ?_))
    have h2 : g * φ.1 δ * g⁻¹ = g' * φ.1 δ * g'⁻¹ :=
      DFunLike.congr_fun (congrArg Subtype.val h1) δ
    show g⁻¹ * g' * φ.1 δ * (g⁻¹ * g')⁻¹ = φ.1 δ
    calc g⁻¹ * g' * φ.1 δ * (g⁻¹ * g')⁻¹ = g⁻¹ * (g' * φ.1 δ * g'⁻¹) * g := by group
      _ = φ.1 δ := by rw [← h2]; group
  refine (IsClosedEmbedding.of_continuous_injective_isClosedMap hcont hinj fun C hC => ?_
    ).isProperMap
  refine closure_subset_iff_isClosed.1 fun y hy => ?_
  -- the conjugating matrix near `y`
  obtain ⟨m, b, γ, hb⟩ := y.2.2.exists_valueBasis
  let α : U × U → (Matrix (Fin n) (Fin n) K →L[K] Matrix (Fin n) (Fin n) K) := fun z =>
    valueMap b γ z.1.1 * Ring.inverse (valueMap b γ z.2.1)
  let X : Fin n → Fin n → U × U → Matrix (Fin n) (Fin n) K := fun p q z =>
    ∑ i, α z (Matrix.single i p 1) * Matrix.single q i 1
  have hT2 : ContinuousAt (fun z : U × U => valueMap b γ z.2.1) y :=
    ((continuous_valueMap b γ).comp (continuous_subtype_val.comp continuous_snd)).continuousAt
  have hα : ContinuousAt α y :=
    ((continuous_valueMap b γ).comp (continuous_subtype_val.comp continuous_fst)).continuousAt.mul
      (ContinuousAt.comp (g := Ring.inverse) (hb ▸ NormedRing.inverse_continuousAt 1) hT2)
  have hXc : ∀ p q, ContinuousAt (X p q) y := fun p q =>
    tendsto_finsetSum _ fun i _ => ((hα.clm_apply continuousAt_const).mul continuousAt_const)
  have hev : ∀ᶠ z in 𝓝 y, IsUnit (valueMap b γ z.2.1) :=
    hT2.preimage_mem_nhds (Units.isOpen.mem_nhds (hb ▸ isUnit_one))
  have hgraph : ∀ z : U × U, IsUnit (valueMap b γ z.2.1) →
      ∀ g : (Matrix (Fin n) (Fin n) K)ˣ, (∀ δ, z.1.1 δ = g * z.2.1 δ * g⁻¹) →
        ∀ p q, X p q z = (g⁻¹).1 p q • g.1 := by
    intro z hz g hg p q
    have hαg : ∀ A, α z A = g.1 * A * (g⁻¹).1 := fun A => by
      have hlin : valueMap b γ z.1.1 =
          (ContinuousLinearMap.mulLeftRight K _ g.1 (g⁻¹).1).comp (valueMap b γ z.2.1) :=
        ContinuousLinearMap.coe_injective (b.ext fun k => by simp [hg])
      show valueMap b γ z.1.1 _ = _
      rw [hlin, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mulLeftRight_apply]
      exact congrArg (fun B => g.1 * B * (g⁻¹).1)
        (DFunLike.congr_fun (Ring.mul_inverse_cancel _ hz) A)
    simp only [X, hαg, mul_assoc, ← Finset.mul_sum]
    simp only [← mul_assoc, Matrix.sum_single_mul_mul_single, Matrix.mul_smul, mul_one]
  -- in the limit every such matrix intertwines and one of them is not zero
  have hint : ∀ p q δ, X p q y * (y.2.1 δ).1 = (y.1.1 δ).1 * X p q y := by
    intro p q δ
    have hne : (𝓝[F '' C] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hy
    have hδ : ∀ f : U × U → U, Continuous f →
        ContinuousAt (fun z => ((f z).1 δ : Matrix (Fin n) (Fin n) K)) y := fun f hf =>
      ((continuous_coe_apply δ).comp (continuous_subtype_val.comp hf)).continuousAt
    refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[F '' C] y)
      (((hXc p q).mul (hδ _ continuous_snd)).mono_left nhdsWithin_le_nhds)
      (((hδ _ continuous_fst).mul (hXc p q)).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hzC
    obtain ⟨⟨Q, φ⟩, -, rfl⟩ := hzC
    induction Q using Quotient.inductionOn' with
    | h g =>
    show X p q _ * (φ.1 δ).1 = (g * φ.1 δ * g⁻¹).1 * X p q _
    rw [hgraph _ hz g (fun _ => rfl) p q]
    simp [mul_assoc]
  have hn : 0 < n := ((isAbsolutelyIrreducible_iff_span _).1 y.2.2).1
  obtain ⟨p, q, hpq⟩ : ∃ p q, X p q y ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : α y = 0 := by
      refine ContinuousLinearMap.coe_injective (Matrix.stdBasis K (Fin n) (Fin n) |>.ext ?_)
      rintro ⟨i, p⟩
      rw [Matrix.stdBasis_eq_single]
      refine Matrix.ext fun r q => ?_
      have h := congrFun (congrFun (hall p q) r) i
      simp only [X, Matrix.sum_apply, Matrix.zero_apply] at h
      rw [Finset.sum_eq_single i (fun j _ hji => by
          rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hji.symm]) (by simp),
        Matrix.mul_single_apply_same, mul_one] at h
      exact h
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨k⟩ := b.index_nonempty
    have h1 : valueMap b γ y.1.1 = 0 := by
      have : α y = valueMap b γ y.1.1 := by simp [α, hb]
      rw [← this, hzero]
    have h2 : (y.1.1 (γ k) : Matrix (Fin n) (Fin n) K) = 0 := by
      rw [← valueMap_basis b γ, h1, zero_apply]
    exact (y.1.1 (γ k)).ne_zero h2
  have hu : IsUnit (X p q y) := y.2.2.isUnit_of_intertwines (hint p q) hpq
  classical
  let Φ : U × U → ((Matrix (Fin n) (Fin n) K)ˣ ⧸ Subgroup.center _) × U := fun z =>
    (QuotientGroup.mk (if h : IsUnit (X p q z) then h.unit else 1), z.2)
  have hunit : ∀ᶠ z in 𝓝 y, IsUnit (X p q z) :=
    (hXc p q).preimage_mem_nhds (Units.isOpen.mem_nhds hu)
  have hΦ : ContinuousAt Φ y := by
    refine (QuotientGroup.continuous_mk.continuousAt.comp ?_).prodMk continuous_snd.continuousAt
    rw [Units.isOpenEmbedding_val.toIsInducing.continuousAt_iff]
    refine (hXc p q).congr (hunit.mono fun z hz => ?_)
    simp [hz]
  have hCy : Φ y ∈ C := by
    rw [← hC.closure_eq]
    have : (𝓝[F '' C] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hy
    refine mem_closure_of_tendsto (b := 𝓝[F '' C] y) (hΦ.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [hev.filter_mono nhdsWithin_le_nhds, hunit.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with z hz hzu hzC
    obtain ⟨⟨Q, φ⟩, hxC, rfl⟩ := hzC
    induction Q using Quotient.inductionOn' with
    | h g =>
    convert hxC using 1
    refine Prod.ext ?_ rfl
    show QuotientGroup.mk (dite _ _ _) = QuotientGroup.mk g
    rw [dif_pos hzu]
    refine (QuotientGroup.eq.2 (Subgroup.mem_center_iff.2 fun A => Units.ext ?_)).symm
    simp [IsUnit.unit_spec, hgraph _ hz g (fun _ => rfl) p q]
  refine ⟨Φ y, hCy, Prod.ext (Subtype.ext (MonoidHom.ext fun δ => ?_)) rfl⟩
  show (if h : IsUnit (X p q y) then h.unit else 1) * y.2.1 δ * _ = y.1.1 δ
  rw [dif_pos hu, mul_inv_eq_iff_eq_mul]
  exact Units.ext (by simpa using hint p q δ)

end Goldman
