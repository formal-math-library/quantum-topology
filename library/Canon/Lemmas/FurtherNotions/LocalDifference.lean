/-
States of a lattice system that differ in a finite volume only.
-/
import Canon.Lemmas.Quantum.Lattice.SplitEquivalence
import Canon.Lemmas.Quantum.Lattice.SplitStructure
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# States that differ in a finite volume

Let two states of a lattice system take the same values on all local operators that avoid a finite
volume. Then the representation of the one is part of a multiple of that of the other. If the other
is pure, the first is a finite sum of its transforms by operators of the volume, and a single one
if both are pure. So an excitation that no local operator away from its region can see is made by
operators of the region: it carries no charge.

## Main results

* `FurtherNotions.LocalDifference.exists_intertwiners`: the representations.
* `FurtherNotions.LocalDifference.exists_apply_eq_sum`: a pure state and any other.
* `FurtherNotions.LocalDifference.exists_apply_eq`: two pure states.
-/

open Quantum.Lattice
open scoped CStarAlgebra ComplexOrder InnerProductSpace

namespace FurtherNotions.LocalDifference

section Representation

variable {B : Type*} [Ring B] [Algebra ℂ B] [StarRing B]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {π : B →⋆ₐ[ℂ] (H →L[ℂ] H)} {ρ : B →⋆ₐ[ℂ] (K →L[ℂ] K)}

/-- The adjoint of an operator that intertwines two representations intertwines them backwards. -/
theorem adjoint_apply_apply {T : H →L[ℂ] K} (hT : ∀ b x, T (π b x) = ρ b (T x)) (b : B) (y : K) :
    T.adjoint (ρ b y) = π b (T.adjoint y) :=
  ext_inner_left ℂ fun x => by
    rw [ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.adjoint_inner_left (π b),
      ← ContinuousLinearMap.adjoint_inner_left (ρ b), ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint, ← map_star,
      ← map_star, hT]

/-- A vector whose orbit is bounded by those of finitely many vectors of another representation is
a sum of images of these under intertwining operators. -/
theorem exists_intertwiners_of_norm_le {J : Type*} [Fintype J] (ξ : J → H) (Θ : K)
    (h : ∃ C : ℝ, ∀ b, ‖ρ b Θ‖ ≤ C * ‖WithLp.toLp 2 fun j => π b (ξ j)‖) :
    ∃ T : J → H →L[ℂ] K, (∀ j b x, T j (π b x) = ρ b (T j x)) ∧ ∑ j, T j (ξ j) = Θ := by
  classical
  let f : B →ₗ[ℂ] PiLp 2 fun _ : J => H :=
    { toFun := fun b => WithLp.toLp 2 fun j => π b (ξ j)
      map_add' := fun a b => by ext j; simp
      map_smul' := fun c b => by ext j; simp }
  let g : B →ₗ[ℂ] K := (ContinuousLinearMap.apply ℂ K Θ).toLinearMap.comp ρ.toAlgHom.toLinearMap
  set S := (LinearMap.range f).topologicalClosure with hS
  have : CompleteSpace S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let f' : B →ₗ[ℂ] S := f.codRestrict S fun b => Submodule.le_topologicalClosure _ ⟨b, rfl⟩
  have hf' : DenseRange f' := by
    rw [DenseRange, Subtype.dense_iff]
    intro x hx
    refine closure_mono ?_ (hx : x ∈ closure (LinearMap.range f : Set (PiLp 2 fun _ : J => H)))
    rintro _ ⟨a, rfl⟩
    exact ⟨_, ⟨a, rfl⟩, rfl⟩
  let W := (g.extendOfNorm f').comp S.orthogonalProjectionOnto
  have hW : ∀ b, W (f b) = ρ b Θ := fun b => by
    show g.extendOfNorm f' (S.orthogonalProjectionOnto (f' b : PiLp 2 fun _ : J => H)) = _
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, LinearMap.extendOfNorm_eq hf' h]
    rfl
  have hW0 : ∀ x ∈ Sᗮ, W x = 0 := fun x hx => by
    show g.extendOfNorm f' (S.orthogonalProjectionOnto x) = 0
    rw [Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hx, map_zero]
  -- the diagonal action
  let δ : B → PiLp 2 (fun _ : J => H) → PiLp 2 fun _ : J => H := fun b x =>
    WithLp.toLp 2 fun j => π b (x j)
  have hδ : ∀ b, Continuous (δ b) := fun b => by fun_prop
  have hδf : ∀ b a, δ b (f a) = f (b * a) := fun b a => by ext j; simp [δ, f]
  have hδi : ∀ b x y, ⟪x, δ b y⟫_ℂ = ⟪δ (star b) x, y⟫_ℂ := fun b x y => by
    simp [δ, PiLp.inner_apply, map_star, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]
  have hδS : ∀ b, ∀ x ∈ S, δ b x ∈ S := fun b x hx =>
    map_mem_closure (hδ b) hx (by
      rintro _ ⟨a, rfl⟩
      exact ⟨b * a, (hδf b a).symm⟩)
  have hδW : ∀ b x, W (δ b x) = ρ b (W x) := by
    intro b x
    have h1 : ∀ y ∈ S, W (δ b y) = ρ b (W y) := fun y hy =>
      closure_minimal (s := (LinearMap.range f : Set (PiLp 2 fun _ : J => H)))
        (t := {y | W (δ b y) = ρ b (W y)})
        (by
          rintro _ ⟨a, rfl⟩
          show W (δ b (f a)) = ρ b (W (f a))
          rw [hδf, hW, hW, map_mul, mul_apply_eq_comp])
        (isClosed_eq (W.continuous.comp (hδ b)) ((ρ b).continuous.comp W.continuous)) hy
    have h2 : ∀ y ∈ Sᗮ, W (δ b y) = ρ b (W y) := fun y hy => by
      rw [hW0 y hy, map_zero]
      exact hW0 _ ((Submodule.mem_orthogonal _ _).2 fun s hs => by
        rw [hδi]
        exact (Submodule.mem_orthogonal _ _).1 hy _ (hδS _ s hs))
    have h3 : δ b x = δ b (S.starProjection x) + δ b (x - S.starProjection x) := by
      ext j
      simp [δ]
    rw [h3, map_add, h1 _ (Submodule.starProjection_apply_mem _ _),
      h2 _ (Submodule.sub_starProjection_mem_orthogonal _), ← map_add, ← map_add,
      add_sub_cancel]
  refine ⟨fun j => (W.comp
    (PiLp.continuousLinearEquiv 2 ℂ fun _ : J => H).symm.toContinuousLinearMap).comp
      (ContinuousLinearMap.single ℂ (fun _ : J => H) j), fun j b x => ?_, ?_⟩
  · show W (WithLp.toLp 2 (Pi.single j (π b x))) = ρ b (W (WithLp.toLp 2 (Pi.single j x)))
    rw [← hδW]
    congr 1
    ext i
    by_cases hi : i = j
    · subst hi
      simp [δ]
    · simp [δ, hi]
  · show ∑ j, W (WithLp.toLp 2 (Pi.single j (ξ j))) = Θ
    rw [← map_sum]
    have h1 : ∑ j, WithLp.toLp 2 (Pi.single j (ξ j)) = f 1 := by
      ext i
      simp [f]
    rw [h1, hW, map_one, one_apply_eq_self]

end Representation

section Irreducible

variable {B : Type*} [CStarAlgebra B]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {J : Type*} [Fintype J] {π : B →⋆ₐ[ℂ] (H →L[ℂ] H)} {ρ : B →⋆ₐ[ℂ] (K →L[ℂ] K)}

omit [Fintype J] in
/-- Operators that intertwine an irreducible representation with another one change all inner
products by the same factors. -/
theorem exists_inner_apply_apply (hπ : π.IsIrreducibleRep) {T : J → H →L[ℂ] K}
    (hT : ∀ j b x, T j (π b x) = ρ b (T j x)) :
    ∃ t : J → J → ℂ, ∀ i j x y, ⟪T i x, T j y⟫_ℂ = t i j * ⟪x, y⟫_ℂ := by
  choose t ht using fun i j => hπ.exists_eq_smul_one (y := (T i).adjoint ∘L T j) fun b =>
    ContinuousLinearMap.ext fun x => by
      show π b ((T i).adjoint (T j x)) = (T i).adjoint (T j (π b x))
      rw [hT, adjoint_apply_apply (hT i)]
  refine ⟨t, fun i j x y => ?_⟩
  rw [← ContinuousLinearMap.adjoint_inner_right,
    show (T i).adjoint (T j y) = t i j • y from DFunLike.congr_fun (ht i j) y, inner_smul_right]

/-- The functional of a sum of images of vectors of an irreducible representation under
intertwining operators is a finite sum of those of linear combinations of these vectors. -/
theorem exists_inner_eq_sum (hπ : π.IsIrreducibleRep) (ξ : J → H) {T : J → H →L[ℂ] K}
    (hT : ∀ j b x, T j (π b x) = ρ b (T j x)) :
    ∃ (m : ℕ) (c : Fin m → J → ℂ), ∀ b, ⟪∑ j, T j (ξ j), ρ b (∑ j, T j (ξ j))⟫_ℂ =
      ∑ l, ⟪∑ j, c l j • ξ j, π b (∑ j, c l j • ξ j)⟫_ℂ := by
  obtain ⟨t, ht⟩ := exists_inner_apply_apply hπ hT
  have := hπ.1
  obtain ⟨v, hv⟩ := exists_norm_eq H zero_le_one
  have hgram : Matrix.gram ℂ (fun i => T i v) = Matrix.of t := by
    ext i j
    simp [ht, inner_self_eq_norm_sq_to_K, hv]
  obtain ⟨m, w, hw⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.1
    (hgram ▸ Matrix.posSemidef_gram ℂ fun i => T i v)
  refine ⟨m, fun l j => star (w l j), fun b => ?_⟩
  have hw' : ∀ i j, t i j = ∑ l, w l i * star (w l j) := fun i j => by
    have := congrFun (congrFun hw i) j
    simpa [Matrix.sum_apply, Matrix.vecMulVec_apply] using this
  simp only [map_sum, ← hT, sum_inner, inner_sum, ht, hw', inner_smul_left, inner_smul_right,
    map_smul, starRingEnd_apply, star_star, Finset.sum_mul, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun i _ => by ring

/-- If both representations are irreducible, one linear combination of the vectors is enough. -/
theorem exists_inner_eq (hπ : π.IsIrreducibleRep) (hρ : ρ.IsIrreducibleRep) (ξ : J → H)
    {T : J → H →L[ℂ] K} (hT : ∀ j b x, T j (π b x) = ρ b (T j x)) :
    ∃ c : J → ℂ, ∀ b, ⟪∑ j, T j (ξ j), ρ b (∑ j, T j (ξ j))⟫_ℂ =
      ⟪∑ j, c j • ξ j, π b (∑ j, c j • ξ j)⟫_ℂ := by
  by_cases h0 : ∀ j, T j = 0
  · exact ⟨0, fun b => by simp [h0]⟩
  push Not at h0
  obtain ⟨i, hi⟩ := h0
  obtain ⟨t, ht⟩ := exists_inner_apply_apply hπ hT
  obtain ⟨s, hs⟩ := exists_inner_apply_apply hρ fun j => adjoint_apply_apply (hT j)
  have := hπ.1
  obtain ⟨v, hv⟩ := exists_norm_eq H zero_le_one
  have hr : t i i = ‖T i v‖ * ‖T i v‖ := by
    have := ht i i v v
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hv] at this
    simpa [sq] using this.symm
  have hr0 : t i i ≠ 0 := fun h => hi (ContinuousLinearMap.ext fun x => by
    have := ht i i x x
    rwa [h, zero_mul, inner_self_eq_zero] at this)
  have hmul : ∀ j x, T j x = (s j i / t i i) • T i x := fun j x =>
    ext_inner_left ℂ fun y => by
      have h1 : (T i).adjoint (T i x) = t i i • x := ext_inner_left ℂ fun z => by
        rw [ContinuousLinearMap.adjoint_inner_right, ht, inner_smul_right]
      have h2 := hs j i y (T i x)
      rw [h1, inner_smul_right, ContinuousLinearMap.adjoint_inner_left] at h2
      rw [inner_smul_right, div_mul_eq_mul_div, ← h2, mul_div_cancel_left₀ _ hr0]
  refine ⟨fun j => ‖T i v‖ * (s j i / t i i), fun b => ?_⟩
  have h3 : ∑ j, T j (ξ j) = T i (∑ j, (s j i / t i i) • ξ j) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hmul, map_smul]
  simp only [mul_smul, ← Finset.smul_sum]
  rw [h3, ← hT, ht, map_smul, inner_smul_left, inner_smul_right, hr, Complex.conj_ofReal, mul_assoc]

end Irreducible

section Lattice

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {X : Finset V}

/-- The algebra of a finite set of sites consists of the operators of this volume. -/
theorem regionAlgebra_le_localRange (hι : IsQuasiLocalAlgebra d ι) :
    hι.regionAlgebra (X : Set V) ≤ localRange ι X :=
  hι.regionAlgebra_le (hι.isLocalNet_localRange.isClosed X) fun _ hY a =>
    hι.monotone_localRange (Finset.coe_subset.1 hY) (apply_mem_localRange _ a)

/-- The entries of an element with respect to a finite volume lie in the algebra of the other
sites. -/
theorem sum_matrixUnit_mul_mul_mem (hι : IsQuasiLocalAlgebra d ι) (u v : ∀ x : X, Fin (d x))
    (a : A) : ∑ k, ι X (matrixUnit X k u) * a * ι X (matrixUnit X v k) ∈
      hι.regionAlgebra (X : Set V)ᶜ := by
  let E : A →ₗ[ℂ] A := ∑ k, (LinearMap.mulRight ℂ (ι X (matrixUnit X v k))).comp
    (LinearMap.mulLeft ℂ (ι X (matrixUnit X k u)))
  have hE : ∀ a, E a = ∑ k, ι X (matrixUnit X k u) * a * ι X (matrixUnit X v k) := fun a => by
    simp [E, LinearMap.sum_apply]
  rw [← hE]
  refine hι.mem_of_forall_mul_mem (Γ := (X : Set V))
    (S := (hι.regionAlgebra (X : Set V)ᶜ).toSubalgebra.toSubmodule.comap E)
    ((hι.isClosed_regionAlgebra _).preimage (f := E) ((continuous_congr hE).2 (by fun_prop)))
    (fun x hx y hy => ?_) a
  obtain ⟨x, rfl⟩ := regionAlgebra_le_localRange hι hx
  have h1 : ∀ k, ι X (matrixUnit X k u) * (ι X x * y) * ι X (matrixUnit X v k) =
      ι X (matrixUnit X k u * x * matrixUnit X v k) * y := fun k => by
    have h2 : Commute (ι X (matrixUnit X v k)) y := hι.commute_of_mem_regionAlgebra
      disjoint_compl_right (hι.apply_mem_regionAlgebra subset_rfl _) hy
    simp only [map_mul, mul_assoc, h2.eq]
  show E (ι X x * y) ∈ hι.regionAlgebra (X : Set V)ᶜ
  rw [hE, Finset.sum_congr rfl fun k _ => h1 k, ← Finset.sum_mul, ← map_sum,
    sum_matrixUnit_mul_mul, map_smul, map_one, smul_mul_assoc, one_mul]
  exact SMulMemClass.smul_mem _ hy

/-- The values of a vector functional at the diagonal entries of `a* a`. -/
private theorem inner_sum_matrixUnit {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [CompleteSpace L] (σ : A →⋆ₐ[ℂ] (L →L[ℂ] L)) (η : L) (a : A) (u : ∀ x : X, Fin (d x)) :
    ⟪η, σ (∑ k, ι X (matrixUnit X k u) * (star a * a) * ι X (matrixUnit X u k)) η⟫_ℂ =
      ((∑ k, ‖σ a (σ (ι X (matrixUnit X u k)) η)‖ ^ 2 : ℝ) : ℂ) := by
  push_cast
  rw [map_sum, sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : ι X (matrixUnit X k u) * (star a * a) * ι X (matrixUnit X u k) =
      star (a * ι X (matrixUnit X u k)) * (a * ι X (matrixUnit X u k)) := by
    rw [star_mul, ← map_star, star_matrixUnit]
    simp only [mul_assoc]
  rw [h1, map_mul, map_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K, map_mul,
    mul_apply_eq_comp]
  rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K)}

/-- Let the vectors `Θ` and `Ω` of two representations have the same expectations of all local
operators that avoid a finite volume. Then `Θ` is the sum of the images of the vectors `e Ω`, with
`e` a single-entry operator of the volume, under operators that intertwine the representations. -/
theorem exists_intertwiners (hι : IsQuasiLocalAlgebra d ι) {Ω : H} {Θ : K}
    (h : ∀ Y, Disjoint X Y → ∀ a, ⟪Θ, ρ (ι Y a) Θ⟫_ℂ = ⟪Ω, π (ι Y a) Ω⟫_ℂ) :
    ∃ T : (∀ x : X, Fin (d x)) × (∀ x : X, Fin (d x)) → H →L[ℂ] K,
      (∀ j a x, T j (π a x) = ρ a (T j x)) ∧
        ∑ j, T j (π (ι X (matrixUnit X j.1 j.2)) Ω) = Θ := by
  have hreg : ∀ b ∈ hι.regionAlgebra (X : Set V)ᶜ, ⟪Θ, ρ b Θ⟫_ℂ = ⟪Ω, π b Ω⟫_ℂ := by
    intro b hb
    have hπ : Continuous π := map_continuous π
    have hρ : Continuous ρ := map_continuous ρ
    have hcl : IsClosed {b | ⟪Θ, ρ b Θ⟫_ℂ = ⟪Ω, π b Ω⟫_ℂ} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    refine hcl.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
    obtain ⟨Y, a, hY, hba⟩ := hι.exists_norm_sub_apply_lt hb hε
    exact ⟨ι Y a, h Y (Finset.disjoint_coe.1 (Set.disjoint_left.2 fun x hx hxY => hY hxY hx)) a,
      by rwa [dist_eq_norm]⟩
  refine exists_intertwiners_of_norm_le _ Θ ⟨Fintype.card (∀ x : X, Fin (d x)), fun a => ?_⟩
  have h1 : ρ a Θ = ∑ u, ρ a (ρ (ι X (matrixUnit X u u)) Θ) := by
    rw [← map_sum, ← sum_apply, ← map_sum, ← map_sum, sum_matrixUnit_self]
    simp
  have h2 : ∀ u, ‖ρ a (ρ (ι X (matrixUnit X u u)) Θ)‖ ≤
      ‖WithLp.toLp 2 fun j : (∀ x : X, Fin (d x)) × (∀ x : X, Fin (d x)) =>
        π a (π (ι X (matrixUnit X j.1 j.2)) Ω)‖ := fun u => by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    have h3 := hreg _ (sum_matrixUnit_mul_mul_mem hι u u (star a * a))
    rw [inner_sum_matrixUnit, inner_sum_matrixUnit, Complex.ofReal_inj] at h3
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    refine (Finset.single_le_sum (f := fun k => ‖ρ a (ρ (ι X (matrixUnit X u k)) Θ)‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ u)).trans (h3.trans_le ?_)
    exact Finset.single_le_sum (f := fun u => ∑ k, ‖π a (π (ι X (matrixUnit X u k)) Ω)‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ u)
  calc ‖ρ a Θ‖ ≤ ∑ u, ‖ρ a (ρ (ι X (matrixUnit X u u)) Θ)‖ := h1 ▸ norm_sum_le _ _
    _ ≤ _ := (Finset.sum_le_sum fun u _ => h2 u).trans_eq (by simp)

/-- The vector functional of a combination of the vectors `e Ω`, with `e` a single-entry operator
of a volume, is a transform of that of `Ω` by an operator of the volume. -/
private theorem inner_sum_smul {ω : A →ₗ[ℂ] ℂ} {Ω : H} (hΩ : π.IsGNSTriple ω Ω)
    (c : (∀ x : X, Fin (d x)) × (∀ x : X, Fin (d x)) → ℂ) (a : A) :
    ⟪∑ j, c j • π (ι X (matrixUnit X j.1 j.2)) Ω,
        π a (∑ j, c j • π (ι X (matrixUnit X j.1 j.2)) Ω)⟫_ℂ =
      ω (star (ι X (∑ j, c j • matrixUnit X j.1 j.2)) * a *
        ι X (∑ j, c j • matrixUnit X j.1 j.2)) := by
  have h1 : ∑ j, c j • π (ι X (matrixUnit X j.1 j.2)) Ω =
      π (ι X (∑ j, c j • matrixUnit X j.1 j.2)) Ω := by
    simp [map_sum]
  rw [h1, mul_assoc, ← hΩ.inner_apply_apply, map_mul, mul_apply_eq_comp]

/-- A state that takes the values of a pure state on all local operators that avoid a finite volume
is a finite sum of transforms of the pure state by operators of this volume. -/
theorem exists_apply_eq_sum (hι : IsQuasiLocalAlgebra d ι) {ω ψ : A →ₗ[ℂ] ℂ}
    (hω : CStarAlgebra.IsPureState ω) (hψ : CStarAlgebra.IsState ψ)
    (h : ∀ Y, Disjoint X Y → ∀ a, ψ (ι Y a) = ω (ι Y a)) :
    ∃ (m : ℕ) (k : Fin m → VolumeOp d X),
      ∀ a, ψ a = ∑ i, ω (star (ι X (k i)) * a * ι X (k i)) := by
  obtain ⟨H, _, _, _, π, Ω, hΩ⟩ := IsQuasiLocalAlgebra.IsSplit.exists_isGNSTriple_of_isState hω.1
  obtain ⟨K, _, _, _, ρ, Θ, hΘ⟩ := IsQuasiLocalAlgebra.IsSplit.exists_isGNSTriple_of_isState hψ
  obtain ⟨T, hT, rfl⟩ := exists_intertwiners (π := π) (ρ := ρ) hι (Ω := Ω) (Θ := Θ)
    fun Y hY a => by rw [hΘ.inner_apply, hΩ.inner_apply, h Y hY]
  obtain ⟨m, c, hc⟩ := exists_inner_eq_sum (hω.isIrreducibleRep hΩ) _ hT
  exact ⟨m, fun l => ∑ j, c l j • matrixUnit X j.1 j.2, fun a => by
    rw [← hΘ.inner_apply, hc]
    exact Finset.sum_congr rfl fun l _ => inner_sum_smul hΩ _ a⟩

/-- **Pure states that differ in a finite volume.** Two pure states that agree on all local
operators that avoid a finite volume are transforms of each other by an operator of this volume. -/
theorem exists_apply_eq (hι : IsQuasiLocalAlgebra d ι) {ω ψ : A →ₗ[ℂ] ℂ}
    (hω : CStarAlgebra.IsPureState ω) (hψ : CStarAlgebra.IsPureState ψ)
    (h : ∀ Y, Disjoint X Y → ∀ a, ψ (ι Y a) = ω (ι Y a)) :
    ∃ k : VolumeOp d X, ∀ a, ψ a = ω (star (ι X k) * a * ι X k) := by
  obtain ⟨H, _, _, _, π, Ω, hΩ⟩ := IsQuasiLocalAlgebra.IsSplit.exists_isGNSTriple_of_isState hω.1
  obtain ⟨K, _, _, _, ρ, Θ, hΘ⟩ := IsQuasiLocalAlgebra.IsSplit.exists_isGNSTriple_of_isState hψ.1
  have hρ := hψ.isIrreducibleRep hΘ
  obtain ⟨T, hT, rfl⟩ := exists_intertwiners (π := π) (ρ := ρ) hι (Ω := Ω) (Θ := Θ)
    fun Y hY a => by rw [hΘ.inner_apply, hΩ.inner_apply, h Y hY]
  obtain ⟨c, hc⟩ := exists_inner_eq (hω.isIrreducibleRep hΩ) hρ _ hT
  exact ⟨∑ j, c j • matrixUnit X j.1 j.2, fun a => by
    rw [← hΘ.inner_apply, hc, inner_sum_smul hΩ]⟩

end Lattice

end FurtherNotions.LocalDifference
