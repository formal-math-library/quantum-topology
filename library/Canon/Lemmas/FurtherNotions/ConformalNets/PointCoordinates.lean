/-
Coordinates of bimodules over algebras of functions.
-/
import Canon.Lemmas.FurtherNotions.ConformalNets.ConstantNet

/-!
# Bimodules over algebras of functions

A Hilbert space on which two algebras of functions act normally has an orthonormal basis of common
eigenvectors. So it consists of the square-summable functions on a set over the two sets of points.

## Main results

* `FurtherNotions.ConformalNets.exists_bimoduleCoordinates`: the coordinates.
-/

open VonNeumannAlgebra GroupVonNeumann ConformalNet Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

section Points

variable {M N : VonNeumannAlgCat.{0}} {S T : Type} {χ : S → (M.Elements →⋆ₐ[ℂ] ℂ)}
  (hχ : IsCoordinates χ)

include hχ in
/-- A vector on which every point of an algebra of functions vanishes is zero. -/
theorem IsCoordinates.eq_zero_of_forall_point {K : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {π : M.Elements →⋆ₐ[ℂ] (K →L[ℂ] K)}
    (hπ : IsNormalMap (M := M.alg) fun x => π x) {v : K}
    (hv : ∀ s x, (∀ t, χ t x = delta s t) → π x v = 0) : v = 0 := by
  classical
  -- the algebra as the diagonal operators
  let ρ := evaluate χ hχ.normal
  have hρ : Function.Bijective ρ := by
    refine ⟨fun x y h => hχ.ext fun k => ?_, fun y => ?_⟩
    · rw [← value_evaluate χ hχ.normal, ← value_evaluate χ hχ.normal]
      exact congrArg (SubsetNet.value k) h
    · obtain ⟨x, hx⟩ := hχ.exists_eq (fun k => SubsetNet.value k y) ‖y.1‖ fun k =>
        norm_character_le _ y
      exact ⟨x, isCoordinates_value.ext fun k => (value_evaluate χ hχ.normal x k).trans (hx k)⟩
  obtain ⟨σ, -, hσ⟩ := ρ.exists_inverse hρ
  have hσ' : ∀ k y, χ k (σ y) = SubsetNet.value k y := fun k y => by
    rw [← value_evaluate χ hχ.normal]
    exact congrArg (fun f => SubsetNet.value k (f y)) hσ
  -- the projections to finite sets of points tend to the identity
  choose p hp hp1 using fun F : Finset S => SubsetNet.exists_element
    (fun k => if k ∈ F then (1 : ℂ) else 0) 1 fun k => by split_ifs <;> simp
  have happly : ∀ (F : Finset S) (v : GroupL2 S) k,
      SubsetNet.toOp (p F) v k = if k ∈ F then v k else 0 := fun F v k => by
    rw [← multiply_value, multiply_apply]
    refine (congrArg (· * v k) (hp F k)).trans ?_
    split_ifs <;> simp
  have hlim : Tendsto (fun F => toWOT (p F)) atTop (𝓝 (toWOT (1 : (SubsetNet.alg S).Elements))) :=
    ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.2 fun (v u : GroupL2 S) => by
      have h1 : ∀ F, ⟪u, SubsetNet.toOp (p F) v⟫_ℂ = ∑ k ∈ F, ⟪u k, v k⟫_ℂ := fun F => by
        refine (lp.hasSum_inner (𝕜 := ℂ) u _).unique ?_
        have h2 : HasSum (fun k => ⟪u k, SubsetNet.toOp (p F) v k⟫_ℂ)
            (∑ k ∈ F, ⟪u k, SubsetNet.toOp (p F) v k⟫_ℂ) :=
          hasSum_sum_of_ne_finset_zero fun k hk => by rw [happly, if_neg hk, inner_zero_right]
        rwa [Finset.sum_congr rfl fun k hk => by rw [happly, if_pos hk]] at h2
      exact (tendsto_congr h1).2 (lp.hasSum_inner (𝕜 := ℂ) u v)
  have hn : IsNormalMap (M := (SubsetNet.alg S).alg) fun y => π (σ y) :=
    isNormalMap_comp (φ := fun y => σ y) σ.isNormal hπ
  have h1 := (hn.2 1 ContinuousLinearMap.norm_id_le).comp (tendsto_inf.2
    ⟨tendsto_comap_iff.2 hlim, tendsto_principal.2 (Eventually.of_forall fun F =>
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v =>
        (hp1 F v).trans_eq (by rw [abs_one]; rfl))⟩)
  -- they vanish on the vector
  choose e he using fun s => hχ.exists_eq (fun k => delta s k) 1 fun k =>
    (lp.norm_apply_le_norm two_ne_zero (delta s) k).trans (norm_delta s).le
  have h0 : ∀ F, π (σ (p F)) v = 0 := fun F => by
    have h2 : σ (p F) = ∑ s ∈ F, e s := hχ.ext fun k => by
      rw [hσ', map_sum]
      refine (hp F k).trans ?_
      split_ifs with hk
      · rw [Finset.sum_eq_single_of_mem k hk fun s _ hs => by rw [he, delta_apply_ne hs.symm], he,
          delta_apply_self]
      · refine (Finset.sum_eq_zero fun s hs => (he s k).trans (delta_apply_ne ?_)).symm
        rintro rfl
        exact hk hs
    rw [h2, map_sum, sum_apply]
    exact Finset.sum_eq_zero fun s _ => hv s _ (he s)
  have h3 := (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1 h1) v v
  have h4 : ⟪v, π (σ 1) v⟫_ℂ = 0 := tendsto_nhds_unique h3 (tendsto_const_nhds.congr fun F => by
    show (0 : ℂ) = ⟪v, π (σ (p F)) v⟫_ℂ
    rw [h0, inner_zero_right])
  rw [map_one, map_one] at h4
  exact inner_self_eq_zero.1 h4

/-- A vector on which the two actions of a bimodule are by two given characters. -/
def IsEigenvector {X : Bimodule M.alg N.alg} (α : M.Elements →⋆ₐ[ℂ] ℂ) (β : N.Elements →⋆ₐ[ℂ] ℂ)
    (v : X.space) : Prop :=
  (∀ x, X.left x v = α x • v) ∧ ∀ y, (X.right y).unop v = β y • v

/-- These vectors form a subspace. -/
def eigenspace (X : Bimodule M.alg N.alg) (α : M.Elements →⋆ₐ[ℂ] ℂ) (β : N.Elements →⋆ₐ[ℂ] ℂ) :
    Submodule ℂ X.space where
  carrier := {v | IsEigenvector α β v}
  add_mem' := fun {v w} hv hw => ⟨fun x => by rw [map_add, hv.1, hw.1, smul_add],
    fun y => by rw [map_add, hv.2, hw.2, smul_add]⟩
  zero_mem' := ⟨fun x => by rw [map_zero, smul_zero], fun y => by rw [map_zero, smul_zero]⟩
  smul_mem' := fun c v hv => ⟨fun x => by rw [map_smul, hv.1, smul_comm],
    fun y => by rw [map_smul, hv.2, smul_comm]⟩

/-- It is closed. -/
theorem isClosed_eigenspace (X : Bimodule M.alg N.alg) (α : M.Elements →⋆ₐ[ℂ] ℂ)
    (β : N.Elements →⋆ₐ[ℂ] ℂ) : IsClosed (eigenspace X α β : Set X.space) := by
  have h : (eigenspace X α β : Set X.space) =
      (⋂ x, {v | X.left x v = α x • v}) ∩ ⋂ y, {v | (X.right y).unop v = β y • v} := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_iInter]
    rfl
  rw [h]
  exact (isClosed_iInter fun x => isClosed_eq (X.left x).continuous (continuous_const_smul _)).inter
    (isClosed_iInter fun y => isClosed_eq (X.right y).unop.continuous (continuous_const_smul _))

variable {X : Bimodule M.alg N.alg}

/-- The left action on an inner product with an eigenvector. -/
theorem IsEigenvector.inner_left {α : M.Elements →⋆ₐ[ℂ] ℂ} {β : N.Elements →⋆ₐ[ℂ] ℂ} {v : X.space}
    (h : IsEigenvector α β v) (x : M.Elements) (u : X.space) :
    ⟪v, X.left x u⟫_ℂ = α x * ⟪v, u⟫_ℂ := by
  have h1 : ⟪v, X.left x u⟫_ℂ = ⟪X.left (star x) v, u⟫_ℂ := by
    rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  rw [h1, h.1, inner_smul_left, map_star, starRingEnd_apply, star_star]

/-- The right action on an inner product with an eigenvector. -/
theorem IsEigenvector.inner_right {α : M.Elements →⋆ₐ[ℂ] ℂ} {β : N.Elements →⋆ₐ[ℂ] ℂ}
    {v : X.space} (h : IsEigenvector α β v) (y : N.Elements) (u : X.space) :
    ⟪v, (X.right y).unop u⟫_ℂ = β y * ⟪v, u⟫_ℂ := by
  have h1 : ⟪v, (X.right y).unop u⟫_ℂ = ⟪(X.right (star y)).unop v, u⟫_ℂ := by
    rw [map_star, MulOpposite.unop_star, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]
  rw [h1, h.2, inner_smul_left, map_star, starRingEnd_apply, star_star]

/-- The basis vectors of coordinates are eigenvectors. -/
theorem BimoduleCoordinates.isEigenvector {W : Type} (c : BimoduleCoordinates X W) (u : W) :
    IsEigenvector (c.left u) (c.right u) (c.unitary.symm (delta u)) ∧
      c.unitary.symm (delta u) ≠ 0 := by
  refine ⟨⟨fun x => c.unitary.injective ?_, fun y => c.unitary.injective ?_⟩, fun h => ?_⟩
  · rw [c.left_apply, map_smul, LinearIsometryEquiv.apply_symm_apply, multiply_delta]
  · rw [c.right_apply, map_smul, LinearIsometryEquiv.apply_symm_apply, multiply_delta]
  · have h1 := norm_delta u
    rw [← c.unitary.symm.norm_map, h, norm_zero] at h1
    exact zero_ne_one h1

/-- The right action of an algebra of functions, as a representation. -/
def rightHom {ψ : T → (N.Elements →⋆ₐ[ℂ] ℂ)} (hψ : IsCoordinates ψ) (X : Bimodule M.alg N.alg) :
    N.Elements →⋆ₐ[ℂ] (X.space →L[ℂ] X.space) where
  toFun y := (X.right y).unop
  map_one' := by rw [map_one, MulOpposite.unop_one]
  map_mul' x y := by rw [hψ.comm, map_mul, MulOpposite.unop_mul]
  map_zero' := by rw [map_zero, MulOpposite.unop_zero]
  map_add' x y := by rw [map_add, MulOpposite.unop_add]
  commutes' c := by rw [AlgHomClass.commutes]; rfl
  map_star' x := by rw [map_star, MulOpposite.unop_star]

include hχ in
/-- **A bimodule over two algebras of functions has coordinates**: an orthonormal basis of
eigenvectors for points of the two algebras. -/
theorem exists_bimoduleCoordinates {ψ : T → (N.Elements →⋆ₐ[ℂ] ℂ)} (hψ : IsCoordinates ψ)
    (X : Bimodule M.alg N.alg) : ∃ (W : Type) (σ : W → S) (τ : W → T)
      (c : BimoduleCoordinates X W), (∀ u, c.left u = χ (σ u)) ∧ ∀ u, c.right u = ψ (τ u) := by
  classical
  let V : S × T → Submodule ℂ X.space := fun r => eigenspace X (χ r.1) (ψ r.2)
  have hV : ∀ r, CompleteSpace (V r) := fun r => (isClosed_eigenspace X _ _).completeSpace_coe
  choose w b hb using fun r => exists_hilbertBasis ℂ (V r)
  let B : (Σ r, w r) → X.space := fun i => ((i.2 : V i.1) : X.space)
  have heig : ∀ i : Σ r, w r, IsEigenvector (χ i.1.1) (ψ i.1.2) (B i) := fun i => (i.2 : V i.1).2
  have hB : Orthonormal ℂ B := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · have h := (b i.1).orthonormal.1 i.2
      rwa [hb] at h
    · by_cases h : i.1 = j.1
      · obtain ⟨r, i⟩ := i
        obtain ⟨r', j⟩ := j
        obtain rfl : r = r' := h
        have h1 := (b r).orthonormal.2 fun h : i = j => hij (h ▸ rfl)
        rwa [hb] at h1
      · have h1 : i.1.1 ≠ j.1.1 ∨ i.1.2 ≠ j.1.2 := by
          by_contra hc
          push Not at hc
          exact h (Prod.ext hc.1 hc.2)
        rcases h1 with h1 | h1
        · obtain ⟨x, hx⟩ := hχ.exists_eq (fun k => delta j.1.1 k) 1 fun k =>
            (lp.norm_apply_le_norm two_ne_zero (delta j.1.1) k).trans (norm_delta _).le
          have h2 := (heig i).inner_left x (B j)
          rwa [(heig j).1, hx, hx, delta_apply_self, one_smul, delta_apply_ne h1, zero_mul] at h2
        · obtain ⟨y, hy⟩ := hψ.exists_eq (fun k => delta j.1.2 k) 1 fun k =>
            (lp.norm_apply_le_norm two_ne_zero (delta j.1.2) k).trans (norm_delta _).le
          have h2 := (heig i).inner_right y (B j)
          rwa [(heig j).2, hy, hy, delta_apply_self, one_smul, delta_apply_ne h1, zero_mul] at h2
  -- a vector orthogonal to all of them vanishes at every pair of points
  have hperp : (Submodule.span ℂ (Set.range B))ᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun z hz => ?_
    have hz' : ∀ r (v : V r), ⟪z, (v : X.space)⟫_ℂ = 0 := fun r v => by
      have h1 := ((b r).hasSum_repr v).mapL ((innerSL ℂ z) ∘L (V r).subtypeL)
      refine h1.unique ?_
      convert hasSum_zero with i
      rw [map_smul]
      refine smul_eq_zero_of_right _ ?_
      have h2 := (Submodule.mem_orthogonal' _ _).1 hz (B ⟨r, i⟩) (Submodule.subset_span ⟨_, rfl⟩)
      show ⟪z, ((b r i : V r) : X.space)⟫_ℂ = 0
      rwa [hb]
    refine hχ.eq_zero_of_forall_point X.left_normal fun s x hx => ?_
    refine hψ.eq_zero_of_forall_point (π := rightHom hψ X) X.right_normal fun t y hy => ?_
    let v : X.space := (X.right y).unop (X.left x z)
    have hv : IsEigenvector (χ s) (ψ t) v := by
      refine ⟨fun x' => ?_, fun y' => ?_⟩
      · have h1 : x' * x = χ s x' • x := hχ.ext fun k => by
          rw [map_mul, map_smul, hx, smul_eq_mul]
          by_cases hk : k = s
          · rw [hk]
          · rw [delta_apply_ne hk, mul_zero, mul_zero]
        have h2 : X.left x' (X.left x z) = χ s x' • X.left x z := by
          rw [← smul_apply, ← map_smul, ← h1, map_mul]
          rfl
        exact (congrArg (fun A : X.space →L[ℂ] X.space => A (X.left x z))
          (X.left_right_comm x' y)).trans ((congrArg (X.right y).unop h2).trans (map_smul _ _ _))
      · have h1 : y * y' = ψ t y' • y := hψ.ext fun k => by
          rw [map_mul, map_smul, hy, smul_eq_mul, mul_comm]
          by_cases hk : k = t
          · rw [hk]
          · rw [delta_apply_ne hk, mul_zero, mul_zero]
        have h2 := congrArg (fun A => (X.right A).unop (X.left x z)) h1
        simp only [map_mul, map_smul, MulOpposite.unop_mul, MulOpposite.unop_smul] at h2
        exact h2
    have h1 := hv.inner_right y (X.left x z)
    rw [hv.inner_left x z, ← inner_conj_symm v z, hz' (s, t) ⟨v, hv⟩, map_zero, mul_zero, mul_zero]
      at h1
    exact inner_self_eq_zero.1 h1
  let H := HilbertBasis.mkOfOrthogonalEqBot hB hperp
  have hH : ∀ u, H u = B u := fun u => congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hB hperp) u
  refine ⟨_, fun u => u.1.1, fun u => u.1.2, ⟨H.repr, fun u => χ u.1.1, fun u => ψ u.1.2,
    fun _ => hχ.normal _, fun _ => hψ.normal _, fun x v => ?_, fun y v => ?_⟩, fun _ => rfl,
    fun _ => rfl⟩
  · refine lp.ext (funext fun u => ?_)
    rw [multiply_apply, H.repr_apply_apply, H.repr_apply_apply, hH, (heig u).inner_left]
  · refine lp.ext (funext fun u => ?_)
    rw [multiply_apply, H.repr_apply_apply, H.repr_apply_apply, hH, (heig u).inner_right]

end Points

end FurtherNotions.ConformalNets
