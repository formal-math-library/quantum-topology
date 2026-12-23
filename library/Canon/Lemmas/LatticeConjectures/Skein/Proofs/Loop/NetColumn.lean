/-
A column of a network operator from the junctions on the edges.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.Product
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.EdgeJunctions
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.FusionScale
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetFamily

/-!
# A column of a network from resolved bundles

Let the bundle of strings on each edge, beside the old label of the edge, be resolved into
junctions, and let each vertex then be a sum over local configurations with the entries of its
kernel. The labels of a non-zero term agree on every edge, so the sum is the column of the
network operator, or its rescaling if each vertex has a further factor: on admissible
configurations the loop operator is such a rescaling of the net of its curve.

## Main results

* `LatticeConjectures.Skein.eq_sum_networkOperator_smul`: the column of a network operator.
* `LatticeConjectures.Skein.eq_sum_smul_of_scale`: a rescaled column.
* `LatticeConjectures.Skein.loopOp_single_apply_of_bridge`: the column of a loop operator on an
  admissible configuration is the one of its net, rescaled at the fusion vertices.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB FusionTheory RibbonGraphB RibbonSkein Set

namespace LatticeConjectures.Skein

universe u v w

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {T : FusionTheory M}
  {b : {dir : E → D // Γ.IsBranching dir}} {X : E → T.Obj}
  {Z : Type*} [AddCommGroup Z] [Module ℂ Z] (c : (x : E ⊕ V) → T.SiteBasis Γ x)

variable (b X) in
/-- The junctions on the edges beside the labels of a configuration: the new label and a basis
vector. -/
abbrev EdgeChoice (e : E) : Type u :=
  Σ a', (X e ⊗ simpleObj T (T.dartLabel Γ c (b.1 e))).carrier a'

/-- A choice on an edge as a junction. -/
abbrev EdgeChoice.junction {e : E} (k : EdgeChoice b X c e) : Junction T (X e) :=
  ⟨k.1, _, k.2⟩

section Column

variable (hΓ : Γ.IsTrivalent) (K : BundleKernels Γ b X)
include hΓ

omit [Fintype E] [DecidableEq E] in
/-- The junctions of a non-zero product of factors show the labels of both families of local
configurations. -/
theorem labels_of_prod_rootFactor_ne_zero {j : ∀ e, Junction T (X e)}
    {ℓ' ℓ : ∀ v, T.LocalConfig Γ v}
    (h : (∏ v, rootFactor Γ b v K (ℓ' v) (ℓ v) fun d => j (Γ.edge d)) ≠ 0) (d : D) :
    (ℓ' (Γ.vert d)).1 ⟨d, rfl⟩ = (j (Γ.edge d)).1 ∧
      (ℓ (Γ.vert d)).1 ⟨d, rfl⟩ = (j (Γ.edge d)).2.1 := by
  have h' := Finset.prod_ne_zero_iff.1 h (Γ.vert d) (Finset.mem_univ _)
  rw [rootFactor_eq_rootTensor hΓ] at h'
  exact labels_of_rootTensor_ne_zero hΓ h' ⟨d, rfl⟩

/-- An entry of a network operator needs the junctions beside the old labels alone. -/
theorem networkOperator_single_eq_sum_edgeChoice (c' : (x : E ⊕ V) → T.SiteBasis Γ x) :
    networkOperator Γ b X K (EuclideanSpace.single c 1) c' =
      ∑ k : ∀ e, EdgeChoice b X c e, ∏ v, rootFactor Γ b v K (localConfig Γ b.1 c' v)
        (localConfig Γ b.1 c v) fun d => (k (Γ.edge d)).junction := by
  rw [networkOperator_single_apply X K c c']
  refine (Fintype.sum_of_injective (fun k e => (k e).junction) (fun k k' h => funext fun e => ?_)
    _ _ (fun j hj => ?_) fun k => by beta_reduce; rfl).symm
  · have h' := congrFun h e
    revert h'
    generalize k e = x
    generalize k' e = x'
    intro h'
    obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.1 h'
    obtain ⟨a, x⟩ := x
    obtain ⟨a', x'⟩ := x'
    obtain rfl : a = a' := h₁
    simpa using h₂
  · by_contra h
    have hold : ∀ e, ∃ x : EdgeChoice b X c e, x.junction = j e := by
      intro e
      have he := (labels_of_prod_rootFactor_ne_zero hΓ K h (b.1 e)).2
      rw [show (localConfig Γ b.1 c (Γ.vert (b.1 e))).1 ⟨b.1 e, rfl⟩ =
        T.dartLabel Γ c (b.1 (Γ.edge (b.1 e))) from rfl, b.2.1] at he
      generalize j e = x at he ⊢
      obtain ⟨a', a, x⟩ := x
      obtain rfl : T.dartLabel Γ c (b.1 e) = a := he
      exact ⟨⟨a', x⟩, rfl⟩
    choose k hk using hold
    exact hj ⟨k, funext hk⟩

/-- **The column of a network operator.** If `z` is the sum over junctions beside the labels of
`c` of values which are sums over families of local configurations weighted by the kernels, and
the term of a configuration is its state, then `z` is the column of the operator at `c` applied
to the states. -/
theorem eq_sum_networkOperator_smul (y : (∀ e, EdgeChoice b X c e) → Z)
    (G : (∀ e, EdgeChoice b X c e) → (∀ v, T.LocalConfig Γ v) → Z)
    (state : ((x : E ⊕ V) → T.SiteBasis Γ x) → Z) {z : Z} (hz : z = ∑ k, y k)
    (hy : ∀ k, y k = ∑ ℓ, (∏ v, rootFactor Γ b v K (ℓ v) (localConfig Γ b.1 c v)
      fun d => (k (Γ.edge d)).junction) • G k ℓ)
    (hstate : ∀ k c', (∏ v, rootFactor Γ b v K (localConfig Γ b.1 c' v) (localConfig Γ b.1 c v)
      fun d => (k (Γ.edge d)).junction) ≠ 0 → G k (fun v => localConfig Γ b.1 c' v) = state c') :
    z = ∑ c', networkOperator Γ b X K (EuclideanSpace.single c 1) c' • state c' := by
  rw [eq_sum_config (z := z) b.2 (fun _ => (1 : ℂ))
    (fun k v ℓ => rootFactor Γ b v K ℓ (localConfig Γ b.1 c v) fun d => (k (Γ.edge d)).junction)
    y G state (by simpa only [one_smul] using hz) (fun k _ => by exact hy k) (fun k ℓ h d => ?_)
    fun k c' h => hstate k c' (by rwa [one_mul] at h)]
  · refine Finset.sum_congr rfl fun c' _ => ?_
    simp only [one_mul, networkOperator_single_eq_sum_edgeChoice c hΓ K]
  · simp only [one_mul] at h
    have h' := labels_of_prod_rootFactor_ne_zero hΓ K (j := fun e => (k e).junction) h
    rw [(h' _).1, (h' d).1]
    exact congrArg (fun e => (k e).1) (b.2.1 _)

/-- **A rescaled column.** The same with a factor at each vertex, as between two bases of the
vertices: an operator `Y` whose column is that of the network times the factors. -/
theorem eq_sum_smul_of_scale (μ : ∀ v, T.LocalConfig Γ v → ℂ)
    (Y : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x))
    (hY : ∀ c', Y c' = networkOperator Γ b X K (EuclideanSpace.single c 1) c' *
      ∏ v, μ v (localConfig Γ b.1 c' v))
    (y : (∀ e, EdgeChoice b X c e) → Z)
    (G : (∀ e, EdgeChoice b X c e) → (∀ v, T.LocalConfig Γ v) → Z)
    (state : ((x : E ⊕ V) → T.SiteBasis Γ x) → Z) {z : Z} (hz : z = ∑ k, y k)
    (hy : ∀ k, y k = ∑ ℓ, (∏ v, rootFactor Γ b v K (ℓ v) (localConfig Γ b.1 c v)
      (fun d => (k (Γ.edge d)).junction) * μ v (ℓ v)) • G k ℓ)
    (hstate : ∀ k c', (∏ v, rootFactor Γ b v K (localConfig Γ b.1 c' v) (localConfig Γ b.1 c v)
      fun d => (k (Γ.edge d)).junction) ≠ 0 → G k (fun v => localConfig Γ b.1 c' v) = state c') :
    z = ∑ c', Y c' • state c' := by
  refine (eq_sum_networkOperator_smul c hΓ K y (fun k ℓ => (∏ v, μ v (ℓ v)) • G k ℓ)
    (fun c' => (∏ v, μ v (localConfig Γ b.1 c' v)) • state c') hz (fun k => ?_)
    fun k c' h => ?_).trans (Finset.sum_congr rfl fun c' _ => by rw [smul_smul, hY])
  · rw [hy k]
    simp only [smul_smul, Finset.prod_mul_distrib]
  · simp only [hstate k c' h]

end Column

variable {P : Type*} [DecidableEq P] {L : PlaquetteCurves Γ P} {B : T.Braiding} {p : P} {s : M}

/-- **The column of a loop operator on an admissible configuration** is that of the net of its
curve, with the weight of the old configuration over the new one at each fusion vertex. -/
theorem loopOp_single_apply_of_bridge
    (hbridge : (L.loopOp T B b p s).toLinearMap * Modular.admissibleProjection T b =
      (Modular.fusionScale T b).conjAlgEquiv ℂ
        (Modular.netOperator L (fun q => decide (q = p)) (fun _ => s) B b).toLinearMap)
    (hc : ∀ v, T.IsAdmissibleAt Γ b.1 c v) (c' : (x : E ⊕ V) → T.SiteBasis Γ x) :
    L.loopOp T B b p s (EuclideanSpace.single c 1) c' =
      Modular.netOperator L (fun q => decide (q = p)) (fun _ => s) B b
          (EuclideanSpace.single c 1) c' *
        ∏ v, ((Modular.localFusionWeight T b v (localConfig Γ b.1 c v) /
          Modular.localFusionWeight T b v (localConfig Γ b.1 c' v) : ℝ) : ℂ) := by
  have hQ : Modular.admissibleProjection T b (EuclideanSpace.single c 1) =
      EuclideanSpace.single c 1 := by
    ext x
    rcases eq_or_ne x c with rfl | h
    · simp [Modular.admissibleProjection, Matrix.mulVec_diagonal, if_pos hc]
    · simp [Modular.admissibleProjection, Matrix.mulVec_diagonal, h]
  have h := LinearMap.congr_fun hbridge (EuclideanSpace.single c 1)
  rw [Module.End.mul_apply, hQ] at h
  rw [← Modular.conjAlgEquiv_fusionScale_apply_single, ← h]
  rfl

end LatticeConjectures.Skein
