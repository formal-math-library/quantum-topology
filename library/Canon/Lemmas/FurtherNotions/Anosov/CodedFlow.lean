/-
A group acting on a space with a flow, and an invariant metric on a flat bundle.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Dynamics.Flow
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.UrysohnsLemma

/-!
# Coded flows

A group acts cocompactly and properly on a space with a flow that commutes with it: the isometries
of a hyperbolic surface on the unit tangent vectors with the geodesic flow, or a word hyperbolic
group on its flow space.  A representation of the group is a flat bundle over the quotient.  The
bundle has a metric, and on compact sets any two metrics are comparable.

## Main definitions

* `FurtherNotions.Anosov.CocompactFlow Γ X`: such an action, with a compact set whose translates cover.
* `FurtherNotions.Anosov.CocompactFlow.tile`: the translates of the compact set.
* `FurtherNotions.Anosov.CocompactFlow.rev`: the same action with the flow reversed.
* `FurtherNotions.Anosov.CodedFlow Γ X m`: such an action with a representation by matrices.

## Main results

* `FurtherNotions.Anosov.CocompactFlow.finite_setOf_flow_mem`: in bounded time few translates are met.
* `FurtherNotions.Anosov.CodedFlow.exists_form`: an invariant metric exists.
* `FurtherNotions.Anosov.exists_norm_bounds`
-/

open Matrix Topology

namespace FurtherNotions.Anosov

/-- On a compact set a continuous family of norms is comparable with the given norm. -/
theorem exists_norm_bounds {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {N : X → E → ℝ}
    (hN : Continuous fun p : X × E => N p.1 p.2) (hpos : ∀ x v, v ≠ 0 → 0 < N x v)
    (hsmul : ∀ x (r : ℝ) v, N x (r • v) = |r| * N x v) {K : Set X} (hK : IsCompact K) :
    ∃ a, 0 < a ∧ ∀ x ∈ K, ∀ v, ‖v‖ ≤ a * N x v ∧ N x v ≤ a * ‖v‖ := by
  have := FiniteDimensional.proper_real E
  have hC : IsCompact (K ×ˢ Metric.sphere (0 : E) 1) := hK.prod (isCompact_sphere _ _)
  have hne : ∀ v ∈ Metric.sphere (0 : E) 1, v ≠ 0 := by
    rintro v hv rfl
    simp at hv
  obtain ⟨a, ha⟩ := (hC.image hN).bddAbove
  obtain ⟨b, hb⟩ := (hC.image_of_continuousOn (f := fun p => (N p.1 p.2)⁻¹)
    (hN.continuousOn.inv₀ fun p hp => (hpos p.1 p.2 (hne _ hp.2)).ne')).bddAbove
  refine ⟨max (max a b) 1, by positivity, fun x hx v => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · have := hsmul x 0 0
    rw [zero_smul, abs_zero, zero_mul] at this
    simp [this]
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  set u := ‖v‖⁻¹ • v with hu
  have hu1 : u ∈ Metric.sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv'.ne']
  have h1 : N x u ≤ a := ha ⟨(x, u), ⟨hx, hu1⟩, rfl⟩
  have h2 : (N x u)⁻¹ ≤ b := hb ⟨(x, u), ⟨hx, hu1⟩, rfl⟩
  have h3 : N x v = ‖v‖ * N x u := by
    have : v = ‖v‖ • u := by rw [hu, smul_smul, mul_inv_cancel₀ hv'.ne', one_smul]
    conv_lhs => rw [this, hsmul, abs_norm]
  have h4 : 1 ≤ max (max a b) 1 * N x u := (inv_le_iff_one_le_mul₀ (hpos x u (hne u hu1))).1
    (h2.trans ((le_max_right a b).trans (le_max_left _ _)))
  rw [h3]
  constructor
  · nlinarith
  · nlinarith [h1.trans ((le_max_left a b).trans (le_max_left (max a b) 1))]

section Form

variable {m : ℕ}

/-- The norm of a positive definite form is positive off `0`. -/
theorem sqrt_form_pos {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef) {v : Fin m → ℝ} (hv : v ≠ 0) :
    0 < √(v ⬝ᵥ S *ᵥ v) :=
  Real.sqrt_pos.2 (by simpa using hS.dotProduct_mulVec_pos hv)

theorem sqrt_form_smul (S : Matrix (Fin m) (Fin m) ℝ) (r : ℝ) (v : Fin m → ℝ) :
    √((r • v) ⬝ᵥ S *ᵥ (r • v)) = |r| * √(v ⬝ᵥ S *ᵥ v) := by
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Real.sqrt_mul (mul_self_nonneg r), Real.sqrt_mul_self_eq_abs]

variable {X : Type*} [TopologicalSpace X] {S : X → Matrix (Fin m) (Fin m) ℝ}

/-- The norms of a continuous family of forms are continuous. -/
theorem continuous_sqrt_form (hS : Continuous S) :
    Continuous fun p : X × (Fin m → ℝ) => √(p.2 ⬝ᵥ S p.1 *ᵥ p.2) :=
  (continuous_snd.dotProduct ((hS.comp continuous_fst).matrix_mulVec continuous_snd)).sqrt

/-- On a compact set a continuous family of positive definite forms is comparable with the standard
one. -/
theorem exists_form_bounds (hS : Continuous S) (hpos : ∀ x, (S x).PosDef) {K : Set X}
    (hK : IsCompact K) : ∃ a, 0 < a ∧ ∀ x ∈ K, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖v‖ ^ 2 ≤ a * (v.ofLp ⬝ᵥ S x *ᵥ v.ofLp) ∧ v.ofLp ⬝ᵥ S x *ᵥ v.ofLp ≤ a * ‖v‖ ^ 2 := by
  obtain ⟨a, ha0, ha⟩ := exists_norm_bounds
    (N := fun x (v : EuclideanSpace ℝ (Fin m)) => √(v.ofLp ⬝ᵥ S x *ᵥ v.ofLp))
    ((continuous_sqrt_form hS).comp
      (continuous_fst.prodMk ((PiLp.continuous_ofLp 2 _).comp continuous_snd)))
    (fun x v hv => sqrt_form_pos (hpos x) fun h => hv (WithLp.ofLp_injective 2 h))
    (fun x r v => sqrt_form_smul _ _ _) hK
  refine ⟨a ^ 2, by positivity, fun x hx v => ?_⟩
  have h0 : 0 ≤ v.ofLp ⬝ᵥ S x *ᵥ v.ofLp := by
    simpa using (hpos x).posSemidef.dotProduct_mulVec_nonneg v.ofLp
  have h1 := Real.sq_sqrt h0
  obtain ⟨h2, h3⟩ := ha x hx v
  rw [← h1, ← mul_pow, ← mul_pow]
  exact ⟨pow_le_pow_left₀ (norm_nonneg v) h2 2, pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2⟩

end Form

/-- A group `Γ` acting on a space by homeomorphisms that commute with a flow, and a compact set
whose translates cover the space and meet it only finitely often. -/
structure CocompactFlow (Γ X : Type*) [Group Γ] [TopologicalSpace X] where
  /-- The action of `Γ`. -/
  hol : Γ →* X ≃ₜ X
  /-- The flow. -/
  flow : Flow ℝ X
  /-- The compact set. -/
  core : Set X
  flow_hol : ∀ t γ x, flow t (hol γ x) = hol γ (flow t x)
  isCompact_core : IsCompact core
  exists_mem_interior : ∀ x, ∃ γ, (hol γ).symm x ∈ interior core
  finite_return : {γ | ∃ x ∈ core, (hol γ).symm x ∈ core}.Finite

namespace CocompactFlow

variable {Γ X : Type*} [Group Γ] [TopologicalSpace X] (D : CocompactFlow Γ X)

/-- The same action with the flow reversed. -/
def rev : CocompactFlow Γ X :=
  { D with
    flow := D.flow.reverse
    flow_hol := fun t => D.flow_hol (-t) }

/-- The translate of the core by `γ`. -/
def tile (γ : Γ) : Set X := (D.hol γ).symm ⁻¹' D.core

theorem mem_tile_one {x : X} : x ∈ D.tile 1 ↔ x ∈ D.core := by
  rw [tile, map_one]
  rfl

theorem hol_mem_tile {γ δ : Γ} {x : X} : D.hol δ x ∈ D.tile (δ * γ) ↔ x ∈ D.tile γ := by
  have h : (D.hol (δ * γ)).symm (D.hol δ x) = (D.hol γ).symm x := by
    rw [map_mul]
    exact congrArg (D.hol γ).symm ((D.hol δ).symm_apply_apply x)
  rw [tile, tile, Set.mem_preimage, Set.mem_preimage, h]

theorem symm_mem_tile {γ δ : Γ} {x : X} : (D.hol δ).symm x ∈ D.tile (δ⁻¹ * γ) ↔ x ∈ D.tile γ := by
  have h := D.hol_mem_tile (γ := γ) (δ := δ⁻¹) (x := x)
  rwa [map_inv] at h

theorem exists_mem_tile (x : X) : ∃ γ, x ∈ D.tile γ :=
  (D.exists_mem_interior x).imp fun _ h => interior_subset (s := D.core) h

theorem symm_flow (t : ℝ) (γ : Γ) (x : X) :
    (D.hol γ).symm (D.flow t x) = D.flow t ((D.hol γ).symm x) := by
  rw [Homeomorph.symm_apply_eq, ← D.flow_hol, Homeomorph.apply_symm_apply]

/-- A compact set is covered by finitely many translates of the core. -/
theorem exists_finset_cover {K : Set X} (hK : IsCompact K) :
    ∃ s : Finset Γ, ∀ x ∈ K, ∃ γ ∈ s, x ∈ D.tile γ := by
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun γ : Γ => (D.hol γ).symm ⁻¹' interior D.core)
    (fun γ => isOpen_interior.preimage (D.hol γ).symm.continuous)
    fun x _ => Set.mem_iUnion.2 (D.exists_mem_interior x)
  refine ⟨s, fun x hx => ?_⟩
  obtain ⟨γ, hγ, h⟩ := Set.mem_iUnion₂.1 (hs hx)
  exact ⟨γ, hγ, interior_subset (s := D.core) h⟩

/-- Only finitely many elements carry a point of one compact set into another. -/
theorem finite_setOf_mem {K L : Set X} (hK : IsCompact K) (hL : IsCompact L) :
    {γ | ∃ x ∈ K, (D.hol γ).symm x ∈ L}.Finite := by
  obtain ⟨s, hs⟩ := D.exists_finset_cover hK
  obtain ⟨t, ht⟩ := D.exists_finset_cover hL
  refine ((s.finite_toSet.prod t.finite_toSet).biUnion fun p _ =>
    D.finite_return.image fun γ => p.1 * γ * p.2⁻¹).subset ?_
  rintro γ ⟨x, hx, hγ⟩
  obtain ⟨α, hα, h1⟩ := hs x hx
  obtain ⟨β, hβ, h2⟩ := ht _ hγ
  refine Set.mem_biUnion (Set.mk_mem_prod (Finset.mem_coe.2 hα) (Finset.mem_coe.2 hβ))
    ⟨α⁻¹ * γ * β, ⟨_, h1, ?_⟩, by simp only; group⟩
  have h3 := D.symm_mem_tile (γ := γ * β) (δ := γ) (x := x)
  rw [inv_mul_cancel_left] at h3
  rw [mul_assoc]
  exact D.symm_mem_tile.2 (h3.1 h2)

/-- In bounded time the flow carries the core into finitely many of its translates. -/
theorem finite_setOf_flow_mem (T : ℝ) :
    {γ | ∃ x ∈ D.core, ∃ t ∈ Set.Icc 0 T, D.flow t x ∈ D.tile γ}.Finite := by
  refine (D.finite_setOf_mem (((isCompact_Icc (a := 0) (b := T)).prod D.isCompact_core).image
    D.flow.cont') D.isCompact_core).subset ?_
  rintro γ ⟨x, hx, t, ht, hγ⟩
  exact ⟨_, ⟨(t, x), ⟨ht, hx⟩, rfl⟩, hγ⟩

end CocompactFlow

/-- A cocompact flow with a representation of the group by matrices, that is, a flat bundle. -/
structure CodedFlow (Γ X : Type*) [Group Γ] [TopologicalSpace X] (m : ℕ) extends
    CocompactFlow Γ X where
  /-- The matrices. -/
  mat : Γ →* GL (Fin m) ℝ

namespace CodedFlow

variable {Γ X : Type*} [Group Γ] [TopologicalSpace X] {m : ℕ} (D : CodedFlow Γ X m)

/-- **An invariant metric** on the flat bundle: positive definite forms that depend continuously on
the point and are carried to each other by the matrices. -/
theorem exists_form [RegularSpace X] [LocallyCompactSpace X] :
    ∃ S : X → Matrix (Fin m) (Fin m) ℝ, Continuous S ∧ (∀ x, (S x).PosDef) ∧
      ∀ γ x, (D.mat γ).valᵀ * S (D.hol γ x) * (D.mat γ).val = S x := by
  obtain ⟨f, hf1, -, hfc, hf⟩ := exists_continuous_one_zero_of_isCompact D.isCompact_core
    isClosed_empty (Set.disjoint_empty _)
  set T : Γ → X → Matrix (Fin m) (Fin m) ℝ := fun γ x =>
    f ((D.hol γ).symm x) • ((D.mat γ)⁻¹.valᵀ * (D.mat γ)⁻¹.val) with hT
  have hsupp : ∀ γ x, T γ x ≠ 0 → (D.hol γ).symm x ∈ tsupport f := fun γ x h =>
    subset_tsupport f (show f _ ≠ 0 from fun h0 => h (by rw [hT]; simp only [h0, zero_smul]))
  have hfin : ∀ x, (Function.support fun γ => T γ x).Finite := fun x =>
    (D.finite_setOf_mem (isCompact_singleton (x := x)) hfc).subset fun γ hγ =>
      ⟨x, rfl, hsupp γ x hγ⟩
  have hloc : LocallyFinite fun γ => Function.support (T γ) := fun x => by
    obtain ⟨N, hN, hxN⟩ := exists_compact_mem_nhds x
    exact ⟨N, hxN, (D.finite_setOf_mem hN hfc).subset fun γ ⟨y, hy, hyN⟩ => ⟨y, hyN, hsupp γ y hy⟩⟩
  refine ⟨fun x => ∑ᶠ γ, T γ x, continuous_finsum (fun γ => ?_) hloc, fun x => ?_, fun δ x => ?_⟩
  · exact (f.continuous.comp (D.hol γ).symm.continuous).smul continuous_const
  · classical
    obtain ⟨γ₀, hγ₀⟩ := D.exists_mem_interior x
    have hsemi : ∀ γ, (T γ x).PosSemidef := fun γ => by
      refine PosSemidef.smul ?_ (hf _).1
      rw [← conjTranspose_eq_transpose_of_trivial]
      exact posSemidef_conjTranspose_mul_self _
    have hpos : (T γ₀ x).PosDef := by
      have h1 : f ((D.hol γ₀).symm x) = 1 := hf1 (interior_subset hγ₀)
      simp only [hT, h1, one_smul]
      rw [← conjTranspose_eq_transpose_of_trivial]
      exact PosDef.conjTranspose_mul_self _
        (mulVec_injective_iff_isUnit.2 (D.mat γ₀)⁻¹.isUnit)
    have h2 : (Function.support fun γ => T γ x) ⊆ ↑(insert γ₀ (hfin x).toFinset) := by
      rw [Finset.coe_insert, Set.Finite.coe_toFinset]
      exact Set.subset_insert _ _
    show (∑ᶠ γ, T γ x).PosDef
    rw [finsum_eq_sum_of_support_subset _ h2,
      ← Finset.add_sum_erase _ _ (Finset.mem_insert_self γ₀ _)]
    exact hpos.add_posSemidef (posSemidef_sum _ fun γ _ => hsemi γ)
  · have h1 := ((AddMonoidHom.mulRight (D.mat δ).val).comp
      (AddMonoidHom.mulLeft (D.mat δ).valᵀ)).map_finsum (hfin (D.hol δ x))
    have h2 : ∀ γ, ((D.hol δ)⁻¹ * D.hol γ).symm x = (D.hol γ).symm (D.hol δ x) := fun _ => rfl
    refine h1.trans (Eq.trans (finsum_congr fun γ => ?_)
      (finsum_comp_equiv (Equiv.mulLeft δ⁻¹) (f := fun γ => T γ x)))
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_mulRight, AddMonoidHom.coe_mulLeft, hT,
      Equiv.coe_mulLeft, h2, map_mul, map_inv, _root_.mul_inv_rev, _root_.inv_inv, Units.val_mul,
      transpose_mul, Matrix.mul_smul, Matrix.smul_mul, mul_assoc]

end CodedFlow

end FurtherNotions.Anosov
