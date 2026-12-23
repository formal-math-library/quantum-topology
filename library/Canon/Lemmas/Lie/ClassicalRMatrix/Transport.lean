import Canon.Lemmas.Lie.ClassicalRMatrix.RootSubalgebraEquiv
import Canon.Lemmas.Lie.ClassicalRMatrix.TripleRoots

/-!
# Transport of root vectors along a Belavin-Drinfeld triple

An isometric triple is induced by an isomorphism of the subalgebras of its two sets of simple
roots, with prescribed values on simple root vectors. It carries each root space to the root space
of the image and keeps the Killing form on opposite root spaces. Root vectors adapted to such an
isomorphism exist, with any multiple of the Killing form for the normalisation.

## Main results

* `LieAlgebra.BelavinDrinfeldTriple.exists_isTransport`: the isomorphism.
* `LieAlgebra.BelavinDrinfeldTriple.IsTransport.exists_isNormalisedRootVectors`: adapted vectors.
-/

noncomputable section

open Module LieModule
open LieAlgebra.IsKilling LieAlgebra.BelavinDrinfeld

namespace LieAlgebra.IsKilling

variable {K g : Type*} [Field K] [CharZero K] [LieRing g] [LieAlgebra K g] [FiniteDimensional K g]
  [IsKilling K g] {H : LieSubalgebra K g} [H.IsCartanSubalgebra]
  [IsTriangularizable K H g]

omit [CharZero K] in
/-- A nonzero root vector has a partner in the opposite root space. -/
theorem exists_mem_rootSpace_neg_killingForm_eq_one {α : H → K} {z : g}
    (hz : z ∈ rootSpace H α) (hz0 : z ≠ 0) :
    ∃ w ∈ rootSpace H (-α), killingForm K g z w = 1 := by
  obtain ⟨w, hw, hzw⟩ : ∃ w ∈ rootSpace H (-α), killingForm K g z w ≠ 0 := by
    contrapose! hz0
    simpa using mem_ker_killingForm_of_mem_rootSpace_of_forall_rootSpace_neg K g H hz hz0
  exact ⟨(killingForm K g z w)⁻¹ • w, Submodule.smul_mem _ _ hw, by simp [hzw]⟩

/-- The bracket of vectors of opposite roots. -/
theorem lie_root_root_neg {k : H.root} {z w : g} (hz : z ∈ rootSpace H k.1)
    (hw : w ∈ rootSpace H (-(k.1 : H → K))) :
    ⁅z, w⁆ = killingForm K g z w • ((cartanEquivDual H).symm ((rootSystem H).root k) : g) :=
  lie_eq_killingForm_smul_of_mem_rootSpace_of_mem_rootSpace_neg hz hw

/-- The element of a root in the Cartan subalgebra is a multiple of the coroot. -/
theorem cartanEquivDual_symm_root (k : H.root) :
    (cartanEquivDual H).symm ((rootSystem H).root k) =
      ((rootSystem H).root k ((cartanEquivDual H).symm ((rootSystem H).root k)) / 2) •
        coroot k.1 := by
  have h : (rootSystem H).root k ((cartanEquivDual H).symm ((rootSystem H).root k)) ≠ 0 :=
    root_apply_cartanEquivDual_symm_ne_zero (H.isNonZero_coe_root k)
  rw [coroot, ← Nat.cast_smul_eq_nsmul K, smul_smul, smul_smul]
  change _ = (_ * ((rootSystem H).root k
      ((cartanEquivDual H).symm ((rootSystem H).root k)))⁻¹ : K) •
    (cartanEquivDual H).symm ((rootSystem H).root k)
  have hone : (rootSystem H).root k ((cartanEquivDual H).symm ((rootSystem H).root k)) / 2 *
      ((2 : ℕ) : K) * ((rootSystem H).root k
        ((cartanEquivDual H).symm ((rootSystem H).root k)))⁻¹ = 1 := by
    push_cast
    field_simp
  rw [hone, one_smul]

end LieAlgebra.IsKilling

namespace LieAlgebra.BelavinDrinfeldTriple

variable {K g : Type*} [Field K] [CharZero K] [LieRing g] [LieAlgebra K g] [FiniteDimensional K g]
  [IsKilling K g] {H : LieSubalgebra K g} [H.IsCartanSubalgebra]
  [IsTriangularizable K H g] {base : (rootSystem H).Base}
  {Φ : LinearMap.BilinForm K (Dual K H)} (T : BelavinDrinfeldTriple Φ (simpleRoot base))

/-- The bijection keeps the products of simple roots for the Killing form. -/
def IsIsometric : Prop :=
  ∀ i j : T.source,
    simpleRoot base (T.map i) ((cartanEquivDual H).symm (simpleRoot base (T.map j))) =
      simpleRoot base i ((cartanEquivDual H).symm (simpleRoot base j))

/-- An isomorphism of the two subalgebras inducing the triple. -/
structure IsTransport (θ : rootSubalgebra (simpleRoot base) T.source ≃ₗ⁅K⁆
    rootSubalgebra (simpleRoot base) T.target) : Prop where
  map_cartan : ∀ μ ν : Dual K H, T.Maps μ ν →
    ∀ z : rootSubalgebra (simpleRoot base) T.source, (z : g) = (cartanEquivDual H).symm μ →
      (θ z : g) = (cartanEquivDual H).symm ν
  map_root : ∀ (k : H.root) (y : Dual K H), T.Maps ((rootSystem H).root k) y →
    ∀ z ∈ rootSpace H k.1, ∃ hz : z ∈ rootSubalgebra (simpleRoot base) T.source,
      (θ ⟨z, hz⟩ : g) ∈ rootSpace H (y : H → K)

variable {T}

/-- An isometric bijection keeps the Cartan integers. -/
theorem IsIsometric.cartanMatrix_map (hT : T.IsIsometric) (i j : T.source) :
    base.cartanMatrix (T.map i) (T.map j) = base.cartanMatrix i j := by
  apply Int.cast_injective (α := K)
  have key : ∀ γ δ : base.support, ((base.cartanMatrix γ δ : ℤ) : K) =
      2 * (simpleRoot base δ ((cartanEquivDual H).symm (simpleRoot base δ)))⁻¹ *
        simpleRoot base γ ((cartanEquivDual H).symm (simpleRoot base δ)) := by
    intro γ δ
    have h : ((base.cartanMatrix γ δ : ℤ) : K) = γ.1.1 (coroot δ.1.1) := by
      simpa using base.algebraMap_cartanMatrixIn_apply ℤ γ δ
    rw [h, coroot, ← Nat.cast_smul_eq_nsmul K, smul_smul]
    simp [simpleRoot]
  rw [key, key, hT, hT]

variable (T) in
theorem rootSpace_le_source (γ : T.source) {z : g}
    (hz : z ∈ rootSpace H γ.1.1.1 ∨ z ∈ rootSpace H (-(γ.1.1.1 : H → K))) :
    z ∈ rootSubalgebra (simpleRoot base) T.source :=
  LieSubalgebra.subset_lieSpan (Set.mem_iUnion₂.mpr ⟨γ.1, γ.2, hz⟩)

variable (T) in
/-- The element of a form in the domain lies in the first subalgebra. -/
theorem cartanEquivDual_symm_mem {μ ν : Dual K H} (h : T.Maps μ ν) :
    ((cartanEquivDual H).symm μ : g) ∈ rootSubalgebra (simpleRoot base) T.source := by
  obtain ⟨c, rfl, -⟩ := h
  rw [map_sum, Submodule.coe_sum]
  refine sum_mem fun γ _ ↦ ?_
  rw [← Int.cast_smul_eq_zsmul K (c γ), map_smul, SetLike.val_smul]
  refine LieSubalgebra.smul_mem _ _ ?_
  obtain ⟨z, hz, hz0⟩ := γ.1.1.1.exists_ne_zero
  obtain ⟨w, hw, hzw⟩ := exists_mem_rootSpace_neg_killingForm_eq_one hz hz0
  have := lie_root_root_neg (k := γ.1.1) hz hw
  rw [hzw, one_smul] at this
  rw [simpleRoot, ← this]
  exact (rootSubalgebra (simpleRoot base) T.source).lie_mem
    (T.rootSpace_le_source γ (Or.inl hz)) (T.rootSpace_le_source γ (Or.inr hw))

/-- An isomorphism maps the root space of a sum of roots according to those of the summands. -/
theorem map_rootSpace_add {θ : rootSubalgebra (simpleRoot base) T.source ≃ₗ⁅K⁆
    rootSubalgebra (simpleRoot base) T.target} {i j k : H.root}
    (hk : (k.1 : H → K) = i.1 + j.1) {y₁ y₂ y : H → K} (hy : y = y₁ + y₂)
    (hi : ∀ z ∈ rootSpace H i.1, ∃ hz : z ∈ rootSubalgebra (simpleRoot base) T.source,
      (θ ⟨z, hz⟩ : g) ∈ rootSpace H y₁)
    (hj : ∀ z ∈ rootSpace H j.1, ∃ hz : z ∈ rootSubalgebra (simpleRoot base) T.source,
      (θ ⟨z, hz⟩ : g) ∈ rootSpace H y₂) :
    ∀ z ∈ rootSpace H k.1, ∃ hz : z ∈ rootSubalgebra (simpleRoot base) T.source,
      (θ ⟨z, hz⟩ : g) ∈ rootSpace H y := by
  intro z hz
  obtain ⟨u, hu, v, hv, huv⟩ := exists_lie_ne_zero_of_add (H.isNonZero_coe_root i) (β := j.1) hk
  have hmem : ⁅u, v⁆ ∈ rootSpace H k.1 := by
    rw [hk]
    exact lie_mem_genWeightSpace_of_mem_genWeightSpace hu hv
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_mem_rootSpace (H.isNonZero_coe_root k) hmem huv hz
  obtain ⟨huS, huθ⟩ := hi u hu
  obtain ⟨hvS, hvθ⟩ := hj v hv
  refine ⟨(rootSubalgebra (simpleRoot base) T.source).smul_mem c
    ((rootSubalgebra (simpleRoot base) T.source).lie_mem huS hvS), ?_⟩
  have h : θ ⟨c • ⁅u, v⁆, (rootSubalgebra (simpleRoot base) T.source).smul_mem c
      ((rootSubalgebra (simpleRoot base) T.source).lie_mem huS hvS)⟩ =
        c • ⁅θ ⟨u, huS⟩, θ ⟨v, hvS⟩⁆ := by
    rw [← LieEquiv.map_lie, ← map_smul]
    rfl
  rw [h, SetLike.val_smul, LieSubalgebra.coe_bracket, hy]
  exact Submodule.smul_mem _ c (lie_mem_genWeightSpace_of_mem_genWeightSpace huθ hvθ)

/-- An isomorphism that is right on the simple root spaces and their opposites is right on all
root spaces of the domain. -/
theorem map_rootSpace {θ : rootSubalgebra (simpleRoot base) T.source ≃ₗ⁅K⁆
    rootSubalgebra (simpleRoot base) T.target}
    (hpos : ∀ γ : T.source, ∀ z ∈ rootSpace H γ.1.1.1,
      ∃ hz : z ∈ rootSubalgebra (simpleRoot base) T.source,
        (θ ⟨z, hz⟩ : g) ∈ rootSpace H (T.map γ).1.1.1)
    (hneg : ∀ γ : T.source, ∀ z ∈ rootSpace H (-(γ.1.1.1 : H → K)),
      ∃ hz : z ∈ rootSubalgebra (simpleRoot base) T.source,
        (θ ⟨z, hz⟩ : g) ∈ rootSpace H (-((T.map γ).1.1.1 : H → K)))
    (k : H.root) (y : Dual K H) (h : T.Maps ((rootSystem H).root k) y) :
    ∀ z ∈ rootSpace H k.1, ∃ hz : z ∈ rootSubalgebra (simpleRoot base) T.source,
      (θ ⟨z, hz⟩ : g) ∈ rootSpace H (y : H → K) := by
  let := (rootSystem H).indexNeg
  have hn : ∀ k : H.root, ((-k : H.root).1 : H → K) = -(k.1 : H → K) := fun k ↦
    congrArg DFunLike.coe (root_neg k)
  have hmain : ∀ k : H.root, base.IsPos k → ∀ y, T.Maps ((rootSystem H).root k) y →
      (∀ z ∈ rootSpace H k.1, ∃ hz : z ∈ rootSubalgebra (simpleRoot base) T.source,
        (θ ⟨z, hz⟩ : g) ∈ rootSpace H (y : H → K)) ∧
        ∀ z ∈ rootSpace H (-k : H.root).1, ∃ hz : z ∈ rootSubalgebra (simpleRoot base) T.source,
          (θ ⟨z, hz⟩ : g) ∈ rootSpace H (-(y : H → K)) := by
    intro k hk
    refine (hk.induction_on_add (p := fun k ↦ base.IsPos k ∧ ∀ y,
      T.Maps ((rootSystem H).root k) y →
      (∀ z ∈ rootSpace H k.1, ∃ hz : z ∈ rootSubalgebra (simpleRoot base) T.source,
        (θ ⟨z, hz⟩ : g) ∈ rootSpace H (y : H → K)) ∧
        ∀ z ∈ rootSpace H (-k : H.root).1, ∃ hz : z ∈ rootSubalgebra (simpleRoot base) T.source,
          (θ ⟨z, hz⟩ : g) ∈ rootSpace H (-(y : H → K))) ?_ ?_).2
    · intro k hk
      refine ⟨RootPairing.Base.isPos_of_mem_support hk, fun y h ↦ ?_⟩
      obtain ⟨c, -, -, -, -, hoff, -⟩ := T.maps_repr h
      have hks : (⟨k, hk⟩ : base.support) ∈ T.source := by
        by_contra hks
        have h0 := hoff _ hks
        rw [show (rootSystem H).root k = (rootSystem H).root ((⟨k, hk⟩ : base.support) : H.root)
          from rfl, base.toWeightBasis_repr_root, Finsupp.single_eq_same] at h0
        exact one_ne_zero h0
      obtain rfl := T.maps_right_unique h (T.maps_simple ⟨_, hks⟩)
      exact ⟨hpos ⟨_, hks⟩, fun z hz ↦ hneg ⟨_, hks⟩ z (by rwa [hn] at hz)⟩
    · intro i j k hk ⟨hi, hip⟩ hj
      refine ⟨hi.add (RootPairing.Base.isPos_of_mem_support hj) hk, fun y h ↦ ?_⟩
      obtain ⟨hjs, hiy⟩ := T.maps_split hk hi hj h
      obtain ⟨hi1, hi2⟩ := hip _ hiy
      have hy : (y : H → K) = ((y - simpleRoot base (T.map ⟨_, hjs⟩) : Dual K H) : H → K) +
          ((T.map ⟨_, hjs⟩).1.1.1 : H → K) := by
        funext t
        simp [simpleRoot]
      have hk' : (k.1 : H → K) = i.1 + j.1 := by
        funext t
        simpa using LinearMap.congr_fun hk t
      refine ⟨map_rootSpace_add hk' hy hi1 (hpos ⟨_, hjs⟩),
        map_rootSpace_add (i := -i) (j := -j) (by rw [hn, hn, hn, hk', neg_add])
          (by rw [hy, neg_add]) hi2
          fun z hz ↦ hneg ⟨_, hjs⟩ z (by rwa [hn] at hz)⟩
  intro z hz
  rcases RootPairing.Base.IsPos.or_neg base k with hk | hk
  · exact (hmain k hk y h).1 z hz
  · have h' : T.Maps ((rootSystem H).root (-k)) (-y) := by rw [root_neg]; exact T.maps_neg h
    obtain ⟨hzS, hzθ⟩ := (hmain (-k) hk _ h').2 z (by rw [hn, hn, neg_neg]; exact hz)
    exact ⟨hzS, by simpa using hzθ⟩

/-- An isomorphism that is right on the simple coroots is right on the elements of the forms in
the domain. -/
theorem map_cartanEquivDual {θ : rootSubalgebra (simpleRoot base) T.source ≃ₗ⁅K⁆
    rootSubalgebra (simpleRoot base) T.target} (hT : T.IsIsometric)
    (hθh : ∀ i : T.source, ∀ z : rootSubalgebra (simpleRoot base) T.source,
      (z : g) = (coroot i.1.1.1 : g) → (θ z : g) = (coroot (T.map i).1.1.1 : g))
    (μ ν : Dual K H) (h : T.Maps μ ν) (z : rootSubalgebra (simpleRoot base) T.source)
    (hz : (z : g) = (cartanEquivDual H).symm μ) : (θ z : g) = (cartanEquivDual H).symm ν := by
  obtain ⟨c, rfl, rfl⟩ := h
  have hmem : ∀ i : T.source, ((cartanEquivDual H).symm (simpleRoot base i) : g) ∈
      rootSubalgebra (simpleRoot base) T.source :=
    fun i ↦ T.cartanEquivDual_symm_mem (T.maps_simple i)
  have hone : ∀ i, (θ ⟨_, hmem i⟩ : g) =
      (cartanEquivDual H).symm (simpleRoot base (T.map i)) := by
    intro i
    set a := simpleRoot base i ((cartanEquivDual H).symm (simpleRoot base i)) / 2 with ha
    have hh : ((cartanEquivDual H).symm (simpleRoot base i) : g) = a • (coroot i.1.1.1 : g) :=
      congrArg Subtype.val (cartanEquivDual_symm_root i.1.1)
    have hco : (coroot i.1.1.1 : g) ∈ rootSubalgebra (simpleRoot base) T.source := by
      have ha0 : a ≠ 0 := div_ne_zero
        (root_apply_cartanEquivDual_symm_ne_zero (H.isNonZero_coe_root i.1.1)) two_ne_zero
      have h1 := hmem i
      rw [hh] at h1
      have h2 := (rootSubalgebra (simpleRoot base) T.source).smul_mem a⁻¹ h1
      rwa [smul_smul, inv_mul_cancel₀ ha0, one_smul] at h2
    have hh' : ((cartanEquivDual H).symm (simpleRoot base (T.map i)) : g) =
        a • (coroot (T.map i).1.1.1 : g) := by
      rw [ha, ← hT i i]
      exact congrArg Subtype.val (cartanEquivDual_symm_root (T.map i).1.1)
    rw [show (⟨_, hmem i⟩ : rootSubalgebra (simpleRoot base) T.source) = a • ⟨_, hco⟩ from
      Subtype.ext hh, map_smul, SetLike.val_smul,
      hθh i ⟨_, hco⟩ rfl, hh']
  have hzS : z = ∑ i, (c i : K) • (⟨_, hmem i⟩ : rootSubalgebra (simpleRoot base) T.source) := by
    refine Subtype.ext (hz.trans ?_)
    change ((cartanEquivDual H).symm (∑ i, c i • simpleRoot base i) : g) =
      (rootSubalgebra (simpleRoot base) T.source).incl
        (∑ i, (c i : K) • (⟨_, hmem i⟩ : rootSubalgebra (simpleRoot base) T.source))
    rw [map_sum, map_sum, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Int.cast_smul_eq_zsmul K (c i), map_smul, map_smul]; rfl
  rw [hzS]
  change (rootSubalgebra (simpleRoot base) T.target).incl (θ (∑ i, (c i : K) • ⟨_, hmem i⟩)) = _
  rw [map_sum, map_sum, map_sum, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Int.cast_smul_eq_zsmul K (c i), map_smul, map_smul, map_smul, SetLike.val_smul]
  exact congrArg _ (hone i)

/-- An isomorphism with a nonzero value on a simple root vector is right on its root space. -/
theorem map_simple_rootSpace {θ : rootSubalgebra (simpleRoot base) T.source ≃ₗ⁅K⁆
    rootSubalgebra (simpleRoot base) T.target} {γ : T.source} {u u' : g}
    (hu : u ∈ rootSpace H γ.1.1.1) (hu0 : u ≠ 0) (hu' : u' ∈ rootSpace H (T.map γ).1.1.1)
    (hθu : ∀ hS : u ∈ rootSubalgebra (simpleRoot base) T.source, (θ ⟨u, hS⟩ : g) = u')
    {z : g} (hz : z ∈ rootSpace H γ.1.1.1) :
    ∃ hS : z ∈ rootSubalgebra (simpleRoot base) T.source,
      (θ ⟨z, hS⟩ : g) ∈ rootSpace H (T.map γ).1.1.1 := by
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_mem_rootSpace (H.isNonZero_coe_root γ.1.1) hu hu0 hz
  have hS := T.rootSpace_le_source γ (Or.inl hu)
  refine ⟨(rootSubalgebra (simpleRoot base) T.source).smul_mem c hS, ?_⟩
  have h1 : θ ⟨c • u, (rootSubalgebra (simpleRoot base) T.source).smul_mem c hS⟩ =
      c • θ ⟨u, hS⟩ := map_smul θ c ⟨u, hS⟩
  rw [h1, SetLike.val_smul, hθu hS]
  exact Submodule.smul_mem _ c hu'

/-- An isometric triple is induced by an isomorphism with prescribed values on simple root
vectors. -/
theorem exists_isTransport (hT : T.IsIsometric) (x x' : T.source → g)
    (hx : ∀ i : T.source, x i ∈ rootSpace H i.1.1.1) (hx0 : ∀ i, x i ≠ 0)
    (hx' : ∀ i : T.source, x' i ∈ rootSpace H (T.map i).1.1.1) (hx'0 : ∀ i, x' i ≠ 0) :
    ∃ θ, T.IsTransport θ ∧ ∀ (i : T.source) (hi : x i ∈ rootSubalgebra (simpleRoot base) T.source),
      (θ ⟨x i, hi⟩ : g) = x' i := by
  obtain ⟨θ, hθx, hθh, hθf⟩ := exists_lieEquiv_rootSubalgebra (base := base) T.map
    hT.cartanMatrix_map x x' hx hx0 hx' hx'0
  have hval : ∀ (i : T.source) (hi : x i ∈ rootSubalgebra (simpleRoot base) T.source),
      (θ ⟨x i, hi⟩ : g) = x' i := fun i hi ↦ hθx i ⟨x i, hi⟩ rfl
  refine ⟨θ, ⟨map_cartanEquivDual hT hθh, map_rootSpace
    (fun γ z hz ↦ map_simple_rootSpace (hx γ) (hx0 γ) (hx' γ) (hval γ) hz) fun γ z hz ↦ ?_⟩, hval⟩
  exact ⟨T.rootSpace_le_source γ (Or.inr hz),
    hθf γ ⟨z, T.rootSpace_le_source γ (Or.inr hz)⟩ hz⟩

namespace IsTransport

variable {θ : rootSubalgebra (simpleRoot base) T.source ≃ₗ⁅K⁆
  rootSubalgebra (simpleRoot base) T.target} (hθ : T.IsTransport θ)
include hθ

/-- The image of a root is a root, of the same sign. -/
theorem exists_root {k : H.root} {y : Dual K H} (h : T.Maps ((rootSystem H).root k) y) :
    ∃ k' : H.root, (rootSystem H).root k' = y ∧ (base.IsPos k ↔ base.IsPos k') := by
  obtain ⟨z, hz, hz0⟩ := k.1.exists_ne_zero
  obtain ⟨hzS, hzy⟩ := hθ.map_root k y h z hz
  have hne : (θ ⟨z, hzS⟩ : g) ≠ 0 := fun e ↦ hz0 (congrArg Subtype.val
    (θ.toLinearEquiv.map_eq_zero_iff.mp (Subtype.ext e)))
  have hy0 : y ≠ 0 := fun e ↦ (rootSystem H).ne_zero k (T.maps_left_unique (e ▸ h) T.maps_zero)
  have hbot : LieModule.genWeightSpace g (y : H → K) ≠ ⊥ := fun e ↦ hne (by
    have := hzy
    rw [show rootSpace H (y : H → K) = ⊥ from e] at this
    simpa using this)
  let χ : Weight K H g := ⟨_, hbot⟩
  have hχ : χ.IsNonZero := fun e ↦ hy0 (DFunLike.coe_injective e)
  let k' : H.root := ⟨χ, by simpa [LieSubalgebra.root] using hχ⟩
  have hk' : (rootSystem H).root k' = y := DFunLike.coe_injective rfl
  exact ⟨k', hk', T.isPos_iff_of_maps (hk'.symm ▸ h)⟩

/-- A form sent to a root is a root. -/
theorem exists_root_to {k : H.root} {x : Dual K H} (h : T.Maps x ((rootSystem H).root k)) :
    ∃ k₀ : H.root, (rootSystem H).root k₀ = x := by
  let := (rootSystem H).indexNeg
  have hmain : ∀ k : H.root, base.IsPos k → ∀ x, T.Maps x ((rootSystem H).root k) →
      ∃ k₀ : H.root, (rootSystem H).root k₀ = x := by
    intro k hk
    refine (hk.induction_on_add (p := fun k ↦ base.IsPos k ∧ ∀ x,
      T.Maps x ((rootSystem H).root k) → ∃ k₀ : H.root, (rootSystem H).root k₀ = x) ?_ ?_).2
    · intro k hk
      refine ⟨RootPairing.Base.isPos_of_mem_support hk, fun x h ↦ ?_⟩
      obtain ⟨c, -, -, -, -, -, hoff⟩ := T.maps_repr h
      have hkt : (⟨k, hk⟩ : base.support) ∈ T.target := by
        by_contra hkt
        have h0 := hoff _ hkt
        rw [show (rootSystem H).root k = (rootSystem H).root ((⟨k, hk⟩ : base.support) : H.root)
          from rfl, base.toWeightBasis_repr_root, Finsupp.single_eq_same] at h0
        exact one_ne_zero h0
      obtain ⟨γ, hγ⟩ := T.map.surjective ⟨_, hkt⟩
      refine ⟨γ.1.1, T.maps_left_unique ?_ h⟩
      have := T.maps_simple γ
      rwa [hγ] at this
    · intro i j k hk ⟨hi, hip⟩ hj
      refine ⟨hi.add (RootPairing.Base.isPos_of_mem_support hj) hk, fun x h ↦ ?_⟩
      obtain ⟨γ, hγ, hiy⟩ := T.maps_split_to hk hi hj h
      obtain ⟨i₀, hi₀⟩ := hip _ hiy
      obtain ⟨u, hu, hu0⟩ := i₀.1.exists_ne_zero
      obtain ⟨v, hv, hv0⟩ := γ.1.1.1.exists_ne_zero
      obtain ⟨huS, huθ⟩ := hθ.map_root i₀ _ (hi₀ ▸ hiy) u hu
      obtain ⟨hvS, hvθ⟩ := hθ.map_root γ.1.1 _ (T.maps_simple γ) v hv
      rw [hγ] at hvθ
      -- the bracket of the preimages is not zero
      have hne : ∀ w (hw : w ∈ rootSubalgebra (simpleRoot base) T.source), w ≠ 0 →
          (θ ⟨w, hw⟩ : g) ≠ 0 := fun w hw hw0 e ↦ hw0 (congrArg Subtype.val
            (θ.toLinearEquiv.map_eq_zero_iff.mp (Subtype.ext e)))
      have hk' : (k.1 : H → K) = i.1 + j.1 := by
        funext t
        simpa using LinearMap.congr_fun hk t
      have hne2 : ⁅(θ ⟨u, huS⟩ : g), (θ ⟨v, hvS⟩ : g)⁆ ≠ 0 :=
        lie_ne_zero_of_mem_rootSpace (H.isNonZero_coe_root i) (H.isNonZero_coe_root j)
          (by rw [← hk']; exact k.1.genWeightSpace_ne_bot) huθ (hne u huS hu0) hvθ (hne v hvS hv0)
      have hbr : ⁅u, v⁆ ≠ 0 := fun e ↦ hne2 <| by
        rw [← LieSubalgebra.coe_bracket, ← LieEquiv.map_lie,
          show ⁅(⟨u, huS⟩ : rootSubalgebra (simpleRoot base) T.source),
            (⟨v, hvS⟩ : rootSubalgebra (simpleRoot base) T.source)⁆ = 0 from Subtype.ext e]
        exact congrArg Subtype.val θ.toLinearEquiv.map_zero
      have hmem := lie_mem_genWeightSpace_of_mem_genWeightSpace hu hv
      have hbot : LieModule.genWeightSpace g ((i₀.1 : H → K) + (γ.1.1.1 : H → K)) ≠ ⊥ := fun e ↦
        hbr (by rw [e] at hmem; simpa using hmem)
      let χ : Weight K H g := ⟨_, hbot⟩
      have hχ : ∀ t, χ t = x t := fun t ↦ by
        change i₀.1 t + γ.1.1.1 t = x t
        have := LinearMap.congr_fun hi₀ t
        simp only [rootSystem_root_apply, Weight.toLinear_apply, LinearMap.sub_apply] at this
        rw [this]
        simp [simpleRoot]
      have hχ0 : χ.IsNonZero := fun e ↦ (rootSystem H).ne_zero k <| T.maps_right_unique h <| by
        rw [show x = 0 from LinearMap.ext fun t ↦ by rw [← hχ t]; exact congrFun e t]
        exact T.maps_zero
      exact ⟨⟨χ, by simpa [LieSubalgebra.root] using hχ0⟩, LinearMap.ext hχ⟩
  rcases RootPairing.Base.IsPos.or_neg base k with hk | hk
  · exact hmain k hk x h
  · obtain ⟨k₀, hk₀⟩ := hmain (-k) hk (-x) (by rw [root_neg]; exact T.maps_neg h)
    exact ⟨-k₀, by rw [root_neg, hk₀, neg_neg]⟩

/-- The Killing form of opposite root vectors is kept. -/
theorem killingForm_map {k : H.root} {y : Dual K H} (h : T.Maps ((rootSystem H).root k) y)
    {z w : g} (hz : z ∈ rootSpace H k.1) (hw : w ∈ rootSpace H (-(k.1 : H → K)))
    (hzS : z ∈ rootSubalgebra (simpleRoot base) T.source)
    (hwS : w ∈ rootSubalgebra (simpleRoot base) T.source) :
    killingForm K g (θ ⟨z, hzS⟩ : g) (θ ⟨w, hwS⟩ : g) = killingForm K g z w := by
  let := (rootSystem H).indexNeg
  obtain ⟨k', hk', -⟩ := hθ.exists_root h
  obtain ⟨hzS', hzy⟩ := hθ.map_root k y h z hz
  have hnk : ((-k : H.root).1 : H → K) = -(k.1 : H → K) := congrArg DFunLike.coe (root_neg k)
  obtain ⟨hwS', hwy⟩ := hθ.map_root (-k) (-y) (by rw [root_neg]; exact T.maps_neg h) w
    (by rw [hnk]; exact hw)
  subst hk'
  have h1 := lie_root_root_neg (k := k') hzy hwy
  have hbr : ⁅(⟨z, hzS⟩ : rootSubalgebra (simpleRoot base) T.source),
      (⟨w, hwS⟩ : rootSubalgebra (simpleRoot base) T.source)⁆ = killingForm K g z w •
        (⟨_, T.cartanEquivDual_symm_mem h⟩ : rootSubalgebra (simpleRoot base) T.source) :=
    Subtype.ext (lie_root_root_neg hz hw)
  have h2 := congrArg (fun v ↦ (θ v : g)) hbr
  simp only [map_smul, LieEquiv.map_lie, LieSubalgebra.coe_bracket, SetLike.val_smul] at h2
  rw [h1, hθ.map_cartan _ _ h ⟨_, T.cartanEquivDual_symm_mem h⟩ rfl] at h2
  refine smul_left_injective K ?_ h2
  intro e
  exact (rootSystem H).ne_zero k' ((cartanEquivDual H).symm.map_eq_zero_iff.mp (Subtype.ext e))

/-- Root vectors of the positive roots carried into each other by the isomorphism. -/
theorem exists_pos_vectors :
    ∃ E : H.root → g, ∀ k, base.IsPos k → E k ∈ rootSpace H k.1 ∧ E k ≠ 0 ∧
      ∀ k' : H.root, T.Maps ((rootSystem H).root k) ((rootSystem H).root k') →
        ∃ hE : E k ∈ rootSubalgebra (simpleRoot base) T.source, (θ ⟨_, hE⟩ : g) = E k' := by
  classical
  choose e0 he0 he00 using fun k : H.root ↦ (k.1).exists_ne_zero
  obtain ⟨N, hN⟩ := T.exists_mapsPow_bound
  let D : H.root → Prop := fun k ↦ ∃ p : H.root, base.IsPos p ∧
    T.Maps ((rootSystem H).root p) ((rootSystem H).root k)
  let pick : ℕ → H.root → g := Nat.rec (motive := fun _ ↦ H.root → g) (fun k ↦ e0 k)
    fun _ ih k ↦
    if h : D k then
      if hm : ih h.choose ∈ rootSubalgebra (simpleRoot base) T.source then
        (θ ⟨_, hm⟩ : g) else e0 k
    else e0 k
  have hsucc : ∀ n k, pick (n + 1) k = if h : D k then
      if hm : pick n h.choose ∈ rootSubalgebra (simpleRoot base) T.source then
        (θ ⟨_, hm⟩ : g) else e0 k
    else e0 k := fun _ _ ↦ rfl
  -- the approximations are root vectors and become stationary
  have hroot : ∀ n k, pick n k ∈ rootSpace H k.1 ∧ pick n k ≠ 0 := by
    intro n
    induction n with
    | zero => exact fun k ↦ ⟨he0 k, he00 k⟩
    | succ n ih =>
      intro k
      rw [hsucc]
      split_ifs with h hm
      · obtain ⟨hz, hzy⟩ := hθ.map_root _ _ h.choose_spec.2 _ (ih h.choose).1
        refine ⟨hzy, fun e ↦ (ih h.choose).2 ?_⟩
        have h0 : θ.toLinearEquiv ⟨pick n h.choose, hz⟩ = 0 := Subtype.ext e
        exact congrArg Subtype.val (θ.toLinearEquiv.map_eq_zero_iff.mp h0)
      · exact ⟨he0 k, he00 k⟩
      · exact ⟨he0 k, he00 k⟩
  have hstable : ∀ n k, pick n k ≠ pick (n + 1) k →
      ∃ x, T.MapsPow n x ((rootSystem H).root k) := by
    intro n
    induction n with
    | zero => exact fun k _ ↦ ⟨_, rfl⟩
    | succ n ih =>
      intro k hne
      rw [hsucc n, hsucc (n + 1)] at hne
      by_cases h : D k
      · by_cases he : pick n h.choose = pick (n + 1) h.choose
        · simp only [dif_pos h, he, ne_eq, not_true_eq_false] at hne
        · obtain ⟨x, hx⟩ := ih _ he
          exact ⟨x, _, hx, h.choose_spec.2⟩
      · simp only [dif_neg h, ne_eq, not_true_eq_false] at hne
  have hfix : ∀ k, pick N k = pick (N + 1) k := fun k ↦ by_contra fun hne ↦ by
    obtain ⟨x, hx⟩ := hstable N k hne
    exact (rootSystem H).ne_zero k (hN N x _ hx le_rfl)
  refine ⟨pick N, fun k hk ↦ ⟨(hroot N k).1, (hroot N k).2, fun k' hkk' ↦ ?_⟩⟩
  obtain ⟨hz, -⟩ := hθ.map_root k _ hkk' _ (hroot N k).1
  refine ⟨hz, ?_⟩
  have hD : D k' := ⟨k, hk, hkk'⟩
  have hchoose : hD.choose = k :=
    (rootSystem H).root.injective (T.maps_left_unique hD.choose_spec.2 hkk')
  rw [hfix k', hsucc, dif_pos hD]
  simp only [hchoose, hz, dite_true]

/-- Adapted root vectors, normalised by a nonzero multiple of the Killing form. -/
theorem exists_isNormalisedRootVectors {B : LinearMap.BilinForm K g} {c : K} (hc : c ≠ 0)
    (hB : ∀ x y, B x y = c * killingForm K g x y) :
    ∃ e : Dual K H → g, IsNormalisedRootVectors B H e ∧
      ∀ (β : H.root) (β' : Dual K H), T.Maps ((rootSystem H).root β) β' →
        ∃ hβ : e ((rootSystem H).root β) ∈ rootSubalgebra (simpleRoot base) T.source,
          (θ ⟨_, hβ⟩ : g) = e β' := by
  classical
  let := (rootSystem H).indexNeg
  obtain ⟨E, hE⟩ := hθ.exists_pos_vectors
  have hFex : ∀ k : H.root, ∃ w : g, base.IsPos k →
      w ∈ rootSpace H (-(k.1 : H → K)) ∧ killingForm K g (E k) w = c⁻¹ := by
    intro k
    by_cases hk : base.IsPos k
    · obtain ⟨w, hw, hw1⟩ := exists_mem_rootSpace_neg_killingForm_eq_one (hE k hk).1 (hE k hk).2.1
      exact ⟨c⁻¹ • w, fun _ ↦ ⟨Submodule.smul_mem _ _ hw, by simp [hw1]⟩⟩
    · exact ⟨0, fun h ↦ absurd h hk⟩
  choose F hF using hFex
  let v : H.root → g := fun k ↦ if base.IsPos k then E k else F (-k)
  let e : Dual K H → g := fun μ ↦ if h : ∃ k, (rootSystem H).root k = μ then v h.choose else 0
  have he : ∀ k, e ((rootSystem H).root k) = v k := fun k ↦ by
    have h : ∃ k', (rootSystem H).root k' = (rootSystem H).root k := ⟨k, rfl⟩
    simp only [e, dif_pos h]
    rw [(rootSystem H).root.injective h.choose_spec]
  have hneg : ∀ k : H.root, ((-k : H.root).1 : H → K) = -(k.1 : H → K) := fun k ↦
    congrArg DFunLike.coe (root_neg k)
  have hnn : ∀ k : H.root, - -k = k := fun k ↦ neg_neg k
  have hcases : ∀ k : H.root, base.IsPos k ∨ ∃ p : H.root, base.IsPos p ∧ k = -p := fun k ↦
    (RootPairing.Base.IsPos.or_neg base k).imp_right fun h ↦ ⟨-k, h, (hnn k).symm⟩
  have hvn : ∀ p : H.root, base.IsPos p → v (-p) = F p := fun p hp ↦ by
    simp only [v, if_neg (fun h ↦ (RootPairing.Base.IsPos.neg_iff_not base p).mp h hp), hnn]
  refine ⟨e, fun k ↦ ?_, fun k y h ↦ ?_⟩
  · rw [← root_neg, he, he, hB]
    rcases hcases k with hk | ⟨p, hp, rfl⟩
    · rw [hvn k hk, show v k = E k from if_pos hk]
      exact ⟨(hE k hk).1, by rw [(hF k hk).2, mul_inv_cancel₀ hc]⟩
    · rw [hnn, hvn p hp, show v p = E p from if_pos hp, LieModule.traceForm_comm]
      refine ⟨?_, by rw [(hF p hp).2, mul_inv_cancel₀ hc]⟩
      rw [show ⇑((rootSystem H).root (-p)) = -(p.1 : H → K) from hneg p]
      exact (hF p hp).1
  · obtain ⟨k', rfl, hpos⟩ := hθ.exists_root h
    suffices ∃ hk : v k ∈ rootSubalgebra (simpleRoot base) T.source, (θ ⟨_, hk⟩ : g) = v k' by
      simpa only [he] using this
    rcases hcases k with hk | ⟨p, hp, rfl⟩
    · obtain ⟨hz, hzθ⟩ := (hE k hk).2.2 k' h
      simp only [v, if_pos hk, if_pos (hpos.mp hk)]
      exact ⟨hz, hzθ⟩
    · have hk' : ¬ base.IsPos k' := fun h' ↦
        (RootPairing.Base.IsPos.neg_iff_not base p).mp (hpos.mpr h') hp
      have hp' : base.IsPos (-k') := (RootPairing.Base.IsPos.neg_iff_not base k').mpr hk'
      have hmap : T.Maps ((rootSystem H).root p) ((rootSystem H).root (-k')) := by
        rw [root_neg]
        have := T.maps_neg h
        rwa [root_neg, neg_neg] at this
      obtain ⟨hEp, hEθ⟩ := (hE p hp).2.2 _ hmap
      obtain ⟨hFp, hFθ⟩ := hθ.map_root (-p) _ h (F p) (by rw [hneg]; exact (hF p hp).1)
      rw [show v k' = F (-k') by simp [v, hk'], hvn p hp]
      refine ⟨hFp, ?_⟩
      -- both lie in one root space and pair alike with the partner
      have hk'' : (k'.1 : H → K) = -((-k' : H.root).1 : H → K) := by rw [hneg, neg_neg]
      have hmem : (F (-k')) ∈ rootSpace H k'.1 := by rw [hk'']; exact (hF _ hp').1
      have hform := hθ.killingForm_map hmap (hE p hp).1 (hF p hp).1 hEp hFp
      rw [hEθ, (hF p hp).2] at hform
      have hne : F (-k') ≠ 0 := fun e0 ↦ by
        have h1 := (hF _ hp').2
        rw [e0, map_zero] at h1
        exact inv_ne_zero hc h1.symm
      obtain ⟨d, hd⟩ := exists_smul_eq_of_mem_rootSpace (H.isNonZero_coe_root k') hmem hne hFθ
      rw [← hd, map_smul, (hF _ hp').2, smul_eq_mul] at hform
      have hd1 : d = 1 := mul_right_cancel₀ (inv_ne_zero hc) (hform.trans (one_mul _).symm)
      rw [← hd, hd1, one_smul]

end IsTransport

end LieAlgebra.BelavinDrinfeldTriple
