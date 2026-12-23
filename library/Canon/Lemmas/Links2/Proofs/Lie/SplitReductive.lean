import Canon.Lemmas.Lie.SplitReductive.Components
import Canon.Lemmas.Links2.Lie.SplitReductive
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Split reductive data

The proofs describe a split reductive Lie algebra over the complex numbers by a datum
`Lie.SplitReductive.IsDatum`: a subalgebra, an invariant form and a faithful representation of
finite dimension.  The official notion `Published2.IsSplitReductive` is about the subalgebra alone.

## Main results

* `Published2.Links.SplitReductive.isDatum_iff`: the data are the official split reductive Lie
  algebras with a nondegenerate invariant form and a faithful representation that diagonalises the
  subalgebra.
* `Published2.Links.SplitReductive.isSplitReductive_iff`: every official split reductive Lie algebra
  belongs to a datum.
-/

attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

universe u

open LieAlgebra Function Lie.SplitReductive

namespace Published2.Links.SplitReductive

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {V : Type*} [AddCommGroup V] [Module ℂ V]
  {H : LieSubalgebra ℂ g} {κ : LinearMap.BilinForm ℂ g} {ρ : g →ₗ⁅ℂ⁆ Module.End ℂ V}

/-- A solvable ideal contains no root vectors. -/
theorem eq_zero_of_mem_rootVectors [Module.Finite ℂ g] [Module.Finite ℂ V] (S : IsDatum H κ ρ)
    {I : LieIdeal ℂ g} [IsSolvable I] {χ : Module.Dual ℂ H} (hχ : χ ≠ 0) {x : g}
    (hx : x ∈ rootVectors H χ) (hI : x ∈ I) : x = 0 := by
  by_contra hx0
  obtain ⟨y, hy, hxy⟩ := S.exists_opposite hx hx0
  have t := S.isSl2Triple (S.apply_self_ne_zero hχ hx hx0) hx hy hxy
  set h : g := (S.corootVec χ : g)
  have h2 : ∀ {J : LieIdeal ℂ g} {z : g}, 2 • z ∈ J → z ∈ J := fun {J z} hz => by
    have := J.smul_mem (2⁻¹ : ℂ) hz
    rwa [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Nat.cast_ofNat, inv_mul_cancel₀ two_ne_zero,
      one_smul] at this
  have key : ∀ n, h ∈ derivedSeriesOfIdeal ℂ g n I ∧ x ∈ derivedSeriesOfIdeal ℂ g n I ∧
      y ∈ derivedSeriesOfIdeal ℂ g n I := by
    intro n
    induction n with
    | zero =>
      have hh : h ∈ I := t.lie_e_f ▸ lie_mem_left ℂ g I x y hI
      refine ⟨hh, hI, h2 (neg_mem_iff.1 ?_)⟩
      rw [← t.lie_h_f_nsmul]
      exact lie_mem_left ℂ g I h y hh
    | succ n ih =>
      rw [derivedSeriesOfIdeal_succ]
      refine ⟨t.lie_e_f ▸ LieSubmodule.lie_mem_lie ih.2.1 ih.2.2, h2 ?_, h2 (neg_mem_iff.1 ?_)⟩
      · rw [← t.lie_h_e_nsmul]
        exact LieSubmodule.lie_mem_lie ih.1 ih.2.1
      · rw [← t.lie_h_f_nsmul]
        exact LieSubmodule.lie_mem_lie ih.1 ih.2.2
  obtain ⟨k, hk⟩ := IsSolvable.solvable ℂ I
  have := (key k).2.1
  rw [(LieIdeal.derivedSeries_eq_bot_iff I k).1 hk] at this
  exact hx0 ((LieSubmodule.mem_bot x).1 this)

/-- The Lie algebra of a datum is reductive. -/
theorem isReductive [Module.Finite ℂ g] [Module.Finite ℂ V] (S : IsDatum H κ ρ) :
    IsReductive ℂ g := by
  refine ⟨inferInstance, le_antisymm (fun x hx => ?_) (center_le_radical ℂ g)⟩
  have hroot : ∀ {χ : Module.Dual ℂ H} {y : g}, y ∈ rootVectors H χ → y ∈ radical ℂ g → χ ≠ 0 →
      y = 0 := fun hy hr hχ => eq_zero_of_mem_rootVectors S hχ hy hr
  have hxH : x ∈ H := by
    have htop : x ∈ ⨆ χ, rootVectors H χ := by rw [S.span]; trivial
    obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ x).1 htop
    refine sum_mem fun χ hχ => ?_
    have := mem_of_sum_mem_of_stable (J := (radical ℂ g).toSubmodule)
      (fun h y hy => lie_mem_right ℂ g (radical ℂ g) h y hy) f.support f (fun χ _ => hf χ) hx χ hχ
    by_cases h0 : χ = 0
    · exact S.mem_of_mem_rootVectors_zero (h0 ▸ hf χ)
    · exact hroot (hf χ) this h0 ▸ zero_mem H
  refine (LieModule.mem_maxTrivSubmodule ℂ g g x).2 fun y => ?_
  have hy : y ∈ ⨆ χ, rootVectors H χ := by rw [S.span]; trivial
  rw [← lie_skew, neg_eq_zero]
  induction hy using Submodule.iSup_induction' with
  | mem χ y hy =>
    by_cases h0 : χ = 0
    · rw [mem_rootVectors.1 hy ⟨x, hxH⟩, h0, LinearMap.zero_apply, zero_smul]
    · refine hroot (χ := χ) ?_ (lie_mem_left ℂ g (radical ℂ g) x y hx) h0
      rw [mem_rootVectors.1 hy ⟨x, hxH⟩]
      exact Submodule.smul_mem _ _ hy
  | zero => exact lie_zero x
  | add y z _ _ hy hz => rw [lie_add, hy, hz, add_zero]

/-- The subalgebra of a datum is a Cartan subalgebra. -/
theorem isCartanSubalgebra (S : IsDatum H κ ρ) : H.IsCartanSubalgebra := by
  have : IsLieAbelian H := ⟨fun x y => Subtype.ext (S.abelian x y)⟩
  refine ⟨inferInstance, le_antisymm (fun x hx => S.centraliser x fun h => ?_) H.le_normalizer⟩
  by_contra h0
  have hm : ⁅(h : g), x⁆ ∈ H := (LieSubalgebra.mem_normalizer_iff' H x).1 hx h h.2
  obtain ⟨y, hy, hne⟩ := S.exists_apply_ne_zero (S.coe_mem_rootVectors_zero ⟨_, hm⟩) h0
  rw [neg_zero] at hy
  refine hne ?_
  change κ ⁅(h : g), x⁆ y = 0
  rw [← lie_skew, map_neg, LinearMap.neg_apply, S.invariant,
    S.abelian h ⟨y, S.mem_of_mem_rootVectors_zero hy⟩, map_zero, neg_zero]

/-- **Split reductive data**: a Lie algebra and a subalgebra with a form and a representation are a
datum of the proofs exactly when they are split reductive in the official sense, the form is
symmetric, invariant and nondegenerate, and the representation is faithful and diagonalises the
subalgebra. -/
theorem isDatum_iff [Module.Finite ℂ V] : IsDatum H κ ρ ↔ IsSplitReductive H ∧
    (∀ x y, κ x y = κ y x) ∧ (∀ x y z, κ ⁅x, y⁆ z = κ x ⁅y, z⁆) ∧ (∀ x, (∀ y, κ x y = 0) → x = 0) ∧
      Injective ρ ∧ ∀ h : H, ⨆ μ, Module.End.eigenspace (ρ (h : g)) μ = ⊤ := by
  constructor
  · intro S
    have : Module.Finite ℂ g := Module.Finite.of_injective ρ.toLinearMap S.injective
    have := isCartanSubalgebra S
    exact ⟨⟨isReductive S, this, inferInstance⟩, S.symm, S.invariant, S.nondegenerate, S.injective,
      S.diagonalisable⟩
  · rintro ⟨S, h1, h2, h3, h4, h5⟩
    refine ⟨fun h h' => S.lie_eq_zero h.2 h'.2, fun x hx => ?_, ?_, h1, h2, h3, h4, h5⟩
    · exact mem_of_forall_lie_eq_zero S.isCartanSubalgebra fun y hy => by
        rw [← lie_skew, hx ⟨y, hy⟩, neg_zero]
    · have := S.isReductive.1
      have := S.isCartanSubalgebra
      have := S.isTriangularizable
      have hle : ⨆ χ : LieModule.Weight ℂ H g, (LieModule.genWeightSpace g χ).toSubmodule ≤
          ⨆ χ, rootVectors H χ := iSup_le fun χ =>
        le_iSup_of_le (LieModule.Weight.toLinear ℂ H g χ) fun v hv => mem_rootVectors.2 fun y =>
          S.lie_eq_smul_of_mem_rootSpace hv y
      rwa [← LieSubmodule.iSup_toSubmodule, LieModule.iSup_genWeightSpace_eq_top',
        LieSubmodule.top_toSubmodule, top_le_iff] at hle

/-- The coordinates of the central part, for a reductive Lie algebra. -/
theorem exists_centre_coordinates (h : IsReductive ℂ g) : ∃ (n : ℕ) (c : g →ₗ[ℂ] Fin n → ℂ),
    (∀ x y : g, c ⁅x, y⁆ = 0) ∧ (∀ x ∈ center ℂ g, c x = 0 → x = 0) ∧
      ∀ u, ∃ z ∈ center ℂ g, c z = u := by
  have := h.1
  have hc := LieSubmodule.isCompl_toSubmodule.2
    (isCompl_center_derivedSeries_of_radical_eq_center h.2)
  let b := Module.finBasis ℂ (center ℂ g).toSubmodule
  have hπ : ∀ z : (center ℂ g).toSubmodule, Submodule.projectionOnto _ _ hc z = z :=
    fun z => Submodule.projectionOnto_apply_left hc z
  refine ⟨_, b.equivFun.toLinearMap ∘ₗ Submodule.projectionOnto _ _ hc, fun x y => ?_,
    fun x hx h0 => ?_, fun u => ⟨b.equivFun.symm u, Subtype.prop _, ?_⟩⟩
  · have hm : ⁅x, y⁆ ∈ (derivedSeries ℂ g 1).toSubmodule := by
      rw [LieSubmodule.mem_toSubmodule, derivedSeries_def, derivedSeriesOfIdeal_succ,
        derivedSeriesOfIdeal_zero]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)
    rw [LinearMap.comp_apply, (Submodule.projectionOnto_apply_eq_zero_iff hc).2 hm, map_zero]
  · have := b.equivFun.map_eq_zero_iff.1 h0
    rw [hπ ⟨x, hx⟩] at this
    exact congrArg Subtype.val this
  · rw [LinearMap.comp_apply, hπ]
    exact b.equivFun.apply_symm_apply u

/-- Every split reductive Lie algebra has a form and a representation that make it a datum. -/
theorem exists_isDatum (S : IsSplitReductive H) : ∃ (n : ℕ) (κ : LinearMap.BilinForm ℂ g)
    (ρ : g →ₗ⁅ℂ⁆ Module.End ℂ (g × (Fin n → ℂ))), IsDatum H κ ρ := by
  have := S.isReductive.1
  obtain ⟨n, c, hc, hc0, hcs⟩ := exists_centre_coordinates S.isReductive
  have hmem : ∀ {x : g}, ad ℂ g x = 0 ↔ x ∈ center ℂ g := fun {x} => by
    rw [← LieHom.mem_ker, ad_ker_eq_self_module_ker, self_module_ker_eq_center]
  let κ : LinearMap.BilinForm ℂ g := killingForm ℂ g +
    ∑ i, (LinearMap.proj i ∘ₗ c).smulRight (LinearMap.proj i ∘ₗ c)
  have hκ : ∀ x y, κ x y = killingForm ℂ g x y + ∑ i, c x i * c y i := fun x y => by
    simp [κ, LinearMap.sum_apply]
  let ρ : g →ₗ⁅ℂ⁆ Module.End ℂ (g × (Fin n → ℂ)) :=
    { toFun := fun x => (ad ℂ g x).prodMap (LinearMap.mulLeft ℂ (c x))
      map_add' := fun x y => by
        ext <;> simp [add_mul]
      map_smul' := fun a x => by
        ext <;> simp
      map_lie' := fun {x y} => by
        ext <;> simp [hc, Ring.lie_def, mul_left_comm] }
  refine ⟨n, κ, ρ, isDatum_iff.2
    ⟨S, fun x y => ?_, fun x y z => ?_, fun x hx => ?_, ?_, fun h => ?_⟩⟩
  · simp only [hκ, LieModule.traceForm_comm ℂ g g x y, mul_comm (c x _)]
  · simp only [hκ, LieModule.traceForm_apply_lie_apply, hc, Pi.zero_apply, zero_mul, mul_zero]
  · have hcx : c x = 0 := funext fun i => by
      obtain ⟨z, hz, hzi⟩ := hcs (Pi.single i 1)
      have := hx z
      rw [hκ, killingForm_apply_apply, hmem.2 hz, LinearMap.comp_zero, map_zero, hzi, zero_add,
        Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, mul_zero])
          (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, mul_one] at this
      exact this
    refine hc0 x (S.isReductive.2 ▸ killingCompl_top_le_radical ℂ g ?_) hcx
    refine (LieIdeal.mem_killingCompl ℂ g ⊤).2 fun y _ => ?_
    have := hx y
    rw [hκ, hcx] at this
    rw [LieModule.traceForm_comm]
    simpa using this
  · refine (injective_iff_map_eq_zero ρ).2 fun x hx => hc0 x (hmem.1 ?_) ?_
    · exact LinearMap.ext fun v => congrArg Prod.fst (LinearMap.congr_fun hx (v, 0))
    · simpa [ρ] using congrArg Prod.snd (LinearMap.congr_fun hx (0, 1))
  · have hρ : ∀ v : g × (Fin n → ℂ), ρ (h : g) v = (⁅(h : g), v.1⁆, c h * v.2) := fun _ => rfl
    refine eq_top_iff.2 fun v _ => ?_
    have h1 : ∀ u : g, (u, (0 : Fin n → ℂ)) ∈ ⨆ μ, Module.End.eigenspace (ρ (h : g)) μ := by
      intro u
      have hu : u ∈ ⨆ μ, (ad ℂ g (h : g)).eigenspace μ := by
        rw [S.iSup_eigenspace_eq_top h.2]
        trivial
      induction hu using Submodule.iSup_induction' with
      | mem μ u hu =>
        refine Submodule.mem_iSup_of_mem μ (Module.End.mem_eigenspace_iff.2 ?_)
        rw [hρ, mul_zero, ← ad_apply (R := ℂ), Module.End.mem_eigenspace_iff.1 hu, Prod.smul_mk,
          smul_zero]
      | zero => exact zero_mem _
      | add u u' _ _ hu hu' => simpa using add_mem hu hu'
    have h2 : ∀ i (a : ℂ), ((0 : g), Pi.single i a) ∈ ⨆ μ, Module.End.eigenspace (ρ (h : g)) μ :=
      fun i a => Submodule.mem_iSup_of_mem (c h i) <| Module.End.mem_eigenspace_iff.2 <| by
        rw [hρ, lie_zero, Prod.smul_mk, smul_zero, ← Pi.single_smul]
        refine Prod.ext rfl (funext fun j => ?_)
        by_cases hj : j = i
        · subst hj
          simp
        · simp [hj]
    have h3 : v = (v.1, 0) + ∑ i, ((0 : g), Pi.single i (v.2 i)) := by
      refine Prod.ext ?_ ?_
      · simp [Prod.fst_sum]
      · simp [Prod.snd_sum, Finset.univ_sum_single]
    rw [h3]
    exact add_mem (h1 _) (sum_mem fun i _ => h2 i _)

/-- **Split reductive Lie algebras**: a subalgebra of a complex Lie algebra makes it split reductive
in the official sense exactly when it belongs to a datum of the proofs, for some form and some
representation of finite dimension. -/
theorem isSplitReductive_iff {g : Type u} [LieRing g] [LieAlgebra ℂ g] {H : LieSubalgebra ℂ g} :
    IsSplitReductive H ↔ ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module ℂ V)
      (κ : LinearMap.BilinForm ℂ g) (ρ : g →ₗ⁅ℂ⁆ Module.End ℂ V),
      Module.Finite ℂ V ∧ IsDatum H κ ρ := by
  refine ⟨fun S => ?_, fun ⟨_, _, _, _, _, _, S⟩ => (isDatum_iff.1 S).1⟩
  have := S.isReductive.1
  obtain ⟨n, κ, ρ, hρ⟩ := exists_isDatum S
  exact ⟨_, _, _, κ, ρ, inferInstance, hρ⟩

end Published2.Links.SplitReductive
