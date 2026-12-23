/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Generation.Induced
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Generation.SemiInvariant
import Mathlib.RingTheory.Flat.Basic

/-!
# Factoring an equivariant map through an exact complex

Let `Z → X → Y` be an exact complex of finite-dimensional representations of a parabolic subalgebra
with weights.  If the maps from `Y` that vanish on `X` lift along surjections of locally finite
modules, then the maps from `X` to a locally finite module that vanish on `Z` factor through `Y`:
the pushout of the induced modules contains the module, and a lift of the map from `Y` to the
quotient corrects the map from `Y` to the pushout.

## Main definitions

* `OfRep ρ`: the module of a representation.
* `LiftsFrom`: the lifting property.

## Main results

* `exists_comp_eq_of_liftsFrom`: the factorisation.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open LieModule Module LieAlgebra LieAlgebra.IsKilling TensorProduct

universe u

namespace FurtherTheory.GinzburgKazhdan.Generation

attribute [local instance] prodLieRingModule

section OfRep

variable {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L] [AddCommGroup M] [Module K M]

/-- The space of a representation, as a module of the Lie algebra. -/
def OfRep (_ : L →ₗ⁅K⁆ Module.End K M) : Type _ := M

variable (ρ : L →ₗ⁅K⁆ Module.End K M)

instance : AddCommGroup (OfRep ρ) := inferInstanceAs (AddCommGroup M)

instance : Module K (OfRep ρ) := inferInstanceAs (Module K M)

/-- The identity, as a linear map to the module of a representation. -/
def toOfRep : M ≃ₗ[K] OfRep ρ := LinearEquiv.refl K M

instance : LieRingModule L (OfRep ρ) where
  bracket y m := toOfRep ρ (ρ y ((toOfRep ρ).symm m))
  add_lie x y m := by simp
  lie_add x m n := by simp
  leibniz_lie x y m := by simp [LieRing.of_associative_ring_bracket]

theorem lie_toOfRep (y : L) (m : M) : ⁅y, toOfRep ρ m⁆ = toOfRep ρ (ρ y m) := by
  simp [Bracket.bracket]

instance : LieModule K L (OfRep ρ) where
  smul_lie c y m := by simp [Bracket.bracket]
  lie_smul c y m := by simp [Bracket.bracket]

end OfRep

variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  [IsTriangularizable K H L] {b : (rootSystem H).Base} {θ : H}

omit [IsAlgClosed K] in
/-- The families of nilpotent root vectors lie in the parabolic subalgebra. -/
theorem mem_parabolic_of_mem_nilpotentFamilies
    (hθ : ∀ i ∈ b.support, ∃ n : ℕ, (rootSystem H).root i θ = n) {F : Set L}
    (hF : F ∈ nilpotentFamilies b θ) {e : L} (he : e ∈ F) : e ∈ parabolic (K := K) (θ : L) := by
  rcases hF with rfl | ⟨α, hα, x, hx, rfl⟩
  · obtain ⟨α, hα, he⟩ := he
    exact mem_parabolic_of_mem_rootSpace (exists_nat_root_apply hθ hα) he
  · obtain rfl := he
    exact mem_parabolic_of_mem_rootSpace ⟨0, by rw [Nat.cast_zero]; exact hα⟩ hx

/-- A linear map from a representation of the parabolic subalgebra to a module. -/
def IsEquivariant {Y A : Type*} [AddCommGroup Y] [Module K Y] [AddCommGroup A] [Module K A]
    [LieRingModule L A] (τ : parabolic (K := K) (θ : L) →ₗ⁅K⁆ Module.End K Y) (φ : Y →ₗ[K] A) :
    Prop :=
  ∀ (z : parabolic (K := K) (θ : L)) y, ⁅(z : L), φ y⁆ = φ (τ z y)

section Induced

variable {Y : Type*} [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
  {τ : parabolic (K := K) (θ : L) →ₗ⁅K⁆ Module.End K Y}
  {ρ : L →ₗ⁅K⁆
    Module.End K (UniversalEnvelopingAlgebra K (oppositeRadical (K := K) (θ : L)) ⊗[K] Y)}

/-- A module induced from a finite-dimensional representation with weights is locally finite. -/
theorem isLocallyFinite_induced (hθ : ∀ i ∈ b.support, ∃ n : ℕ, (rootSystem H).root i θ = n)
    (hρ : ∀ (y : oppositeRadical (K := K) (θ : L)) w x,
      ρ (y : L) (w ⊗ₜ[K] x) = (UniversalEnvelopingAlgebra.ι K y * w) ⊗ₜ[K] x)
    (hτ : ∀ (z : parabolic (K := K) (θ : L)) x, ρ (z : L) (1 ⊗ₜ[K] x) = 1 ⊗ₜ[K] τ z x)
    (hY : Submodule.span K {y : Y | ∃ μ : Dual K H, ∀ h : H,
      τ ⟨h, coe_mem_parabolic h⟩ y = μ h • y} = ⊤) : IsLocallyFinite b θ (OfRep ρ) := by
  let j : Y →ₗ[K] OfRep ρ := (toOfRep ρ).toLinearMap ∘ₗ TensorProduct.mk K _ Y 1
  have hj : ∀ (z : parabolic (K := K) (θ : L)) y, ⁅(z : L), j y⁆ = j (τ z y) := fun z y => by
    change ⁅(z : L), toOfRep ρ (1 ⊗ₜ y)⁆ = toOfRep ρ (1 ⊗ₜ τ z y)
    rw [lie_toOfRep, hτ]
  refine isLocallyFinite_of_generated (S := Set.range j) ?_ fun N hN hS => ?_
  · rintro _ ⟨y, rfl⟩
    have hle : (⊤ : Submodule K Y) ≤
        (Submodule.span K {a : OfRep ρ | IsFiniteVector b θ a}).comap j := by
      rw [← hY]
      refine Submodule.span_le.2 ?_
      rintro y ⟨μ, hμ⟩
      have hw : ∀ h : H, ⁅(h : L), j y⁆ = μ h • j y := fun h => by
        rw [hj ⟨h, coe_mem_parabolic h⟩, hμ, map_smul]
      refine Submodule.subset_span ⟨⟨μ, hw⟩, fun F hF => ?_⟩
      obtain ⟨h, hh⟩ := exists_grading_of_mem_nilpotentFamilies hF
      have hstable : ∀ z ∈ parabolic (K := K) (θ : L), ∀ a ∈ LinearMap.range j,
          ⁅z, a⁆ ∈ LinearMap.range j := by
        rintro z hz _ ⟨y, rfl⟩
        exact ⟨τ ⟨z, hz⟩ y, (hj ⟨z, hz⟩ y).symm⟩
      exact exists_mem_killedBy (X := LinearMap.range j) (hstable _ (coe_mem_parabolic h))
        (fun e he => hstable e (mem_parabolic_of_mem_nilpotentFamilies hθ hF he)) hh ⟨y, rfl⟩ (hw h)
    exact hle trivial
  · have htop := eq_top_of_forall_one_tmul_mem hρ (N.comap (toOfRep ρ).toLinearMap)
      (fun y t ht => by
        have h := hN y (toOfRep ρ t) ht
        rw [lie_toOfRep] at h
        exact h) fun y => hS ⟨y, rfl⟩
    refine Submodule.eq_top_iff'.2 fun t => ?_
    have h : (toOfRep ρ).symm t ∈ N.comap (toOfRep ρ).toLinearMap := htop ▸ Submodule.mem_top
    simpa using h

end Induced

section Factor

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  [IsTriangularizable K H L]

/-- Equivariant maps from `Y` that vanish on `X`, with values in the generalised eigenspace of the
Casimir operator for `c`, lift along surjections of locally finite modules. -/
def LiftsFrom (b : (rootSystem H).Base) (θ : H) (c : K) {X Y : Type u} [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] (τ : parabolic (K := K) (θ : L) →ₗ⁅K⁆ Module.End K Y)
    (d : X →ₗ[K] Y) : Prop :=
  ∀ (A A' : Type u) [AddCommGroup A] [Module K A] [LieRingModule L A] [LieModule K L A]
    [AddCommGroup A'] [Module K A'] [LieRingModule L A'] [LieModule K L A'],
    IsLocallyFinite b θ A → ∀ π : A →ₗ[K] A', (∀ (y : L) a, π ⁅y, a⁆ = ⁅y, π a⁆) →
    Function.Surjective π → ∀ φ : Y →ₗ[K] A', IsEquivariant τ φ → φ ∘ₗ d = 0 →
    (∀ y, φ y ∈ (casimirEnd H A').maxGenEigenspace c) →
    ∃ ψ : Y →ₗ[K] A, IsEquivariant τ ψ ∧ π ∘ₗ ψ = φ ∧ ψ ∘ₗ d = 0

variable {b : (rootSystem H).Base} {θ : H} {X Y Z : Type u} [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y] [AddCommGroup Z] [Module K Z]
  {σ : parabolic (K := K) (θ : L) →ₗ⁅K⁆ Module.End K X}
  {τ : parabolic (K := K) (θ : L) →ₗ⁅K⁆ Module.End K Y}
  {υ : parabolic (K := K) (θ : L) →ₗ⁅K⁆ Module.End K Z}
  {d : X →ₗ[K] Y} {d' : Z →ₗ[K] X}

omit [CharZero K] [IsAlgClosed K] [IsKilling K L] [FiniteDimensional K L] [H.IsCartanSubalgebra]
  [IsTriangularizable K H L] [FiniteDimensional K Y] in
/-- An equivariant map to a module with values in a submodule is one to the submodule. -/
theorem exists_comp_eq_of_injective {A B : Type*} [AddCommGroup A] [Module K A] [LieRingModule L A]
    [AddCommGroup B] [Module K B] [LieRingModule L B] {i : A →ₗ[K] B}
    (hi : ∀ (y : L) a, i ⁅y, a⁆ = ⁅y, i a⁆) (hinj : Function.Injective i) {g : Y →ₗ[K] B}
    (hg : ∀ y, g y ∈ LinearMap.range i) (hgz : IsEquivariant τ g) {φ : X →ₗ[K] A}
    (hgd : ∀ x, g (d x) = i (φ x)) : ∃ f : Y →ₗ[K] A, IsEquivariant τ f ∧ f ∘ₗ d = φ := by
  choose f hf using hg
  refine ⟨⟨⟨f, fun y y' => hinj ?_⟩, fun t y => hinj ?_⟩, fun z y => hinj ?_, LinearMap.ext fun x =>
    hinj ?_⟩
  · rw [map_add, hf, hf, hf, map_add]
  · rw [RingHom.id_apply, map_smul, hf, hf, map_smul]
  · rw [hi]
    exact (congrArg _ (hf y)).trans ((hgz z y).trans (hf _).symm)
  · exact (hf _).trans (hgd x)

omit [FiniteDimensional K Y] in
/-- A component of an equivariant map, minus an equivariant map, is equivariant. -/
theorem isEquivariant_casimirComponent_sub {B : Type u} [AddCommGroup B] [Module K B]
    [LieRingModule L B] [LieModule K L B] (hB : IsLocallyFinite b θ B) (c : K) {s ψ : Y →ₗ[K] B}
    (hs : IsEquivariant τ s) (hψ : IsEquivariant τ ψ) :
    IsEquivariant τ (casimirComponent hB c ∘ₗ s - ψ) := fun z y => by
  simp only [LinearMap.sub_apply, LinearMap.comp_apply]
  rw [lie_sub, hψ, lie_casimirComponent, hs]

/-- **The extension step.** -/
theorem exists_comp_eq_of_liftsFrom
    (hθ : ∀ i ∈ b.support, ∃ n : ℕ, (rootSystem H).root i θ = n)
    (hY : Submodule.span K {y : Y | ∃ μ : Dual K H, ∀ h : H,
      τ ⟨h, coe_mem_parabolic h⟩ y = μ h • y} = ⊤)
    (hd : ∀ z x, d (σ z x) = τ z (d x)) (hd' : ∀ z x, d' (υ z x) = σ z (d' x))
    (hex : Function.Exact d' d) {c : K} (hlift : LiftsFrom b θ c τ d) {A : Type u} [AddCommGroup A]
    [Module K A] [LieRingModule L A] [LieModule K L A] (hA : IsLocallyFinite b θ A)
    {φ : X →ₗ[K] A} (hφ : IsEquivariant σ φ) (hφ' : φ ∘ₗ d' = 0)
    (hc : ∀ x, φ x ∈ (casimirEnd H A).maxGenEigenspace c) :
    ∃ f : Y →ₗ[K] A, IsEquivariant τ f ∧ f ∘ₗ d = φ := by
  have hcompl := isCompl_parabolic b (θ := θ) fun i hi => by
    obtain ⟨n, hn⟩ := hθ i hi
    exact ⟨n, by rw [hn, Int.cast_natCast]⟩
  obtain ⟨ρX, hX, hσ⟩ := exists_lieHom_induced _ _ hcompl σ
  obtain ⟨ρY, hYρ, hτ⟩ := exists_lieHom_induced _ _ hcompl τ
  obtain ⟨ρZ, hZ, hυ⟩ := exists_lieHom_induced _ _ hcompl υ
  have hlfY := isLocallyFinite_induced hθ hYρ hτ hY
  -- the map from the induced module of `X`, which vanishes on that of `Z`
  obtain ⟨Φ, hΦ, hΦ1⟩ := exists_hom_of_induced hcompl hX hσ (R := toEnd K L A) φ fun z x => hφ z x
  let U := UniversalEnvelopingAlgebra K (oppositeRadical (K := K) (θ : L))
  let D : U ⊗[K] X →ₗ[K] U ⊗[K] Y := d.lTensor U
  have hD := lTensor_induced hcompl hX hσ hYρ hτ d hd
  have hD' := lTensor_induced hcompl hZ hυ hX hσ d' hd'
  have hΦ0 : ∀ t, Φ (d'.lTensor U t) = 0 := by
    have htop := eq_top_of_forall_one_tmul_mem hZ (LinearMap.ker (Φ ∘ₗ d'.lTensor U))
      (fun y t ht => by
        rw [LinearMap.mem_ker, LinearMap.comp_apply] at ht ⊢
        rw [hD', hΦ, ht, map_zero])
      (fun x => by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.lTensor_tmul, hΦ1]
        exact LinearMap.congr_fun hφ' x)
    exact fun t => LinearMap.mem_ker.1 (htop ▸ Submodule.mem_top : t ∈ _)
  have hker : ∀ t, D t = 0 → Φ t = 0 := fun t ht => by
    obtain ⟨s, rfl⟩ := ((Module.Flat.lTensor_exact U hex) t).1 ht
    exact hΦ0 s
  -- the pushout and its quotient
  let E : U ⊗[K] X →ₗ[K] OfRep ρY := (toOfRep ρY).toLinearMap ∘ₗ D
  have hE : ∀ y t, ⁅y, E t⁆ = E (ρX y t) := fun y t =>
    (lie_toOfRep ρY y (D t)).trans (congrArg (toOfRep ρY) (hD y t).symm)
  let N : LieSubmodule K L (A × OfRep ρY) :=
    { LinearMap.range (Φ.prod (-E)) with
      lie_mem := by
        rintro y _ ⟨t, rfl⟩
        refine ⟨ρX y t, ?_⟩
        change (Φ (ρX y t), -E (ρX y t)) = (⁅y, Φ t⁆, ⁅y, -E t⁆)
        rw [hΦ, lie_neg, hE]
        rfl }
  let R : LieSubmodule K L (OfRep ρY) :=
    { LinearMap.range E with
      lie_mem := by
        rintro y _ ⟨t, rfl⟩
        exact ⟨ρX y t, (hE y t).symm⟩ }
  let B := (A × OfRep ρY) ⧸ N
  let C := OfRep ρY ⧸ R
  let q : A × OfRep ρY →ₗ[K] B := N.toSubmodule.mkQ
  have hq : ∀ (y : L) p, q ⁅y, p⁆ = ⁅y, q p⁆ := fun y p => rfl
  let r : OfRep ρY →ₗ[K] C := R.toSubmodule.mkQ
  have hr : ∀ (y : L) p, r ⁅y, p⁆ = ⁅y, r p⁆ := fun y p => rfl
  let π : B →ₗ[K] C := N.toSubmodule.mapQ R.toSubmodule (LinearMap.snd K A (OfRep ρY)) (by
    rintro _ ⟨t, rfl⟩
    exact ⟨-t, map_neg E t⟩)
  have hπq : ∀ p, π (q p) = r p.2 := fun p => rfl
  have hB : IsLocallyFinite b θ B :=
    (hA.prod hlfY).of_surjective hq (Submodule.mkQ_surjective _)
  have hC : IsLocallyFinite b θ C := hlfY.of_surjective hr (Submodule.mkQ_surjective _)
  have hπ : ∀ (y : L) p, π ⁅y, p⁆ = ⁅y, π p⁆ := fun y p => by
    obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective _ p
    rfl
  have hπs : Function.Surjective π := fun c => by
    obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ c
    exact ⟨q (0, c), rfl⟩
  -- the module in the pushout
  let i : A →ₗ[K] B := q ∘ₗ LinearMap.inl K A (OfRep ρY)
  have hi : ∀ (y : L) a, i ⁅y, a⁆ = ⁅y, i a⁆ := fun y a => by
    change q (⁅y, a⁆, 0) = ⁅y, q (a, 0)⁆
    rw [← hq, lie_prod, lie_zero]
  have hinj : Function.Injective i := (injective_iff_map_eq_zero i).2 fun a ha => by
    obtain ⟨t, ht⟩ := (Submodule.Quotient.mk_eq_zero N.toSubmodule).1 ha
    have h1 : Φ t = a := congrArg Prod.fst ht
    have h2 : -E t = 0 := congrArg Prod.snd ht
    rw [← h1]
    exact hker t (neg_eq_zero.1 h2)
  have hrange : ∀ p, π p = 0 → p ∈ LinearMap.range i := fun p hp => by
    obtain ⟨⟨a, p⟩, rfl⟩ := Submodule.mkQ_surjective _ p
    obtain ⟨t, rfl⟩ := (Submodule.Quotient.mk_eq_zero R.toSubmodule).1 hp
    refine ⟨a + Φ t, (Submodule.Quotient.eq N.toSubmodule).2 ⟨t, ?_⟩⟩
    change (Φ t, -E t) = (a + Φ t, 0) - (a, E t)
    ext <;> simp
  -- the two maps from `Y` to the pushout
  let j : Y →ₗ[K] OfRep ρY := (toOfRep ρY).toLinearMap ∘ₗ TensorProduct.mk K U Y 1
  have hj : ∀ (z : parabolic (K := K) (θ : L)) y, ⁅(z : L), j y⁆ = j (τ z y) := fun z y =>
    (lie_toOfRep ρY _ _).trans (congrArg (toOfRep ρY) (hτ z y))
  have hjd : ∀ x, j (d x) = E (1 ⊗ₜ x) := fun x => rfl
  obtain ⟨ψ, hψ, hπψ, hψd⟩ := hlift B C hB π hπ hπs (casimirComponent hC c ∘ₗ r ∘ₗ j)
    (fun z y => by
      simp only [LinearMap.comp_apply]
      rw [lie_casimirComponent, ← hr, hj])
    (LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, LinearMap.zero_apply]
      rw [hjd, show r (E (1 ⊗ₜ x)) = 0 from
        (Submodule.Quotient.mk_eq_zero R.toSubmodule).2 ⟨_, rfl⟩, map_zero])
    (fun y => casimirComponent_mem hC c _)
  let g : Y →ₗ[K] B := casimirComponent hB c ∘ₗ q ∘ₗ LinearMap.inr K A (OfRep ρY) ∘ₗ j - ψ
  have hg : ∀ y, g y ∈ LinearMap.range i := fun y => hrange _ (by
    have h := LinearMap.congr_fun hπψ y
    simp only [LinearMap.comp_apply] at h
    change π (casimirComponent hB c (q (0, j y)) - ψ y) = 0
    rw [map_sub, map_casimirComponent hB hC hπ, hπq, h, sub_self])
  have hgz : IsEquivariant τ g := isEquivariant_casimirComponent_sub hB c (fun z y => by
    change ⁅(z : L), q (0, j y)⁆ = q (0, j (τ z y))
    rw [← hq, lie_prod, lie_zero, hj]) hψ
  have hgd : ∀ x, g (d x) = i (φ x) := fun x => by
    change casimirComponent hB c (q (0, j (d x))) - ψ (d x) = i (φ x)
    have h0 : ψ (d x) = 0 := LinearMap.congr_fun hψd x
    have h1 : q (0, j (d x)) = i (φ x) := by
      refine ((Submodule.Quotient.eq N.toSubmodule).2 ⟨-(1 ⊗ₜ x), ?_⟩)
      change (Φ (-(1 ⊗ₜ x)), -E (-(1 ⊗ₜ x))) = (0, j (d x)) - (φ x, 0)
      rw [map_neg, map_neg, hΦ1, hjd]
      ext <;> simp
    rw [h0, h1, sub_zero, ← map_casimirComponent hA hB hi, casimirComponent_of_mem hA (hc x)]
  exact exists_comp_eq_of_injective hi hinj hg hgz hgd

end Factor

end FurtherTheory.GinzburgKazhdan.Generation
