/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.PontryaginTorus
import Canon.Lemmas.FurtherProofs.PushForward.ThomTurns
import Canon.Lemmas.FurtherProofs.PushForward.TorusDirections

/-!
# The Thom class of tuples of the Lie algebra on the torus

The maximal torus turns planes in the Lie algebra, one for each positive root, and fixes a space of
dimension the rank.  So the Thom class of pairs of tuples of the Lie algebra, pulled back to the
torus and to the pairs that it fixes, is the Thom class of these pairs times the product of
`1 - e^α` over the roots, once for each entry of the tuples and up to a sign.

## Main definitions

* `LieStrata.tupleEntries`: pairs of tuples of the Lie algebra as a Euclidean space.

## Main results

* `LieStrata.IsCompactFrame.exists_tupleCoordinates`: the planes in this space.
* `LieStrata.IsCompactFrame.exists_scalarPull_torusDirections`: the Thom class.
-/

noncomputable section

open KTheory KTheory.ConjugationTwisting KTheory.Spinors Matrix Module Topology
open scoped Matrix.Norms.L2Operator

namespace LieStrata

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {n : Type*} [Fintype n] [DecidableEq n]
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {b : LieAlgebra.Basis ι H} {θ : L →ₛₗ[starRingEnd ℂ] L}

section roots

variable {G : Submonoid (Matrix n n ℂ)} (hF : IsCompactFrame G φ b θ)

omit [LieAlgebra.IsKilling ℂ L] in
include hF in
/-- A product over the roots is one over the positive roots. -/
theorem IsCompactFrame.prod_rootForms {M : Type*} [CommMonoid M] (f : Dual ℝ (ι → ℝ) → M) {P : ℕ}
    {β : Fin P → ι → ℤ} (hβ : Function.Injective β) (hr : Set.range β = positiveRootSet b) :
    ∏ α ∈ rootForms b, f α = ∏ j, (f (rootForm b (β j)) * f (-rootForm b (β j))) := by
  classical
  have hmem (j : Fin P) : β j ∈ positiveRootSet b := hr ▸ Set.mem_range_self j
  let g : Fin P ⊕ Fin P → Dual ℝ (ι → ℝ) :=
    Sum.elim (fun j => rootForm b (β j)) fun j => -rootForm b (β j)
  have hne (i j : Fin P) : rootForm b (β i) ≠ -rootForm b (β j) := fun h =>
    add_ne_zero_of_mem_positiveRootSet (hmem i) (hmem j) <| by
      rw [← rootForm_neg] at h
      rw [rootForm_injective h, neg_add_cancel]
  have hg : Function.Injective g := (rootForm_injective.comp hβ).sumElim
    (neg_injective.comp (rootForm_injective.comp hβ)) hne
  have hroot (j : Fin P) : rootForm b (β j) ∈ rootForms b :=
    mem_rootForms.2 ⟨β j, (hmem j).2.1, (hmem j).2.2, rfl⟩
  have h : rootForms b = Finset.univ.image g := by
    ext α
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun hα => ?_, ?_⟩
    · obtain ⟨γ, h0, hne, rfl⟩ := mem_rootForms.1 hα
      rcases b.nonneg_or_nonpos_of_weightSpace_ne_bot hne with h | h
      · obtain ⟨j, rfl⟩ := hr.ge ⟨h, h0, hne⟩
        exact ⟨Sum.inl j, rfl⟩
      · obtain ⟨γ', -, hne', h'⟩ := mem_rootForms.1 (hF.neg_mem_rootForms hα)
        rw [← rootForm_neg] at h'
        obtain ⟨j, hj⟩ := hr.ge
          ⟨neg_nonneg.2 h, neg_ne_zero.2 h0, (rootForm_injective h') ▸ hne'⟩
        exact ⟨Sum.inr j, by simp [g, hj, rootForm_neg]⟩
    · rintro ⟨j | j, rfl⟩
      · exact hroot j
      · exact hF.neg_mem_rootForms (hroot j)
  rw [h, Finset.prod_image hg.injOn, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
  rfl

end roots

namespace IsCompactFrame

variable {G : Subgroup (Matrix.unitaryGroup n ℂ)} (hF : IsCompactFrame (matrixSubmonoid G) φ b θ)

omit [LieAlgebra.IsKilling ℂ L] in
include hF in
/-- The product over the planes of the roots, each twice for every factor. -/
theorem prod_turns {κ : Type*} [Fintype κ] {P : ℕ} {β : Fin P → ι → ℤ}
    (hβ : Function.Injective β) (hr : Set.range β = positiveRootSet b) (y : ι → ℝ) :
    ∏ p : (κ ⊕ κ) × Fin P, (Complex.exp ((Real.pi * rootForm b (β p.2) y : ℝ) * Complex.I) -
        Complex.exp (-(Real.pi * rootForm b (β p.2) y : ℝ) * Complex.I)) =
      (((-1) ^ (P * Fintype.card κ) : ℤˣ) : ℤ) *
        (∏ α ∈ rootForms b, (1 - Complex.exp (2 * Real.pi * Complex.I * α y))) ^
          Fintype.card κ := by
  have key (a : ℂ) : (Complex.exp a - Complex.exp (-a)) ^ 2 =
      -1 * ((1 - Complex.exp (2 * a)) * (1 - Complex.exp (-(2 * a)))) := by
    have h : Complex.exp a * Complex.exp (-a) = 1 := by rw [← Complex.exp_add]; simp
    rw [two_mul, neg_add, Complex.exp_add, Complex.exp_add]
    linear_combination (Complex.exp a * Complex.exp (-a) - 1) * h
  have h (j : Fin P) : (Complex.exp ((Real.pi * rootForm b (β j) y : ℝ) * Complex.I) -
      Complex.exp (-(Real.pi * rootForm b (β j) y : ℝ) * Complex.I)) ^ 2 =
        -1 * ((1 - Complex.exp (2 * Real.pi * Complex.I * rootForm b (β j) y)) *
          (1 - Complex.exp (2 * Real.pi * Complex.I * (-rootForm b (β j)) y))) := by
    rw [neg_mul, key]
    push_cast [LinearMap.neg_apply]
    ring_nf
  simp only [Fintype.prod_prod_type, Finset.prod_const, Finset.card_univ, Fintype.card_sum]
  rw [← two_mul, pow_mul, ← Finset.prod_pow, hF.prod_rootForms _ hβ hr]
  simp only [h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    mul_pow, ← pow_mul]
  push_cast
  ring

omit [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- **A multiplicative function on the group is one on the torus.** -/
theorem map_torusElement_eq_one {M : Type*} [CommMonoid M] (χ : G →* M) (y : ι → ℝ) :
    χ (hF.torusElement y) = 1 := by
  let e : G ≃* matrixSubmonoid G :=
    G.toSubmonoid.equivMapOfInjective _ Subtype.val_injective
  have h : e.symm ⟨torusPoint b φ y, hF.torusPoint_mem y⟩ = hF.torusElement y :=
    toMatrix_injective ((congrArg Subtype.val (e.apply_symm_apply _)).trans
      (hF.toMatrix_torusElement y).symm)
  rw [← h]
  exact hF.map_torusPoint_eq_one (χ.comp e.symm.toMonoidHom) y

/-- **Coordinates of the Lie algebra** for a maximal torus. -/
theorem exists_adjointCoordinates [DecidableEq ι] [CompactSpace G] :
    ∃ (P : ℕ) (β : Fin P → ι → ℤ) (Ψ : ((ι → ℝ) × (Fin P → ℂ)) ≃ₗ[ℝ] AdjointSpace G),
      Function.Injective β ∧ Set.range β = positiveRootSet b ∧
      (∀ x z, MatrixConj.form (Ψ (x, z)).out =
        MatrixConj.form (Ψ (x, 0)).out + ∑ j, Complex.normSq (z j)) ∧
      (∀ x, Ψ (x, 0) = adjointPoint (hF.torusLie x)) ∧
      ∀ y x z, hF.torusElement y • Ψ (x, z) =
        Ψ (x, fun j => Complex.exp (2 * Real.pi * Complex.I * rootForm b (β j) y) * z j) := by
  obtain ⟨P, β, Ψ, hβ, hr, hform, hfix, hact⟩ := exists_torus_coordinates hF 0
  let : Unique (WithTrivialAction G (EuclideanSpace ℝ (Fin 0))) :=
    inferInstanceAs (Unique (EuclideanSpace ℝ (Fin 0)))
  let Ψ' : ((ι → ℝ) × (Fin P → ℂ)) ≃ₗ[ℝ] AdjointSpace G :=
    (LinearEquiv.prodUnique.symm.prodCongr (LinearEquiv.refl ℝ (Fin P → ℂ))).trans
      (Ψ.trans LinearEquiv.prodUnique)
  have hΨ (x z) (t : EuclideanSpace ℝ (Fin 0)) : Ψ' (x, z) = (Ψ ((x, t), z)).1 := by
    simp only [Ψ', LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
      LinearEquiv.prodUnique_apply, LinearEquiv.refl_apply]
    exact congrArg (fun t => (Ψ ((x, t), z)).1) (Subsingleton.elim _ _)
  refine ⟨P, β, Ψ', hβ, hr, fun x z => ?_, fun x => ?_, fun y x z => ?_⟩
  · have h := hform (x, 0) z
    rw [thomForm, thomForm, Subsingleton.elim (Ψ ((x, 0), z)).2 (Ψ ((x, 0), 0)).2] at h
    rw [hΨ x z 0, hΨ x 0 0]
    linarith
  · exact (hΨ x 0 _).trans (congrArg Prod.fst (hfix (adjointPoint (hF.torusLie x), 0) x rfl))
  · rw [hΨ x z 0, hΨ x _ 0]
    exact congrArg Prod.fst (hact (hF.torusElement y) y (hF.toMatrix_torusElement y) (x, 0) z)

end IsCompactFrame

section tuples

variable (G : Subgroup (Matrix.unitaryGroup n ℂ)) (κ : Type*) [Fintype κ]

/-- The entries of the matrices in pairs of tuples of the Lie algebra. -/
def tupleEntries : ((κ → AdjointSpace G) × (κ → AdjointSpace G)) →ₗ[ℝ]
    PiLp 2 fun _ : κ ⊕ κ => EuclideanSpace ℂ (n × n) :=
  (WithLp.linearEquiv 2 ℝ (κ ⊕ κ → EuclideanSpace ℂ (n × n))).symm.toLinearMap ∘ₗ
    LinearMap.pi fun i => (toEuclidean (G := G) ∘ₗ (adjointSubspace G).subtype) ∘ₗ
      Sum.elim (fun j => LinearMap.proj j ∘ₗ LinearMap.fst ℝ _ _)
        (fun j => LinearMap.proj j ∘ₗ LinearMap.snd ℝ _ _) i

variable {G κ}

/-- The sum of the squares of the entries. -/
theorem norm_tupleEntries_sq (v : (κ → AdjointSpace G) × (κ → AdjointSpace G)) :
    ‖tupleEntries G κ v‖ ^ 2 =
      ∑ i, MatrixConj.form (v.1 i).out + ∑ i, MatrixConj.form (v.2 i).out := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
  simp only [← norm_toEuclidean_sq]
  rfl

omit [Fintype κ] in
/-- The entries determine the tuples. -/
theorem injective_tupleEntries : Function.Injective (tupleEntries G κ) := fun v w h => by
  have h1 (i : κ ⊕ κ) := toEuclidean_injective (congrFun (congrArg WithLp.ofLp h) i)
  exact Prod.ext (funext fun i => Subtype.ext (h1 (Sum.inl i)))
    (funext fun i => Subtype.ext (h1 (Sum.inr i)))

/-- The group preserves the sum of the squares. -/
theorem norm_tupleEntries_smul (g : G) (v : (κ → AdjointSpace G) × (κ → AdjointSpace G)) :
    ‖tupleEntries G κ (g • v)‖ = ‖tupleEntries G κ v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_tupleEntries_sq, norm_tupleEntries_sq]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => Spinors.form_smul g _)
    (Finset.sum_congr rfl fun i _ => Spinors.form_smul g _)

end tuples

section main

variable {ι L : Type} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {φ : L →ₗ[ℂ] Matrix n n ℂ} {b : LieAlgebra.Basis ι H}
  {θ : L →ₛₗ[starRingEnd ℂ] L} (hF : IsCompactFrame (matrixSubmonoid G) φ b θ)
  (κ : Type) [Fintype κ]

/-- **Coordinates of pairs of tuples** of the Lie algebra for a maximal torus. -/
theorem IsCompactFrame.exists_tupleCoordinates :
    ∃ (P : ℕ) (β : Fin P → ι → ℤ)
      (Φ : (((κ × ι → ℝ) × (κ × ι → ℝ)) × ((κ ⊕ κ) × Fin P → ℂ)) →ₗ[ℝ]
        (κ → AdjointSpace G) × (κ → AdjointSpace G)),
      Function.Injective β ∧ Set.range β = positiveRootSet b ∧ Function.Injective Φ ∧
      finrank ℝ (AdjointSpace G) = Fintype.card ι + 2 * P ∧
      (∀ w z, ‖tupleEntries G κ (Φ (w, z))‖ ^ 2 =
        ‖tupleEntries G κ (Φ (w, 0))‖ ^ 2 + ∑ p, Complex.normSq (z p)) ∧
      (∀ w, Φ (w, 0) = hF.torusDirections κ (WithTrivialAction.mk w)) ∧
      ∀ y w z, hF.torusElement y • Φ (w, z) = Φ (w, fun p =>
        Complex.exp (2 * Real.pi * Complex.I * rootForm b (β p.2) y) * z p) := by
  obtain ⟨P, β, Ψ, hβ, hr, hform, hfix, hact⟩ := hF.exists_adjointCoordinates
  let Φ : (((κ × ι → ℝ) × (κ × ι → ℝ)) × ((κ ⊕ κ) × Fin P → ℂ)) →ₗ[ℝ]
      (κ → AdjointSpace G) × (κ → AdjointSpace G) :=
    { toFun := fun p => (fun i => Ψ (fun l => p.1.1 (i, l), fun j => p.2 (Sum.inl i, j)),
        fun i => Ψ (fun l => p.1.2 (i, l), fun j => p.2 (Sum.inr i, j)))
      map_add' := fun p p' => Prod.ext (funext fun i => Ψ.map_add (_, _) (_, _))
        (funext fun i => Ψ.map_add (_, _) (_, _))
      map_smul' := fun r p => Prod.ext (funext fun i => Ψ.map_smul r (_, _))
        (funext fun i => Ψ.map_smul r (_, _)) }
  refine ⟨P, β, Φ, hβ, hr, fun p p' h => ?_, ?_, fun w z => ?_, fun w => ?_, fun y w z => ?_⟩
  · have h1 (i : κ) := Ψ.injective (congrFun (congrArg Prod.fst h) i)
    have h2 (i : κ) := Ψ.injective (congrFun (congrArg Prod.snd h) i)
    refine Prod.ext (Prod.ext (funext fun a => congrFun (congrArg Prod.fst (h1 a.1)) a.2)
      (funext fun a => congrFun (congrArg Prod.fst (h2 a.1)) a.2)) (funext ?_)
    rintro ⟨i | i, j⟩
    · exact congrFun (congrArg Prod.snd (h1 i)) j
    · exact congrFun (congrArg Prod.snd (h2 i)) j
  · rw [← Ψ.finrank_eq, finrank_prod, finrank_pi, finrank_pi_fintype]
    simp [Complex.finrank_real_complex, mul_comm]
  · simp only [norm_tupleEntries_sq, Fintype.sum_prod_type, Fintype.sum_sum_type]
    refine (congrArg₂ (· + ·) ((Finset.sum_congr rfl fun i _ => hform _ _).trans
      Finset.sum_add_distrib) ((Finset.sum_congr rfl fun i _ => hform _ _).trans
        Finset.sum_add_distrib)).trans (add_add_add_comm _ _ _ _)
  · exact Prod.ext (funext fun i => hfix _) (funext fun i => hfix _)
  · exact Prod.ext (funext fun i => hact y _ _) (funext fun i => hact y _ _)

local instance : IsTopologicalAddGroup (MatrixConj G) :=
  inferInstanceAs (IsTopologicalAddGroup (Matrix n n ℂ))

local instance : ContinuousSMul ℝ (MatrixConj G) :=
  inferInstanceAs (ContinuousSMul ℝ (Matrix n n ℂ))

local instance : FiniteDimensional ℝ (MatrixConj G) :=
  inferInstanceAs (FiniteDimensional ℝ (Matrix n n ℂ))

local instance : FiniteDimensional ℝ (AdjointSpace G) :=
  inferInstanceAs (FiniteDimensional ℝ (adjointSubspace G))

local instance : IsTopologicalAddGroup (AdjointSpace G) :=
  inferInstanceAs (IsTopologicalAddGroup (adjointSubspace G))

local instance : ContinuousSMul ℝ (AdjointSpace G) :=
  inferInstanceAs (ContinuousSMul ℝ (adjointSubspace G))

variable {κ}

/-- **The Thom class of pairs of tuples of the Lie algebra on the torus** is that of the torus
directions times the product of `1 - e^α` over the roots. -/
theorem IsCompactFrame.exists_scalarPull_torusDirections
    {q : (κ → AdjointSpace G) × (κ → AdjointSpace G) → ℝ}
    (S : SpinorModule G ((κ → AdjointSpace G) × (κ → AdjointSpace G)) q)
    {q₀ : TorusPlane hF.torusGroup (κ × ι) → ℝ}
    (S₀ : SpinorModule hF.torusGroup (TorusPlane hF.torusGroup (κ × ι)) q₀)
    (hS₀ : ∀ k, S₀.rep k = 1) :
    ∃ (ε : ℤˣ) (a : equivariantK0 (1 : hF.torusGroup →* (ℂ →ₐ[ℂ] ℂ)))
      (hv : IsProperMap (hF.torusDirections κ))
      (hvg : ∀ (k : hF.torusGroup) v, hF.torusDirections κ (k • v) =
        hF.torusGroup.subtype k • hF.torusDirections κ v),
      (∀ y, equivariantK0.character ⟨hF.torusElement y, hF.torusElement_mem y⟩ a = (ε : ℤ) *
        (∏ α ∈ rootForms b, (1 - Complex.exp (2 * Real.pi * Complex.I * α y))) ^ Fintype.card κ) ∧
      scalarPull (continuous_subtype_val : Continuous hF.torusGroup.subtype) hv hvg S.thomClass =
        repAct a S₀.thomClass := by
  have hΦ := hF.exists_tupleCoordinates κ
  obtain ⟨P, β, Φ, hβ, hr, hinj, hdim, hform, hfix, hact⟩ := hΦ
  have hT : Function.Injective (tupleEntries G κ ∘ₗ Φ ∘ₗ LinearMap.inl ℝ _ _) :=
    injective_tupleEntries.comp (hinj.comp LinearMap.inl_injective)
  have he := Spinors.exists_coordinates _ hT (p := 2 * (Fintype.card κ * Fintype.card ι))
    (by simp [two_mul])
  obtain ⟨e, he⟩ := he
  have hdir (x : TorusPlane hF.torusGroup (κ × ι)) : hF.torusDirections κ x = Φ (x.out, 0) :=
    (hfix x.out).symm
  have hv : IsProperMap (hF.torusDirections κ) := by
    rw [funext hdir]
    exact (LinearMap.isClosedEmbedding_of_injective (f := Φ ∘ₗ LinearMap.inl ℝ _ _)
      (LinearMap.ker_eq_bot.2 (hinj.comp LinearMap.inl_injective))).isProperMap
  have hvg (k : hF.torusGroup) v : hF.torusDirections κ (k • v) =
      hF.torusGroup.subtype k • hF.torusDirections κ v := by
    obtain ⟨y, hy⟩ := k.2
    change hF.torusDirections κ v = (k : G) • hF.torusDirections κ v
    rw [hdir, ← hy, hact]
    exact congrArg (fun z => Φ (v.out, z)) (funext fun p => (mul_zero _).symm)
  have h' := S.exists_form injective_tupleEntries norm_tupleEntries_smul fun _ => rfl
  obtain ⟨S', hS', -⟩ := h'
  have := hF.connectedSpace_torusGroup
  let f := Fintype.equivFin ((κ ⊕ κ) × Fin P)
  have hm : S'.m = Fintype.card κ * Fintype.card ι + Fintype.card ((κ ⊕ κ) × Fin P) := by
    have h := S'.finrank_eq
    rw [finrank_prod, finrank_pi_fintype, Finset.sum_const, hdim] at h
    simp at h ⊢
    nlinarith
  have h := S'.exists_scalarPull_turns (K := hF.torusGroup) (ψ := hF.torusGroup.subtype)
    continuous_subtype_val hm e.toContinuousLinearEquiv
    (Φ ∘ₗ LinearMap.id.prodMap (LinearMap.funLeft ℝ ℂ f))
    (fun w z => ?_) (γ := fun y => ⟨hF.torusElement y, hF.torusElement_mem y⟩)
    (hF.continuous_torusElement.subtype_mk _) (fun k => ?_)
    (θ := fun y j => Real.pi * rootForm b (β (f.symm j).2) y) (continuous_pi fun j =>
      continuous_const.mul (LinearMap.continuous_of_finiteDimensional _))
    (y₀ := 0) (Subtype.ext hF.torusElement_zero) (funext fun j => by simp) (fun y => ?_)
    (fun y w z => ?_) S₀ hS₀ hv hvg hdir
  · obtain ⟨ε, a, ha, h⟩ := h
    refine ⟨ε * (-1) ^ (P * Fintype.card κ), a, hv, hvg, fun y => ?_, ?_⟩
    · have h := hF.prod_turns (κ := κ) hβ hr y
      rw [← Equiv.prod_comp f.symm] at h
      rw [ha, h]
      push_cast
      ring
    · exact (congrArg _ (SpinorModule.thomClass_eq hS').symm).trans h
  · refine (hform w _).trans (congrArg₂ (· + ·) (he w).symm ?_)
    exact f.sum_comp fun j => Complex.normSq (z j)
  · obtain ⟨y, hy⟩ := k.2
    exact ⟨y, Subtype.ext hy⟩
  · exact hF.map_torusElement_eq_one (Matrix.detMonoidHom.comp S'.rep) y
  · refine (hact y w _).trans (congrArg (fun z => Φ (w, z)) (funext fun p => ?_))
    change _ = Complex.exp (2 * (Real.pi * rootForm b (β (f.symm (f p)).2) y : ℝ) * Complex.I) * _
    rw [f.symm_apply_apply]
    refine congrArg (· * _) (congrArg Complex.exp ?_)
    push_cast
    ring

end main

end LieStrata
