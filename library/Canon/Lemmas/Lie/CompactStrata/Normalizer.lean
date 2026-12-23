/-
The normaliser of the maximal torus and the alcove system of a compact form.
-/
import Canon.Lemmas.Lie.CompactStrata.AlcoveSystem
import Canon.Lemmas.Lie.CompactStrata.Surjective
import Canon.Lemmas.Lie.Split.Top

/-!
# The Weyl group of a simply connected compact form

The automorphisms of the coordinates of the torus that conjugations by elements of the group
induce form a group; they preserve the roots, the Killing form and the lattice, they contain the
reflections of the roots, and one that fixes a regular point is the identity, as an element
commuting with a regular torus direction lies in the torus.  So they form an alcove system.

## Main definitions

* `LieStrata.IsCompactFrame.torusNormalizer`: the group of the induced automorphisms.
* `LieStrata.IsCompactFrame.alcoveSystem`: the alcove system.

## Main results

* `LieStrata.IsCompactFrame.exists_torusPoint_of_commute`: regular centralisers are the torus.
-/

open NormedSpace Module LieAlgebra
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LieStrata

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}
  {b : LieAlgebra.Basis ι H} {n : Type*} [Fintype n] [DecidableEq n]
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {G : Submonoid (Matrix n n ℂ)}
  {τ : L →ₛₗ[starRingEnd ℂ] L}

/-- The roots as functionals of the coordinates of the torus. -/
def rootForms [FiniteDimensional ℂ L] (b : LieAlgebra.Basis ι H) : Finset (Dual ℝ (ι → ℝ)) := by
  classical
  exact (b.finite_setOf_weightSpace_ne_bot.toFinset.erase 0).image (rootForm b)

/-- Membership in the roots. -/
theorem mem_rootForms [FiniteDimensional ℂ L] {α : Dual ℝ (ι → ℝ)} :
    α ∈ rootForms b ↔ ∃ β : ι → ℤ, β ≠ 0 ∧ b.weightSpace β ≠ ⊥ ∧ rootForm b β = α := by
  classical
  simp [rootForms, and_assoc]

/-- The value of a root at a unit vector. -/
theorem rootForm_single [DecidableEq ι] (β : ι → ℤ) (j : ι) :
    rootForm b β (Pi.single j 1) = ((∑ i, β i * b.A i j : ℤ) : ℝ) := by
  simp [rootForm_apply, Pi.single_apply]

/-- A root determines its coefficients. -/
theorem rootForm_injective : Function.Injective (rootForm b) := fun β γ h => by
  classical
  refine b.eq_of_forall_sum_mul_eq fun j => ?_
  have h1 := LinearMap.congr_fun h (Pi.single j 1)
  rw [rootForm_single, rootForm_single] at h1
  exact_mod_cast h1

/-- The root of the negated coefficients. -/
theorem rootForm_neg (β : ι → ℤ) : rootForm b (-β) = -rootForm b β := by
  ext x
  simp [rootForm_apply]

/-- The Killing form in the coordinates of the torus. -/
def cartanForm [IsKilling ℂ L] (b : LieAlgebra.Basis ι H) : LinearMap.BilinForm ℝ (ι → ℝ) :=
  LinearMap.mk₂ ℝ (fun x y => (killingForm ℂ L (cartanVec b x) (cartanVec b y)).re)
    (fun x x' y => by simp)
    (fun _ _ _ => by rw [map_smul, ← Complex.coe_smul]; simp)
    (fun _ _ _ => by simp)
    (fun c x y => by rw [map_smul, ← Complex.coe_smul]; simp)

/-- The property of being the coroot of a root. -/
def IsCorootOf (b : LieAlgebra.Basis ι H) (τ : L →ₛₗ[starRingEnd ℂ] L) (α : Dual ℝ (ι → ℝ))
    (γ : ι → ℝ) : Prop :=
  ∃ (β : ι → ℤ) (e : L), rootForm b β = α ∧ e ∈ b.weightSpace β ∧ α γ = 2 ∧
    IsSl2Triple (cartanVec b γ) e (-τ e)

open Classical in
/-- The coroot of a root. -/
def corootOf (b : LieAlgebra.Basis ι H) (τ : L →ₛₗ[starRingEnd ℂ] L) (α : Dual ℝ (ι → ℝ)) :
    ι → ℝ :=
  if h : ∃ γ, IsCorootOf b τ α γ then h.choose else 0

namespace IsCompactFrame

variable (hF : IsCompactFrame G φ b τ)
include hF

/-- Torus directions determine their coordinates. -/
theorem torusDir_injective : Function.Injective (torusDir b φ) := fun _ _ h =>
  cartanVec_injective ((smul_right_injective L Complex.two_pi_I_ne_zero)
    (hF.isCompactForm.injective h))

omit hF [DecidableEq n] [Fintype n] in
/-- Torus directions are linear in the coordinates. -/
theorem torusDir_map_add (x y : ι → ℝ) :
    torusDir b φ (x + y) = torusDir b φ x + torusDir b φ y := by
  simp [torusDir]

omit hF [DecidableEq n] [Fintype n] in
/-- Torus directions are homogeneous in the coordinates. -/
theorem torusDir_map_smul (c : ℝ) (x : ι → ℝ) :
    torusDir b φ (c • x) = c • torusDir b φ x := by
  simp only [torusDir, map_smul]
  rw [← Complex.coe_smul, map_smul, smul_comm, Complex.coe_smul]

/-- The exponential of a rotation generator lies in the group. -/
theorem exp_rotation_mem (e : L) :
    exp (Real.pi • φ ((Complex.I / 2) • (e + -τ e))) ∈ G :=
  (hF.mem_lieAlgebra _).2 ⟨_, hF.conj_rotationDir e, rfl⟩ Real.pi

/-- The group of the automorphisms of the coordinates induced by conjugations. -/
def torusNormalizer : Subgroup ((ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) where
  carrier := {A | ∃ g ∈ G, ∀ x, g * torusDir b φ x * g.adjugate = torusDir b φ (A x)}
  one_mem' := ⟨1, one_mem G, fun x => by simp⟩
  mul_mem' := by
    rintro A A' ⟨g, hg, hA⟩ ⟨g', hg', hA'⟩
    refine ⟨g * g', mul_mem hg hg', fun x => ?_⟩
    rw [LinearEquiv.mul_apply, ← hA, ← hA', Matrix.adjugate_mul_distrib]
    simp only [mul_assoc]
  inv_mem' := by
    rintro A ⟨g, hg, hA⟩
    refine ⟨g.adjugate, hF.adjugate_mem hg, fun x => ?_⟩
    have h2 : g.adjugate.adjugate = g :=
      left_inv_eq_right_inv (hF.adjugate_mul (hF.adjugate_mem hg)) (hF.adjugate_mul hg)
    rw [h2, show A⁻¹ x = A.symm x from rfl]
    conv_lhs => rw [← A.apply_symm_apply x, ← hA]
    simp only [mul_assoc, hF.adjugate_mul hg, mul_one, ← mul_assoc g.adjugate g, one_mul]

/-- Membership in the normaliser group. -/
theorem mem_torusNormalizer {A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)} :
    A ∈ hF.torusNormalizer ↔
      ∃ g ∈ G, ∀ x, g * torusDir b φ x * g.adjugate = torusDir b φ (A x) := Iff.rfl

/-- A normalising element moves torus points by its automorphism. -/
theorem conj_torusPoint {g : Matrix n n ℂ} (hg : g ∈ G) {A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)}
    (hA : ∀ x, g * torusDir b φ x * g.adjugate = torusDir b φ (A x)) (x : ι → ℝ) :
    g * torusPoint b φ x * g.adjugate = torusPoint b φ (A x) := by
  rw [torusPoint, hF.exp_conj_adjugate hg, hA, torusPoint]

/-- The automorphism of the Lie algebra of a normalising element, on the Cartan subalgebra. -/
theorem adjoint_cartanVec {g : Matrix n n ℂ} {A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)}
    (hA : ∀ x, g * torusDir b φ x * g.adjugate = torusDir b φ (A x)) {e : L ≃ₗ⁅ℂ⁆ L}
    (he : ∀ y, φ (e y) = g * φ y * g.adjugate) (x : ι → ℝ) :
    e (cartanVec b x) = cartanVec b (A x) := by
  have h1 : φ (e ((2 * Real.pi * Complex.I : ℂ) • cartanVec b x)) =
      φ ((2 * Real.pi * Complex.I : ℂ) • cartanVec b (A x)) := by
    rw [he]
    exact hA x
  have h2 := hF.isCompactForm.injective h1
  rw [map_smul] at h2
  exact smul_right_injective L Complex.two_pi_I_ne_zero h2

variable [IsKilling ℂ L] [FiniteDimensional ℂ L]

omit [IsKilling ℂ L] in
/-- A point at which no root vanishes has the Cartan subalgebra as centraliser. -/
theorem mem_cartan_of_commute {r : ι → ℝ} (hr : ∀ α ∈ rootForms b, α r ≠ 0) {y : L}
    (hy : Commute (torusDir b φ r) (φ y)) : y ∈ H := by
  have h1 : ⁅(2 * Real.pi * Complex.I : ℂ) • cartanVec b r, y⁆ = 0 :=
    hF.isCompactForm.injective (by
      rw [hF.isCompactForm.map_lie, map_zero]
      exact sub_eq_zero.2 hy.eq)
  rw [smul_lie, smul_eq_zero] at h1
  have h2 := h1.resolve_left Complex.two_pi_I_ne_zero
  obtain ⟨p, hp, hpy⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp
    (show y ∈ ⨆ β, b.weightSpace β by rw [b.iSup_weightSpace]; exact Submodule.mem_top)
  rw [← hpy, Finsupp.sum, lie_sum] at h2
  simp only [lie_cartanVec b (hp _)] at h2
  have h3 := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1 b.iSupIndep_weightSpace p.support
    (fun β => (rootForm b β r : ℂ) • p β) (fun β _ => Submodule.smul_mem _ _ (hp β)) h2
  rw [← hpy, ← LieSubalgebra.mem_toSubmodule]
  refine Submodule.sum_mem _ fun β hβ => ?_
  have h0 : β = 0 := by
    by_contra hne
    have hpne := Finsupp.mem_support_iff.1 hβ
    have h4 : rootForm b β r = 0 :=
      Complex.ofReal_eq_zero.1 ((smul_eq_zero.1 (h3 β hβ)).resolve_right hpne)
    exact hr _ (mem_rootForms.2 ⟨β, hne, fun h => hpne ((Submodule.eq_bot_iff _).1 h _ (hp β)),
      rfl⟩) h4
  rw [← b.weightSpace_zero, ← h0]
  exact hp β

omit [IsKilling ℂ L] in
/-- An element that carries a regular torus direction to a torus direction normalises the
torus. -/
theorem exists_normalizer_of_conj_regular {m : Matrix n n ℂ} (hm : m ∈ G) {r r' : ι → ℝ}
    (hr : ∀ α ∈ rootForms b, α r ≠ 0)
    (h : m * torusDir b φ r * m.adjugate = torusDir b φ r') :
    ∃ A ∈ hF.torusNormalizer, ∀ x, m * torusDir b φ x * m.adjugate = torusDir b φ (A x) := by
  obtain ⟨e, he, heτ⟩ := hF.exists_adjoint hm
  obtain ⟨u, hu⟩ := hF.exists_regular_torusDir
  have hback : ∀ y, Commute (torusDir b φ r') (φ y) → e.symm y ∈ H := fun y hy => by
    refine hF.mem_cartan_of_commute hr ?_
    have h1 : φ y = m * φ (e.symm y) * m.adjugate := by rw [← he, e.apply_symm_apply]
    rw [h1, ← h] at hy
    have h2 := hF.commute_conj (hF.adjugate_mem hm) hy
    have h3 : ∀ X, m.adjugate * (m * X * m.adjugate) * m.adjugate.adjugate = X := fun X => by
      rw [show m.adjugate.adjugate = m from
        left_inv_eq_right_inv (hF.adjugate_mul (hF.adjugate_mem hm)) (hF.adjugate_mul hm)]
      simp only [mul_assoc, hF.adjugate_mul hm, mul_one, ← mul_assoc m.adjugate m, one_mul]
    rwa [h3, h3] at h2
  have himg : ∀ x : ι → ℝ, ∃ x', m * torusDir b φ x * m.adjugate = torusDir b φ x' := fun x => by
    set w := (((2 * Real.pi : ℝ) : ℂ) * Complex.I) • cartanVec b x with hw
    have hwφ : φ w = torusDir b φ x := (torusDir_eq x).symm
    have hwr : Commute (torusDir b φ r') (φ (e w)) := by
      rw [he, ← h, hwφ]
      exact hF.commute_conj hm (hF.commute_torusDir r x)
    have hH : e w ∈ H := hu _ (by
      have hTu : Commute (torusDir b φ r')
          (φ ((((2 * Real.pi : ℝ) : ℂ) * Complex.I) • cartanVec b u)) := by
        rw [← torusDir_eq]
        exact hF.commute_torusDir r' u
      have h1 := hback _ hTu
      have h2 := hback _ hwr
      rw [LieEquiv.symm_apply_apply] at h2
      have h4 : ⁅e.symm ((((2 * Real.pi : ℝ) : ℂ) * Complex.I) • cartanVec b u), w⁆ = 0 := by
        have := b.isLieAbelian_cartan
        exact congrArg Subtype.val (trivial_lie_zero H H ⟨_, h1⟩ ⟨_, h2⟩)
      have h5 := congrArg e h4
      rw [LieEquiv.map_lie, e.apply_symm_apply, map_zero] at h5
      have h6 := congrArg φ h5
      rw [hF.isCompactForm.map_lie, ← torusDir_eq, map_zero, sub_eq_zero] at h6
      exact h6)
    obtain ⟨x', hx'⟩ := hF.exists_torusDir_eq hH
      (by rw [heτ, hw, hF.conj_smul_cartanVec])
    exact ⟨x', by rw [← hx', he, hwφ]⟩
  choose f hf using himg
  let Al : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := f
      map_add' := fun x y => hF.torusDir_injective (by
        rw [← hf, torusDir_map_add, torusDir_map_add, mul_add, add_mul, hf, hf])
      map_smul' := fun c x => hF.torusDir_injective (by
        rw [← hf, RingHom.id_apply, torusDir_map_smul, torusDir_map_smul, mul_smul_comm,
          smul_mul_assoc, hf]) }
  have hinj : Function.Injective Al := fun x y hxy => hF.torusDir_injective (by
    have h1 : m * torusDir b φ x * m.adjugate = m * torusDir b φ y * m.adjugate := by
      rw [hf, hf]; exact congrArg _ hxy
    have h2 := congrArg (fun M => m.adjugate * M * m) h1
    simpa only [mul_assoc, hF.adjugate_mul hm, mul_one, ← mul_assoc m.adjugate m, one_mul]
      using h2)
  exact ⟨LinearEquiv.ofInjectiveEndo Al hinj, ⟨m, hm, hf⟩, hf⟩

/-- **An element commuting with a regular torus direction lies in the torus.** -/
theorem exists_torusPoint_of_commute {g : Matrix n n ℂ} (hg : g ∈ G) {r : ι → ℝ}
    (hr : ∀ α ∈ rootForms b, α r ≠ 0) (hc : Commute g (torusDir b φ r)) :
    ∃ z, g = torusPoint b φ z := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _
  obtain ⟨k, hk, z, hkz⟩ := hF.exists_conj_torusPoint hg
  have hk' := hF.adjugate_mem hk
  have h2 : k.adjugate.adjugate = k :=
    left_inv_eq_right_inv (hF.adjugate_mul hk') (hF.adjugate_mul hk)
  obtain ⟨e, he, heτ⟩ := hF.exists_adjoint hk'
  set w := (((2 * Real.pi : ℝ) : ℂ) * Complex.I) • cartanVec b r with hw
  have hwφ : φ w = torusDir b φ r := (torusDir_eq r).symm
  have hcomm : Commute (torusPoint b φ z) (φ (e w)) := by
    rw [he, h2, hwφ]
    have h1 := hF.commute_conj hk' hc
    rw [h2, ← hkz] at h1
    simpa only [mul_assoc, hF.adjugate_mul hk, mul_one, ← mul_assoc k.adjugate k, one_mul] using h1
  obtain ⟨h, hh, r', hr'⟩ := hF.exists_conj_torusDir
    (a := torusPoint b φ z) (fun x => (hF.commute_torusDir z x).exp_left)
    (by rw [heτ, hw, hF.conj_smul_cartanVec]) hcomm
  have hhG := hF.centralizerComponent_le _ hh
  have hm : h * k.adjugate ∈ G := mul_mem hhG hk'
  have hmr : h * k.adjugate * torusDir b φ r * (h * k.adjugate).adjugate = torusDir b φ r' := by
    rw [← hr', he, hwφ, Matrix.adjugate_mul_distrib]
    simp only [mul_assoc]
  obtain ⟨A, -, hA⟩ := hF.exists_normalizer_of_conj_regular hm hr hmr
  refine ⟨A.symm z, ?_⟩
  have h3 := hF.conj_torusPoint hm hA (A.symm z)
  rw [LinearEquiv.apply_symm_apply] at h3
  have hcz := commute_of_mem_centralizerComponent hh
  rw [← hkz]
  have hcancel : k * h.adjugate * (h * k.adjugate) = 1 := by
    simp [mul_assoc, ← mul_assoc h.adjugate h, hF.adjugate_mul hhG, hF.mul_adjugate hk]
  calc k * torusPoint b φ z * k.adjugate
      = k * h.adjugate * torusPoint b φ z * (h * k.adjugate) := by
        simp only [mul_assoc, ← mul_assoc (torusPoint b φ z) h, hcz.eq]
        simp only [← mul_assoc, hF.adjugate_mul hhG, mul_one]
    _ = k * h.adjugate * (h * k.adjugate * torusPoint b φ (A.symm z) *
          (h * k.adjugate).adjugate) * (h * k.adjugate) := by rw [h3]
    _ = torusPoint b φ (A.symm z) := by
        rw [mul_assoc _ _ (h * k.adjugate), mul_assoc _ (h * k.adjugate).adjugate,
          hF.adjugate_mul hm, mul_one, ← mul_assoc, hcancel, one_mul]

/-- The form is positive definite on the coordinates. -/
theorem cartanForm_pos {x : ι → ℝ} (hx : x ≠ 0) : 0 < cartanForm b x x := by
  obtain ⟨r, hr, hrB⟩ := hF.killingForm_conj_eq_neg (x := cartanVec b x)
    fun h => hx (cartanVec_injective (h.trans (map_zero _).symm))
  rw [hF.conj_cartanVec, map_neg, neg_inj] at hrB
  show 0 < (killingForm ℂ L (cartanVec b x) (cartanVec b x)).re
  simp [hrB, hr]

omit hF [Fintype n] [DecidableEq n] [FiniteDimensional ℂ L] in
/-- A coroot pairs with the coordinates by the root. -/
theorem cartanForm_coroot {α : Dual ℝ (ι → ℝ)} {γ : ι → ℝ} (h : IsCorootOf b τ α γ)
    (x : ι → ℝ) : cartanForm b x γ = cartanForm b γ γ / 2 * α x := by
  obtain ⟨β, e, rfl, he, h2, ht⟩ := h
  have key : ∀ y, cartanForm b y γ = rootForm b β y * (killingForm ℂ L e (-τ e)).re := fun y => by
    show (killingForm ℂ L (cartanVec b y) (cartanVec b γ)).re = _
    rw [killingForm_cartanVec_coroot he ht, Complex.re_ofReal_mul]
  rw [key, key γ, h2]
  ring

/-- Coroots exist for all roots. -/
theorem isCorootOf_corootOf {α : Dual ℝ (ι → ℝ)} (hα : α ∈ rootForms b) :
    IsCorootOf b τ α (corootOf b τ α) := by
  obtain ⟨β, hβ, hne, rfl⟩ := mem_rootForms.1 hα
  obtain ⟨γ, e, he, hγ, ht⟩ := hF.exists_coroot hβ hne
  have h : ∃ γ, IsCorootOf b τ (rootForm b β) γ := ⟨γ, β, e, rfl, he, hγ, ht⟩
  rw [corootOf, dif_pos h]
  exact h.choose_spec

/-- The coroot is unique. -/
theorem corootOf_eq {α : Dual ℝ (ι → ℝ)} (hα : α ∈ rootForms b) {γ : ι → ℝ}
    (h : IsCorootOf b τ α γ) : corootOf b τ α = γ := by
  set γ' := corootOf b τ α
  have h' : IsCorootOf b τ α γ' := hF.isCorootOf_corootOf hα
  have hval : α γ = 2 ∧ α γ' = 2 :=
    ⟨h.elim fun _ ⟨_, _, _, h2, _⟩ => h2, h'.elim fun _ ⟨_, _, _, h2, _⟩ => h2⟩
  have hsymm : ∀ x y, cartanForm b x y = cartanForm b y x := fun x y => by
    show (killingForm ℂ L _ _).re = (killingForm ℂ L _ _).re
    rw [LieModule.traceForm_comm]
  have h1 := cartanForm_coroot h γ'
  have h2 := cartanForm_coroot h' γ
  rw [hval.2] at h1
  rw [hval.1, hsymm] at h2
  by_contra hne
  have h3 := hF.cartanForm_pos (sub_ne_zero.2 hne)
  simp only [map_sub, LinearMap.sub_apply] at h3
  rw [hsymm γ γ'] at h3
  nlinarith

omit [IsKilling ℂ L] in
/-- The negative of a root is a root. -/
theorem neg_mem_rootForms {α : Dual ℝ (ι → ℝ)} (hα : α ∈ rootForms b) : -α ∈ rootForms b := by
  obtain ⟨β, hβ, hne, rfl⟩ := mem_rootForms.1 hα
  refine mem_rootForms.2 ⟨-β, neg_ne_zero.2 hβ, ?_, rootForm_neg β⟩
  obtain ⟨e, he, he0⟩ := (Submodule.ne_bot_iff _).1 hne
  refine (Submodule.ne_bot_iff _).2
    ⟨τ e, b.conjugation_mem_weightSpace τ hF.conj_lie hF.conj_h he, fun h => he0 ?_⟩
  rw [← hF.conj_conj e, h, map_zero]

omit [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The reflections of the roots are induced by conjugations. -/
theorem reflection_mem_torusNormalizer {α : Dual ℝ (ι → ℝ)} {γ : ι → ℝ}
    (h : IsCorootOf b τ α γ) (h2 : α γ = 2) :
    Module.reflection h2 ∈ hF.torusNormalizer := by
  obtain ⟨β, e, rfl, he, -, ht⟩ := h
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _
  have hmem := hF.exp_rotation_mem e
  refine ⟨_, hmem, fun x => ?_⟩
  rw [Module.reflection_apply, ← hF.rotation_torusDir he ht x, neg_smul]
  congr 1
  exact left_inv_eq_right_inv (hF.adjugate_mul hmem) (exp_mul_exp_neg _)

omit [IsKilling ℂ L] in
/-- The roots are permuted. -/
theorem comp_mem_rootForms {A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)} (hA : A ∈ hF.torusNormalizer)
    {α : Dual ℝ (ι → ℝ)} (hα : α ∈ rootForms b) : α.comp A.toLinearMap ∈ rootForms b := by
  classical
  obtain ⟨g, hg, hgA⟩ := hA
  obtain ⟨e, he, -⟩ := hF.exists_adjoint hg
  obtain ⟨β, hβ, hne, rfl⟩ := mem_rootForms.1 hα
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hne
  have hy0 : e.symm v ≠ 0 := fun h => hv0 (by rw [← e.apply_symm_apply v, h, map_zero])
  have hy : ∀ x, ⁅cartanVec b x, e.symm v⁆ = (rootForm b β (A x) : ℂ) • e.symm v := fun x => by
    have h1 : e.symm (cartanVec b (A x)) = cartanVec b x := by
      rw [← hF.adjoint_cartanVec hgA he, e.symm_apply_apply]
    rw [← h1, ← LieEquiv.map_lie, lie_cartanVec b hv]
    exact map_smul e.symm.toLinearEquiv _ v
  have hh : ∀ j, cartanVec b (Pi.single j 1) = b.h j := fun j => by
    simp [cartanVec, Pi.single_apply]
  obtain ⟨θ, hθ, hμ⟩ := b.exists_mem_weightSpace_of_lie_h hy0
    (μ := fun j => (rootForm b β (A (Pi.single j 1)) : ℂ)) fun j => by rw [← hh, hy]
  have heq : rootForm b θ = (rootForm b β).comp A.toLinearMap := by
    refine LinearMap.pi_ext fun j c => ?_
    rw [show (Pi.single j c : ι → ℝ) = c • Pi.single j 1 by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, map_smul]
    congr 1
    rw [rootForm_single, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
    have h1 := hμ j
    rw [← Complex.ofReal_intCast, Complex.ofReal_inj] at h1
    exact h1.symm
  refine mem_rootForms.2 ⟨θ, fun h0 => hβ ?_, (Submodule.ne_bot_iff _).2 ⟨_, hθ, hy0⟩, heq⟩
  refine rootForm_injective (b := b) (LinearMap.ext fun x => ?_)
  have h1 := LinearMap.congr_fun heq (A.symm x)
  rw [h0, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply] at h1
  rw [← h1]
  simp [rootForm_apply]

/-- **The alcove system of a simply connected compact form.** -/
def alcoveSystem [DecidableEq ι] : AlcoveSystem ι where
  form := cartanForm b
  form_comm x y := by
    show (killingForm ℂ L _ _).re = (killingForm ℂ L _ _).re
    rw [LieModule.traceForm_comm]
  form_pos _ hx := hF.cartanForm_pos hx
  roots := rootForms b
  coroot := corootOf b τ
  neg_mem _ h := hF.neg_mem_rootForms h
  apply_coroot _ h := (hF.isCorootOf_corootOf h).elim fun _ ⟨_, _, _, h2, _⟩ => h2
  form_coroot _ h x := cartanForm_coroot (hF.isCorootOf_corootOf h) x
  coroot_integral _ h := by
    obtain ⟨β, e, -, he, -, ht⟩ := hF.isCorootOf_corootOf h
    exact (hF.torusPoint_eq_one_iff _).1 (hF.torusPoint_coroot he ht)
  root_integral α h m hm := by
    obtain ⟨β, -, -, rfl⟩ := mem_rootForms.1 h
    choose k hk using hm
    exact ⟨∑ j, k j * ∑ i, β i * b.A i j, by simp [rootForm_apply, hk]⟩
  simple i := rootForm b (Pi.single i 1)
  simple_mem i := mem_rootForms.2 ⟨_, by simp, (Submodule.ne_bot_iff _).2
    ⟨_, b.e_mem_weightSpace i, (b.sl2 i).e_ne_zero⟩, rfl⟩
  coroot_simple i := hF.corootOf_eq (mem_rootForms.2 ⟨_, by simp, (Submodule.ne_bot_iff _).2
      ⟨_, b.e_mem_weightSpace i, (b.sl2 i).e_ne_zero⟩, rfl⟩)
    ⟨_, b.e i, rfl, b.e_mem_weightSpace i, by
      simp [rootForm_single, Pi.single_apply, b.A_diag_eq_two_of_field],
      hF.isSl2Triple_simple i⟩
  exists_eq_sum α h := by
    obtain ⟨β, -, hne, rfl⟩ := mem_rootForms.1 h
    refine ⟨fun i => (β i : ℝ), ?_, ?_⟩
    · exact (b.nonneg_or_nonpos_of_weightSpace_ne_bot hne).imp
        (fun h i => by simpa using (Int.cast_nonneg (R := ℝ) (h i)))
        (fun h i => by simpa using (Int.cast_nonpos (R := ℝ)).2 (h i))
    · refine LinearMap.ext fun x => ?_
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, rootForm_apply, smul_eq_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Pi.single_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  weyl := hF.torusNormalizer
  root_comp_mem _ hA _ hα := hF.comp_mem_rootForms hA hα
  form_apply A hA x y := by
    obtain ⟨g, hg, hgA⟩ := hA
    obtain ⟨e, he, -⟩ := hF.exists_adjoint hg
    show (killingForm ℂ L _ _).re = (killingForm ℂ L _ _).re
    rw [← hF.adjoint_cartanVec hgA he, ← hF.adjoint_cartanVec hgA he,
      LieAlgebra.killingForm_of_equiv_apply]
  apply_integral A hA m hm := by
    obtain ⟨g, hg, hgA⟩ := hA
    refine (hF.torusPoint_eq_one_iff _).1 ?_
    rw [← hF.conj_torusPoint hg hgA, (hF.torusPoint_eq_one_iff m).2 hm, mul_one,
      hF.mul_adjugate hg]
  reflection_mem α h :=
    hF.reflection_mem_torusNormalizer (hF.isCorootOf_corootOf h) _
  eq_one_of_apply_eq A hA x hx hfix := by
    obtain ⟨g, hg, hgA⟩ := hA
    have hc : Commute g (torusDir b φ x) := (hF.conj_eq_iff hg).1 (by rw [hgA, hfix])
    obtain ⟨z, rfl⟩ := hF.exists_torusPoint_of_commute hg hx hc
    refine LinearEquiv.ext fun y => hF.torusDir_injective ?_
    rw [← hgA]
    exact hF.conj_eq_self_of_commute hg (hF.commute_torusDir y z).exp_right

end IsCompactFrame

end LieStrata
