/-
The pairs of classes that are tensor products of one class with two fixed representations.
-/
import Canon.Lemmas.FurtherProofs.TwistedModuli.Classes

/-!
# Tensor products of one class with two representations

Let `σ` be a representation of a surface group with central holonomy, adjoint-irreducible and of
large rank, and `σ₀` one of small rank.  Classes `y` and `y₀` of flat connections of `n` times these
ranks satisfy `y ⊗ σ₀ ⊗ σ* = y₀ ⊗ σ ⊗ σ*` if `y = x ⊗ σ` and `y₀ = x ⊗ σ₀` for a class `x`; the
other pairs with this property lie in a closed set that contains none of these.

## Main results

* `TwistedModuli.combineModuli_combineModuli`
* `TwistedModuli.IsAdjointIrreducible.exists_isClosed`
-/

open Matrix FlatConnection QuantumRep.SUn FurtherTheory.Faithful
open scoped Kronecker

namespace TwistedModuli

variable {g n r s p q k k₀ c : ℕ}

/-- A representation conjugated by a unitary matrix. -/
theorem exists_mk_eq {z : Subgroup.center (specialUnitaryGroup (Fin n) ℂ)}
    (τ : centralHolonomyVariety g (specialUnitaryGroup (Fin n) ℂ) z)
    {M : Option (Fin g × Fin 2) → Matrix (Fin n) (Fin n) ℂ} {V : Matrix (Fin n) (Fin n) ℂ}
    (hV : V ∈ unitaryGroup (Fin n) ℂ) (h : ∀ x, (τ.1 x).1 * V = V * M x) :
    ∃ τ' : centralHolonomyVariety g (specialUnitaryGroup (Fin n) ℂ) z,
      (Quotient.mk'' τ : MulAction.orbitRel.Quotient (ConjAct (specialUnitaryGroup (Fin n) ℂ))
        (centralHolonomyVariety g _ z)) = Quotient.mk'' τ' ∧ ∀ x, (τ'.1 x).1 = M x := by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact ⟨τ, rfl, fun x => Subsingleton.elim _ _⟩
  obtain ⟨c, hc0, hc⟩ := exists_smul_mem_specialUnitaryGroup hn hV
  let K : specialUnitaryGroup (Fin n) ℂ := ⟨c • V, hc⟩
  refine ⟨ConjAct.toConjAct K⁻¹ • τ, Eq.symm (Quotient.eq''.2 ⟨ConjAct.toConjAct K⁻¹, rfl⟩),
    fun x => ?_⟩
  have h1 : (τ.1 x).1 * K.1 = K.1 * M x := by
    rw [show K.1 = c • V from rfl, mul_smul_comm, smul_mul_assoc, h]
  change (K⁻¹ * τ.1 x * K⁻¹⁻¹).1 = M x
  rw [inv_inv, mul_assoc, Submonoid.coe_mul, Submonoid.coe_mul, h1, ← mul_assoc,
    ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one, one_mul]

theorem eq_of_kroneckerHom_eq [NeZero r] {e : Fin n × Fin r ≃ Fin p}
    {A A' : specialUnitaryGroup (Fin n) ℂ} {B : specialUnitaryGroup (Fin r) ℂ}
    (h : kroneckerHom e (A, B) = kroneckerHom e (A', B)) : A = A' :=
  Subtype.ext (eq_of_kronecker_eq B.2.1 ((reindex e e).injective (congrArg Subtype.val h)))

/-- A family of special unitary matrices whose tensor product with a representation is a
representation is itself a representation. -/
theorem exists_combine_eq [NeZero r] {e : Fin n × Fin r ≃ Fin p}
    {z : Subgroup.center (specialUnitaryGroup (Fin n) ℂ)}
    {z' : Subgroup.center (specialUnitaryGroup (Fin r) ℂ)}
    {w : Subgroup.center (specialUnitaryGroup (Fin p) ℂ)} (h : kroneckerHom e (z, z') = w)
    {σ : centralHolonomyVariety g (specialUnitaryGroup (Fin r) ℂ) z'}
    {τ : centralHolonomyVariety g (specialUnitaryGroup (Fin p) ℂ) w}
    {ρ : Option (Fin g × Fin 2) → specialUnitaryGroup (Fin n) ℂ}
    (hρ : ∀ x, τ.1 x = kroneckerHom e (ρ x, σ.1 x)) :
    ∃ ρ' : centralHolonomyVariety g (specialUnitaryGroup (Fin n) ℂ) z, ρ'.1 = ρ ∧
      τ = combine h σ ρ' := by
  refine ⟨⟨ρ, fun w hw => ?_, ?_⟩, rfl, Subtype.ext (funext hρ)⟩
  · have h1 : FreeGroup.lift τ.1 = (kroneckerHom e).comp ((FreeGroup.lift ρ).prod
        (FreeGroup.lift σ.1)) := FreeGroup.ext_hom _ _ fun x => by simp [hρ]
    have h2 := τ.2.1 w hw
    rw [h1, MonoidHom.comp_apply, MonoidHom.prod_apply, σ.2.1 w hw] at h2
    exact eq_of_kroneckerHom_eq (h2.trans (map_one _).symm)
  · refine eq_of_kroneckerHom_eq (B := z') (e := e) ?_
    rw [h, ← σ.2.2, ← hρ]
    exact τ.2.2

/-- Scalars times a tensor product of special unitary matrices. -/
def IsTwist (e : Fin n × Fin r ≃ Fin p) (l : Option (Fin g × Fin 2) → ℂ)
    (ω : Option (Fin g × Fin 2) → specialUnitaryGroup (Fin n) ℂ)
    (σ : Option (Fin g × Fin 2) → specialUnitaryGroup (Fin r) ℂ)
    (τ : Option (Fin g × Fin 2) → specialUnitaryGroup (Fin p) ℂ) : Prop :=
  ∀ x, (τ x).1 = l x • reindex e e ((ω x).1 ⊗ₖ (σ x).1)

theorem isClosed_setOf_isTwist {Y : Type*} [TopologicalSpace Y] (e : Fin n × Fin r ≃ Fin p)
    (l : Option (Fin g × Fin 2) → ℂ) (σ : Option (Fin g × Fin 2) → specialUnitaryGroup (Fin r) ℂ)
    {ω : Y → Option (Fin g × Fin 2) → specialUnitaryGroup (Fin n) ℂ}
    {τ : Y → Option (Fin g × Fin 2) → specialUnitaryGroup (Fin p) ℂ} (hω : Continuous ω)
    (hτ : Continuous τ) : IsClosed {y | IsTwist e l (ω y) σ (τ y)} := by
  refine (Set.ofPred_forall _).symm ▸ isClosed_iInter fun x => isClosed_eq
    (continuous_subtype_val.comp ((continuous_apply x).comp hτ))
    (continuous_matrix fun i j => continuous_const.mul (Continuous.mul ?_ continuous_const))
  exact (continuous_subtype_val.comp ((continuous_apply x).comp hω)).matrix_elem _ _

attribute [local instance] compactSpace_su compactSpace_variety t2Space_moduli

theorem isClosed_isTwist {d₁ : ZMod p} {d₂ : ZMod q} (e : Fin n × Fin r ≃ Fin p)
    (e₀ : Fin n × Fin s ≃ Fin q) (l : Option (Fin g × Fin 2) → ℂ)
    (σ : Option (Fin g × Fin 2) → specialUnitaryGroup (Fin r) ℂ)
    (σ₀ : Option (Fin g × Fin 2) → specialUnitaryGroup (Fin s) ℂ) :
    IsClosed {u : SpecialUnitaryModuli g p d₁ × SpecialUnitaryModuli g q d₂ |
      ∃ ω τ τ₀, IsTwist e l ω σ τ.1 ∧ IsTwist e₀ l ω σ₀ τ₀.1 ∧
        Quotient.mk'' τ = u.1 ∧ Quotient.mk'' τ₀ = u.2} := by
  let K : Set ((Option (Fin g × Fin 2) → specialUnitaryGroup (Fin n) ℂ) ×
      centralHolonomyVariety g _ (specialUnitaryCentre p d₁) ×
        centralHolonomyVariety g _ (specialUnitaryCentre q d₂)) :=
    {u | IsTwist e l u.1 σ u.2.1.1 ∧ IsTwist e₀ l u.1 σ₀ u.2.2.1}
  have hK : IsClosed K := (isClosed_setOf_isTwist e l σ continuous_fst
    (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).inter
    (isClosed_setOf_isTwist e₀ l σ₀ continuous_fst
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
  have h1 : {u : SpecialUnitaryModuli g p d₁ × SpecialUnitaryModuli g q d₂ |
      ∃ ω τ τ₀, IsTwist e l ω σ τ.1 ∧ IsTwist e₀ l ω σ₀ τ₀.1 ∧
        Quotient.mk'' τ = u.1 ∧ Quotient.mk'' τ₀ = u.2} =
      (fun u => (Quotient.mk'' u.2.1, Quotient.mk'' u.2.2)) '' K := by
    ext ⟨y, y₀⟩
    constructor
    · rintro ⟨ω, τ, τ₀, h, h₀, rfl, rfl⟩
      exact ⟨(ω, τ, τ₀), ⟨h, h₀⟩, rfl⟩
    · rintro ⟨⟨ω, τ, τ₀⟩, ⟨h, h₀⟩, h1⟩
      exact ⟨ω, τ, τ₀, h, h₀, congrArg Prod.fst h1, congrArg Prod.snd h1⟩
  rw [h1]
  exact (hK.isCompact.image ((continuous_quotient_mk'.comp
    (continuous_fst.comp continuous_snd)).prodMk (continuous_quotient_mk'.comp
      (continuous_snd.comp continuous_snd)))).isClosed

theorem finite_setOf_pow_eq_one (hp : 0 < p) : {z : ℂ | z ^ p = 1}.Finite :=
  (Polynomial.nthRoots p (1 : ℂ)).toFinset.finite_toSet.subset fun _ hz => by
    simpa [Polynomial.mem_nthRoots hp] using hz

variable {d : ZMod n} {d₁ : ZMod p} {d₂ : ZMod q}
  {z : Subgroup.center (specialUnitaryGroup (Fin r) ℂ)}
  {z₀ : Subgroup.center (specialUnitaryGroup (Fin s) ℂ)}
  {w₁ : Subgroup.center (specialUnitaryGroup (Fin k₀) ℂ)}
  {w₂ : Subgroup.center (specialUnitaryGroup (Fin k) ℂ)}
  {w : Subgroup.center (specialUnitaryGroup (Fin c) ℂ)}
  {σ : centralHolonomyVariety g (specialUnitaryGroup (Fin r) ℂ) z}
  {σ₀ : centralHolonomyVariety g (specialUnitaryGroup (Fin s) ℂ) z₀}
  {κ₁ : centralHolonomyVariety g (specialUnitaryGroup (Fin k₀) ℂ) w₁}
  {κ₂ : centralHolonomyVariety g (specialUnitaryGroup (Fin k) ℂ) w₂}

/-- **The tensor products of a class with `σ` and `σ₀` agree** after tensor products with
`σ₀ ⊗ σ*` and `σ ⊗ σ*`. -/
theorem combineModuli_combineModuli {e : Fin n × Fin r ≃ Fin p} {e₀ : Fin n × Fin s ≃ Fin q}
    (h : kroneckerHom e (specialUnitaryCentre n d, z) = specialUnitaryCentre p d₁)
    (h₀ : kroneckerHom e₀ (specialUnitaryCentre n d, z₀) = specialUnitaryCentre q d₂)
    {e₁ : Fin s × Fin r ≃ Fin k₀} {e₂ : Fin r × Fin r ≃ Fin k} {f₁ : Fin p × Fin k₀ ≃ Fin c}
    {f₂ : Fin q × Fin k ≃ Fin c}
    (hκ₁ : ∀ x, (κ₁.1 x).1 = reindex e₁ e₁ ((σ₀.1 x).1 ⊗ₖ (σ.1 x).1.map star))
    (hκ₂ : ∀ x, (κ₂.1 x).1 = reindex e₂ e₂ ((σ.1 x).1 ⊗ₖ (σ.1 x).1.map star))
    (h₁ : kroneckerHom f₁ (specialUnitaryCentre p d₁, w₁) = w)
    (h₂ : kroneckerHom f₂ (specialUnitaryCentre q d₂, w₂) = w) (x : SpecialUnitaryModuli g n d) :
    combineModuli h₁ κ₁ (combineModuli h σ x) = combineModuli h₂ κ₂ (combineModuli h₀ σ₀ x) := by
  induction x using Quotient.inductionOn' with | _ ρ
  let P : Fin c ≃ Fin c := f₁.symm.trans <| (e.symm.prodCongr e₁.symm).trans <|
    (Equiv.prodProdProdComm _ _ _ _).trans <| (e₀.prodCongr e₂).trans f₂
  have h3 (x) : ((combine h₁ κ₁ (combine h σ ρ)).1 x).1 =
      ((combine h₂ κ₂ (combine h₀ σ₀ ρ)).1 x).1.submatrix P P := by
    change reindex f₁ f₁ (reindex e e ((ρ.1 x).1 ⊗ₖ (σ.1 x).1) ⊗ₖ (κ₁.1 x).1) =
      (reindex f₂ f₂ (reindex e₀ e₀ ((ρ.1 x).1 ⊗ₖ (σ₀.1 x).1) ⊗ₖ (κ₂.1 x).1)).submatrix P P
    rw [hκ₁, hκ₂]
    ext i j
    simp [P]
    ring
  refine mk_eq_mk_iff.2 ⟨(1 : Matrix (Fin c) (Fin c) ℂ).submatrix P id, mem_unitaryGroup_iff'.2 ?_,
    fun x => ?_⟩
  · rw [star_eq_conjTranspose, conjTranspose_submatrix, conjTranspose_one,
      ← submatrix_mul _ _ _ _ _ P.bijective, Matrix.one_mul, submatrix_id_id]
  · rw [h3, ← submatrix_mul _ _ _ _ _ P.bijective, Matrix.mul_one]
    have h4 := submatrix_mul (1 : Matrix (Fin c) (Fin c) ℂ)
      ((combine h₂ κ₂ (combine h₀ σ₀ ρ)).1 x).1 P id id Function.bijective_id
    rwa [Matrix.one_mul] at h4

/-- **The pairs of classes that agree after tensor products with two fixed representations** are
the tensor products of one class with `σ` and `σ₀`, and those of a closed set that has none of
these. -/
theorem IsAdjointIrreducible.exists_isClosed [NeZero n] [NeZero r] [NeZero s]
    (hσ : IsAdjointIrreducible fun x => (σ.1 x).1) (hr : n ^ 2 + 1 < r ^ 2)
    (hr' : (q * s) ^ 2 + 1 < r ^ 2) {e : Fin n × Fin r ≃ Fin p} {e₀ : Fin n × Fin s ≃ Fin q}
    (h : kroneckerHom e (specialUnitaryCentre n d, z) = specialUnitaryCentre p d₁)
    (h₀ : kroneckerHom e₀ (specialUnitaryCentre n d, z₀) = specialUnitaryCentre q d₂)
    {e₁ : Fin s × Fin r ≃ Fin k₀} {e₂ : Fin r × Fin r ≃ Fin k} {f₁ : Fin p × Fin k₀ ≃ Fin c}
    {f₂ : Fin q × Fin k ≃ Fin c}
    (hκ₁ : ∀ x, (κ₁.1 x).1 = reindex e₁ e₁ ((σ₀.1 x).1 ⊗ₖ (σ.1 x).1.map star))
    (hκ₂ : ∀ x, (κ₂.1 x).1 = reindex e₂ e₂ ((σ.1 x).1 ⊗ₖ (σ.1 x).1.map star))
    (h₁ : kroneckerHom f₁ (specialUnitaryCentre p d₁, w₁) = w)
    (h₂ : kroneckerHom f₂ (specialUnitaryCentre q d₂, w₂) = w) :
    ∃ C : Set (SpecialUnitaryModuli g p d₁ × SpecialUnitaryModuli g q d₂), IsClosed C ∧
      (∀ x, (combineModuli h σ x, combineModuli h₀ σ₀ x) ∉ C) ∧
      ∀ y y₀, combineModuli h₁ κ₁ y = combineModuli h₂ κ₂ y₀ →
        (∃ x, combineModuli h σ x = y ∧ combineModuli h₀ σ₀ x = y₀) ∨ (y, y₀) ∈ C := by
  have hp : p = n * r := by simpa using (Fintype.card_congr e).symm
  have hq : q = n * s := by simpa using (Fintype.card_congr e₀).symm
  have hn : 0 < n := Nat.pos_of_neZero n
  have hp0 : 0 < p := hp ▸ Nat.mul_pos hn (Nat.pos_of_neZero r)
  let L : Set (Option (Fin g × Fin 2) → ℂ) := {l | (∀ x, l x ^ p = 1) ∧ ∃ x, l x ^ n ≠ 1}
  have hL : L.Finite := (Set.Finite.pi' fun _ => finite_setOf_pow_eq_one hp0).subset fun l hl =>
    hl.1
  refine ⟨⋃ l ∈ L, _, hL.isClosed_biUnion fun l _ => isClosed_isTwist e e₀ l σ.1 σ₀.1,
    fun x hx => ?_, fun y y₀ hy => ?_⟩
  · simp only [Set.mem_iUnion] at hx
    obtain ⟨l, ⟨hl, x₀, hx₀⟩, ω, τ, τ₀, hτ, -, h3, -⟩ := hx
    induction x using Quotient.inductionOn' with | _ ρ
    obtain ⟨V, hV, h4⟩ := mk_eq_mk_iff.1 h3
    have hl0 : ∀ x, l x ≠ 0 := fun x h5 => by
      simpa [h5, hp0.ne'] using hl x
    obtain ⟨S, hS, -, h5⟩ := hσ.exists_intertwiner (fun x => (σ.1 x).2.1) hr e
      (A := fun x => (ρ.1 x).1) (B := fun x => l x • (ω x).1) (fun x => by
        rw [isUnit_iff_isUnit_det, det_smul, (mem_specialUnitaryGroup_iff.1 (ω x).2).2, mul_one]
        exact (IsUnit.mk0 _ (hl0 x)).pow _) hV fun x => by
        have h6 := h4 x
        rw [hτ x] at h6
        rw [smul_kronecker]
        exact h6
    have h6 := congrArg det (h5 x₀)
    rw [det_mul, det_mul, det_smul, (mem_specialUnitaryGroup_iff.1 (ω x₀).2).2,
      (mem_specialUnitaryGroup_iff.1 (ρ.1 x₀).2).2, mul_one, mul_one, Fintype.card_fin] at h6
    have h7 : S.det ≠ 0 := fun h7 => by
      have h8 := congrArg det (mem_unitaryGroup_iff.1 hS)
      rw [det_mul, h7, zero_mul, det_one] at h8
      exact zero_ne_one h8
    exact hx₀ (mul_eq_right₀ h7 |>.1 h6)
  · induction y using Quotient.inductionOn' with | _ τ
    induction y₀ using Quotient.inductionOn' with | _ τ₀
    obtain ⟨V, hV, h3⟩ := mk_eq_mk_iff.1 hy
    let F₁ := ((Equiv.refl (Fin p)).prodCongr e₁).trans f₁
    let F₂ := ((Equiv.refl (Fin q)).prodCongr e₂).trans f₂
    obtain ⟨ω, E, B, hω, hE, hB, hτE, hτB⟩ := hσ.exists_commonFactor (fun x => (σ.1 x).2.1)
      (σ₀ := fun x => (σ₀.1 x).1) (fun x => (σ₀.1 x).2.1) (τ := fun x => (τ.1 x).1)
      (fun x => (τ.1 x).2.1) (τ₀ := fun x => (τ₀.1 x).1) (fun x => (τ₀.1 x).2.1) (n := n)
      (by simpa using hp) (by simpa using hq) (by simpa using hr') (T := V.submatrix F₁ F₂) (by
        rw [conjTranspose_submatrix, submatrix_mul_equiv]
        exact (congrArg (fun M => M.submatrix F₂ F₂) (mem_unitaryGroup_iff'.1 hV)).trans
          (submatrix_one_equiv F₂)) fun x => by
      have h4 := congrArg (fun M => M.submatrix F₁ F₂) (h3 x)
      have h5 : ((combine h₁ κ₁ τ).1 x).1.submatrix F₁ F₁ =
          (τ.1 x).1 ⊗ₖ ((σ₀.1 x).1 ⊗ₖ (σ.1 x).1.map star) := by
        change (reindex f₁ f₁ ((τ.1 x).1 ⊗ₖ (κ₁.1 x).1)).submatrix F₁ F₁ = _
        rw [hκ₁]
        ext
        simp [F₁]
      have h6 : ((combine h₂ κ₂ τ₀).1 x).1.submatrix F₂ F₂ =
          (τ₀.1 x).1 ⊗ₖ ((σ.1 x).1 ⊗ₖ (σ.1 x).1.map star) := by
        change (reindex f₂ f₂ ((τ₀.1 x).1 ⊗ₖ (κ₂.1 x).1)).submatrix F₂ F₂ = _
        rw [hκ₂]
        ext
        simp [F₂]
      rw [← h5, ← h6, submatrix_mul_equiv, submatrix_mul_equiv]
      exact h4
    -- the two representations in the bases of the common factor
    obtain ⟨τ', hτ', hM⟩ := exists_mk_eq τ (M := fun x => reindex e e (ω x ⊗ₖ (σ.1 x).1))
      (V := E.submatrix id e.symm) (mem_unitaryGroup_iff'.2 (by
        rw [star_eq_conjTranspose, conjTranspose_submatrix,
          ← submatrix_mul _ _ _ _ _ Function.bijective_id, hE, submatrix_one_equiv])) fun x => by
      have h4 := congrArg (fun M => M.submatrix id e.symm) (hτE x)
      rwa [submatrix_mul _ _ _ _ _ Function.bijective_id, submatrix_id_id,
        submatrix_mul _ _ _ _ _ e.symm.bijective] at h4
    obtain ⟨τ₀', hτ₀', hM₀⟩ := exists_mk_eq τ₀ (M := fun x => reindex e₀ e₀ (ω x ⊗ₖ (σ₀.1 x).1))
      (V := Bᴴ.submatrix id e₀.symm) (mem_unitaryGroup_iff.2 (by
        rw [star_eq_conjTranspose, conjTranspose_submatrix, conjTranspose_conjTranspose,
          ← submatrix_mul _ _ _ _ _ e₀.symm.bijective, hB, submatrix_id_id])) fun x => by
      have hB' : B * Bᴴ = 1 := (mul_eq_one_comm_of_equiv e₀.symm).1 hB
      have h4 : (τ₀.1 x).1 * Bᴴ = Bᴴ * ω x ⊗ₖ (σ₀.1 x).1 := by
        have h5 := congrArg (fun M => Bᴴ * M * Bᴴ) (hτB x)
        simp only [Matrix.mul_assoc, hB', Matrix.mul_one] at h5
        rw [h5, ← Matrix.mul_assoc, hB, Matrix.one_mul]
      have h5 := congrArg (fun M => M.submatrix id e₀.symm) h4
      rwa [submatrix_mul _ _ _ _ _ Function.bijective_id, submatrix_id_id,
        submatrix_mul _ _ _ _ _ e₀.symm.bijective] at h5
    rw [hτ', hτ₀']
    choose l hl0 hl using fun x => exists_smul_mem_specialUnitaryGroup hn (hω x)
    by_cases h1 : ∀ x, (ω x).det = 1
    · left
      obtain ⟨ρ, hρ, hρ'⟩ := exists_combine_eq h (σ := σ) (τ := τ')
        (ρ := fun x => ⟨ω x, mem_specialUnitaryGroup_iff.2 ⟨hω x, h1 x⟩⟩)
        fun x => Subtype.ext (hM x)
      obtain ⟨ρ₀, hρ₀, hρ₀'⟩ := exists_combine_eq h₀ (σ := σ₀) (τ := τ₀')
        (ρ := fun x => ⟨ω x, mem_specialUnitaryGroup_iff.2 ⟨hω x, h1 x⟩⟩)
        fun x => Subtype.ext (hM₀ x)
      obtain rfl : ρ = ρ₀ := Subtype.ext (hρ.trans hρ₀.symm)
      exact ⟨Quotient.mk'' ρ, by rw [hρ']; rfl, by rw [hρ₀']; rfl⟩
    · right
      have h4 (x) : (τ'.1 x).1 = (l x)⁻¹ • (kroneckerHom e (⟨_, hl x⟩, σ.1 x)).1 := by
        rw [hM, coe_kroneckerHom, smul_kronecker]
        exact (inv_smul_smul₀ (hl0 x) _).symm
      obtain ⟨x₀, hx₀⟩ := not_forall.1 h1
      refine Set.mem_iUnion₂.2 ⟨fun x => (l x)⁻¹, ⟨fun x => ?_, x₀, fun h5 => hx₀ ?_⟩,
        fun x => ⟨_, hl x⟩, τ', τ₀', h4, fun x => ?_, rfl, rfl⟩
      · have h5 := congrArg det (h4 x)
        rw [(mem_specialUnitaryGroup_iff.1 (τ'.1 x).2).2, det_smul,
          (mem_specialUnitaryGroup_iff.1 (kroneckerHom e _).2).2, mul_one, Fintype.card_fin] at h5
        exact h5.symm
      · have h6 := (mem_specialUnitaryGroup_iff.1 (hl x₀)).2
        rw [det_smul, Fintype.card_fin] at h6
        rw [inv_pow, inv_eq_one] at h5
        rwa [h5, one_mul] at h6
      · rw [hM₀, smul_kronecker]
        exact (inv_smul_smul₀ (hl0 x) _).symm

end TwistedModuli
