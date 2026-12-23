/-
Sections of rank one of the adjoint bundle of a twisted representation.
-/
import Canon.Lemmas.FurtherProofs.TwistedModuli.AdjointFunctions
import Canon.Lemmas.FurtherProofs.TwistedModuli.Conjugate
import Canon.Lemmas.FurtherProofs.UnitaryBundles.PolarFrames

/-!
# Sections of rank one of the adjoint bundle

Let `ρ` be a special unitary representation of an extension of the group of a closed surface, such
that the kernel of the extension acts by scalars.  Then the group of the surface acts on the
matrices by conjugation with `ρ`.  The flat bundle of this action has a section with poles in one
orbit that has rank at most one at every point and is not zero.

## Main results

* `TwistedModuli.exists_kronecker_conj_eq`: the action on homomorphisms.
* `TwistedModuli.exists_section_rank_le_one`: **a section of rank one.**
-/

noncomputable section

open UpperHalfPlane Matrix UnitaryBundles CurveField FlatConnection LowDimensionalTopology.TwistedHodge
open QuantumRep.SUn FurtherProofs.LaszloSection
open scoped MatrixGroups Kronecker

namespace TwistedModuli

/-- **The bundle of homomorphisms.**  Two special unitary representations of an extension of `Γ` for
which the kernel acts by the same scalars have a representation of `Γ` on the matrices. -/
theorem exists_kronecker_conj_eq {Γ Γ' a b c : Type*} [Group Γ] [Group Γ'] [Fintype a] [Fintype b]
    [Fintype c] [DecidableEq a] [DecidableEq b] [DecidableEq c] {π : Γ' →* Γ}
    (hπ : Function.Surjective π) {ρ : Γ' →* specialUnitaryGroup a ℂ}
    {ρ₀ : Γ' →* specialUnitaryGroup b ℂ}
    (h : ∀ γ, π γ = 1 → ∃ t : ℂ, (ρ γ).1 = t • 1 ∧ (ρ₀ γ).1 = t • 1) (e : a × b ≃ c) :
    ∃ σ : Γ →* specialUnitaryGroup c ℂ,
      ∀ γ, (σ (π γ)).1 = reindex e e ((ρ γ).1 ⊗ₖ (ρ₀ γ).1.map star) := by
  refine ⟨π.liftOfSurjective hπ ⟨(kroneckerHom e).comp (ρ.prod ((conjHom b).comp ρ₀)), fun γ hγ =>
    Subtype.ext ?_⟩, fun γ => congrArg Subtype.val (π.liftOfRightInverse_comp_apply _ _ _ γ)⟩
  obtain ⟨t, h1, h2⟩ := h γ hγ
  have h3 : (ρ₀ γ).1 * star (ρ₀ γ).1 = 1 := mem_unitaryGroup_iff.1 (ρ₀ γ).2.1
  have h4 : (t • 1 : Matrix b b ℂ).map star = star t • 1 := by
    ext i i'
    by_cases hi : i = i' <;> simp [hi, one_apply]
  rw [h2, star_smul, star_one, smul_mul_smul_comm, mul_one] at h3
  change reindex e e ((ρ γ).1 ⊗ₖ (ρ₀ γ).1.map star) = 1
  rw [h1, h2, h4, smul_kronecker, ← kronecker_smul, smul_smul, h3, one_kronecker_one, reindex_apply,
    submatrix_one_equiv]

variable {D : Set ℍ} {n : ℕ} {Γ Γ' : Type} [Group Γ] [Group Γ'] {j : Γ →* SL(2, ℝ)} {π : Γ' →* Γ}
  {ρ : Γ' →* specialUnitaryGroup (Fin n) ℂ} {A : Type} [CommRing A] [Algebra ℂ A]
  {v : {z // z ∉ D} → A →ₐ[ℂ] ℂ}

/-- The tensor product with a complex conjugate acts on the matrices from both sides. -/
theorem of_reindex_kronecker_mul {n N : ℕ} (e : Fin n × Fin n ≃ Fin N)
    (A B : Matrix (Fin n) (Fin n) ℂ) (F : Matrix (Fin N) (Fin N) ℂ) (l : Fin N) :
    (of fun p q => (reindex e e (A ⊗ₖ B.map star) * F) (e (p, q)) l) =
      A * (of fun p q => F (e (p, q)) l) * star B := by
  ext p q
  simp only [of_apply, mul_apply, ← e.sum_comp, reindex_apply, submatrix_apply, e.symm_apply_apply,
    kroneckerMap_apply, map_apply, Fintype.sum_prod_type, star_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A section of rank one from a frame.  The representation `σ` is the tensor product of
`ρ` with its complex conjugate. -/
theorem exists_section_rank_le_one_of_isPolarFrame [IsDomain A]
    [IsCurveField ℂ (FractionRing A)] [NeZero n] (hv : IsChart j D v)
    (hπ : Function.Surjective π) {N : ℕ} (e : Fin n × Fin n ≃ Fin N)
    {σ : Γ →* specialUnitaryGroup (Fin N) ℂ}
    (hσ : ∀ γ, (σ (π γ)).1 = reindex e e ((ρ γ).1 ⊗ₖ (ρ γ).1.map star)) {k : ℕ}
    {F : ℂ → Matrix (Fin N) (Fin N) ℂ} (hF : IsPolarFrame j D σ k F) :
    ∃ (k : ℕ) (x : {z // z ∉ D} → Matrix (Fin n) (Fin n) ℂ),
      (∀ a b, HasPoles k fun z => x z a b) ∧
      (∀ γ (z z' : {z // z ∉ D}), j (π γ) • z.1 = z' → x z' * (ρ γ).1 = (ρ γ).1 * x z) ∧
      (∃ z, x z ≠ 0) ∧ ∀ z, (x z).rank ≤ 1 := by
  let G : Matrix (Fin n × Fin n) (Fin n × Fin n) (polarFunctions D) :=
    of fun p q => ⟨fun z => F z (e p) (e q), k, hF.hasPoles _ _⟩
  have hG (z) : valueAt z G = (F z).submatrix e e := rfl
  have hdet : G.det = 1 := Subtype.ext <| funext fun z => by
    rw [← det_valueAt, hG, det_submatrix_equiv_self, hF.det_eq_one z z.2]
    rfl
  obtain ⟨X, hX, hX0, h⟩ := exists_adjointFunction_rank_le_one hv hπ (F := G) (fun l γ z z' h => by
    have h1 : valueAt z' (of fun p q => G (p, q) l) =
        (ρ γ).1 * valueAt z (of fun p q => G (p, q) l) * star (ρ γ).1 := by
      refine Eq.trans ?_ (of_reindex_kronecker_mul e (ρ γ).1 (ρ γ).1 (F z) (e l))
      have h2 := hF.apply_smul (π γ) z.1
      rw [h, hσ] at h2
      exact Matrix.ext fun p q => congrFun₂ h2 _ _
    rw [h1, mul_assoc, mem_unitaryGroup_iff'.1 (ρ γ).2.1, mul_one]) hdet
  choose m hm using fun a b => (X a b).2
  refine ⟨Finset.univ.sup fun p : Fin n × Fin n => m p.1 p.2, fun z => valueAt z X, fun a b =>
    (hm a b).mono (Finset.le_sup (f := fun p : Fin n × Fin n => m p.1 p.2)
      (Finset.mem_univ (a, b))), hX, ?_, h⟩
  by_contra! h0
  exact hX0 (Matrix.ext fun a b => Subtype.ext (funext fun z => congrFun₂ (h0 z) a b))

/-- **A section of rank one of the adjoint bundle** of a representation of an extension of the group
of a closed surface. -/
theorem exists_section_rank_le_one [IsDomain A] [IsCurveField ℂ (FractionRing A)] [NeZero n] {g : ℕ}
    (hg : 2 ≤ g) {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h)
    (hv : IsChart (mirrorHom h) D v) {π : Γ' →* RelatorGroup g} (hπ : Function.Surjective π)
    (hρ : ∀ γ, π γ = 1 → ∃ t : ℂ, (ρ γ).1 = t • 1) :
    ∃ (k : ℕ) (x : {z // z ∉ D} → Matrix (Fin n) (Fin n) ℂ),
      (∀ a b, HasPoles k fun z => x z a b) ∧
      (∀ γ (z z' : {z // z ∉ D}), mirrorHom h (π γ) • z.1 = z' →
        x z' * (ρ γ).1 = (ρ γ).1 * x z) ∧
      (∃ z, x z ≠ 0) ∧ ∀ z, (x z).rank ≤ 1 := by
  obtain ⟨σ, hσ⟩ := exists_kronecker_conj_eq hπ (ρ := ρ) (ρ₀ := ρ)
    (fun γ hγ => (hρ γ hγ).imp fun t ht => ⟨ht, ht⟩) finProdFinEquiv
  have : NeZero (n * n) := ⟨mul_ne_zero (NeZero.ne n) (NeZero.ne n)⟩
  obtain ⟨S, -, ⟨q, hq⟩, hS⟩ := hv.exists_finite
  obtain ⟨k, F, hF, -⟩ := exists_isPolarFrame hg hh ⟨q, (hS q).2 ⟨1, by simpa using hq⟩⟩
    hv.smul_mem_iff σ
  exact exists_section_rank_le_one_of_isPolarFrame hv hπ _ hσ (hF σ)

end TwistedModuli
