/-
Deformations of representations in which the leading terms of all invariant holomorphic vector
fields on the moduli space vanish.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Marking.Automorphism
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.FlatDirection
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.TwistMap

/-!
# Deformations without leading terms

The twists by characters and the mapping classes act on the moduli space of flat connections by
diffeomorphisms that permute the complex structures of the points of Teichmüller space.  They carry
to each other the deformations of representations in the direction of which all holomorphic vector
fields that are invariant under the twists have leading term zero.

## Main definitions

* `FurtherTheory.Faithful.teichmullerStructure`: the complex structures;
* `FurtherTheory.Faithful.IsFlatVelocity`: the deformations, given by their velocity.

## Main results

* `FurtherTheory.Faithful.IsFlatVelocity.conjugate`, `FurtherTheory.Faithful.IsFlatVelocity.twist`,
  `FurtherTheory.Faithful.IsFlatVelocity.precomp`
-/

open FlatConnection Matrix QuantumRep.SUn
open scoped ContDiff Manifold MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d)

/-- The complex structures of the points of Teichmüller space. -/
def teichmullerStructure (h : {h : SurfaceGroupExtension g →* SL(2, ℝ) // IsTeichmullerPoint h}) :
    irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) →
      EuclideanSpace ℝ (Fin (moduliDim g n)) :=
  Q.complexStructure h.1 h.2

/-- The twists permute the complex structures and normalise each other. -/
theorem isFieldSymmetry_twistHomeomorph (χ : Fin g × Fin 2 → ZMod n) :
    letI := Q.charted
    IsFieldSymmetry (𝓡 (moduliDim g n)) (teichmullerStructure Q) twistModuli
      (twistHomeomorph Q χ) := by
  let := Q.charted
  have : NeZero n := ⟨Q.rank_pos.ne'⟩
  have hχ : ∀ χ, ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)) ∞
      (twistModuli χ : irreducibleModuli g n d → irreducibleModuli g n d) := fun χ =>
    haveI := Q.isManifold
    IsModuliAtlas.contMDiff_twistModuli χ Q.smooth_iff (two_pos.trans_le Q.two_le_genus)
  exact ⟨hχ χ, hχ (-χ), fun h => ⟨h, (isHolomorphicSelfMap_twistModuli Q h.2 χ).2⟩, fun χ' =>
    ⟨χ', fun m => by rw [coe_twistHomeomorph, twistModuli_add, twistModuli_add, add_comm]⟩⟩

/-- The conjugate of a twist by a mapping class is a twist. -/
theorem exists_precompModuli_twistModuli [NeZero n] (α : SurfaceGroupExtension.centreAut g)
    (χ : Fin g × Fin 2 → ZMod n) : ∃ χ', ∀ m : irreducibleModuli g n d,
      precompModuli α (twistModuli χ m) = twistModuli χ' (precompModuli α m) := by
  choose a ha using fun x : Fin g × Fin 2 =>
    exists_mk_map_some_eq (α.1 (PresentedGroup.of (some x)))
  refine ⟨fun x => (FreeGroup.lift (fun x => Multiplicative.ofAdd (χ x)) (a x)).toAdd, fun m =>
    Subtype.ext (eq_twistModuli _ ?_)⟩
  obtain ⟨ρ, ρ', hρ, hρ', h⟩ := isTwist_twistModuli χ m
  refine ⟨α⁻¹ • ρ, α⁻¹ • ρ', congrArg (α⁻¹ • ·) hρ, congrArg (α⁻¹ • ·) hρ', fun x => ?_⟩
  have hx : ∀ ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d), (α⁻¹ • ρ).1 (some x) =
      extensionHom ρ (PresentedGroup.mk _ (FreeGroup.map some (a x))) := fun ρ => by
    rw [ha, ← extensionHom_inv_smul]
    exact (PresentedGroup.toGroup.of (α⁻¹ • ρ).2.1).symm
  rw [hx, hx, lift_twist h]

/-- The mapping classes permute the complex structures and normalise the twists. -/
theorem exists_isFieldSymmetry_precomp (α : SurfaceGroupExtension.centreAut g) :
    letI := Q.charted
    ∃ T : irreducibleModuli g n d ≃ₜ irreducibleModuli g n d, ⇑T = precompModuli α ∧
      IsFieldSymmetry (𝓡 (moduliDim g n)) (teichmullerStructure Q) twistModuli T := by
  let := Q.charted
  have := Q.isManifold
  have : NeZero n := ⟨Q.rank_pos.ne'⟩
  obtain ⟨F, hF⟩ := IsModuliAtlas.exists_diffeomorph Q.smooth_iff
    (two_pos.trans_le Q.two_le_genus) α
  refine ⟨F.toHomeomorph, hF, ⟨F.contMDiff, F.symm.contMDiff, ?_, fun χ => ?_⟩⟩
  · rintro ⟨h, hh⟩
    obtain ⟨h, rfl⟩ : ∃ h', h'.comp α.1.toMonoidHom = h :=
      ⟨h.comp (α⁻¹).1.toMonoidHom, MonoidHom.ext fun x => congrArg h (α.1.symm_apply_apply x)⟩
    have hh' : IsTeichmullerPoint h := by
      convert Marking.isTeichmullerPoint_comp hh α⁻¹
      exact MonoidHom.ext fun x => congrArg h (α.1.apply_symm_apply x).symm
    refine ⟨⟨h, hh'⟩, fun m v => ?_⟩
    rw [show ⇑F.toHomeomorph = precompModuli α from hF]
    exact dPrecomp_complexStructure Q α hh' hh m v
  · obtain ⟨χ', h⟩ := exists_precompModuli_twistModuli (d := d) α χ
    exact ⟨χ', fun m => by
      show F _ = twistModuli χ' (F m)
      rw [hF, h]⟩

/-- All invariant fields vanish to the order `l + 1` at the class of `ρ`, and their leading terms
are zero in the direction of a deformation of `ρ` with the velocity `c`. -/
def IsFlatVelocity (l : ℕ) (ρ : IrreducibleRep g n d)
    (c : FreeGroup (Fin g × Fin 2) → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  letI := Q.charted
  ∃ γ : ℝ → IrreducibleRep g n d, IsSmoothRepCurve γ ∧ γ 0 = ρ ∧ velocity γ = c ∧
    IsFlatDirection (𝓡 (moduliDim g n)) (teichmullerStructure Q) twistModuli l ρ.toModuli
      (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ t).toModuli) 0 (1 : ℝ))

namespace IsFlatVelocity

variable {Q} {l : ℕ} {ρ : IrreducibleRep g n d}
  {c : FreeGroup (Fin g × Fin 2) → Matrix (Fin n) (Fin n) ℂ} (h : IsFlatVelocity Q l ρ c)

include h

/-- Conjugation moves the velocity. -/
theorem conjugate (k : specialUnitaryGroup (Fin n) ℂ) :
    IsFlatVelocity Q l (Faithful.conjugate k ρ) fun w => k.1 * c w * star k.1 := by
  let := Q.charted
  obtain ⟨γ, hγ, rfl, rfl, h⟩ := h
  refine ⟨fun t => Faithful.conjugate k (γ t), isSmoothRepCurve_conjugate hγ k, rfl,
    funext (velocity_conjugate hγ k), ?_⟩
  have e : (fun t => (Faithful.conjugate k (γ t)).toModuli) = fun t => (γ t).toModuli :=
    funext fun t => toModuli_conjugate k (γ t)
  rw [toModuli_conjugate]
  exact (congrArg (fun F : ℝ → irreducibleModuli g n d => IsFlatDirection (𝓡 (moduliDim g n))
    (teichmullerStructure Q) twistModuli l (γ 0).toModuli
      (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) F 0 (1 : ℝ))) e).mpr h

/-- A symmetry of the moduli space that comes from a map of representations. -/
theorem map {R : IrreducibleRep g n d → IrreducibleRep g n d}
    {T : irreducibleModuli g n d → irreducibleModuli g n d}
    (hT : letI := Q.charted
      ∃ T' : irreducibleModuli g n d ≃ₜ irreducibleModuli g n d, ⇑T' = T ∧
        IsFieldSymmetry (𝓡 (moduliDim g n)) (teichmullerStructure Q) twistModuli T')
    (hRT : ∀ ρ, (R ρ).toModuli = T ρ.toModuli)
    (hR : ∀ γ : ℝ → IrreducibleRep g n d, IsSmoothRepCurve γ → IsSmoothRepCurve fun t => R (γ t)) :
    ∃ γ : ℝ → IrreducibleRep g n d, velocity γ = c ∧
      IsFlatVelocity Q l (R ρ) (velocity fun t => R (γ t)) := by
  let := Q.charted
  have := Q.isManifold
  have hg := two_pos.trans_le Q.two_le_genus
  obtain ⟨T, rfl, hT⟩ := hT
  obtain ⟨γ, hγ, rfl, hv, h⟩ := h
  refine ⟨γ, hv, fun t => R (γ t), hR γ hγ, rfl, rfl, ?_⟩
  have h1 := mfderiv_comp (0 : ℝ) ((hT.contMDiff (γ 0).toModuli).mdifferentiableAt (by simp))
    ((IsModuliAtlas.contMDiffAt_toModuli Q.smooth_iff hg
      (isSmoothRepCurve_iff.1 hγ 0)).mdifferentiableAt (by simp))
  have h2 := h.map hT fun χ => IsModuliAtlas.contMDiff_twistModuli χ Q.smooth_iff hg
  have e : (fun t => (R (γ t)).toModuli) = T ∘ fun t => (γ t).toModuli :=
    funext fun t => hRT (γ t)
  rw [hRT]
  refine (congrArg (fun F : ℝ → irreducibleModuli g n d => IsFlatDirection (𝓡 (moduliDim g n))
    (teichmullerStructure Q) twistModuli l (T (γ 0).toModuli)
      (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) F 0 (1 : ℝ))) e).mpr ?_
  exact (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n)) =>
    IsFlatDirection (𝓡 (moduliDim g n)) (teichmullerStructure Q) twistModuli l
      (T (γ 0).toModuli) (L 1)) h1).mpr h2

/-- Twists do not change the velocity. -/
theorem twist (χ : Fin g × Fin 2 → ZMod n) : IsFlatVelocity Q l (twistRep χ ρ) c := by
  obtain ⟨γ, rfl, h1⟩ := h.map ⟨_, rfl, isFieldSymmetry_twistHomeomorph Q χ⟩
    (toModuli_twistRep χ)
    fun _ => isSmoothRepCurve_twistRep χ
  rwa [velocity_twistRep_eq] at h1

/-- Mapping classes compose the velocity with an automorphism. -/
theorem precomp (α : SurfaceGroupExtension.centreAut g) :
    ∃ c', IsFlatVelocity Q l (precompRep α ρ) c' ∧ ∀ w w',
      PresentedGroup.mk (surfaceExtensionRels g) (FreeGroup.map some w') =
        α.1 (PresentedGroup.mk _ (FreeGroup.map some w)) → c' w = c w' := by
  obtain ⟨γ, rfl, h1⟩ := h.map (exists_isFieldSymmetry_precomp Q α) (toModuli_precompRep α)
    fun _ hγ => isSmoothRepCurve_precompRep hγ α
  exact ⟨_, h1, fun w w' hw => velocity_precompRep hw γ⟩

/-- The velocity is determined by its values at the generators. -/
theorem of_eq {c₀ : ρ.tangentCocycles}
    (hc : ∀ x, c (FreeGroup.of x) = c₀.1 (FreeGroup.of x)) : IsFlatVelocity Q l ρ c₀.1 := by
  obtain ⟨γ, hγ, h0, rfl, h⟩ := h
  exact ⟨γ, hγ, h0, congrArg Subtype.val (tangentCocycles_ext (c := hγ.velocityCocycle h0) hc), h⟩

end IsFlatVelocity

end FurtherTheory.Faithful

end
