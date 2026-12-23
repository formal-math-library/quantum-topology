import Canon.Lemmas.FoundationalLemmas.Isocrystal.MultiplicativeGroup
import Canon.Lemmas.FoundationalLemmas.Isocrystal.Slope

/-!
# Values of the slope morphism

For `G = 𝔾ₘ` and `b = p ^ m`, the slope morphism puts the character of weight `n` in slope `n m`
alone, which fixes the sign convention: `ν_b` is the valuation of `b`. The slope grading only
depends on the class of `b` in `B(G)`, up to an isomorphism of isocrystals.
-/

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory WittVector TensorProduct
open scoped Isocrystal

namespace FoundationalLemmas.Isocrystal

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]

/-- An isomorphism of isocrystals matches the slope subspaces of each slope. -/
theorem mem_slopeSubspace_equiv_iff {V V' : Type} [AddCommGroup V] [WittVector.Isocrystal p k V]
    [AddCommGroup V'] [WittVector.Isocrystal p k V'] (e : V ≃ᶠⁱ[p, k] V') (q : ℚ) (x : V) :
    e.toLinearEquiv x ∈ WittVector.Isocrystal.slopeSubspace p k V' q ↔
      x ∈ WittVector.Isocrystal.slopeSubspace p k V q := by
  refine ⟨fun h => ?_, fun h => map_mem_slopeSubspace
    ⟨e.toLinearEquiv.toLinearMap, e.frob_equivariant⟩ q h⟩
  have h' := map_mem_slopeSubspace ⟨e.toLinearEquiv.symm.toLinearMap, fun y => by
    apply e.toLinearEquiv.injective
    simp only [LinearEquiv.coe_coe, ← e.frob_equivariant, LinearEquiv.apply_symm_apply]⟩ q h
  simpa only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using h'

/-- The slope subspaces of `ν_b` only depend on the class of `b`, up to an isomorphism. -/
theorem exists_equiv_slopeMorphism
    {G : CommAlgCat.{0} (FractionRing.frobeniusFixedField p k) ⥤ GrpCat.{0}}
    {b d : G.obj (CommAlgCat.of (FractionRing.frobeniusFixedField p k) K(p, k))}
    (h : (Quot.mk _ b : KottwitzSet p k G) = Quot.mk _ d) {V : Type} [AddCommGroup V]
    [Module (FractionRing.frobeniusFixedField p k) V] (ρ : AlgebraicGroup.Representation G V) :
    ∃ e : IsocrystalOfElement b ρ ≃ₗ[K(p, k)] IsocrystalOfElement d ρ, ∀ (q : ℚ) (x),
      e x ∈ GIsocrystal.slopeMorphism d ρ q ↔ x ∈ GIsocrystal.slopeMorphism b ρ q := by
  obtain ⟨e⟩ := nonempty_isocrystalEquiv_of_mk_eq h ρ
  exact ⟨e.toLinearEquiv, mem_slopeSubspace_equiv_iff e⟩

/-- The isocrystal of `p ^ m` in the character of weight `n` of `𝔾ₘ` is the standard one of slope
`n m`. -/
theorem nonempty_character_equiv_standard (m n : ℤ) :
    Nonempty (IsocrystalOfElement (primePower p k m)
      (character (FractionRing.frobeniusFixedField p k) n) ≃ᶠⁱ[p, k]
      StandardOneDimIsocrystal p k (n * m)) := by
  let e : IsocrystalOfElement (primePower p k m)
      (character (FractionRing.frobeniusFixedField p k) n) ≃ₗ[K(p, k)]
      StandardOneDimIsocrystal p k (n * m) :=
    AlgebraTensorModule.rid (FractionRing.frobeniusFixedField p k) K(p, k) K(p, k)
  refine ⟨⟨e, fun x => ?_⟩⟩
  induction x using TensorProduct.induction_on with
  | zero =>
    change Φ(p, k) (e (0 : IsocrystalOfElement (primePower p k m)
        (character (FractionRing.frobeniusFixedField p k) n))) =
      e (Φ(p, k) (0 : IsocrystalOfElement (primePower p k m)
        (character (FractionRing.frobeniusFixedField p k) n)))
    simp only [map_zero]
  | tmul a c =>
    change (p : K(p, k)) ^ (n * m) * φ(p, k) (c • a) =
      AlgebraTensorModule.rid (FractionRing.frobeniusFixedField p k) K(p, k) K(p, k)
        (((Units.mk0 _ (zpow_ne_zero m (FractionRing.p_nonzero p k)) : K(p, k)ˣ) ^ n).val •
          (φ(p, k) a ⊗ₜ[FractionRing.frobeniusFixedField p k] c))
    rw [LinearEquiv.map_smul, AlgebraTensorModule.rid_tmul, Units.val_zpow_eq_zpow_val,
      Units.val_mk0, smul_eq_mul, ← zpow_mul, mul_comm m n, Algebra.smul_def, Algebra.smul_def,
      map_mul]
    congr 2
    exact c.2
  | add x y hx hy =>
    change Φ(p, k) (e ((x : IsocrystalOfElement (primePower p k m)
        (character (FractionRing.frobeniusFixedField p k) n)) + y)) =
      e (Φ(p, k) ((x : IsocrystalOfElement (primePower p k m)
        (character (FractionRing.frobeniusFixedField p k) n)) + y))
    erw [map_add, map_add, hx, hy, map_add, map_add]

/-- `ν_{p ^ m}` puts the character of weight `n` in slope `n m` and in no other slope. -/
theorem slopeMorphism_primePower_character (m n : ℤ) :
    GIsocrystal.slopeMorphism (primePower p k m)
        (character (FractionRing.frobeniusFixedField p k) n) (n * m : ℤ) = ⊤ ∧
      ∀ q : ℚ, q ≠ (n * m : ℤ) →
        GIsocrystal.slopeMorphism (primePower p k m)
          (character (FractionRing.frobeniusFixedField p k) n) q = ⊥ := by
  obtain ⟨e⟩ := nonempty_character_equiv_standard (p := p) (k := k) m n
  refine ⟨Submodule.eq_top_iff'.2 fun x => ?_,
    fun q hq => (Submodule.eq_bot_iff _).2 fun x hx => ?_⟩
  · exact (mem_slopeSubspace_equiv_iff e _ x).1
      (slopeSubspace_standard_self (p := p) (k := k) (n * m) ▸ Submodule.mem_top)
  · have h := (mem_slopeSubspace_equiv_iff e q x).2 hx
    rw [slopeSubspace_standardOneDim_eq_bot p k _ q hq, Submodule.mem_bot] at h
    exact (LinearEquiv.map_eq_zero_iff _).1 h

end FoundationalLemmas.Isocrystal
