/-
The linearization of a free `G`-set is a projective representation of `G`.
-/
import Mathlib.RepresentationTheory.Rep.Iso
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Free actions give projective representations

Let a group `G` act freely on a set `H`.  After the choice of a point in every orbit, `H` is the
product of `G`, acting on itself by left multiplication, and the set of orbits, on which `G` acts
trivially (`Rep.nonempty_iso_leftRegular_tensor_trivial_of_free`).  Hence the permutation
representation `k[H]` is a free `k[G]`-module on the orbits, and in particular a projective
object of `Rep k G` (`Rep.projective_linearization_of_free`).

This is how the singular chains of a space with a free action of `G`, for instance the universal
cover of a space with fundamental group `G`, give projective representations.
-/

universe u

open CategoryTheory MonoidalCategory

namespace Rep

variable (k G : Type u) [CommRing k] [Group G] (H : Type u) [MulAction G H]

/-- A set with a free action of a group `G` is isomorphic, as a `G`-set, to the product of `G`
acting on itself by left multiplication and the set of orbits with the trivial action. -/
theorem nonempty_iso_leftRegular_tensor_trivial_of_free
    (hfree : ∀ (g : G) (h : H), g • h = h → g = 1) :
    Nonempty (Action.ofMulAction G H ≅
      Action.leftRegular G ⊗ Action.trivial G (MulAction.orbitRel.Quotient G H)) := by
  have hex : ∀ h : H, ∃ g : G,
      g • (Quotient.out (Quotient.mk'' h : MulAction.orbitRel.Quotient G H)) = h := fun h => by
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp
      (Quotient.exact' (Quotient.out_eq' (Quotient.mk'' h : MulAction.orbitRel.Quotient G H)))
    exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩
  choose γ hγ using hex
  have hγ' : ∀ (g : G) (h : H), γ (g • h) = g * γ h := fun g h => by
    have hq : (Quotient.mk'' (g • h) : MulAction.orbitRel.Quotient G H) = Quotient.mk'' h :=
      Quotient.sound' (MulAction.orbitRel_apply.mpr ⟨g, rfl⟩)
    have h1 := hγ (g • h)
    rw [hq] at h1
    have h2 : ((g * γ h)⁻¹ * γ (g • h)) • (Quotient.out (Quotient.mk'' h :
        MulAction.orbitRel.Quotient G H)) = Quotient.out (Quotient.mk'' h :
        MulAction.orbitRel.Quotient G H) := by
      rw [mul_smul, h1, inv_smul_eq_iff, mul_smul, hγ h]
    exact (inv_mul_eq_one.mp (hfree _ _ h2)).symm
  let e : H ≃ G × MulAction.orbitRel.Quotient G H :=
    { toFun := fun h => (γ h, Quotient.mk'' h)
      invFun := fun p => p.1 • Quotient.out p.2
      left_inv := hγ
      right_inv := fun p => by
        have hq : (Quotient.mk'' (p.1 • Quotient.out p.2) : MulAction.orbitRel.Quotient G H) =
            p.2 :=
          (Quotient.sound' (MulAction.orbitRel_apply.mpr ⟨p.1, rfl⟩)).trans (Quotient.out_eq' p.2)
        refine Prod.ext ?_ hq
        have h1 := hγ (p.1 • Quotient.out p.2)
        rw [hq] at h1
        have h2 : (p.1⁻¹ * γ (p.1 • Quotient.out p.2)) • Quotient.out p.2 = Quotient.out p.2 := by
          rw [mul_smul, h1, inv_smul_smul]
        exact (inv_mul_eq_one.mp (hfree _ _ h2)).symm }
  exact ⟨Action.mkIso e.toIso fun g => by
    ext h
    exact Prod.ext (hγ' g h) (Quotient.sound' (MulAction.orbitRel_apply.mpr ⟨g, rfl⟩))⟩

/-- The linearization of a set with a free action of a group `G` is a projective representation
of `G`. -/
theorem projective_linearization_of_free (hfree : ∀ (g : G) (h : H), g • h = h → g = 1) :
    Projective ((linearization k G).obj (Action.ofMulAction G H)) := by
  classical
  obtain ⟨i⟩ := nonempty_iso_leftRegular_tensor_trivial_of_free G H hfree
  exact Projective.of_iso ((linearization k G).mapIso i ≪≫
    (Functor.Monoidal.μIso (linearization k G) _ _).symm ≪≫
    tensorIso (linearizationOfMulActionIso k G G) (linearizationTrivialIso k G _) ≪≫
    leftRegularTensorTrivialIsoFree k G _).symm inferInstance

end Rep
