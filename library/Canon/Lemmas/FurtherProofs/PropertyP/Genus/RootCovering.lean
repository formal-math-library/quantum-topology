/-
The space of roots of a function without zeros is a cyclic covering.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.RootSpace
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.Topology.Covering.Quotient

/-!
# The covering by roots

The roots of unity act on the space of roots of a function, and if the function has no zeros the
space is a covering with this group.

## Main results

* `FurtherProofs.PropertyP.RootSpace.isQuotientCoveringMap_proj`
-/

open Set Topology

noncomputable section

namespace FurtherProofs.PropertyP.RootSpace

variable {W : Type*} [TopologicalSpace W] {k : ℕ} {F : C(W, ℂ)}

/-- The roots of unity change the root. -/
instance : MulAction (rootsOfUnity k ℂ) (RootSpace k F) where
  smul ζ p := ⟨(p.1.1, ζ * p.1.2), by
    have h : ((ζ : ℂˣ) : ℂ) ^ k = 1 := (mem_rootsOfUnity' k _).1 ζ.2
    simpa [mul_pow, h] using p.2⟩
  one_smul p := ext rfl (one_mul (root p))
  mul_smul ζ ξ p := ext rfl (mul_assoc ((ζ : ℂˣ) : ℂ) (ξ : ℂˣ) (root p))

@[simp] theorem proj_smul (ζ : rootsOfUnity k ℂ) (p : RootSpace k F) : proj (ζ • p) = proj p := rfl

@[simp] theorem root_smul (ζ : rootsOfUnity k ℂ) (p : RootSpace k F) :
    root (ζ • p) = (ζ : ℂˣ) * root p := rfl

theorem continuous_smul (ζ : rootsOfUnity k ℂ) : Continuous fun p : RootSpace k F => ζ • p :=
  continuous_iff.2 ⟨continuous_proj, continuous_const.mul continuous_root⟩

theorem exists_smul_eq {p p' : RootSpace k F} (h : proj p = proj p') :
    ∃ ζ : rootsOfUnity k ℂ, ζ • p' = p := by
  refine ⟨⟨Units.mk0 (root p / root p') (div_ne_zero (root_ne_zero p) (root_ne_zero p')),
    (mem_rootsOfUnity' k _).2 ?_⟩, ext h.symm (div_mul_cancel₀ _ (root_ne_zero p'))⟩
  rw [Units.val_mk0, div_pow, root_pow, root_pow, h, ← root_pow]
  exact div_self (pow_ne_zero _ (root_ne_zero p'))

/-- **The covering by the roots of a function without zeros.** -/
theorem isQuotientCoveringMap_proj [NeZero k] (hF : ∀ w, F w ≠ 0) :
    IsQuotientCoveringMap (proj : RootSpace k F → W) (rootsOfUnity k ℂ) where
  toIsQuotientMap := isLocalHomeomorph_proj.isOpenMap.isQuotientMap continuous_proj fun w => by
    have hz : (F w ^ (k⁻¹ : ℂ)) ^ k = F w := Complex.cpow_nat_inv_pow _ (NeZero.ne k)
    exact ⟨mk w _ (fun h => hF w (by rw [← hz, h, zero_pow (NeZero.ne k)])) hz.symm, rfl⟩
  continuous_const_smul := continuous_smul
  apply_eq_iff_mem_orbit := ⟨exists_smul_eq, fun ⟨_, h⟩ => h ▸ rfl⟩
  disjoint p := by
    obtain ⟨φ, hp, h⟩ := isLocalHomeomorph_proj (k := k) (F := F) p
    refine ⟨φ.source, φ.open_source.mem_nhds hp, fun ζ => ?_⟩
    rintro ⟨_, ⟨p, hp, rfl⟩, hζ⟩
    have h1 : ζ • p = p := φ.injOn hζ hp (by rw [← h]; rfl)
    exact Subtype.ext (Units.ext (mul_eq_right₀ (root_ne_zero p) |>.1 (congrArg root h1)))

end FurtherProofs.PropertyP.RootSpace
