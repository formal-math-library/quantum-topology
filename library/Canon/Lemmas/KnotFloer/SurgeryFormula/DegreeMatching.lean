/-
Homotopic homogeneous maps have one degree.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.SphereTower

/-!
# The degrees of homotopic maps

Two homogeneous maps whose sum is a boundary up to a homotopy, which need not be homogeneous, have
one degree as soon as one of them carries some homogeneous cycle off the boundaries.  So in a
square of chain maps the degree of one side is read off the other side.

## Main results

* `KnotFloer.SurgeryFormula.degree_eq_of_homotopic`: the degrees agree.
-/

noncomputable section

open Finsupp

namespace KnotFloer.SurgeryFormula

variable {A B : Type*} {grA : A → ℤ} {grB : B → ℤ}
  {dA : (A →₀ ZMod 2) →ₗ[ZMod 2] (A →₀ ZMod 2)} {dB : (B →₀ ZMod 2) →ₗ[ZMod 2] (B →₀ ZMod 2)}
  {f g K : (A →₀ ZMod 2) →ₗ[ZMod 2] (B →₀ ZMod 2)} {k k' c e : ℤ}

/-- **Homotopic maps have one degree** when the second carries a cycle of one degree to no
boundary. -/
theorem degree_eq_of_homotopic (hf : IsHomogeneous grA grB k f) (hg : IsHomogeneous grA grB k' g)
    (hd : IsHomogeneous grB grB c dB) (hK : ∀ u, f u + g u = K (dA u) + dB (K u))
    {z : A →₀ ZMod 2} (hz : z ∈ supported (ZMod 2) (ZMod 2) {p | grA p = e}) (hzd : dA z = 0)
    (hne : ∀ v, dB v ≠ g z) : k = k' := by
  by_contra hkk
  have h₀ : g z = f z + dB (K z) := by
    have h := hK z
    rw [hzd, map_zero, zero_add] at h
    rw [← h, ← add_assoc, ZModModule.add_self, zero_add]
  refine hne ((K z).filter (grB · = e + k' - c)) ?_
  rw [← filter_apply hd, sub_add_cancel]
  have hgz := apply_mem_supported hg hz
  have hfz : (f z).filter (grB · = e + k') = 0 := by
    refine (filter_eq_zero_iff _ _).2 fun q hq => ?_
    by_contra hne
    have h := apply_mem_supported hf hz (mem_support_iff.2 hne)
    simp only [Set.mem_ofPred_eq] at h
    exact hkk (by omega)
  conv_rhs => rw [← (filter_eq_self_iff (grB · = e + k') (g z)).2 fun q hq =>
    hgz (mem_support_iff.2 hq), h₀, filter_add, hfz, zero_add]

end KnotFloer.SurgeryFormula

end
