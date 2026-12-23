/-
The hyperelliptic involution in affine coordinates.
-/
import Canon.Lemmas.EmbeddedContact.Local.CountableSets
import Canon.Lemmas.Links2.Hyperelliptic.Genus

/-!
# The involution of a hyperelliptic surface

## Main result

* `Published2.Hyperelliptic.IsModel.exists_involution`: the change of the sign of `y` is an
  involution of the surface.
-/

open Set
open scoped Manifold ContDiff

namespace Published2.Hyperelliptic.IsModel

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}
  {E : Equation g} {U V : Set S} {x y u v : S → ℂ}

/-- The affine curve has points over each value of `x`. -/
theorem exists_x_eq (h : IsModel E U V x y u v) (s : ℂ) : ∃ p ∈ U, x p = s := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (E.1.eval s) two_pos
  obtain ⟨p, hp, h1⟩ := h.affine.bijOn.surjOn (show (s, w) ∈ affineCurve E.1 from hw)
  exact ⟨p, hp, congrArg Prod.fst h1⟩

/-- **The hyperelliptic involution** `(x, y) ↦ (x, -y)`. -/
theorem exists_involution (h : IsModel E U V x y u v) : ∃ j : S → S, ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω j ∧
    Function.Involutive j ∧ (∀ p ∈ U, j p ∈ U ∧ x (j p) = x p ∧ y (j p) = -y p) ∧
      ∀ p ∉ U, j p ∉ U := by
  have : IsManifold 𝓘(ℂ) 1 S := .of_le (n := ω) (by simp)
  obtain ⟨e, he, he'⟩ := h.exists_biholomorph
  obtain ⟨f, hf, hf'⟩ := h.neg.exists_biholomorph
  have h1 {p q : S} (hpq : e.toEquiv q = f.toEquiv p) : (e.toEquiv.symm ∘ f.toEquiv) p = q :=
    e.toEquiv.symm_apply_eq.2 hpq.symm
  set j := e.toEquiv.symm ∘ f.toEquiv
  have hU (p : S) (hp : p ∈ U) : j p ∈ U ∧ x (j p) = x p ∧ y (j p) = -y p := by
    obtain ⟨q, hq, h2⟩ := h.affine.bijOn.surjOn (h.neg.affine.mem p hp)
    rw [h1 (q := q) (by rw [he q hq, hf p hp]; exact congrArg _ (Subtype.ext h2))]
    exact ⟨hq, congrArg Prod.fst h2, congrArg Prod.snd h2⟩
  have hV (p : S) (hp : p ∈ V) : j p ∈ V ∧ u (j p) = u p ∧ v (j p) = -v p := by
    obtain ⟨q, hq, h2⟩ := h.infinity.bijOn.surjOn (h.neg.infinity.mem p hp)
    rw [h1 (q := q) (by rw [he' q hq, hf' p hp]; exact congrArg _ (Subtype.ext h2))]
    exact ⟨hq, congrArg Prod.fst h2, congrArg Prod.snd h2⟩
  have h2 : Function.Involutive j := fun p => by
    by_cases hp : p ∈ U
    · obtain ⟨h3, h4, h5⟩ := hU p hp
      obtain ⟨h6, h7, h8⟩ := hU _ h3
      exact h.affine.bijOn.injOn h6 hp (Prod.ext (h7.trans h4) (by rw [h8, h5, neg_neg]))
    · obtain ⟨h3, h4, h5⟩ := hV p (h.mem_infinity hp)
      obtain ⟨h6, h7, h8⟩ := hV _ h3
      exact h.infinity.bijOn.injOn h6 (h.mem_infinity hp)
        (Prod.ext (h7.trans h4) (by rw [h8, h5, neg_neg]))
  have h3 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) j := e.mdifferentiable_invFun.comp f.mdifferentiable_toFun
  exact ⟨j, h3.continuous.contMDiff_of_mdifferentiableAt (T := univ) (by simp) fun p _ => h3 p,
    h2, hU, fun p hp h4 => hp (h2 p ▸ (hU _ h4).1)⟩

end Published2.Hyperelliptic.IsModel
