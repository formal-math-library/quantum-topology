/-
Path models given by homomorphisms.
-/
import Canon.Lemmas.Links2.Paragroup.StringTrace
import Canon.Published2.Paragroup.PathModel

/-!
# Path models given by homomorphisms

* `Published2.Paragroup.PathModel.ofHom`: a path model from homomorphisms of the algebras of strings
  into the star-algebra that holds the tower.
* `Published2.Paragroup.PathModel.hom`: these homomorphisms of a path model.
-/

namespace Published2.Paragroup.PathModel

variable {V : Type} {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {Γ : StringGraph V} {M : ℕ → StarSubalgebra ℂ 𝔄} {τ : 𝔄 →ₗ[ℂ] ℂ} {e : ℕ → 𝔄}

/-- A path model is given by homomorphisms of the algebras of strings into the star-algebra that
holds the tower. -/
noncomputable def ofHom (f : ∀ n, Γ.Level n →⋆ₐ[ℂ] 𝔄) (hM : ∀ n, (f n).range = M n)
    (h1 : ∀ n x, f (n + 1) (Γ.incl n x) = f n x) (hτ : ∀ n x, τ (f n x) = Γ.levelTrace n x)
    (h2 : ∀ n, f (n + 2) (Γ.jonesProj n) = e (n + 1)) : PathModel Γ M τ e where
  equiv n := StarAlgEquiv.ofBijective ((f n).codRestrict (M n) fun x => hM n ▸ ⟨x, rfl⟩) <| by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨r, h3, -, h4⟩ := Γ.levelTrace_star_mul_self x
      refine h4 (Complex.ofReal_eq_zero.1 (h3.symm.trans ?_))
      have h5 : f n x = 0 := congrArg Subtype.val hx
      rw [← hτ, map_mul, h5, mul_zero, map_zero]
    · rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := (hM n).ge hy
      exact ⟨x, rfl⟩
  equiv_incl := h1
  trace_equiv := hτ
  equiv_jonesProj := h2

/-- The isomorphisms of a path model, as homomorphisms into the star-algebra of the tower. -/
noncomputable def hom (P : PathModel Γ M τ e) (n : ℕ) : Γ.Level n →⋆ₐ[ℂ] 𝔄 :=
  (M n).subtype.comp (P.equiv n)

theorem injective_hom (P : PathModel Γ M τ e) (n : ℕ) : Function.Injective (P.hom n) :=
  Subtype.val_injective.comp (EquivLike.injective (P.equiv n))

end Published2.Paragroup.PathModel
