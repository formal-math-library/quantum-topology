/-
Composites of correspondences checked on generators.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.BracketGenerators
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.Composition
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.MomentMap

/-!
# Composites and generators

## Main results

* `FurtherTheorems.MooreTachikawa.Correspondence.isComposite_of_generators`: a composite is recognised
  on generators.
-/

noncomputable section

open TensorProduct HopfAlgebra ComplexAlgebraicGroup
open GarsideBaxter.MooreTachikawa (map_bracket_of_adjoin_eq_top)

namespace FurtherTheorems.MooreTachikawa

namespace Correspondence

variable {G H K : ComplexAlgebraicGroup} {X : Correspondence G H} {Y : Correspondence H K}
  {Z : Correspondence G K}

/-- A composite is recognised on invariant functions that go to generators.  The moment maps of the
outer groups need no check, as the actions and the scaling determine them. -/
theorem isComposite_of_generators (hH : IsReductive ℂ H.functions)
    (σ : X.carrier ⊗[ℂ] Y.carrier →ₐ[ℂ] Z.carrier) {s : Set (X.carrier ⊗[ℂ] Y.carrier)}
    (hs : ∀ x ∈ s, x ∈ invariants X Y) (hgen : Algebra.adjoin ℂ (σ '' s) = ⊤)
    (hker : ∀ x ∈ invariants X Y, σ x = 0 ↔ x ∈ zeroLocusIdeal X Y)
    (hbr : ∀ x ∈ s, ∀ y ∈ s, σ ((X.poisson.tensorProduct Y.poisson).bracket x y) =
      Z.poisson.bracket (σ x) (σ y))
    (hsource : ∀ g, ∀ x ∈ s, σ (Algebra.TensorProduct.map (X.source.act g)
      (AlgHom.id ℂ Y.carrier) x) = Z.source.act g (σ x))
    (htarget : ∀ k, ∀ x ∈ s, σ (Algebra.TensorProduct.map (AlgHom.id ℂ X.carrier)
      (Y.target.act k) x) = Z.target.act k (σ x))
    (hscale : ∀ t, ∀ x ∈ s, σ (Algebra.TensorProduct.map (X.scaling.act t) (Y.scaling.act t) x) =
      Z.scaling.act t (σ x)) : X.IsComposite Y Z := by
  obtain ⟨R, π, hπ⟩ := X.exists_isComposite Y hH
  have hσ : Function.Surjective (σ.comp (invariants X Y).val) := by
    rw [← AlgHom.range_eq_top, eq_top_iff, ← hgen]
    exact Algebra.adjoin_le (by rintro _ ⟨x, hx, rfl⟩; exact ⟨⟨x, hs x hx⟩, rfl⟩)
  obtain ⟨e, he⟩ := RightComodule.IsInvariantQuotient.exists_algEquiv
    (I := zeroLocusIdeal X Y) ⟨hπ.surjective, hπ.eq_zero_iff⟩ ⟨hσ, fun x ↦ hker x x.2⟩
  have hgen' : Algebra.adjoin ℂ (e.symm.toAlgHom '' (σ '' s)) = ⊤ := by
    rw [← AlgHom.map_adjoin, hgen, Algebra.map_top]
    exact (AlgHom.range_eq_top _).2 e.symm.surjective
  have hx' : ∀ x (hx : x ∈ s), e.symm (σ x) = π ⟨x, hs x hx⟩ := fun x hx ↦
    e.symm_apply_eq.2 (he ⟨x, hs x hx⟩).symm
  have key : ∀ {r : invariants X Y} {x}, (r : X.carrier ⊗[ℂ] Y.carrier) = x → e (π r) = σ x :=
    fun {r x} h ↦ (he r).trans (congrArg σ h)
  have hbr' : ∀ a b, e (R.poisson.bracket a b) = Z.poisson.bracket (e a) (e b) :=
    map_bracket_of_adjoin_eq_top R.poisson Z.poisson e.toAlgHom hgen' (by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      obtain ⟨r, hr, hr'⟩ := hπ.bracket ⟨x, hs x hx⟩ ⟨y, hs y hy⟩
      simp only [AlgEquiv.coe_toAlgHom, e.apply_symm_apply]
      rw [hx' x hx, hx' y hy, ← hr', key hr, hbr x hx y hy])
  have hact : ∀ (f : R.carrier →ₐ[ℂ] R.carrier) (f' : Z.carrier →ₐ[ℂ] Z.carrier),
      (∀ x (hx : x ∈ s), e (f (π ⟨x, hs x hx⟩)) = f' (σ x)) → ∀ a, e (f a) = f' (e a) :=
    fun f f' h a ↦ DFunLike.congr_fun (AlgHom.ext_of_adjoin_eq_top (φ₁ := e.toAlgHom.comp f)
      (φ₂ := f'.comp e.toAlgHom) hgen' (by
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, e.apply_symm_apply]
        rw [hx' x hx, h x hx])) a
  have hs' : ∀ g a, e (R.source.act g a) = Z.source.act g (e a) := fun g ↦
    hact _ _ fun x hx ↦ by
      obtain ⟨r, hr, hr'⟩ := hπ.source_act g ⟨x, hs x hx⟩
      rw [← hr', key hr, hsource g x hx]
  have ht' : ∀ k a, e (R.target.act k a) = Z.target.act k (e a) := fun k ↦
    hact _ _ fun x hx ↦ by
      obtain ⟨r, hr, hr'⟩ := hπ.target_act k ⟨x, hs x hx⟩
      rw [← hr', key hr, htarget k x hx]
  have hc' : ∀ t a, e (R.scaling.act t a) = Z.scaling.act t (e a) := fun t ↦
    hact _ _ fun x hx ↦ by
      obtain ⟨r, hr, hr'⟩ := hπ.scaling_act t ⟨x, hs x hx⟩
      rw [← hr', key hr, hscale t x hx]
  exact IsComposite.of_isomorphic ⟨π, hπ⟩ ⟨e, hbr', hs', ht',
    map_comoment_eq Z.isHolonomic hbr' hs' hc' R.scale_source_comoment Z.scale_source_comoment,
    map_comoment_eq Z.isHolonomic hbr' ht' hc' R.scale_target_comoment Z.scale_target_comoment, hc'⟩

end Correspondence

end FurtherTheorems.MooreTachikawa
