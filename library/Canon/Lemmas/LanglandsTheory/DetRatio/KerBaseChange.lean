import Canon.Lemmas.RingTheory.BaseChangeMap
import Mathlib.Algebra.Module.Projective

/-!
# Kernels of base changes

The kernel of a surjection onto a projective module commutes with base change along a ring
homomorphism.

## Main results

* `LanglandsTheory.isBaseChangeMap_ker`
-/

universe u

namespace LanglandsTheory

variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* S} {M M' N N' : Type u}
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] [AddCommGroup N] [Module S N]
  [AddCommGroup N'] [Module S N'] [Module.Projective R M']

/-- Kernels of surjections onto projective modules commute with base change. -/
theorem isBaseChangeMap_ker {π : M →ₗ[R] M'} (hπ : Function.Surjective π) {f : N →ₗ[S] N'}
    {u : M →ₛₗ[σ] N} {u' : M' →ₛₗ[σ] N'} (h : ∀ t, u' (π t) = f (u t))
    (hu : σ.IsBaseChangeMap u.toAddMonoidHom) (hu' : σ.IsBaseChangeMap u'.toAddMonoidHom)
    {v : LinearMap.ker π →ₛₗ[σ] LinearMap.ker f} (hv : ∀ t, (v t : N) = u t) :
    σ.IsBaseChangeMap v.toAddMonoidHom := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ
  let p : M →ₗ[R] LinearMap.ker π := (LinearMap.id - s ∘ₗ π).codRestrict _ fun t => by
    simp [show ∀ y, π (s y) = y from LinearMap.congr_fun hs]
  have hp : ∀ t : LinearMap.ker π, p t = t := fun t => Subtype.ext (by
    simp [p, LinearMap.mem_ker.1 t.2])
  refine ⟨v.map_smulₛₗ, fun P _ _ g hg => ?_⟩
  obtain ⟨w, hw, -⟩ := hu.existsUnique P (g.comp p.toAddMonoidHom) fun r t => by
    show g (p (r • t)) = σ r • g (p t)
    rw [map_smul, hg]
  have hspan : Submodule.span S (Set.range v) = ⊤ := by
    obtain ⟨t', ht', -⟩ := hu'.existsUnique N (u.toAddMonoidHom.comp s.toAddMonoidHom)
      fun r t => by
        show u (s (r • t)) = σ r • u (s t)
        rw [map_smul, map_smulₛₗ]
    let Q : N →ₗ[S] N := LinearMap.id - t' ∘ₗ f
    have hQ : ∀ y, Q y ∈ Submodule.span S (Set.range fun t => (v t : N)) := fun y => by
      induction hu.span_range.ge (Submodule.mem_top (x := y)) using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨t, rfl⟩ := hy
        refine Submodule.subset_span ⟨p t, ?_⟩
        have e : t' (f (u t)) = u (s (π t)) := by rw [← h]; exact ht' (π t)
        simp only [Q, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
          LinearMap.toAddMonoidHom_coe]
        rw [e, hv, ← map_sub]
        rfl
      | zero => simp
      | add a b _ _ ha hb => simpa using add_mem ha hb
      | smul c a _ ha => simpa using Submodule.smul_mem _ c ha
    refine top_unique fun y _ => ?_
    have hy := hQ y.1
    rw [show Q y.1 = y.1 by simp [Q, LinearMap.mem_ker.1 y.2],
      show (Set.range fun t => (v t : N)) = (LinearMap.ker f).subtype '' Set.range v by
        rw [← Set.range_comp]; rfl, Submodule.span_image] at hy
    obtain ⟨y', hy', e⟩ := hy
    exact Subtype.ext e ▸ hy'
  refine ⟨w.domRestrict _, fun t => ?_, fun w' hw' => LinearMap.ext_on_range hspan fun t => ?_⟩
  · show w (v t : N) = g t
    rw [hv]
    exact (hw t).trans (congrArg g (hp t))
  · refine (hw' t).trans ?_
    show g t = w (v t : N)
    rw [hv]
    exact ((hw t).trans (congrArg g (hp t))).symm

end LanglandsTheory
