/-
Forgetting several marked points on the tangent lines at the other marks.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.ForgetTangent
import Canon.Lemmas.StableMappingClass.Moduli.Contraction.TailRemoval

/-!
# Forgetting several marked points on tangent lines

When all marks but the first ones of a stable curve are forgotten and what is left is a stable curve
with marked spheres attached, tangent vectors at the first marks are tangent vectors of that stable
curve, and zero if their mark is on one of the spheres.  This is a continuous map of total spaces.

## Main results

* `GromovWitten.exists_continuous_forgetTangents`.
-/

open Function Set StableMappingClass.Moduli StableMappingClass.Recon
open scoped Manifold

noncomputable section

namespace GromovWitten

variable {g d n : ℕ}

/-- **Forgetting all marks but the first ones is continuous on tangent vectors** at these. -/
theorem exists_continuous_forgetTangents (hg : 2 < 2 * g + d) (h : d ≤ n) :
    ∃ Φ : (CurveBundle.pi fun k : Fin d => tangentBundle (g := g) (Fin.castLE h k)).Total →
        (CurveBundle.pi fun k : Fin d => tangentBundle (g := g) k).Total, Continuous Φ ∧
      ∀ {E : StableNodalCurve g n} {B : NodalCurve d}
        {e : RiemannSurface.Biholomorph B.carrier E.carrier},
        Sym2.map e.toEquiv '' B.nodePairs = E.nodePairs →
          (∀ k, e.toEquiv (B.mark k) = E.mark (Fin.castLE h k)) →
            ∀ {C c T b}, B.IsTailed C c T b → ∀ {t v : Fin d → ℂ},
              (∀ k ∉ T, t k = curveDeriv (e.toEquiv ∘ c) (C.mark k) (v k)) → (∀ k ∈ T, v k = 0) →
                Φ (.mk (V := .pi fun k => tangentBundle (Fin.castLE h k)) (C := E) t) =
                  .mk (V := .pi fun k => tangentBundle k) (C := C) v := by
  induction n, h using Nat.le_induction with
  | base =>
    refine ⟨id, continuous_id, fun {E B e} he hem {C c T b} hT {t v} ht hv => ?_⟩
    obtain ⟨rfl, f, hf, hfc⟩ := hT.exists_isNodalIso he hem
    refine (CurveBundle.Total.mk_eq_mk_iff.2 ⟨f, hf, funext fun k => ?_⟩).symm
    rw [ht k (notMem_empty k), ← hfc]
    rfl
  | succ m hm ih =>
    obtain ⟨Φ, hΦ, ih⟩ := ih
    obtain ⟨Ψ, hΨ, key⟩ := exists_continuous_forgetTangent (g := g) (n := m) (by omega)
      fun k : Fin d => Fin.castLE hm k
    refine ⟨Φ ∘ Ψ, hΦ.comp hΨ, fun {E B e} he hem {C c T b} hT {t v} ht hv => ?_⟩
    obtain ⟨E', i, hi⟩ := exists_isStabilisation (by omega) E
    obtain ⟨t', ht'⟩ := exists_isForgotten (σ := fun k : Fin d => Fin.castLE hm k) hi t
    obtain ⟨B', e', S, c', b', he', hem', hT', hc⟩ := hT.exists_of_isStabilisationMap hm hi he hem
    refine (congrArg Φ (key hi t t' ht')).trans
      (ih he' hem' hT' (fun k hk => ?_) fun k hk => hv k hk.1)
    have hmk : E'.mark (Fin.castLE hm k) = e'.toEquiv (c' (C.mark k)) := by
      rw [← hem', hT'.mark_eq k hk]
    have him : i (E'.mark (Fin.castLE hm k)) = e.toEquiv (c (C.mark k)) :=
      (congrArg i hmk).trans (congrFun hc (C.mark k))
    by_cases hkT : k ∈ T
    · rw [hv k hkT, map_zero]
      refine ht'.2 k fun h => hT.apply_notMem hkT (C.mark k) ?_
      rw [← e.toEquiv.injective ((hem k).trans (h.symm.trans him))]
      exact mem_connectedComponent
    · have h1 := ht'.1 k (him.trans ((congrArg e.toEquiv (hT.mark_eq k hkT)).symm.trans (hem k)))
      refine injective_curveDeriv_stabilisation hi (E'.mark (Fin.castLE hm k)) (h1.trans ?_)
      rw [ht k hkT, ← hc, hmk]
      exact curveDeriv_comp_at (hi.1 _)
        ((e'.mdifferentiable_toFun _).comp _ (hT'.mdifferentiable _)) _

end GromovWitten
