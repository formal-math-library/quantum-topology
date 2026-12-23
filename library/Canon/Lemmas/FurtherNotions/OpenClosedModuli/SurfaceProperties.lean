/-
Properties of surfaces with open and closed boundaries as linear maps on chains.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Laws
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.EvenPowers

/-!
# Properties of surfaces as linear maps on chains

If the power of the determinant lines is even, surfaces with a property that isomorphisms preserve
are no combinations of others.  So two surfaces have the same chain only if they are isomorphic.

## Main results

* `FurtherNotions.OpenClosedModuli.exists_linearMap_of_property`
* `FurtherNotions.OpenClosedModuli.exists_isIso_of_surfaceChain_eq`
-/

open ChainFactorization StatementNotions.OpenModuli

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

variable {L K : Type u} [CommRing K] {d : ℤ} {α β : OpenClosedBoundary L}

/-- With even powers of the determinant lines there is a linear map on chains which vanishes on
families, and on a single surface exactly if it does not have the property `P`. -/
theorem exists_linearMap_of_property (hd : Even d) (P : OpenClosedFamily α β 0 → Prop)
    (hP : ∀ {X Y φ}, OpenClosedFamily.IsIso X Y φ → (P X ↔ P Y)) :
    ∃ φ : SurfaceChains (det K d α β) →ₗ[K] K,
      (∀ {n : ℕ} {e : ℤ} (x : TwistedSimplex (det K d α β) (n + 1) e), φ (surfaceChain x) = 0) ∧
      (∀ {e : ℤ} (x : TwistedSimplex (det K d α β) 0 e), ¬ P x.1 → φ (surfaceChain x) = 0) ∧
      ∀ {e : ℤ} (x : TwistedSimplex (det K d α β) 0 e), P x.1 → φ (surfaceChain x) = 0 →
        x.2 = 0 := by
  classical
  obtain ⟨v, hv, hv0⟩ := exists_trivialisation K hd α β
  let f : (Σ n e, TwistedSimplex (det K d α β) n e) → K := fun
    | ⟨0, e, x⟩ => if P x.1 then v ⟨0, x.1⟩ e x.2 else 0
    | ⟨_ + 1, _, _⟩ => 0
  let φ : SurfaceChains (det K d α β) →ₗ[K] K := SurfaceChains.lift f (Submodule.span_le.2 (by
    rintro _ ((⟨n, e, x, y, ⟨g, hg, h⟩, rfl⟩ | ⟨n, e, i, x, rfl⟩) | ⟨n, e, X, s, t, r, rfl⟩)
    · obtain _ | n := n
      · have hxy : P x.1 ↔ P y.1 := (hP g.2).trans (by rw [hg, OpenClosedFamily.comap_id])
        have hs : v _ _ x.2 = v _ _ y.2 := (congrArg _ h.symm).trans (hv g e y.2)
        simp [f, hxy, hs]
      · simp [f]
    · simp [f]
    · obtain _ | n := n
      · have hs : v _ _ (r • s + t) = r * v _ _ s + v _ _ t :=
          ((v _ _).map_add _ _).trans (congrArg (· + _) ((v _ _).map_smul r s))
        by_cases h : P X <;> simp [f, h, hs]
      · simp [f]))
  have hφ : ∀ {n : ℕ} {e : ℤ} (x : TwistedSimplex (det K d α β) n e),
      φ (surfaceChain x) = f ⟨n, e, x⟩ := fun x => SurfaceChains.lift_surfaceChain _ x
  exact ⟨φ, hφ, fun x h => (hφ x).trans (if_neg h),
    fun x hx h => hv0 _ _ _ ((if_pos hx).symm.trans ((hφ x).symm.trans h))⟩

/-- Surfaces with the same chain are isomorphic. -/
theorem exists_isIso_of_surfaceChain_eq (hd : Even d) {e e' : ℤ}
    {x : TwistedSimplex (det K d α β) 0 e} {y : TwistedSimplex (det K d α β) 0 e'} (hx : x.2 ≠ 0)
    (h : surfaceChain x = surfaceChain y) : ∃ φ, OpenClosedFamily.IsIso x.1 y.1 φ := by
  obtain ⟨φ, -, h1, h2⟩ := exists_linearMap_of_property (K := K) hd
    (fun Y => ∃ φ, OpenClosedFamily.IsIso x.1 Y φ)
    fun h => ⟨fun ⟨_, h'⟩ => ⟨_, h'.trans h⟩, fun ⟨_, h'⟩ =>
      let ⟨_, hs, _⟩ := h.exists_symm
      ⟨_, h'.trans hs⟩⟩
  by_contra hy
  exact hx (h2 x ⟨_, .refl _⟩ ((congrArg φ h).trans (h1 y hy)))

end FurtherNotions.OpenClosedModuli

end
