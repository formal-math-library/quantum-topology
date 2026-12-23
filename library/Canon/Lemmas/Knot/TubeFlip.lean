/-
Reflections of tubular neighbourhoods: the conjugate tube and the tube of the reversed link.
-/
import Canon.Knot.Tube
import Canon.Lemmas.Knot.Isotopy

/-!
# Reflected tubes

A tube `T` of a link parametrizes solid tori by `ℝ × ℂ`.  Composing with a linear reflection of
`ℝ × ℂ` gives new tubes:

* `Knot.Tube.conj`: the tube `(t, w) ↦ T i (t, conj w)` of the same link, with the opposite
  orientation of the solid tori;
* `Knot.Tube.rev`: the tube `(t, w) ↦ T i (-t, conj w)` of the reversed link, with the same
  orientation of the solid tori.

## Main results

* `Knot.Tube.contMDiff_comp_cle`, `Knot.Tube.mfderiv_comp_cle_injective`: a smooth map of `ℝ × ℂ`
  with injective differential stays so after composition with a linear automorphism of `ℝ × ℂ`.
-/

open scoped Manifold ContDiff

namespace Knot

namespace Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The reflection `(t, w) ↦ (t, conj w)` of `ℝ × ℂ`, as a linear automorphism. -/
noncomputable def discConj : (ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ) :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr Complex.conjCLE

/-- The half-turn `(t, w) ↦ (-t, conj w)` of `ℝ × ℂ`, as a linear automorphism. -/
noncomputable def halfTurn : (ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ) :=
  (ContinuousLinearEquiv.neg ℝ).prodCongr Complex.conjCLE

@[simp] theorem discConj_apply (p : ℝ × ℂ) : discConj p = (p.1, (starRingEnd ℂ) p.2) := rfl

@[simp] theorem halfTurn_apply (p : ℝ × ℂ) : halfTurn p = (-p.1, (starRingEnd ℂ) p.2) := rfl

/-- A linear automorphism of `ℝ × ℂ` is smooth for the product manifold structure. -/
theorem contMDiff_cle (e : (ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ)) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞ e := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact e.contDiff.contMDiff

/-- The differential of a linear automorphism of `ℝ × ℂ`, for the product manifold structure, is
the automorphism itself. -/
theorem mfderiv_cle (e : (ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ)) (p v : ℝ × ℂ) :
    mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) e p v = e v := by
  have h : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) e p = fderiv ℝ e p := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact mfderiv_eq_fderiv
  rw [h, e.fderiv]
  rfl

/-- A smooth map of `ℝ × ℂ` into a 3-manifold stays smooth after composition with a linear
automorphism of `ℝ × ℂ`. -/
theorem contMDiff_comp_cle {f : ℝ × ℂ → M}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f) (e : (ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ)) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ fun p => f (e p) :=
  hf.comp (contMDiff_cle e)

/-- If the differential of a smooth map `f` of `ℝ × ℂ` into a 3-manifold is injective at `e p`,
for a linear automorphism `e` of `ℝ × ℂ`, then the differential of `f ∘ e` is injective at `p`. -/
theorem mfderiv_comp_cle_injective {f : ℝ × ℂ → M}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f) (e : (ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ)) (p : ℝ × ℂ)
    (hinj : Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) f (e p))) :
    Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (fun p => f (e p)) p) := by
  have hfd : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) f (e p) :=
    (hf.mdifferentiable (by simp)) _
  have hed : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) e p :=
    ((contMDiff_cle e).mdifferentiable (by simp)) _
  have hcomp : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (f ∘ e) p =
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) f (e p)).comp
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) e p) :=
    mfderiv_comp p hfd hed
  intro v₁ v₂ hv
  have h1 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (f ∘ e) p v₁ =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (f ∘ e) p v₂ := hv
  rw [hcomp] at h1
  have h2 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) f (e p) (e v₁) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) f (e p) (e v₂) := by
    rw [← mfderiv_cle e p v₁, ← mfderiv_cle e p v₂]
    exact h1
  exact e.injective (hinj h2)

/-- The conjugate of a tube: the tube `(t, w) ↦ T i (t, conj w)` of the same link.  It has the
same solid tori, the same core and the same parallel as `T`; its meridian runs the other way. -/
noncomputable def conj (T : Tube L) : Tube L where
  toFun i p := T i (discConj p)
  contMDiff' i := contMDiff_comp_cle (T.contMDiff i) discConj
  periodic' i t w := T.periodic i t _
  mfderiv_injective' i p :=
    mfderiv_comp_cle_injective (T.contMDiff i) discConj p (T.mfderiv_injective i _)
  injective' i j s t w w' h := by
    change T i (s, (starRingEnd ℂ) w) = T j (t, (starRingEnd ℂ) w') at h
    obtain ⟨hij, hw, hk⟩ := T.injective h
    exact ⟨hij, (starRingEnd ℂ).injective hw, hk⟩
  core' i t := by
    change T i (t, (starRingEnd ℂ) 0) = L i t
    rw [map_zero, T.core]

@[simp] theorem conj_apply (T : Tube L) (i : Fin n) (t : ℝ) (w : ℂ) :
    T.conj i (t, w) = T i (t, (starRingEnd ℂ) w) := rfl

/-- Conjugating a tube twice gives the tube back. -/
theorem conj_conj_apply (T : Tube L) (i : Fin n) (p : ℝ × ℂ) : T.conj.conj i p = T i p := by
  obtain ⟨t, w⟩ := p
  simp

/-- The tube `(t, w) ↦ T i (-t, conj w)` of the reversed link: the solid tori of `T`, with the
circle coordinate and the disc coordinate both reflected. -/
noncomputable def rev (T : Tube L) : Tube L.reverse where
  toFun i p := T i (halfTurn p)
  contMDiff' i := contMDiff_comp_cle (T.contMDiff i) halfTurn
  periodic' i t w := by
    change T i (-(t + 2 * Real.pi), _) = T i (-t, _)
    rw [← T.periodic i (-(t + 2 * Real.pi))]
    congr 2
    ring
  mfderiv_injective' i p :=
    mfderiv_comp_cle_injective (T.contMDiff i) halfTurn p (T.mfderiv_injective i _)
  injective' i j s t w w' h := by
    change T i (-s, (starRingEnd ℂ) w) = T j (-t, (starRingEnd ℂ) w') at h
    obtain ⟨hij, hw, k, hk⟩ := T.injective h
    refine ⟨hij, (starRingEnd ℂ).injective hw, -k, ?_⟩
    push_cast
    linarith
  core' i t := by
    change T i (-t, (starRingEnd ℂ) 0) = L.reverse i t
    rw [map_zero, T.core, Link.reverse_apply]

@[simp] theorem rev_apply (T : Tube L) (i : Fin n) (t : ℝ) (w : ℂ) :
    T.rev i (t, w) = T i (-t, (starRingEnd ℂ) w) := rfl

end Tube

end Knot
