/-
A hyperbolic group acts together with every group that normalises it.
-/
import Canon.Manifold3.Hyperbolisation.Proofs.Descent

/-!
# Extending the action of a hyperbolic group

Let `H` be a normal subgroup of `E` that is the group of a complete hyperbolic structure of finite
volume.  By Mostow–Prasad rigidity the conjugation of `H` by an element of `E` is that by exactly
one isometry, so `E` acts on hyperbolic space too.  Nothing is asked about torsion: reflections of a
finite extension act as well.  If `H` has finite index, only finitely many elements of `E` move a
point by a bounded distance.

## Main results

* `Canon.CirclePattern.exists_hom_extension`: the action.
* `Canon.CirclePattern.finite_dist_le_of_finiteIndex`: it is properly discontinuous.
-/

noncomputable section

open Hyperbolic Hyperbolic.CompleteStructure

namespace Canon.CirclePattern

variable {X : Type*} [TopologicalSpace X] {E : Type*} [Group E] {H : Subgroup E}

/-- **The action extends.** -/
theorem exists_hom_extension (S : CompleteStructure X) (hS : S.volume ≠ ⊤) [H.Normal]
    (e : H ≃* S.Γ) :
    ∃ ρ : E →* (UpperHalfSpace ≃ᵢ UpperHalfSpace), ∀ h : H, ρ h = e h := by
  have huniq : ∀ {T T' : UpperHalfSpace ≃ᵢ UpperHalfSpace},
      (∀ h : H, T * (e h).1 * T⁻¹ = T' * (e h).1 * T'⁻¹) → T = T' := fun {T T'} h => by
    refine (inv_mul_eq_one.1 (S.eq_one_of_forall_mul_comm hS (T := T'⁻¹ * T) fun γ hγ => ?_)).symm
    obtain ⟨k, hk⟩ := e.surjective ⟨γ, hγ⟩
    obtain rfl : (e k).1 = γ := congrArg Subtype.val hk
    have := congrArg (fun x => T'⁻¹ * x * T) (h k)
    simpa [mul_assoc] using this
  choose φ hφ using fun g : E => VolumeConjecture.Expansion.SmallKnots.exists_conj_of_mulEquiv
    S S hS hS (e.symm.trans ((MulAut.conjNormal g).trans e))
  have hφ' : ∀ (g : E) (h : H), φ g * (e h).1 * (φ g)⁻¹ = (e (MulAut.conjNormal g h)).1 :=
    fun g h => by simpa using (hφ g (e h)).symm
  refine ⟨MonoidHom.mk' φ fun g g' => huniq fun h => ?_, fun h => huniq fun k => ?_⟩
  · rw [hφ', map_mul, MulAut.mul_apply, ← hφ', ← hφ', mul_inv_rev]
    simp only [mul_assoc]
  · have hk : MulAut.conjNormal (h : E) k = h * k * h⁻¹ := Subtype.ext (by simp)
    show φ (h : E) * (e k).1 * (φ (h : E))⁻¹ = _
    rw [hφ', hk, map_mul, map_mul, map_inv]
    rfl

/-- **Proper discontinuity.** -/
theorem finite_dist_le_of_finiteIndex (S : CompleteStructure X) [H.FiniteIndex] (e : H ≃* S.Γ)
    {ρ : E →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)} (hρ : ∀ h : H, ρ h = e h) (p : UpperHalfSpace)
    (r : ℝ) : {g | dist (ρ g p) p ≤ r}.Finite := by
  obtain ⟨t, ht⟩ : ∃ t : E ⧸ H → E, ∀ q, (t q : E ⧸ H) = q := ⟨Quotient.out, Quotient.out_eq⟩
  have hfin : ∀ q : E ⧸ H, {h : H | dist p ((e h).1 p) ≤ r + dist (ρ (t q) p) p}.Finite := fun q =>
    ((S.finite_dist_le p _).preimage (f := fun h : H => (e h).1)
      (Subtype.val_injective.comp e.injective).injOn).subset fun h hh => ⟨(e h).2, hh⟩
  refine ((Set.finite_univ (α := E ⧸ H)).biUnion fun q _ =>
    (hfin q).image fun h : H => t q * (h : E)).subset fun g (hg : dist (ρ g p) p ≤ r) => ?_
  have hmem : (t g)⁻¹ * g ∈ H := QuotientGroup.eq.1 (ht g)
  refine Set.mem_biUnion (Set.mem_univ (g : E ⧸ H)) ⟨⟨_, hmem⟩, ?_, mul_inv_cancel_left _ _⟩
  show dist p ((e ⟨_, hmem⟩).1 p) ≤ _
  rw [← hρ, map_mul, map_inv, ← (ρ (t g)).dist_eq, IsometryEquiv.mul_apply,
    IsometryEquiv.apply_inv_self]
  linarith [dist_triangle (ρ (t g) p) p (ρ g p), dist_comm p (ρ g p)]

end Canon.CirclePattern

end
