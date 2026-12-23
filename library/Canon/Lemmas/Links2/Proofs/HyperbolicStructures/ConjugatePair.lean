import Canon.Lemmas.Hyperbolic.ConjugateModel
import Canon.Lemmas.Links2.Proofs.HyperbolicStructures.DevelopingPair
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ConjugatePair
import Canon.Published2.DevelopingTransport

/-!
# Developing pairs moved by isometries

For isometries `e` and `k` of hyperbolic 3-space the proofs turn a developing pair of a group `Γ`,
with developing map `D`, into one of the group `e Γ e⁻¹`, with developing map `k ∘ D ∘ e⁻¹`.
Officially this is a case of the transport of a developing pair to another universal covering: `e`
identifies the covering of the orbit space of `Γ` with that of the orbit space of `e Γ e⁻¹`.

## Main statements

* `Published2.Links.HyperbolicStructures.toOther_transport`: the two pairs agree.
* `Published2.Links.HyperbolicStructures.exists_conjugate`: every group with a complete structure
  and every isometry occur.
-/

open Hyperbolic (UpperHalfSpace CompleteStructure DevelopingPair otherGroup otherGroupEquiv
  isometryGroupEquiv isometryGroupEquiv_apply)

noncomputable section

namespace Published2.Links.HyperbolicStructures

variable {X : Type*} [TopologicalSpace X] {S S' : CompleteStructure X}
  {e : UpperHalfSpace ≃ᵢ UpperHalfSpace} {φ : S.Γ ≃* S'.Γ}

/-- A developing pair is given by its developing map and its holonomy. -/
private theorem pair_ext {Δ : Subgroup (Canon.UpperHalfSpace3 ≃ᵢ Canon.UpperHalfSpace3)}
    {D D' : Canon.HyperbolicDevelopingPair Δ} (h : D.developingMap = D'.developingMap)
    (h' : D.holonomy = D'.holonomy) : D = D' := by
  cases D
  cases D'
  congr

/-- **Moved developing pairs.** Let `S` and `S'` be complete structures on one space such that the
isometry `e` carries the universal covering of `S` to that of `S'`.  The official transport along
`e`, followed by an isometry `k`, is the pair that the proofs make for the conjugate group. -/
theorem toOther_transport (P : DevelopingPair S.homeomorph)
    (hφ : ∀ γ p, e.toHomeomorph (γ • p) = φ γ • e.toHomeomorph p)
    (hp : ∀ p, S'.homeomorph.symm (Quotient.mk _ (e.toHomeomorph p)) =
      S.homeomorph.symm (Quotient.mk _ p))
    (k : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (he : ∀ g, g ∈ otherGroup S'.Γ ↔
      (isometryGroupEquiv e)⁻¹ * g * isometryGroupEquiv e ∈ otherGroup S.Γ)
    (h' : Canon.IsUniformizingGroup (otherGroup S'.Γ)
      (MulAction.orbitRel.Quotient (otherGroup S'.Γ) Canon.UpperHalfSpace3)) :
    toOther S' (DevelopingTransport.transport P S'.homeomorph e.toHomeomorph φ hφ hp k) =
      (toOther S P).conjugate (isometryGroupEquiv e) he h' (isometryGroupEquiv k) := by
  refine pair_ext (funext fun q => ?_) (MonoidHom.ext fun δ => ?_)
  · obtain ⟨p, rfl⟩ := (isometryGroupEquiv e).surjective q
    obtain ⟨p, rfl⟩ := UpperHalfSpace.toOther.surjective p
    change UpperHalfSpace.toOther (k (P.dev (e.symm (UpperHalfSpace.toOther.symm _)))) =
      isometryGroupEquiv k (UpperHalfSpace.toOther (P.dev (UpperHalfSpace.toOther.symm
        ((isometryGroupEquiv e).symm _))))
    rw [isometryGroupEquiv_apply k, IsometryEquiv.symm_apply_apply, isometryGroupEquiv_apply e]
    simp only [IsometryEquiv.symm_apply_apply]
  · obtain ⟨γ, rfl⟩ := (otherGroupEquiv S'.Γ).surjective δ
    obtain ⟨γ, rfl⟩ := φ.surjective γ
    have hγ : (φ γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) * e = e * γ :=
      IsometryEquiv.ext fun p => (hφ γ p).symm
    have hpre : Canon.conjugatePreimage (isometryGroupEquiv e) he (otherGroupEquiv S'.Γ (φ γ)) =
        otherGroupEquiv S.Γ γ := by
      refine Subtype.ext ?_
      change (isometryGroupEquiv e)⁻¹ * isometryGroupEquiv (φ γ) * (isometryGroupEquiv e)⁻¹⁻¹ =
        isometryGroupEquiv γ
      rw [inv_inv, mul_assoc, ← map_mul, hγ, map_mul, inv_mul_cancel_left]
    change isometryGroupEquiv (k * P.hol (φ.symm ((otherGroupEquiv S'.Γ).symm _)) * k⁻¹) =
      isometryGroupEquiv k * isometryGroupEquiv (P.hol ((otherGroupEquiv S.Γ).symm
        (Canon.conjugatePreimage (isometryGroupEquiv e) he _))) * (isometryGroupEquiv k)⁻¹
    rw [hpre, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply,
      map_mul, map_mul, map_inv]

variable (S e) in
/-- The conjugate of the group of a complete structure by an isometry is the group of a complete
structure on the same space. -/
theorem exists_conjugate : ∃ (S' : CompleteStructure X) (φ : S.Γ ≃* S'.Γ),
    (∀ γ p, e.toHomeomorph (γ • p) = φ γ • e.toHomeomorph p) ∧
    (∀ p, S'.homeomorph.symm (Quotient.mk _ (e.toHomeomorph p)) =
      S.homeomorph.symm (Quotient.mk _ p)) ∧
    ∀ g, g ∈ otherGroup S'.Γ ↔
      (isometryGroupEquiv e)⁻¹ * g * isometryGroupEquiv e ∈ otherGroup S.Γ := by
  have he : ∀ g, g ∈ otherGroup (S.conjugate e).Γ ↔
      (isometryGroupEquiv e)⁻¹ * g * isometryGroupEquiv e ∈ otherGroup S.Γ := by
    intro g
    obtain ⟨g, rfl⟩ := isometryGroupEquiv.surjective g
    rw [← map_inv, ← map_mul, ← map_mul, otherGroup, otherGroup]
    refine (Subgroup.mem_map_iff_mem isometryGroupEquiv.injective).trans
      (Iff.trans ?_ (Subgroup.mem_map_iff_mem isometryGroupEquiv.injective).symm)
    exact Subgroup.mem_map_equiv
  refine ⟨⟨(S.conjugate e).Γ, (S.conjugate e).free, (S.conjugate e).properlyDiscontinuous,
    S.otherHomeomorph.trans ((Canon.orbitHomeomorph (isometryGroupEquiv e) he).trans
      (Hyperbolic.otherQuotientHomeomorph _).symm)⟩,
    S.Γ.equivMapOfInjective (MulAut.conj e).toMonoidHom (MulAut.conj e).injective,
    fun γ p => ?_, fun p => ?_, he⟩
  · exact congrArg (fun q => e (γ.1 q)) (IsometryEquiv.inv_apply_self e p).symm
  · refine (Homeomorph.symm_apply_eq _).2 ?_
    change _ = (Hyperbolic.otherQuotientHomeomorph _).symm
      (Canon.orbitHomeomorph (isometryGroupEquiv e) he (S.otherHomeomorph (S.proj p)))
    rw [S.otherHomeomorph_proj, Canon.orbitHomeomorph_mk, isometryGroupEquiv_apply]
    exact ((Homeomorph.symm_apply_eq _).2 rfl).symm

end Published2.Links.HyperbolicStructures
