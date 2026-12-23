/-
Smooth families of harmonic equivariant maps of the half-plane.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.HodgeParameter
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.AffineFamily

/-!
# Harmonic equivariant maps in families

For a smooth family of cocompact groups of Moebius transformations, of unitary representations
without invariant vectors and of cocycles with values in them there is near every parameter a smooth
family of harmonic maps that are equivariant for the affine actions of the cocycles.

## Main results

* `FurtherTheory.Faithful.exists_harmonicFamily`: the harmonic maps.
* `FurtherTheory.Faithful.exists_harmonicFamily_subspace`: those to an invariant subspace.
-/

open Complex Set Filter Topology Function LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

/-- The derivative `∂` of a difference. -/
theorem dz_sub {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {f g : ℂ → V} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dz (fun y => f y - g y) z = dz f z - dz g z := by
  simp only [dz, fderiv_fun_sub hf hg, _root_.sub_apply]
  module

universe u

variable {Γ : Type*} [Group Γ] {P V : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {U : Set P}
  {ι : P → Γ →* SL(2, ℝ)} {R : P → Γ →* (V ≃ₗᵢ[ℂ] V)}

/-- **Harmonic equivariant maps in families**: for a smooth family of cocycles there are near every
parameter equivariant maps, smooth in the parameter and the point, whose derivatives `∂` are
holomorphic. -/
theorem exists_harmonicFamily (hU : IsOpen U) (h : ∀ q ∈ U, IsProperCocompact (ι q))
    (hι : ∀ q ∈ U, ∀ γ i j, ContDiffAt ℝ ∞ (fun p => (ι p γ).1 i j) q)
    (hR : ∀ q ∈ U, ∀ γ, ContDiffAt ℝ ∞ (fun p => (R p γ : V →L[ℂ] V)) q)
    (h0 : ∀ q ∈ U, ∀ v, (∀ γ, R q γ v = v) → v = 0) {c : P → Γ → V}
    (hc : ∀ q ∈ U, ∀ γ, ContDiffAt ℝ ∞ (fun q => c q γ) q)
    (hcc : ∀ q ∈ U, ∀ γ δ, c q (γ * δ) = c q γ + R q γ (c q δ)) {q₀ : P} (hq₀ : q₀ ∈ U) :
    ∃ (U' : Set P) (Φ : P → ℂ → V), IsOpen U' ∧ q₀ ∈ U' ∧ U' ⊆ U ∧
      ContDiffOn ℝ ∞ (uncurry Φ) (U' ×ˢ upperHalfPlaneSet) ∧ ∀ q ∈ U',
        IsAffineEquivariant (ι q) (R q) (c q) (Φ q) ∧
          DifferentiableOn ℂ (dz (Φ q)) upperHalfPlaneSet := by
  obtain ⟨U', Φ, hU', hq₀', hU'U, hΦ, hΦ'⟩ := exists_affineFamily hU h hι hc hcc hq₀
  have hΦq : ∀ q ∈ U', ContDiffOn ℝ ∞ (Φ q) upperHalfPlaneSet := fun q hq =>
    hΦ.comp (f := fun z => (q, z)) (by fun_prop) fun z hz => ⟨hq, hz⟩
  obtain ⟨x, hx, hx'⟩ := exists_hodgeFamily hU' (fun q hq => h q (hU'U hq))
    (fun q hq => hι q (hU'U hq)) (fun q hq => hR q (hU'U hq)) (fun q hq => h0 q (hU'U hq))
    (contDiffOn_dz_param hU' hΦ).1 fun q hq γ z hz =>
      ((hΦ' q hq).dz_moebius ((hΦq q hq).of_le (by simp)) γ hz).1
  refine ⟨U', fun q z => Φ q z - x q z, hU', hq₀', hU'U, hΦ.sub hx, fun q hq =>
    ⟨fun γ z hz => ?_, (hx' q hq).2.congr fun z hz => ?_⟩⟩
  · beta_reduce
    rw [hΦ' q hq γ z hz, (hx' q hq).1.1 γ z hz, Pi.zero_apply, zero_add, map_sub]
    abel
  · have hz' := isOpen_upperHalfPlaneSet.mem_nhds hz
    exact dz_sub (((hΦq q hq).differentiableOn (by simp)).differentiableAt hz')
      (((hx' q hq).1.2.differentiableOn (by simp)).differentiableAt hz')

/-- **Harmonic equivariant maps to an invariant subspace**, in families. -/
theorem exists_harmonicFamily_subspace (hU : IsOpen U) (h : ∀ q ∈ U, IsProperCocompact (ι q))
    (hι : ∀ q ∈ U, ∀ γ i j, ContDiffAt ℝ ∞ (fun p => (ι p γ).1 i j) q)
    (hR : ∀ q ∈ U, ∀ γ, ContDiffAt ℝ ∞ (fun p => (R p γ : V →L[ℂ] V)) q) (W : Submodule ℂ V)
    (hW : ∀ q γ, ∀ v ∈ W, R q γ v ∈ W) (h0 : ∀ q ∈ U, ∀ v ∈ W, (∀ γ, R q γ v = v) → v = 0)
    {c : P → Γ → V} (hc : ∀ q ∈ U, ∀ γ, ContDiffAt ℝ ∞ (fun q => c q γ) q)
    (hcc : ∀ q ∈ U, ∀ γ δ, c q (γ * δ) = c q γ + R q γ (c q δ)) (hcW : ∀ q ∈ U, ∀ γ, c q γ ∈ W)
    {q₀ : P} (hq₀ : q₀ ∈ U) :
    ∃ (U' : Set P) (Φ : P → ℂ → V), IsOpen U' ∧ q₀ ∈ U' ∧ U' ⊆ U ∧
      ContDiffOn ℝ ∞ (uncurry Φ) (U' ×ˢ upperHalfPlaneSet) ∧ ∀ q ∈ U',
        IsAffineEquivariant (ι q) (R q) (c q) (Φ q) ∧ (∀ z, Φ q z ∈ W) ∧
          DifferentiableOn ℂ (dz (Φ q)) upperHalfPlaneSet := by
  have := FiniteDimensional.complete ℂ V
  let p : V →L[ℂ] W := W.orthogonalProjectionOnto
  have hp : ∀ v ∈ W, (p v : V) = v := fun v hv =>
    congrArg Subtype.val (W.orthogonalProjectionOnto_mem_subspace_eq_self ⟨v, hv⟩)
  have hR' : ∀ q ∈ U, ∀ γ,
      ContDiffAt ℝ ∞ (fun p => (restrictRep (R p) W (hW p) γ : W →L[ℂ] W)) q := fun q hq γ =>
    (contDiffAt_comp_comp (hR q hq γ) p W.subtypeL).congr_of_eventuallyEq <|
      Eventually.of_forall fun q => by
        ext v
        exact (hp _ (hW q γ v v.2)).symm
  obtain ⟨U', Φ, hU', hq₀', hU'U, hΦ, hΦ'⟩ := exists_harmonicFamily (V := W) hU h hι hR'
    (fun q hq v hv => Subtype.ext (h0 q hq v v.2 fun γ => congrArg Subtype.val (hv γ)))
    (c := fun q γ => p (c q γ))
    (fun q hq γ => (p.restrictScalars ℝ).contDiff.contDiffAt.comp q (hc q hq γ))
    (fun q hq γ δ => Subtype.ext (by
      rw [hp _ (hcW q hq _), hcc q hq, Submodule.coe_add, hp _ (hcW q hq _)]
      exact congrArg (c q γ + R q γ ·) (hp _ (hcW q hq _)).symm)) hq₀
  refine ⟨U', fun q z => Φ q z, hU', hq₀', hU'U,
    (W.subtypeL.restrictScalars ℝ).contDiff.comp_contDiffOn hΦ, fun q hq =>
      ⟨fun γ z hz => ?_, fun z => (Φ q z).2, ?_⟩⟩
  · refine (congrArg Subtype.val ((hΦ' q hq).1 γ z hz)).trans ?_
    rw [Submodule.coe_add, hp _ (hcW q (hU'U hq) _)]
    rfl
  · refine (W.subtypeL.differentiable.comp_differentiableOn (hΦ' q hq).2).congr fun z hz =>
      (dz_clm W.subtypeL ?_).1
    exact ((hΦ.comp (f := fun z => (q, z)) (by fun_prop) fun z hz => ⟨hq, hz⟩).differentiableOn
      (by simp)).differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hz)

end FurtherTheory.Faithful
