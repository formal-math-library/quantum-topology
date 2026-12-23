/-
Maps of the minus complexes of homology cobordant integral homology spheres.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Involutive.Proofs.SurgeryHoms
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Handles.Proofs.SurgeriesOfCobordism

/-!
# Intertwiners of homology cobordant integral homology spheres

Surgeries lead from both ends of a homology cobordism to one rational homology sphere. The map from
the one end, a naturality map and the map back to the other end keep the absolute degrees and
commute with the conjugation involutions, and their composite is not zero at the top of the tower,
as the top is a line. So there is an intertwiner.

## Main results

* `FurtherProofs.FloerNaturality.hasIntertwiner_of_areHomologyCobordant`: the theorem.
-/

open CategoryTheory FurtherTheory.FloerNaturality FloerTheory.InvolutiveCobordism FloerAnalysis
  HeegaardFloer FurtherProofs.InvolutiveCobordism StatementNotions
open scoped Manifold

noncomputable section

namespace FurtherProofs.FloerNaturality

section Conjugation

variable {X X' X'' : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} {s' : X'.SpinClass}
  {s'' : X''.SpinClass} {n : FloerVertex X f s} {m : FloerVertex X' f s'}
  {l : FloerVertex X'' f s''}

/-- Maps that commute with conjugation involutions compose. -/
theorem commutesWithConjugation_comp (S : HasNaturalityMaps f s')
    (hs : SmoothEulerStructure.conj s' = s') {φ : vertexComplex n ⟶ vertexComplex m}
    {ψ : vertexComplex m ⟶ vertexComplex l} (hφ : CommutesWithConjugation φ)
    (hψ : CommutesWithConjugation ψ) : CommutesWithConjugation (φ ≫ ψ) := fun hι hι' h h' => by
  obtain ⟨κ, hκ⟩ := exists_isConjugationInvolution hs S (n := m) (m := m) rfl
  have h₀ := (areHomotopic_of_isConjugationInvolution hs S hκ hκ).1
  rw [← Category.assoc, hφ hι hκ h h₀, Category.assoc, hψ hκ hι' h₀ h', Category.assoc]

/-- Naturality maps commute with conjugation involutions. -/
theorem commutesWithConjugation_homMk (S : HasNaturalityMaps f s)
    (hs : SmoothEulerStructure.conj s = s) {m : FloerVertex X f s}
    {Φ : n.Chains →ₗ[ZMod 2] m.Chains} (hΦ : IsNaturalityMap n m Φ) :
    CommutesWithConjugation (VariableComplex.homMk (C := vertexComplex n) (C' := vertexComplex m) Φ
      (S.isEquivariantChainMap hΦ)) := fun hι hι' _ _ =>
  (VariableComplex.homMk_comp (C := vertexComplex n) (C' := vertexComplex n)
    (C'' := vertexComplex m) _ _).trans (((VariableComplex.homMk_eq_iff _ _).2
      (areHomotopic_comp_isConjugationInvolution hs S S hι hι' hΦ hΦ)).trans
        (VariableComplex.homMk_comp (C := vertexComplex n) (C' := vertexComplex m)
          (C'' := vertexComplex m) _ _).symm)

end Conjugation

/-- **Morphisms with a degree** that commute with conjugation and are not zero at the top of the
tower give intertwiners. -/
theorem IsLocalHom.hasIntertwiner {X X' : BasedThreeManifold} {s : X.SpinClass} {s' : X'.SpinClass}
    {deg : DegreeFamily} {n : FloerVertex X .minus s} {m : FloerVertex X' .minus s'}
    {φ : vertexComplex n ⟶ vertexComplex m} (hφ : IsLocalHom deg φ)
    (hs : SmoothEulerStructure.conj s = s) (hs' : SmoothEulerStructure.conj s' = s')
    (g : ∃ gr c, n.IsMinusGrading deg gr c) (g' : ∃ gr c, m.IsMinusGrading deg gr c) :
    HasIntertwiner deg s s' := by
  obtain ⟨⟨F, hF, hd, rfl⟩, hc, h0⟩ := hφ
  obtain ⟨b, hb, hbn⟩ := exists_notMem_lowCycles (φ := F) (hφ := hF) h0
  refine ⟨n, m, F, g, g', ⟨hF, fun ι ι' hι hι' => (VariableComplex.homMk_eq_iff _ _).1 (hc hι hι'
    (areHomotopic_of_isConjugationInvolution hs (hasNaturalityMaps _) hι hι).1
    (areHomotopic_of_isConjugationInvolution hs' (hasNaturalityMaps _) hι' hι').1),
      fun p q hq => hd p q (Finsupp.mem_support_iff.1 hq)⟩, b, hb, fun k hk =>
        hbn (mem_lowCycles_of_pow_mem hk (mem_ker_of_isEquivariantChainMap hF b hb))⟩

/-- **Homology cobordant integral homology spheres have intertwiners.** -/
theorem hasIntertwiner_of_areHomologyCobordant (X₀ X₁ : BasedThreeManifold) (s₀ : X₀.SpinClass)
    (s₁ : X₁.SpinClass) (h₀ : Manifold3.IsIntegralHomologySphere (𝓡 3) X₀.carrier)
    (h₁ : Manifold3.IsIntegralHomologySphere (𝓡 3) X₁.carrier)
    (h : Manifold.AreHomologyCobordant ℤ X₀.orientation X₁.orientation) (deg : DegreeFamily)
    (hdeg : IsAbsoluteGrading deg) : HasIntertwiner deg s₀ s₁ := by
  obtain ⟨N, Z₀, Z₁, k, l, _, hN, a₀, b₀, a₁, b₁⟩ :=
    exists_surgeries_of_areHomologyCobordant (Y₀ := ⟨X₀.carrier, X₀.orientation⟩)
      (Y₁ := ⟨X₁.carrier, X₁.orientation⟩) h₀ h₁ h
  let M : BasedThreeManifold := ⟨N.carrier, N.orientation, Classical.arbitrary _⟩
  have hM := isRationalHomologySphere_of_modTwo N hN
  obtain ⟨t, ht, -⟩ := existsUnique_conj_eq_self M hN
  obtain ⟨n₀, m₀, φ, -, hn₀, hm₀, hφ, -⟩ :=
    exists_homs_of_surgeries (M := M) hdeg h₀ hN a₀ b₀ s₀ ht
  obtain ⟨n₁, m₁, -, ψ, hn₁, hm₁, -, hψ⟩ :=
    exists_homs_of_surgeries (M := M) hdeg h₁ hN a₁ b₁ s₁ ht
  obtain ⟨_, _, g₀⟩ := exists_isMinusGrading_of_genus_pos hdeg hM hm₀
  obtain ⟨_, _, g₁⟩ := exists_isMinusGrading_of_genus_pos hdeg hM hm₁
  have S : HasNaturalityMaps Flavour.minus t := hasNaturalityMaps t
  obtain ⟨Θ, hΘ⟩ := S.exists_map m₀ m₁
  obtain ⟨Ξ, hΞ⟩ := S.exists_map m₁ m₀
  obtain ⟨Θ₀, he, hΘ₀⟩ := exists_hasDegree_zero_of_isNaturalityMap hdeg
    (hasTorsionChernClass_of_isRationalHomologySphere _ hM t) S g₀ g₁ hΘ
  refine IsLocalHom.hasIntertwiner (φ := φ ≫ VariableComplex.homMk (C := vertexComplex m₀)
    (C' := vertexComplex m₁) Θ (S.isEquivariantChainMap hΘ) ≫ ψ) ⟨hφ.hasShift.conj
      ⟨Θ₀, he.2.1, fun p q hq => hΘ₀ p q (Finsupp.mem_support_iff.2 hq),
        (VariableComplex.homMk_eq_iff _ _).2 he⟩ hψ.hasShift,
      commutesWithConjugation_comp S ht hφ.commutesWithConjugation
        (commutesWithConjugation_comp S ht (commutesWithConjugation_homMk S ht hΘ)
          hψ.commutesWithConjugation), fun h0 => hψ.map_ne_zero ?_⟩
    (conj_eq_self X₀ h₀ s₀) (conj_eq_self X₁ h₁ s₁)
    (exists_isMinusGrading_of_genus_pos hdeg (isRationalHomologySphere h₀) hn₀)
    (exists_isMinusGrading_of_genus_pos hdeg (isRationalHomologySphere h₁) hn₁)
  -- the top of the complex of the common manifold is a line
  have := isSimpleModule_iff_finrank_eq_one.2 (finrank_towerTop hM g₀)
  have : Epi (towerTop.map φ) := (ModuleCat.epi_iff_surjective _).2
    ((LinearMap.surjective_or_eq_zero _).resolve_right fun h =>
      hφ.map_ne_zero (ModuleCat.hom_ext h))
  have : IsSplitEpi (VariableComplex.homMk (C := vertexComplex m₀) (C' := vertexComplex m₁) Θ
      (S.isEquivariantChainMap hΘ)) := ⟨⟨⟨VariableComplex.homMk (C := vertexComplex m₁)
        (C' := vertexComplex m₀) Ξ (S.isEquivariantChainMap hΞ),
      (VariableComplex.homMk_comp (C := vertexComplex m₁) (C' := vertexComplex m₀)
        (C'' := vertexComplex m₁) _ _).trans ((VariableComplex.homMk_eq_iff _ _).2
          (S.isHomotopyInverse hΘ hΞ).2.2.2)⟩⟩⟩
  rw [Functor.map_comp, Functor.map_comp] at h0
  exact Limits.zero_of_epi_comp _ (Limits.zero_of_epi_comp _ h0)

end FurtherProofs.FloerNaturality
