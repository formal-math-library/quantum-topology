/-
Regularity and counts of copies of paths.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.CarriedClasses
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.Copies
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.ReadingMap

/-!
# Copies of paths over marked surfaces

When two marked surfaces are biholomorphic every path over the one has a copy over the other.
Copies are regular in low index together, and they have the same counts of discs.

## Main definition

* `FurtherProofs.FloerNaturality.copyMap`: the map of two marked surfaces that carries the
  markings to each other.

## Main results

* `FurtherProofs.FloerNaturality.IsCopy.exists_isCopy`: copies exist.
* `FurtherProofs.FloerNaturality.IsCopy.isLowRegular`: copies of regular paths are regular.
* `FurtherProofs.FloerNaturality.IsCopy.markedCount_eq`: copies have the same counts.
-/

open Set Function HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis
  FurtherTheory.FloerNaturality
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

section Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [Nonempty S] {Z Z' : MarkedSurface S}
  {d : ℕ} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace Z.Carrier d)}
  {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace Z'.Carrier d)}

variable (Z Z') in
/-- The map of two marked surfaces that carries the markings to each other. -/
def copyMap : Z.Carrier ≃ₜ Z'.Carrier := (Z.map.symm.trans Z'.map).toHomeomorph

omit [Nonempty S] in
/-- The map carries marked points to marked points. -/
@[simp]
theorem copyMap_map (p : S) : copyMap Z Z' (Z.map p) = Z'.map p :=
  congrArg Z'.map (Z.map.symm_apply_apply p)

omit [Nonempty S] in
/-- A biholomorphism that carries the markings to each other is this map. -/
theorem copyMap_eq (σ : Z.Carrier ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Z'.Carrier) (hσ : ∀ p, σ (Z.map p) = Z'.map p) :
    copyMap Z Z' = σ.toHomeomorph :=
  Homeomorph.ext fun x => (hσ _).symm.trans (congrArg σ (Z.map.apply_symm_apply x))

/-- For copies the map is holomorphic in both directions. -/
theorem IsCopy.holomorphic (h : IsCopy J J') :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (copyMap Z Z') ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (copyMap Z Z').symm := by
  obtain ⟨σ, hσ, -⟩ := h
  rw [copyMap_eq σ hσ]
  exact ⟨σ.mdifferentiable (by simp), σ.symm.mdifferentiable (by simp)⟩

/-- The map carries the path to its copy. -/
theorem IsCopy.intertwinesPaths (h : IsCopy J J') : IntertwinesPaths (copyMap Z Z') J J' := by
  obtain ⟨σ, hσ, hJ⟩ := h
  rw [copyMap_eq σ hσ]
  exact ⟨Transport.symMap (d := d) σ,
    fun x => (Conjugation.carries_iff_eq σ.toHomeomorph x _).2 rfl, hJ⟩

/-- Every path over a marked surface has a copy over a biholomorphic one. -/
theorem IsCopy.exists_isCopy (h : IsCopy J J')
    (K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace Z.Carrier d)) :
    ∃ K' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace Z'.Carrier d), IsCopy K K' := by
  obtain ⟨σ, hσ, -⟩ := h
  exact ⟨NearlySymmetricTransport.transport (realDiffeomorph (Transport.symMap (d := d) σ)) K, σ,
    hσ, fun s _ x v => NearlySymmetricTransport.intertwines_transport _ K s x v⟩

end Surface

variable {D : PointedDiagram} {Z Z' : MarkedSurface D.Surface}
  {P : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace Z.Carrier D.d)}
  {P' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace Z'.Carrier D.d)}

/-- The map carries the circles of the one marked diagram to those of the other. -/
theorem range_map_comp (c : Circle → D.Surface) :
    range (Z'.map ∘ c) = copyMap Z Z' '' range (Z.map ∘ c) := by
  rw [← range_comp]
  exact congrArg range (funext fun t => (copyMap_map (c t)).symm)

/-- The map carries the generators of the one marked diagram to those of the other. -/
theorem carries_markedGenerator (x : D.Generator) :
    Carries (copyMap Z Z') (markedGenerator D Z x).1 (markedGenerator D Z' x).1 := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
  exact ⟨Z.map ∘ p, Equiv.refl _, (SymFamily.symmetricMap_mk Z.map p).symm,
    (congrArg SymmetricProductSpace.mk (funext fun k => copyMap_map (p k))).trans
      (SymFamily.symmetricMap_mk Z'.map p).symm⟩

/-- **Copies have the same counts of discs.** -/
theorem IsCopy.markedCount_eq (h : IsCopy P P') (m : Fin D.k) (S : Set D.Generator) :
    markedCount m S Z P = markedCount m S Z' P' :=
  funext fun x => funext fun y => funext fun n =>
    ((congrArg (fun z => levelCount SymmetricProductSpace.mk _ _ z P' _ _ n)
      (copyMap_map (D.w m)).symm).trans (levelCount_of_carries rfl h.holomorphic.1 h.holomorphic.2
        h.intertwinesPaths (τ := Equiv.refl _) (ρ := Equiv.refl _) (fun _ => range_map_comp _)
        (fun _ => range_map_comp _) (carries_markedGenerator x.1) (carries_markedGenerator y.1)
        _ n)).symm

/-- **Copies of regular paths are regular.** -/
theorem IsCopy.isLowRegular [Fact (1 ≤ (3 : ℝ≥0∞))] (h : IsCopy P P') {S : Set D.Generator}
    (hP : IsLowRegular (D := markedDiagram D Z) 3 (markedGenerator D Z '' S) P) :
    IsLowRegular (D := markedDiagram D Z') 3 (markedGenerator D Z' '' S) P' := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ ψ μ hμ hμ1 u hu ⟨z, z', hz⟩
  obtain ⟨Ψ, hΨ⟩ := exists_equiv_isCarriedClass (a := range ∘ (markedDiagram D Z).lower)
    (b := range ∘ (markedDiagram D Z).upper) (a' := range ∘ (markedDiagram D Z').lower)
    (b' := range ∘ (markedDiagram D Z').upper) (τ := Equiv.refl _) (ρ := Equiv.refl _) rfl
    h.holomorphic.1 h.holomorphic.2 h.intertwinesPaths (fun _ => range_map_comp _)
    (fun _ => range_map_comp _) (carries_markedGenerator x) (carries_markedGenerator y) (p := 3)
    (by norm_num) ENNReal.ofNat_ne_top
  obtain ⟨ψ, rfl⟩ := Ψ.surjective ψ
  obtain ⟨u', hu', hconst, hreg⟩ := (hΨ ψ).exists_disc u hu
  exact hreg (hP _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy) ψ μ
    (((hΨ ψ).isMaslovIndex_iff μ).1 hμ) hμ1 u' hu' ⟨z, z', fun e => hz (hconst z z' e)⟩)

end FurtherProofs.FloerNaturality
