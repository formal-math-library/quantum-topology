/-
Systems of a surface diagram, for all data, whose induced systems have common groups.
-/
import Canon.Lemmas.FloerApplications.Signs.Balanced.Extension
import Canon.Lemmas.FurtherNotions.InducedSystem.Proofs.DecomposedGroups
import Canon.Lemmas.FurtherNotions.InducedSystem.Proofs.OuterCounts

/-!
# Common groups of the induced systems

Let groups belong to the single structures of a sutured manifold.  A surface diagram has, for all
data, a system with these groups, and the systems can be chosen so that all that they induce on the
decomposed diagram have common groups, which belong to the structures of the decomposed manifold.
For this the disks between outer generators have, for all data, the signs of one capped system.

## Main results

* `FurtherNotions.InducedSystem.exists_orientations_hasDiskSign_iff`: a system for other data with the
  same signs at the complex structure.
* `FurtherNotions.InducedSystem.exists_carried_groups`: the systems and the groups.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer Sutured SymmetricProductSpace FarFloer FarFloer.Sutured
open FurtherTheory.SuturedGraded

noncomputable section

namespace FurtherNotions.InducedSystem

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
  [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M']
  {o' : Manifold.Orientation (𝓡∂ 3) M'}
  {γ : SuturedManifold o} {γ' : SuturedManifold o'} {S : DecomposingSurface γ}
  {D : BalancedDiagram γ} [Nonempty D.Surface] {C : SurfaceCut D.Surface}
  {D' : BalancedDiagram γ'} [Nonempty D'.Surface]

/-- **The same signs for other data.**  A system for some data of a diagram with circles has for all
data one that gives every orbit of disks holomorphic for the complex structure the same signs. -/
theorem exists_orientations_hasDiskSign_iff (h : 0 < D.size)
    {T₀ : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)} (or₀ : T₀.Orientations)
    (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) :
    ∃ or : T.Orientations, ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y)
      O ε, or.HasDiskSign (complexStructurePath D.SymProduct) φ O ε ↔
        or₀.HasDiskSign (complexStructurePath D.SymProduct) φ O ε := by
  obtain ⟨õ, hõ, -⟩ := Signs.exists_tamed_extension h or₀
  refine ⟨Signs.restrictPaths õ (Signs.paths_subset_tamed T), fun x y φ O ε => ?_⟩
  have hT := complexStructurePath_mem_paths T
  have hT₀ := complexStructurePath_mem_paths T₀
  constructor
  · rintro ⟨-, hO, u, hu, r, b, hr, hmap, hlin, hm, hn, hb, hv, rfl⟩
    exact ⟨hT₀, hO, u, hu, r, b, hr, hmap, hlin, hm, hn, hb, hv, (hõ φ _ r b hT₀ hr.1 hb).symm⟩
  · rintro ⟨-, hO, u, hu, r, b, hr, hmap, hlin, hm, hn, hb, hv, rfl⟩
    exact ⟨hT, hO, u, hu, r, b, hr, hmap, hlin, hm, hn, hb, hv, hõ φ _ r b hT₀ hr.1 hb⟩

variable (e : D'.Surface ≃ₜ C.Decomposed) (ha : D.IsAdaptedTo C S) {hd : D'.size = D.size}
  (hel : ∀ k, e '' range (D'.lower k) = C.lowerLift (range ∘ D.lower) (Fin.cast hd k))
  (heu : ∀ k, e '' range (D'.upper k) = C.upperLift (range ∘ D.upper) (Fin.cast hd k))

include ha hel heu in
/-- **Common groups.**  Groups of the single structures are, for all data of a surface diagram,
those of a system, and all systems that these induce on the decomposed diagram have common groups,
which belong to the structures of the decomposed manifold. -/
theorem exists_carried_groups (hγ : γ.IsBalanced) (hγ' : γ'.IsBalanced) (hD : D.IsAdmissible)
    (hD' : D'.IsAdmissible) (he : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (C.proj ∘ e))
    (hpic : Nonempty D.Generator → Nonempty (D.NicePicture C)) {H : γ.Spinc → ModuleCat.{0} ℤ}
    (hH : ∀ s, HasGroupIn {s} (H s) D) :
    ∃ H' : γ'.Spinc → ModuleCat.{0} ℤ, (∀ s, HasGroupIn {s} (H' s) D') ∧
      ∀ T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper), ∃ or : T.Orientations,
        (∀ s, T.HoldsForGenericPath fun J => Nonempty (T.spincHomology J or s ≃+ H s)) ∧
        ∀ (T' : SurfaceFloerData (range ∘ D'.lower) (range ∘ D'.upper)) (or' : T'.Orientations),
          IsInducedOrientation (fun p => C.proj (e p)) or or' →
          ∀ s, T'.HoldsForGenericPath fun J => Nonempty (T'.spincHomology J or' s ≃+ H' s) := by
  classical
  obtain ⟨T₀⟩ := D.nonempty_surfaceFloerData
  obtain ⟨or₀, hQ, hor₀⟩ := exists_cappedOrientations_of_groups hH hD T₀
  obtain ⟨H', hH', hind⟩ := exists_groups_of_cappedSigns e ha hel heu hγ' hD hD' he hpic hQ
  refine ⟨H', hH', fun T => ?_⟩
  obtain ⟨or₁, hor₁⟩ := exists_orientations_of_groups hγ hD hH hD T
  rcases Nat.eq_zero_or_pos D.size with h | h
  · refine ⟨or₁, hor₁, fun T' or' _ => hind T' or' fun x y x' y' φ φ' hμ => ?_⟩
    exact absurd (isCounted_of_hasClassMaslovIndex hμ)
      (D'.not_isCounted_of_size_eq_zero (hd.trans h) _ _ _)
  obtain ⟨or₂, hor₂⟩ := exists_orientations_hasDiskSign_iff h or₀ T
  obtain ⟨or, hor, hsign⟩ :=
    exists_spincHomology_eq_and_signs fun s => if S.IsOuter s then or₂ else or₁
  refine ⟨or, fun s => ?_, fun T' or' hi => hind T' or' ?_⟩
  · suffices hs : T.HoldsForGenericPath fun J =>
        Nonempty (T.spincHomology J (if S.IsOuter s then or₂ else or₁) s ≃+ H s) from
      hs.mono fun J hJ => by rwa [hor J s]
    by_cases hO : S.IsOuter s
    · rw [if_pos hO]
      exact holdsForGenericPath_outer_of_signs ha hpic hD
        (fun x y φ _ u _ ε => (hor₂ x y φ _ ε).2) hγ hO (hor₀ s)
    · rw [if_neg hO]
      exact hor₁ s
  -- a disk with a lift starts at an outer generator
  intro x y x' y' φ φ' hμ u hu u' hu' huv ε hε
  have hx : points x.1 = (points x'.1).map fun p => C.proj (e p) := by
    rw [← hu.2.choose.1 ⟨-Complex.I, by simp⟩ rfl, ← hu'.2.choose.1 ⟨-Complex.I, by simp⟩ rfl, huv]
  obtain ⟨Φ, hΦ⟩ := exists_outerEquiv e hel heu ha
  obtain ⟨s, hs, -⟩ := D.existsUnique_isGeneratorSpinc x
  have hO : S.IsOuter s := (mem_outerGenerators_iff hs).1 <|
    (mem_outerGenerators_iff_forall ha x).2 fun p hp =>
      (mem_outerGenerators_iff_forall ha _).1 (Φ x').2 p (by rwa [hΦ, ← hx])
  have := (hsign x y s hs φ _ _ ε).1 (hi x y x' y' φ φ' hμ u hu u' hu' huv ε hε)
  rw [if_pos hO] at this
  exact (hor₂ x y φ _ ε).1 this

end FurtherNotions.InducedSystem

end
