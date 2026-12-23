/-
The groups of the systems that a surface diagram induces belong to the decomposed manifold.
-/
import Canon.Lemmas.FurtherTheory.SuturedGraded.Proofs.CappedFamily
import Canon.Lemmas.FurtherNotions.InducedSystem.Proofs.InducedGroups

/-!
# Groups of induced systems that belong to the decomposed manifold

A system of a surface diagram with the signs of a capped system induces systems of the decomposed
diagram.  They count what a system of a capping of the decomposed diagram counts, so their groups
belong to the single structures of the decomposed manifold.

## Main results

* `FurtherNotions.InducedSystem.exists_groups_of_cappedSigns`: the groups.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter HeegaardFloer FloerAnalysis Sutured SymmetricProductSpace
open FarFloer FarFloer.Sutured FurtherTheory.SuturedGraded
open FarFloer.Based (AnalyticData Systems cappedDiagram IsHatClass)
open StatementNotions (IsSuturedFloerHomology)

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

omit [Nonempty D.Surface] in
/-- A diagram without circles has, for every system, all groups that belong to a structure. -/
theorem nonempty_spincHomology_equiv_of_size_eq_zero (hs : D'.size = 0) {s : γ'.Spinc}
    {G : ModuleCat.{0} ℤ} (hG : HasGroupIn {s} G D')
    {T' : SurfaceFloerData (range ∘ D'.lower) (range ∘ D'.upper)} (J : T'.Path)
    (or' : T'.Orientations) : Nonempty (T'.spincHomology J or' s ≃+ G) := by
  obtain ⟨e⟩ := hG.1 hs
  obtain ⟨f⟩ := nonempty_homology_equiv_of_size_eq_zero hs J or' (generatorsIn {s} D')
  rw [generatorsIn_singleton] at e f
  exact ⟨f.trans e.symm⟩

variable (e : D'.Surface ≃ₜ C.Decomposed) (ha : D.IsAdaptedTo C S) {hd : D'.size = D.size}
  (hel : ∀ k, e '' range (D'.lower k) = C.lowerLift (range ∘ D.lower) (Fin.cast hd k))
  (heu : ∀ k, e '' range (D'.upper k) = C.upperLift (range ∘ D.upper) (Fin.cast hd k))
  {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)} {or : T.Orientations}

include ha hel heu in
/-- The groups of the induced systems on a nice picture with circles. -/
theorem exists_groups_of_cappedSigns_of_nicePicture (hγ' : γ'.IsBalanced) (hD : D.IsAdmissible)
    (hD' : D'.IsAdmissible) (he : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (C.proj ∘ e))
    (N : D.NicePicture C) (h : 0 < D.size) (hQ : HasCappedSigns D T or) :
    ∃ H' : γ'.Spinc → ModuleCat.{0} ℤ, (∀ s, HasGroupIn {s} (H' s) D') ∧
      ∀ (T' : SurfaceFloerData (range ∘ D'.lower) (range ∘ D'.upper)) (or' : T'.Orientations),
        IsInducedOrientation (fun p => C.proj (e p)) or or' →
        ∀ s, T'.HoldsForGenericPath fun J => Nonempty (T'.spincHomology J or' s ≃+ H' s) := by
  have h' : 0 < D'.size := hd.symm ▸ h
  obtain ⟨Φ, hΦ⟩ := exists_outerEquiv e hel heu ha
  obtain ⟨K, Cap, A, oC, hK, hV, hout, hreal, hA, hgen, hw⟩ := hQ h
  have hB := Based.isAdmissible_cappedDiagram Cap h hD
  -- a capping of the decomposed diagram around a large compact set
  obtain ⟨Kg, hKg, hgroups⟩ := exists_groups_of_cappedSystem hγ' hD' h'
  obtain ⟨T₀⟩ := D'.nonempty_surfaceFloerData
  obtain ⟨Ki, hKi, -, houti⟩ := D'.exists_compact_inner T₀
  obtain ⟨Kr, hKr, hrealr⟩ := exists_compact_realisesDomains T₀
  have hK' : IsCompact (Kg ∪ (Ki ∪ Kr)) := hKg.union (hKi.union hKr)
  obtain ⟨Cap'⟩ := D'.exists_capping hK'
  obtain ⟨A'⟩ := Based.nonempty_analyticData (cappedDiagram Cap' h')
  obtain ⟨oC', hcount⟩ := exists_system_counts e N he hel heu ha Cap Cap' hK hout hreal hD hK'
    (fun p hp => houti p fun hm => hp (Or.inr (Or.inl hm)))
    (hrealr.mono (subset_union_right.trans subset_union_right)) hD' Φ hΦ A' oC
  obtain ⟨H', hH', hgen'⟩ := hgroups Cap' subset_union_left oC'
  refine ⟨H', hH', fun T' or' hind s => ?_⟩
  obtain ⟨O', hO', hOO'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hcount
  obtain ⟨J₂, hJ₂O, hJ₂p, hJ₂⟩ :=
    A'.toNearlySymmetricData.exists_generic_near_complexStructure hgen' hO'
  have hev := hOO' ⟨hJ₂O, hJ₂p⟩
  -- the common counts are those of the capped systems
  obtain ⟨c, hc, hc'⟩ := exists_common_counts_of_nicePicture e N (isLocalDiffeomorph_proj_comp e he)
    ha hel heu Φ hΦ hD hD' h or
  obtain ⟨J, Q, hJQ, hfin, hQev, hcJ⟩ := hc
    (fun J => ∀ x y, Finite (Signs.HatOrbit (D := cappedDiagram Cap h) (Cap.pushPath J.1) x y)) _
    (hgen _ _ (holdsForGenericPath_isPath_finite A hB) fun J J' heq hJ' x y =>
      have := hJ'.2 x y
      Finite.of_equiv _ (Equiv.sigmaCongrRight fun t : {φ // Signs.Avoids
        (D := cappedDiagram Cap h) (x := x) (y := y) 1 φ} => Equiv.setCongr
          (Based.unparametrizedModuli_congr heq _ _ _ _ t.1)))
    (Based.eventually_pushPath Cap hK hV h A hA hev)
  have heq : EqOn (Cap.pushPath J.1) (Cap.pushPath Q) (Icc 0 1) := fun s hs => funext fun z => by
    show Stab.pushPath _ _ J.1 s z = Stab.pushPath _ _ Q s z
    unfold Stab.pushPath
    rw [hJQ hs]
  have hcc : ∀ a b, c a b = oC'.signedCount J₂ (Cap'.generatorEquiv a) (Cap'.generatorEquiv b)
      (IsHatClass (cappedDiagram Cap' h') (Cap'.generatorEquiv a) (Cap'.generatorEquiv b)) := by
    intro a b
    rw [← hcJ a b, Signs.signedCount_eq_orbitCount Cap h or oC _ hK hV hout hw J hfin,
      ← signedCount_isHatClass_eq_orbitCount oC oC (fun _ _ _ _ => rfl) hfin, hQev a b]
    refine finsum_congr fun φ => ?_
    rw [Based.unparametrizedModuli_congr heq _ _ _ _ φ]
    simp only [Signs.diskSign_congr_path oC heq (hA J)
      (IsNearlySymmetricPathFor.congr (hA J) heq.symm)]
  -- the groups
  have : Finite D'.Generator := finite_generator
  have : Finite (cappedDiagram Cap' h').Generator := (cappedDiagram Cap' h').finite_generator
  obtain ⟨A₁, B₁, hAB⟩ :=
    StatementNotions.SuturedFloer.exists_isSuturedFloerHomology_of_orientations hγ' hD' or'
  obtain ⟨J', ⟨-, b₁⟩, hJ'⟩ := hc' T' or' hind _ hAB.2
  obtain ⟨f⟩ : Nonempty (T'.homology J' or' (generatorsIn {s} D') ≃+
      hatGroupOn oC' J₂ (cappedIn {s} Cap' h')) :=
    nonempty_signedHomology_addEquiv_of_counts or' oC' (Cap'.generatorEquiv.image _) fun x y =>
      ((hJ' x.1 y.1).trans (hcc x.1 y.1)).symm
  rw [generatorsIn_singleton] at f
  refine hAB.2.mono fun J ⟨_, b⟩ => ?_
  obtain ⟨g⟩ := b s
  obtain ⟨g₁⟩ := b₁ s
  obtain ⟨g₂⟩ := hJ₂ s
  exact ⟨g.trans (g₁.symm.trans (f.trans g₂))⟩

include ha hel heu in
/-- **The groups of induced systems.**  All systems of the decomposed diagram induced by one with
capped signs have groups that belong to the single structures of the decomposed manifold. -/
theorem exists_groups_of_cappedSigns (hγ' : γ'.IsBalanced) (hD : D.IsAdmissible)
    (hD' : D'.IsAdmissible) (he : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (C.proj ∘ e))
    (hpic : Nonempty D.Generator → Nonempty (D.NicePicture C)) (hQ : HasCappedSigns D T or) :
    ∃ H' : γ'.Spinc → ModuleCat.{0} ℤ, (∀ s, HasGroupIn {s} (H' s) D') ∧
      ∀ (T' : SurfaceFloerData (range ∘ D'.lower) (range ∘ D'.upper)) (or' : T'.Orientations),
        IsInducedOrientation (fun p => C.proj (e p)) or or' →
        ∀ s, T'.HoldsForGenericPath fun J => Nonempty (T'.spincHomology J or' s ≃+ H' s) := by
  rcases Nat.eq_zero_or_pos D.size with h | h
  · have hH : ∀ s, HasGroupIn {s} (ModuleCat.of ℤ (↥(generatorsIn {s} D') →₀ ℤ)) D' := fun s =>
      ⟨fun _ => ⟨AddEquiv.refl _⟩, fun h' => absurd (hd.trans h) h'.ne'⟩
    exact ⟨_, hH, fun T' or' _ s => SurfaceFloerData.holdsForGenericPath_of_forall fun J =>
      nonempty_spincHomology_equiv_of_size_eq_zero (hd.trans h) (hH s) J or'⟩
  by_cases hgen : Nonempty D.Generator
  · obtain ⟨N⟩ := hpic hgen
    exact exists_groups_of_cappedSigns_of_nicePicture e ha hel heu hγ' hD hD' he N h hQ
  obtain ⟨Φ, -⟩ := exists_outerEquiv e hel heu ha
  have : IsEmpty D'.Generator := ⟨fun a => hgen ⟨(Φ a).1⟩⟩
  refine ⟨fun _ => ModuleCat.of ℤ PUnit, fun s => hasGroupIn_of_isEmpty (hd.symm ▸ h),
    fun T' or' _ s => SurfaceFloerData.holdsForGenericPath_of_forall fun J => ?_⟩
  have : Subsingleton (T'.spincHomology J or' s) := by
    unfold SurfaceFloerData.spincHomology SurfaceFloerData.homology
      CoherentOrientation.signedHomology
    exact Submodule.Quotient.instSubsingletonQuotient
  exact nonempty_addEquiv_of_subsingleton _ _

end FurtherNotions.InducedSystem

end
