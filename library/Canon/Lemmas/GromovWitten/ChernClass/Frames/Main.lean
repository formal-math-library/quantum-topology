/-
Chern classes of complex vector bundles over orbifolds.
-/
import Canon.Lemmas.GromovWitten.ChernClass.Frames.Exhaustion
import Canon.Lemmas.GromovWitten.ChernClass.Frames.Existence
import Canon.Lemmas.GromovWitten.ChernClass.Frames.Homotopy

/-!
# Every complex vector bundle over an orbifold has Chern classes

Over a compact Hausdorff space a complex vector bundle over an orbifold has unordered linear forms
without a common zero, so it is pulled back from a tautological bundle.  The classes that are pulled
back do not depend on the forms, so those over the compact subsets of a Hausdorff space fit
together.

## Main results

* `IsComplexOrbibundle.exists_isChernClasses`: a complex vector bundle over an orbifold with a
  Hausdorff coarse space has Chern classes.
-/

open Set GromovWitten AlgebraicTopology ProjectiveCompletion ModuliIntersectionData TopologicalSpace

noncomputable section

/-- **Every complex vector bundle** over an orbifold with a Hausdorff coarse space has Chern
classes. -/
theorem IsComplexOrbibundle.exists_isChernClasses {V B : Type} [TopologicalSpace V]
    [TopologicalSpace B] [MulAction ℂ V] [T2Space B] {p : C(V, B)} {r : ℕ}
    (hp : IsComplexOrbibundle p r) : ∃ c, IsChernClasses p r c := by
  obtain _ | r := r
  · exact ⟨fun j => if j = 0 then 1 else 0, (isChernClasses_of_rank_zero hp).2
      ⟨fun j hj => if_neg hj.ne', if_pos rfl⟩⟩
  have := hp.continuousSMul
  have hs := hp.proj_smul
  obtain ⟨ι, U, _, φ, ψ, h⟩ := isComplexOrbibundle_iff_exists_atlas.1 hp
  -- linear forms and maps to tautological bundles over the compact subsets
  have hK (K : Compacts B) := (h.pullback hs (compactsMap K)).exists_isFibrewiseLinear
  choose κ hκ f hf using hK
  have := fun K => Fintype.ofFinite (κ K)
  choose F F₀ hF using fun K => (h.pullback hs (compactsMap K)).exists_isFrameMap (hf K)
  have hE := isExhaustion_compacts (B := B)
  have hE' := isExhaustion_completion hs
  -- the Chern classes
  have hc (j) := hE.exists_pullback_eq (n := 2 * j)
    (fun K => ComplexCohomology.pullback (F₀ K) (frameChern (permRep (κ K)) (r + 1) j))
    (fun K => by
      obtain ⟨a, ha⟩ := (isChernClasses_frameChern (permRep (κ K)) (r + 1)).2.2.2.1 j
      exact ⟨_, (congrArg _ ha).trans (singularCohomologyRingMap_of ..)⟩)
    fun K L k hk => pullback_frameChern_along hs hk h (hf K) (hf L) (hF K) (hF L) j
  choose c hc using hc
  -- the class of the divisor at infinity
  obtain ⟨Z, hZ⟩ := hE'.exists_map_eq (S := finitePart V) (n := 2) (Module.Baer.of_divisible ℂ)
    (T := fun K => finitePart (Pullback hs (compactsMap K)))
    (fun K => (Pullback.isBundleMap_map hs (compactsMap K)).preimage_finitePart.symm)
    (fun K => (hF K).toIsBundleMap.relativeMap (frameDisc (permRep (κ K)) r)) fun K L m hm hmk => by
      have hKL : (K : Set B) ⊆ L := fun b hb => by
        obtain ⟨x, rfl⟩ := h.isOpenQuotientMap.surjective b
        obtain ⟨b', hb'⟩ := (Pullback.mem_range_completionMap hs (e := compactsMap L)).1
          ⟨_, DFunLike.congr_fun hmk (.mk (⟨(⟨p x, hb⟩, x), rfl⟩ : Pullback hs (compactsMap K)) 1
            (Or.inr one_ne_zero))⟩
        exact hb' ▸ b'.2
      let k : C(K, L) := ⟨fun b => ⟨b, hKL b.2⟩, by fun_prop⟩
      have hk : (compactsMap L).comp k = compactsMap K := rfl
      obtain rfl : m = (Pullback.isBundleMap_along hs hk).completionMap :=
        ContinuousMap.ext fun q => (hE'.isEmbedding L).injective
          ((DFunLike.congr_fun hmk q).trans (Quot.inductionOn q fun _ => rfl))
      exact relativeMap_frameDisc_along hs hk h (hf K) (hf L) (hF K) (hF L)
  have hZ (K) : (Pullback.isBundleMap_map hs (compactsMap K)).relativeMap Z =
      (hF K).toIsBundleMap.relativeMap (frameDisc (permRep (κ K)) r) := hZ K _
  have hZd : IsDiscClass Z := fun x => by
    let K : Compacts B := ⟨{p x.1}, isCompact_singleton⟩
    let x' : NonzeroVector (Pullback hs (compactsMap K)) := ⟨⟨(⟨p x.1, rfl⟩, x.1), rfl⟩, fun h' =>
      x.2 (congrArg (Pullback.map hs _) h')⟩
    have h1 := (Pullback.isBundleMap_map hs (compactsMap K)).map_infinityDisc x' Z
    have h2 := (hF K).map_infinityDisc x' (frameDisc (permRep (κ K)) r)
    rw [hZ K] at h1
    exact h1.symm.trans (h2.trans (isDiscClass_frameDisc _ _ _))
  obtain ⟨π, hπ⟩ := FurtherNotions.ChernClass.exists_completionProj hs
  refine ⟨fun j => ComplexCohomology.of (2 * j) (c j), hp, hE.ext_pullback fun K => ?_,
    fun j hj => hE.ext_pullback fun K => ?_, fun j => ⟨c j, rfl⟩, π,
    ComplexCohomology.of 2 (relativeCohomology.forget ℂ _ ℂ _ 2 Z), hπ,
    isInfinityClass_iff.2 ⟨Z, hZd, rfl⟩, hE'.ext_pullback fun K => ?_⟩
  · rw [hc, (isChernClasses_frameChern _ _).2.1, map_one, map_one]
  · rw [hc, (isChernClasses_frameChern _ _).2.2.1 j hj, map_zero, map_zero]
  · obtain ⟨π', hπ'⟩ := FurtherNotions.ChernClass.exists_completionProj
      (p := (frameBundle (permRep (κ K)) (r + 1)).proj)
      (isChernClasses_frameChern (permRep (κ K)) (r + 1)).1.proj_smul
    obtain ⟨π₀, hπ₀⟩ := FurtherNotions.ChernClass.exists_completionProj
      (p := Pullback.proj hs (compactsMap K)) fun _ _ => rfl
    have h1 := (Pullback.isBundleMap_map hs (compactsMap K)).pullback_relationValue (r := r + 1) hπ₀
      hπ Z fun j => ComplexCohomology.of (2 * j) (c j)
    have h2 := (hF K).pullback_relationValue (r := r + 1) hπ₀ hπ' (frameDisc _ r) (frameChern _ _)
    simp only [hc, hZ] at h1
    refine h1.trans (h2.symm.trans ?_)
    rw [relationValue_eq_zero (isChernClasses_frameChern _ _) (fun z hz =>
      (existsUnique_frameDisc _ _).unique hz (isDiscClass_frameDisc _ _)) hπ', map_zero, map_zero]
