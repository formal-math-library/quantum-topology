/-
Generic choices over the nearby members of a smooth family of complex structures.
-/
import Canon.Lemmas.FurtherNotions.NearbyChoices.Proofs.ReadingLimit
import Canon.Lemmas.FurtherNotions.NearbyChoices.Proofs.Rereading

/-!
# Generic choices over nearby surfaces

In a smooth family of complex structures without spheres through generators there is a choice of a
generic path at the time zero that has choices of generic paths at all nearby times close to it.

## Main result

* `FurtherNotions.exists_generic_choice`: the choices.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Function Filter HeegaardFloer HeegaardFloer.PathCoefficients
  HeegaardFloer.ModuliTransport FloerAnalysis FloerAnalysis.SymFamily FurtherTheory.FloerNaturality
  FurtherProofs.FloerNaturality

noncomputable section

namespace FurtherNotions

variable {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation}
  {hd : 0 < D.genus + 1 - 1} {Z : ℝ → MarkedSurface D.Surface} (T : NearbyProducts D hd Z)

/-- Choices over nearby surfaces are close when the paths are, carried to one surface. -/
theorem exists_nhds_reads_mem (hZ : IsSurfaceFamily univ fun t => (Z t).map)
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace (Z 0).Carrier (D.genus + 1 - 1))}
    (hJ₀ : (recordData D hd (Z 0)).IsPath J₀) {p₀ : StructurePair D} (hp₀ : Reads p₀ (Z 0) J₀)
    {O : Set (StructurePair D)} (hO : O ∈ 𝓝 p₀) :
    ∃ Q ∈ 𝓝 J₀, ∀ᶠ a in 𝓝 0, ∀ K, (recordData D hd (Z (T.time a))).IsPath K →
      pullbackPath (T.map a) K ∈ Q → ∀ p, Reads p (Z (T.time a)) K → p ∈ O := by
  let ι := {q : ((a : ℝ) × EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace (Z (T.time a)).Carrier (D.genus + 1 - 1))) × StructurePair D //
    (recordData D hd (Z (T.time q.1.1))).IsPath q.1.2 ∧ Reads q.2 (Z (T.time q.1.1)) q.1.2}
  let l : Filter ι :=
    comap (fun i => (i.1.1.1, pullbackPath (T.map i.1.1.1) i.1.1.2)) (𝓝 0 ×ˢ 𝓝 J₀)
  have H := tendsto_pair T hZ (l := l) (a := fun i => i.1.1.1) (K := fun i => i.1.1.2)
    (p := fun i => i.1.2) (tendsto_fst.comp tendsto_comap) (fun i => i.2.1) hJ₀
    (tendsto_snd.comp tendsto_comap) (fun i => i.2.2) hp₀
  obtain ⟨u, hu, hsub⟩ := mem_comap.1 (H hO)
  obtain ⟨U, hU, Q, hQ, hUQ⟩ := mem_prod_iff.1 hu
  exact ⟨Q, hQ, mem_of_superset hU fun a ha K hK hKQ p hp =>
    @hsub ⟨(⟨a, K⟩, p), hK, hp⟩ (hUQ ⟨ha, hKQ⟩)⟩

/-- **Generic choices over nearby surfaces.**  In a smooth family of complex structures without
spheres through generators there is a generic path at the time zero such that the choice of it and
its surface is close to one of a generic path at every nearby time. -/
theorem exists_generic_choice (hd : 0 < D.genus + 1 - 1)
    (hZ : IsSurfaceFamily univ fun t => (Z t).map)
    (hs : ∀ t, (Z t).IsSphereFree (crossingTuples D)) :
    ∃ J₀ ∈ GenericPaths (record D hd (Z 0) (hs 0)),
      ∃ p₀, IsChoice (record D hd (Z 0) (hs 0)) p₀ (record D hd (Z 0) (hs 0)) J₀ ∧
        ∀ O ∈ 𝓝 p₀, ∀ᶠ t in 𝓝 0, ∃ J ∈ GenericPaths (record D hd (Z t) (hs t)), ∃ p ∈ O,
          IsChoice (record D hd (Z 0) (hs 0)) p (record D hd (Z t) (hs t)) J := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  obtain ⟨T⟩ := nonempty_nearbyProducts D hd Z hZ
  obtain ⟨O, hO, hO0, hgen⟩ := T.exists_isOpen_mem_genericPaths hs
  obtain ⟨J₀, hJ₀O, hJ₀, hJ₀T, -⟩ :=
    (recordData D hd (Z 0)).toNearlySymmetricData.exists_generic_near_complexStructure
      (holdsForGenericPath_isLowRegular (recordData D hd (Z 0)) (p := 4) (by norm_num)
        (by norm_num) univ) (hO.mem_nhds hO0)
  have h0 : J₀ ∈ GenericPaths (record D hd (Z 0) (hs 0)) := by
    obtain ⟨h1, h2⟩ := T.isTransverse_carried_zero hJ₀ hJ₀T
    have h3 := hgen.self_of_nhds _ h1 (mem_of_eq_of_mem
      (transport_pullbackPath (Φ := (T.map 0).symm) J₀) hJ₀O) h2
    have key : ∀ (Y : MarkedSurface D.Surface) (hY : Y.IsSphereFree (crossingTuples D))
        (_ : Y = Z 0) (Φ : SymmetricProductSpace (Z 0).Carrier (D.genus + 1 - 1) ≃ₘ^∞⟮
          𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ), 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)⟯
            SymmetricProductSpace Y.Carrier (D.genus + 1 - 1)),
        (∀ p, Φ (SymmetricProductSpace.mk p) =
          SymmetricProductSpace.mk fun k => (Z 0).map.symm.trans Y.map (p k)) →
        pullbackPath Φ.symm J₀ ∈ GenericPaths (record D hd Y hY) →
          J₀ ∈ GenericPaths (record D hd (Z 0) (hs 0)) := by
      rintro _ _ rfl Φ hΦ h
      obtain rfl : Φ = Diffeomorph.refl _ _ _ := Diffeomorph.ext fun x => by
        obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
        exact (hΦ p).trans (congrArg SymmetricProductSpace.mk
          (funext fun k => (Z 0).map.apply_symm_apply (p k)))
      rwa [show pullbackPath (Diffeomorph.refl _ _ _).symm J₀ = J₀ from transport_refl J₀] at h
    exact key _ _ (congrArg Z T.time_zero) _ T.isTrivialisedFamily.apply_base h3
  have hself := agreeUpToStructure_self_record hd (hs 0)
  obtain ⟨p₀, hp₀⟩ := exists_reads (Z 0) J₀
  obtain ⟨q₀, hq₀⟩ := exists_isChoice (agreeUpToStructure_refl (record D hd (Z 0) (hs 0))) h0.1
  refine ⟨J₀, h0, q₀, hq₀, fun O' hO' => ?_⟩
  have h1 := eventually_mem_of_agree hself (isChoice_record hd (hs 0) hJ₀ hp₀) hq₀ hO'
  obtain ⟨Q, hQ, h2⟩ := exists_nhds_reads_mem T hZ hJ₀ hp₀ h1
  set R : ℝ → AnalyticDiagram X.orientation := fun t => record D hd (Z t) (hs t) with hR
  show ∀ᶠ t in 𝓝 0, ∃ J ∈ GenericPaths (R t), ∃ p ∈ O', IsChoice (R 0) p (R t) J
  filter_upwards [hgen, h2, T.time_eq, T.eventually_exists_isTransverse hZ hJ₀ (inter_mem hQ
    (hO.mem_nhds hJ₀O))] with a ha1 ha2 hta ⟨J, hJ, hJO, hJT⟩
  rw [← hta]
  have hgJ := ha1 J hJ hJO.2 hJT
  obtain ⟨p, hp⟩ := exists_reads (Z (T.time a)) J
  obtain ⟨F, hF⟩ := agreeUpToStructure_symm hself
  obtain ⟨q, hq⟩ := exists_isChoice
    (agreeUpToStructure_trans hF (agreeUpToStructure_self_record hd (hs (T.time a)))) hgJ.1
  exact ⟨J, hgJ, q, ha2 J hJ hJO.1 p hp _ _ (isChoice_record hd (hs (T.time a)) hJ hp) q hq, hq⟩

end FurtherNotions
