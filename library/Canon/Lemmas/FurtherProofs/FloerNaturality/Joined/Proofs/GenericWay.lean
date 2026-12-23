/-
Records of one diagram with nearby complex structures are joined by ways of regular paths.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Joined.Proofs.Transition

/-!
# Ways between nearby complex structures

In a smooth family of complex structures without spheres through generators those near the time zero
are joined to the one there by a smooth way of paths of the data with generic ends.  The way can be
chosen near a generic path, so a property that holds for all paths near such a path, carried to the
nearby surfaces, holds all along the way.

## Main results

* `FurtherProofs.FloerNaturality.NearbyProducts.exists_nhds_way_of`: ways near a given path.
* `FurtherProofs.FloerNaturality.eventually_exists_way`: ways with generic ends.
-/

open scoped Manifold ContDiff ENNReal Topology
open Set Filter HeegaardFloer HeegaardFloer.PathCoefficients HeegaardFloer.ModuliTransport
  FloerAnalysis FurtherTheory.FloerNaturality

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : BasedThreeManifold} {D : AnalyticDiagram N.orientation}
  {hd : 0 < D.genus + 1 - 1} {Z : ℝ → MarkedSurface D.Surface}

/-- **Ways near a path.**  Near the path `J₀` the way to a path at a nearby time is one of paths of
the data, and it has every property `P` that nearby paths eventually have. -/
theorem NearbyProducts.exists_nhds_way_of (T : NearbyProducts D hd Z)
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace (Z 0).Carrier (D.genus + 1 - 1))}
    (hJ₀ : (recordData D hd (Z 0)).IsPath J₀)
    {P : EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace (Z 0).Carrier (D.genus + 1 - 1)) → Prop}
    (hP : ∀ {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {τ : ι → ℝ}
      {J : ι → EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
        (SymmetricProductSpace (Z 0).Carrier (D.genus + 1 - 1))},
      IsNearbyPaths (recordData D hd (Z 0)) T.map τ J 0 J₀ l → ∀ᶠ i in l, P (J i)) :
    ∃ O ∈ 𝓝 J₀, ∀ᶠ a in 𝓝 0, ∀ B ∈ O, IsAlmostComplexPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) B →
      (∀ r ∈ Icc (0 : ℝ) 1, ∀ x ∈ (recordData D hd (Z 0)).nearDiagonal,
        B r x = referencePath T.map a r x) →
      (∀ t, (recordData D hd (Z (T.time (transitionPoint 0 a t)))).IsPath (T.way J₀ a B t) ∧
        P (transitionPath T.map 0 J₀ a B t)) ∧
      (∀ x₀ : SymmetricProductSpace (Z 0).Carrier (D.genus + 1 - 1),
        ContDiffOn ℝ ∞ (fun b : ℝ × (ℝ × (Fin (D.genus + 1 - 1) → ℂ)) =>
          coefficients (transitionPath T.map 0 J₀ a B b.1) x₀ b.2)
          (univ ×ˢ PathSpace.chartDomain (Fin (D.genus + 1 - 1) → ℂ) x₀)) ∧
      ∀ r ∈ Icc (0 : ℝ) 1, ∀ x, transitionPath T.map 0 J₀ a B 1 r x = B r x := by
  have : CompactSpace (Z 0).Carrier := (recordDiagram D hd (Z 0)).isOfType.compactSpace
  let ι := {q : ℝ × EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace (Z 0).Carrier (D.genus + 1 - 1)) //
    IsAlmostComplexPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) q.2 ∧
      ∀ r ∈ Icc (0 : ℝ) 1, ∀ x ∈ (recordData D hd (Z 0)).nearDiagonal,
        q.2 r x = referencePath T.map q.1 r x}
  have hcount := isCountablyGenerated_nhdsWithin hJ₀.1
  set l : Filter ι := comap Subtype.val
    (𝓝 0 ×ˢ 𝓝[{K | IsAlmostComplexPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) K}] J₀) with hl
  have hτ : Tendsto (fun i : ι => i.1.1) l (𝓝 0) := tendsto_fst.comp tendsto_comap
  have hB : Tendsto (fun i : ι => i.1.2) l (𝓝 J₀) :=
    (tendsto_snd.comp tendsto_comap).mono_right nhdsWithin_le_nhds
  have H := IsNearbyPaths.transition T.isTrivialisedFamily T.support_subset T.referencePath_zero
    hJ₀ hτ (fun i => i.2.1) (fun i => i.2.2) hB
  have hall : ∀ {P : ι × ℝ → Prop}, (∀ᶠ q in l ×ˢ ⊤, P q) → ∀ᶠ i in l, ∀ t, P (i, t) := fun h =>
    (eventually_comap.1 (prod_top ▸ h)).mono fun i hi t => hi (i, t) rfl
  have h1 := hall (hP H)
  have h2 := hall (eventually_isNearlySymmetricPathFor_carried
    T.isTrivialisedFamily T.support_subset
    (recordData D hd (Z 0)).toNearlySymmetricData.isOpen_nearDiagonal
    (recordData D hd (Z 0)).toNearlySymmetricData.diagonal_subset hJ₀ H.tendsto_param
    H.tendsto_path H.isAlmostComplexPath H.eq_pullback)
  have hN := fun r hr x => T.isUnit_add_referencePath hJ₀ (r := r) hr x
  have h3 := eventually_contDiffOn_transitionPath T.isTrivialisedFamily hJ₀.1 hN hτ
    (fun i => i.2.1) hB
  have h4 := eventually_transitionPath_one T.isTrivialisedFamily hJ₀.1 hN hτ (fun i => i.2.1) hB
  obtain ⟨u, hu, hsub⟩ := mem_comap.1 (h1.and (h2.and (h3.and h4)))
  obtain ⟨U, hU, Q, hQ, hUQ⟩ := mem_prod_iff.1 hu
  obtain ⟨O, hO, hOQ⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hQ
  refine ⟨O, hO, ?_⟩
  filter_upwards [hU] with a ha B hBO hBac hBV
  obtain ⟨k1, k2, k3, k4⟩ := @hsub ⟨(a, B), hBac, hBV⟩ (hUQ ⟨ha, hOQ ⟨hBO, hBac⟩⟩)
  refine ⟨fun t => ⟨?_, k1 t⟩, k3, k4⟩
  have h := k2 t (recordData D hd (Z (T.time (transitionPoint 0 a t)))).metric
    (T.isTrivialisedFamily.area_eq _ (mem_univ _))
  rwa [T.image_nearDiagonal] at h

/-- **Ways with generic ends.**  In a smooth family of complex structures without spheres through
generators every time near zero is joined to zero by a smooth way of paths of the data that are
generic at the ends.  It has every property `Q` that, near generic paths, holds for the images of
all paths on the nearby surfaces. -/
theorem eventually_exists_way (hd : 0 < D.genus + 1 - 1)
    (hZ : IsSurfaceFamily univ fun t => (Z t).map)
    (hs : ∀ t, (Z t).IsSphereFree (crossingTuples D)) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p)
    (hp' : p ≠ ⊤) {S : Set (AnalyticBridge.pointed D hd).Generator}
    {Q : ∀ t, EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace (Z t).Carrier (D.genus + 1 - 1)) → Prop}
    (hQ : ∀ (T : NearbyProducts D hd Z) {J₀ : EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
        (SymmetricProductSpace (Z 0).Carrier (D.genus + 1 - 1))},
      (recordData D hd (Z 0)).IsPath J₀ →
      IsLowRegular (D := recordDiagram D hd (Z 0)) p
        (markedGenerator (AnalyticBridge.pointed D hd) (Z 0) '' S) J₀ →
      ∀ {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {τ : ι → ℝ}
        {J : ι → EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
          (SymmetricProductSpace (Z 0).Carrier (D.genus + 1 - 1))},
      IsNearbyPaths (recordData D hd (Z 0)) T.map τ J 0 J₀ l →
        ∀ᶠ i in l, ∀ b, Q (T.time b) (pullbackPath (T.map b).symm (J i))) :
    ∀ᶠ a in 𝓝 0, ∃ (c : ℝ → ℝ) (K : ∀ t, EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
        (SymmetricProductSpace (Z (c t)).Carrier (D.genus + 1 - 1))),
      ContDiff ℝ ∞ c ∧ c 0 = 0 ∧ c 1 = a ∧
      (∀ t, (recordData D hd (Z (c t))).IsPath (K t) ∧ Q (c t) (K t)) ∧
      DependsSmoothly (E := Fin (D.genus + 1 - 1) → ℂ)
        (E' := fun _ : ℝ × ℝ => Fin (D.genus + 1 - 1) → ℂ)
        (Y := fun q => SymmetricProductSpace (Z (c q.1)).Carrier (D.genus + 1 - 1))
        (fun q => SymmetricProductSpace.map (Z (c q.1)).map) (fun q => K q.1 q.2)
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (repeatedTuples D.Surface (D.genus + 1 - 1))ᶜ ∧
      K 0 ∈ GenericPaths (record D hd (Z (c 0)) (hs _)) ∧
      K 1 ∈ GenericPaths (record D hd (Z (c 1)) (hs _)) := by
  obtain ⟨T⟩ := nonempty_nearbyProducts D hd Z hZ
  obtain ⟨O, hO, hO0, hgen⟩ := T.exists_isOpen_mem_genericPaths hs
  obtain ⟨J₀, hJ₀O, hJ₀, hJ₀T, hreg⟩ :=
    (recordData D hd (Z 0)).toNearlySymmetricData.exists_generic_near_complexStructure
      (holdsForGenericPath_isLowRegular (recordData D hd (Z 0)) hp hp'
        (markedGenerator (AnalyticBridge.pointed D hd) (Z 0) '' S)) (hO.mem_nhds hO0)
  obtain ⟨O₁, hO₁, hway⟩ := T.exists_nhds_way_of hJ₀
    (P := fun J => ∀ b, Q (T.time b) (pullbackPath (T.map b).symm J)) (hQ T hJ₀ hreg)
  have hgen0 := hgen.self_of_nhds
  filter_upwards [hgen, hway, T.time_eq,
    T.eventually_exists_isTransverse hZ hJ₀ (inter_mem hO₁ (hO.mem_nhds hJ₀O))]
    with a ha1 ha2 hta ⟨J, hJ, hJO, hJT⟩
  obtain ⟨k1, k2, k3⟩ := ha2 _ hJO.1
    ((isAlmostComplexPath_iff (intertwines_pullbackPath (T.map a) _)).1 hJ.1)
    fun r hr x hx => T.pullbackPath_of_mem hJ hr hx
  refine ⟨fun t => T.time (transitionPoint 0 a t), T.way J₀ a (pullbackPath (T.map a) J),
    T.contDiff_time.comp (contDiff_transitionPoint 0 a),
    (congrArg T.time (transitionPoint_zero 0 a)).trans T.time_zero,
    (congrArg T.time (transitionPoint_one 0 a)).trans hta, fun t => ⟨(k1 t).1, (k1 t).2 _⟩,
    T.dependsSmoothly_way hZ (fun t => (k1 t).1) k2, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := T.isTransverse_carried_zero hJ₀ hJ₀T
    have h3 := hgen0 _ h1 (mem_of_eq_of_mem
      (transport_pullbackPath (Φ := (T.map 0).symm) J₀) hJ₀O) h2
    have h4 : ∀ b, b = 0 → pullbackPath (T.map b).symm
        (transitionPath T.map 0 J₀ a (pullbackPath (T.map a) J) 0) ∈
          GenericPaths (record D hd (Z (T.time b)) (hs _)) := by
      rintro b rfl
      exact mem_genericPaths_congr h3 fun r hr => pullbackPath_congr _ fun x =>
        (transitionPath_zero hJ₀.1 hr (T.isUnit_add_referencePath hJ₀ hr x)).symm
    exact h4 _ (transitionPoint_zero 0 a)
  · have h4 : ∀ b, b = a → pullbackPath (T.map b).symm
        (transitionPath T.map 0 J₀ a (pullbackPath (T.map a) J) 1) ∈
          GenericPaths (record D hd (Z (T.time b)) (hs _)) := by
      rintro b rfl
      refine mem_genericPaths_congr (ha1 J hJ hJO.2 hJT) fun r hr => ?_
      exact (congrFun (transport_pullbackPath (Φ := T.map b) J) r).symm.trans
        (pullbackPath_congr (T.map b).symm fun x => (k3 r hr x).symm)
    exact h4 _ (transitionPoint_one 0 a)

end FurtherProofs.FloerNaturality
