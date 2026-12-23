/-
Nearly symmetric paths that depend smoothly on the time are continuous along marked surfaces.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.Persistence
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.PulledPaths

/-!
# Smooth families of nearly symmetric paths

Let the complex structure of a surface and nearly symmetric paths on its symmetric product depend
smoothly on the time, the paths off the tuples with a repeated point, near which they are the
complex structure.  Then the paths are continuous along the curve of marked surfaces.

## Main results

* `FurtherProofs.FloerNaturality.continuousOn_pullbackPath_of_dependsSmoothly`,
  `FurtherProofs.FloerNaturality.isContinuousCurve_of_dependsSmoothly`: the continuity.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter HeegaardFloer HeegaardFloer.PathCoefficients HeegaardFloer.ModuliTransport
  FloerAnalysis FloerAnalysis.SymFamily FurtherTheory.FloerNaturality

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- The tuples without a repeated point form an open set. -/
theorem isOpen_compl_repeatedTuples (S : Type*) [TopologicalSpace S] [T2Space S] (d : ℕ) :
    IsOpen (repeatedTuples S d)ᶜ := by
  have h1 : (repeatedTuples S d)ᶜ = SymmetricProductSpace.mk '' {p : Fin d → S | Injective p} := by
    ext x
    obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
    constructor
    · exact fun hp => ⟨p, not_not.1 fun h => hp ⟨p, h, rfl⟩, rfl⟩
    · rintro ⟨q, hq, hqp⟩ ⟨r, hr, hrp⟩
      obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (hqp.trans hrp.symm)
      exact hr (Injective.comp hq σ.injective)
  have h2 : {p : Fin d → S | Injective p} = ⋂ i, ⋂ j, {p | i ≠ j → p i ≠ p j} := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h i j hij => h.ne hij, fun h i j hij => by_contra fun hne => h i j hne hij⟩
  rw [h1, h2]
  refine SymmetricProductSpace.isOpenMap_mk _
    (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_)
  by_cases hij : i = j
  · simp [hij]
  · simpa [hij] using isOpen_ne_fun (continuous_apply i) (continuous_apply j)

/-- Injective maps carry tuples without a repeated point to such tuples. -/
theorem map_notMem_repeatedTuples {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] {d : ℕ}
    {h : S → S'} (hh : Injective h) {x : SymmetricProductSpace S d} (hx : x ∉ repeatedTuples S d) :
    SymmetricProductSpace.map h x ∉ repeatedTuples S' d := by
  obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
  rw [SymmetricProductSpace.map_mk]
  rintro ⟨q, hq, hqp⟩
  obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 hqp
  refine hx ⟨p, fun hp => hq ?_, rfl⟩
  have h1 : Injective (q ∘ σ) := hσ ▸ hh.comp hp
  exact (σ.injective_comp q).1 h1

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  {V : Set (SymmetricProductSpace S d)} {c : ℝ → MarkedSurface S}
  {J : ∀ t, EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace (c t).Carrier d)}

omit [RiemannSurface S] in
/-- At the time `0` a path is pulled back to itself. -/
theorem pullbackPath_of_eq_zero {t : ℝ} (ht : t = 0)
    (Φ : SymmetricProductSpace (c 0).Carrier d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace (c t).Carrier d)
    (hΦ : ∀ p : Fin d → (c 0).Carrier, Φ (SymmetricProductSpace.mk p) =
      SymmetricProductSpace.mk fun k => (c 0).map.symm.trans (c t).map (p k)) :
    pullbackPath Φ (J t) = J 0 := by
  subst ht
  obtain rfl : Φ = Diffeomorph.refl _ _ _ := Diffeomorph.ext fun x => by
    obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
    exact (hΦ p).trans (congrArg SymmetricProductSpace.mk
      (funext fun k => (c 0).map.apply_symm_apply (p k)))
  exact transport_refl _

/-- **Nearly symmetric paths that depend smoothly on the time** off the tuples with a repeated point
are continuous in the time, pulled back along a trivialised family of surfaces. -/
theorem continuousOn_pullbackPath_of_dependsSmoothly (hV : IsOpen V)
    (hdiag : repeatedTuples S d ⊆ V)
    (hJV : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ symmetricHomeomorph (c t).map '' V, ∀ v : Fin d → ℂ,
      J t s x v = complexStructurePath (SymmetricProductSpace (c t).Carrier d) s x v)
    (hs : DependsSmoothly (E := Fin d → ℂ) (E' := fun _ => Fin d → ℂ)
      (Y := fun p : ℝ × ℝ => SymmetricProductSpace (c p.1).Carrier d)
      (fun p => SymmetricProductSpace.map (c p.1).map) (fun p => J p.1 p.2)
      (univ ×ˢ Icc (0 : ℝ) 1) (repeatedTuples S d)ᶜ) {τ : ℝ → ℝ}
    {W : Set (SymmetricProductSpace (c 0).Carrier d)}
    {Φ : ∀ a, SymmetricProductSpace (c 0).Carrier d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace (c (τ a)).Carrier d} {g g'} (hτ : ContDiff ℝ ∞ τ)
    (hWV : W ⊆ symmetricHomeomorph (c 0).map '' V)
    (hF : IsTrivialisedFamily (T := fun a => (c (τ a)).Carrier)
      (fun a => (c 0).map.symm.trans (c (τ a)).map) Φ g g' univ 0 W) :
    ContinuousOn (fun a => pullbackPath (Φ a) (J (τ a))) univ := by
  set V₀ := symmetricHomeomorph (c 0).map '' V with hV₀
  have hV₀o : IsOpen V₀ := (symmetricHomeomorph (c 0).map).isOpenMap V hV
  refine continuousOn_smoothFamily isOpen_univ fun x₀ => ?_
  rintro ⟨a₀, s₀, z₀⟩ ⟨-, hs₀, hz₀⟩
  set φ := extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ with hφ
  have hφc : ContinuousOn φ.symm φ.target := continuousOn_extChartAt_symm x₀
  have hφt : IsOpen φ.target := isOpen_extChartAt_target x₀
  by_cases hx : φ.symm z₀ ∈ V₀
  · have hval : ∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ V₀, pullbackPath (Φ a) (J (τ a)) s x =
        pullbackPath (Φ a)
          (complexStructurePath (SymmetricProductSpace (c (τ a)).Carrier d)) s x := by
      intro a s hs x hx
      refine ContinuousLinearMap.ext fun v => mfderiv_injective (Φ a) x ?_
      rw [intertwines_pullbackPath, intertwines_pullbackPath]
      refine hJV (τ a) s hs _ ?_ _
      rw [← image_image_marking V (c 0) (c (τ a)), ← (hF.isInducedOff hWV (mem_univ a)).image_eq]
      exact mem_image_of_mem _ hx
    have hev : ∀ᶠ q : ℝ × (ℝ × (Fin d → ℂ)) in
        𝓝[univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ φ.target)] (a₀, (s₀, z₀)),
        coefficients (pullbackPath (Φ q.1) (J (τ q.1))) x₀ q.2 =
          coefficients (pullbackPath (Φ q.1)
            (complexStructurePath (SymmetricProductSpace (c (τ q.1)).Carrier d))) x₀ q.2 := by
      have h1 : ∀ᶠ q : ℝ × (ℝ × (Fin d → ℂ)) in
          𝓝[univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ φ.target)] (a₀, (s₀, z₀)), φ.symm q.2.2 ∈ V₀ := by
        refine mem_nhdsWithin_of_mem_nhds ?_
        exact (continuous_snd.comp continuous_snd).continuousAt.preimage_mem_nhds
          ((hφc.continuousAt (hφt.mem_nhds hz₀)).preimage_mem_nhds (hV₀o.mem_nhds hx))
      filter_upwards [h1, self_mem_nhdsWithin] with q hq hq'
      exact congrArg (fun L : (Fin d → ℂ) →L[ℝ] Fin d → ℂ =>
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) φ (φ.symm q.2.2) : _ →L[ℝ] Fin d → ℂ).comp
          (L.comp (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) φ.symm q.2.2)))
        (hval q.1 q.2.1 hq'.2.1 _ hq)
    exact (hF.contDiffOn_pullback x₀ _ ⟨mem_univ _, hs₀, hz₀⟩).congr_of_eventuallyEq hev
      (hev.self_of_nhdsWithin ⟨mem_univ _, hs₀, hz₀⟩)
  have htgt : φ.target = (chartAt (Fin d → ℂ) x₀).target := by simp [hφ]
  have hxR : φ.symm z₀ ∉ repeatedTuples (c 0).Carrier d := fun h =>
    hx (image_mk_subset_image_marking (c 0) hdiag h)
  set A₁ := {z | z ∈ φ.target ∧ φ.symm z ∈ Wᶜ ∩ (repeatedTuples (c 0).Carrier d)ᶜ} with hA₁
  have hA₁o : IsOpen A₁ := hφc.isOpen_inter_preimage hφt
    (hF.isClosed_support.isOpen_compl.inter (isOpen_compl_repeatedTuples _ d))
  have hz₁ : z₀ ∈ A₁ := ⟨hz₀, fun h => hx (hWV h), hxR⟩
  set m : (Fin d → ℂ) → SymmetricProductSpace S d := fun z =>
    SymmetricProductSpace.map (c 0).map.symm (φ.symm z) with hm
  have h1 := hs.comp (E₁ := Fin d → ℂ) (E := Fin d → ℂ) (E' := fun _ => Fin d → ℂ)
    (Z₁ := Fin d → ℂ) (m := m) (A₁ := A₁)
    (fun z hz => map_notMem_repeatedTuples (c 0).map.symm.injective hz.2.2)
    (fun z hz => (Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn (chartAt (Fin d → ℂ) x₀).symm
      (contMDiffOn_chart_symm (x := x₀)) (contMDiffOn_chart (x := x₀))
      (show z ∈ (chartAt (Fin d → ℂ) x₀).target from htgt ▸ hz.1)).comp
        (hg := isLocalDiffeomorphAt_map (c 0).map.symm hz.2.2))
    fun p _ z hz => (isLocalDiffeomorphAt_map (c p.1).map hz).mdifferentiableAt (by simp)
  obtain ⟨K, hK, hKJ⟩ := h1.exists_contDiffOn
  have hmap : ∀ a, ∀ z ∈ A₁, Φ a (φ.symm z) = SymmetricProductSpace.map (c (τ a)).map (m z) := by
    intro a z hz
    obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective (φ.symm z)
    rw [hm]
    dsimp only
    rw [← hp, SymmetricProductSpace.map_mk, SymmetricProductSpace.map_mk]
    exact hF.apply_of_notMem a (mem_univ a) p (hp ▸ hz.2.1)
  have hcoef : ∀ a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ A₁,
      coefficients (pullbackPath (Φ a) (J (τ a))) x₀ (s, z) = K (τ a, s) z := by
    intro a s hs z hz
    refine coefficients_pullbackPath hz.1 fun v => ?_
    have h2 := hKJ (τ a, s) ⟨mem_univ _, hs⟩ z hz v
    have h3 : Φ a ∘ φ.symm =ᶠ[𝓝 z] SymmetricProductSpace.map (c (τ a)).map ∘ m :=
      eventually_of_mem (hA₁o.mem_nhds hz) (hmap a)
    have key : ∀ y y' : SymmetricProductSpace (c (τ a)).Carrier d, y = y' → ∀ w : Fin d → ℂ,
        (show Fin d → ℂ from J (τ a) s y w) = J (τ a) s y' w := by
      rintro y _ rfl w
      rfl
    rw [h3.mfderiv_eq]
    exact h2.trans (key _ _ (hmap a z hz).symm _)
  have h2 : ContDiffOn ℝ ∞ (fun q : ℝ × (ℝ × (Fin d → ℂ)) => K (τ q.1, q.2.1) q.2.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ A₁)) :=
    hK.comp (((hτ.comp contDiff_fst).prodMk (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_snd)).contDiffOn fun q hq => ⟨⟨mem_univ _, hq.2.1⟩, hq.2.2⟩
  have h3 := (h2.congr fun q hq => hcoef q.1 q.2.1 hq.2.1 q.2.2 hq.2.2) (a₀, (s₀, z₀))
    ⟨mem_univ _, hs₀, hz₁⟩
  refine h3.mono_of_mem_nhdsWithin ?_
  refine mem_nhdsWithin.2 ⟨{q | q.2.2 ∈ A₁}, hA₁o.preimage (continuous_snd.comp continuous_snd),
    hz₁, fun q hq => ⟨mem_univ _, hq.2.2.1, hq.1⟩⟩

/-- **Nearly symmetric paths that depend smoothly on the time** off the tuples with a repeated point
are continuous along the curve of marked surfaces. -/
theorem isContinuousCurve_of_dependsSmoothly (hV : IsOpen V) (hdiag : repeatedTuples S d ⊆ V)
    (hc : IsSurfaceFamily univ fun t => (c t).map)
    (hJV : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ symmetricHomeomorph (c t).map '' V, ∀ v : Fin d → ℂ,
      J t s x v = complexStructurePath (SymmetricProductSpace (c t).Carrier d) s x v)
    (hs : DependsSmoothly (E := Fin d → ℂ) (E' := fun _ => Fin d → ℂ)
      (Y := fun p : ℝ × ℝ => SymmetricProductSpace (c p.1).Carrier d)
      (fun p => SymmetricProductSpace.map (c p.1).map) (fun p => J p.1 p.2)
      (univ ×ˢ Icc (0 : ℝ) 1) (repeatedTuples S d)ᶜ) : IsContinuousCurve V c J where
  isSurfaceFamily := hc
  tendsto _ _ Φ _ _ hτ hτid hWV hF := by
    have h := ((continuousOn_pullbackPath_of_dependsSmoothly hV hdiag hJV hs hτ hWV hF).continuousAt
      (x := 0) univ_mem).tendsto
    rwa [pullbackPath_of_eq_zero hτid.self_of_nhds (Φ 0) hF.apply_base] at h

end FurtherProofs.FloerNaturality
