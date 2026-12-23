import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.CurveIsotopy.Proofs.Crossings
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.CurveIsotopy.Proofs.Parallel
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.CurveIsotopy.Proofs.Transport

/-!
# Surfaces with several components

The isotopies of homotopic curves do not need a connected surface: the curves lie in one component,
and an isotopy of it extends.

## Main results

* `FurtherProofs.DInvariant.CurveIsotopy.exists_isotopy_of_homotopic`
* `FurtherProofs.DInvariant.CurveIsotopy.exists_isotopy_to_parallel`
-/

noncomputable section

open Set Function Filter Topology Surface Canon TopologicalSpace

open scoped Manifold ContDiff

namespace FurtherProofs.DInvariant.CurveIsotopy

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- A map carries curves that are homotopic up to direction to such curves. -/
theorem isHomotopicTo_of_lift {G : Type} [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) G] {f : G → F} (hf : Continuous f)
    {a' b' : SimpleClosedCurve (𝓡 2) G} {a b : SimpleClosedCurve (𝓡 2) F} (ha : ∀ t, f (a' t) = a t)
    (hb : ∀ t, f (b' t) = b t) (h : IsHomotopicTo a' b') : IsHomotopicTo a b := by
  obtain ⟨ε, hε, hh⟩ := h
  refine ⟨ε, hε, ?_⟩
  rw [show a.toFun = f ∘ a'.toFun from funext fun t => (ha t).symm,
    show (fun t => b (ε * t)) = f ∘ fun t => b' (ε * t) from funext fun t => (hb _).symm]
  exact hh.comp hf

/-- A null-homotopic curve of an open piece is null-homotopic. -/
theorem not_null_lift {G : Type} [TopologicalSpace G] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) G]
    {f : G → F} (hf : Continuous f) {a' : SimpleClosedCurve (𝓡 2) G}
    {a : SimpleClosedCurve (𝓡 2) F} (ha : ∀ t, f (a' t) = a t)
    (h : ∀ z, ¬ LoopHomotopic a.toFun fun _ => z) (z : G) :
    ¬ LoopHomotopic a'.toFun fun _ => z := fun hz => h (f z) <| by
  rw [show a.toFun = f ∘ a'.toFun from funext fun t => (ha t).symm]
  exact hz.comp hf

/-- Homotopic curves lie in one component, and are homotopic there. -/
theorem exists_component {a b : SimpleClosedCurve (𝓡 2) F} (h : IsHomotopicTo a b) :
    ∃ V : Opens F, ConnectedSpace V ∧ (∀ C : Set F, IsPreconnected C → (C ∩ V).Nonempty → C ⊆ V) ∧
      ∃ a' b' : SimpleClosedCurve (𝓡 2) V, (∀ t, (a' t : F) = a t) ∧ (∀ t, (b' t : F) = b t) ∧
        IsHomotopicTo a' b' := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
  obtain ⟨ε, hε, H, hH, h0, h1, hp⟩ := h
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  let V : Opens F := ⟨connectedComponent (a 0), isOpen_connectedComponent⟩
  have hV : ∀ C : Set F, IsPreconnected C → (C ∩ V).Nonempty → C ⊆ V := by
    rintro C hC ⟨x, hxC, hxV⟩
    have := hC.subset_connectedComponent hxC
    rwa [← connectedComponent_eq (show x ∈ connectedComponent (a 0) from hxV)] at this
  have hHV : ∀ q, H q ∈ V := fun q => hV _ (isPreconnected_range hH)
    ⟨H (0, 0), ⟨_, rfl⟩, by rw [h0]; exact mem_connectedComponent⟩ ⟨q, rfl⟩
  have hval : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (Subtype.val : V → F) := V.isLocalDiffeomorph_val
  have hrange : range (Subtype.val : V → F) = V := Subtype.range_coe
  obtain ⟨a', ha'⟩ := exists_lift_curve hval Subtype.val_injective a (by
    rw [hrange]
    rintro _ ⟨t, rfl⟩
    exact (h0 t).symm ▸ hHV _)
  have hb : ∀ t, b t = H (1, ε * t) := fun t => by simp only [h1, ← mul_assoc, hεε, one_mul]
  obtain ⟨b', hb'⟩ := exists_lift_curve hval Subtype.val_injective b (by
    rw [hrange]
    rintro _ ⟨t, rfl⟩
    exact (hb t).symm ▸ hHV _)
  exact ⟨V, isConnected_iff_connectedSpace.1 isConnected_connectedComponent, hV, a', b', ha', hb',
    ε, hε, loopHomotopic_lift hval Subtype.val_injective hH (fun t => (h0 t).trans (ha' t).symm)
      (fun t => (h1 t).trans (hb' _).symm) hp fun q => hrange ▸ hHV q⟩

variable [IsManifold (𝓡 2) ∞ F] [T2Space F] [SecondCountableTopology F]

/-- Homotopic curves are isotopic, inside an open set outside which there are only essential curves
of other classes. -/
theorem exists_isotopy_of_homotopic (o : ManifoldOrientation (𝓡 2) F) {U : Set F}
    (hU : IsOpen U) {a b : SimpleClosedCurve (𝓡 2) F} (haU : a.range ⊆ U) (hbU : b.range ⊆ U)
    (hh : IsHomotopicTo a b) (hn : ∀ z, ¬ LoopHomotopic a.toFun fun _ => z)
    (hO : HasOtherCurves U a) : ∃ h, IsIsotopicToIdIn (𝓡 2) U h ∧ h '' a.range = b.range := by
  obtain ⟨V, hVc, hV, a', b', ha', hb', hh'⟩ := exists_component hh
  have hval : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (Subtype.val : V → F) := V.isLocalDiffeomorph_val
  have hcv : Continuous (Subtype.val : V → F) := continuous_subtype_val
  have hr : ∀ {c' : SimpleClosedCurve (𝓡 2) V} {c : SimpleClosedCurve (𝓡 2) F},
      (∀ t, (c' t : F) = c t) → Subtype.val '' c'.range = c.range := fun h => by
    rw [SimpleClosedCurve.range, ← range_comp]
    exact congrArg range (funext h)
  obtain ⟨h, hhV, him⟩ := exists_isotopy_of_isHomotopicTo (o.restrict V) (a := a') (b := b')
    (hU.preimage hcv) (image_subset_iff.1 ((hr ha').trans_subset haU))
    (image_subset_iff.1 ((hr hb').trans_subset hbU)) hh' (not_null_lift hcv ha' hn)
    fun x hx => by
      obtain ⟨k, ⟨t, ht⟩, hkU, hk, hka⟩ := hO x hx
      obtain ⟨k', hk'⟩ := exists_lift_curve hval Subtype.val_injective k (by
        rw [Subtype.range_coe]
        exact hV _ (isPreconnected_range k.contMDiff_toFun.continuous) ⟨x, ⟨t, ht⟩, x.2⟩)
      refine ⟨k', ⟨t, Subtype.ext ((hk' t).trans ht)⟩, disjoint_left.2 ?_,
        not_null_lift hcv hk' hk, fun h => hka (isHomotopicTo_of_lift hcv hk' ha' h)⟩
      rintro _ ⟨u, rfl⟩ hu
      exact disjoint_left.1 hkU ⟨u, rfl⟩ (hk' u ▸ hu)
  obtain ⟨k, hk, hkf⟩ := exists_isotopy_of_injective hval Subtype.val_injective hhV
  refine ⟨k, hk.mono (image_preimage_subset _ _), ?_⟩
  rw [← hr ha', ← hr hb', ← him, ← image_comp, ← image_comp]
  exact image_congr fun x _ => hkf x

/-- A curve off a band that is homotopic to its core is isotopic, off the core, to a parallel of
it. -/
theorem exists_isotopy_to_parallel (o : ManifoldOrientation (𝓡 2) F) {e : ℝ × ℝ → F}
    (he : IsAnnularBand (𝓡 2) e) {a : SimpleClosedCurve (𝓡 2) F}
    (hae : Disjoint a.range (range e)) (hh : IsHomotopicTo a (he.parallel 0))
    (hn : ∀ z, ¬ LoopHomotopic a.toFun fun _ => z) :
    ∃ s ≠ 0, ∃ h, IsIsotopicToIdIn (𝓡 2) (core e)ᶜ h ∧ h '' a.range = (he.parallel s).range := by
  obtain ⟨V, hVc, hV, a', b', ha', hb', hh'⟩ := exists_component hh
  have hval : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (Subtype.val : V → F) := V.isLocalDiffeomorph_val
  have hcv : Continuous (Subtype.val : V → F) := continuous_subtype_val
  obtain ⟨e', he', hee⟩ := exists_lift_band hval Subtype.val_injective he (by
    rw [Subtype.range_coe]
    exact hV _ (isPreconnected_range he.contMDiff.continuous)
      ⟨e (0, 0), ⟨_, rfl⟩, by rw [show e (0, 0) = b' 0 from (hb' 0).symm]; exact (b' 0).2⟩)
  obtain rfl : he'.parallel 0 = b' := SimpleClosedCurve.ext_toFun (funext fun t =>
    Subtype.ext ((hee _).trans (hb' t).symm))
  obtain ⟨s, hs, h, hhV, him⟩ := exists_isotopy_parallel (o.restrict V) he' (a := a')
    (disjoint_left.2 (by
      rintro _ ⟨t, rfl⟩ ⟨q, hq⟩
      exact disjoint_left.1 hae ⟨t, rfl⟩ ⟨q, by rw [← hee, hq]; exact ha' t⟩)) hh'
    (not_null_lift hcv ha' hn)
  obtain ⟨k, hk, hkf⟩ := exists_isotopy_of_injective hval Subtype.val_injective hhV
  refine ⟨s, hs, k, hk.mono ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ ⟨t, ht⟩
    exact hx ⟨t, Subtype.ext ((hee _).trans ht)⟩
  · have hr : ∀ {c' : SimpleClosedCurve (𝓡 2) V} {c : SimpleClosedCurve (𝓡 2) F},
        (∀ t, (c' t : F) = c t) → Subtype.val '' c'.range = c.range := fun h => by
      rw [SimpleClosedCurve.range, ← range_comp]
      exact congrArg range (funext h)
    rw [← hr ha', ← hr (c' := he'.parallel s) (c := he.parallel s) fun t => hee _, ← him,
      ← image_comp, ← image_comp]
    exact image_congr fun x _ => hkf x

end FurtherProofs.DInvariant.CurveIsotopy
