/-
Exchanges and isotopies of systems on a closed surface, and the bodies below them.
-/
import Canon.Bridge.Proofs.Sutured.Moves.Slides.ParallelReplace
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.SameSide.ClosedExchange
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.SameSide.Ends
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.SameSide.SameBody

/-!
# Exchanges and isotopies on a closed surface

After an exchange a system has, below a point outside the disc of the exchange, the same body as
before.  So if a point can be found below which the new system, moved by an isotopy, has the same
body as a second one, the same holds of the old system: the point outside the disc is first
pushed to that point off the new system.

## Main definitions

* `FloerTheory.BorderedSides.HasBodyUpToIsotopy`.

## Main results

* `FloerTheory.BorderedSides.HasBodyUpToIsotopy.of_exchange`,
  `FloerTheory.BorderedSides.HasBodyUpToIsotopy.of_isotopy`.
* `FloerTheory.BorderedSides.exists_isotopy_parallel`,
  `FloerTheory.BorderedSides.exists_isotopy_transverse`: parallels and transversality.
-/

open Set Function Filter Topology Metric Canon FloerAnalysis
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FloerTheory.BorderedSides

open Sutured.Slides

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {n m : ℕ}
  {γ : Fin n → Circle → X} {δ δ' : Fin m → Circle → X}

/-- After some isotopy of the surface the system `γ` has the same body as `δ` below some
point. -/
def HasBodyUpToIsotopy (γ : Fin n → Circle → X) (δ : Fin m → Circle → X) : Prop :=
  ∃ (Ψ : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) (∅ : Set X)) (p : X),
    HaveSameBody p (fun i => Ψ.map 1 '' range (γ i)) fun j => range (δ j)

/-- An isotopy can be run backwards. -/
theorem exists_ambientIsotopy_symm {P : Set X} (Ψ : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) P) :
    ∃ Φ : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) P, ∀ t, Φ.map t = (Ψ.map t).symm :=
  ⟨{  map := fun t => (Ψ.map t).symm
      contMDiff_map := Ψ.contMDiff_symm
      contMDiff_symm := Ψ.contMDiff_map
      map_zero := fun z => by
        conv_lhs => rw [← Ψ.map_zero z]
        exact (Ψ.map 0).toEquiv.symm_apply_apply z
      map_eq_self := fun t z hz => by
        conv_lhs => rw [← Ψ.map_eq_self t z hz]
        exact (Ψ.map t).toEquiv.symm_apply_apply z }, fun _ => rfl⟩

/-- Circles carried by an isotopy form a system, and kill the old ones and are killed by them. -/
theorem isSystem_of_isotopy (hδ : MOV.IsSystem ∅ δ)
    (Ψ : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) (∅ : Set X))
    (hs : ∀ l, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (δ' l))
    (he : ∀ l, range (δ' l) = Ψ.map 1 '' range (δ l)) :
    MOV.IsSystem ∅ δ' ∧ (∀ l, IsKilledBy (fun j => range (δ j)) (range (δ' l))) ∧
      ∀ l, IsKilledBy (fun j => range (δ' j)) (range (δ l)) := by
  refine ⟨⟨hs, fun a b hab => ?_, fun _ => disjoint_empty _, ?_⟩, fun l G _ φ hφ hk => ?_,
    fun l G _ φ hφ hk => ?_⟩
  · show Disjoint (range (δ' a)) (range (δ' b))
    rw [he, he]
    exact (disjoint_image_iff (Ψ.map 1).injective).2 (hδ.disjoint hab)
  · simp only [he, ← image_iUnion]
    rw [show (Ψ.map 1 : X → X) = (Ψ.map 1).toHomeomorph from rfl, ← Homeomorph.image_compl]
    exact hδ.isPreconnected_compl.image _ (Ψ.map 1).toHomeomorph.continuous.continuousOn
  · have hc : Continuous fun q : I × Circle => Ψ.map q.1 (δ l q.2) :=
      Ψ.contMDiff_map.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        ((hδ.isSmoothEmbedding l).contMDiff.continuous.comp continuous_snd))
    have h := Killed.of_homotopy hφ (K := fun q : I × Circle => Ψ.map q.1 (δ l q.2)) hc
      (by simpa [Function.comp_def] using
        (Ψ.map 1).toHomeomorph.isEmbedding.comp (hδ.isSmoothEmbedding l).isEmbedding)
      (by simpa [Ψ.map_zero] using hk l)
    rw [he, ← range_comp]
    simpa [Function.comp_def] using h
  · have hc : Continuous fun q : I × Circle => Ψ.map (unitInterval.symm q.1) (δ l q.2) :=
      Ψ.contMDiff_map.continuous.comp (((continuous_subtype_val.comp
        unitInterval.continuous_symm).comp continuous_fst).prodMk
        ((hδ.isSmoothEmbedding l).contMDiff.continuous.comp continuous_snd))
    have h := Killed.of_homotopy hφ
      (K := fun q : I × Circle => Ψ.map (unitInterval.symm q.1) (δ l q.2)) hc
      (by simpa [Ψ.map_zero] using (hδ.isSmoothEmbedding l).isEmbedding)
      (by
        have h := hk l
        simp only [he] at h
        rw [← range_comp] at h
        simpa [Function.comp_def] using h)
    simpa [Ψ.map_zero] using h

/-- **Isotopies of the second system** do not matter. -/
theorem HasBodyUpToIsotopy.of_isotopy (h : HasBodyUpToIsotopy γ δ')
    (Ψ : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) (∅ : Set X))
    (he : ∀ l, range (δ' l) = Ψ.map 1 '' range (δ l)) : HasBodyUpToIsotopy γ δ := by
  obtain ⟨Φ, p, hp⟩ := h
  obtain ⟨Ψ', hΨ'⟩ := exists_ambientIsotopy_symm Ψ
  obtain ⟨Θ, hΘ⟩ := Φ.exists_trans subset_rfl Ψ'
  have hb := hp.image (Ψ'.map 1).toHomeomorph
  refine ⟨Θ, Ψ'.map 1 p, ?_⟩
  rw [show (fun i => Θ.map 1 '' range (γ i)) =
      fun i => (Ψ'.map 1).toHomeomorph '' (Φ.map 1 '' range (γ i)) from funext fun i => by
    rw [image_image]
    exact image_congr fun z _ => (hΘ z).1,
    show (fun j => range (δ j)) = fun j => (Ψ'.map 1).toHomeomorph '' range (δ' j) from
      funext fun j => by
        rw [he, image_image]
        simp [hΨ']]
  exact hb

variable [RiemannSurface X] [CompactSpace X]

/-- **Exchanges of the first system.**  A body of the exchanged system is one of the old one. -/
theorem HasBodyUpToIsotopy.of_exchange (hγ : MOV.IsSystem ∅ γ) (C : Capping γ) {c : Circle → X}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) (hd : range c ⊆ (⋃ l, range (γ l))ᶜ)
    {g : ℂ → C.Surface} (hg : IsDiscMap g) (hbd : g '' sphere 0 1 = range (C.incl ∘ c))
    {i : Fin n} {s : Bool} (hin : C.centre (i, s) ∈ g '' ball 0 1)
    (hout : C.centre (i, !s) ∉ g '' ball 0 1) (h : HasBodyUpToIsotopy (update γ i c) δ) :
    HasBodyUpToIsotopy γ δ := by
  classical
  have := HeegaardFloer.SmoothEmbedding.isManifold_real X
  have : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace ℂ X
  obtain ⟨Φ, p, hp⟩ := h
  obtain ⟨hγ₁, hkill⟩ := exists_exchange_closed hγ C hc hd hg hbd hin hout
  obtain ⟨w, hw, hwg⟩ := exists_notMem_disc C hg
  obtain ⟨hk₁, hk₂⟩ := hkill w hw hwg
  have hwc : w ∉ range c := fun ⟨u, hu⟩ =>
    hwg (image_mono sphere_subset_closedBall (hbd ▸ ⟨u, congrArg C.incl hu⟩))
  have hwu : ∀ l, w ∉ range (update γ i c l) := fun l hl => by
    rcases eq_or_ne l i with rfl | hli
    · exact hwc (by simpa using hl)
    · exact hw (mem_iUnion.2 ⟨l, by simpa [update_of_ne hli] using hl⟩)
  -- below `w` the two systems have the same body
  have hbody : HaveSameBody w (fun l => range (γ l)) fun l => range (update γ i c l) := by
    refine ⟨fun l hl => hw (mem_iUnion.2 ⟨l, hl⟩), hwu, fun l => ?_, fun l => ?_, fun q hq => ?_⟩
    · rcases eq_or_ne l i with rfl | hli
      · exact hk₂
      · have := isKilledBy_self
          (fun j => (Subtype.val ⁻¹' range (update γ i c j) : Set ({w}ᶜ : Set X))) l
        simpa only [update_of_ne hli] using this
    · rcases eq_or_ne l i with rfl | hli
      · simpa only [update_self] using hk₁
      · simpa only [update_of_ne hli] using isKilledBy_self
          (fun j => (Subtype.val ⁻¹' range (γ j) : Set ({w}ᶜ : Set X))) l
    · obtain ⟨q', hq', hv⟩ := exists_loop_off_disc C hγ.disjoint hc hd hg hbd hw hwg q hq
      refine ⟨q', fun t ht => hq' t ?_, fun G _ φ hφ hk => hv G φ hφ fun j => ?_⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.1 ht
        rcases eq_or_ne j i with rfl | hji
        · exact Or.inr (by simpa using hj)
        · exact Or.inl (mem_iUnion.2 ⟨j, by simpa [update_of_ne hji] using hj⟩)
      · rcases eq_or_ne j i with rfl | hji
        · exact isKilledBy_of_compl_singleton (fun h => hw (mem_iUnion.2 ⟨j, h⟩)) hk₂ G φ hφ hk
        · simpa [update_of_ne hji] using hk j
  -- push the point to `p`
  set K := ⋃ l, range (update γ i c l) with hK
  have hKc : IsClosed K := isClosed_iUnion_of_finite fun l =>
    (isCompact_range (hγ₁.isSmoothEmbedding l).contMDiff.continuous).isClosed
  have hp₀ : (Φ.map 1).symm p ∉ K := fun hp₀ => by
    obtain ⟨l, hl⟩ := mem_iUnion.1 hp₀
    exact hp.notMem_left l ⟨_, hl, (Φ.map 1).toEquiv.apply_symm_apply p⟩
  have hwK : w ∈ Kᶜ := fun h => let ⟨l, hl⟩ := mem_iUnion.1 h; hwu l hl
  have hjoin : JoinedIn Kᶜ w ((Φ.map 1).symm p) :=
    ((hKc.isOpen_compl.isConnected_iff_isPathConnected.1
      ⟨⟨w, hwK⟩, hγ₁.isPreconnected_compl⟩).joinedIn _ hwK _ hp₀)
  obtain ⟨L, A, q, -, -, hLK, hqA, -, -⟩ :=
    exists_pushAlong hKc hjoin.somePath fun t => hjoin.somePath_mem t
  obtain ⟨Θ, hΘ⟩ := (A.restrict (empty_subset _)).exists_trans subset_rfl Φ
  have hΘz : ∀ z, Θ.map 1 z = Φ.map 1 (A.map 1 z) := fun z => (hΘ z).1
  have hfix : ∀ z ∈ K, A.map 1 z = z := fun z hz =>
    A.map_eq_self 1 z fun hL => disjoint_left.1 hLK hL hz
  have hwp : A.map 1 w = (Φ.map 1).symm p := by
    have h1 := hqA 1
    rw [Path.target] at h1
    simpa using h1.symm
  refine ⟨Θ, p, ?_⟩
  have himage := hbody.image (Θ.map 1).toHomeomorph
  rw [show (Θ.map 1).toHomeomorph w = p by
    show Θ.map 1 w = p
    rw [hΘz, hwp]
    exact (Φ.map 1).toEquiv.apply_symm_apply p,
    show (fun l => (Θ.map 1).toHomeomorph '' range (update γ i c l)) =
      fun l => Φ.map 1 '' range (update γ i c l) from funext fun l => image_congr fun z hz => by
        show Θ.map 1 z = _
        rw [hΘz, hfix z (mem_iUnion.2 ⟨l, hz⟩)]] at himage
  exact himage.trans hp

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] (d : X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F) (o : ManifoldOrientation (𝓡 2) F)

omit [CompactSpace X] [RiemannSurface X] in
include o in
/-- A circle moved to a parallel in a band that misses the others is moved by an isotopy. -/
theorem exists_isotopy_parallel {k : Fin m} {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e)
    (hcore : (he.parallel 0).range = d '' range (δ k))
    (hdisj : ∀ l, l ≠ k → Disjoint (range e) (d '' range (δ l))) {r : ℝ} {c : Circle → X}
    (hcr : d '' range c = (he.parallel r).range) :
    ∃ Ψ : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) (∅ : Set X),
      ∀ l, range (update δ k c l) = Ψ.map 1 '' range (δ l) := by
  obtain ⟨h, hh, hmove⟩ := exists_isIsotopicToIdIn_parallel o he.isOpen_range he Subset.rfl 0 r
  have hfix : ∀ x ∉ range e, h x = x := fun x hx => hh.apply_of_notMem hx
  obtain ⟨Φ, hΦ, hΦ', hΦ0, rfl, -⟩ := hh
  refine ⟨{
    map := fun t => (d.trans (Φ t)).trans d.symm
    contMDiff_map := d.symm.contMDiff.comp
      (hΦ.comp (contMDiff_fst.prodMk (d.contMDiff.comp contMDiff_snd)))
    contMDiff_symm := d.symm.contMDiff.comp
      (hΦ'.comp (contMDiff_fst.prodMk (d.contMDiff.comp contMDiff_snd)))
    map_zero := fun x => by simp [hΦ0]
    map_eq_self := fun _ _ h => h.elim }, fun l => ?_⟩
  refine (show Injective (d : X → F) from d.injective).image_injective ?_
  rw [image_image]
  simp only [Diffeomorph.coe_trans, comp_apply, Diffeomorph.apply_symm_apply]
  rcases eq_or_ne l k with rfl | hl
  · rw [update_self, hcr, ← image_image (Φ 1) d, ← hcore]
    unfold SimpleClosedCurve.range
    rw [← range_comp]
    exact congrArg range (funext fun t => (hmove t).symm)
  · rw [update_of_ne hl]
    exact image_congr fun x hx =>
      (hfix _ fun h' => disjoint_left.1 (hdisj l hl) h' (mem_image_of_mem d hx)).symm

omit [CompactSpace X] in
include o in
/-- An isotopy makes a system transverse to the circles of a capping. -/
theorem exists_isotopy_transverse (C : Capping γ) (hδ : MOV.IsSystem ∅ δ) :
    ∃ (δ' : Fin m → Circle → X) (Ψ : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) (∅ : Set X)),
      (∀ l, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (δ' l)) ∧
      (∀ l, range (δ' l) = Ψ.map 1 '' range (δ l)) ∧
      ∀ l j (z : SimpleClosedCurve (𝓡 2) F), z.range = d '' range (δ' j) →
        (C.core d l).IsTransverse z := by
  classical
  have := HeegaardFloer.SmoothEmbedding.isManifold_real X
  suffices key : ∀ s : Finset (Fin m), ∃ (δ' : Fin m → Circle → X)
      (Ψ : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) (∅ : Set X)),
      (∀ l, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (δ' l)) ∧
      (∀ l, range (δ' l) = Ψ.map 1 '' range (δ l)) ∧
      ∀ l, ∀ j ∈ s, ∀ z : SimpleClosedCurve (𝓡 2) F, z.range = d '' range (δ' j) →
        (C.core d l).IsTransverse z by
    obtain ⟨δ', Ψ, h₁, h₂, h₃⟩ := key Finset.univ
    exact ⟨δ', Ψ, h₁, h₂, fun l j => h₃ l j (Finset.mem_univ j)⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨δ, .refl, hδ.isSmoothEmbedding, fun l => by simp [Isotopy.AmbientIsotopy.refl],
      by simp⟩
  | @insert k s _ ih =>
    obtain ⟨δ', Ψ, hs', he', ht⟩ := ih
    set U := (⋃ l ∈ {l | l ≠ k}, d '' range (δ' l))ᶜ
    have hU : IsOpen U := ((toFinite _).isClosed_biUnion fun l _ => (((isCompact_range
      (hs' l).contMDiff.continuous).image d.contMDiff.continuous)).isClosed).isOpen_compl
    obtain ⟨z, hz⟩ := exists_curve d (hs' k)
    obtain ⟨e, he, hez, heU⟩ := exists_annularBand_subset o hU (γ := z) fun y hy => by
      simp only [U, mem_compl_iff, mem_iUnion, exists_prop, not_exists, not_and]
      intro l hl hyl
      rw [hz, he'] at hy
      rw [he'] at hyl
      exact disjoint_left.1 ((disjoint_image_iff d.injective).2
        ((disjoint_image_iff (Ψ.map 1).injective).2 (hδ.disjoint hl))) hyl hy
    have hdisj : ∀ l, l ≠ k → Disjoint (range e) (d '' range (δ' l)) := fun l hl =>
      disjoint_left.2 fun y hy hy' => heU hy (mem_biUnion hl hy')
    obtain ⟨r, -, -, hr⟩ := he.exists_isTransverse_parallel (C.core d) zero_lt_one finite_empty
    obtain ⟨c, hc, hcr⟩ := exists_circle_of_curve d (he.parallel r)
    obtain ⟨Ψ₁, hΨ₁⟩ := exists_isotopy_parallel d o he (by rw [hez, hz]) hdisj hcr
    obtain ⟨Θ, hΘ⟩ := Ψ.exists_trans subset_rfl Ψ₁
    refine ⟨update δ' k c, Θ, fun l => ?_, fun l => ?_, fun l j hjs w hw => ?_⟩
    · rcases eq_or_ne l k with rfl | hl
      · rwa [update_self]
      · rw [update_of_ne hl]
        exact hs' l
    · rw [hΨ₁, he', image_image]
      exact image_congr fun x _ => (hΘ x).1.symm
    · rcases eq_or_ne j k with rfl | hjk
      · rw [update_self, hcr] at hw
        exact ((hr l).symm).of_range_eq rfl hw
      · rw [update_of_ne hjk] at hw
        exact ht l j ((Finset.mem_insert.1 hjs).resolve_left hjk) w hw

end FloerTheory.BorderedSides

end
