/-
Systems of circles of a handlebody off a circle that bounds in it.
-/
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.SameSide.ClosedStep
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.SameSide.ExchangeBody
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CompleteSystems
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.SystemChains
import Canon.Lemmas.FurtherProofs.LightFloer.FloerTheory.BorderedSides.SameSide.ClosedDescent

/-!
# Systems off a circle

A circle bounds in a handlebody, and a system of the handlebody may cross it. Surgeries along the
circle remove the crossings, so some other system of the handlebody is off the circle.

## Main results

* `FurtherProofs.FloerNaturality.Body.IsOfSystem.exists_disjoint`: the system off the circle.
-/

noncomputable section

open Set Function Topology Metric Canon FloerAnalysis Sutured.Slides FloerTheory.BorderedSides
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

section Surface

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {n : ℕ}
  {γ : Fin n → Circle → X} {S : Set X}

/-- Some system off the set and the given circles kill each other. -/
private def HasSystemOff (γ : Fin n → Circle → X) (S : Set X) : Prop :=
  ∃ γ' : Fin n → Circle → X, MOV.IsSystem S γ' ∧
    (∀ i, IsKilledBy (fun j => range (γ j)) (range (γ' i))) ∧
      ∀ i, IsKilledBy (fun j => range (γ' j)) (range (γ i))

/-- The set may be moved by an isotopy. -/
private theorem HasSystemOff.of_isotopy (Ψ : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) (∅ : Set X))
    (h : HasSystemOff γ (Ψ.map 1 '' S)) : HasSystemOff γ S := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real X
  obtain ⟨γ', h1, h2, h3⟩ := h
  obtain ⟨Φ, hΦ⟩ := exists_ambientIsotopy_symm Ψ
  obtain ⟨h4, h5, h6⟩ := isSystem_of_isotopy (δ' := fun l => Φ.map 1 ∘ γ' l)
    ⟨h1.isSmoothEmbedding, h1.disjoint, fun _ => disjoint_empty _, h1.isPreconnected_compl⟩ Φ
    (fun l => isSmoothEmbedding_diffeomorph_comp _ (h1.isSmoothEmbedding l)) fun l => range_comp _ _
  refine ⟨_, ⟨h4.isSmoothEmbedding, h4.disjoint, fun l => ?_, h4.isPreconnected_compl⟩,
    fun l => (h5 l).trans h2, fun l => (h3 l).trans h6⟩
  refine disjoint_left.2 ?_
  rintro _ ⟨u, rfl⟩ hu
  refine disjoint_left.1 (h1.disjoint_avoid l) (mem_range_self u) ⟨_, hu, ?_⟩
  rw [comp_apply, hΦ]
  exact (Ψ.map 1).toEquiv.apply_symm_apply _

/-- A point off the set may be missed too. -/
private theorem HasSystemOff.insert [CompactSpace X] (hS : IsClosed S) {w : X} (hw : w ∉ S)
    (h : HasSystemOff γ S) : HasSystemOff γ (insert w S) := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real X
  have : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact ℂ X
  have : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace ℂ X
  obtain ⟨γ', h1, h2, h3⟩ := h
  obtain ⟨C⟩ := nonempty_capping h1.isSmoothEmbedding h1.disjoint
  obtain ⟨w', ⟨q, hq⟩, hw'⟩ := C.dense_compl_circles.inter_open_nonempty _
    (hS.isOpen_compl.pathComponentIn w) ⟨w, mem_pathComponentIn_self hw⟩
  obtain ⟨L, A, q', -, -, hLS, hqA, -, -⟩ := exists_pushAlong hS q hq
  have hAw : A.map 1 w = w' := by simpa using (hqA 1).symm
  have hAS : A.map 1 '' S = S := (image_congr fun z hz => A.map_eq_self 1 z fun h =>
    disjoint_left.1 hLS h hz).trans (image_id' S)
  refine .of_isotopy (A.restrict (empty_subset _)) ⟨γ', ⟨h1.isSmoothEmbedding, h1.disjoint,
    fun l => ?_, h1.isPreconnected_compl⟩, h2, h3⟩
  change Disjoint _ (A.map 1 '' _)
  rw [image_insert_eq, hAw, hAS, ← union_singleton, disjoint_union_right, disjoint_singleton_right]
  exact ⟨h1.disjoint_avoid l, fun h => hw' (mem_iUnion.2 ⟨l, h⟩)⟩

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- The crossings with a transverse circle that is killed are removed by surgeries. -/
private theorem hasSystemOff_of_transverse [CompactSpace X] [ConnectedSpace X]
    (d : X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F) (o : Canon.ManifoldOrientation (𝓡 2) F) (N : ℕ)
    {δ : Fin 1 → Circle → X} (C : Capping γ) (z : SimpleClosedCurve (𝓡 2) F)
    (hγ : MOV.IsSystem ∅ γ) (hδ : MOV.IsSystem ∅ δ) (hz : z.range = d '' range (δ 0))
    (hk : IsKilledBy (fun i => range (γ i)) (range (δ 0))) (ht : ∀ l, (C.core d l).IsTransverse z)
    (hN : ∑ l, ((C.core d l).range ∩ z.range).ncard = N) : HasSystemOff γ (range (δ 0)) := by
  classical
  have := HeegaardFloer.SmoothEmbedding.isManifold_real X
  have : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact ℂ X
  induction N using Nat.strong_induction_on generalizing γ δ z with
  | _ N ih =>
  by_cases hmeet : ∃ t l, z t ∈ (C.core d l).range
  · have hcurve : (range fun t => d.symm (z t)) = range (δ 0) := by
      rw [range_comp' (d.symm : F → X) z.toFun, show range z.toFun = d '' range (δ 0) from hz,
        image_image]
      simp
    have := preconnectedSpace_capped' hγ C
    obtain ⟨i, s, c, D, w, f, hf, ρ, hc, hcw, hcd, hD, hDr, hin, hout, hfz, -, hpar, hwt, hwn, -⟩ :=
      C.exists_surgery_step_connected d o (fun j : Empty => j.elim) z (fun j => j.elim)
        (hcurve ▸ hk) ht (fun _ j => j.elim) hmeet
    obtain ⟨c', hc', hc'r⟩ := exists_circle_of_curve d (hf.parallel ρ)
    obtain ⟨Ψ, hΨ⟩ := exists_isotopy_parallel d o hf (hfz.symm ▸ hz)
      (fun l hl => absurd (Subsingleton.elim l 0) hl) hc'r
    obtain ⟨hδ₁, hδ₁δ, -⟩ := isSystem_of_isotopy hδ Ψ (fun l => by
      obtain rfl := Subsingleton.elim l 0
      rwa [update_self]) hΨ
    obtain ⟨hγ₁, hkill⟩ := exists_exchange_closed hγ C hc hcd hD hDr hin hout
    obtain ⟨v, hv, hvD⟩ := exists_notMem_disc C hD
    obtain ⟨hkv, hkv'⟩ := hkill v hv hvD
    have hkc := isKilledBy_of_compl_singleton (S := range c) (fun ⟨u, hu⟩ =>
      hvD (image_mono sphere_subset_closedBall (hDr ▸ ⟨u, congrArg C.incl hu⟩))) hkv
    have hback := isKilledBy_of_compl_singleton (fun h => hv (mem_iUnion.2 ⟨i, h⟩)) hkv'
    have hγ₁γ : ∀ l, IsKilledBy (fun l => range (update γ i c l)) (range (γ l)) := fun l => by
      rcases eq_or_ne l i with rfl | hl
      · exact hback
      · have h := isKilledBy_self (fun l => range (update γ i c l)) l
        rwa [update_of_ne hl] at h
    have hγγ₁ : ∀ l, IsKilledBy (fun l => range (γ l)) (range (update γ i c l)) := fun l => by
      rcases eq_or_ne l i with rfl | hl
      · rwa [update_self]
      · rw [update_of_ne hl]
        exact isKilledBy_self (fun l => range (γ l)) l
    obtain ⟨C₁⟩ := nonempty_capping hγ₁.isSmoothEmbedding hγ₁.disjoint
    have hcore : ∀ l, (C₁.core d l).range = if l = i then w.range else (C.core d l).range :=
      fun l => by
        rw [Capping.core, C₁.range_parallel_zero]
        split_ifs with hl
        · rw [hl, update_self, hcw]
        · rw [update_of_ne hl, Capping.core, C.range_parallel_zero]
    have ht₁ : ∀ l, (C₁.core d l).IsTransverse (hf.parallel ρ) ∧
        ((C₁.core d l).range ∩ (hf.parallel ρ).range).ncard ≤
          ((C.core d l).range ∩ z.range).ncard := fun l => by
      rcases eq_or_ne l i with rfl | hl
      · rw [hcore, if_pos rfl]
        exact ⟨hwt.of_range_eq (by rw [hcore, if_pos rfl]) rfl, hwn.le⟩
      · rw [hcore, if_neg hl]
        exact ⟨(hpar l).1.of_range_eq (by rw [hcore, if_neg hl]) rfl, (hpar l).2.le⟩
    obtain ⟨γ', h1, h2, h3⟩ := ih _ (by
      rw [← hN]
      refine Finset.sum_lt_sum (fun l _ => (ht₁ l).2) ⟨i, Finset.mem_univ _, ?_⟩
      simpa only [hcore, if_true] using hwn) C₁ (hf.parallel ρ) hγ₁ hδ₁
        (by rw [update_self, hc'r]) ((hδ₁δ 0).trans fun j => by
          obtain rfl := Subsingleton.elim j 0
          exact hk.trans hγ₁γ) (fun l => (ht₁ l).1) rfl
    exact .of_isotopy Ψ ⟨γ', hΨ 0 ▸ h1, fun l => (h2 l).trans hγγ₁, fun l => (hγ₁γ l).trans h3⟩
  · push Not at hmeet
    refine ⟨γ, ⟨hγ.isSmoothEmbedding, hγ.disjoint, fun l => disjoint_left.2 fun x hx hx' => ?_,
      hγ.isPreconnected_compl⟩, isKilledBy_self _, isKilledBy_self _⟩
    obtain ⟨t, hxt⟩ := hz.symm.subset (mem_image_of_mem d hx')
    exact hmeet t l ((C.range_parallel_zero d l).symm.subset ⟨x, hx, hxt.symm⟩)

/-- **Off a circle that is killed** some system kills the given one and is killed by it. -/
private theorem hasSystemOff_of_isKilledBy [CompactSpace X] [ConnectedSpace X]
    {δ : Fin 1 → Circle → X} (hγ : MOV.IsSystem ∅ γ) (hδ : MOV.IsSystem ∅ δ)
    (hk : IsKilledBy (fun i => range (γ i)) (range (δ 0))) : HasSystemOff γ (range (δ 0)) := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real X
  have : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact ℂ X
  obtain ⟨F, _, _, _, _, o, ⟨d⟩⟩ := exists_planeModel X
  obtain ⟨C⟩ := nonempty_capping hγ.isSmoothEmbedding hγ.disjoint
  obtain ⟨δ', Ψ, hs, he, ht⟩ := exists_isotopy_transverse d o C hδ
  obtain ⟨hδ', hkd, -⟩ := isSystem_of_isotopy hδ Ψ hs he
  obtain ⟨z, hz⟩ := exists_curve d (hs 0)
  refine .of_isotopy Ψ (he 0 ▸ hasSystemOff_of_transverse d o _ C z hγ hδ' hz
    ((hkd 0).trans fun j => ?_) (fun l => ht l 0 z hz) rfl)
  obtain rfl := Subsingleton.elim j 0
  exact hk

end Surface

variable {F : BasedSurface} {V : Body F} {n : ℕ} {a : Fin n → SimpleClosedCurve (𝓡 2) F}

/-- A circle bounds in a handlebody if it is killed by circles that bound. -/
theorem Body.Bounds.of_isKilledBy (hV : V.Normal) (ha : ∀ i, V.Bounds (a i))
    {b : SimpleClosedCurve (𝓡 2) F} (h : IsKilledBy (fun i => (a i).range) b.range) :
    V.Bounds b := by
  obtain ⟨φ, hφ, hρ⟩ := F.exists_holonomy_eq (QuotientGroup.mk' V)
  have hker : (hφ.holonomy F.point).ker = V := hρ ▸ QuotientGroup.ker_mk' V
  refine hker ▸ bounds_ker_holonomy hφ (h _ φ hφ fun i => ?_)
  obtain ⟨c⟩ := (a i).nonempty_cutAndCap
  obtain ⟨u, hu⟩ := exists_potential_band hφ (hker.symm ▸ ha i) c.isAnnularBand_band c.band_core
  refine ⟨u, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact (hu _ ⟨(t, 0), c.band_core t⟩).filter_mono nhdsWithin_le_nhds

/-- **Systems off a circle.** A handlebody of a system in which a circle bounds has a system off the
circle. -/
theorem Body.IsOfSystem.exists_disjoint (h : V.IsOfSystem a) (K : Cut F) (hK : V.Bounds K.curve) :
    ∃ a' : Fin n → SimpleClosedCurve (𝓡 2) F,
      V.IsOfSystem a' ∧ ∀ i, Disjoint (a' i).range K.curve.range := by
  obtain ⟨S, _, _, _, _, _, ⟨Φ⟩⟩ := F.exists_complexStructure
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  choose γ hγs hγ using fun i => exists_circle_of_curve Φ (a i)
  obtain ⟨c, hcs, hc⟩ := exists_circle_of_curve Φ K.curve
  have hpre : ∀ {g : Circle → S} {b : SimpleClosedCurve (𝓡 2) F}, Φ '' range g = b.range →
      Φ.toHomeomorph ⁻¹' b.range = range g := fun {g b} e =>
    e ▸ preimage_image_eq (range g) Φ.injective
  have hsys := h.isSystem Φ.symm hγs fun i => by
    rw [← hγ i, image_image]
    simp
  have hk : IsKilledBy (fun i => range (γ i)) (range c) := by
    simpa only [hpre (hγ _), hpre hc] using (h.isKilledBy hK).preimage Φ.toHomeomorph
  have hwc : Φ.symm F.point ∉ range c := fun hw => K.notMem (hc ▸ ⟨_, hw, Φ.apply_symm_apply _⟩)
  obtain ⟨γ', h1, h2, h3⟩ := (hasSystemOff_of_isKilledBy (δ := fun _ => c)
    ⟨hsys.isSmoothEmbedding, hsys.disjoint, fun _ => disjoint_empty _, hsys.isPreconnected_compl⟩
    ⟨fun _ => hcs, fun i j hij => absurd (Subsingleton.elim i j) hij, fun _ => disjoint_empty _, by
      rw [iUnion_const, ← hpre hc, ← preimage_compl]
      exact Φ.toHomeomorph.isPreconnected_preimage.2 K.isConnected.isPreconnected⟩ hk).insert
        (isCompact_range hcs.isEmbedding.continuous).isClosed hwc
  choose a' ha' using fun i => exists_curve Φ (h1.isSmoothEmbedding i)
  have hpre' : ∀ {g : Circle → S} {b : SimpleClosedCurve (𝓡 2) F}, b.range = Φ '' range g →
      Φ.symm.toHomeomorph ⁻¹' range g = b.range := fun {g b} e =>
    (Φ.toHomeomorph.image_eq_preimage_symm (range g)).symm.trans e.symm
  have hmem : ∀ {i x}, x ∈ (a' i).range → Φ.symm x ∈ range (γ' i) := fun {i x} hx =>
    (hpre' (ha' i)).symm.subset hx
  have hw : ∀ i, F.point ∉ (a' i).range := fun i hi =>
    disjoint_left.1 (h1.disjoint_avoid i) (hmem hi) (.inl rfl)
  obtain ⟨-, -, -, hV, hb, hmin⟩ := h
  refine ⟨a', ⟨fun i j hij => disjoint_left.2 fun x hx hx' =>
    disjoint_left.1 (h1.disjoint hij) (hmem hx) (hmem hx'), hw, ⟨⟨F.point, fun h => ?_⟩, ?_⟩, hV,
      fun i => .of_isKilledBy hV hb ?_, fun V' hV' hb' => hmin V' hV' fun i =>
        .of_isKilledBy hV' hb' ?_⟩, fun i => disjoint_left.2 fun x hx hx' =>
          disjoint_left.1 (h1.disjoint_avoid i) (hmem hx) (.inr ((hpre hc).subset ?_))⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact hw i hi
  · simp only [ha', ← image_iUnion]
    exact (image_compl_eq (f := Φ) Φ.bijective) ▸
      h1.isPreconnected_compl.image _ Φ.continuous.continuousOn
  · simpa only [hpre' (hγ _).symm, hpre' (ha' _)] using (h2 i).preimage Φ.symm.toHomeomorph
  · simpa only [hpre' (hγ _).symm, hpre' (ha' _)] using (h3 i).preimage Φ.symm.toHomeomorph
  · exact mem_preimage.2 ((Φ.apply_symm_apply x).symm ▸ hx')

end FurtherProofs.FloerNaturality

end
