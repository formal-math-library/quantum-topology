import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Isotopy.Proofs.Guard

/-!
# Wound systems

A system on the surface of a stage is isotopic, off a given finite set with the basepoint, to one
that crosses finitely many given systems and winds against each of them, on points of a given
neighbourhood of the basepoint that they miss, more often than a bound of the pairing of a class
as a function of the coefficients on it asks (Ozsváth and Szabó, *Holomorphic disks and
topological invariants for closed three-manifolds*, Lemmas 5.4 and 5.6).  The system may play
either part in the pairs, so the statement names no sides.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.exists_wound_system`: the wound system.
-/

open Set Function Topology Canon HeegaardFloer

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory

open FurtherProofs.DInvariant

open _root_.FloerAnalysis _root_.FloerAnalysis.MOV _root_.FloerAnalysis.Isotopy
  FurtherProofs.DInvariant.FloerAnalysis.Isotopy _root_.FloerAnalysis.SpinAdmissible

open HeegaardFloer.CurveFamily

variable {M : Canon.ClosedOrientedManifold 3} {A : Stage M}

/-- **Wound systems.** -/
theorem exists_wound_system [ConnectedSpace M.carrier] (hside : IsSide A.side)
    (o : _root_.Manifold.Orientation (𝓡 3) M.carrier)
    (s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier) {avoid : Set A.diagram.Surface}
    (hfin : avoid.Finite) (hwa : range A.diagram.w ⊆ avoid)
    {γ : Fin A.diagram.d → Circle → A.diagram.Surface} (hγ : IsSystem avoid γ)
    {κ : Type*} [Finite κ] {α : κ → Fin A.diagram.d → Circle → A.diagram.Surface}
    (hα : ∀ k, IsSystem (range A.diagram.w) (α k)) {U : Set A.diagram.Surface} (hU : IsOpen U)
    (hwU : range A.diagram.w ⊆ U) (hαU : ∀ k, Disjoint U (Manifold3.circleSet (α k))) :
    ∃ (γ' : Fin A.diagram.d → Circle → A.diagram.Surface) (Q : Set A.diagram.Surface)
      (G : CutFamily A.diagram.Surface (Fin A.diagram.d)) (h : (Fin A.diagram.d → ℤ) →+ ℝ)
      (C N : ℕ),
      IsSystem avoid γ' ∧ IsSmoothCircleIsotopy avoid γ γ' ∧ Q.Finite ∧ Q ⊆ U ∧
      Disjoint Q (Manifold3.circleSet γ') ∧ G.union = Manifold3.circleSet γ' ∧
      IsPairingFunction o (closure A.side) A.sideᶜ A.map G s h ∧
      (∀ v, |h v| ≤ C * ∑ i, |(v i : ℝ)|) ∧ C * A.diagram.d < N ∧
      ∀ k, Crosses γ' (α k) ∧ ∀ F : CutFamily A.diagram.Surface (Fin A.diagram.d),
        F.union = Manifold3.circleSet (α k) → IsWindingWitness G F (range A.diagram.w) Q N := by
  classical
  have hlc : LocallyConnectedSpace A.diagram.Surface :=
    ChartedSpace.locallyConnectedSpace ℂ A.diagram.Surface
  have hlp : LocallyPathConnectedSpace A.diagram.Surface :=
    ChartedSpace.locallyPathConnectedSpace ℂ A.diagram.Surface
  set m₀ : Fin A.diagram.k := Fin.cast A.k_eq_one.symm 0
  have hw₀ := range_w A m₀
  obtain ⟨G, hG⟩ := exists_cutFamily_of_circles hγ.isSmoothEmbedding hγ.disjoint
  have hGu : G.union = ⋃ i, range (γ i) := by simp only [CutFamily.union, hG]
  obtain ⟨h, hh⟩ := exists_isPairingFunction hside G o s
  obtain ⟨C, hC⟩ := exists_nat_forall_abs_le h
  obtain ⟨Φ, Q, hQf, -, hQG, hQU, hwit⟩ := exists_windingFingers_isWindingWitness
    (I := 𝓘(ℝ, ℂ)) (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two) G hfin
    (disjoint_left.2 fun x hx h' => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hGu ▸ h')
      exact disjoint_left.1 (hγ.disjoint_avoid i) hi hx)
    (by rw [hGu]; exact hγ.isPreconnected_compl) (hwa (mem_range_self m₀)) hU
    (hwU (mem_range_self m₀)) (C * A.diagram.d + 1)
  -- the system after the fingers
  set b₁ : Fin A.diagram.d → Circle → A.diagram.Surface := fun i => Φ.map 1 ∘ γ i
  have hΦ : Φ.map 1 '' avoid = avoid :=
    (image_congr fun z hz => Φ.map_eq_self 1 z hz).trans (image_id avoid)
  have hb₁ : IsSystem avoid b₁ := hΦ ▸ hγ.map (Φ.map 1)
  have hiso₁ : IsSmoothCircleIsotopy avoid γ b₁ := by
    refine ⟨fun i p => Φ.map p.1 (γ i p.2), fun i => Φ.contMDiff_map.comp
      (contMDiff_fst.prodMk ((hγ.isSmoothEmbedding i).contMDiff.comp contMDiff_snd)), ?_, rfl,
      fun t _ => ⟨fun i => ⟨(hγ.isSmoothEmbedding i).diffeomorph_comp (Φ.map t), ?_⟩,
        fun i j hij => ?_⟩⟩
    · simp only [Φ.map_zero]
      rfl
    · refine disjoint_left.2 ?_
      rintro _ ⟨u, rfl⟩ hu
      have h := (Φ.map t).injective (Φ.map_eq_self t _ hu).symm
      exact disjoint_left.1 (hγ.disjoint_avoid i) ⟨u, rfl⟩ (h ▸ hu)
    · refine disjoint_left.2 ?_
      rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
      exact disjoint_left.1 (hγ.disjoint hij) ⟨u, rfl⟩ ⟨v, (Φ.map t).injective hv⟩
  have hG₁ : (G.comap (Φ.back 1)).union = Manifold3.circleSet b₁ := by
    simp only [CutFamily.union, Manifold3.circleSet]
    refine iUnion_congr fun i => ?_
    ext x
    show Φ.back 1 x ∈ G.curve i ↔ _
    rw [hG]
    exact ⟨fun ⟨u, hu⟩ => ⟨u, by show Φ.map 1 (γ i u) = x; rw [hu, Φ.map_back_one]⟩,
      fun ⟨u, hu⟩ => ⟨u, by rw [← hu]; exact (Φ.back_one_map _).symm⟩⟩
  have hh₁ : IsPairingFunction o (closure A.side) A.sideᶜ A.map (G.comap (Φ.back 1)) s h :=
    hh.congr fun v => exists_combo_comap_eq (F := G) Φ.continuous_back Φ.back_zero v
  -- the translation
  have hK : IsClosed (avoid ∪ Q) := (hfin.union hQf).isClosed
  have hcK : ∀ i, Disjoint (range (b₁ i)) (avoid ∪ Q) := fun i =>
    disjoint_union_right.2 ⟨hb₁.disjoint_avoid i,
      (hQG.mono_right ((subset_iUnion (fun i => range (b₁ i)) i).trans hG₁.symm.subset)).symm⟩
  obtain ⟨γ', e, hemb, hdis, hγK, hiso₂, htr, he, he0, heK, he1⟩ :=
    exists_transverse_translate hb₁.isSmoothEmbedding hb₁.disjoint hK hcK
      (b := fun p : κ × Fin A.diagram.d => α p.1 p.2)
      fun p => ((hα p.1).isSmoothEmbedding p.2).contMDiff
  have hγ' : IsSystem avoid γ' := ⟨hemb, hdis, fun i => (hγK i).mono_right subset_union_left, by
    rw [show (⋃ i, range (γ' i)) = e 1 '' ⋃ i, range (b₁ i) by simp only [image_iUnion, he1],
      ← image_compl_eq (e 1).bijective]
    exact hb₁.isPreconnected_compl.image _ (e 1).continuous.continuousOn⟩
  have hinv : Continuous fun p : unitInterval × A.diagram.Surface => (e p.1).symm p.2 := by
    let Ψ : unitInterval × A.diagram.Surface ≃ₜ unitInterval × A.diagram.Surface :=
      Continuous.homeoOfEquivCompactToT2 (f := Equiv.prodCongrRight fun t => (e t).toEquiv)
        (continuous_fst.prodMk he)
    exact continuous_snd.comp Ψ.symm.continuous
  have hback : ∀ x, (e 0).symm x = x := fun x =>
    (Homeomorph.symm_apply_eq (e 0)).2 (he0 x).symm
  set G' := (G.comap (Φ.back 1)).comap (e 1).symm
  have hG' : G'.union = Manifold3.circleSet γ' := by
    show (⋃ i, (e 1).symm ⁻¹' (G.comap (Φ.back 1)).curve i) = ⋃ i, range (γ' i)
    rw [← preimage_iUnion, ← CutFamily.union, hG₁, Manifold3.circleSet,
      ← (e 1).image_eq_preimage_symm, image_iUnion]
    simp only [he1]
  have hh' : IsPairingFunction o (closure A.side) A.sideᶜ A.map G' s h :=
    hh₁.congr fun v => exists_combo_comap_eq (e := fun t => (e t).symm) hinv hback v
  refine ⟨γ', Q, G', h, C, _, hγ', isSmoothCircleIsotopy_trans hiso₁
    (isSmoothCircleIsotopy_mono hiso₂ subset_union_left), hQf, hQU,
    disjoint_left.2 fun q hq hm => ?_, hG', hh', hC, Nat.lt_succ_self _, fun k =>
    ⟨fun i j u t hut => htr i (k, j) u t hut, fun F hF => ?_⟩⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    exact disjoint_left.1 (hγK i) hi (Or.inr hq)
  · have hpre : IsPreconnected F.unionᶜ := by
      rw [hF]
      exact (hα k).isPreconnected_compl
    have h0 := hwit F (hF ▸ hαU k) hpre
    rw [← hw₀] at h0
    have h1 : IsWindingWitness ((G.comap (Φ.back 1)).comap (e 0).symm)
        (F.comap (Homeomorph.refl _)) (range A.diagram.w) Q (C * A.diagram.d + 1) := by
      rwa [CutFamily.comap_eq_self _ hback, F.comap_eq_self fun _ => rfl]
    have h2 := h1.move (e := fun t => (e t).symm) (e' := fun _ => Homeomorph.refl _) hinv
      continuous_snd (fun y hy t => ⟨(Homeomorph.symm_apply_eq (e t)).2
        (heK t y (hy.imp (fun hy' => hwa hy') id)).symm, rfl⟩) 0 1
    rwa [F.comap_eq_self fun _ => rfl] at h2

end FurtherProofs.DInvariant.FloerTheory

end
