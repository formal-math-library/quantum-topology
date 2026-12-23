/-
Complete systems of circles of one handlebody are joined by isotopies and handleslides.
-/
import Canon.Bridge.Proofs.Sutured.Moves.Slides.Descent
import Canon.FloerAnalysis.Naturality.TriangleStep
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.SameSide.Planar
import Canon.Lemmas.FloerAnalysis.MOV.Systems
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.BodyPair
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.SurgeryLifts
import Canon.Surface.Basic.Witnesses.TorusNotSphere

/-!
# Complete systems of one handlebody

The circles of a system kill whatever bounds in its handlebody. As many circles as the genus kill
off a point what they kill in the closed surface. So two complete systems of one handlebody kill
each other off the basepoint, and isotopies and handleslides there lead from one to the other.

## Main results

* `FurtherProofs.FloerNaturality.Body.IsOfSystem.isKilledBy`: what the circles of a system kill;
* `FurtherProofs.FloerNaturality.areEquivalentFamilies_of_isKilledBy`: systems that kill each
  other;
* `FurtherProofs.FloerNaturality.Body.IsCompleteSystem.areEquivalentFamilies`: complete systems of
  one handlebody.
-/

noncomputable section

open Set Function Canon FloerAnalysis TopologicalSpace Sutured.Slides
open scoped Manifold ContDiff Topology

namespace FurtherProofs.FloerNaturality

variable {F : BasedSurface} {V : Body F}

/-- The circles of a system kill every circle that bounds in its body. -/
theorem Body.IsOfSystem.isKilledBy {n : ℕ} {a : Fin n → SimpleClosedCurve (𝓡 2) F}
    (hV : V.IsOfSystem a) {b : SimpleClosedCurve (𝓡 2) F} (hb : V.Bounds b) :
    IsKilledBy (fun i => (a i).range) b.range := by
  intro G _ φ hφ hA
  have hle := hV.2.2.2.2.2 _ (hφ.holonomy F.point).normal_ker fun i => bounds_ker_holonomy hφ (hA i)
  obtain ⟨c⟩ := b.nonempty_cutAndCap
  obtain ⟨q, p, hp, hqp⟩ := hb
  obtain ⟨u, hu⟩ := exists_potential_band hφ ⟨q, p, hp, hle hqp⟩ c.isAnnularBand_band c.band_core
  refine ⟨u, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact (hu _ ⟨(t, 0), c.band_core t⟩).filter_mono nhdsWithin_le_nhds

section Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {U : Opens S} {n : ℕ}
  {w : S}

/-- A circle of an open part of a surface is a circle of the surface. -/
theorem isSmoothEmbedding_val {c : Circle → U} :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (Subtype.val ∘ c) ↔
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have := HeegaardFloer.SmoothEmbedding.isManifold_real U
  rw [Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp),
    Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp),
    (show ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (Subtype.val ∘ c) ↔ ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c from
      forall_congr' fun u => ContMDiffAt.subtypeVal_comp_iff _ _ _)]
  refine and_congr_right fun hc => and_congr ⟨Injective.of_comp, Subtype.val_injective.comp⟩
    (forall_congr' fun u => ?_)
  have h : mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (Subtype.val ∘ c) u = mfderiv (𝓡 1) 𝓘(ℝ, ℂ) c u := by
    rw [mfderiv_comp u ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      (hc.mdifferentiableAt (by simp))]
    erw [Manifold.mfderiv_opens_subtype_val]
    exact ContinuousLinearMap.id_comp _
  exact h ▸ Iff.rfl

/-- A step between complete systems of an open part of a surface is a move off the other points. -/
theorem isCircleMove_val [Nonempty S] (hw : w ∉ U) {γ γ' : Fin n → Circle → U}
    (h : IsSystemStep γ γ') :
    IsCircleMove w (fun i => Subtype.val ∘ γ i) fun i => Subtype.val ∘ γ' i := by
  have hr : ∀ G : Fin n → Circle → U, (range fun i => range fun u => (G i u : S)) =
      image Subtype.val '' range (range ∘ G) := fun G => by
    rw [← range_comp]
    exact congrArg range (funext fun i => range_comp Subtype.val (G i))
  have hd : ∀ {c c' : Circle → U}, Disjoint (range c) (range c') →
      Disjoint (range (Subtype.val ∘ c)) (range (Subtype.val ∘ c')) := fun {c c'} h => by
    rw [range_comp, range_comp]
    exact disjoint_image_of_injective Subtype.val_injective h
  have hw' : ∀ c : Circle → U, Disjoint (range (Subtype.val ∘ c)) {w} := fun c => by
    rw [disjoint_singleton_right]
    rintro ⟨u, rfl⟩
    exact hw (c u).2
  obtain ⟨-, h2, ⟨G, hG, h0, h1, ht⟩ | ⟨σ, i, j, hij, hl, O, P, hO, hsub, hinj, hP, hdiff, -, hdis,
    hbd⟩⟩ := h
  · exact .inl ⟨fun i => Subtype.val ∘ G i, fun i => contMDiff_subtype_val.comp (hG i),
      (hr fun i u => G i (0, u)).trans ((congrArg _ h0).trans (hr γ).symm),
      (hr fun i u => G i (1, u)).trans ((congrArg _ h1).trans (hr γ').symm),
      fun t hmem => ⟨fun i => ⟨isSmoothEmbedding_val.2 ((ht t hmem).1 i).1, hw' _⟩,
        fun i j hij => hd ((ht t hmem).2 hij)⟩⟩
  · refine .inr ⟨fun i => Subtype.val ∘ γ' i, ⟨σ, i, j, hij, fun l hlj => ?_, O, Subtype.val ∘ P,
      hO, hsub, Subtype.val_injective.comp_injOn hinj, contMDiff_subtype_val.comp_contMDiffOn hP,
      fun ζ hζ => ?_, ?_, fun l hli hlj => ?_, ?_⟩, fun i q => γ' i q.2, fun i =>
        contMDiff_subtype_val.comp ((h2.isSmoothEmbedding i).contMDiff.comp contMDiff_snd), rfl,
      rfl, fun t _ => ⟨fun i => ⟨isSmoothEmbedding_val.2 (h2.isSmoothEmbedding i), hw' _⟩,
        fun i j hij => hd (h2.disjoint hij)⟩⟩
    · simp only [range_comp, hl l hlj]
    · rw [mfderiv_comp ζ ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
        ((hP.contMDiffAt (hO.mem_nhds hζ)).mdifferentiableAt (by simp))]
      erw [Manifold.mfderiv_opens_subtype_val]
      exact hdiff ζ hζ
    · rw [image_comp, disjoint_singleton_right]
      rintro ⟨x, -, rfl⟩
      exact hw x.2
    · simp only [image_comp, range_comp]
      exact disjoint_image_of_injective Subtype.val_injective (hdis l hli hlj)
    · simp only [image_comp, range_comp]
      simpa only [image_insert_eq, image_singleton] using
        congrArg (fun A : Set (Set U) => image Subtype.val '' A) hbd

/-- A system off a point is complete in the surface without the point. -/
theorem exists_isCompleteSystem {γ : Fin n → Circle → S} (hγ : MOV.IsSystem {w} γ)
    (hU : (U : Set S) = {w}ᶜ) :
    ∃ δ : Fin n → Circle → U, IsCompleteSystem δ ∧ ∀ i, Subtype.val ∘ δ i = γ i := by
  have hγU : ∀ i u, γ i u ∈ U := fun i u => hU.symm.subset fun h =>
    disjoint_left.1 (hγ.disjoint_avoid i) (mem_range_self u) h
  refine ⟨fun i u => ⟨γ i u, hγU i u⟩, ⟨fun i => isSmoothEmbedding_val.1 (hγ.isSmoothEmbedding i),
    fun i j hij => ?_, fun p hp hK => ?_⟩, fun _ => rfl⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    exact disjoint_left.1 (hγ.disjoint hij) ⟨u, rfl⟩ ⟨v, congrArg Subtype.val hv⟩
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  set T : Set U := (⋃ i, range fun u => (⟨γ i u, hγU i u⟩ : U))ᶜ
  set O : Set S := (⋃ i, range (γ i))ᶜ
  have hO : IsOpen O := (isClosed_iUnion_of_finite fun i =>
    (isCompact_range (hγ.isSmoothEmbedding i).isEmbedding.continuous).isClosed).isOpen_compl
  have hwO : w ∈ O := fun h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (hγ.disjoint_avoid i) hi rfl
  have hT : Subtype.val '' T = O \ {w} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨fun h => hy ?_, hU.subset y.2⟩
      obtain ⟨i, u, hu⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨i, u, Subtype.ext hu⟩
    · rintro ⟨hx, hxw⟩
      refine ⟨⟨x, hU.symm.subset hxw⟩, fun h => hx ?_, rfl⟩
      obtain ⟨i, u, hu⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨i, u, congrArg Subtype.val hu⟩
  have hTc : IsPreconnected T := Topology.IsInducing.subtypeVal.isPreconnected_image.1 (hT ▸
    Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ)) (by
      rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) hO hγ.isPreconnected_compl
      (fun _ _ => BoundarylessManifold.isInteriorPoint) (finite_singleton w))
  have hcl := closure_minimal ((hT.symm.subset.trans (image_mono
    (hTc.subset_connectedComponentIn hp Subset.rfl))).trans (image_mono subset_closure))
    (hK.image continuous_subtype_val).isClosed
  obtain ⟨x, -, hx⟩ := hcl ((Isotopy.dense_compl_of_finite 𝓘(ℝ, ℂ)
    (finite_singleton w)).open_subset_closure_inter hO hwO)
  exact hU.subset x.2 hx

/-- **Complete systems that kill each other are equivalent off every point.** -/
theorem areEquivalentFamilies_of_isKilledBy [Nonempty S] {γ δ : Fin n → Circle → S}
    (hS : Surface.IsOfType S n 0 0) (hγ : MOV.IsSystem {w} γ) (hδ : MOV.IsSystem {w} δ)
    (hk : ∀ j, IsKilledBy (fun i => range (γ i)) (range (δ j)))
    (hk' : ∀ i, IsKilledBy (fun j => range (δ j)) (range (γ i))) :
    AreEquivalentFamilies w γ δ := by
  have := hS.compactSpace
  have : SecondCountableTopology S := ChartedSpace.secondCountable_of_sigmaCompact ℂ S
  let U : Opens S := ⟨{w}ᶜ, isOpen_compl_singleton⟩
  obtain ⟨γ', hγ', hγe⟩ := exists_isCompleteSystem (U := U) hγ rfl
  obtain ⟨δ', hδ', hδe⟩ := exists_isCompleteSystem (U := U) hδ rfl
  obtain rfl : (fun i => Subtype.val ∘ γ' i) = γ := funext hγe
  obtain rfl : (fun i => Subtype.val ∘ δ' i) = δ := funext hδe
  have key : ∀ {a b : Fin n → Circle → U}, MOV.IsSystem {w} (fun i => Subtype.val ∘ a i) →
      (∀ j, IsKilledBy (fun i => range (Subtype.val ∘ a i)) (range (Subtype.val ∘ b j))) →
      ∀ j, IsKilledBy (fun i => range (a i)) (range (b j)) := fun {a b} ha h j => by
    have hw : w ∉ ⋃ i, range (Subtype.val ∘ a i) := fun h => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (ha.disjoint_avoid i) hi rfl
    have h := FloerTheory.BorderedSides.isKilledBy_compl_singleton hS.nonempty_homeomorph_standard
      ha.isSmoothEmbedding ha.disjoint ⟨⟨w, hw⟩, ha.isPreconnected_compl⟩ hw (h j)
    have hpre : ∀ c : Circle → U, (Subtype.val ⁻¹' range (Subtype.val ∘ c) : Set ({w}ᶜ : Set S)) =
        range c := fun c => by
      rw [range_comp]
      exact preimage_image_eq _ Subtype.val_injective
    simpa only [hpre] using h
  obtain ⟨σ, hσ⟩ := systemsJoined_of_killed hγ' hδ' (key hγ hk) (key hδ hk')
  refine Relation.ReflTransGen.tail (Relation.ReflTransGen.lift
    (fun (a : Fin n → Circle → U) i => Subtype.val ∘ a i) (fun _ _ h => isCircleMove_val
      (fun h : w ∈ U => h rfl) h) _ _ hσ) (.inl ?_)
  exact MOV.isSmoothCircleIsotopy_symm (hδ.isSmoothCircleIsotopy
    (σ.surjective.range_comp fun i => range (Subtype.val ∘ δ' i)))

omit [RiemannSurface S] in
/-- A system of circles of a based surface, read on a Riemann surface, is a system off the image of
the basepoint. -/
theorem Body.IsOfSystem.isSystem {a : Fin n → SimpleClosedCurve (𝓡 2) F} (hV : V.IsOfSystem a)
    (d : F ≃ₘ^∞⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ S) {γ : Fin n → Circle → S}
    (hγ : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ i))
    (hγa : ∀ i, range (γ i) = d '' (a i).range) : MOV.IsSystem {d F.point} γ := by
  obtain ⟨hd, hw, hc, -⟩ := hV
  refine ⟨hγ, fun i j hij => ?_, fun i => ?_, ?_⟩
  · show Disjoint (range (γ i)) (range (γ j))
    rw [hγa, hγa]
    exact disjoint_image_of_injective d.injective (hd hij)
  · rw [hγa, disjoint_singleton_right]
    exact fun ⟨x, hx, h⟩ => hw i (d.injective h ▸ hx)
  · simp only [hγa]
    rw [← image_iUnion, show (d '' ⋃ i, (a i).range)ᶜ = d '' (⋃ i, (a i).range)ᶜ from
      (image_compl_eq d.bijective).symm]
    exact hc.isPreconnected.image _ d.continuous.continuousOn

/-- **Two complete systems of one handlebody are equivalent**, read on a Riemann surface. -/
theorem Body.IsCompleteSystem.areEquivalentFamilies [Nonempty S]
    {a b : Fin n → SimpleClosedCurve (𝓡 2) F} (ha : V.IsCompleteSystem a)
    (hb : V.IsCompleteSystem b) (d : F ≃ₘ^∞⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ S) {γ δ : Fin n → Circle → S}
    (hγ : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ i))
    (hδ : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (δ i))
    (hγa : ∀ i, range (γ i) = d '' (a i).range) (hδb : ∀ i, range (δ i) = d '' (b i).range) :
    AreEquivalentFamilies (d F.point) γ δ := by
  have hk : ∀ {a b : Fin n → SimpleClosedCurve (𝓡 2) F}, V.IsCompleteSystem a →
      V.IsCompleteSystem b → ∀ j, IsKilledBy (fun i => d '' (a i).range) (d '' (b j).range) :=
    fun {a b} ha hb j G _ φ hφ hA => Killed.map_homeomorph d.toHomeomorph
      (ha.isOfSystem.isKilledBy (hb.isOfSystem.2.2.2.2.1 j) G _
        (isLocalCocycle_comap hφ d.continuous) fun i => Killed.comap d.continuous (hA i))
  refine areEquivalentFamilies_of_isKilledBy (ha.isOfType.of_homeomorph d.toHomeomorph)
    (ha.isOfSystem.isSystem d hγ hγa) (hb.isOfSystem.isSystem d hδ hδb) ?_ ?_
  · simpa only [hγa, hδb] using hk ha hb
  · simpa only [hγa, hδb] using hk hb ha

end Surface

end FurtherProofs.FloerNaturality

end
