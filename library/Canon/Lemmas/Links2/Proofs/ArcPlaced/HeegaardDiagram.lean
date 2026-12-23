import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SideDiagrams

/-!
# Placed diagrams are diagrams of the manifold

A pointed diagram placed at a side of a closed oriented three-manifold has circles which bound
discs in the two closed sides up to homotopy only.  With any family of points of which each piece
of the surface off the lower, and each piece off the upper circles, holds one, it is an official
pointed Heegaard diagram with a complex structure on the splitting into the two closed sides.
-/

open Set Function Module Topology FloerAnalysis FloerAnalysis.MOV
open scoped Manifold ContDiff

namespace Published2.Links.ArcPlaced

variable {M : Canon.ClosedOrientedManifold 3} {D : PointedDiagram} {K U : Set M.carrier}
  {e : D.Surface → M.carrier}

/-- **Placed diagrams are diagrams of the manifold.**  A diagram placed at a side `U` of a closed
oriented three-manifold is a pointed Heegaard diagram with a complex structure, the closure of `U`
being the lower and the complement of `U` the upper handlebody.  As basepoints serve any points off
the circles of which each piece of the surface off the circles of one kind holds exactly one. -/
theorem isComplexHeegaardDiagram_of_isPlaced (hpl : IsPlaced D K U e) (hU : IsSide U) {n : ℕ}
    (hd : D.genus + n - 1 = D.d) {v : Fin n → D.Surface} (hv : Injective v)
    (hoff : ∀ m, v m ∉ (⋃ i, range (D.lower i)) ∪ ⋃ i, range (D.upper i))
    (hlo : ∀ p ∉ ⋃ i, range (D.lower i),
      ∃! m, v m ∈ connectedComponentIn (⋃ i, range (D.lower i))ᶜ p)
    (hup : ∀ p ∉ ⋃ i, range (D.upper i),
      ∃! m, v m ∈ connectedComponentIn (⋃ i, range (D.upper i))ᶜ p) :
    HeegaardFloer.IsComplexHeegaardDiagram (Manifold.Orientation.ofOther M.orientation) D.genus n
      (closure U) Uᶜ (fun i => e ∘ D.lower (Fin.cast hd i)) (fun i => e ∘ D.upper (Fin.cast hd i))
      (e ∘ v) e := by
  obtain ⟨N, hN⟩ := hU
  obtain ⟨hsm, hmid⟩ := Bridge.Stable.isSmoothHeegaardSplitting_of_isFlowMovable hN
  obtain ⟨d, C₁, hC₁, hinj₁, hlow, hclosed, hlev⟩ := hpl.exists_sideCollar hN
  have hgen : N.genus = D.genus := by
    have hn := N.middle.isSurfaceOfType.of_homeomorph d.toHomeomorph.symm
    obtain ⟨x⟩ : Nonempty D.Surface := inferInstance
    obtain ⟨a⟩ := D.isOfType.nonempty_addEquiv_abelianization_of_closed x
    obtain ⟨b⟩ := hn.firstHomology x
    have := (a.symm.trans b).toIntLinearEquiv.finrank_eq
    simp only [Module.finrank_fin_fun] at this
    change (N.flow.zeros 1).card = D.genus
    omega
  have hH : Manifold3.IsHeegaardSplitting D.genus (closure U) Uᶜ :=
    hgen ▸ Bridge.isHeegaardSplitting_of_smooth hsm
  have hr : range e = closure U ∩ Uᶜ := hpl.range_eq.trans hmid.symm
  have hei := hpl.isEmbedding.injective
  have : ConnectedSpace N.middle.surface.carrier := N.middle.connectedSpace
  have : ConnectedSpace D.Surface := d.toHomeomorph.symm.surjective.connectedSpace
    d.toHomeomorph.symm.continuous
  -- the complex structure, by the collar
  obtain ⟨oS, hoS⟩ := Diag.exists_complexPositive_orientation D.Surface
  have hC : IsLocalDiffeomorph ((𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) (𝓡 3) ∞ (C₁ ∘ Prod.map d id) :=
    (d.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)).isLocalDiffeomorph_comp_diffeomorph_iff.2 hC₁
  have hupper : ∀ p t, C₁ (p, t) ∈ Uᶜ ↔ 0 ≤ t := fun p t => (not_congr (hlow p t)).trans not_lt
  have hcs : HeegaardFloer.IsSurfaceComplexStructure
      (Manifold.Orientation.ofOther M.orientation) D.genus (closure U) Uᶜ e := by
    rw [show e = fun p => (C₁ ∘ Prod.map d id) (p, 0) from funext fun p => (hlev p).symm]
    refine Diag.isSurfaceComplexStructure_of_collar _ hoS
      (oR := Diag.lineOrientation) (fun _ => rfl) hC (hinj₁.comp (d.injective.prodMap injective_id))
      (hpl.preserves_collar hoS hC hlev fun p t => hlow _ t) hH (fun p t => hclosed _ t)
      (fun p t => hupper _ t) ?_
    rw [← hr]
    rintro _ ⟨x, rfl⟩
    exact ⟨x, hlev x⟩
  have hsmooth : ∀ {γ : Circle → D.Surface}, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ →
      Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (e ∘ γ) := fun {γ} hγ => by
    obtain ⟨h1, h2, h3⟩ := (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).1 hγ
    refine (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
      ⟨hpl.contMDiff.comp h1, hei.comp h2, fun u => ?_⟩
    rw [mfderiv_comp u (hpl.contMDiff.mdifferentiable (by simp) _)
      (h1.mdifferentiable (by simp) _)]
    exact (hpl.injective_mfderiv (γ u)).comp (h3 u)
  have hl := fun i => hsmooth (D.lower_isSmoothEmbedding (Fin.cast hd i))
  have hu := fun i => hsmooth (D.upper_isSmoothEmbedding (Fin.cast hd i))
  -- the circles and pieces on the surface and in the manifold
  have hsub : ∀ γ : Circle → D.Surface, range (e ∘ γ) ⊆ closure U ∩ Uᶜ := fun γ =>
    hr ▸ range_comp_subset_range γ e
  have hset : ∀ c : Fin D.d → Circle → D.Surface,
      Manifold3.circleSet (fun i => e ∘ c (Fin.cast hd i)) = e '' ⋃ i, range (c i) := fun c => by
    rw [image_iUnion]
    simp only [← range_comp]
    exact (finCongr hd).surjective.iUnion_comp fun i => range (e ∘ c i)
  have hdiff : ∀ s : Set D.Surface, (closure U ∩ Uᶜ) \ e '' s = e '' sᶜ := fun s => by
    rw [← hr, image_compl_eq_range_sdiff_image hei]
  have hdis : ∀ {c : Fin D.d → Circle → D.Surface},
      (Pairwise fun i j => Disjoint (range (c i)) (range (c j))) →
      Pairwise fun i j =>
        Disjoint (range (e ∘ c (Fin.cast hd i))) (range (e ∘ c (Fin.cast hd j))) :=
    fun hc i j hij => by
      simpa only [range_comp, finCongr_apply] using disjoint_image_of_injective hei
        (hc ((finCongr hd).injective.ne hij))
  have hcomp : ∀ c : Fin D.d → Circle → D.Surface,
      (∀ p ∉ ⋃ i, range (c i), ∃! m, v m ∈ connectedComponentIn (⋃ i, range (c i))ᶜ p) →
      ∀ y ∈ (closure U ∩ Uᶜ) \ Manifold3.circleSet (fun i => e ∘ c (Fin.cast hd i)),
        ∃! m, (e ∘ v) m ∈ connectedComponentIn ((closure U ∩ Uᶜ) \
          Manifold3.circleSet fun i => e ∘ c (Fin.cast hd i)) y := by
    intro c hc y hy
    rw [hset, hdiff] at hy ⊢
    obtain ⟨p, hp, rfl⟩ := hy
    rw [← BordismB.image_connectedComponentIn_of_isEmbedding (Φ := e) hpl.isEmbedding rfl p]
    simpa only [comp_apply, hei.mem_set_image] using hc p hp
  refine ⟨?_, hcs, hl, hu, fun i j s t hst => ?_⟩
  · refine
    { isHeegaardSplitting := hH
      lower_isEmbedding := fun i => (hl i).isEmbedding
      upper_isEmbedding := fun i => (hu i).isEmbedding
      lower_subset := fun _ => hsub _
      upper_subset := fun _ => hsub _
      lower_disjoint := hdis D.lower_disjoint
      upper_disjoint := hdis D.upper_disjoint
      lower_bounds := fun i => ?_
      upper_bounds := fun i => ?_
      transverse := fun y hy => ?_
      basepoint_pos := ?_
      basepoint_injective := hei.comp hv
      basepoint_mem := fun m => ?_
      lower_component := hcomp _ hlo
      upper_component := hcomp _ hup }
    · obtain ⟨F, hF, hFe⟩ := hpl.lower_null (Fin.cast hd i)
      exact Bridge.exists_attachingDisc hH (hl i).isEmbedding (hsub _) F.continuous
        (hF.trans sdiff_subset) hFe
    · obtain ⟨F, hF, hFe⟩ := hpl.upper_null (Fin.cast hd i)
      exact Bridge.exists_attachingDisc hH.symm (hu i).isEmbedding (inter_comm _ _ ▸ hsub _)
        F.continuous (hF.trans sdiff_subset) hFe
    · rw [hset, hset, ← image_inter hei] at hy
      obtain ⟨p, hp, rfl⟩ := hy
      obtain ⟨c, hc⟩ := exists_isCrossingChart_of_crosses D.isCurveFamily_lower
        D.isCurveFamily_upper D.crosses hp
      rw [hset, hset, ← hr, ← image_univ]
      exact ⟨_, hc.imageChart hpl.isEmbedding⟩
    · obtain ⟨p, hp⟩ := (dense_compl_iUnion_range D.isCurveFamily_lower).nonempty
      exact (hlo p hp).choose.pos
    · rw [hset, hset, ← image_union, hdiff]
      exact mem_image_of_mem e (hoff m)
  · have heq : D.lower (Fin.cast hd i) s = D.upper (Fin.cast hd j) t := hei hst
    set a := d ∘ D.lower (Fin.cast hd i)
    set b := d ∘ D.upper (Fin.cast hd j)
    have ha : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ a :=
      Surgery.isSmoothEmbedding_symm_comp d (D.lower_isSmoothEmbedding _)
    have hb : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ b :=
      Surgery.isSmoothEmbedding_symm_comp d (D.upper_isSmoothEmbedding _)
    have hback : ∀ γ : Circle → D.Surface, d.symm ∘ d ∘ γ = γ := fun γ =>
      funext fun u => d.symm_apply_apply _
    obtain ⟨c, hc, hp, hc0, hA, hB⟩ := Surgery.exists_axesChart_of_velocity d ha hb
      (congrArg d heq) (by rw [hback, hback]; exact D.crosses _ _ _ _ heq)
    obtain ⟨ε, hε⟩ := Diag.exists_isHeegaardCrossing_of_chart
      (Manifold.Orientation.ofOther M.orientation) hC₁ hinj₁ hH hclosed hupper
      ha.isEmbedding hb.isEmbedding (congrArg d heq).symm hc hp hc0 hA hB
    refine ⟨ε, ?_⟩
    rwa [show (fun u => C₁ (a u, 0)) = e ∘ D.lower (Fin.cast hd i) from funext fun u => hlev _,
      show (fun u => C₁ (b u, 0)) = e ∘ D.upper (Fin.cast hd j) from funext fun u => hlev _] at hε

end Published2.Links.ArcPlaced
