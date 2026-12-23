/-
Open books with strips, dual loops and their classes under an isotopy that fixes the basepoint.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.StageEdges
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.DualLoops
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.MovedDiagram
import Canon.Lemmas.FurtherProofs.ContactClass.StripBook
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.CarriedClasses
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.Proofs.MovedPage
import Canon.Lemmas.Surface.DiscType

/-!
# Moved strips

A diffeomorphism carries an open book with strips and dual loops to another one.  An isotopy that
fixes the basepoint carries the diagrams of the book along, with the same distinguished generators,
and so the classes on them.

## Main results

* `FurtherProofs.ContactClass.IsStripBook.mapDiffeo`: the image of an open book with strips.
* `ContactClass.IsDualLoops.mapDiffeo`: the images of dual loops.
* `FurtherProofs.ContactClass.exists_isBookGenerator_push`: the diagrams are carried along.
* `FurtherProofs.ContactClass.exists_carriesClasses_mapDiffeo`: so are the classes.
-/

open Set Function Filter Topology ContactClass FarFloer.Contact FloerAnalysis HeegaardFloer
open StatementNotions
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

open IsContactDiagram (IsPageTurn)

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {n d : ℕ} {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L}
  {ρ : M → ℂ} {δ c : ℝ} {F : Fin d → ℝ × ℝ → M} {w : M}

/-- The images of strips under a diffeomorphism. -/
theorem _root_.FarFloer.Contact.IsStripSystem.mapDiffeo {κ : Type*} {F : κ → ℝ × ℝ → M}
    (h : IsStripSystem ρ T δ F) (Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) :
    IsStripSystem (ρ ∘ Φ.symm) (T.mapDiffeo Φ) δ fun i => Φ ∘ F i := by
  have hs : ∀ i, ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (F i) p := fun i p hp =>
    (h.contMDiffOn i).contMDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp)
  exact
    { pos := h.pos
      le_quarter := h.le_quarter
      continuousOn := fun i => Φ.continuous.comp_continuousOn (h.continuousOn i)
      injOn := fun i => Φ.injective.comp_injOn (h.injOn i)
      disjoint := fun i j hij => by
        show Disjoint (Φ ∘ F i '' _) (Φ ∘ F j '' _)
        rw [image_comp, image_comp]
        exact (disjoint_image_iff Φ.injective).2 (h.disjoint hij)
      mem_page := fun i p hp => by
        rw [mem_iUnion_range_mapDiffeo, comp_apply, comp_apply, Φ.symm_apply_apply]
        exact h.mem_page i p hp
      contMDiffOn := fun i => Φ.contMDiff.comp_contMDiffOn (h.contMDiffOn i)
      mfderiv_injective := fun i p hp => by
        rw [mfderiv_comp p (Φ.contMDiff.mdifferentiableAt (by simp))
          ((hs i p hp).mdifferentiableAt (by simp))]
        exact ((Φ.isLocalDiffeomorph _).mfderivToContinuousLinearEquiv (by simp)).injective.comp
          (h.mfderiv_injective i p hp)
      exists_end_one := fun i => by
        obtain ⟨j, t, c, k, hc, hk, hk1, he⟩ := h.exists_end_one i
        exact ⟨j, t, c, k, hc, hk, hk1, fun s hs u hu => by
          rw [Knot.Tube.mapDiffeo_apply, ← he s hs u hu, comp_apply]⟩
      exists_end_zero := fun i => by
        obtain ⟨j, t, c, k, hc, hk, hk1, he⟩ := h.exists_end_zero i
        exact ⟨j, t, c, k, hc, hk, hk1, fun s hs u hu => by
          rw [Knot.Tube.mapDiffeo_apply, ← he s hs u hu, comp_apply]⟩ }

/-- The image of an open book with strips. -/
theorem IsStripBook.mapDiffeo (h : IsStripBook o T ρ δ F) (Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M)
    (hΦ : o.Preserves o Φ) :
    IsStripBook o (T.mapDiffeo Φ) (ρ ∘ Φ.symm) δ fun i => Φ ∘ F i := by
  have hmem := mem_iUnion_range_mapDiffeo (L := L) Φ
  have hpage : Φ '' ((⋃ i, range (L i)) ∪ {q | ρ q = -1}) =
      (⋃ i, range (L.mapDiffeo Φ i)) ∪ {q | (ρ ∘ Φ.symm) q = -1} := by
    refine (Φ.toEquiv.image_eq_preimage_symm _).trans ?_
    exact Set.ext fun q => or_congr (hmem q).symm Iff.rfl
  obtain ⟨Q, a, hQ⟩ := h.exists_isPageCut
  obtain ⟨g, hg, hS⟩ := h.exists_isOfType
  exact
    { pos := h.pos
      isOpenBook := isOpenBook_mapDiffeo h.isOpenBook Φ hΦ
      preservesOrientation := h.preservesOrientation.mapDiffeo hΦ
      apply_tube := fun i t w hw => by
        rw [Knot.Tube.mapDiffeo_apply, comp_apply, Φ.symm_apply_apply]
        exact h.apply_tube i t w hw
      isStripSystem := h.isStripSystem.mapDiffeo Φ
      exists_isPageCut := ⟨Φ ∘ Q, a,
        { continuousOn := Φ.continuous.comp_continuousOn hQ.continuousOn
          image_eq := by rw [image_comp, hQ.image_eq, hpage]
          continuousOn_side := hQ.continuousOn_side
          injOn_side := hQ.injOn_side
          norm_side := hQ.norm_side
          disjoint_side := hQ.disjoint_side
          apply_side := fun i b s hs => congrArg Φ (hQ.apply_side i b s hs)
          eq_or_of_apply_eq := fun hx hy he => hQ.eq_or_of_apply_eq hx hy (Φ.injective he)
          mem_iff := fun hx => by
            rw [hmem, comp_apply, Φ.symm_apply_apply]
            exact hQ.mem_iff hx }⟩
      exists_isOfType := ⟨g, hg, hS.of_homeomorph
        ((Φ.toHomeomorph.image _).trans (Homeomorph.setCongr hpage))⟩ }

/-- The images of dual loops. -/
theorem _root_.ContactClass.IsDualLoops.mapDiffeo {κ : Type*} {F : κ → ℝ × ℝ → M} {g : κ → ℝ → M}
    (h : IsDualLoops ρ L F w g) (Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) :
    IsDualLoops (ρ ∘ Φ.symm) (L.mapDiffeo Φ) (fun i => Φ ∘ F i) (Φ w) fun i => Φ ∘ g i := by
  have hmem := mem_iUnion_range_mapDiffeo (L := L) Φ
  obtain ⟨χ, a, hχ, hχi, hχπ, ha, ha1, hga⟩ := h.exists_star
  have hi (x : M) : Injective (mfderiv (𝓡 3) (𝓡 3) Φ x) :=
    ((Φ.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).injective
  have him (S : Set M) : Φ '' S = Φ.symm ⁻¹' S := Φ.toEquiv.image_eq_preimage_symm S
  have hloops : ⋃ i, Φ ∘ g i '' Icc 0 1 = Φ.symm ⁻¹' ⋃ i, g i '' Icc 0 1 := by
    simp only [image_comp]
    rw [← image_iUnion, him]
  exact
    { contMDiff := fun i => Φ.contMDiff.comp (h.contMDiff i)
      mfderiv_ne_zero := fun i u h0 => h.mfderiv_ne_zero i u <| hi _ <|
        (mfderiv_comp_apply u (Φ.contMDiff.mdifferentiableAt (by simp))
          ((h.contMDiff i).mdifferentiableAt (by simp)) (1 : ℝ)).symm.trans
            (h0.trans (map_zero _).symm)
      mem_page := fun i u => by
        rw [hmem, comp_apply, comp_apply, Φ.symm_apply_apply]
        exact h.mem_page i u
      apply_zero := fun i => congrArg Φ (h.apply_zero i)
      apply_one := fun i => congrArg Φ (h.apply_one i)
      eq_of_eq := fun i k u hu v hv e => h.eq_of_eq i k u hu v hv (Φ.injective e)
      exists_star := ⟨Φ ∘ χ, a, hχ.mono fun z hz => Φ.contMDiff.contMDiffAt.comp z hz, by
        rw [mfderiv_comp _ (Φ.contMDiff.mdifferentiableAt (by simp))
          (hχ.self_of_nhds.mdifferentiableAt (by simp))]
        exact (hi _).comp hχi, hχπ.mono fun z hz => by
          rwa [comp_apply, comp_apply, Φ.symm_apply_apply], ha, ha1, fun i =>
            (hga i).mono fun u hu => ⟨congrArg Φ hu.1, congrArg Φ hu.2⟩⟩
      eq_of_mem_strip := fun i k u hu p hp e => h.eq_of_mem_strip i k u hu p hp (Φ.injective e)
      exists_crossing := fun i => by
        obtain ⟨c, hc, hu⟩ := h.exists_crossing i
        exact ⟨c, hc, hu.mono fun u hu => congrArg Φ hu⟩
      exists_reaching := fun x hx hxL hxg => by
        rw [hloops] at hxg ⊢
        obtain ⟨C, hC, hxC, ⟨y, hyC, hy⟩, hCg⟩ :=
          h.exists_reaching (Φ.symm x) hx (fun hc => hxL ((hmem x).2 hc)) hxg
        refine ⟨Φ '' C, hC.image _ Φ.continuous.continuousOn, ⟨_, hxC, Φ.apply_symm_apply x⟩,
          ⟨Φ y, mem_image_of_mem Φ hyC, (hmem _).2 (by rwa [Φ.symm_apply_apply])⟩, ?_⟩
        rw [him]
        exact fun z hz => ⟨(hCg hz).1.imp_left (hmem z).2, (hCg hz).2⟩ }

/-- The image of a diagram of an open book. -/
theorem IsBookDiagram.mapDiffeo {K : M → M} {H₁ H₂ : Set M} {a b : Fin d → Circle → M}
    (h : IsBookDiagram ρ T δ K c F H₁ H₂ a b w) (Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) :
    IsBookDiagram (ρ ∘ Φ.symm) (T.mapDiffeo Φ) δ (Φ ∘ K ∘ Φ.symm) c (fun i => Φ ∘ F i) (Φ '' H₁)
      (Φ '' H₂) (fun i => Φ ∘ a i) (fun i => Φ ∘ b i) (Φ w) := by
  have hmem := mem_iUnion_range_mapDiffeo (L := L) Φ
  have him (S : Set M) : Φ '' S = Φ.symm ⁻¹' S := Φ.toEquiv.image_eq_preimage_symm S
  have hlevel (i : Fin d) : levelArc (Φ ∘ F i) c = Φ '' levelArc (F i) c :=
    (image_image Φ _ _).symm
  have hclimb (i : Fin d) : climbingArc (Φ ∘ F i) = Φ '' climbingArc (F i) :=
    (image_image Φ _ _).symm
  obtain ⟨g⟩ := h.nonempty_disc
  exact
    { isStripSystem := h.isStripSystem.mapDiffeo Φ
      nonempty_disc := ⟨(Homeomorph.setCongr (by
        simp only [hlevel]
        rw [← image_iUnion, him]
        refine .trans ?_ (him _).symm
        exact Set.ext fun q => and_congr (and_congr Iff.rfl (not_congr (hmem q))) Iff.rfl)).trans
          ((Φ.toHomeomorph.image _).symm.trans g)⟩
      abs_lt := h.abs_lt
      lowerBody_eq := by
        rw [him, h.lowerBody_eq]
        exact Set.ext fun q => or_congr (hmem q).symm Iff.rfl
      upperBody_eq := by
        rw [him, h.upperBody_eq]
        exact Set.ext fun q => or_congr (hmem q).symm Iff.rfl
      range_lower := fun i => by
        rw [range_comp, h.range_lower, image_union, hclimb]
        simp only [image_image, comp_apply, Φ.symm_apply_apply]
      range_upper := fun i => by
        have h1 : Φ ⁻¹' (Φ '' levelArc (F i) c) = _ := preimage_image_eq _ Φ.injective
        rw [range_comp, h.range_upper, image_union, hlevel, him (K ⁻¹' _), preimage_comp,
          preimage_comp, h1]
      basepoint_mem := by
        obtain ⟨⟨h1, h2⟩, h3⟩ := h.basepoint_mem
        refine ⟨⟨(congrArg ρ (Φ.symm_apply_apply w)).trans h1, fun hc => h2 ?_⟩, fun hc => h3 ?_⟩
        · rw [← Φ.symm_apply_apply w]
          exact (hmem _).1 hc
        · obtain ⟨i, q, hq, he⟩ := mem_iUnion.1 hc
          exact mem_iUnion.2 ⟨i, q, hq, Φ.injective he⟩ }

variable [CompactSpace M] [ConnectedSpace M]

/-- **Moved books.**  An isotopy of the manifold that fixes the basepoint carries a vertex with a
diagram of an open book to one with a diagram of the image of the book, with the same distinguished
generator. -/
theorem exists_isBookGenerator_push {ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (hψ : Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ) (hw : ∀ t, ψ t w = w)
    {s : Manifold.VectorFieldClass (𝓡 3) M} (v : FloerVertex (reversedBased o w) Flavour.hat s)
    {x : v.diagram.Generator} {H : ℝ → M ≃ₜ M} (hH : IsPageTurn L ρ H)
    (hx : IsBookGenerator T ρ δ F H c v.diagram x) :
    ∃ (e : BasedDiffeomorphism (reversedBased o w) (reversedBased o w)) (hs : e.PushesForward s s)
      (H' : ℝ → M ≃ₜ M), e.toDiffeomorph = ψ 1 ∧ e.IsIsotopicToId ∧
        IsPageTurn (L.mapDiffeo (ψ 1)) (ρ ∘ (ψ 1).symm) H' ∧
        IsBookGenerator (T.mapDiffeo (ψ 1)) (ρ ∘ (ψ 1).symm) δ (fun i => ψ 1 ∘ F i) H' c
          (v.push e hs).diagram x := by
  obtain ⟨e, hd, hiso, hs⟩ := exists_basedDiffeomorphism_of_family (X := reversedBased o w) (s := s)
    hψ.1 (fun x => by rw [hψ.2.1]; rfl) hw
  obtain ⟨f, p, hD, hp, hF⟩ := hx
  rw [← hd]
  exact ⟨e, hs, _, rfl, hiso, isPageTurn_mapDiffeo hH e.toDiffeomorph,
    f, p, hD.mapDiffeo e.toDiffeomorph, hp, fun i => congrArg e.toDiffeomorph (hF i)⟩

/-- **Moved books have the same classes**: the isotopy carries the classes on the distinguished
generator along. -/
theorem exists_carriesClasses_mapDiffeo {ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (hψ : Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ) (hw : ∀ t, ψ t w = w)
    {s : Manifold.VectorFieldClass (𝓡 3) M} (v : FloerVertex (reversedBased o w) Flavour.hat s)
    {x : v.diagram.Generator} {H : ℝ → M ≃ₜ M} (hH : IsPageTurn L ρ H)
    (hx : IsBookGenerator T ρ δ F H c v.diagram x) :
    ∃ (v' : FloerVertex (reversedBased o w) Flavour.hat s) (x' : v'.diagram.Generator)
      (H' : ℝ → M ≃ₜ M), IsPageTurn (L.mapDiffeo (ψ 1)) (ρ ∘ (ψ 1).symm) H' ∧
        IsBookGenerator (T.mapDiffeo (ψ 1)) (ρ ∘ (ψ 1).symm) δ (fun i => ψ 1 ∘ F i) H' c
          v'.diagram x' ∧
        CarriesClasses v {x} v' {x'} ∧ CarriesClasses v' {x'} v {x} := by
  obtain ⟨e, hs, H', -, hiso, hH', hx'⟩ := exists_isBookGenerator_push hψ hw v hH hx
  have h1 := fun y => isVertexClassOn_pushEquiv_iff (n := v) hs {x} y
  have h2 : IsStepMap v (v.push e hs) (v.pushEquiv hs).toLinearMap :=
    .diffeomorphism e hiso _ (v.isTautologicalMap_pushEquiv hs)
  exact ⟨v.push e hs, x, H', hH', hx', .of_isStepMap h2 fun y => (h1 y).2,
    .of_isStepMap (.symm _ h2) fun y hy => (h1 _).1 <| by rwa [LinearEquiv.apply_symm_apply]⟩

end FurtherProofs.ContactClass
