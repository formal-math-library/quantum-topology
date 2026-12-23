/-
Lemmas only: small translates for which given data of nearly symmetric structures are data.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Translate.Proofs.CarriedTranslate
import Canon.Lemmas.FurtherTheory.FloerNaturality.Translate.Proofs.MovedMarks
import Canon.Lemmas.FloerAnalysis.HS.MultiDataExists

/-!
# Wide translates

A small translate of a family of a multi-diagram makes small regions, each of which needs a marked
point.  Given nearly symmetric structures of the multi-diagram are the complex structure near their
own marked points alone.  A diffeomorphism that fixes all circles widens the translate until all its
regions come near to marked points of the given data.  Then there are data with the further family
for which all structures, paths and families of the given data are nearly symmetric.

## Main results

* `FurtherTheory.FloerNaturality.isOpen_divisors_subset`: the points whose divisors lie in a set.
* `FurtherTheory.FloerNaturality.exists_wideTranslate_marked`,
  `FurtherTheory.FloerNaturality.exists_wideTranslate`: the translates.
-/

open Set Filter Topology Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
open FloerAnalysis.Isotopy (IsBandFamily bandCurve)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FloerNaturality

/-- The points of a closed surface whose divisors lie in an open set of the symmetric product form
an open set. -/
theorem isOpen_divisors_subset {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S] {d : ℕ}
    {V : Set (SymmetricProductSpace S d)} (hV : IsOpen V) :
    IsOpen {p : S | ∀ x : Fin d → S, (∃ k, x k = p) → SymmetricProductSpace.mk x ∈ V} := by
  have h : {p : S | ∀ x : Fin d → S, (∃ k, x k = p) → SymmetricProductSpace.mk x ∈ V} =
      (⋃ k, (fun x : Fin d → S => x k) '' (SymmetricProductSpace.mk ⁻¹' V)ᶜ)ᶜ := by
    ext p
    simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, mem_image, mem_preimage, not_exists,
      not_and, forall_exists_index]
    exact ⟨fun h k x hx hk => hx (h x k hk), fun h x k hk => by_contra fun hx => h k x hx hk⟩
  rw [h]
  exact (isClosed_iUnion_of_finite fun k => ((hV.preimage
    SymmetricProductSpace.mk.continuous).isClosed_compl.isCompact.image
      (continuous_apply k)).isClosed).isOpen_compl

variable {N : ℕ}

/-- **Data in a given open set** with given marked points and a given metric. -/
theorem exists_multiAnalyticData_of_subset (D : MultiDiagram N) {B : Set D.Surface} (hB : B.Finite)
    (hoff : Disjoint B (⋃ i, ⋃ c, range (D.curve i c))) (hw : ∀ m, D.w m ∈ B)
    (hmeet : ∀ p ∉ ⋃ i, ⋃ c, range (D.curve i c),
      ∃ z ∈ B, z ∈ connectedComponentIn (⋃ i, ⋃ c, range (D.curve i c))ᶜ p)
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : D.Surface => TangentSpace 𝓘(ℝ, ℂ) p}
    (hg : ∀ (p : D.Surface) (v w : ℂ),
      g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)
    {V : Set (SymmetricProductSpace D.Surface D.d)} (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {x : Fin D.d → D.Surface | ¬ Injective x} ⊆ V)
    (hdiv : SymmetricProductSpace.mk '' {x : Fin D.d → D.Surface | ∃ k, x k ∈ B} ⊆ V) :
    ∃ Δ : MultiAnalyticData D, Δ.metric = g ∧ Δ.nearDiagonal ⊆ V := by
  have hclosed : ∀ i k, IsClosed (range (D.curve i k)) := fun i k =>
    (isCompact_range ((D.isCurveFamily_curve i).continuous k)).isClosed
  have hBd : ∀ i j, Disjoint B (⋃ k, (range ∘ D.curve i) k ∪ (range ∘ D.curve j) k) := fun i j =>
    hoff.mono_right (iUnion_subset fun k => union_subset
      (subset_iUnion₂_of_subset i k subset_rfl) (subset_iUnion₂_of_subset j k subset_rfl))
  choose U hU hUT using fun i => exists_isNearlySymmetric_disjoint_closure (hclosed i) (hclosed i)
    (D.isCurveFamily_curve i).disjoint (D.isCurveFamily_curve i).disjoint hB (hBd i i) g hg
  choose J hJ using hU
  have hdata := fun i => (hJ i).1.2.2
  have hcl : ∀ i, Disjoint (closure (V ∩ ⋂ i, U i)) (torus (range ∘ D.curve i)) := fun i =>
    (hUT i).mono (closure_mono (inter_subset_right.trans (iInter_subset U i))) subset_union_left
  have hdiag' : SymmetricProductSpace.mk '' {x : Fin D.d → D.Surface | ¬ Injective x} ⊆
      V ∩ ⋂ i, U i := subset_inter hdiag (subset_iInter fun i => (hdata i).2.1)
  exact ⟨⟨B, V ∩ ⋂ i, U i, g, ⟨_, fun i j => ⟨⟨hB, hBd i j,
    hV.inter (isOpen_iInter_of_finite fun i => (hdata i).1), hdiag',
    subset_inter hdiv (subset_iInter fun i => (hdata i).2.2.1), disjoint_union_right.2
      ⟨(hcl i).mono_left subset_closure, (hcl j).mono_left subset_closure⟩, hg⟩,
    ComplexStructurePath.isNearlySymmetricPathFor_smul_I hdiag' g⟩⟩, hmeet, hw, hcl⟩, rfl,
    inter_subset_left⟩

variable (M : MultiDiagram N) (j : Fin N) (Δ : MultiAnalyticData M)

/-- **Wide translates exist**: a translate of the `j`-th family and data with it for which the
structures of the given data are nearly symmetric.  Points off its bands see all old regions. -/
theorem exists_wideTranslate_marked :
    ∃ (G : Fin M.d → ℝ × ℝ → M.Surface) (u : ℝ × ℝ) (h : M.IsFurtherFamily (bandCurve G u))
      (Δ' : MultiAnalyticData (M.addFamily h)) (Q : Set M.Surface), range M.w ⊆ Q ∧
      IsBandFamily Q G ∧ (∀ p ∉ ⋃ i, ⋃ c, range (M.curve i c),
        ∃ z ∈ Q, z ∈ connectedComponentIn (⋃ i, ⋃ c, range (M.curve i c))ᶜ p) ∧
      M.curve j = bandCurve G 0 ∧
      (∀ i ≠ j, IsWaveTranslate (M.addFamily h) G 0 u i.castSucc j.castSucc (Fin.last N)) ∧
      Δ'.metric = Δ.metric ∧ Δ'.nearDiagonal ⊆ Δ.nearDiagonal := by
  obtain ⟨Q, hQ, -, hQoff, hQmeet⟩ := Diag.exists_finite_meets_compl M.exists_preconnected_cover
    finite_empty disjoint_bot_left
  obtain ⟨G, u, hG, hcore, hev⟩ := exists_waveTranslate M j hQ.isClosed fun m =>
    (hQoff.mono_right (subset_iUnion₂_of_subset j m subset_rfl)).symm
  obtain ⟨A, h, hT⟩ := hev.exists
  obtain ⟨J, hJ⟩ := Δ.exists_isNearlySymmetric
  obtain ⟨hVo, hVdiag, hVdiv, -, hg⟩ := (hJ j j).1.2.2
  -- marked points of the thin regions
  obtain ⟨B, hB, -, hBoff, hBmeet⟩ := Diag.exists_finite_meets_compl
    (M.addFamily h).exists_preconnected_cover finite_empty disjoint_bot_left
  set Γ : Set M.Surface := ⋃ i, ⋃ c, range (M.curve i c)
  have hΓ : IsClosed Γ := isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun c =>
    (isCompact_range ((M.isCurveFamily_curve i).continuous c)).isClosed
  have hBΓ : Disjoint B Γ := hBoff.mono_right (iUnion₂_subset fun i c x hx =>
    mem_iUnion₂.2 ⟨i.castSucc, c, by simpa using hx⟩)
  -- they are moved near the given ones
  set O := {p : M.Surface | ∀ x : Fin M.d → M.Surface, (∃ k, x k = p) →
    SymmetricProductSpace.mk x ∈ Δ.nearDiagonal}
  obtain ⟨φ, hpos, hfix, hmap⟩ := exists_diffeomorph_mapsTo hΓ (finite_range M.w) hB.sdiff
    (isOpen_divisors_subset hVo) (hBΓ.mono_left sdiff_subset) disjoint_sdiff_left fun b hb => by
      obtain ⟨z, hz, hzb⟩ := Δ.meetsEveryRegion b (disjoint_left.1 hBΓ hb.1)
      exact ⟨z, hzb, fun x ⟨k, hk⟩ => hVdiv ⟨x, ⟨k, hk ▸ hz⟩, rfl⟩⟩
  have hφ : ∀ i m t, φ (M.curve i m t) = M.curve i m t := fun i m t =>
    hfix _ (Or.inl (mem_iUnion₂.2 ⟨i, m, t, rfl⟩))
  have hw : ∀ m, φ (M.w m) = M.w m := fun m => hfix _ (Or.inr ⟨m, rfl⟩)
  set h' := isFurtherFamily_diffeomorph_comp φ hφ hw h
  have hcircles : ⋃ i, ⋃ c, range ((M.addFamily h').curve i c) =
      φ '' ⋃ i, ⋃ c, range ((M.addFamily h).curve i c) := by
    simp only [image_iUnion, ← range_comp]
    refine iUnion_congr fun i => iUnion_congr fun c => congrArg range ?_
    cases i using Fin.lastCases with
    | last => simp
    | cast i => simp only [Fin.snoc_castSucc]; exact funext fun t => (hφ i c t).symm
  have hoff : Disjoint (range M.w ∪ φ '' B) (⋃ i, ⋃ c, range ((M.addFamily h').curve i c)) := by
    refine disjoint_union_left.2 ⟨disjoint_left.2 (forall_mem_range.2 fun m hm => ?_), ?_⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      exact (M.addFamily h').w_notMem m i hi
    · rw [hcircles]
      exact disjoint_image_of_injective φ.injective hBoff
  have hdiv : SymmetricProductSpace.mk ''
      {x : Fin M.d → M.Surface | ∃ k, x k ∈ range M.w ∪ φ '' B} ⊆ Δ.nearDiagonal := by
    have hmark : ∀ m, ∀ x : Fin M.d → M.Surface, (∃ k, x k = M.w m) →
        SymmetricProductSpace.mk x ∈ Δ.nearDiagonal := fun m x ⟨k, hk⟩ =>
      hVdiv ⟨x, ⟨k, hk ▸ Δ.w_mem m⟩, rfl⟩
    rintro _ ⟨x, ⟨k, ⟨m, hm⟩ | ⟨b, hb, hbk⟩⟩, rfl⟩
    · exact hmark m x ⟨k, hm.symm⟩
    · by_cases hbw : b ∈ range M.w
      · obtain ⟨m, rfl⟩ := hbw
        exact hmark m x ⟨k, by rw [← hbk, hw]⟩
      · exact hmap ⟨hb, hbw⟩ x ⟨k, hbk.symm⟩
  obtain ⟨Δ', hΔ, hΔV⟩ := exists_multiAnalyticData_of_subset (M.addFamily h')
    (B := range M.w ∪ φ '' B) ((finite_range _).union (hB.image _)) hoff (fun m => Or.inl ⟨m, rfl⟩)
    (fun p hp => by
      rw [hcircles] at hp ⊢
      obtain ⟨z, hz, hzp⟩ := exists_mem_component_image φ.toHomeomorph hBmeet p hp
      exact ⟨z, Or.inr hz, hzp⟩) hg hVo hVdiag hdiv
  refine ⟨fun m => φ ∘ G m, A • u, h', Δ', φ '' (Q ∪ range M.w), ?_,
    isBandFamily_diffeomorph_comp φ hG, fun p hp => ?_, ?_, fun i hi =>
    isWaveTranslate_diffeomorph_comp φ hφ hw hpos h (hT i hi), hΔ, hΔV⟩
  · rintro _ ⟨m, rfl⟩
    exact ⟨M.w m, Or.inr ⟨m, rfl⟩, hw m⟩
  · have hΓφ : φ '' Γ = Γ := (image_congr fun x hx => hfix x (Or.inl hx)).trans (image_id' Γ)
    obtain ⟨z, hz, hzp⟩ := exists_mem_component_image φ.toHomeomorph hQmeet p (hΓφ.symm ▸ hp)
    exact ⟨z, image_mono subset_union_left hz, hΓφ ▸ hzp⟩
  · rw [show M.curve j = fun m => φ ∘ M.curve j m from funext₂ fun m t => (hφ j m t).symm, hcore]
    rfl

/-- **Wide translates exist**, with data for which the structures of the given data are nearly
symmetric. -/
theorem exists_wideTranslate :
    ∃ (G : Fin M.d → ℝ × ℝ → M.Surface) (u : ℝ × ℝ) (h : M.IsFurtherFamily (bandCurve G u))
      (Δ' : MultiAnalyticData (M.addFamily h)), IsBandFamily (range M.w) G ∧
      M.curve j = bandCurve G 0 ∧
      (∀ i ≠ j, IsWaveTranslate (M.addFamily h) G 0 u i.castSucc j.castSucc (Fin.last N)) ∧
      Δ'.metric = Δ.metric ∧ Δ'.nearDiagonal ⊆ Δ.nearDiagonal := by
  obtain ⟨G, u, h, Δ', Q, hw, hG, -, hc⟩ := exists_wideTranslate_marked M j Δ
  exact ⟨G, u, h, Δ', ⟨hG.isBand, hG.eq_of_apply_eq, fun i p hp hp' => hG.notMem i p hp (hw hp')⟩,
    hc⟩

end FurtherTheory.FloerNaturality

end
