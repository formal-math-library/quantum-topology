/-
Two open books that differ by a twist have diagrams on one surface.
-/
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.GenericStructureNear
import Canon.Lemmas.FurtherProofs.ContactClass.TwistCircles.NearSpheres
import Canon.Lemmas.FurtherProofs.ContactClass.TwistCircles.Proofs.HeightDiagram
import Canon.Lemmas.FurtherProofs.ContactClass.TwistCircles.Proofs.NearHeights
import Canon.Lemmas.FurtherProofs.ContactClass.TwistCircles.Proofs.PageContactPair
import Canon.Lemmas.FurtherProofs.ContactClass.TwistCircles.Proofs.PageSurfaceExists
import Canon.Lemmas.FurtherProofs.ContactClass.TwistCircles.Proofs.Surface

/-!
# The surface of a twist exists

Let a positive twist be removed from an open book, and let the strips of an arc basis cross the
annulus of the twist once.  Then the two books have contact diagrams on one Riemann surface, with
the same lower circles.  The upper circles of the first are at one height of disjoint bands; those
of the second climb slowly near this height, in the same bands but for one.  The basepoint is any
point of the page off the strips.

## Main results

* `FurtherProofs.ContactClass.exists_isTwistSurface`
-/

open Set Function Filter Topology FarFloer.Contact HeegaardFloer FloerAnalysis
open FloerAnalysis.Surgery (graphCircle)
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

variable {M N : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n} {L' : Knot.Link (𝓡 3) N n}
  {o : Manifold.Orientation (𝓡 3) M} {T : Knot.Tube L} {ρ : M → ℂ} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
  {o' : Manifold.Orientation (𝓡 3) N} {T' : Knot.Tube L'} {ρ' : N → ℂ}
  {H' : ℝ → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N} {A : ℂ → M} {ι : M → N}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {α' : (x : N) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- **The surface of a twist exists.** -/
theorem exists_isTwistSurface (h : IsTurnedBook o T ρ H) (hA : IsTwistAnnulus o L ρ A)
    (h' : IsTurnedBook o' T' ρ' H') (hU : IsUntwisted o T ρ H o' T' ρ' H' A ι)
    (hα : Manifold3.IsSupportingOpenBook o α L ρ)
    (hα' : Manifold3.IsSupportingOpenBook o' α' L' ρ') {d g : ℕ} {F : Fin d → ℝ × ℝ → M} {δ : ℝ}
    {P : ℂ → M} {c : Fin d × Bool → ℝ → ℂ} (hF : IsStripSystem ρ T δ F)
    (hP : IsPageCut L.carrier ρ P c fun i σ => F i ((σ + 1) / 2, 0)) (hd : d + 1 = 2 * g + n)
    (hg : Surface.IsOfType ↥(L.carrier ∪ {q | ρ q = -1}) g n 0) {i₀ : Fin d} {s₁ s₂ e : ℝ}
    {r : ℝ → ℝ} (hs : IsAnnulusStrip A F i₀ s₁ s₂ e r) {w : M}
    (hw : w ∈ ({q | ρ q = -1} \ ⋃ i, range (L i)) \ ⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-1 / 2) (1 / 2))) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S)
      (_ : Nonempty S) (a : Fin d → Circle → S) (G : Fin d → ℝ × ℝ → S) (B : ℝ × ℝ → S)
      (Q : Set S) (κ : ℝ) (z : S) (θ : S → M),
      IsTwistSurface a G B Q i₀ κ z ∧ θ z = w ∧
      (∀ i p, ι (θ (update G i₀ B i p)) = turnBand (ι ∘ F i) (H' (-π)) p) ∧
      IsContactPair o α θ {q | q ∈ ⋃ i, range (L i) ∨ (ρ q).im ≤ 0}
        {q | q ∈ ⋃ i, range (L i) ∨ 0 ≤ (ρ q).im} a (fun i => graphCircle (G i) fun _ => κ) z
        (fun i => G i (crossAngle κ 0 0, κ)) ∧
      ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ k ∈ Ioo (-ε₀) ε₀,
        IsContactPair o' α' (ι ∘ θ) {q | q ∈ ⋃ i, range (L' i) ∨ (ρ' q).im ≤ 0}
          {q | q ∈ ⋃ i, range (L' i) ∨ 0 ≤ (ρ' q).im} a
          (fun i => graphCircle (update G i₀ B i) (slowHeight κ ε k)) z
          (fun i => G i (crossAngle κ ε k, slowHeight κ ε k (crossAngle κ ε k))) := by
  by_contra hgoal
  obtain ⟨hn, -, -⟩ := id hα
  obtain ⟨X, _, _, _, _, _, _, oX, C, hX, hC⟩ := h.exists_isPageSurface hn hd hg
  obtain ⟨C', hC', hCC⟩ := hC.exists_untwisted h hA hU
  have hF' := hU.isStripSystem h hA hF
  have hP' := hU.isPageCut h hA hP
  have hK₁ : IsHalfTurn ρ T (H π) :=
    isHalfTurn_of_isPageTurn h.isPageTurn h.turn_tube (by simp [Circle.coe_exp])
  have hK₂ : IsHalfTurn ρ T (H (-π)) :=
    isHalfTurn_of_isPageTurn h.isPageTurn h.turn_tube (by simp [Circle.coe_exp])
  have hK₃ : IsHalfTurn ρ' T' (H' (-π)) :=
    isHalfTurn_of_isPageTurn h'.isPageTurn h'.turn_tube (by simp [Circle.coe_exp])
  -- the bands on some Riemann surface, and a height
  obtain ⟨S₀, _, _, _, _, _, _, _, -, Φ₀, -, -, -, -⟩ :=
    Diag.exists_generic_complexStructure hX oX (P := ∅) finite_empty
  obtain ⟨E₁, hE₁⟩ := hC.exists_isPageBands Φ₀ hF hK₁
  obtain ⟨E₂, hE₂⟩ := hC.exists_isPageBands Φ₀ hF hK₂
  obtain ⟨E₃, hE₃⟩ := hC'.exists_isPageBands Φ₀ hF' hK₃
  have hE₁' : IsPageBands C' Φ₀ (fun i => ι ∘ F i) (H' π) E₁ :=
    ⟨hE₁.isBand, fun i p => by rw [hCC, hE₁.apply_eq, hU.turnBand_lower h h' hA hF]⟩
  set l : Fin d → Circle → S₀ := fun i => graphCircle (E₁ i) fun t => -Real.cos t / 2 with hld
  have hl : ∀ i, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (l i) := fun i => contMDiff_lower (hE₁.isBand i)
  obtain ⟨κ, hκ, ht, ht'⟩ := exists_transverse_height hl hE₂.isBand hE₃.isBand
  -- the basepoint
  obtain ⟨x, rfl⟩ : ∃ x, Diag.level C x = w := hC.range_level.ge (Or.inr (Or.inr hw.1.1))
  have hw' : Diag.level C' x ∈ ({q | ρ' q = -1} \ ⋃ i, range (L' i)) \
      ⋃ i, (ι ∘ F i) '' (Icc 0 1 ×ˢ Icc (-1 / 2) (1 / 2)) := by
    rw [hCC]
    refine ⟨⟨(hU.angle_apply _).trans hw.1.1, fun hc => hw.1.2 (hU.mem_carrier_iff.1 hc)⟩,
      fun hc => hw.2 ?_⟩
    obtain ⟨i, q, hq, he⟩ := mem_iUnion.1 hc
    exact mem_iUnion.2 ⟨i, q, hq, hU.bijective.1 he⟩
  have hne : ∀ {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      (L : Knot.Link (𝓡 3) M n), L.carrier.Nonempty := fun L =>
    ⟨L ⟨0, hn⟩ 0, mem_iUnion.2 ⟨_, mem_range_self _⟩⟩
  -- smooth diagrams
  have hη : ∀ ε k, ContDiff ℝ ∞ fun x : ℝ => κ + ε * (k - x) := fun ε k =>
    contDiff_const.add (contDiff_const.mul (contDiff_const.sub contDiff_id))
  have hN : ∀ {ε k}, IsSlowHeight κ ε k →
      CurveFamily.Crosses l (fun i => graphCircle (E₃ i) (slowHeight κ ε k)) → _ :=
    fun {ε k} hs hc => isSmoothDiagram_of_heights (hne L') h' hC' hX hF' hP' hE₁' hE₃ (hη ε k)
      (fun x hx => hs.abs_height_lt hx) hc (w := Φ₀.symm x) (by rwa [Φ₀.apply_symm_apply])
  -- a complex structure that is generic near the crossings at this height
  have hκ1 : |κ| < 1 / 4 := abs_lt.2 ⟨lt_of_le_of_lt (by norm_num) hκ.1, hκ.2⟩
  have hs₀ : IsSlowHeight κ 0 0 := ⟨le_rfl, add_lt_of_lt_of_nonpos hκ1 (by norm_num), by simp⟩
  have hslow₀ : slowHeight κ 0 0 = fun _ => κ := funext fun t => by simp [slowHeight]
  have hcross : ∀ {E : Fin d → ℝ × ℝ → S₀}, (∀ i, Isotopy.IsBand (E i)) →
      IsTransverseTo l E (fun _ => κ) →
      CurveFamily.Crosses l (fun i => graphCircle (E i) (slowHeight κ 0 0)) := fun hE ht => by
    rw [hslow₀]
    exact ht.crosses hl hE contDiff_const (fun _ => rfl) fun _ => hκ1.trans (by norm_num)
  have hM₀ := isSmoothDiagram_of_heights (hne L) h hC hX hF hP hE₁ hE₂ (hη 0 0)
    (fun x hx => hs₀.abs_height_lt hx) (hcross hE₂.isBand ht) (w := Φ₀.symm x)
    (by rwa [Φ₀.apply_symm_apply])
  have hN₀ := hN hs₀ (hcross hE₃.isBand ht')
  obtain ⟨P₀, hfin, hP₀⟩ : ∃ P₀ : Set X, P₀.Finite ∧ ∀ i j,
      range (Φ₀ ∘ l i) ∩ range (Φ₀ ∘ graphCircle (E₂ j) (slowHeight κ 0 0)) ⊆ P₀ ∧
      range (Φ₀ ∘ l i) ∩ range (Φ₀ ∘ graphCircle (E₃ j) (slowHeight κ 0 0)) ⊆ P₀ :=
    ⟨_, finite_iUnion fun i => finite_iUnion fun j =>
      (hM₀.1.finite_inter i j).union (hN₀.1.finite_inter i j), fun i j =>
        ⟨fun y hy => mem_iUnion₂.2 ⟨i, j, Or.inl hy⟩, fun y hy => mem_iUnion₂.2 ⟨i, j, Or.inr hy⟩⟩⟩
  obtain ⟨S, _, _, _, _, _, _, _, oS, Φ, hoS, -, hΦ, W, hWo, hWP, hW⟩ :=
    Diag.exists_generic_complexStructure_near hX oX hfin
  obtain ⟨G₁, hG₁⟩ := hC.exists_isPageBands Φ hF hK₁
  obtain ⟨G₂, hG₂⟩ := hC.exists_isPageBands Φ hF hK₂
  obtain ⟨G₃, hG₃⟩ := hC'.exists_isPageBands Φ hF' hK₃
  have hG₁' : IsPageBands C' Φ (fun i => ι ∘ F i) (H' π) G₁ :=
    ⟨hG₁.isBand, fun i p => by rw [hCC, hG₁.apply_eq, hU.turnBand_lower h h' hA hF]⟩
  have hlev := hC.isEmbedding_level.injective
  have hlev' := hC'.isEmbedding_level.injective
  have h1 : ∀ i g, Φ ∘ graphCircle (G₁ i) g = Φ₀ ∘ graphCircle (E₁ i) g := fun i g =>
    funext fun s => hlev ((hG₁.apply_eq i _).trans (hE₁.apply_eq i _).symm)
  have h2 : ∀ i g, Φ ∘ graphCircle (G₂ i) g = Φ₀ ∘ graphCircle (E₂ i) g := fun i g =>
    funext fun s => hlev ((hG₂.apply_eq i _).trans (hE₂.apply_eq i _).symm)
  have h3 : ∀ i g, Φ ∘ graphCircle (G₃ i) g = Φ₀ ∘ graphCircle (E₃ i) g := fun i g =>
    funext fun s => hlev' ((hG₃.apply_eq i _).trans (hE₃.apply_eq i _).symm)
  set a : Fin d → Circle → S := fun i => graphCircle (G₁ i) fun t => -Real.cos t / 2 with had
  have hal : ∀ i, Φ ∘ a i = Φ₀ ∘ l i := fun i => h1 i _
  have hac : ∀ i, IsClosed (range (a i)) := fun i =>
    (isCompact_range (contMDiff_lower (hG₁.isBand i)).continuous).isClosed
  have hadj : Pairwise (Disjoint on fun i => range (a i)) := fun i j hij => by
    have h4 : Disjoint (range (Φ₀ ∘ l i)) (range (Φ₀ ∘ l j)) := hM₀.1.lower_disjoint hij
    rw [← hal, ← hal, range_comp, range_comp] at h4
    exact h4.of_image
  obtain ⟨U, hUo, hPU, hsph⟩ := exists_isOpen_sphere_eq hadj hac (P := Φ ⁻¹' P₀)
    (W := fun c => Φ ⁻¹' W (Φ c)) (fun c => (hWo _).preimage Φ.continuous) (fun c hc => hWP _ hc)
    fun c hc hcP a ha => hW (Φ ∘ c) (Φ.injective.comp hc) hcP a ha
  -- the surface
  have hz : Diag.level C (Φ (Φ.symm x)) ∈ ({q | ρ q = -1} \ ⋃ i, range (L i)) \
      ⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-1 / 2) (1 / 2)) := by rwa [Φ.apply_symm_apply]
  have hz' : Diag.level C' (Φ (Φ.symm x)) ∈ ({q | ρ' q = -1} \ ⋃ i, range (L' i)) \
      ⋃ i, (ι ∘ F i) '' (Icc 0 1 ×ˢ Icc (-1 / 2) (1 / 2)) := by rwa [Φ.apply_symm_apply]
  have hTS := isTwistSurface h h' hA hU hC hCC hoS hΦ hF hs hG₁ hG₂ hG₃ hκ hM₀.2 hz
  have hupd : ∀ i, update G₂ i₀ (G₃ i₀) i = G₃ i := fun i => by
    rcases eq_or_ne i i₀ with rfl | hi
    · rw [update_self]
    · rw [update_of_ne hi, IsPageBands.eq_of_ne h h' hA hU hC hCC hF hs hG₂ hG₃ hi]
  -- the first book
  have hpair : IsContactPair o α (fun s => Diag.level C (Φ s))
      {q | q ∈ ⋃ i, range (L i) ∨ (ρ q).im ≤ 0} {q | q ∈ ⋃ i, range (L i) ∨ 0 ≤ (ρ q).im} a
      (fun i => graphCircle (G₂ i) (slowHeight κ 0 0)) (Φ.symm x)
      (fun i => G₂ i (crossAngle κ 0 0, slowHeight κ 0 0 (crossAngle κ 0 0))) := by
    refine hs₀.isContactPair_of_isPageBands h hα hoS hΦ hF hG₁ hG₂ ?_ (hsph _ fun i j y hy => ?_) hz
    · simp only [h1, h2, Φ.apply_symm_apply]
      rw [← Φ₀.apply_symm_apply x]
      exact hM₀
    · refine hPU ((hP₀ i j).1 ?_)
      rw [← hal, ← h2, range_comp, range_comp]
      exact ⟨mem_image_of_mem _ hy.1, mem_image_of_mem _ hy.2⟩
  rw [hslow₀] at hpair
  -- the second book
  have hU₀ : IsOpen {y | Φ.symm (Φ₀ y) ∈ U} :=
    hUo.preimage (Φ.symm.continuous.comp Φ₀.continuous)
  obtain ⟨ε₀, hε₀, hslow⟩ := exists_forall_slowHeight hl hE₃.isBand hκ1 ht' hU₀
    fun i j σ θ he => hPU (by
      show Φ (Φ.symm (Φ₀ (l i (Circle.exp σ)))) ∈ P₀
      rw [Φ.apply_symm_apply]
      refine (hP₀ i j).2 ⟨⟨_, rfl⟩, Circle.exp θ, ?_⟩
      rw [hslow₀, he]
      exact congrArg Φ₀ (Manifold.circleDescent_exp
        ((hE₃.isBand j).periodic_graph fun _ => rfl) θ))
  refine hgoal ⟨S, _, _, _, ‹_›, a, G₂, G₃ i₀, _, κ, Φ.symm x, fun s => Diag.level C (Φ s), hTS,
    congrArg _ (Φ.apply_symm_apply x), fun i p => ?_, hpair, ε₀, hε₀, fun ε hε k hk => ?_⟩
  · rw [hupd, ← hCC]
    exact hG₃.apply_eq i p
  obtain ⟨hs', hc, hmem⟩ := hslow ε hε k hk
  have hpair' : IsContactPair o' α' (fun s => Diag.level C' (Φ s))
      {q | q ∈ ⋃ i, range (L' i) ∨ (ρ' q).im ≤ 0} {q | q ∈ ⋃ i, range (L' i) ∨ 0 ≤ (ρ' q).im} a
      (fun i => graphCircle (G₃ i) (slowHeight κ ε k)) (Φ.symm x)
      (fun i => G₃ i (crossAngle κ ε k, slowHeight κ ε k (crossAngle κ ε k))) := by
    refine hs'.isContactPair_of_isPageBands h' hα' hoS hΦ hF' hG₁' hG₃ ?_
      (hsph _ fun i j y hy => ?_) hz'
    · simp only [h1, h3, Φ.apply_symm_apply]
      rw [← Φ₀.apply_symm_apply x]
      exact hN hs' hc
    · obtain ⟨⟨s, rfl⟩, t, ht⟩ := hy
      have h4 : Φ (a i s) = Φ₀ (l i s) := congrFun (hal i) s
      have h5 : Φ.symm (Φ₀ (l i s)) ∈ U := hmem i j ⟨⟨s, rfl⟩, t, Φ₀.injective
        ((congrFun (h3 j _) t).symm.trans ((congrArg Φ ht).trans h4))⟩
      rwa [← h4, Φ.symm_apply_apply] at h5
  have hpt : ∀ i, G₃ i (crossAngle κ ε k, slowHeight κ ε k (crossAngle κ ε k)) =
      G₂ i (crossAngle κ ε k, slowHeight κ ε k (crossAngle κ ε k)) := fun i => by
    rcases eq_or_ne i i₀ with rfl | hi
    · exact hTS.twisted_apply _ (Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _)
        (Real.arccos_le_pi _))
    · rw [IsPageBands.eq_of_ne h h' hA hU hC hCC hF hs hG₂ hG₃ hi]
  simp only [hupd, ← hpt]
  rwa [show (ι ∘ fun s => Diag.level C (Φ s)) = fun s => Diag.level C' (Φ s) from
    funext fun s => (hCC _).symm]

end FurtherProofs.ContactClass
