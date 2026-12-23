/-
An open book with trivial monodromy has a diagram whose circles are graphs in common bands.
-/
import Canon.Lemmas.FloerApplications.Contact.Diagram.Proofs.ArcBasis
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.GenericStructureExists
import Canon.Lemmas.FloerAnalysis.Diag.SphereThroughGenerator
import Canon.Lemmas.FurtherProofs.ContactClass.Diagram.Proofs.Existence
import Canon.Lemmas.FurtherProofs.ContactClass.TwistCircles.Proofs.HeightDiagram
import Canon.Lemmas.FurtherProofs.ContactClass.TwistCircles.Proofs.NearHeights
import Canon.Lemmas.FurtherProofs.ContactClass.TwistCircles.Proofs.PageContactPair
import Canon.Lemmas.FurtherProofs.ContactClass.TwistCircles.Proofs.PageSurfaceExists
import Canon.Lemmas.FurtherProofs.ContactClass.TwistCircles.Proofs.Surface

/-!
# The diagram of an open book without twist

If the full turn of an open book is the identity of a page, the two halves of the book are turned by
the same map.  Then the lower and the upper circles of its diagram lie in the same bands: the lower
ones climb and fall, the upper ones stay at one height.

## Main results

* `FurtherProofs.ContactClass.exists_plainSurface`
-/

open Set Function FarFloer.Contact HeegaardFloer FloerAnalysis
open FloerAnalysis.Isotopy (IsBand IsPositiveAt)
open FloerAnalysis.Surgery (graphCircle)
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n}
  {o : Manifold.Orientation (𝓡 3) M} {T : Knot.Tube L} {ρ : M → ℂ} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- **The diagram of an open book without twist.**  The lower circles climb and fall in disjoint
positive bands, and the upper circles stay in them at one height. -/
theorem exists_plainSurface (h : IsTurnedBook o T ρ H)
    (hα : Manifold3.IsSupportingOpenBook o α L ρ)
    (h0 : ∀ q ∉ L.carrier, ρ q = -1 → H π (H π q) = q) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S)
      (_ : Nonempty S) (d : ℕ) (a : Fin d → Circle → S) (G : Fin d → ℝ × ℝ → S)
      (κ : ℝ) (z : S) (θ : S → M) (H₁ H₂ : Set M),
      κ ∈ Ioo (1 / 8 : ℝ) (1 / 4) ∧ (∀ i, IsBand (G i)) ∧ (∀ i, IsPositiveAt (G i) 0) ∧
      (∀ i j (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → G i p = G j q → i = j) ∧
      (∀ i (p : ℝ × ℝ), |p.2| < 1 → G i p ≠ z) ∧
      (∀ i t, a i (Circle.exp t) = G i (t, -Real.cos t / 2)) ∧
      IsContactPair o α θ H₁ H₂ a (fun i => graphCircle (G i) fun _ => κ) z
        (fun i => G i (crossAngle κ 0 0, κ)) := by
  obtain ⟨hn, -, -⟩ := id hα
  obtain ⟨d, F, δ, P, c, hF, hP, g, hd, hg⟩ := exists_arcBasis hn h.preservesOrientation
    (fun x hx => ⟨h.contMDiffAt_angle x hx, h.norm_angle x hx, h.mfderiv_angle_ne_zero hx⟩)
    h.angle_tube
  obtain ⟨X, _, _, _, _, _, _, oX, C, hX, hC⟩ := h.exists_isPageSurface hn hd hg
  have hK₁ : IsHalfTurn ρ T (H π) :=
    isHalfTurn_of_isPageTurn h.isPageTurn h.turn_tube (by simp [Circle.coe_exp])
  have hK₂ : IsHalfTurn ρ T (H (-π)) :=
    isHalfTurn_of_isPageTurn h.isPageTurn h.turn_tube (by simp [Circle.coe_exp])
  -- the two half turns agree on the page
  have hturn : ∀ i p, turnBand (F i) (H (-π)) p = turnBand (F i) (H π) p := fun i p => by
    rw [turnBand, turnBand]
    split_ifs
    · rfl
    · set q := F i (Real.arccos (Real.cos p.1) / π, stripHeight p.2) with hq
      by_cases hL : q ∈ L.carrier
      · rw [h.turn_of_mem _ hL, h.turn_of_mem _ hL]
      · have h1 := h0 q hL ((hF.mem_closedPage i (mem_box p)).resolve_left hL)
        rw [← h.map_add] at h1
        conv_lhs => rw [← h1, ← h.map_add]
        congr 2
        exact neg_add_cancel_left _ _
  have hbands : ∀ {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {Φ : S → X}
      {G : Fin d → ℝ × ℝ → S}, IsPageBands C Φ F (H (-π)) G → IsPageBands C Φ F (H π) G :=
    fun hG => ⟨hG.isBand, fun i p => (hG.apply_eq i p).trans (hturn i p)⟩
  -- the bands on some Riemann surface, and a height
  obtain ⟨S₀, _, _, _, _, _, _, _, -, Φ₀, -, -, -, -⟩ :=
    Diag.exists_generic_complexStructure hX oX (P := ∅) finite_empty
  obtain ⟨E, hE⟩ := hC.exists_isPageBands Φ₀ hF hK₂
  set l : Fin d → Circle → S₀ := fun i => graphCircle (E i) fun t => -Real.cos t / 2 with hld
  have hl : ∀ i, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (l i) := fun i => contMDiff_lower (hE.isBand i)
  obtain ⟨κ, hκ, ht, -⟩ := exists_transverse_height hl hE.isBand hE.isBand
  have hκ1 : |κ| < 1 / 4 := abs_lt.2 ⟨lt_of_le_of_lt (by norm_num) hκ.1, hκ.2⟩
  have hs : IsSlowHeight κ 0 0 := ⟨le_rfl, add_lt_of_lt_of_nonpos hκ1 (by norm_num), by simp⟩
  have hslow : slowHeight κ 0 0 = fun _ => κ := funext fun t => by simp [slowHeight]
  obtain ⟨w, hw⟩ := exists_basepoint hF hP
  obtain ⟨x, rfl⟩ : ∃ x, Diag.level C x = w := hC.range_level.ge (Or.inr (Or.inr hw.1.1))
  have hcross : CurveFamily.Crosses l fun i => graphCircle (E i) (slowHeight κ 0 0) := by
    rw [hslow]
    exact ht.crosses hl hE.isBand contDiff_const (fun _ => rfl) fun _ => hκ1.trans (by norm_num)
  have hM := isSmoothDiagram_of_heights ⟨L ⟨0, hn⟩ 0, mem_iUnion.2 ⟨_, mem_range_self _⟩⟩ h hC hX hF
    hP (hbands hE) hE (contDiff_const.add (contDiff_const.mul (contDiff_const.sub contDiff_id)))
    (fun x hx => hs.abs_height_lt hx) hcross (w := Φ₀.symm x) (by rwa [Φ₀.apply_symm_apply])
  -- a complex structure that is generic at the crossings at this height
  obtain ⟨P₀, hfin, hP₀⟩ : ∃ P₀ : Set X, P₀.Finite ∧ ∀ i j,
      range (Φ₀ ∘ l i) ∩ range (Φ₀ ∘ graphCircle (E j) (slowHeight κ 0 0)) ⊆ P₀ :=
    ⟨_, finite_iUnion fun i => finite_iUnion fun j => hM.1.finite_inter i j,
      fun i j y hy => mem_iUnion₂.2 ⟨i, j, hy⟩⟩
  obtain ⟨S, _, _, _, _, _, _, _, oS, Φ, hoS, -, hΦ, hsph⟩ :=
    Diag.exists_generic_complexStructure hX oX hfin
  obtain ⟨G, hG⟩ := hC.exists_isPageBands Φ hF hK₂
  have h1 : ∀ i g, Φ ∘ graphCircle (G i) g = Φ₀ ∘ graphCircle (E i) g := fun i g =>
    funext fun s => hC.isEmbedding_level.injective
      ((hG.apply_eq i _).trans (hE.apply_eq i _).symm)
  have hz : Diag.level C (Φ (Φ.symm x)) ∈ ({q | ρ q = -1} \ ⋃ i, range (L i)) \
      ⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-1 / 2) (1 / 2)) := by rwa [Φ.apply_symm_apply]
  have hpair := hs.isContactPair_of_isPageBands h hα hoS hΦ hF (hbands hG) hG ?_
    (Diag.forall_eq_apply_zero_of_mem_torus_inter (Q := Φ ⁻¹' P₀) (fun i j hij => ?_)
      (fun i j y hy => ?_) hsph) hz
  · rw [hslow] at hpair
    exact ⟨S, _, _, _, ‹_›, d, _, G, κ, Φ.symm x, _, _, _, hκ, hG.isBand,
      hG.isPositiveAt hF hK₂ h hC hoS hΦ, fun i j p q _ _ he => hG.eq_of_apply_eq hF hK₂ he,
      fun i p hp => hG.apply_ne hF hK₂ hz i hp,
      fun i t => Manifold.circleDescent_exp ((hG.isBand i).periodic_graph fun t => by simp) t,
      hpair⟩
  · simp only [h1, Φ.apply_symm_apply]
    rw [← Φ₀.apply_symm_apply x]
    exact hM
  · have h4 : Disjoint (range (Φ₀ ∘ l i)) (range (Φ₀ ∘ l j)) := hM.1.lower_disjoint hij
    rw [← h1, ← h1, range_comp, range_comp] at h4
    exact h4.of_image
  · refine hP₀ i j ?_
    rw [← h1, ← h1, range_comp, range_comp]
    exact ⟨mem_image_of_mem _ hy.1, mem_image_of_mem _ hy.2⟩

end FurtherProofs.ContactClass
