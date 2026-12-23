/-
One compression of a spanning surface along a Jordan curve of a regular level with free inside.
-/
import Canon.Lemmas.Knot.SpanCompressionJordan
import Canon.Lemmas.Knot.SpanFlowBox
import Canon.Lemmas.Knot.SpanningComponent
import Canon.Lemmas.Knot.SpanningImage

/-!
# Compressing a spanning surface along an innermost curve of a regular level

Let `F` be a spanning surface with connected edge `C`, let the plane `x = c` be transverse to
`F` and to `C`, and let a smooth Jordan curve of the plane be a part of the cut of `F` by the
plane, closed and open in the cut, off the edge, whose inside contains no point of `F`.  Then `F`
can be cut along the curve and closed by two parallel copies of the disc that the curve bounds
in the plane.  The result need not be connected; its component that contains the edge is again a
spanning surface of `C`, the plane is still transverse to it, its first Bruschlinsky group has
at most the rank of that of `F`, and its cut by the plane is a union of components of the cut of
`F` other than the curve.

The surgery itself is `Knot.exists_compression_of_jordan`, which asks the surface to be a product
near the plane.  The flow box `Knot.exists_diffeomorph_product_of_transverse` gives a
diffeomorphism of `ℝ³` that preserves the first coordinate, fixes the plane and makes the surface
a product near it; the surgery is made on the image and carried back.

## Main statements

* `Knot.IsVelocityIn.exists_image_of_level`, `Knot.IsRegularLevel.image_diffeomorph`: a
  diffeomorphism that preserves the first coordinate preserves the regularity of a level.
* `Knot.IsSpanning.exists_surgery_of_inside`: the compression along a curve with free inside.
-/

open scoped Manifold ContDiff
open Set Module Bruschlinsky

namespace Knot

/-- The image of a velocity of a set under a differentiable map that preserves the first
coordinate is a velocity of the image set with the same first coordinate. -/
theorem IsVelocityIn.exists_image_of_level {S : Set (EuclideanSpace ℝ (Fin 3))}
    {p w : EuclideanSpace ℝ (Fin 3)} (h : IsVelocityIn S p w)
    {Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hΦ : DifferentiableAt ℝ Φ p)
    (h0 : ∀ q, Φ q 0 = q 0) :
    ∃ w', IsVelocityIn (Φ '' S) (Φ p) w' ∧ w' 0 = w 0 := by
  obtain ⟨γ, hγ0, hγ, hd⟩ := h
  have hΦ' : HasFDerivAt Φ (fderiv ℝ Φ p) (γ 0) := by
    rw [hγ0]
    exact hΦ.hasFDerivAt
  have h1 : HasDerivWithinAt (Φ ∘ γ) (fderiv ℝ Φ p w) (Ici 0) 0 :=
    hΦ'.comp_hasDerivWithinAt (0 : ℝ) hd
  refine ⟨fderiv ℝ Φ p w,
    ⟨Φ ∘ γ, by simp [hγ0], fun s hs => mem_image_of_mem _ (hγ s hs), h1⟩, ?_⟩
  have h2 : HasDerivWithinAt (fun s => (Φ ∘ γ) s 0) (fderiv ℝ Φ p w 0) (Ici 0) 0 :=
    (EuclideanSpace.proj (0 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ) h1
  have h3 : HasDerivWithinAt (fun s => γ s 0) (w 0) (Ici 0) 0 :=
    (EuclideanSpace.proj (0 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ) hd
  have h4 : (fun s => (Φ ∘ γ) s 0) = fun s => γ s 0 := funext fun s => h0 (γ s)
  rw [h4] at h2
  exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h2 h3

/-- A diffeomorphism of `ℝ³` that preserves the first coordinate carries a surface and an edge
to which the plane `x = c` is transverse to a surface and an edge to which it is transverse. -/
theorem IsRegularLevel.image_diffeomorph {C F : Set (EuclideanSpace ℝ (Fin 3))} {c : ℝ}
    (h : IsRegularLevel C F c)
    (Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3))
    (h0 : ∀ q, Φ q 0 = q 0) : IsRegularLevel (Φ '' C) (Φ '' F) c := by
  have hd : ∀ q, DifferentiableAt ℝ Φ q := fun q =>
    ((contMDiff_iff_contDiff.1 Φ.contMDiff).differentiable (by simp)).differentiableAt
  constructor
  · rintro p ⟨q, hq, rfl⟩ hpc
    rw [h0] at hpc
    obtain ⟨w, hw, hw0⟩ := h.1 q hq hpc
    obtain ⟨w', hw', e⟩ := hw.exists_image_of_level (hd q) h0
    exact ⟨w', hw', e ▸ hw0⟩
  · rintro p ⟨q, hq, rfl⟩ hpc
    rw [h0] at hpc
    obtain ⟨w, hw, hw0⟩ := h.2 q hq hpc
    obtain ⟨w', hw', e⟩ := hw.exists_image_of_level (hd q) h0
    exact ⟨w', hw', e ▸ hw0⟩

/-- **Compression along a curve with free inside.**  Let `F` be a spanning surface with connected
edge `C` and finitely generated first Bruschlinsky group, and let the plane `x = c` be transverse
to `F` and to `C`.  Let `γ` be a smooth Jordan curve of the plane whose points lie on `F` and
off `C`, such that the rest of the cut of `F` by the plane is closed and no point inside the
curve lies on `F`.  Then there is a spanning surface `F'` of `C`, to which the plane is still
transverse, whose first Bruschlinsky group is finitely generated of rank at most that of `F`,
whose points on the plane are points of `F` off the curve, and which contains the whole component
in the cut of `F` of each of its points on the plane. -/
theorem IsSpanning.exists_surgery_of_inside {C F : Set (EuclideanSpace ℝ (Fin 3))}
    (hF : IsSpanning C F) (hCc : IsConnected C) {c : ℝ} (hreg : IsRegularLevel C F c)
    [Module.Finite ℤ (H1 F)] {γ : Circle → ℂ} (hγ : Continuous γ) (hinj : Function.Injective γ)
    (hsm : ∀ z ∈ range γ, PlaneCurve.IsCurveAt (range γ) z)
    (hγF : ∀ z ∈ range γ, levelPoint c z ∈ F) (hγC : ∀ z ∈ range γ, levelPoint c z ∉ C)
    (hcl : IsClosed (levelPoint c ⁻¹' F \ range γ))
    (hin : ∀ z ∈ Jordan.inside (range γ), levelPoint c z ∉ F) :
    ∃ F' : Set (EuclideanSpace ℝ (Fin 3)), IsSpanning C F' ∧ IsRegularLevel C F' c ∧
      Module.Finite ℤ (H1 F') ∧ finrank ℤ (H1 F') ≤ finrank ℤ (H1 F) ∧
      (∀ p ∈ F', p 0 = c → p ∈ F ∧ planeCoord p ∉ range γ) ∧
      ∀ p ∈ F', p 0 = c →
        connectedComponentIn (F ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = c}) p ⊆ F' := by
  -- the flow box at the level `c`
  have hslab : IsClosed {p : EuclideanSpace ℝ (Fin 3) | |p 0 - c| ≤ 1} :=
    isClosed_le (continuous_abs.comp (((EuclideanSpace.proj (0 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous).sub continuous_const)) continuous_const
  obtain ⟨ε, hε, Φ, -, hΦ0, hΦc, -, hΦF, hΦC⟩ :=
    exists_diffeomorph_product_of_transverse (a := c) (η := 1) one_pos
      (hF.isCompact.inter_right hslab) hF.isClosed_edge hF.subset
      (fun p hp _ => hF.interior p hp) (fun p hp _ => hF.edge p hp)
      (fun p hp hpc => hreg.1 p hp.1 hpc) hreg.2
  have hΦs0 : ∀ q, Φ.symm q 0 = q 0 := fun q => by
    have h1 := hΦ0 (Φ.symm q)
    rw [Φ.apply_symm_apply] at h1
    exact h1.symm
  have hΦsc : ∀ p : EuclideanSpace ℝ (Fin 3), p 0 = c → Φ.symm p = p := fun p hp =>
    (Φ.toEquiv.symm_apply_eq).2 (hΦc p hp).symm
  -- a set and its images under `Φ` and its inverse have the same points on the plane
  have hlev : ∀ S : Set (EuclideanSpace ℝ (Fin 3)), ∀ p : EuclideanSpace ℝ (Fin 3), p 0 = c →
      (p ∈ Φ '' S ↔ p ∈ S) := by
    intro S p hp
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [hΦ0] at hp
      rwa [hΦc q hp]
    · intro h
      exact ⟨p, h, hΦc p hp⟩
  have hlevs : ∀ S : Set (EuclideanSpace ℝ (Fin 3)), ∀ p : EuclideanSpace ℝ (Fin 3), p 0 = c →
      (p ∈ Φ.symm '' S ↔ p ∈ S) := by
    intro S p hp
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [hΦs0] at hp
      rwa [hΦsc q hp]
    · intro h
      exact ⟨p, h, hΦsc p hp⟩
  have hS₁ : IsSpanning (Φ '' C) (Φ '' F) := hF.image_diffeomorph Φ
  obtain ⟨ν₁, hν₁⟩ := hS₁.twoSided
  have hreg₁ : IsRegularLevel (Φ '' C) (Φ '' F) c := hreg.image_diffeomorph Φ hΦ0
  -- the image has the rank of the surface
  let e₁ : ↥F ≃ₜ ↥(Φ '' F) := Φ.toHomeomorph.image F
  have : Module.Finite ℤ (H1 ↥(Φ '' F)) := Module.Finite.equiv (pullbackEquiv e₁.symm)
  have hrk₁ : finrank ℤ (H1 ↥(Φ '' F)) = finrank ℤ (H1 ↥F) :=
    (pullbackEquiv e₁.symm).finrank_eq.symm
  -- the image is a product near the plane
  have hprod : ∀ S : Set (EuclideanSpace ℝ (Fin 3)), Φ '' S ∩ {p | |p 0 - c| < ε} =
      {p | |p 0 - c| < ε ∧ !₂[c, p 1, p 2] ∈ S} →
      ∀ p : EuclideanSpace ℝ (Fin 3), |p 0 - c| < ε →
        (p ∈ Φ '' S ↔ levelPoint c (planeCoord p) ∈ Φ '' S) := by
    intro S hS p hp
    rw [hlev S _ (levelPoint_apply_zero c _)]
    have h1 := Set.ext_iff.1 hS p
    simp only [mem_inter_iff, mem_ofPred_eq, hp, and_true, true_and] at h1
    exact h1
  have hpre : levelPoint c ⁻¹' (Φ '' F) = levelPoint c ⁻¹' F := by
    ext z
    exact hlev F _ (levelPoint_apply_zero c z)
  -- the compression of the image along the curve
  obtain ⟨F₂, ν₂, hF₂c, hF₂i, hF₂e, hν₂, -, hF₂lev, hF₂reg, hF₂fin, hF₂rk⟩ :=
    exists_compression_of_jordan hS₁.isCompact hS₁.interior hS₁.edge hν₁ hε (a := c)
      (hprod F hΦF) (hprod C hΦC) hγ hinj hsm
      (fun z hz => (hlev F _ (levelPoint_apply_zero c z)).2 (hγF z hz))
      (fun z hz h => hγC z hz ((hlev C _ (levelPoint_apply_zero c z)).1 h))
      (by rw [hpre]; exact hcl)
      (fun z hz h => hin z hz ((hlev F _ (levelPoint_apply_zero c z)).1 h))
  have hreg₂ : IsRegularLevel (Φ '' C) F₂ c := hF₂reg hreg₁
  -- the component of the edge in the compressed surface
  have hC₁ : IsConnected (Φ '' C) := hCc.image _ Φ.continuous.continuousOn
  obtain ⟨x, hx⟩ := hC₁.nonempty
  obtain ⟨hS₃, U, hU, hGU⟩ := IsSpanning.of_connectedComponentIn hF₂c hF₂i hF₂e hν₂ hC₁ hx
  have hGF₂ : connectedComponentIn F₂ x ⊆ F₂ := connectedComponentIn_subset F₂ x
  have := hF₂fin
  obtain ⟨hGfin, hGrk⟩ := finite_and_finrank_le_of_isClopen_inter (X' := F₂)
    (C := connectedComponentIn F₂ x) (V := connectedComponentIn F₂ x) hU hS₃.isClosed hGU
    (inter_eq_self_of_subset_right hGF₂).symm
  have hreg₃ : IsRegularLevel (Φ '' C) (connectedComponentIn F₂ x) c := by
    refine hreg₂.congr fun p hp hpc => ⟨U, hU, ?_, ?_⟩
    · rw [hGU] at hp
      exact hp.2
    · rw [hGU, inter_assoc, inter_self]
  -- back by the inverse of the flow box
  have hCC : Φ.symm '' (Φ '' C) = C := by
    rw [← image_comp]
    have h1 : (Φ.symm ∘ Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) = id :=
      funext fun q => Φ.symm_apply_apply q
    rw [h1, image_id]
  have hS₄ := hS₃.image_diffeomorph Φ.symm
  have hreg₄ := hreg₃.image_diffeomorph Φ.symm hΦs0
  rw [hCC] at hS₄ hreg₄
  let e₄ : ↥(connectedComponentIn F₂ x) ≃ₜ ↥(Φ.symm '' connectedComponentIn F₂ x) :=
    Φ.symm.toHomeomorph.image (connectedComponentIn F₂ x)
  have := hGfin
  have hfin₄ : Module.Finite ℤ (H1 ↥(Φ.symm '' connectedComponentIn F₂ x)) :=
    Module.Finite.equiv (pullbackEquiv e₄.symm)
  have hrk₄ : finrank ℤ (H1 ↥(Φ.symm '' connectedComponentIn F₂ x)) =
      finrank ℤ (H1 ↥(connectedComponentIn F₂ x)) := (pullbackEquiv e₄.symm).finrank_eq.symm
  -- the points of the new surface on the plane
  have hlevel : ∀ p ∈ Φ.symm '' connectedComponentIn F₂ x, p 0 = c →
      p ∈ connectedComponentIn F₂ x ∧ p ∈ F ∧ planeCoord p ∉ range γ := by
    intro p hp hpc
    have hpG : p ∈ connectedComponentIn F₂ x := (hlevs _ p hpc).1 hp
    have h1 := (hF₂lev p hpc).1 (hGF₂ hpG)
    exact ⟨hpG, (hlev F p hpc).1 h1.1, h1.2⟩
  refine ⟨Φ.symm '' connectedComponentIn F₂ x, hS₄, hreg₄, hfin₄, ?_,
    fun p hp hpc => (hlevel p hp hpc).2, ?_⟩
  · rw [hrk₄, ← hrk₁]
    exact hGrk.trans hF₂rk
  · intro p hp hpc
    obtain ⟨hpG, hpF, hpγ⟩ := hlevel p hp hpc
    have hpL : p ∈ F ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = c} := ⟨hpF, hpc⟩
    have hKL := connectedComponentIn_subset (F ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = c}) p
    have hKpre : IsPreconnected
        (connectedComponentIn (F ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = c}) p) :=
      isPreconnected_connectedComponentIn
    have hpK : p ∈ connectedComponentIn (F ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = c}) p :=
      mem_connectedComponentIn hpL
    -- the curve and the rest of the cut are closed and disjoint: the component misses the curve
    have hcont : Continuous planeCoord := contDiff_planeCoord.continuous
    have hA : IsClosed (planeCoord ⁻¹' range γ) :=
      (isCompact_range hγ).isClosed.preimage hcont
    have hB : IsClosed (planeCoord ⁻¹' (levelPoint c ⁻¹' F \ range γ)) := hcl.preimage hcont
    have hKγ : ∀ q ∈ connectedComponentIn (F ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = c}) p,
        planeCoord q ∉ range γ := by
      intro q hq hqγ
      have hsub : connectedComponentIn (F ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = c}) p ⊆
          planeCoord ⁻¹' range γ ∪ planeCoord ⁻¹' (levelPoint c ⁻¹' F \ range γ) := by
        intro y hy
        have hyL := hKL hy
        by_cases hyγ : planeCoord y ∈ range γ
        · exact Or.inl hyγ
        · refine Or.inr ⟨?_, hyγ⟩
          show levelPoint c (planeCoord y) ∈ F
          rw [← hyL.2, levelPoint_planeCoord]
          exact hyL.1
      obtain ⟨y, -, hy1, hy2⟩ := (isPreconnected_closed_iff.1 hKpre) _ _ hA hB hsub
        ⟨q, hq, hqγ⟩ ⟨p, hpK, by
          show levelPoint c (planeCoord p) ∈ F
          rw [← hpc, levelPoint_planeCoord]
          exact hpF, hpγ⟩
      exact hy2.2 hy1
    have hKF₂ : connectedComponentIn (F ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = c}) p ⊆ F₂ := by
      intro q hq
      have hqL := hKL hq
      exact (hF₂lev q hqL.2).2 ⟨(hlev F q hqL.2).2 hqL.1, hKγ q hq⟩
    have hKG : connectedComponentIn (F ∩ {q : EuclideanSpace ℝ (Fin 3) | q 0 = c}) p ⊆
        connectedComponentIn F₂ x := by
      rw [connectedComponentIn_eq hpG]
      exact hKpre.subset_connectedComponentIn hpK hKF₂
    intro q hq
    exact (hlevs _ q (hKL hq).2).2 (hKG hq)

end Knot
