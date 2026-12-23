/-
Compression of a smooth sphere along a Jordan curve of a level, in product coordinates.
-/
import Canon.Lemmas.Jordan.DefiningFunctionFlat
import Canon.Lemmas.Knot.SpanCompressionJordan
import Canon.Lemmas.Knot.SphereSurgery.Separation
import Canon.Lemmas.Topology.BruschlinskyTorsion

/-!
# Compression of a smooth sphere along a Jordan curve of a level

Let `S` be a smooth sphere of `ℝ³` that is a product in the slab `|x - a| < ε`, and let a smooth
Jordan curve of the plane `x = a` be a component of the cut of `S` by the plane whose inside
contains no point of `S`.  Compressing `S` along the disc that the curve bounds gives two
disjoint smooth spheres `S₁`, `S₂`: their union agrees with `S` off a box
`|x - a| ≤ δ` over the closed disc; in the box, `S₁` is a cap below the plane and `S₂` a cap
above it; each sphere minus the box is connected; and the cut of the union by the plane is the
cut of `S` without the curve.

The defining function of the disc is taken constant on a prescribed compact part `Q` of the open
disc (`PlaneCurve.exists_definingFunction_const`), so that over `Q` the two caps are pieces of
the planes `x = a - t` and `x = a + t`.

## Main statements

* `Knot.exists_levelBump_eq`: the level sets of the bump of the level coordinate.
* `Knot.IsSmoothSphere.exists_compression_of_jordan`: the two spheres.
-/

open scoped Manifold ContDiff
open Set Module

noncomputable section

namespace Knot

/-- A value strictly between `0` and the maximum of the bump of half-width `δ` is taken exactly
at the two points `± t`, for one `t` with `0 < t < δ`. -/
theorem exists_levelBump_eq {δ y : ℝ} (hδ : 0 < δ) (hy0 : 0 < y) (hy : y < levelBump δ 0) :
    ∃ t : ℝ, 0 < t ∧ t < δ ∧ ∀ s : ℝ, levelBump δ s = y ↔ |s| = t := by
  have hend : levelBump δ δ = 0 := (levelBump_eq_zero_iff hδ).2 (le_abs_self δ)
  obtain ⟨t, ht, hty⟩ := intermediate_value_Icc' hδ.le
    (contDiff_levelBump δ).continuous.continuousOn
    (show y ∈ Icc (levelBump δ δ) (levelBump δ 0) by rw [hend]; exact ⟨hy0.le, hy.le⟩)
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun h => by
    rw [← h] at hty
    exact hy.ne' hty
  have htδ : t < δ := lt_of_le_of_ne ht.2 fun h => by
    rw [h, hend] at hty
    exact hy0.ne hty
  have habs : ∀ s : ℝ, levelBump δ |s| = levelBump δ s := fun s => by
    rcases abs_cases s with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]
    · rw [h, levelBump_neg]
  refine ⟨t, ht0, htδ, fun s => ⟨fun hs => ?_, fun hs => ?_⟩⟩
  · rw [← habs] at hs
    have hlt : |s| < δ := by
      by_contra hle
      rw [(levelBump_eq_zero_iff hδ).2 (by rw [abs_abs]; exact not_lt.1 hle)] at hs
      exact hy0.ne hs
    rcases lt_trichotomy |s| t with h | h | h
    · have := levelBump_lt (abs_nonneg s) h ht.2
      rw [hs, hty] at this
      exact absurd this (lt_irrefl _)
    · exact h
    · have := levelBump_lt ht.1 h hlt.le
      rw [hs, hty] at this
      exact absurd this (lt_irrefl _)
  · rw [← habs, hs, hty]

/-- **Compression of a smooth sphere along a Jordan curve of a level.**  Let `S` be a smooth
sphere that is a product in the slab `|x - a| < ε`: a point of the slab lies in `S` exactly when
its projection to the plane `x = a` does.  Let `γ` be a smooth Jordan curve of the plane whose
points lie in `S`, whose inside contains no point of `S`, and which is separated from the rest of
the cut of `S` by the plane; let `Q` be a compact subset of the inside of `γ`.  Then there are
two disjoint smooth spheres `S₁`, `S₂` and numbers `0 < t < δ < ε` such that: off the box
`|x - a| ≤ δ` over the closed cell of `γ` the union `S₁ ∪ S₂` agrees with `S`; in the box `S₁`
lies below the plane and `S₂` above it; each sphere minus the box is connected; over `Q` the
sphere `S₁` is the plane `x = a - t` and `S₂` the plane `x = a + t`; the union meets the plane
`x = a` in the cut of `S` without the curve; and the plane stays transverse if it was. -/
theorem IsSmoothSphere.exists_compression_of_jordan {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : IsSmoothSphere S) {a ε : ℝ} (hε : 0 < ε)
    (hprod : ∀ p : EuclideanSpace ℝ (Fin 3), |p 0 - a| < ε →
      (p ∈ S ↔ levelPoint a (planeCoord p) ∈ S))
    {γ : Circle → ℂ} (hγ : Continuous γ) (hinj : Function.Injective γ)
    (hsm : ∀ z ∈ range γ, PlaneCurve.IsCurveAt (range γ) z)
    (hγS : ∀ z ∈ range γ, levelPoint a z ∈ S)
    (hcl : IsClosed (levelPoint a ⁻¹' S \ range γ))
    (hin : ∀ z ∈ Jordan.inside (range γ), levelPoint a z ∉ S)
    {Q : Set ℂ} (hQ : IsCompact Q) (hQin : Q ⊆ Jordan.inside (range γ)) :
    ∃ (S₁ S₂ : Set (EuclideanSpace ℝ (Fin 3))) (δ t : ℝ), 0 < t ∧ t < δ ∧ δ < ε ∧
      IsSmoothSphere S₁ ∧ IsSmoothSphere S₂ ∧ Disjoint S₁ S₂ ∧
      (∀ p, ¬ (|p 0 - a| ≤ δ ∧ planeCoord p ∈ Jordan.cell (range γ)) →
        (p ∈ S₁ ∪ S₂ ↔ p ∈ S)) ∧
      (∀ p ∈ S₁, |p 0 - a| ≤ δ → planeCoord p ∈ Jordan.cell (range γ) → p 0 < a) ∧
      (∀ p ∈ S₂, |p 0 - a| ≤ δ → planeCoord p ∈ Jordan.cell (range γ) → a < p 0) ∧
      IsConnected (S₁ \ {p | |p 0 - a| ≤ δ ∧ planeCoord p ∈ Jordan.cell (range γ)}) ∧
      IsConnected (S₂ \ {p | |p 0 - a| ≤ δ ∧ planeCoord p ∈ Jordan.cell (range γ)}) ∧
      (∀ p : EuclideanSpace ℝ (Fin 3), |p 0 - a| < ε → planeCoord p ∈ Q →
        ((p ∈ S₁ ↔ p 0 = a - t) ∧ (p ∈ S₂ ↔ p 0 = a + t))) ∧
      (∀ p, p 0 = a → (p ∈ S₁ ∪ S₂ ↔ p ∈ S ∧ planeCoord p ∉ range γ)) ∧
      (IsRegularLevel ∅ S a → IsRegularLevel ∅ S₁ a ∧ IsRegularLevel ∅ S₂ a) := by
  obtain ⟨ν, hν⟩ := hS.exists_isUnitNormal
  have hSc := hS.isCompact
  have := hS.finite
  obtain ⟨W, f, c, hWo, hWsub, hfs, hf0, hfneg, hfpos, hfreg, hc, hfQ⟩ :=
    PlaneCurve.exists_definingFunction_const hγ hinj hsm hQ hQin
  -- the plane neighbourhood of the closed cell that meets the cut only in the curve
  have hNo : IsOpen (W \ (levelPoint a ⁻¹' S \ range γ)) := hWo.sdiff hcl
  have hJN : range γ ⊆ W \ (levelPoint a ⁻¹' S \ range γ) := fun z hz =>
    ⟨hWsub (Or.inr hz), fun h => h.2 hz⟩
  have hinN : Jordan.inside (range γ) ⊆ W \ (levelPoint a ⁻¹' S \ range γ) := fun z hz =>
    ⟨hWsub (Or.inl hz), fun h => hin z hz h.1⟩
  have hNΓ : ∀ z ∈ W \ (levelPoint a ⁻¹' S \ range γ), (levelPoint a z ∈ S ↔ z ∈ range γ) :=
    fun z hz => ⟨fun h => by_contra fun hzJ => hz.2 ⟨h, hzJ⟩, fun h => hγS z h⟩
  have hNW : ∀ z ∈ W \ (levelPoint a ⁻¹' S \ range γ), z ∈ W := fun z hz => hz.1
  generalize W \ (levelPoint a ⁻¹' S \ range γ) = N at hNo hJN hinN hNΓ hNW
  -- the data of the compression
  have hU : IsOpen (planeCoord ⁻¹' N) := hNo.preimage contDiff_planeCoord.continuous
  have hUinv : ∀ p q : EuclideanSpace ℝ (Fin 3), p ∈ planeCoord ⁻¹' N → q 1 = p 1 →
      q 2 = p 2 → q ∈ planeCoord ⁻¹' N := by
    intro p q hp h1 h2
    rw [mem_preimage, planeCoord_eq_of_eq h1 h2]
    exact hp
  have hg : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) => f (planeCoord p))
      (planeCoord ⁻¹' N) := (hfs.comp contDiff_planeCoord).contDiffOn
  have hginv : ∀ p q : EuclideanSpace ℝ (Fin 3), q 1 = p 1 → q 2 = p 2 →
      f (planeCoord q) = f (planeCoord p) := fun p q h1 h2 => by
    rw [planeCoord_eq_of_eq h1 h2]
  have hreg : ∀ p ∈ planeCoord ⁻¹' N, f (planeCoord p) = 0 →
      fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 3) => f (planeCoord q)) p ≠ 0 := by
    intro p hp hgp
    exact fderiv_comp_planeCoord_ne_zero (hfs.differentiable (by simp)).differentiableAt
      (hfreg _ ((hf0 _ (hNW _ hp)).1 hgp))
  have hFU : ∀ p ∈ planeCoord ⁻¹' N, |p 0 - a| < ε → (p ∈ S ↔ f (planeCoord p) = 0) :=
    fun p hp hpε => by rw [hprod p hpε, hNΓ _ hp, ← hf0 _ (hNW _ hp)]
  -- the disc and its boundary curve
  have hcellN : ∀ p : EuclideanSpace ℝ (Fin 3),
      (p ∈ planeCoord ⁻¹' N ∧ f (planeCoord p) ≤ 0 ↔ planeCoord p ∈ Jordan.cell (range γ)) := by
    intro p
    constructor
    · rintro ⟨hpN, hpf⟩
      by_cases hpin : planeCoord p ∈ Jordan.inside (range γ)
      · exact Or.inl hpin
      · have h0 : f (planeCoord p) = 0 := le_antisymm hpf (hfpos _ (hNW _ hpN) hpin)
        exact Or.inr ((hf0 _ (hNW _ hpN)).1 h0)
    · rintro (hz | hz)
      · exact ⟨hinN hz, (hfneg _ hz).le⟩
      · exact ⟨hJN hz, ((hf0 _ (hNW _ (hJN hz))).2 hz).le⟩
  have hKeq : {p : EuclideanSpace ℝ (Fin 3) | p ∈ planeCoord ⁻¹' N ∧ p 0 = a ∧
      f (planeCoord p) ≤ 0} = levelPoint a '' Jordan.cell (range γ) := by
    ext p
    constructor
    · rintro ⟨hpN, hpa, hpf⟩
      exact ⟨planeCoord p, (hcellN p).1 ⟨hpN, hpf⟩, by rw [← hpa, levelPoint_planeCoord]⟩
    · rintro ⟨z, hz, rfl⟩
      have h1 := (hcellN (levelPoint a z)).2 hz
      exact ⟨h1.1, rfl, h1.2⟩
  obtain ⟨hKc, hKn⟩ := isCompact_cell_and_isNull hγ hinj (continuous_levelPoint a)
    (levelPoint_injective a)
  have hKconn : IsConnected (levelPoint a '' Jordan.cell (range γ)) := by
    have hJ : Jordan.IsJordanCurve (range γ) := ⟨γ, hγ, hinj, rfl⟩
    rw [hJ.cell_eq_closure]
    exact (Jordan.isConnected_inside_range hγ hinj).closure.image _
      (continuous_levelPoint a).continuousOn
  rw [← hKeq] at hKc hKn hKconn
  have hZ : IsConnected {p : EuclideanSpace ℝ (Fin 3) | p ∈ planeCoord ⁻¹' N ∧ p 0 = a ∧
      f (planeCoord p) = 0} := by
    have hZeq : {p : EuclideanSpace ℝ (Fin 3) | p ∈ planeCoord ⁻¹' N ∧ p 0 = a ∧
        f (planeCoord p) = 0} = levelPoint a '' range γ := by
      ext p
      constructor
      · rintro ⟨hpN, hpa, hpf⟩
        exact ⟨planeCoord p, (hf0 _ (hNW _ hpN)).1 hpf, by rw [← hpa, levelPoint_planeCoord]⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨hJN hz, rfl, (hf0 z (hNW _ (hJN hz))).2 hz⟩
    rw [hZeq]
    exact (isConnected_range hγ).image _ (continuous_levelPoint a).continuousOn
  -- the compressed surface
  obtain ⟨F', δ, M, hδ, hδε, hM, hbig, hout, hin', hF', hlevel, hregl⟩ :=
    exists_compression_levelSet hSc hε hU hUinv hg.continuousOn hginv hFU hKc
  have hcomp : IsCompression S F' (planeCoord ⁻¹' N) (fun p => f (planeCoord p)) a ε δ M :=
    ⟨hδ, hδε, hM, hU, hUinv, hginv, hFU, hbig, hout, hin'⟩
  obtain ⟨hch, -⟩ := compression_charts (C := ∅) hS.isSpanning.interior hS.isSpanning.edge hδ
    hδε hM hU hUinv hg hginv hreg (fun p hp => absurd hp (notMem_empty p)) hKc hbig hout hin'
  have hch' : ∀ p ∈ F', IsSurfaceAt F' p := fun p hp => hch p ⟨hp, notMem_empty p⟩
  obtain ⟨ν', hν'⟩ := compression_normal hν hδ hδε hM hU hUinv hg hginv hreg hFU hKc
    hZ.isPreconnected hbig hout hin'
  obtain ⟨hfin, hrank⟩ := compression_rank hSc hF' hδ hM hUinv hginv
    (fun p hpU hpδ => hFU p hpU (lt_of_le_of_lt hpδ hδε)) hKc hKn hZ.isPreconnected hbig hout
    (fun p hpU hpδ _ => hin' p hpU (lt_of_le_of_lt hpδ hδε))
  have hrk0 : finrank ℤ (Bruschlinsky.H1 ↥F') = 0 :=
    Nat.eq_zero_of_le_zero (hS.finrank_eq_zero ▸ hrank)
  -- the box
  have hbox : ∀ p : EuclideanSpace ℝ (Fin 3),
      (p ∈ compressionBox (planeCoord ⁻¹' N) (fun p => f (planeCoord p)) a δ ↔
        |p 0 - a| ≤ δ ∧ planeCoord p ∈ Jordan.cell (range γ)) := fun p =>
    ⟨fun hp => ⟨hp.2.1, (hcellN p).1 ⟨hp.1, hp.2.2⟩⟩,
      fun hp => ⟨((hcellN p).2 hp.2).1, hp.1, ((hcellN p).2 hp.2).2⟩⟩
  have hboxeq : compressionBox (planeCoord ⁻¹' N) (fun p => f (planeCoord p)) a δ =
      {p | |p 0 - a| ≤ δ ∧ planeCoord p ∈ Jordan.cell (range γ)} := Set.ext hbox
  -- the two components
  have hm1 : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  have h1 : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have hcap₁ := hcomp.isConnected_cap hm1 hF' hKc hKconn
  have hcap₂ := hcomp.isConnected_cap h1 hF' hKc hKconn
  obtain ⟨x₁, hx₁⟩ := hcap₁.nonempty
  obtain ⟨x₂, hx₂⟩ := hcap₂.nonempty
  have hx₁F' : x₁ ∈ F' := ((hcomp.mem_cap_iff hm1).1 hx₁).1
  have hx₂F' : x₂ ∈ F' := ((hcomp.mem_cap_iff h1).1 hx₂).1
  have hsub₁ : compressionCap (planeCoord ⁻¹' N) (fun p => f (planeCoord p)) a δ M (-1) ⊆
      connectedComponentIn F' x₁ :=
    hcap₁.isPreconnected.subset_connectedComponentIn hx₁
      fun p hp => ((hcomp.mem_cap_iff hm1).1 hp).1
  have hsub₂ : compressionCap (planeCoord ⁻¹' N) (fun p => f (planeCoord p)) a δ M 1 ⊆
      connectedComponentIn F' x₂ :=
    hcap₂.isPreconnected.subset_connectedComponentIn hx₂
      fun p hp => ((hcomp.mem_cap_iff h1).1 hp).1
  have hcover : ∀ q ∈ F', q ∈ connectedComponentIn F' x₁ ∨ q ∈ connectedComponentIn F' x₂ := by
    intro q hq
    obtain ⟨r, hr, hrcap⟩ := hcomp.exists_mem_cap_mem_connectedComponentIn
      hS.isConnected.isPreconnected hF' hch' hν' hKc hZ.nonempty hq
    have hqq : q ∈ connectedComponentIn F' r := by
      rw [← connectedComponentIn_eq hr]
      exact mem_connectedComponentIn hq
    rcases hrcap with hrc | hrc
    · exact Or.inl (by rw [connectedComponentIn_eq (hsub₁ hrc)]; exact hqq)
    · exact Or.inr (by rw [connectedComponentIn_eq (hsub₂ hrc)]; exact hqq)
  have hdisj : Disjoint (connectedComponentIn F' x₁) (connectedComponentIn F' x₂) := by
    rw [Set.disjoint_left]
    intro r hr₁ hr₂
    have heq : connectedComponentIn F' x₁ = connectedComponentIn F' x₂ := by
      rw [connectedComponentIn_eq hr₁, connectedComponentIn_eq hr₂]
    have hall : F' = connectedComponentIn F' x₁ := by
      apply Subset.antisymm
      · intro q hq
        rcases hcover q hq with h | h
        · exact h
        · rw [heq]
          exact h
      · exact connectedComponentIn_subset F' x₁
    refine hcomp.not_isPreconnected hSc hF' hKc hKconn.nonempty hZ.isPreconnected
      (Bruschlinsky.isNull_of_finrank_eq_zero hS.finrank_eq_zero) ?_
    rw [hall]
    exact isPreconnected_connectedComponentIn
  obtain ⟨hsph₁, O₁, hO₁, hCO₁⟩ :=
    IsSmoothSphere.of_connectedComponentIn hF' hch' hν' hrk0 hx₁F'
  obtain ⟨hsph₂, O₂, hO₂, hCO₂⟩ :=
    IsSmoothSphere.of_connectedComponentIn hF' hch' hν' hrk0 hx₂F'
  have hCF₁ := connectedComponentIn_subset F' x₁
  have hCF₂ := connectedComponentIn_subset F' x₂
  -- a point of a component in the box lies in the cap of that component
  have hside₁ : ∀ p ∈ connectedComponentIn F' x₁,
      p ∈ compressionBox (planeCoord ⁻¹' N) (fun p => f (planeCoord p)) a δ →
      p ∈ compressionCap (planeCoord ⁻¹' N) (fun p => f (planeCoord p)) a δ M (-1) := by
    intro p hp hpB
    rcases hcomp.mem_cap_of_mem_box (hCF₁ hp) hpB with h | h
    · exact h
    · exact absurd (hsub₂ h) (Set.disjoint_left.1 hdisj hp)
  have hside₂ : ∀ p ∈ connectedComponentIn F' x₂,
      p ∈ compressionBox (planeCoord ⁻¹' N) (fun p => f (planeCoord p)) a δ →
      p ∈ compressionCap (planeCoord ⁻¹' N) (fun p => f (planeCoord p)) a δ M 1 := by
    intro p hp hpB
    rcases hcomp.mem_cap_of_mem_box (hCF₂ hp) hpB with h | h
    · exact absurd (hsub₁ h) (Set.disjoint_right.1 hdisj hp)
    · exact h
  have hconn₁ := hcomp.isConnected_connectedComponentIn_diff hm1 hKc hZ hx₁ hsub₁
    (fun p hp hpB => (hside₁ p hp hpB).2.1)
  have hconn₂ := hcomp.isConnected_connectedComponentIn_diff h1 hKc hZ hx₂ hsub₂
    (fun p hp hpB => (hside₂ p hp hpB).2.1)
  rw [hboxeq] at hconn₁ hconn₂
  -- the points of the new surface on the plane
  have hcut : ∀ p : EuclideanSpace ℝ (Fin 3), p 0 = a →
      (p ∈ F' ↔ p ∈ S ∧ planeCoord p ∉ range γ) := by
    intro p hpa
    constructor
    · intro hpF'
      have hpU : p ∉ planeCoord ⁻¹' N := hlevel p hpF' hpa
      exact ⟨(hout p fun hB => hpU hB.1).1 hpF', fun hzJ => hpU (hJN hzJ)⟩
    · rintro ⟨hpF, hzJ⟩
      have hpU : p ∉ planeCoord ⁻¹' N := fun hpU =>
        hzJ ((hNΓ _ hpU).1 (by rw [← hpa, levelPoint_planeCoord]; exact hpF))
      exact (hout p fun hB => hpU hB.1).2 hpF
  have hunion : ∀ p, p ∈ connectedComponentIn F' x₁ ∪ connectedComponentIn F' x₂ ↔ p ∈ F' :=
    fun p => ⟨fun hp => hp.elim (fun h => hCF₁ h) fun h => hCF₂ h, fun hp => hcover p hp⟩
  -- the flat part
  obtain ⟨t, ht0, htδ, hflat⟩ : ∃ t : ℝ, 0 < t ∧ t < δ ∧
      ∀ p : EuclideanSpace ℝ (Fin 3), |p 0 - a| < ε → planeCoord p ∈ Q →
        (p ∈ F' ↔ |p 0 - a| = t) := by
    rcases Q.eq_empty_or_nonempty with rfl | ⟨z₁, hz₁⟩
    · exact ⟨δ / 2, by linarith, by linarith, fun p _ hp => absurd hp (notMem_empty _)⟩
    · have hbig₁ := hbig (levelPoint a z₁) (hinN (hQin hz₁)) rfl
        (by show f (planeCoord (levelPoint a z₁)) ≤ 0
            rw [planeCoord_levelPoint, hfQ z₁ hz₁]; linarith)
      have hbig₂ : c / M < levelBump δ 0 := by
        rw [div_lt_iff₀ hM]
        have : f (planeCoord (levelPoint a z₁)) = -c := by
          rw [planeCoord_levelPoint, hfQ z₁ hz₁]
        rw [this, neg_neg] at hbig₁
        linarith
      obtain ⟨t, ht0, htδ, ht⟩ := exists_levelBump_eq hδ (div_pos hc hM) hbig₂
      refine ⟨t, ht0, htδ, fun p hpε hpQ => ?_⟩
      rw [hin' p (hinN (hQin hpQ)) hpε, hfQ _ hpQ, ← ht (p 0 - a)]
      constructor
      · intro h
        rw [eq_div_iff hM.ne']
        linarith
      · intro h
        rw [h, mul_div_cancel₀ _ hM.ne']
        ring
  refine ⟨connectedComponentIn F' x₁, connectedComponentIn F' x₂, δ, t, ht0, htδ, hδε, hsph₁,
    hsph₂, hdisj, fun p hp => ?_, fun p hp hpδ hpc => ?_, fun p hp hpδ hpc => ?_, hconn₁,
    hconn₂, fun p hpε hpQ => ?_, fun p hpa => ?_, fun hr => ⟨?_, ?_⟩⟩
  · rw [hunion]
    exact hout p fun hB => hp ((hbox p).1 hB)
  · have h2 := hcomp.sign_mul_pos_of_mem_cap hm1 (hside₁ p hp ((hbox p).2 ⟨hpδ, hpc⟩))
    linarith
  · have h2 := hcomp.sign_mul_pos_of_mem_cap h1 (hside₂ p hp ((hbox p).2 ⟨hpδ, hpc⟩))
    linarith
  · have hpcell : planeCoord p ∈ Jordan.cell (range γ) := Or.inl (hQin hpQ)
    have hiff := hflat p hpε hpQ
    constructor
    · constructor
      · intro hp
        have habs := hiff.1 (hCF₁ hp)
        have hpB := (hbox p).2 ⟨by rw [habs]; exact htδ.le, hpcell⟩
        have h2 := hcomp.sign_mul_pos_of_mem_cap hm1 (hside₁ p hp hpB)
        rw [abs_of_neg (by linarith)] at habs
        linarith
      · intro hp
        have habs : |p 0 - a| = t := by rw [hp]; simp [abs_of_pos ht0]
        have hpF' := hiff.2 habs
        have hpB := (hbox p).2 ⟨by rw [habs]; exact htδ.le, hpcell⟩
        exact hsub₁ ((hcomp.mem_cap_iff hm1).2 ⟨hpF', hpB, by rw [hp]; linarith⟩)
    · constructor
      · intro hp
        have habs := hiff.1 (hCF₂ hp)
        have hpB := (hbox p).2 ⟨by rw [habs]; exact htδ.le, hpcell⟩
        have h2 := hcomp.sign_mul_pos_of_mem_cap h1 (hside₂ p hp hpB)
        rw [abs_of_pos (by linarith)] at habs
        linarith
      · intro hp
        have habs : |p 0 - a| = t := by rw [hp]; simp [abs_of_pos ht0]
        have hpF' := hiff.2 habs
        have hpB := (hbox p).2 ⟨by rw [habs]; exact htδ.le, hpcell⟩
        exact hsub₂ ((hcomp.mem_cap_iff h1).2 ⟨hpF', hpB, by rw [hp]; linarith⟩)
  · rw [hunion]
    exact hcut p hpa
  · refine (hregl ∅ hr).congr fun p hp hpc => ⟨O₁, hO₁, ?_, ?_⟩
    · rw [hCO₁] at hp
      exact hp.2
    · rw [hCO₁, inter_assoc, inter_self]
  · refine (hregl ∅ hr).congr fun p hp hpc => ⟨O₂, hO₂, ?_, ?_⟩
    · rw [hCO₂] at hp
      exact hp.2
    · rw [hCO₂, inter_assoc, inter_self]

end Knot
