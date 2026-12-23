/-
Compression of a surface of Euclidean three-space along a Jordan curve of a level plane.
-/
import Canon.Lemmas.Knot.SpanCompression
import Canon.Lemmas.Knot.SpanningLevelCurve
import Canon.Lemmas.Jordan.DefiningFunction
import Canon.Lemmas.Jordan.DiscNormal

/-!
# Compression along a Jordan curve of a level

A surface `F` of `ℝ³` that is a product in a slab `|x - a| < ε` is cut by the plane `x = a` in
a plane set.  If a smooth Jordan curve of this cut has no point of `F` inside and is separated
from the rest of the cut, the surface can be compressed along the closed disc that the curve
bounds in the plane: a defining function of the curve, composed with the projection to the
plane, presents `F` near the disc as a cylinder, and `Knot.exists_compression` applies.

## Main results

* `Knot.exists_compression_of_jordan`: the compressed surface is compact, smooth with the same
  boundary curve, has a continuous unit normal, agrees with `F` off the slab, meets the plane
  `x = a` in the cut of `F` without the curve, keeps the plane transverse, and its group of
  classes of maps to the circle is finitely generated of rank at most that of `F`.
* `Knot.isCompact_cell_and_isNull`: the closed cell of a Jordan curve is compact and all its
  maps to the circle are null.
* `Knot.fderiv_comp_planeCoord_ne_zero`: composing with the projection to the plane keeps
  derivatives non-zero.
-/

open scoped Manifold ContDiff
open Set Module

noncomputable section

namespace Knot

/-! ### Plane coordinates -/

/-- The plane coordinate of a point moved along a vector of a plane `x = const`. -/
theorem planeCoord_add_smul_levelPoint (p : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (v : ℂ) :
    planeCoord (p + t • levelPoint 0 v) = planeCoord p + t • v := by
  apply Complex.ext
  · simp [planeCoord]
  · simp [planeCoord]

/-- The plane coordinate only depends on the second and third coordinates. -/
theorem planeCoord_eq_of_eq {p q : EuclideanSpace ℝ (Fin 3)} (h1 : q 1 = p 1) (h2 : q 2 = p 2) :
    planeCoord q = planeCoord p := by
  rw [planeCoord, planeCoord, h1, h2]

/-- The derivative of a function of the plane coordinate does not vanish where the derivative
of the function does not. -/
theorem fderiv_comp_planeCoord_ne_zero {f : ℂ → ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (hf : DifferentiableAt ℝ f (planeCoord p)) (hne : fderiv ℝ f (planeCoord p) ≠ 0) :
    fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 3) => f (planeCoord q)) p ≠ 0 := by
  intro h0
  apply hne
  ext v
  have hd : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 3) => f (planeCoord q)) p :=
    hf.comp p (contDiff_planeCoord.differentiable (by simp)).differentiableAt
  have h1 : HasDerivAt (fun t : ℝ => p + t • levelPoint 0 v) (levelPoint 0 v) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (levelPoint 0 v)).const_add p
  have hd' : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => f (planeCoord q))
      (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 3) => f (planeCoord q)) p)
      (p + (0 : ℝ) • levelPoint 0 v) := by
    rw [zero_smul, add_zero]
    exact hd.hasFDerivAt
  have h2 := hd'.comp_hasDerivAt (0 : ℝ) h1
  have h3 : HasDerivAt (fun t : ℝ => planeCoord p + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (planeCoord p)
  have hf' : HasFDerivAt f (fderiv ℝ f (planeCoord p)) (planeCoord p + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact hf.hasFDerivAt
  have h4 := hf'.comp_hasDerivAt (0 : ℝ) h3
  have h5 : ((fun q : EuclideanSpace ℝ (Fin 3) => f (planeCoord q)) ∘
      fun t : ℝ => p + t • levelPoint 0 v) = f ∘ fun t : ℝ => planeCoord p + t • v :=
    funext fun t => congrArg f (planeCoord_add_smul_levelPoint p t v)
  rw [h5] at h2
  have h6 := h4.unique h2
  rw [h6, h0]
  simp

/-! ### Compression along a Jordan curve of a level -/

/-- The closed cell of a Jordan curve is compact, and every map from it to the circle is null:
it is a closed disc. -/
theorem isCompact_cell_and_isNull {γ : Circle → ℂ} (hγ : Continuous γ)
    (hinj : Function.Injective γ) {T : Type*} [TopologicalSpace T] [T2Space T] {φ : ℂ → T}
    (hφ : Continuous φ) (hφinj : Function.Injective φ) :
    IsCompact (φ '' Jordan.cell (range γ)) ∧
      ∀ u : C(↥(φ '' Jordan.cell (range γ)), Circle), Bruschlinsky.IsNull u := by
  obtain ⟨e, he, -, hrange⟩ := Jordan.exists_isEmbedding_closedBall hγ hinj
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hcomp : IsCompact (φ '' Jordan.cell (range γ)) := by
    rw [← hrange]
    exact (isCompact_range he.continuous).image hφ
  refine ⟨hcomp, fun u => ?_⟩
  have : CompactSpace ↥(φ '' Jordan.cell (range γ)) := isCompact_iff_compactSpace.1 hcomp
  let ψ : Metric.closedBall (0 : ℂ) 1 → ↥(φ '' Jordan.cell (range γ)) := fun d =>
    ⟨φ (e d), mem_image_of_mem φ (hrange ▸ mem_range_self d)⟩
  have hψc : Continuous ψ := (hφ.comp he.continuous).subtype_mk _
  have hψinj : Function.Injective ψ := fun d d' h =>
    he.injective (hφinj (congrArg Subtype.val h))
  have hψsurj : Function.Surjective ψ := by
    rintro ⟨_, z, hz, rfl⟩
    rw [← hrange] at hz
    obtain ⟨d, rfl⟩ := hz
    exact ⟨d, rfl⟩
  let E : Metric.closedBall (0 : ℂ) 1 ≃ₜ ↥(φ '' Jordan.cell (range γ)) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ ⟨hψinj, hψsurj⟩) hψc
  have hu : u = (u.comp ⟨E, E.continuous⟩).comp ⟨E.symm, E.symm.continuous⟩ := by
    ext p
    simp
  rw [hu]
  exact (Bruschlinsky.isNull_of_contractibleSpace _).comp _

/-- **Compression along a Jordan curve of a level.**  Let `F` be a compact smooth surface of
`ℝ³` with boundary curve `C` and a continuous unit normal, and suppose that in the slab
`|x - a| < ε` both `F` and `C` are products: a point of the slab lies in `F`, resp. `C`, exactly
when its projection to the plane `x = a` does.  Let `γ` be a smooth Jordan curve of the plane
whose points lie in `F` and not in `C`, whose inside contains no point of `F`, and which is
separated from the rest of the cut of `F` by the plane.  Then some compact smooth surface `F'`
with the same boundary curve and with a continuous unit normal agrees with `F` off the slab,
meets the plane `x = a` in the cut of `F` without the curve, keeps the plane transverse if it
was, and its group of classes of maps to the circle is finitely generated of rank at most that
of `F`. -/
theorem exists_compression_of_jordan {F C : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hF : IsCompact F)
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p)
    (hν : IsUnitNormal F ν) {a ε : ℝ} (hε : 0 < ε)
    (hprodF : ∀ p : EuclideanSpace ℝ (Fin 3), |p 0 - a| < ε →
      (p ∈ F ↔ levelPoint a (planeCoord p) ∈ F))
    (hprodC : ∀ p : EuclideanSpace ℝ (Fin 3), |p 0 - a| < ε →
      (p ∈ C ↔ levelPoint a (planeCoord p) ∈ C))
    {γ : Circle → ℂ} (hγ : Continuous γ) (hinj : Function.Injective γ)
    (hsm : ∀ z ∈ range γ, PlaneCurve.IsCurveAt (range γ) z)
    (hγF : ∀ z ∈ range γ, levelPoint a z ∈ F) (hγC : ∀ z ∈ range γ, levelPoint a z ∉ C)
    (hcl : IsClosed (levelPoint a ⁻¹' F \ range γ))
    (hin : ∀ z ∈ Jordan.inside (range γ), levelPoint a z ∉ F)
    [Module.Finite ℤ (Bruschlinsky.H1 ↥F)] :
    ∃ (F' : Set (EuclideanSpace ℝ (Fin 3)))
      (ν' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      IsCompact F' ∧ (∀ p ∈ F' \ C, IsSurfaceAt F' p) ∧
        (∀ p ∈ C, IsSurfaceWithEdgeAt F' C p) ∧ IsUnitNormal F' ν' ∧
        (∀ p, ε ≤ |p 0 - a| → (p ∈ F' ↔ p ∈ F)) ∧
        (∀ p, p 0 = a → (p ∈ F' ↔ p ∈ F ∧ planeCoord p ∉ range γ)) ∧
        (IsRegularLevel C F a → IsRegularLevel C F' a) ∧
        Module.Finite ℤ (Bruschlinsky.H1 ↥F') ∧
        finrank ℤ (Bruschlinsky.H1 ↥F') ≤ finrank ℤ (Bruschlinsky.H1 ↥F) := by
  obtain ⟨W, f, hWo, hWsub, hfs, hf0, hfneg, hfpos, hfreg⟩ :=
    PlaneCurve.exists_definingFunction hγ hinj hsm
  have hCF : C ⊆ F := fun p hp => (hedge p hp).mem hp
  -- the plane neighbourhood of the closed cell that meets the cut only in the curve
  have hNo : IsOpen (W \ (levelPoint a ⁻¹' F \ range γ)) := hWo.sdiff hcl
  have hJN : range γ ⊆ W \ (levelPoint a ⁻¹' F \ range γ) := fun z hz =>
    ⟨hWsub (Or.inr hz), fun h => h.2 hz⟩
  have hinN : Jordan.inside (range γ) ⊆ W \ (levelPoint a ⁻¹' F \ range γ) := fun z hz =>
    ⟨hWsub (Or.inl hz), fun h => hin z hz h.1⟩
  have hNΓ : ∀ z ∈ W \ (levelPoint a ⁻¹' F \ range γ), (levelPoint a z ∈ F ↔ z ∈ range γ) :=
    fun z hz => ⟨fun h => by_contra fun hzJ => hz.2 ⟨h, hzJ⟩, fun h => hγF z h⟩
  have hNW : ∀ z ∈ W \ (levelPoint a ⁻¹' F \ range γ), z ∈ W := fun z hz => hz.1
  generalize W \ (levelPoint a ⁻¹' F \ range γ) = N at hNo hJN hinN hNΓ hNW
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
  have hFU : ∀ p ∈ planeCoord ⁻¹' N, |p 0 - a| < ε → (p ∈ F ↔ f (planeCoord p) = 0) :=
    fun p hp hpε => by rw [hprodF p hpε, hNΓ _ hp, ← hf0 _ (hNW _ hp)]
  have hCU : ∀ p ∈ C, |p 0 - a| < ε → p ∉ planeCoord ⁻¹' N := fun p hpC hpε hpU => by
    have h1 : levelPoint a (planeCoord p) ∈ C := (hprodC p hpε).1 hpC
    exact hγC _ ((hNΓ _ hpU).1 (hCF h1)) h1
  -- the disc
  have hKeq : {p : EuclideanSpace ℝ (Fin 3) | p ∈ planeCoord ⁻¹' N ∧ p 0 = a ∧
      f (planeCoord p) ≤ 0} = levelPoint a '' Jordan.cell (range γ) := by
    ext p
    constructor
    · rintro ⟨hpN, hpa, hpf⟩
      refine ⟨planeCoord p, ?_, by rw [← hpa, levelPoint_planeCoord]⟩
      by_cases hpin : planeCoord p ∈ Jordan.inside (range γ)
      · exact Or.inl hpin
      · have h0 : f (planeCoord p) = 0 := le_antisymm hpf (hfpos _ (hNW _ hpN) hpin)
        exact Or.inr ((hf0 _ (hNW _ hpN)).1 h0)
    · rintro ⟨z, hz, rfl⟩
      rcases hz with hz | hz
      · exact ⟨hinN hz, rfl, (hfneg z hz).le⟩
      · exact ⟨hJN hz, rfl, ((hf0 z (hNW _ (hJN hz))).2 hz).le⟩
  obtain ⟨hKc, hKn⟩ := isCompact_cell_and_isNull hγ hinj (continuous_levelPoint a)
    (levelPoint_injective a)
  rw [← hKeq] at hKc hKn
  -- the curve
  have hZ : IsPreconnected {p : EuclideanSpace ℝ (Fin 3) | p ∈ planeCoord ⁻¹' N ∧ p 0 = a ∧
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
    exact ((isConnected_range hγ).image _ (continuous_levelPoint a).continuousOn).isPreconnected
  obtain ⟨F', ν', δ, hδ, hδε, hF', hint', hedge', hν', hout, hlevel, hregl, hfin, hrank⟩ :=
    exists_compression hF hint hedge hν hε hU hUinv hg hginv hreg hFU hCU hKc hKn hZ
  refine ⟨F', ν', hF', hint', hedge', hν', fun p hp => ?_, fun p hpa => ?_, hregl, hfin, hrank⟩
  · exact hout p fun hB => absurd hB.2.1 (not_le.2 (lt_of_lt_of_le hδε hp))
  · constructor
    · intro hpF'
      have hpU : p ∉ planeCoord ⁻¹' N := hlevel p hpF' hpa
      exact ⟨(hout p fun hB => hpU hB.1).1 hpF', fun hzJ => hpU (hJN hzJ)⟩
    · rintro ⟨hpF, hzJ⟩
      have hpU : p ∉ planeCoord ⁻¹' N := fun hpU =>
        hzJ ((hNΓ _ hpU).1 (by rw [← hpa, levelPoint_planeCoord]; exact hpF))
      exact (hout p fun hB => hpU hB.1).2 hpF

end Knot
