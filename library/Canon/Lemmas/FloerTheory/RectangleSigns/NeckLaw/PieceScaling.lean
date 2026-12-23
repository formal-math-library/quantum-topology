/-
The two ways of scaling a piece and the segments between them.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.SpliceCuts
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.FieldMap
import Canon.Lemmas.FloerTheory.RectangleSigns.Model.FieldMap
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.CornerRate
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.GaugedPiece

/-!
# Scalings of a piece

A piece in a gauge is joined to the structure `i` in two ways: as a framed strip, and by scaling
the family with the representative, read in the same gauge.  Both have the same structures, and
the segments between their terms form a square of coefficient fields whose maps are Fredholm,
realised, and continuous in the two parameters.

## Main definitions

* `FloerTheory.RectangleSigns.pieceSquare`: the terms of the square.
* `FloerTheory.RectangleSigns.pieceMap`: their maps.

## Main results

* `FloerTheory.RectangleSigns.isTriangleField_pieceSquare`: coefficient fields.
* `FloerTheory.RectangleSigns.realises_pieceMap`: the realisation by Fredholm maps.
* `FloerTheory.RectangleSigns.isFredholm_scaledPieceMap`: the maps of the scaled representatives.
* `FloerTheory.RectangleSigns.continuousOn_pieceMap`: continuity.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Filter MeasureTheory
open HeegaardFloer hiding halfPlanePoint
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Orientation
open Complex (equivRealProdCLM)
open FarFloer.Signs hiding scaledFamily
open FarFloer.ContactIndependence (triangleStrip triangleWeight cornerPoint cornerDerivative
  scaleBy cornerCoordinate frameStructure IsOverTriangle)
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ}

/-- **Segments of framed strips.** Two framed strips with the same structure at the parameter one
give a framed strip with every term between theirs. -/
theorem isFramedStrip_combination {C : Finset ℝ}
    {K K' : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {B B' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {φp φm : Fin d → ℝ} {ψ : C → Fin d → ℝ}
    (hC : IsSpaced C) (h : Punctured.IsFramedStrip C K B φp φm ψ)
    (h' : Punctured.IsFramedStrip C K' B' φp φm ψ)
    (he : ∀ x ∈ Punctured.puncturedStrip C, K (1, x) = K' (1, x)) {a b : ℝ} (hab : a + b = 1) :
    Punctured.IsFramedStrip C K (a • B + b • B') φp φm ψ := by
  obtain ⟨J, hJ⟩ := h.top
  obtain ⟨J', hJ'⟩ := h'.top
  obtain ⟨P, hP⟩ := h.bot
  obtain ⟨P', hP'⟩ := h'.bot
  refine
    { sq := h.sq
      start := h.start
      tamed := h.tamed
      contDiffOn := h.contDiffOn
      continuousOn_term := (h.continuousOn_term.const_smul a).add
        (h'.continuousOn_term.const_smul b)
      top := ⟨J, isTurnedEnd_combination hJ { hJ with tendsto_term := hJ'.tendsto_term } hab⟩
      bot := ⟨P, isTurnedEnd_combination hP { hP with tendsto_term := hP'.tendsto_term } hab⟩
      corner := fun c => ?_ }
  obtain ⟨L, hL⟩ := h.corner c
  obtain ⟨L', hL'⟩ := h'.corner c
  obtain ⟨D, hD⟩ := Punctured.exists_depth (ε := 1 / 24) (by norm_num)
  have hterm : ∀ s ∈ Icc (0 : ℝ) 1, Tendsto (Punctured.cornerPullTerm c K B')
      ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ atBot) (𝓝 (CR.diagTerm (fun k _ => ψ c k) (0, 0))) :=
    fun s hs => (hL'.tendsto_term s hs).congr' <| by
      filter_upwards [prod_mem_prod self_mem_nhdsWithin (Iio_mem_atBot D)] with w hw
      have hmem := Punctured.cornerInv_mem_puncturedStrip hC c.2 hw.1
        ((hD _ hw.2).trans_lt (by norm_num))
      simp only [Punctured.cornerPullTerm, he _ hmem]
  refine ⟨L, ?_⟩
  convert isTurnedEnd_combination hL { hL with tendsto_term := hterm } hab using 1
  funext w
  ext u : 1
  simp [Punctured.cornerPullTerm]

/-- A field continuous before the time minus one with a limit at that end is bounded there. -/
theorem exists_bound_early {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ × ℝ → E}
    {l : ℝ → E} (hf : ContinuousOn f (strip ∩ {q | q.2 ≤ -1})) (hl : EndLimit f l (-1)) :
    ∃ C, ∀ q ∈ strip, q.2 ≤ -1 → ‖f q‖ ≤ C := by
  obtain ⟨T, hT⟩ := hl.exists_norm_sub_le one_pos
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hl.contDiffOn_limit.continuousOn
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := -T) (b := -1))).exists_bound_of_continuousOn
      (hf.mono fun q hq => ⟨⟨hq.1, mem_univ _⟩, hq.2.2⟩)
  refine ⟨max C (1 + B), fun q hq h => ?_⟩
  rcases le_or_gt (-T) q.2 with hT' | hT'
  · exact (hC q ⟨hq.1, hT', h⟩).trans (le_max_left _ _)
  · have := norm_add_le (f q - l q.1) (l q.1)
    rw [sub_add_cancel] at this
    exact (this.trans (add_le_add (hT q hq (by simp; linarith)) (hB q.1 hq.1))).trans
      (le_max_right _ _)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The terms of the square of scalings of a piece: at height zero those of the framed strip, at
height one those of the scaled representatives in the gauge. -/
def pieceSquare (r : StripRep d X) (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
    (G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (z : ℝ × ℝ) :
    ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (1 - z.2) • scaledTerm ({0} : Finset ℝ) (pieceFamily r K G) (pieceTerm r K G) z.1 +
    z.2 • pieceTerm (scaledTriangleRep r K z.1) (FarFloer.Signs.scaledFamily z.1 K) G

/-- The maps of the representatives moved with the scalings of the family. -/
def scaledPieceMap (r : StripRep d X) (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (τ : ℝ) :
    TriangleW d →L[ℝ] TriangleE d :=
  triangleFieldMap d (frameStructure (scaledTriangleRep r K τ) (FarFloer.Signs.scaledFamily τ K))
    (scaledTriangleRep r K τ).potential

/-- The maps of the square of scalings of a piece. -/
def pieceMap (r : StripRep d X) (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
    (G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (z : ℝ × ℝ) :
    TriangleW d →L[ℝ] TriangleE d :=
  triangleFieldMap d (fun p => pieceFamily r K G (z.1, p)) (pieceSquare r K G z)

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
  {Tα Tβ Tγ : Set X} {x y v : X} {r : StripRep d X}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {ψ : FloerAnalysis.TriangleClass Tα Tβ Tγ x y v} {F : FramedTriple (d := d) Tα Tβ Tγ} {k : ℤ}
  {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

variable (hK : IsSettledTriangleFamily Tα Tβ Tγ K) (hr : IsOverTriangle r K ψ)
  (hG : IsTriangleGauge F (scaledTriangleRep r K 0) x y v k G)
include hK hr hG

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] hG in
/-- At the parameter one the term of the scaled representative in the gauge is the term of the
piece. -/
theorem pieceTerm_scaled_one {p : ℝ × ℝ} (hp : p ∈ triangleStrip) :
    pieceTerm (scaledTriangleRep r K 1) (FarFloer.Signs.scaledFamily 1 K) G p =
      pieceTerm r K G p := by
  have h1 : frameStructure (scaledTriangleRep r K 1) (FarFloer.Signs.scaledFamily 1 K) p =
      frameStructure r K p := hK.frameStructure_scaled_one r hp
  simp only [pieceTerm, triangleGaugedTerm, h1,
    scaledTriangleRep_potential_of_eq (hK.frameStructure_scaled_one r hp)
      (hK.frameStructure_mul_self hr hp)]

/-- At the parameter one the terms of the square are that of the piece. -/
theorem pieceSquare_one (l : ℝ) {p : ℝ × ℝ} (hp : p ∈ triangleStrip) :
    pieceSquare r K G (1, l) p = pieceTerm r K G p := by
  simp only [pieceSquare, Pi.add_apply, Pi.smul_apply]
  rw [scaledTerm_one (isFramedStrip_piece hK hr hG) (puncturedStrip_zero.symm ▸ hp),
    pieceTerm_scaled_one hK hr hp]
  module

/-- **The framed strips of the square.** -/
theorem isFramedStrip_pieceSquare {z : ℝ × ℝ} (hz : z.1 ∈ Icc (0 : ℝ) 1) :
    Punctured.IsFramedStrip ({0} : Finset ℝ) (scaledFamily (pieceFamily r K G) z.1)
      (pieceSquare r K G z) (shiftEnd k (F.ac.angle v)) (F.ab.angle x) fun _ => F.bc.angle y := by
  have hKτ := hK.scaled hz
  have hrτ := hK.isOverTriangle_scaled hr hz
  have hGτ := isTriangleGauge_scaled hG z.1
  refine isFramedStrip_combination isSpaced_zero
    (isFramedStrip_scaled (isFramedStrip_piece hK hr hG) isSpaced_zero hz)
    (isFramedStrip_piece hKτ hrτ hGτ) (fun p hp => ?_) (sub_add_cancel 1 z.2)
  have hp' : p ∈ triangleStrip := (Set.ext_iff.1 puncturedStrip_zero p).1 hp
  rw [pieceFamily_one hKτ hrτ hGτ hp', scaledFamily, mul_one,
    pieceFamily_eq_scaled hK hr hG hz hp']

/-- **The coefficient fields of the square.** -/
theorem isTriangleField_pieceSquare {z : ℝ × ℝ}
    (hz : z.1 ∈ Icc (0 : ℝ) 1) :
    IsTriangleField (fun p => pieceFamily r K G (z.1, p)) (pieceSquare r K G z) := by
  have hKτ := hK.scaled hz
  have hrτ := hK.isOverTriangle_scaled hr hz
  have hGτ := isTriangleGauge_scaled hG z.1
  have e : ∀ p ∈ triangleStrip, pieceFamily r K G (z.1, p) = triangleGaugedLead
      (frameStructure (scaledTriangleRep r K z.1) (FarFloer.Signs.scaledFamily z.1 K)) G p :=
    fun p hp => pieceFamily_eq_scaled hK hr hG hz hp
  have e1 : ∀ p ∈ triangleStrip,
      pieceFamily r K G (1, p) = triangleGaugedLead (frameStructure r K) G p :=
    fun p hp => pieceFamily_one hK hr hG hp
  have hcorner : ∀ {q : ℝ × ℝ}, q ∈ strip → (1 : ℝ) ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * q.2 →
      cornerPoint q ∈ triangleStrip := fun {q} hq hT => by
    simp at hT
    exact (cornerPoint_mem hq (by linarith)).1
  have hsq : ∀ σ ∈ ({1, z.1} : Set ℝ), ∀ p ∈ triangleStrip, ∀ u,
      pieceFamily r K G (σ, p) (pieceFamily r K G (σ, p) u) = -u := fun σ hσ p hp => by
    refine (isFramedStrip_piece hK hr hG).sq σ ?_ p ((Set.ext_iff.1 puncturedStrip_zero p).2 hp)
    rcases hσ with rfl | rfl
    exacts [right_mem_Icc.2 zero_le_one, hz]
  have hKs : ∀ σ ∈ ({1, z.1} : Set ℝ),
      ContDiffOn ℝ ∞ (fun p => pieceFamily r K G (σ, p)) triangleStrip := by
    rintro σ (rfl | rfl)
    exacts [(hK.contDiffOn_gaugedLead hr hG).congr e1,
      (hKτ.contDiffOn_gaugedLead hrτ hGτ).congr e]
  obtain ⟨hA, aA, hAc⟩ := exists_endLimit_pieceLead hKτ hrτ hGτ
  obtain ⟨-, a₁, h₁⟩ := exists_endLimit_pieceLead hK hr hG
  have hτc : EndLimit (fun q => pieceFamily r K G (z.1, cornerPoint q)) aA (-1) :=
    hAc.congr (T₀ := 1) fun q hq hT => e _ (hcorner hq hT)
  have h₁c : EndLimit (fun q => pieceFamily r K G (1, cornerPoint q)) a₁ (-1) :=
    h₁.congr (T₀ := 1) fun q hq hT => e1 _ (hcorner hq hT)
  refine isTriangleField_of_endLimits (hKs z.1 (by simp)) ?_ (fun p hp => hsq z.1 (by simp) p hp)
    ?_ (fun σ => ?_) ?_
  · exact ((contDiffOn_scaledTerm_zero hKs (contDiffOn_pieceTerm hK hr hG)).const_smul
      (1 - z.2)).add ((contDiffOn_pieceTerm hKτ hrτ hGτ).const_smul z.2)
  · obtain ⟨c, hc⟩ := hKτ.exists_edge_bound_gauged hrτ hGτ
    exact ⟨c, fun p hp he u => by rw [e p hp]; exact hc p hp he u⟩
  · obtain ⟨a, ha⟩ := hA σ
    obtain ⟨b, hb⟩ := exists_endLimit_pieceTerm hK hr hG σ
    obtain ⟨b', hb'⟩ := exists_endLimit_pieceTerm hKτ hrτ hGτ σ
    exact ⟨a, _, ha.congr (T₀ := 1) fun p hp hT => e p (mem_triangleStrip_of_far hp hT),
      ((endLimit_scaledTerm (K := pieceFamily r K G) (τ := z.1) hb).comp_contDiff
        (Φ := fun u => (1 - z.2) • u) (contDiff_id.const_smul _)).add
          (hb'.comp_contDiff (Φ := fun u => z.2 • u) (contDiff_id.const_smul _))⟩
  · have hb : EndLimit (cornerField (fun p => pieceFamily r K G (1, p)) (pieceTerm r K G))
        (fun _ => diagI (F.bc.angle y)) (-1) :=
      (hK.endLimit_cornerField_gauged hr hG).congr (T₀ := 1) fun q hq hT => by
        simp only [cornerField, e1 _ (hcorner hq hT)]
    refine ⟨aA, _, hτc, ((((endLimit_cornerField_scaledTerm hsq h₁c hτc hb).comp_contDiff
      (Φ := fun u => (1 - z.2) • u) (contDiff_id.const_smul _)).add
        ((hKτ.endLimit_cornerField_gauged hrτ hGτ).comp_contDiff (Φ := fun u => z.2 • u)
          (contDiff_id.const_smul _))).congr (T₀ := 1) fun q hq hT => ?_)⟩
    simp only [cornerField, pieceSquare, Pi.add_apply, Pi.smul_apply,
      ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul, e _ (hcorner hq hT)]

/-- **The maps of the square are lead maps of their fields.** -/
theorem isLeadMap_pieceMap {z : ℝ × ℝ} (hz : z.1 ∈ Icc (0 : ℝ) 1) :
    IsLeadMap (fun p => pieceFamily r K G (z.1, p)) (pieceSquare r K G z) (pieceMap r K G z) :=
  fun η => (isTriangleField_pieceSquare hK hr hG hz).coeFn_triangleFieldMap η

/-- **The maps of the square are Fredholm.** -/
theorem isFredholm_pieceMap {z : ℝ × ℝ} (hz : z.1 ∈ Icc (0 : ℝ) 1) :
    IsFredholm (pieceMap r K G z) := by
  obtain ⟨hxI, hyI, hvI⟩ := mem_inter_of_isOverTriangle hr
  refine ((isFramedStrip_pieceSquare hK hr hG hz).isFredholm_index isSpaced_zero two_lt_four
    four_ne_top (isGeneric_shiftEnd k (F.ac.isGeneric v hvI)) (F.ab.isGeneric x hxI)
    (fun _ => F.bc.isGeneric y hyI) fun η => ?_).1
  filter_upwards [isLeadMap_pieceMap hK hr hG hz η] with p hp
  simpa [scaledFamily] using hp

/-- **The maps of the square realise the operators of their fields.** -/
theorem realises_pieceMap {z : ℝ × ℝ} (hz : z.1 ∈ Icc (0 : ℝ) 1) :
    (triangleSpaces d).Realises
      (triangleFieldOperator (fun p => pieceFamily r K G (z.1, p)) (pieceSquare r K G z))
      (pieceMap r K G z) :=
  (isTriangleField_pieceSquare hK hr hG hz).realises_triangleFieldMap
    (isFredholm_pieceMap hK hr hG hz)

/-- The map is affine in the height. -/
theorem pieceMap_eq_combination {z : ℝ × ℝ} (hz : z.1 ∈ Icc (0 : ℝ) 1) :
    pieceMap r K G z = (1 - z.2) • pieceMap r K G (z.1, 0) + z.2 • pieceMap r K G (z.1, 1) := by
  refine ContinuousLinearMap.ext fun η => Lp.ext ?_
  filter_upwards [isLeadMap_pieceMap hK hr hG hz η,
    isLeadMap_pieceMap hK hr hG (z := (z.1, 0)) hz η,
    isLeadMap_pieceMap hK hr hG (z := (z.1, 1)) hz η,
    Lp.coeFn_add ((1 - z.2) • pieceMap r K G (z.1, 0) η) (z.2 • pieceMap r K G (z.1, 1) η),
    Lp.coeFn_smul (1 - z.2) (pieceMap r K G (z.1, 0) η),
    Lp.coeFn_smul z.2 (pieceMap r K G (z.1, 1) η)] with p h h₁ h₂ h₃ h₄ h₅
  simp only [h, add_apply, smul_apply, h₃, Pi.add_apply, h₄, h₅, Pi.smul_apply, h₁, h₂,
    pieceSquare]
  module

/-- **At height zero the maps are continuous** in the parameter. -/
theorem continuousOn_pieceMap_zero :
    ContinuousOn (fun τ => pieceMap r K G (τ, 0)) (Icc 0 1) := by
  have hP := isFramedStrip_piece hK hr hG
  obtain ⟨M, hM0, hM⟩ := exists_scaledTerm_sub_le hP isSpaced_zero
  intro τ hτ
  refine (Metric.tendsto_nhds (α := TriangleW d →L[ℝ] TriangleE d)).2 fun ε hε => ?_
  obtain ⟨δ, hδ, hclose⟩ := exists_close_family hP isSpaced_zero
    (show 0 < ε / (2 * (M + 1)) by positivity)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds τ hδ)]
    with τ' hτ' hd
  have hle : ‖pieceMap r K G (τ', 0) - pieceMap r K G (τ, 0)‖ ≤
      (M + 1) * (ε / (2 * (M + 1))) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η => ?_
    refine Lp.norm_le_mul_norm_of_ae_le_mul (g := (η :
      Lp (TR.Jet d) 4 (puncturedMeasure ({0} : Finset ℝ)))) ?_
    rw [sub_apply]
    filter_upwards [Lp.coeFn_sub (pieceMap r K G (τ', 0) η) (pieceMap r K G (τ, 0) η),
      isLeadMap_pieceMap hK hr hG (z := (τ', 0)) hτ' η,
      isLeadMap_pieceMap hK hr hG (z := (τ, 0)) hτ η,
      Punctured.ae_mem_interior ({0} : Finset ℝ)] with p h₁ h₂ h₃ hp
    rw [h₁, Pi.sub_apply, h₂, h₃, add_sub_add_comm, add_sub_add_left_eq_sub, ← smul_sub,
      ← sub_apply, ← sub_apply]
    set j := ((η : Lp (TR.Jet d) 4 (puncturedMeasure ({0} : Finset ℝ))) p)
    have ha := hclose τ' hτ' τ hτ hd p (Punctured.interior_strip_subset hp)
    have hb := (hM τ' τ p hp).trans (mul_le_mul_of_nonneg_left ha hM0)
    have hsq : pieceSquare r K G (τ', 0) p - pieceSquare r K G (τ, 0) p =
        scaledTerm ({0} : Finset ℝ) (pieceFamily r K G) (pieceTerm r K G) τ' p -
          scaledTerm ({0} : Finset ℝ) (pieceFamily r K G) (pieceTerm r K G) τ p := by
      simp only [pieceSquare, Pi.add_apply, Pi.smul_apply]
      module
    have hj₁ : ‖j.1‖ ≤ ‖j‖ := norm_fst_le j
    have hj₂ : ‖j.2.2‖ ≤ ‖j‖ := (norm_snd_le j.2).trans (norm_snd_le j)
    have hs := (Punctured.scale_spec ({0} : Finset ℝ) p).1
    refine (norm_add_le _ _).trans ((add_le_add (b := ε / (2 * (M + 1)) * ‖j‖)
      (d := M * (ε / (2 * (M + 1))) * ‖j‖) ?_ ?_).trans_eq (by ring))
    · exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul ha hj₂ (norm_nonneg _) (by positivity))
    · rw [hsq, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
      refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hs.le).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul hb hj₁ (norm_nonneg _) (by positivity)
  refine ((dist_eq_norm (pieceMap r K G (τ', 0)) (pieceMap r K G (τ, 0))).trans_le hle).trans_lt ?_
  rw [show (M + 1) * (ε / (2 * (M + 1))) = ε / 2 by field_simp]
  exact half_lt_self hε

/-- **At height one the maps are those of the scaled representatives**, carried by the gauge. -/
theorem exists_pieceMap_conj (hF : F.ExtendsLocally) :
    ∃ (e : TriangleW d ≃L[ℝ] TriangleW d) (e' : TriangleE d ≃L[ℝ] TriangleE d),
      ∀ τ ∈ Icc (0 : ℝ) 1, pieceMap r K G (τ, 1) =
        (e'.symm : TriangleE d →L[ℝ] TriangleE d) ∘L scaledPieceMap r K τ ∘L
          (e : TriangleW d →L[ℝ] TriangleW d) := by
  have hr₀ := hK.isOverTriangle_scaled hr (left_mem_Icc.2 zero_le_one)
  obtain ⟨hGs, hGs'⟩ := hG.isScaledGauge hr₀ (isComplexFamily_scaledFamily_zero K)
  have hinv : ∀ p ∈ openStrip, ∀ w, Ring.inverse (G p) (G p w) = w ∧
      G p (Ring.inverse (G p) w) = w := fun p hp w =>
    ⟨DFunLike.congr_fun
        (Ring.inverse_mul_cancel _ (hG.isUnit (openStrip_subset_triangleStrip hp))) w,
      DFunLike.congr_fun
        (Ring.mul_inverse_cancel _ (hG.isUnit (openStrip_subset_triangleStrip hp))) w⟩
  obtain ⟨e, e', he, he'⟩ :=
    Punctured.exists_gaugeEquiv (p := 4) (hC := isSpaced_zero) hGs hGs' hinv
  set D := scaledPieceMap r K
  refine ⟨e, e', fun τ hτ => ?_⟩
  refine ContinuousLinearMap.ext fun η => ?_
  have hKτ := hK.scaled hτ
  have hrτ := hK.isOverTriangle_scaled hr hτ
  refine e'.injective (Lp.ext ?_)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, D, scaledPieceMap]
  filter_upwards [he' (pieceMap r K G (τ, 1) η),
    (hKτ.isTriangleField hrτ hF).coeFn_triangleFieldMap (e η), he η,
    isLeadMap_pieceMap hK hr hG (z := (τ, 1)) hτ η, ae_mem_openStrip] with p h₁ h₂ h₃ h₄ hp
  have hp' := openStrip_subset_triangleStrip hp
  rw [h₁, h₂, h₃, h₄]
  have hder : fderiv ℝ G p = fderivWithin ℝ G strip p :=
    (fderivWithin_of_mem_nhds (mem_of_superset (isOpen_openStrip.mem_nhds hp)
      fun q hq => (openStrip_subset_triangleStrip hq).1)).symm
  set η' := (η : Lp (TR.Jet d) 4 (puncturedMeasure ({0} : Finset ℝ))) p
  simp only [Punctured.gaugeField, CR.gaugeJet_apply, hder, pieceSquare, Pi.add_apply,
    Pi.smul_apply, pieceTerm, pieceFamily_eq_scaled hK hr hG hτ hp', triangleGaugedLead,
    triangleGaugedTerm, mul_apply_eq_comp, add_apply, smul_apply, map_add, map_smul, sub_self,
    zero_smul, one_smul, zero_add, (hinv p hp _).2, smul_add]
  abel

/-- **The maps of the scaled representatives are Fredholm.** -/
theorem isFredholm_scaledPieceMap (hF : F.ExtendsLocally) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    IsFredholm (scaledPieceMap r K τ) := by
  obtain ⟨e, e', he⟩ := exists_pieceMap_conj hK hr hG hF
  obtain ⟨h, -⟩ := FloerAnalysis.isFredholm_equiv_comp
    (isFredholm_pieceMap hK hr hG (z := (τ, 1)) hτ) e.symm e'
  have heq : (e' : TriangleE d →L[ℝ] TriangleE d) ∘L pieceMap r K G (τ, 1) ∘L
      (e.symm : TriangleW d →L[ℝ] TriangleW d) = scaledPieceMap r K τ := by
    ext η : 1
    simp [he τ hτ]
  rwa [heq] at h

/-- **The maps of the scaled representatives realise their operators.** -/
theorem realises_scaledPieceMap (hF : F.ExtendsLocally) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    (triangleSpaces d).Realises (triangleScalingOperator r K τ) (scaledPieceMap r K τ) :=
  ((hK.scaled hτ).isTriangleField (hK.isOverTriangle_scaled hr hτ) hF).realises_triangleFieldMap
    (isFredholm_scaledPieceMap hK hr hG hF hτ)

/-- **The maps of the scaled representatives are continuous** in the scaling: their structures
are those of the piece carried by the gauge, and their potentials move by the change of the
structure against a bounded weight. -/
theorem continuousOn_scaledPieceMap (hF : F.ExtendsLocally) :
    ContinuousOn (scaledPieceMap r K) (Icc 0 1) := by
  have hr₀ := hK.isOverTriangle_scaled hr (left_mem_Icc.2 zero_le_one)
  obtain ⟨hGs, l, hlu, hl⟩ := hG.exists_endLimit hr₀ (isComplexFamily_scaledFamily_zero K)
  obtain ⟨m₁, hu₁, hm₁⟩ := hGs (-1)
  obtain ⟨m₂, hu₂, hm₂⟩ := hGs 1
  obtain ⟨C, hC⟩ := exists_bound_triangle hG.contDiffOn.continuousOn hm₁ hm₂ hl
  obtain ⟨C', hC'⟩ := exists_bound_triangle
    (contDiffOn_inverse hG.contDiffOn fun _ hp => hG.isUnit hp).continuousOn
    (hm₁.inverse hu₁) (hm₂.inverse hu₂) (hl.inverse hlu)
  set A := frameStructure r K
  set At : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun τ =>
    frameStructure r (FarFloer.Signs.scaledFamily τ K) with hAtdef
  have hA : ∀ τ₀ ∈ Icc (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ τ in 𝓝[Icc 0 1] τ₀, ∀ p ∈ triangleStrip,
      ‖At τ p - At τ₀ p‖ ≤ ε := fun τ₀ hτ₀ ε hε => by
    obtain ⟨δ, hδ, hclose⟩ := exists_close_family (isFramedStrip_piece hK hr hG) isSpaced_zero
      (show 0 < ε / (|C| * |C'| + 1) by positivity)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds τ₀ hδ)]
      with τ hτ hd p hp
    have e : ∀ σ ∈ Icc (0 : ℝ) 1,
        At σ p = G p * pieceFamily r K G (σ, p) * Ring.inverse (G p) := fun σ hσ => by
      rw [pieceFamily_eq_scaled hK hr hG hσ hp]
      show frameStructure r (FarFloer.Signs.scaledFamily σ K) p = G p *
        (Ring.inverse (G p) * frameStructure r (FarFloer.Signs.scaledFamily σ K) p * G p) *
        Ring.inverse (G p)
      rw [← mul_assoc (G p), ← mul_assoc (G p), Ring.mul_inverse_cancel _ (hG.isUnit hp), one_mul,
        mul_assoc, Ring.mul_inverse_cancel _ (hG.isUnit hp), mul_one]
    rw [e τ hτ, e τ₀ hτ₀, ← sub_mul, ← mul_sub]
    refine ((norm_mul₃_le ..).trans (mul_le_mul (mul_le_mul ((hC p hp).trans (le_abs_self C))
      (hclose τ hτ τ₀ hτ₀ hd p ((Set.ext_iff.1 puncturedStrip_zero p).2 hp)) (norm_nonneg _)
      (abs_nonneg C)) ((hC' p hp).trans (le_abs_self C')) (norm_nonneg _) (by positivity))).trans ?_
    rw [mul_right_comm, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (abs_nonneg C) (abs_nonneg C')]
  -- the weight of the change of the potentials is bounded
  obtain ⟨M, hM⟩ : ∃ M, ∀ q ∈ strip, q.2 ≤ -1 →
      ‖(triangleWeight (cornerPoint q) : ℂ) / cornerDerivative q‖ ≤ M ∧
        ‖cornerField A r.potential q‖ ≤ M := by
    obtain ⟨c, -, hc, -⟩ := exists_endLimit_cornerFactor
    obtain ⟨b, hb⟩ := exists_endLimit_potential hr.2.2.2.2.2.2.2
      (contDiffOn_cornerRep_potential hr (hK.contDiffOn_frameStructure hr))
    have hsub : strip ∩ {q : ℝ × ℝ | q.2 ≤ -1} ⊆ {q | q.2 < 0} := fun q hq =>
      show q.2 < 0 by linarith [show q.2 ≤ -1 from hq.2]
    have hw : ContinuousOn triangleWeight triangleStrip := fun p hp =>
      (contDiffAt_triangleWeight hp.2).continuousAt.continuousWithinAt
    obtain ⟨M₁, hM₁⟩ := exists_bound_early
      ((Complex.continuous_ofReal.comp_continuousOn (hw.comp
        (contDiffOn_cornerPoint.continuousOn.mono hsub) fun q hq =>
          (cornerPoint_mem hq.1 (hsub hq)).1)).div
        (contDiffOn_cornerDerivative.continuousOn.mono hsub)
        fun q hq => cornerDerivative_ne_zero (hsub hq)) hc
    obtain ⟨M₂, hM₂⟩ := exists_bound_early (f := cornerField A r.potential)
      ((contDiffOn_cornerRep_potential hr (hK.contDiffOn_frameStructure hr)).continuousOn.mono
        fun q hq => ⟨hq.1, by simpa using hsub hq⟩) hb
    exact ⟨max M₁ M₂, fun q hq h => ⟨(hM₁ q hq h).trans (le_max_left _ _),
      (hM₂ q hq h).trans (le_max_right _ _)⟩⟩
  refine continuousOn_triangleFieldMap
    (fun τ hτ => (hK.scaled hτ).isTriangleField (hK.isOverTriangle_scaled hr hτ) hF) hA
    fun τ₀ hτ₀ ε hε => ?_
  filter_upwards [hA τ₀ hτ₀ (ε / (|M| * |M| + 1)) (by positivity)] with τ hτ p hp
  set q := cornerCoordinate p with hq
  set φ := Real.smoothTransition (-1 - q.2) with hφ
  set z := (starRingEnd ℂ (cornerDerivative q))⁻¹
  set P := scaleBy (starRingEnd ℂ (cornerDerivative q)) (A p) * r.potential p
  have hdiff : (scaledTriangleRep r K τ).potential p - (scaledTriangleRep r K τ₀).potential p =
      (φ * z.im) • ((At τ p - At τ₀ p) * P) := by
    show (r.potential p + φ • (scaleBy z (At τ p) * P - r.potential p)) -
      (r.potential p + φ • (scaleBy z (At τ₀ p) * P - r.potential p)) = _
    ext u : 1
    simp only [scaleBy, add_apply, sub_apply, smul_apply, mul_apply_eq_comp,
      ContinuousLinearMap.id_apply]
    module
  rw [hdiff, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  rcases le_or_gt (-1) q.2 with h | h
  · rw [hφ, Real.smoothTransition.zero_of_nonpos (by linarith)]
    simp [hε.le]
  have hs : p.1 < 1 / 2 := not_le.1 fun h' => absurd
    ((eventually_neg_one_le_snd_cornerCoordinate hp h').self_of_nhdsWithin hp) (not_le.2 h)
  obtain ⟨hw, hP⟩ := hM q (cornerCoordinate_mem hp hs).1 h.le
  rw [cornerField, hq, cornerPoint_cornerCoordinate hp hs, ← hq] at hP
  have hwz : |triangleWeight p| * |z.im| ≤ |M| := by
    refine (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm z) (abs_nonneg _)).trans ?_
    rw [norm_div, hq, cornerPoint_cornerCoordinate hp hs, ← hq, Complex.norm_real,
      Real.norm_eq_abs, div_eq_mul_inv] at hw
    simp only [z, norm_inv, Complex.norm_conj]
    exact hw.trans (le_abs_self M)
  have hφ1 : |φ| ≤ 1 := by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  calc |triangleWeight p| * (|φ| * |z.im| * ‖(At τ p - At τ₀ p) * P‖)
      ≤ |triangleWeight p| * (1 * |z.im| * (ε / (|M| * |M| + 1) * |M|)) := by
        gcongr
        exact (norm_mul_le _ _).trans (mul_le_mul (hτ p hp) (hP.trans (le_abs_self M))
          (norm_nonneg _) (by positivity))
    _ = |triangleWeight p| * |z.im| * (ε / (|M| * |M| + 1) * |M|) := by ring
    _ ≤ |M| * (ε / (|M| * |M| + 1) * |M|) := by gcongr
    _ ≤ ε := by
      rw [show |M| * (ε / (|M| * |M| + 1) * |M|) = ε * (|M| * |M|) / (|M| * |M| + 1) by ring,
        div_le_iff₀ (by positivity)]
      nlinarith

/-- **At height one the maps are continuous** in the parameter. -/
theorem continuousOn_pieceMap_scaled (hF : F.ExtendsLocally) :
    ContinuousOn (fun τ => pieceMap r K G (τ, 1)) (Icc 0 1) := by
  obtain ⟨e, e', he⟩ := exists_pieceMap_conj hK hr hG hF
  exact (continuousOn_const.clm_comp ((continuousOn_scaledPieceMap hK hr hG hF).clm_comp
    continuousOn_const)).congr he

/-- **Continuity** on the square. -/
theorem continuousOn_pieceMap (hF : F.ExtendsLocally) :
    ContinuousOn (pieceMap r K G) (Icc (0 : ℝ) 1 ×ˢ univ) :=
  (((continuousOn_const.sub continuous_snd.continuousOn).smul
    ((continuousOn_pieceMap_zero hK hr hG).comp continuous_fst.continuousOn
      fun _ h => h.1)).add (continuous_snd.continuousOn.smul
        ((continuousOn_pieceMap_scaled hK hr hG hF).comp continuous_fst.continuousOn
          fun _ h => h.1))).congr fun _ hz => pieceMap_eq_combination hK hr hG hz.1

end FloerTheory.RectangleSigns

end
