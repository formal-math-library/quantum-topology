/-
The sign of an isolated rectangle read at a nearby section with a nearby column.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Coordinates.Rigid
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.Laws
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.HeightReading
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexEnds.GluingData
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexLaw.SplicedConstant

/-!
# The piece of an isolated rectangle

The linearisation of an isolated rectangle in the height and the section is a bijection, so a
column near that of the height frames the linearisations at all decaying sections near that of a
reading.  Along the segment to such a section the sign of this column is constant, and at the
reading it is the sign of the rectangle.  So in a gauge along a cut off solution the column frames
the framed strip of the piece with the sign of the rectangle (Ozsváth and Szabó, proof of Theorem
8.16, with signs).

## Main results

* `FloerTheory.RectangleSigns.exists_rigidReading`: the reading of the piece of a rectangle.
* `FloerTheory.RectangleSigns.exists_rigidPiece_sign`: the sign at nearby sections and columns.
-/

open Set Metric Filter Topology MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open FloerAnalysis.Orientation FloerAnalysis.Punctured
open scoped Manifold ContDiff ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

section Column

variable {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- A column frames where with the operator it is a bijection. -/
theorem isFraming_column (L : W →L[ℝ] E) (ψ : E)
    (hb : Function.Bijective fun z : ℝ × W => L z.2 + z.1 • ψ) :
    Border.IsFraming (⟨1, 0, fun _ => ψ, fun _ => Fin.elim0, 0⟩ : Border W E) L
      ((⊤ : Submodule ℝ W) : Set W) (⊤ : Submodule ℝ E) (boundedForms W) := by
  set D : ℝ × W →L[ℝ] E := L.comp (ContinuousLinearMap.snd ℝ ℝ W) +
    (ContinuousLinearMap.fst ℝ ℝ W).smulRight ψ
  have e₁ : D.comp (ContinuousLinearMap.inr ℝ ℝ W) = L :=
    ContinuousLinearMap.ext fun w => by simp [D]
  have e₂ : D (1, 0) = ψ := by simp [D]
  have h := (isFraming_heightBorder_iff D).2
    (show Function.Bijective fun z => D z by simpa [D] using hb)
  rw [e₁] at h
  rwa [heightBorder, e₂] at h

/-- **Two columns** give one orientation where the first is a positive multiple of the second up
to the image. -/
theorem relSign_column (L : W →L[ℝ] E) {ψ ψ' : E} {w : W} {s : ℝ} (hw : L w + s • ψ' = ψ)
    (hs : 0 < s) (hb : Function.Bijective fun z : ℝ × W => L z.2 + z.1 • ψ)
    (hb' : Function.Bijective fun z : ℝ × W => L z.2 + z.1 • ψ') :
    relSign L ((⊤ : Submodule ℝ W) : Set W) (⊤ : Submodule ℝ E) (boundedForms W)
      (⟨1, 0, fun _ => ψ, fun _ => Fin.elim0, 0⟩ : Border W E)
      ⟨1, 0, fun _ => ψ', fun _ => Fin.elim0, 0⟩ = 1 := by
  have hlin := (banachRealisation_realises L).isLinearMap
  refine (Orientation.relSign_eq_sign_compMatrix hlin (isFraming_column L ψ hb)
    (isFraming_column L ψ' hb')).trans ?_
  have hu : ∀ (f : E) (y : Fin 0 → ℝ), ∃! x : W × (Fin 1 → ℝ), x.1 ∈ (univ : Set W) ∧
      Border.extend L (fun _ : Fin 1 => ψ') (fun _ => Fin.elim0)
        (0 : Matrix (Fin 0) (Fin 1) ℝ) x = (f, y) :=
    fun f => (isFraming_column L ψ' hb').2.2.2.2 f trivial
  have h0 : Border.solve L (univ : Set W) (fun _ : Fin 1 => ψ') (fun _ => Fin.elim0)
      (0 : Matrix (Fin 0) (Fin 1) ℝ) (ψ - ψ', ![]) = (w, fun _ => s - 1) := by
    refine Border.solve_eq (hu _ _) ⟨trivial, Prod.ext ?_ (funext fun i => i.elim0)⟩
    simp [Border.extend, ← hw, sub_smul, add_sub_assoc]
  have hM : Border.compMatrix L ((⊤ : Submodule ℝ W) : Set W) (fun _ : Fin 1 => ψ)
      (fun _ : Fin 1 => ψ') (fun _ => Fin.elim0) (fun _ => Fin.elim0)
      (0 : Matrix (Fin 0) (Fin 1) ℝ) 0 =
      Matrix.fromBlocks (Matrix.of fun _ _ => s) 0 0 1 := by
    ext l k
    rcases k with j | i
    · obtain rfl : j = 0 := Subsingleton.elim j 0
      rcases l with j' | i'
      · simp [Border.compMatrix, h0, Subsingleton.elim _ (0 : Fin 1)]
      · exact i'.elim0
    · exact i.elim0
  rw [hM]
  simp [hs]

/-- **Columns near that of a bijection** frame the operators near its part in `W`, and on that
part they give the orientation of the height. -/
theorem exists_column_near [CompleteSpace W] [CompleteSpace E] {D₀ : ℝ × W →L[ℝ] E}
    (hb : Function.Bijective D₀) :
    ∃ η > 0, ∀ (L : W →L[ℝ] E) (ψ : E), ‖L - D₀.comp (ContinuousLinearMap.inr ℝ ℝ W)‖ ≤ η →
      ‖ψ - D₀ (1, 0)‖ ≤ η →
      Function.Bijective (fun z : ℝ × W => L z.2 + z.1 • ψ) ∧
      (L = D₀.comp (ContinuousLinearMap.inr ℝ ℝ W) →
        relSign L ((⊤ : Submodule ℝ W) : Set W) (⊤ : Submodule ℝ E) (boundedForms W)
          (heightBorder D₀) ⟨1, 0, fun _ => ψ, fun _ => Fin.elim0, 0⟩ = 1) := by
  set e := ContinuousLinearEquiv.ofBijective D₀ (LinearMap.ker_eq_bot.2 hb.1)
    (LinearMap.range_eq_top.2 hb.2)
  set Mi := ‖(e.symm : E →L[ℝ] ℝ × W)‖
  refine ⟨1 / (4 * (Mi + 1)), by positivity, fun L ψ hL hψ => ?_⟩
  set η := 1 / (4 * (Mi + 1))
  have hη : η * (4 * (Mi + 1)) = 1 := div_mul_cancel₀ _ (by positivity)
  set Dd : ℝ × W →L[ℝ] E :=
    (L - D₀.comp (ContinuousLinearMap.inr ℝ ℝ W)).comp (ContinuousLinearMap.snd ℝ ℝ W) +
      (ContinuousLinearMap.fst ℝ ℝ W).smulRight (ψ - D₀ (1, 0))
  have hDd : ‖Dd‖ ≤ 2 * η := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => by
    refine (norm_add_le _ _).trans ?_
    rw [two_mul, add_mul]
    refine add_le_add ?_ ?_
    · exact ((L - _).le_of_opNorm_le hL _).trans
        (mul_le_mul_of_nonneg_left (norm_snd_le z) (by positivity))
    · show ‖z.1 • (ψ - D₀ (1, 0))‖ ≤ _
      rw [norm_smul, mul_comm]
      exact mul_le_mul hψ (norm_fst_le z) (norm_nonneg _) (by positivity)
  have hadd : ∀ z : ℝ × W, e z + Dd z = L z.2 + z.1 • ψ := fun z => by
    show D₀ z + ((L z.2 - D₀ (0, z.2)) + z.1 • (ψ - D₀ (1, 0))) = _
    conv_lhs => arg 1; rw [← Prod.mk.eta (p := z), apply_height_add D₀ z.1 z.2]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, smul_sub]
    abel
  have hMi : 0 ≤ Mi := norm_nonneg _
  have hη₀ : 0 < η := by positivity
  obtain ⟨e', he', -⟩ := exists_equiv_of_norm_mul_le e Dd (by
    refine (mul_le_mul_of_nonneg_right hDd hMi).trans ?_
    linarith)
  have hbij : Function.Bijective fun z : ℝ × W => L z.2 + z.1 • ψ := by
    have h := e'.bijective
    rwa [show (e' : ℝ × W → E) = fun z => L z.2 + z.1 • ψ from
      funext fun z => (he' z).trans (hadd z)] at h
  refine ⟨hbij, fun hLe => ?_⟩
  subst hLe
  set z := e.symm (ψ - D₀ (1, 0))
  have hz : D₀ z = ψ - D₀ (1, 0) := e.apply_symm_apply _
  have hs : 0 < 1 + z.1 := by
    have h₁ : ‖z.1‖ ≤ Mi * η := (norm_fst_le z).trans
      (((e.symm : E →L[ℝ] ℝ × W).le_opNorm _).trans (mul_le_mul_of_nonneg_left hψ hMi))
    rw [Real.norm_eq_abs] at h₁
    linarith [(abs_le.1 h₁).1]
  have hb₀ : Function.Bijective fun z : ℝ × W =>
      D₀.comp (ContinuousLinearMap.inr ℝ ℝ W) z.2 + z.1 • D₀ (1, 0) := by
    rwa [show (fun z : ℝ × W =>
      D₀.comp (ContinuousLinearMap.inr ℝ ℝ W) z.2 + z.1 • D₀ (1, 0)) = D₀ from
      funext fun z => (apply_height_add D₀ z.1 z.2).symm]
  refine relSign_column _ (w := -((1 + z.1)⁻¹ • z.2)) (s := (1 + z.1)⁻¹) ?_ (inv_pos.2 hs)
    hb₀ hbij
  have e₁ := (apply_height_add D₀ z.1 z.2).symm.trans hz
  rw [eq_add_of_sub_eq e₁.symm, map_neg, map_smul, add_assoc, smul_add, neg_add_cancel_left,
    show z.1 • D₀ (1, 0) + D₀ (1, 0) = (1 + z.1) • D₀ (1, 0) by module, smul_smul,
    inv_mul_cancel₀ hs.ne', one_smul]

end Column

section Reading

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c e : Fin d → Circle → S} {J : RectangleFields S d}

/-- **The reading of the piece of a rectangle**: a zero of the equation of nearby heights with a
bijective derivative, on the strip with the punctures of the rectangle. -/
theorem exists_rigidReading {x y z v : SymmetricProductSpace S d}
    {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hsm : IsSmoothRectangle (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) (torus fun k => range (e k)) J x y z v q.1 q.2)
    {h c₀ ρ R : ℝ} (hh : 1 / 5 ≤ h)
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace S d)}
    (hc : IsRectangleChart (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) (torus fun k => range (e k)) h x y z v Φ Ψ V W ρ R)
    (hq : q.1 = h + c₀) (hc₀ : |c₀| < bandRadius h) {C₀ : Finset ℝ} {hC : IsSpaced C₀}
    (hC₀ : C₀ = {0, h}) {ξ : PuncturedSections d hC 4}
    (hs : IsBandSection h Φ ρ c₀ (rep ξ) q.2)
    (hzero : heightMap (heightLead h Φ J) (heightZero h Φ J) (deriv (rectangleBandWeight h))
      (c₀, ξ) = 0)
    (hb : Function.Bijective (fderiv ℝ (heightMap (hC := hC) (p := 4) (heightLead h Φ J)
      (heightZero h Φ J) (deriv (rectangleBandWeight h))) (c₀, ξ))) :
    ∃ ξ' : RectangleW d hh, rep ξ' = rep ξ ∧ IsBandSection h Φ ρ c₀ (rep ξ') q.2 ∧
      IsRectangleReading a b c e J q hh Φ Ψ c₀ ξ' ∧
      Function.Bijective (heightLinearization J hh Φ c₀ ξ') := by
  subst hC₀
  refine ⟨ξ, rfl, hs, ⟨x, y, z, v, V, W, ρ, R, hsm, hc, hq, hc₀, hs,
    (rectangleEquation_eq_heightMap _).trans hzero⟩,
    ((bijective_fderiv_heightMap_iff c₀ ξ).1 hb).comp ⟨fun u u' hu => ?_, fun u => ?_⟩⟩
  · exact Prod.ext (congrArg (fun r => r.1.2) hu :) (congrArg Prod.snd hu :)
  · exact ⟨(u.1.2, u.2), Prod.ext (Prod.ext (Subsingleton.elim _ _) rfl) rfl⟩

end Reading

section Border

variable {d : ℕ} {h δ : ℝ} {hh : 1 / 5 ≤ h}

/-- A column moved to the height of the rectangle and read in a gauge. -/
theorem gaugeBorder_moveBorder_bandBack_column (hδ : |δ| < bandRadius h) (hH : 1 / 5 ≤ h + δ)
    {G : ℝ × ℝ → RealLinearMaps d} (hG : IsInvertibleGauge (h + δ) G) (ψ : RectangleE d h) :
    gaugeBorder hH hG (moveBorder (isHeightMove_bandBack hh hδ) hH hh
        ⟨1, 0, fun _ => ψ, fun _ => Fin.elim0, 0⟩) =
      ⟨1, 0, fun _ => (gaugeFields hH hG).symm
        ((moveFields (isHeightMove_band hh hδ) hh hH).symm ψ), fun _ => Fin.elim0, 0⟩ := by
  refine (congrArg (gaugeBorder hH hG) (moveBorder_bandBack_eq_push hδ hH
    (⟨1, 0, fun _ => ψ, fun _ => Fin.elim0, 0⟩ : RectangleBorder d hh))).trans ?_
  rfl

end Border

open FloerAnalysis.MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
  {P₀ : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P₀ m))
  {σ : Fin 4 → ℝ → ℝ} {J : RectangleFields D.Surface D.d}
  (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P₀ σ J)
  {x y z v : SymmetricProductSpace D.Surface D.d}
  {M : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))}
  (hS : IsRectangleSpace (D.curve i) (D.curve j) (D.curve l) (D.curve o) J x y z v M)
  (hM : ∀ q ∈ M, 1 / 5 ≤ q.1)
  {F : FramedQuadruple (d := D.d) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))} (hF : F.ExtendsLocally)
  {sgn : (Fin 4 → Fin D.d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → RealLinearMaps D.d) → RectangleBorder D.d hH → ℤ}
  (hsgn : ∀ k, IsRectangleSignSystem (F.angles x y z v k) (sgn (F.angles x y z v k)))
  (hx : x ∈ torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve j))
  (hy : y ∈ torus (range ∘ D.curve j) ∩ torus (range ∘ D.curve l))
  (hz : z ∈ torus (range ∘ D.curve l) ∩ torus (range ∘ D.curve o))
  (hv : v ∈ torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve o))
  {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} (hq : q ∈ M) {h c₀ : ℝ}
  {hh : 1 / 5 ≤ h} {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
  (hc : IsRectangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) h x y z v Φ Ψ V W ρ R)
  {ξ₀ : RectangleW D.d hh}
  (hr : IsRectangleReading (D.curve i) (D.curve j) (D.curve l) (D.curve o) J q hh Φ Ψ c₀ ξ₀)
  (hs : IsBandSection h Φ ρ c₀ (rep ξ₀) q.2)

include hP hJ hS hc in
/-- A framing column of a gauged reading in the frame, with the value of the reading. -/
theorem IsGaugedReading.column_framed {δ : ℝ} {ξ : RectangleW D.d hh}
    (hξ : IsDecayingSection hh ρ ξ) {k : ℤ} {G : ℝ × ℝ → RealLinearMaps D.d}
    (hG : IsGaugedReading F x y z v hh Φ δ ξ k G) (hF : F.ExtendsLocally) {colb : RectangleE D.d h}
    (hb : IsRectangleFraming ⟨1, 0, fun _ => colb, fun _ => Fin.elim0, 0⟩
      (sliceLinearization J hh Φ δ ξ)) :
    let f := rep ξ ∘ movePoint (bandBack h δ)
    let K₁ := gaugedStructure J (h + δ) (moveChart (bandBack h δ) Φ) f G
    let B₁ := gaugedTerm J (h + δ) (moveChart (bandBack h δ) Φ) f G
    let ψ := (gaugeFields hG.le_height hG.invertible).symm
      ((moveFields (isHeightMove_band hh hG.abs_lt) hh hG.le_height).symm colb)
    IsRectangleFraming ⟨1, 0, fun _ => ψ, fun _ => Fin.elim0, 0⟩
        (rectangleFramedMap hG.le_height K₁ B₁ 1) ∧
      gaugedBandSign J sgn hG ⟨1, 0, fun _ => colb, fun _ => Fin.elim0, 0⟩ =
        rectangleFramedSign hG.le_height (sgn (F.angles x y z v k) (h + δ) hG.le_height) K₁ B₁
          ⟨1, 0, fun _ => ψ, fun _ => Fin.elim0, 0⟩ := by
  intro f K₁ B₁ ψ
  have hbord :=
    gaugeBorder_moveBorder_bandBack_column (hh := hh) hG.abs_lt hG.le_height hG.invertible colb
  refine ⟨?_, congrArg (rectangleFramedSign hG.le_height
    (sgn (F.angles x y z v k) (h + δ) hG.le_height) K₁ B₁) hbord⟩
  have h₁ := (isRectangleFraming_gaugeBorder hG.le_height hG.invertible).2
    (hG.isFraming_moved Δ hP hJ hS hc hξ hF hb)
  rw [(hG.framed Δ hP hJ hS hc hξ hF).2.2.1, hbord] at h₁
  exact h₁

include hP hJ hS hF hc hsgn in
/-- **One sign along a segment of sections**: where a border frames at all convex combinations of
two decaying sections, their gauged readings give it one value. -/
theorem gaugedBandSign_eq_of_segment (hφ : ∀ k, IsGenericEnds (F.angles x y z v k)) {δ : ℝ}
    (hδ : |δ| < bandRadius h) (hH : 1 / 5 ≤ h + δ) {ξ ξ' : RectangleW D.d hh}
    (hξ : IsDecayingSection hh ρ ξ) (hξ' : IsDecayingSection hh ρ ξ') {b : RectangleBorder D.d hh}
    (hb : ∀ s ∈ Icc (0 : ℝ) 1,
      IsRectangleFraming b (sliceLinearization J hh Φ δ ((1 - s) • ξ + s • ξ')))
    {k k' : ℤ} {G G' : ℝ × ℝ → RealLinearMaps D.d}
    (hG : IsGaugedReading F x y z v hh Φ δ ξ k G)
    (hG' : IsGaugedReading F x y z v hh Φ δ ξ' k' G') :
    gaugedBandSign J sgn hG' b = gaugedBandSign J sgn hG b := by
  obtain ⟨r₀, hr₀, hle₀⟩ := hξ.norm_le
  obtain ⟨r₁, hr₁, hle₁⟩ := hξ'.norm_le
  set s : ℝ → ℝ := fun τ => (projIcc (0 : ℝ) 1 zero_le_one τ : ℝ)
  set ζ : ℝ → RectangleW D.d hh := fun τ => (1 - s τ) • ξ + s τ • ξ'
  have hsm : ∀ τ, s τ ∈ Icc (0 : ℝ) 1 := fun τ => (projIcc 0 1 zero_le_one τ).2
  have hsc : Continuous s := continuous_subtype_val.comp continuous_projIcc
  have hζc : Continuous ζ :=
    ((continuous_const.sub hsc).smul continuous_const).add (hsc.smul continuous_const)
  have hr' : max r₀ r₁ < ρ := max_lt hr₀ hr₁
  have hζle : ∀ τ p, ‖rep (ζ τ) p‖ ≤ max r₀ r₁ := fun τ p => by
    rw [map_add, map_smul, map_smul]
    exact mem_closedBall_zero_iff.1 (convex_closedBall (0 : Fin D.d → ℂ) (max r₀ r₁)
      (mem_closedBall_zero_iff.2 ((hle₀ p).trans (le_max_left _ _)))
      (mem_closedBall_zero_iff.2 ((hle₁ p).trans (le_max_right _ _)))
      (sub_nonneg.2 (hsm τ).2) (hsm τ).1 (sub_add_cancel _ _))
  have e0 : ζ 0 = ξ := by simp [ζ, s]
  have e1 : ζ 1 = ξ' := by simp [ζ, s]
  obtain ⟨r, hr'r, hrρ⟩ := exists_between hr'
  have hrpos : 0 < r := ((norm_nonneg _).trans (hle₀ (0, 0))).trans_lt
    ((le_max_left r₀ r₁).trans_lt hr'r)
  obtain ⟨kQ, Q, hQ⟩ := exists_commonFrame hF hh hc hrpos hrρ
  have hset : ∀ τ : ℝ, |δ| < bandRadius h ∧ 1 / 5 ≤ h + δ ∧ IsDecayingSection hh ρ (ζ τ) ∧
      ∀ p, ‖rep (ζ τ) p‖ ≤ max r₀ r₁ := fun τ =>
    ⟨hδ, hH, hξ.combination hξ' (hsm τ), hζle τ⟩
  have hDc : Continuous fun τ => sliceLinearization J hh Φ δ (ζ τ) :=
    continuous_sliceLinearization_path hS hc continuous_const hζc hr' fun τ => ⟨hδ, hζle τ⟩
  have h₀ : IsGaugedReading F x y z v hh Φ δ (ζ 0) k G := by rwa [e0]
  have h₁ : IsGaugedReading F x y z v hh Φ δ (ζ 1) k' G' := by rwa [e1]
  have h := hQ.gaugedBandSign_eq Δ hP hJ hS hF hc hr'r hrρ hset hsgn hφ continuous_const hζc hDc
    (fun τ _ => hb _ (hsm τ)) h₀ h₁
  simpa only [gaugedBandSign, e0, e1] using h

include Δ hij hjl hlo hio hP hJ hS hM hF hsgn hx hy hz hv hq hc hr hs in
/-- **The sign of the piece of an isolated rectangle.**  At decaying sections near that of a
bijective reading a column near that of the height frames, and in a gauge along such a section it
frames the framed strip with the sign of the rectangle. -/
theorem exists_rigidPiece_sign (hb : Function.Bijective (heightLinearization J hh Φ c₀ ξ₀)) :
    ∃ η > 0, ∀ colb : RectangleE D.d h,
      ‖colb - heightLinearization J hh Φ c₀ ξ₀ (1, 0)‖ ≤ η →
      ∀ ξ₁ : RectangleW D.d hh, IsDecayingSection hh ρ ξ₁ → ‖ξ₁ - ξ₀‖ ≤ η →
      IsRectangleFraming ⟨1, 0, fun _ => colb, fun _ => Fin.elim0, 0⟩
        (sliceLinearization J hh Φ c₀ ξ₁) ∧
      ∀ (k : ℤ) (G : ℝ × ℝ → RealLinearMaps D.d)
        (hG : IsGaugedReading F x y z v hh Φ c₀ ξ₁ k G),
        let f := rep ξ₁ ∘ movePoint (bandBack h c₀)
        let K₁ := gaugedStructure J (h + c₀) (moveChart (bandBack h c₀) Φ) f G
        let B₁ := gaugedTerm J (h + c₀) (moveChart (bandBack h c₀) Φ) f G
        let ψ := (gaugeFields hG.le_height hG.invertible).symm
          ((moveFields (isHeightMove_band hh hG.abs_lt) hh hG.le_height).symm colb)
        IsRectangleFraming ⟨1, 0, fun _ => ψ, fun _ => Fin.elim0, 0⟩
          (rectangleFramedMap hG.le_height K₁ B₁ 1) ∧
        rectangleFramedSign hG.le_height (sgn (F.angles x y z v k) (h + c₀) hG.le_height) K₁ B₁
            ⟨1, 0, fun _ => ψ, fun _ => Fin.elim0, 0⟩ =
          rigidRectangleSign (D.curve i) (D.curve j) (D.curve l) (D.curve o) J
            (rectangleOrientation J F sgn x y z v) q := by
  have hφ : ∀ k, IsGenericEnds (F.angles x y z v k) :=
    fun k => FramedQuadruple.isGenericEnds_angles F hx hy hz hv k
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hqh, hc₀, -⟩ := id hr
  have hH : 1 / 5 ≤ h + c₀ := hqh ▸ hM q hq
  obtain ⟨r₀, hr₀, hle₀⟩ := hs.exists_norm_le
  obtain ⟨V', W', ρ', R', -, -, hξ₀'⟩ := hS.isDecayingSection Δ hij hjl hlo hio hP hJ hq hr hH
  have hξ₀ : IsDecayingSection hh ρ ξ₀ := ⟨hξ₀'.smooth, ⟨r₀, hr₀, hle₀⟩, hξ₀'.decay⟩
  set L₀ := sliceLinearization J hh Φ c₀ ξ₀ with hL₀
  obtain ⟨η₀, hη₀, hnear⟩ := exists_column_near hb
  obtain ⟨η₁, hη₁, hball⟩ := Metric.mem_nhds_iff.1
    (((hS.continuousAt_slice hr).comp (f := fun u : RectangleW D.d hh => (c₀, u))
      (continuous_const.prodMk continuous_id).continuousAt).preimage_mem_nhds
      (closedBall_mem_nhds L₀ hη₀))
  refine ⟨min η₀ (η₁ / 2), lt_min hη₀ (half_pos hη₁), fun colb hcol ξ₁ hξ₁ hdist => ?_⟩
  set bc : RectangleBorder D.d hh := ⟨1, 0, fun _ => colb, fun _ => Fin.elim0, 0⟩
  have hfr : ∀ s ∈ Icc (0 : ℝ) 1,
      IsRectangleFraming bc (sliceLinearization J hh Φ c₀ ((1 - s) • ξ₀ + s • ξ₁)) := fun s hs => by
    refine isFraming_column _ _ (hnear _ _ ?_ (hcol.trans (min_le_left _ _))).1
    have hm : (1 - s) • ξ₀ + s • ξ₁ ∈ ball ξ₀ η₁ := by
      rw [mem_ball_iff_norm, show (1 - s) • ξ₀ + s • ξ₁ - ξ₀ = s • (ξ₁ - ξ₀) by module, norm_smul,
        Real.norm_of_nonneg hs.1]
      exact ((mul_le_of_le_one_left (norm_nonneg _) hs.2).trans
        (hdist.trans (min_le_right _ _))).trans_lt (half_lt_self hη₁)
    have hd : dist (sliceLinearization J hh Φ c₀ ((1 - s) • ξ₀ + s • ξ₁)) L₀ ≤ η₀ := hball hm
    exact le_of_eq_of_le
      (dist_eq_norm (sliceLinearization J hh Φ c₀ ((1 - s) • ξ₀ + s • ξ₁)) L₀).symm hd
  have hf₀ : IsRectangleFraming bc L₀ := by
    simpa only [sub_zero, one_smul, zero_smul, add_zero] using hfr 0 (left_mem_Icc.2 zero_le_one)
  have hf₁ : IsRectangleFraming bc (sliceLinearization J hh Φ c₀ ξ₁) := by
    simpa only [sub_self, zero_smul, one_smul, zero_add] using hfr 1 (right_mem_Icc.2 zero_le_one)
  refine ⟨hf₁, fun k G hG => ?_⟩
  obtain ⟨hframed, hval⟩ := hG.column_framed Δ hP hJ hS hc (sgn := sgn) hξ₁ hF hf₁
  refine ⟨hframed, hval.symm.trans ?_⟩
  obtain ⟨k₀, G₀, hG₀⟩ :
      ∃ k₀ G₀, IsGaugedReading F x y z v hh Φ c₀ ξ₀ k₀ G₀ := by
    obtain ⟨_, _, _, _, k₀, G₀, -, -, hG₀⟩ :=
      hS.exists_gaugedReading Δ hij hjl hlo hio hP hJ hM hF hq hr
    exact ⟨k₀, G₀, hG₀⟩
  have ho := hS.isRectangleOrientation_rectangleOrientation Δ hij hjl hlo hio hP hJ hM hF hsgn
    hx hy hz hv
  have hfh : IsRectangleFraming (heightBorder (heightLinearization J hh Φ c₀ ξ₀)) L₀ :=
    (isFraming_heightBorder_iff _).2 hb
  have hsame := (hnear L₀ colb (ContinuousLinearMap.opNorm_le_bound _ hη₀.le fun u => by
    rw [hL₀, sliceLinearization, sub_self, zero_apply, norm_zero]
    exact mul_nonneg hη₀.le (norm_nonneg u)) (hcol.trans (min_le_left _ _))).2 rfl
  rw [gaugedBandSign_eq_of_segment Δ hP hJ hS hF hsgn hc hφ hc₀ hH hξ₀ hξ₁ hfr hG₀ hG,
    (ho.rigidRectangleSign_eq hq hr hb).1,
    hG₀.rectangleOrientation_eq Δ hP hJ hS hF hc hξ₀ hsgn hφ hfh,
    hG₀.mul_relSign Δ hP hJ hS hc hξ₀ (hsgn k₀) (hφ k₀) hF hfh hf₀, hsame, mul_one]

end FloerTheory.RectangleSigns

end
