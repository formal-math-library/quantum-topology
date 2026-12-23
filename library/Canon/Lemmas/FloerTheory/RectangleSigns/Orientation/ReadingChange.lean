/-
Two readings of a rectangle.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.ChartSign
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.HeightReading

/-!
# Two readings of a rectangle

Seen at the height of the rectangle two readings differ by a change of the chart family.  So their
derivatives in the height and the section correspond with the factor one, and the orientation has
one value at borders carried along.

## Main results

* `FloerTheory.RectangleSigns.IsRectangleSpace.exists_readingCorrespondence`: **the correspondence
  of two readings**.
-/

open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open FloerAnalysis.Orientation
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

section Algebra

variable {W E W' E' WA EA WB EB : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W'] [NormedSpace ℝ W']
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup WA] [NormedSpace ℝ WA]
  [NormedAddCommGroup EA] [NormedSpace ℝ EA] [NormedAddCommGroup WB] [NormedSpace ℝ WB]
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] {D : ℝ × W →L[ℝ] E} {D' : ℝ × W' →L[ℝ] E'}
  {DA : ℝ × WA →L[ℝ] EA} {DB : ℝ × WB →L[ℝ] EB} (PA : W ≃L[ℝ] WA) (QA : E ≃L[ℝ] EA)
  (PC : WA ≃L[ℝ] WB) (QC : EA ≃L[ℝ] EB) (PB : W' ≃L[ℝ] WB) (QB : E' ≃L[ℝ] EB) {wA : WA} {wB : WB}

/-- Two columns joined by a conjugation are a column. -/
theorem correspondence_comp (hA : ∀ t η, QA (D (t, η)) = DA (t, PA η + t • wA))
    (hC : ∀ t ζ, QC (DA (t, ζ)) = DB (t, PC ζ))
    (hB : ∀ t η, QB (D' (t, η)) = DB (t, PB η + t • wB)) (t : ℝ) (η : W) :
    ((QA.trans QC).trans QB.symm) (D (t, η)) =
      D' (t, ((PA.trans PC).trans PB.symm) η + t • PB.symm (PC wA - wB)) := by
  refine QB.injective ?_
  rw [hB]
  simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.apply_symm_apply, hA, hC,
    map_add, map_smul, smul_sub]
  abel_nf

/-- A border carried along the composition and read beside the second family. -/
theorem push_correspondence_comp (b : Border W E) :
    (operatorEquiv PB QB).push
        ((operatorEquiv ((PA.trans PC).trans PB.symm) ((QA.trans QC).trans QB.symm)).push b) =
      (operatorEquiv PC QC).push ((operatorEquiv PA QA).push b) :=
  (push_push _ _ (operatorEquiv (PA.trans PC) (QA.trans QC)) (fun w => by simp [operatorEquiv])
    (fun u => by simp [operatorEquiv]) b).trans
    (push_push _ _ (operatorEquiv (PA.trans PC) (QA.trans QC)) (fun w => by simp [operatorEquiv])
      (fun u => by simp [operatorEquiv]) b).symm

end Algebra

section Values

variable {d : ℕ} {h h' H : ℝ} {hh : 1 / 5 ≤ h} {hh' : 1 / 5 ≤ h'} {hH : 1 / 5 ≤ H}

/-- The values of a composition of two moves and a change between them. -/
theorem rep_trans_trans_symm {mA mB : ℝ × ℝ → ℝ × ℝ} {L : ℝ × ℝ → RealLinearMaps d}
    {PA : RectangleW d hh ≃L[ℝ] RectangleW d hH} {PC : RectangleW d hH ≃L[ℝ] RectangleW d hH}
    {PB : RectangleW d hh' ≃L[ℝ] RectangleW d hH}
    (hA : ∀ η p, Punctured.rep (PA η) p = Punctured.rep η (mA p))
    (hB : ∀ η p, Punctured.rep (PB η) p = Punctured.rep η (mB p))
    (hC : ∀ η, ∀ p ∈ interior strip, Punctured.rep (PC η) p = L p (Punctured.rep η p))
    (η : RectangleW d hh) {y : ℝ × ℝ} (hy : y ∈ interior strip) :
    Punctured.rep (((PA.trans PC).trans PB.symm) η) (mB y) = L y (Punctured.rep η (mA y)) := by
  rw [← hB, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.trans_apply, hC _ y hy, hA]

/-- The field of a change of charts is the derivative at the fixed point of the strip. -/
theorem fibreField_eq_fderiv {τ : (ℝ × ℝ) × (Fin d → ℂ) → Fin d → ℂ} {y : ℝ × ℝ}
    {u₀ : Fin d → ℂ} {f : (Fin d → ℂ) → Fin d → ℂ} (hτ : DifferentiableAt ℝ τ (y, u₀))
    (hf : (fun u => τ (y, u)) = f) :
    Punctured.fibreField τ (y, u₀) = fderiv ℝ f u₀ :=
  hf ▸ ((hτ.hasFDerivAt.comp u₀ (hasFDerivAt_prodMk_right y u₀)).fderiv).symm

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Ta Tb Tc Td : Set X} {x y z v : X} {ΦA ΦB : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {ΨA ΨB : (ℝ × ℝ) × X → Fin d → ℂ} {VA VB : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {WA WB : Set ((ℝ × ℝ) × X)} {ρA ρB RA RB : ℝ} {ξA ξB : RectangleW d hH}

/-- The values of the composition, as derivatives at fixed points of the strip. -/
theorem rep_readingChange (hcA : IsRectangleChart Ta Tb Tc Td H x y z v ΦA ΨA VA WA ρA RA)
    (hcB : IsRectangleChart Ta Tb Tc Td H x y z v ΦB ΨB VB WB ρB RB)
    (hξA : IsDecayingSection hH ρA ξA) (hξB : IsDecayingSection hH ρB ξB)
    (he : ∀ p ∈ rectangleStrip H, ΦA (p, Punctured.rep ξA p) = ΦB (p, Punctured.rep ξB p))
    {mA mB : ℝ × ℝ → ℝ × ℝ}
    {PA : RectangleW d hh ≃L[ℝ] RectangleW d hH} {PC : RectangleW d hH ≃L[ℝ] RectangleW d hH}
    {PB : RectangleW d hh' ≃L[ℝ] RectangleW d hH}
    (hA : ∀ η p, Punctured.rep (PA η) p = Punctured.rep η (mA p))
    (hB : ∀ η p, Punctured.rep (PB η) p = Punctured.rep η (mB p))
    (hC : ∀ η, ∀ p ∈ interior strip, Punctured.rep (PC η) p =
      Punctured.fibreField (GLUA.transition ΦA ΨB) (p, Punctured.rep ξA p) (Punctured.rep η p))
    (η : RectangleW d hh) {t : ℝ × ℝ} (ht : t ∈ interior strip) :
    Punctured.rep (((PA.trans PC).trans PB.symm) η) (mB t) =
      fderiv ℝ (fun u => ΨB (t, ΦA (t, u))) (Punctured.rep ξA t)
        (Punctured.rep η (mA t)) := by
  have hT := hcA.isBoundedChange hcB (by norm_num) (by norm_num) hξA.norm_le hξB.norm_le he
  have hd := ((GLUA.contDiffOn_transition hcA.isChartFamily hcB.isChartFamily).contDiffAt
    ((GLUA.isOpen_transitionDomain hcA.isChartFamily hcB.isChartFamily).mem_nhds
      (hT.mem t (Punctured.interior_strip_subset ht)))).differentiableAt (by simp)
  rw [rep_trans_trans_symm (L := fun p => Punctured.fibreField (GLUA.transition ΦA ΨB)
    (p, Punctured.rep ξA p)) hA hB hC η ht, fibreField_eq_fderiv hd rfl]
  rfl

end Values

section Multi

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
  (hφ : ∀ k, IsGenericEnds (F.angles x y z v k))
  {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} {h h' : ℝ}
  {hh : 1 / 5 ≤ h} {hh' : 1 / 5 ≤ h'}
  {Φ Φ' : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ Ψ' : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ} {δ δ' : ℝ}
  {ξ : RectangleW D.d hh} {ξ' : RectangleW D.d hh'}

include Δ hP hJ hS hF hsgn hφ in
/-- Two chart families at one height that read the values of two orientations: corresponding
borders have one value. -/
theorem push_value_eq {H : ℝ} {hH : 1 / 5 ≤ H}
    {ΦA ΦB : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {ΨA ΨB : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {VA VB : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {WA WB : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρA ρB RA RB : ℝ}
    (hcA : IsRectangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) H x y z v ΦA ΨA VA WA ρA RA)
    (hcB : IsRectangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) H x y z v ΦB ΨB VB WB ρB RB)
    {ξA ξB : RectangleW D.d hH} (hξA : IsDecayingSection hH ρA ξA)
    (hξB : IsDecayingSection hH ρB ξB)
    (he : ∀ p ∈ rectangleStrip H, ΦA (p, Punctured.rep ξA p) = ΦB (p, Punctured.rep ξB p))
    (PC : RectangleW D.d hH ≃L[ℝ] RectangleW D.d hH)
    (QC : RectangleE D.d H ≃L[ℝ] RectangleE D.d H)
    (hC : ∀ t η, QC (heightLinearization J hH ΦA 0 ξA (t, η)) =
      heightLinearization J hH ΦB 0 ξB (t, PC η))
    (hPC : ∀ η, ∀ p ∈ interior strip, Punctured.rep (PC η) p =
      Punctured.fibreField (GLUA.transition ΦA ΨB) (p, Punctured.rep ξA p) (Punctured.rep η p))
    (hQC : ∀ f, ⇑(QC f) =ᵐ[puncturedMeasure ({0, H} : Finset ℝ)] fun p =>
      Punctured.fibreField (GLUA.transition ΦA ΨB) (p, Punctured.rep ξA p) (f p))
    {b : RectangleBorder D.d hH} (hb : IsRectangleFraming b (sliceLinearization J hH ΦA 0 ξA))
    {vA vB : ℤ}
    (hvA : ∀ (k : ℤ) (G : ℝ × ℝ → RealLinearMaps D.d) (hi : IsInvertibleGauge H G),
      IsRectangleGauge F H ΦA x y z v k (Punctured.rep ξA) G →
        vA = gaugedSign J hH (sgn (F.angles x y z v k) H hH) ΦA (Punctured.rep ξA) hi b)
    (hvB : ∀ (k : ℤ) (G : ℝ × ℝ → RealLinearMaps D.d) (hi : IsInvertibleGauge H G),
      IsRectangleGauge F H ΦB x y z v k (Punctured.rep ξB) G →
        vB = gaugedSign J hH (sgn (F.angles x y z v k) H hH) ΦB (Punctured.rep ξB) hi
          ((operatorEquiv PC QC).push b)) :
    vB = vA := by
  obtain ⟨S₁, habA⟩ := hS.coeff x y z v H hH _ _ _ _ ρA RA hcA
  obtain ⟨S₂, habB⟩ := hS.coeff x y z v H hH _ _ _ _ ρB RB hcB
  have hU : ((0, 0) : EuclideanSpace ℝ (Fin 0) × ℝ) ∈ (univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ
      Ioo (-bandRadius H) (bandRadius H) :=
    have hr₀ := bandRadius_pos (show (0 : ℝ) < H by linarith)
    ⟨mem_univ _, neg_neg_iff_pos.2 hr₀, hr₀⟩
  obtain ⟨k, G, hG, hi⟩ := exists_invertibleGauge Δ hP hJ hF hcA hξA
  have hPQ : ∀ η, QC (sliceLinearization J hH ΦA 0 ξA η) =
      sliceLinearization J hH ΦB 0 ξB (PC η) := fun η => hC 0 η
  obtain ⟨G', hi', hG', hsame⟩ := IsRectangleGauge.exists_gaugedSign_change Δ hP hJ hF hcA hcB
    habA habB hU hξA hξB he PC QC hPQ hPC hQC hG hi ((hsgn k).1 _ hH) (hφ k)
  rw [hvA k G hi hG, hvB k G' hi' hG', hsame b hb]

include Δ hij hjl hlo hio hP hJ hS hM hF hsgn hφ in
/-- **The correspondence of two readings**: the derivatives correspond with the factor one, the
sections by the change of the chart families at corresponding points, and borders carried along
have one sign. -/
theorem IsRectangleSpace.exists_readingCorrespondence (hq : q ∈ M)
    (hr : IsRectangleReading (D.curve i) (D.curve j) (D.curve l) (D.curve o) J q hh Φ Ψ δ ξ)
    (hr' : IsRectangleReading (D.curve i) (D.curve j) (D.curve l) (D.curve o) J q hh' Φ' Ψ' δ'
      ξ') :
    ∃ (P : RectangleW D.d hh ≃L[ℝ] RectangleW D.d hh')
      (Q : RectangleE D.d h ≃L[ℝ] RectangleE D.d h') (w : RectangleW D.d hh'),
      (∀ t η, Q (heightLinearization J hh Φ δ ξ (t, η)) =
        heightLinearization J hh' Φ' δ' ξ' (t, P η + t • w)) ∧
      (∀ η, ∀ p ∈ interior strip, Punctured.rep (P η) p =
        fderiv ℝ (fun u => Ψ' (p, Φ (movePoint (bandBack h δ) (bandPoint h' δ' p), u)))
          (Punctured.rep ξ (movePoint (bandBack h δ) (bandPoint h' δ' p)))
          (Punctured.rep η (movePoint (bandBack h δ) (bandPoint h' δ' p)))) ∧
      ∀ b, IsRectangleFraming b (sliceLinearization J hh Φ δ ξ) →
        rectangleOrientation J F sgn x y z v h' hh' Φ' δ' ξ' ((operatorEquiv P Q).push b) =
          rectangleOrientation J F sgn x y z v h hh Φ δ ξ b := by
  obtain ⟨hH, hA, hB⟩ : 1 / 5 ≤ q.1 ∧ h + δ = q.1 ∧ h' + δ' = q.1 := by
    obtain ⟨_, _, _, _, _, _, _, _, -, -, e, -⟩ := id hr
    obtain ⟨_, _, _, _, _, _, _, _, -, -, e', -⟩ := id hr'
    exact ⟨hM q hq, e.symm, e'.symm⟩
  have hδ' : |δ'| < bandRadius h' := by
    obtain ⟨_, _, _, _, _, _, _, _, -, -, -, hd, -⟩ := id hr'
    exact hd
  obtain ⟨VA, WA, ρA, RA, ξA, PA, QA, wA, hcA, hξA, heA, hPA, hsA, h0A, hcorA, hsignA⟩ :=
    hS.exists_heightReading Δ hij hjl hlo hio hP hJ hF hsgn hφ hq hr hH hA
  obtain ⟨VB, WB, ρB, RB, ξB, PB, QB, wB, hcB, hξB, -, hPB, hsB, -, hcorB, hsignB⟩ :=
    hS.exists_heightReading Δ hij hjl hlo hio hP hJ hF hsgn hφ hq hr' hH hB
  obtain ⟨S₁, habA⟩ := hS.coeff x y z v q.1 hH _ _ _ _ ρA RA hcA
  obtain ⟨S₂, habB⟩ := hS.coeff x y z v q.1 hH _ _ _ _ ρB RB hcB
  have hU : ((0, 0) : EuclideanSpace ℝ (Fin 0) × ℝ) ∈ (univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ
      Ioo (-bandRadius q.1) (bandRadius q.1) :=
    have hr₀ := bandRadius_pos (show (0 : ℝ) < q.1 by linarith)
    ⟨mem_univ _, neg_neg_iff_pos.2 hr₀, hr₀⟩
  have he : ∀ p ∈ rectangleStrip q.1, moveChart (bandBack h δ) Φ (p, Punctured.rep ξA p) =
      moveChart (bandBack h' δ') Φ' (p, Punctured.rep ξB p) := fun p hp =>
    (hsA p hp).symm.trans (hsB p hp)
  obtain ⟨PC, QC, hC, hPC, hQC⟩ :=
    exists_chartConjugation hcA hcB habA habB hU hξA hξB he h0A
  have hcor := correspondence_comp PA QA PC QC PB QB hcorA hC hcorB
  refine ⟨_, _, _, hcor, fun η p hp => ?_, fun b hb => ?_⟩
  · have hp' : p ∈ openStrip := Punctured.interior_strip_eq_openStrip ▸ hp
    have hy : bandPoint h' δ' p ∈ interior strip :=
      Punctured.interior_strip_eq_openStrip ▸ hp'
    have e₁ := rep_readingChange hcA hcB hξA hξB he hPA hPB hPC η hy
    rw [heA] at e₁
    simp only [moveChart] at e₁
    rw [bandBack_bandPoint hh' hδ'] at e₁
    exact e₁
  · have hb' := isFraming_push_of_correspondence hcor hb
    exact push_value_eq Δ hP hJ hS hF hsgn hφ hcA hcB hξA hξB he PC QC hC hPC hQC
      (isFraming_push_of_correspondence hcorA hb)
      (fun k G hi hG => hsignA k G hi hG b hb)
      fun k G hi hG => (hsignB k G hi hG _ hb').trans
        (congrArg (gaugedSign J hH (sgn (F.angles x y z v k) q.1 hH)
          (moveChart (bandBack h' δ') Φ') (Punctured.rep ξB) hi)
          (push_correspondence_comp PA QA PC QC PB QB b))

end Multi

end FloerTheory.RectangleSigns

end
