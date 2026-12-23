/-
The orientation is constant near the spliced section of a long neck.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Coordinates.Directed
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckEnds.Readings
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.GluedCut
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.Transport
import Canon.Lemmas.FloerAnalysis.TRI.RectangleNeckRegular

/-!
# Constancy near the spliced section

For coefficients near those of two nondegenerate pieces the slice is bijective at every section of
a long neck within a fixed distance of the spliced one.  So on that ball the border without unknown
and equation frames, and the orientation of the rectangles takes one value at its decaying
sections.

## Main results

* `FloerTheory.RectangleSigns.exists_bijective_near`: the regularity.
* `FloerTheory.RectangleSigns.exists_orientation_eq_near`: the constancy.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Punctured

noncomputable section

namespace FloerTheory.RectangleSigns

section Regular

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*} [TopologicalSpace X]
  [ChartedSpace (Fin d → ℂ) X] {r R₀ B : ℝ}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {K : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {G : Bool → Type*} [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]
  {P : ∀ k, PuncturedPiece (CR.realSubspace d) isSpaced_zero p (G k)}

/-- **Regularity near the spliced section**: for long necks the sections within a fixed distance of
it are small and have bijective linearisation. -/
theorem exists_bijective_near (hK : HasNeckCoefficients P Φ₁ Φ₂ K R₀ B)
    (hrad : ∀ k, (P k).coeff.radius = r) (hp : 2 < p) (hp' : p ≠ ⊤) [∀ k, Subsingleton (G k)]
    [∀ k, CompleteSpace (G k)] (hreg : ∀ k, (P k).IsNondegenerate) (hP : IsJoinedPieces P R₀) :
    ∃ ε > 0, ∀ᶠ T in atTop, ∀ hN : IsLongNeck (fun _ : Bool => ({0} : Finset ℝ)) T,
      ∀ ξ : PuncturedSections d (hN.isSpaced fun _ => isSpaced_zero) p,
      ‖ξ - gluedSection P hN‖ ≤ ε → (∀ q, ‖rep ξ q‖ ≤ 3 * r / 4) ∧
      Function.Bijective ((fderiv ℝ (puncturedMap
          (triangleLead (glueTop T Φ₁ Φ₂)
            fun _ : EuclideanSpace ℝ (Fin 0) => K T)
          (triangleZero (glueTop T Φ₁ Φ₂)
            fun _ : EuclideanSpace ℝ (Fin 0) => K T)) (0, ξ)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0))
          (PuncturedSections d (hN.isSpaced fun _ => isSpaced_zero) p))) := by
  have hr0 : 0 < r := hrad false ▸ (P false).coeff.radius_pos
  obtain ⟨ε, hε, δ₁, hδ₁, hbij⟩ := exists_bijective_deriv_glued P hp'
    (isClosed_stripBoundarySpace (p := p) hp hp'
      (fun _ => (CR.realSubspace d).closed_of_finiteDimensional)
      fun _ => (CR.realSubspace d).closed_of_finiteDimensional) hP hreg B
  obtain ⟨S, hS, hSb⟩ := exists_sup_bound_glued (fun k => (P k).jets) fun k => (P k).isStoredJets
  refine ⟨min ε (r / 4 / (S + 1)), lt_min hε (div_pos (by positivity) (by linarith)), ?_⟩
  filter_upwards [hbij, hK _ hδ₁, eventually_ge_atTop (1 : ℝ)] with T hbij hKT hT₁ hN ξ hξ
  obtain ⟨Jt, hJt⟩ := exists_jets (d := d) (hC := hN.isSpaced fun _ => isSpaced_zero) hp hp'
  have hst : IsStoredJets Jt := fun ξ => by
    filter_upwards [hJt ξ, rep_ae_eq ξ] with x hx he
    exact ⟨hx.1.trans he.symm, hx.2⟩
  obtain ⟨c, hc, ha, hb⟩ := hKT hN
  have hrad' : c.radius = r := (hc.radius_eq false).trans (hrad false)
  have hadd : gluedSection P hN + (ξ - gluedSection P hN) = ξ := add_sub_cancel _ _
  have hval : ∀ᵐ x ∂puncturedMeasure (gluePunctures (fun _ : Bool => ({0} : Finset ℝ)) T),
      ‖Jt.val ξ x‖ ≤ 3 * r / 4 := by
    have hsum : Jt.val ξ = Jt.val (gluedSection P hN) + Jt.val (ξ - gluedSection P hN) := by
      rw [← map_add, hadd]
    filter_upwards [ae_norm_val_gluedSection_le P hN hrad hst,
      hSb T hT₁ hN Jt hst (ξ - gluedSection P hN),
      Lp.coeFn_add (Jt.val (gluedSection P hN)) (Jt.val (ξ - gluedSection P hN))] with x h₁ h₂ h₃
    rw [hsum, h₃, Pi.add_apply]
    have h₄ : S * ‖ξ - gluedSection P hN‖ ≤ r / 4 := by
      refine (mul_le_mul_of_nonneg_left (hξ.trans (min_le_right _ _)) hS).trans ?_
      rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
      nlinarith
    linarith [norm_add_le (Jt.val (gluedSection P hN) x) (Jt.val (ξ - gluedSection P hN) x)]
  have hball : c.InBall Jt ξ := by
    filter_upwards [hval] with x hx
    rw [mem_closedBall_zero_iff, hrad']
    linarith
  have hmargin : ∀ᵐ x ∂puncturedMeasure (gluePunctures (fun _ : Bool => ({0} : Finset ℝ)) T),
      ‖Jt.val ξ x‖ + r / 4 ≤ c.radius := by
    filter_upwards [hval] with x hx
    rw [hrad']
    linarith
  refine ⟨norm_rep_le_of_ae_norm_le ξ (by positivity) ?_, ?_⟩
  · filter_upwards [hval, hst ξ] with x hx he
    exact he.1 ▸ hx
  rw [fderiv_puncturedMap_comp_inr
    (hasFDerivAt_puncturedMap_slice hJt ha hb hball (by positivity) hmargin)]
  have := hbij hN Jt hst c hc (ξ - gluedSection P hN) (hξ.trans (min_le_left _ _))
  simp only [hadd] at this
  exact this hball

end Regular

section Slice

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {J : RectangleFields S d}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {h : ℝ} {hh : 1 / 5 ≤ h}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d} {ρ R : ℝ}

/-- At a small section the slice is continuous and, where the family at the height is `K`, it is
the linearisation of the equation of `K`. -/
theorem sliceLinearization_eq_fixed
    (hab : IsPuncturedCoeff ({0, h} : Finset ℝ)
      ((univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Ioo (-bandRadius h) (bandRadius h)) ρ R
      (rectangleLead h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
      (rectangleZero h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J))
    (hrad : 0 < bandRadius h) {ξ : RectangleW d hh} (hξ : ∃ r < ρ, ∀ q, ‖rep ξ q‖ ≤ r) :
    ContinuousAt (fun η => sliceLinearization J hh Φ 0 η) ξ ∧
      ((∀ q ∈ puncturedStrip ({0, h} : Finset ℝ),
          J (h, trianglePoint q) = K (trianglePoint q)) →
        sliceLinearization J hh Φ 0 ξ = (fderiv ℝ (puncturedMap
            (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
            (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)) (0, ξ)).comp
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0)) (RectangleW d hh))) := by
  have hmem : ((((0 : EuclideanSpace ℝ (Fin 0)), (0 : ℝ)), ξ) :
      (EuclideanSpace ℝ (Fin 0) × ℝ) × RectangleW d hh) ∈ puncturedDomain (p := 4)
      ((univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Ioo (-bandRadius h) (bandRadius h)) ρ :=
    ⟨mk_mem_prod (mem_univ _) ⟨neg_lt_zero.2 hrad, hrad⟩, hξ⟩
  have hd := contDiffAt_rectangleEquation (p := 4) (by norm_num) (by norm_num) hab hmem
  constructor
  · have hl : Continuous fun η : RectangleW d hh =>
        (((0 : EuclideanSpace ℝ (Fin 0)), (0 : ℝ)), η) := continuous_const.prodMk continuous_id
    exact (((hd.continuousAt_fderiv (by simp)).comp (x := ξ) hl.continuousAt).clm_comp
      continuousAt_const).clm_comp continuousAt_const
  · intro hJK
    have hmap : puncturedMap (hC := isSpaced_pair hh) (p := (4 : ℝ≥0∞))
        (triangleLead Φ fun (_ : EuclideanSpace ℝ (Fin 0)) z => J (h, z))
        (triangleZero Φ fun (_ : EuclideanSpace ℝ (Fin 0)) z => J (h, z)) =
        puncturedMap (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
          (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K) := by
      refine Punctured.puncturedMap_congr (fun q hq => funext fun z => ?_)
        fun q hq => funext fun z => ?_
      · simp only [triangleLead, hJK q hq]
      · simp only [triangleZero, hJK q hq]
    have hslice := fderiv_rectangleEquation_section (hd.differentiableAt (by simp))
    rw [hmap] at hslice
    rw [← hslice]
    refine ContinuousLinearMap.ext fun η => ?_
    simp [sliceLinearization, heightLinearization]
    rfl

/-- On a segment of the punctured strip, whatever its punctures are called, the slice is
bijective where the linearisations near a section are. -/
theorem bijective_slice_segment
    (hab : IsPuncturedCoeff ({0, h} : Finset ℝ)
      ((univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Ioo (-bandRadius h) (bandRadius h)) ρ R
      (rectangleLead h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
      (rectangleZero h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J))
    (hrad : 0 < bandRadius h)
    (hJK : ∀ q ∈ puncturedStrip ({0, h} : Finset ℝ), J (h, trianglePoint q) = K (trianglePoint q))
    {C : Finset ℝ} {hC : IsSpaced C} (hC' : C = {0, h}) {g ξ η : PuncturedSections d hC 4}
    {ε r : ℝ} (hgood : ∀ z : PuncturedSections d hC 4, ‖z - g‖ ≤ ε → (∀ q, ‖rep z q‖ ≤ r) ∧
      Function.Bijective ((fderiv ℝ (puncturedMap
          (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
          (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)) (0, z)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0)) (PuncturedSections d hC 4))))
    {ξ' η' : RectangleW d hh} (hξe : rep ξ' = rep ξ) (hηe : rep η' = rep η)
    (hξ : ‖ξ - g‖ ≤ ε) (hη : ‖η - g‖ ≤ ε) (hr : r < ρ) :
    ∀ s ∈ Icc (0 : ℝ) 1, (∀ q, ‖rep ((1 - s) • η' + s • ξ') q‖ ≤ r) ∧
      Function.Bijective (sliceLinearization J hh Φ 0 ((1 - s) • η' + s • ξ')) := by
  subst hC'
  intro s hs
  obtain rfl : ξ' = ξ := sub_eq_zero.1 (Punctured.eq_zero_of_rep_ae (by norm_num) (by norm_num)
    (by rw [map_sub, hξe, sub_self]))
  obtain rfl : η' = η := sub_eq_zero.1 (Punctured.eq_zero_of_rep_ae (by norm_num) (by norm_num)
    (by rw [map_sub, hηe, sub_self]))
  have hconv : (1 - s) • η' + s • ξ' ∈ closedBall g ε := convex_closedBall g ε
    (mem_closedBall_iff_norm.2 hη) (mem_closedBall_iff_norm.2 hξ) (by linarith [hs.2]) hs.1
    (by ring)
  obtain ⟨hle, hbij⟩ := hgood _ (mem_closedBall_iff_norm.1 hconv)
  refine ⟨hle, ?_⟩
  rw [(sliceLinearization_eq_fixed hab hrad ⟨r, hr, hle⟩).2 hJK]
  exact hbij

/-- A point of the punctured strip lies in the rectangle of its height. -/
theorem mem_rectangleDomain_trianglePoint {H : ℝ} (hH : 0 < H) {q : ℝ × ℝ}
    (hq : q ∈ puncturedStrip ({0, H} : Finset ℝ)) :
    (H, trianglePoint q) ∈ rectangleDomain := by
  rw [← rectangleStrip_eq] at hq
  exact ⟨hH, StripDisc.stripMap_mem_closedBall (by simpa using hq.1.1),
    stripMap_notMem_rectangleCorners hq.1.1 fun hs =>
      ⟨fun ht => hq.2 (Or.inl (Prod.ext hs ht)), fun ht => hq.2 (Or.inr (Prod.ext hs ht))⟩⟩

/-- The border without unknown and equation frames a bijection. -/
theorem isRectangleFraming_emptyColumns {D : RectangleW d hh →L[ℝ] RectangleE d h}
    (hD : Function.Bijective D) : IsRectangleFraming emptyColumns D := by
  have e : (D.comp (ContinuousLinearMap.snd ℝ ℝ (RectangleW d hh))).comp
      (ContinuousLinearMap.inr ℝ ℝ (RectangleW d hh)) = D :=
    ContinuousLinearMap.ext fun η => by simp
  have := (isFraming_coordinateBorder_height
    (D := D.comp (ContinuousLinearMap.snd ℝ ℝ (RectangleW d hh))) (e.symm ▸ hD)).2
  rwa [e] at this

end Slice

section Constant

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
  {ς : Fin 4 → ℝ → ℝ} {J : RectangleFields D.Surface D.d}
  (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P ς J)
  {x₁ y₁ w y₂ v : SymmetricProductSpace D.Surface D.d}
  {M : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))}
  (hS : IsRectangleSpace (D.curve i) (D.curve j) (D.curve l) (D.curve o) J x₁ y₁ y₂ v M)
  {F : FramedQuadruple (d := D.d) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))} (hF : F.ExtendsLocally)
  {sgn : (Fin 4 → Fin D.d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → RealLinearMaps D.d) → RectangleBorder D.d hH → ℤ}
  (hsgn : ∀ k, IsRectangleSignSystem (F.angles x₁ y₁ y₂ v k) (sgn (F.angles x₁ y₁ y₂ v k)))
  (hφ : ∀ k, IsGenericEnds (F.angles x₁ y₁ y₂ v k))
  {F₁ F₂ : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {u₁ u₂ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ₁ Ψ₂ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
  {W₁ W₂ : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R R₀ B TJ : ℝ}
  {Q : Bool → PuncturedPiece (CR.realSubspace D.d) isSpaced_zero 4 (Fin 0 → ℝ)}
  (h : IsNeckPieces (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x₁ y₁ w y₂ v F₁ F₂ u₁ u₂
    Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R Q)
  {K : ℝ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

include hP hJ hS hF hsgn hφ h in
/-- **One value near the spliced section.**  For long necks the slice is bijective at the sections
within a fixed distance of the spliced one and the orientation is the same at all decaying ones. -/
theorem exists_orientation_eq_near (hR₀ : R + 1 ≤ R₀) (hK : HasNeckCoefficients Q Φ₁ Φ₂ K R₀ B)
    (hJT : ∀ S > TJ, ∀ z, (2 * S, z) ∈ rectangleDomain → J (2 * S, z) = K S z) :
    ∃ ε > 0, ∀ᶠ T in atTop, ∀ (hN : IsLongNeck (fun _ : Bool => ({0} : Finset ℝ)) T)
      (hh : 1 / 5 ≤ 2 * T) (ξ η : PuncturedSections D.d (hN.isSpaced fun _ => isSpaced_zero) 4)
      (ξ' η' : RectangleW D.d hh), rep ξ' = rep ξ → rep η' = rep η →
      ‖ξ - gluedSection Q hN‖ ≤ ε → ‖η - gluedSection Q hN‖ ≤ ε →
      IsDecayingSection hh ρ ξ' → IsDecayingSection hh ρ η' →
      IsRectangleFraming emptyColumns (sliceLinearization J hh (glueTop T Φ₁ Φ₂) 0 η') ∧
        rectangleOrientation J F sgn x₁ y₁ y₂ v (2 * T) hh (glueTop T Φ₁ Φ₂) 0 ξ' emptyColumns =
          rectangleOrientation J F sgn x₁ y₁ y₂ v (2 * T) hh (glueTop T Φ₁ Φ₂) 0 η'
            emptyColumns := by
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨ε, hε, hnear⟩ := exists_bijective_near hK h.radius_eq hp hp' h.nondegenerate
    (IsJoinedPair.isJoinedPieces h.radius_eq h.zero_fst hp hp' (h.zero_top hR₀))
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hnear, eventually_gt_atTop TJ, eventually_ge_atTop (R + 1)]
    with T hT hTJ hTR hN hh ξ η ξ' η' hξe hηe hξ hη hξd hηd
  have hρ0 := h.joined.fst.radius_pos
  have hC' : gluePunctures (fun _ : Bool => ({0} : Finset ℝ)) T = {0, 2 * T} :=
    gluePunctures_pair T
  have hchart := h.joined.isRectangleChart_glue (T := T) hTR
  have hrad : 0 < bandRadius (2 * T) := bandRadius_pos (by linarith)
  obtain ⟨R', hab⟩ := hS.coeff x₁ y₁ y₂ v (2 * T) hh _ _ _ _ _ _ hchart
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1,
      (∀ q, ‖rep ((1 - s) • η' + s • ξ') q‖ ≤ 3 * (ρ / 2) / 4) ∧
        Function.Bijective (sliceLinearization J hh (glueTop T Φ₁ Φ₂) 0
          ((1 - s) • η' + s • ξ')) :=
    bijective_slice_segment hab hrad (K := K T)
      (fun q hq => hJT T hTJ _ (mem_rectangleDomain_trianglePoint (by linarith) hq))
      (gluePunctures_pair T) (hT hN) hξe hηe hξ hη (by linarith)
  set c : ℝ → ℝ := fun τ => (projIcc (0 : ℝ) 1 zero_le_one τ : ℝ)
  have hc : ∀ τ, c τ ∈ Icc (0 : ℝ) 1 := fun τ => (projIcc (0 : ℝ) 1 zero_le_one τ).2
  have hcc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  set γ : ℝ → RectangleW D.d hh := fun τ => (1 - c τ) • η' + c τ • ξ'
  have hγc : Continuous γ := ((continuous_const.sub hcc).smul continuous_const).add
    (hcc.smul continuous_const)
  have hγ0 : γ 0 = η' := by simp [γ, c]
  have hγ1 : γ 1 = ξ' := by simp [γ, c]
  refine ⟨isRectangleFraming_emptyColumns ?_, ?_⟩
  · simpa using (hseg 0 (left_mem_Icc.2 zero_le_one)).2
  have hlt : 3 * (ρ / 2) / 4 < ρ / 2 := by linarith
  obtain ⟨k, Qf, hQ⟩ := exists_commonFrame (F := F) hF hh hchart (r := ρ / 2) (half_pos hρ0)
    (half_lt_self hρ0)
  have := hQ.rectangleOrientation_eq Δ hP hJ hS hF hsgn hφ hchart hlt (half_lt_self hρ0)
    (δ₁ := fun _ => 0) (ξ₁ := γ)
    (fun τ => ⟨by rw [abs_zero]; exact hrad, by linarith,
      hηd.combination hξd (hc τ), (hseg _ (hc τ)).1⟩)
    continuous_const hγc
    (continuous_iff_continuousAt.2 fun τ => ContinuousAt.comp (x := τ)
      (g := fun η => sliceLinearization J hh (glueTop T Φ₁ Φ₂) 0 η)
      (sliceLinearization_eq_fixed (K := K T) hab hrad
        ⟨_, by linarith, (hseg _ (hc τ)).1⟩).1 hγc.continuousAt)
    (f := emptyColumns) fun τ => isRectangleFraming_emptyColumns (hseg _ (hc τ)).2
  rwa [hγ0, hγ1] at this

end Constant

end FloerTheory.RectangleSigns

end
