/-
Along curves of paths with discs of positive index the identifications are the identity.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.PositiveCurves.Proofs.LocalTransport
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.PositiveDatum

/-!
# Identifications along curves of paths with discs of positive index

Let two paths over marked surfaces be joined by continuous curves of paths whose discs have positive
index; the paths on the way need not be regular.  Then the regular paths near one end have the same
complexes as those near the other, and the identification is the class of the identity.

## Main definitions

* `FurtherProofs.FloerNaturality.IsIdentityTransport`: two regular paths with this property.
* `FurtherProofs.FloerNaturality.IsIdentityNear`: the regular paths near two given paths have it.

## Main results

* `FurtherProofs.FloerNaturality.isIdentityNear_of_curve`: curves.
* `FurtherProofs.FloerNaturality.isIdentityNear_data`: other data.
* `FurtherProofs.FloerNaturality.PositiveDatum.IsJoined.isIdentityNear`: joined paths.
-/

open CategoryTheory Set Function Filter Metric HeegaardFloer FloerAnalysis
  FurtherTheory.FloerNaturality FloerAnalysis.FlavourLevels FloerAnalysis.SymFamily
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : PointedDiagram} {S : Set D.Generator} [Fact (1 ≤ (3 : ℝ≥0∞))] (m : Fin D.k)
  (f : Flavour) (hk : D.k = 1) (hS : IsClassClosed D S) (hord : HasDomainOrder D S)
  {X Y Z : MarkedSurface D.Surface}

/-- The identification of the complexes of two regular paths is the class of the identity of the
chains. -/
def IsIdentityTransport (r : PathDatum S X) (r' : PathDatum S Y) : Prop :=
  ∃ h, (transport m f hk hS hord r r').hom = VariableComplex.homMk (C := lowComplex m f S X r.2.1)
    (C' := lowComplex m f S Y r'.2.1) (LinearMap.id (R := ZMod 2) (M := S × f.levels →₀ ZMod 2)) h

variable {m f hk hS hord} {r : PathDatum S X} {r' : PathDatum S Y} {r'' : PathDatum S Z}

/-- The identification of a path with itself. -/
theorem IsIdentityTransport.refl (r : PathDatum S X) : IsIdentityTransport m f hk hS hord r r := by
  refine ⟨.id, ?_⟩
  rw [transport, Iso.symm_self_id, Iso.refl_hom]
  rfl

/-- The identifications compose. -/
theorem IsIdentityTransport.symm_trans (h : IsIdentityTransport m f hk hS hord r r')
    (h' : IsIdentityTransport m f hk hS hord r r'') :
    IsIdentityTransport m f hk hS hord r' r'' := by
  have e : transport m f hk hS hord r' r'' = (transport m f hk hS hord r r').symm ≪≫
      transport m f hk hS hord r r ≪≫ transport m f hk hS hord r r'' := by
    rw [transport_trans, ← transport_trans m f hk hS hord r r' r'', Iso.symm_self_id_assoc]
  rw [IsIdentityTransport, e]
  exact exists_hom_eq_id surjective_id h h' (IsIdentityTransport.refl r)

/-- The reversed identification. -/
theorem IsIdentityTransport.symm (h : IsIdentityTransport m f hk hS hord r r') :
    IsIdentityTransport m f hk hS hord r' r :=
  h.symm_trans (.refl r)

/-- The identifications compose. -/
theorem IsIdentityTransport.trans (h : IsIdentityTransport m f hk hS hord r r')
    (h' : IsIdentityTransport m f hk hS hord r' r'') : IsIdentityTransport m f hk hS hord r r'' :=
  h.symm.symm_trans h'

section Curve

variable {A : AnalyticData D} {c : ℝ → MarkedSurface D.Surface} {J : ∀ t, LowPath A 3 S (c t)}
  {t₀ δ : ℝ} (hJ : ∀ t ∈ ball t₀ δ, ∀ γ : ℝ → ℝ, ContDiff ℝ ∞ γ → γ 0 = t →
    IsContinuousCurve A.nearDiagonal (fun s => c (γ s)) fun s => (J (γ s)).1)

variable (m f hk hS hord) in
include hJ in
/-- Along continuous regular paths near a time the identifications are the identity. -/
theorem isIdentityTransport_of_mem_ball {t : ℝ} (ht : t ∈ ball t₀ δ) :
    IsIdentityTransport m f hk hS hord (⟨A, J t₀⟩ : PathDatum S (c t₀)) ⟨A, J t⟩ := by
  have hr : ∀ s₀, IsContinuousDatum
      (fun s => c (t₀ + Real.smoothTransition (s₀ + s) * (t - t₀)))
      (fun s => (⟨A, J (t₀ + Real.smoothTransition (s₀ + s) * (t - t₀))⟩ : PathDatum S _)) := by
    intro s₀
    refine ⟨A, _, rfl, hJ (t₀ + Real.smoothTransition s₀ * (t - t₀)) ?_
      (fun s => t₀ + Real.smoothTransition (s₀ + s) * (t - t₀)) ?_ (by simp)⟩
    · rw [mem_ball, dist_eq_norm, Real.norm_eq_abs] at ht ⊢
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans_lt ht
    · exact contDiff_const.add ((Real.smoothTransition.contDiff.comp
        (contDiff_const.add contDiff_id)).mul contDiff_const)
  have key : ∀ a b, a = t₀ → b = t →
      IsIdentityTransport m f hk hS hord (⟨A, J a⟩ : PathDatum S (c a)) ⟨A, J b⟩ →
        IsIdentityTransport m f hk hS hord (⟨A, J t₀⟩ : PathDatum S (c t₀)) ⟨A, J t⟩ := by
    rintro _ _ rfl rfl h
    exact h
  exact key _ _ (by simp) (by simp) (transport_eq_homMk_id m f hk hS hord
    (c := fun s => c (t₀ + Real.smoothTransition s * (t - t₀)))
    (r := fun s => ⟨A, J (t₀ + Real.smoothTransition s * (t - t₀))⟩) hr 0 1)

end Curve

variable (m f hk hS hord) in
/-- For paths of one data over one surface the identifications are the classes of continuation
maps. -/
theorem transport_eq_lowIso {A : AnalyticData D} (r r' : LowPath A 3 S X) :
    transport m f hk hS hord (⟨A, r⟩ : PathDatum S X) ⟨A, r'⟩ =
      lowIso m f hk (hord.isDiscSetting hS) r r' := by
  rw [transport_eq_pathIso, pathIso_eq m f hk (hord.isDiscSetting hS) _ _ r.2.2 r.2.1 r.2.1]
  exact lowIso_trans m f hk (hord.isDiscSetting hS) r r r'

variable (m f hk hS hord) in
/-- Near the paths `P` and `P'` of two data the identifications of regular paths are the class of
the identity of the chains. -/
def IsIdentityNear (A A' : AnalyticData D)
    (P : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace X.Carrier D.d))
    (P' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace Y.Carrier D.d)) : Prop :=
  ∃ O ∈ 𝓝 P, ∃ O' ∈ 𝓝 P', ∀ (r : LowPath A 3 S X) (r' : LowPath A' 3 S Y), r.1 ∈ O → r'.1 ∈ O' →
    IsIdentityTransport m f hk hS hord (⟨A, r⟩ : PathDatum S X) ⟨A', r'⟩

/-- Near every path of the data there are regular paths. -/
theorem exists_lowPath_mem (S : Set D.Generator) {A : AnalyticData D}
    {P : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace X.Carrier D.d)}
    (hP : (markedData X A).IsPath P) {O} (hO : O ∈ 𝓝 P) : ∃ r : LowPath A 3 S X, r.1 ∈ O := by
  obtain ⟨J, hJO, hJ, -, hlow⟩ := exists_mem_of_holdsForGenericPath
    (markedData X A).toNearlySymmetricData (holdsForGenericPath_isLowRegular (markedData X A)
      (p := 3) (by norm_num) ENNReal.ofNat_ne_top _) hP hO
  exact ⟨⟨J, hJ, hlow⟩, hJO⟩

section Near

variable {A A' A'' : AnalyticData D}
  {P : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace X.Carrier D.d)}
  {P' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace Y.Carrier D.d)}
  {P'' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace Z.Carrier D.d)}

/-- The order of the two does not matter. -/
theorem IsIdentityNear.symm (h : IsIdentityNear m f hk hS hord A A' P P') :
    IsIdentityNear m f hk hS hord A' A P' P := by
  obtain ⟨O, hO, O', hO', h⟩ := h
  exact ⟨O', hO', O, hO, fun r r' hr hr' => (h r' r hr' hr).symm⟩

/-- The relation is transitive. -/
theorem IsIdentityNear.trans (h : IsIdentityNear m f hk hS hord A A' P P')
    (hP' : (markedData Y A').IsPath P') (h' : IsIdentityNear m f hk hS hord A' A'' P' P'') :
    IsIdentityNear m f hk hS hord A A'' P P'' := by
  obtain ⟨O, hO, O', hO', h⟩ := h
  obtain ⟨O₁, hO₁, O₂, hO₂, h'⟩ := h'
  obtain ⟨q, hq, hq'⟩ := exists_lowPath_mem S hP' (inter_mem hO' hO₁)
  exact ⟨O, hO, O₂, hO₂, fun r r' hr hr' => (h r q hr hq).trans (h' q r' hq' hr')⟩

end Near

section Curve

variable {A : AnalyticData D} {c : ℝ → MarkedSurface D.Surface}
  {P : ∀ t, EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace (c t).Carrier D.d)}
  (hP : ∀ t₀, IsContinuousCurve A.nearDiagonal (fun t => c (t₀ + t)) fun t => P (t₀ + t))
  (hA : ∀ t, (markedData (c t) A).IsPath (P t)) {a b : ℝ}
  (hpos : ∀ t ∈ uIcc a b,
    IsPositivePath (D := markedDiagram D (c t)) (markedGenerator D (c t) '' S) (P t))

variable (m f hk hS hord) in
include hP hA hpos in
/-- **Curves of paths with discs of positive index.** -/
theorem isIdentityNear_of_curve : IsIdentityNear m f hk hS hord A A (P a) (P b) := by
  have hc : IsSurfaceFamily univ fun t => (c t).map := by
    have key : ∀ c' : ℝ → MarkedSurface D.Surface, c' = c →
        (IsSurfaceFamily univ fun t => (c' t).map) → IsSurfaceFamily univ fun t => (c t).map := by
      rintro _ rfl h
      exact h
    exact key _ (funext fun t => congrArg c (zero_add t)) (hP 0).isSurfaceFamily
  refine isPreconnected_uIcc.induction₂'
    (fun t t' => IsIdentityNear m f hk hS hord A A (P t) (P t')) (fun t₀ ht₀ => ?_)
    (fun t t' t'' _ _ _ h h' => h.trans (hA t') h') left_mem_uIcc right_mem_uIcc
  obtain ⟨J, hJ⟩ := exists_lowPath_family (A := A) (p := 3) (S := S) (by norm_num)
    ENNReal.ofNat_ne_top hk (fun x hx y h => (hS x y h).1 hx) hord hc t₀
  obtain ⟨δ, hδ, hJ⟩ := Metric.eventually_nhds_iff_ball.1 hJ
  obtain ⟨ψ, hψ, hev⟩ := exists_eventually_lowIso_eq m f hk hS hord (hP t₀) (fun t => hA (t₀ + t))
    (hpos _ (by rwa [add_zero])) (q := fun t => J (t₀ + t)) (hJ t₀ (mem_ball_self hδ)
      (fun t => t₀ + t) (contDiff_const.add contDiff_id) (add_zero t₀))
  set G : ℝ → Prop := fun t => ∃ O ∈ 𝓝 (P t), ∀ r : LowPath A 3 S (c t), r.1 ∈ O →
    ∃ h, (lowIso m f hk (hord.isDiscSetting hS) (J t) r).hom = VariableComplex.homMk
      (C := lowComplex m f S (c t) (J t).1) (C' := lowComplex m f S (c t) r.1) ψ h with hG
  have hev' : ∀ᶠ t in 𝓝 t₀, G t := by
    have h0 : Tendsto (fun t => t - t₀) (𝓝 t₀) (𝓝 0) :=
      (continuous_sub_right t₀).tendsto' t₀ 0 (sub_self t₀)
    refine (h0.eventually hev).mono fun t ht => ?_
    have : G (t₀ + (t - t₀)) := ht
    rwa [add_sub_cancel] at this
  refine eventually_nhdsWithin_of_eventually_nhds ?_
  filter_upwards [hev', ball_mem_nhds t₀ hδ] with t ht htδ
  suffices h : IsIdentityNear m f hk hS hord A A (P t₀) (P t) from ⟨h, h.symm⟩
  obtain ⟨O, hO, h⟩ := hev'.self_of_nhds
  obtain ⟨O', hO', h'⟩ := ht
  refine ⟨O, hO, O', hO', fun r r' hr hr' => ?_⟩
  have e : transport m f hk hS hord (⟨A, r⟩ : PathDatum S (c t₀)) ⟨A, r'⟩ =
      (lowIso m f hk (hord.isDiscSetting hS) (J t₀) r).symm ≪≫
        transport m f hk hS hord (⟨A, J t₀⟩ : PathDatum S (c t₀)) ⟨A, J t⟩ ≪≫
          lowIso m f hk (hord.isDiscSetting hS) (J t) r' := by
    rw [← transport_eq_lowIso (hS := hS) (hord := hord),
      ← transport_eq_lowIso (hS := hS) (hord := hord), transport_trans,
      ← transport_trans m f hk hS hord ⟨A, J t₀⟩ ⟨A, r⟩ ⟨A, r'⟩, Iso.symm_self_id_assoc]
  rw [IsIdentityTransport, e]
  exact exists_hom_eq_id hψ (h r hr) (h' r' hr')
    (isIdentityTransport_of_mem_ball m f hk hS hord hJ htδ)

end Curve

section Data

variable {A A' : AnalyticData D}
  {P : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace X.Carrier D.d)}
  (hA : (markedData X A).IsPath P) (hA' : (markedData X A').IsPath P)
  (hpos : IsPositivePath (D := markedDiagram D X) (markedGenerator D X '' S) P)

variable (m f hk hS hord)

include hA hpos in
/-- **One path with discs of positive index.** -/
theorem isIdentityNear_self : IsIdentityNear m f hk hS hord A A P P := by
  obtain ⟨K, hK, hev⟩ := exists_continuedPath (X := fun _ : ℝ => X) (X.isSurfaceFamily_const univ)
    (g := fun _ => (markedData X A).metric)
    (fun _ => (markedData X A).toNearlySymmetricData.metric_mul_I)
    (fun _ => metric_markedData X A) A.toNearlySymmetricData.isOpen_nearDiagonal
    A.toNearlySymmetricData.diagonal_subset (b₀ := 0) (J₀ := P) (nearDiagonal_markedData X A ▸ hA)
  obtain ⟨hK0, hcont⟩ := hev.self_of_nhds
  have hc : IsContinuousCurve A.nearDiagonal (fun _ => X) fun _ => K 0 :=
    isContinuousCurve_of_isContinuousPath (X.isSurfaceFamily_const univ)
      (hcont (fun _ => 0) contDiff_const rfl)
  have hAK : (markedData X A).IsPath (K 0) := by
    rw [← nearDiagonal_markedData] at hK0
    exact hK0
  have h := isIdentityNear_of_curve m f hk hS hord (A := A) (c := fun _ => X) (P := fun _ => K 0)
    (fun _ => hc) (fun _ => hAK) (a := 0) (b := 0) fun _ _ => ?_
  · rwa [IsIdentityNear, nhds_eq_of_eqOn_Icc hK] at h
  · refine ⟨hpos.mem, ?_⟩
    rintro x hx y hy φ μ hμ u ⟨-, hW, hφ, hsm, heq⟩
    refine hpos.one_le x hx y hy φ μ hμ u ⟨hA.1, hW, hφ, hsm, fun z hz => ?_⟩
    rw [← hK _ (Conjugation.stripCoordinate_mem_Icc (mem_ball_zero_iff.1 hz))]
    exact heq z hz

include hA hA' hpos in
/-- **One path with discs of positive index for two data.** -/
theorem isIdentityNear_data : IsIdentityNear m f hk hS hord A A' P P := by
  obtain ⟨O₁, hO₁, O₂, hO₂, h⟩ := isIdentityNear_self m f hk hS hord hA hpos
  obtain ⟨O₁', hO₁', O₂', hO₂', h'⟩ := isIdentityNear_self m f hk hS hord hA' hpos
  set B := segmentData (markedData X A) (markedData X A') 0 with hB
  have hPB : B.IsPath P := isNearlySymmetricPathFor_union_segment hA hA' 0
  obtain ⟨q, ⟨⟨hq, hq'⟩, hqA, hqA'⟩, hqB, -, hlow⟩ := exists_mem_of_holdsForGenericPath
    B.toNearlySymmetricData (holdsForGenericPath_isLowRegular B (p := 3) (by norm_num)
      ENNReal.ofNat_ne_top (markedGenerator D X '' S)) hPB (inter_mem (inter_mem hO₂ hO₁')
        (inter_mem (eventually_isPath_of_subset (A := (markedData X A).toNearlySymmetricData)
          (B := B.toNearlySymmetricData) subset_union_left hA)
          (eventually_isPath_of_subset (A := (markedData X A').toNearlySymmetricData)
            (B := B.toNearlySymmetricData) subset_union_right hA')))
  refine ⟨O₁, hO₁, O₂', hO₂', fun r r' hr hr' => ?_⟩
  refine (h r ⟨q, hqA hqB, hlow⟩ hr hq).trans (IsIdentityTransport.trans ?_
    (h' ⟨q, hqA' hqB, hlow⟩ r' hq' hr'))
  refine ⟨.id, ?_⟩
  rw [transport_eq_pathIso, pathIso_eq m f hk (hord.isDiscSetting hS) _ _ hlow (hqA hqB) (hqA' hqB),
    lowIso_self, lowIso_self, Iso.refl_trans, Iso.refl_hom]
  rfl

end Data

variable (m f hk hS hord) in
/-- **Joined paths** have the identity as identification of the regular paths near them. -/
theorem PositiveDatum.IsJoined.isIdentityNear {p q : PositiveDatum S} (h : p.IsJoined q) :
    IsIdentityNear m f hk hS hord p.data q.data p.path q.path := by
  induction h with
  | refl => exact isIdentityNear_self m f hk hS hord p.isPath p.isPositive
  | tail _ hstep ih =>
    refine ih.trans (PositiveDatum.isPath _) ?_
    cases hstep with
    | curve c A P hP hA t t' hpos => exact isIdentityNear_of_curve m f hk hS hord hP hA hpos
    | data X A A' P hA hA' hpos => exact isIdentityNear_data m f hk hS hord hA hA' hpos

end FurtherProofs.FloerNaturality
