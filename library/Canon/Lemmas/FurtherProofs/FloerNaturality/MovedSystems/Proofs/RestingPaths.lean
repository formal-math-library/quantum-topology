/-
Paths over marked surfaces whose markings move away from the circles.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.AtRest.Proofs.MovedVertex
import Canon.Lemmas.FurtherProofs.FloerNaturality.CoherentPaths.Proofs.Transport
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.SmoothPaths
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.MarkedThrough

/-!
# Isotopies away from the circles

Let an isotopy of the surface of a diagram be at rest near the circles.  For data whose open set
contains all tuples with a point where the isotopy moves, the paths over a marked surface are paths
over the surfaces whose markings are moved by the isotopy, and they have the same discs.  So the
identifications of their complexes are the identity of the chains.

## Main results

* `FurtherProofs.FloerNaturality.exists_analyticData_of_isOpen`: there are such data.
* `FurtherProofs.FloerNaturality.exists_transport_eq_of_isIsotopyOn`: the identifications.
-/

open CategoryTheory Set Function Topology HeegaardFloer FloerAnalysis SymmetricProductSpace
  FurtherTheory.FloerNaturality
open FloerAnalysis.FlavourLevels (IsClassClosed)
open FloerAnalysis.SymFamily (symmetricHomeomorph)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : PointedDiagram} {O : Set D.Surface}

/-- There are data whose open set contains all tuples with a point outside a given neighbourhood of
the circles. -/
theorem exists_analyticData_of_isOpen (hO : IsOpen O) (hl : ∀ i t, D.lower i t ∈ O)
    (hu : ∀ i t, D.upper i t ∈ O) :
    ∃ A : AnalyticData D, ∀ x ∉ A.nearDiagonal, ∀ p ∈ points x, p ∈ O := by
  obtain ⟨A, -⟩ := exists_forall_nearDiagonal_subset (Empty.elim : Empty → AnalyticData D)
  obtain ⟨V, hVo, hV, hVT, hVO⟩ := exists_nearDiagonal
    (fun i => (D.lower_isSmoothEmbedding i).isEmbedding.continuous)
    (fun i => (D.upper_isSmoothEmbedding i).isEmbedding.continuous) A.disjoint_closure hO hl hu
  obtain ⟨h1, h2, -, h4, h5, -, h7⟩ := A.isData
  exact ⟨{ marked := A.marked
           nearDiagonal := V
           metric := A.metric
           isData := ⟨h1, h2, hVo, h4.trans hV, h5.trans hV, hVT.mono_left subset_closure, h7⟩
           meetsEveryRegion := A.meetsEveryRegion
           disjoint_closure := hVT
           w_mem := A.w_mem }, hVO⟩

section Rest

variable {A : AnalyticData D} (hO : IsOpen O) (hA : ∀ x ∉ A.nearDiagonal, ∀ p ∈ points x, p ∈ O)
  {e : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface} (hor : IsOrientationPreservingOn e univ)
  (he : ∀ p ∈ O, e p = p) (Y : MarkedSurface D.Surface)

include hA he

/-- The open set of the data has the same image. -/
theorem image_nearDiagonal_of_rest :
    symmetricHomeomorph (markedThrough ⟨D.Surface, e, hor⟩ Y).map '' A.nearDiagonal =
      symmetricHomeomorph Y.map '' A.nearDiagonal := by
  have h1 : symmetricHomeomorph e '' A.nearDiagonal = A.nearDiagonal := by
    have h2 : ∀ x ∉ A.nearDiagonal, symmetricHomeomorph e x = x := fun x hx =>
      (map_congr fun p hp => he p (hA x hx p hp)).trans (map_id' x)
    have h3 : symmetricHomeomorph e '' A.nearDiagonalᶜ = A.nearDiagonalᶜ :=
      (image_congr h2).trans (image_id' _)
    rwa [image_compl_eq (symmetricHomeomorph e).bijective, compl_inj_iff] at h3
  refine (image_congr fun x _ => map_through ⟨D.Surface, e, hor⟩ Y x).trans ?_
  exact (image_image _ _ _).symm.trans (congrArg _ h1)

include hO

omit hA in
/-- The area forms of the data agree where the diffeomorphism is at rest. -/
theorem metric_of_rest {q : D.Surface} (hq : q ∈ O) (v w : ℂ) :
    (markedData (markedThrough ⟨D.Surface, e, hor⟩ Y) A).metric.inner (Y.map q) (Complex.I * v) w =
      (markedData Y A).metric.inner (Y.map q) (Complex.I * v) w := by
  have hev : (markedThrough ⟨D.Surface, e, hor⟩ Y).map =ᶠ[𝓝 q] Y.map := by
    filter_upwards [hO.mem_nhds hq] with p hp using congrArg Y.map (he p hp)
  have key : ∀ (y : Y.Carrier) (_ : y = Y.map q) (a b : ℂ),
      (markedData (markedThrough ⟨D.Surface, e, hor⟩ Y) A).metric.inner y a b =
        (markedData (markedThrough ⟨D.Surface, e, hor⟩ Y) A).metric.inner (Y.map q) a b := by
    rintro _ rfl _ _
    rfl
  have hs := (Y.map.mfderivToContinuousLinearEquiv (by simp) q).surjective
  obtain ⟨v, rfl⟩ := hs v
  obtain ⟨w, rfl⟩ := hs w
  refine Eq.trans ?_ (metric_markedData Y A q v w).symm
  have h := metric_markedData (markedThrough ⟨D.Surface, e, hor⟩ Y) A q v w
  rw [hev.mfderiv_eq] at h
  exact (key _ hev.eq_of_nhds _ _).symm.trans h

/-- Nearly symmetric paths over a marked surface are so when the marking is moved away from the
circles. -/
theorem isPath_of_rest
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace Y.Carrier D.d)}
    (hJ : (markedData Y A).IsPath J) :
    (markedData (markedThrough ⟨D.Surface, e, hor⟩ Y) A).IsPath J := by
  have hV : (markedData (markedThrough ⟨D.Surface, e, hor⟩ Y) A).nearDiagonal =
      (markedData Y A).nearDiagonal := by
    rw [nearDiagonal_markedData, nearDiagonal_markedData]
    exact image_nearDiagonal_of_rest hA hor he Y
  refine ⟨hJ.1, fun s hs x hx => hJ.2.1 s hs x (hV.le hx), fun s hs p hp v w hv hw => ?_⟩
  have hp' : SymmetricProductSpace.mk p ∉ (markedData Y A).nearDiagonal := fun h => hp (hV.ge h)
  obtain ⟨q, rfl⟩ : ∃ q : Fin D.d → D.Surface, p = Y.map ∘ q :=
    ⟨Y.map.symm ∘ p, funext fun k => (Y.map.apply_symm_apply (p k)).symm⟩
  refine (hJ.2.2 s hs _ hp' v w hv hw).trans_eq (Finset.sum_congr rfl fun k _ =>
    (metric_of_rest hO hor he Y (hA (SymmetricProductSpace.mk q) (fun h => hp' ?_) (q k)
      (mem_points_mk.2 ⟨k, rfl⟩)) (v k) (w k)).symm)
  rw [nearDiagonal_markedData]
  exact ⟨_, h, map_mk _ _⟩

omit hO in
/-- Regularity in low index is kept, too. -/
theorem isLowRegular_of_rest (hl : ∀ i t, D.lower i t ∈ O) (hu : ∀ i t, D.upper i t ∈ O) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {S : Set D.Generator}
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace Y.Carrier D.d)}
    (hJ : IsLowRegular (D := markedDiagram D Y) p (markedGenerator D Y '' S) J) :
    IsLowRegular (D := markedDiagram D (markedThrough ⟨D.Surface, e, hor⟩ Y)) p
      (markedGenerator D (markedThrough ⟨D.Surface, e, hor⟩ Y) '' S) J := by
  refine isLowRegular_through hor rfl
    (congrArg range (funext fun i => congrArg range (funext fun t => he _ (hl i t))))
    (congrArg range (funext fun i => congrArg range (funext fun t => he _ (hu i t))))
    (fun x hx => ⟨x, hx, ?_⟩) hJ
  obtain ⟨q, hq⟩ := SymmetricProductSpace.mk_surjective x.1
  refine ⟨q, .refl _, hq, (congrArg _ (funext fun k => he _ (hA x.1 (fun h => ?_) _ ?_))).trans hq⟩
  · exact disjoint_left.1 A.disjoint_closure (subset_closure h) (Or.inl x.2.1)
  · exact hq ▸ mem_points_mk.2 ⟨k, rfl⟩

end Rest

section Isotopy

variable {A : AnalyticData D} (hO : IsOpen O) (hA : ∀ x ∉ A.nearDiagonal, ∀ p ∈ points x, p ∈ O)
  {φ : ℝ → D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface}
  (hφ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × D.Surface => φ p.1 p.2)
  (hor : ∀ t, IsOrientationPreservingOn (φ t) univ) (he : ∀ t, ∀ p ∈ O, φ t p = p)
  (Y : MarkedSurface D.Surface)

include hO hA hφ he

/-- **Constant paths are continuous** when the marking is moved away from the circles. -/
theorem isContinuousCurve_of_rest
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace Y.Carrier D.d)}
    (hJ : (markedData Y A).IsPath J) :
    IsContinuousCurve A.nearDiagonal (fun t => markedThrough ⟨D.Surface, φ t, hor t⟩ Y)
      fun _ => J := by
  have hV : IsOpen A.nearDiagonal := A.isData.2.2.1
  have hc : IsSurfaceFamily univ fun t => (markedThrough ⟨D.Surface, φ t, hor t⟩ Y).map :=
    (Y.isSurfaceFamily_const univ).precomp (ψ := φ) hφ.contMDiffOn fun t _ => hor t
  have hJV : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ symmetricHomeomorph
      (markedThrough ⟨D.Surface, φ t, hor t⟩ Y).map '' A.nearDiagonal, ∀ v : Fin D.d → ℂ,
      J s x v = Complex.I • v := fun t s hs x hx v =>
    (isPath_of_rest hO hA (hor t) (he t) Y hJ).2.1 s hs x
      ((nearDiagonal_markedData _ A).ge hx) v
  refine isContinuousCurve_of_dependsSmoothly hV A.toNearlySymmetricData.diagonal_subset hc hJV ?_
  refine .of_forall (fun q _ z hz => ((isLocalDiffeomorphAt_map _ hz).mfderivToContinuousLinearEquiv
    (by simp)).injective) fun z₀ hz₀ => ?_
  by_cases hz : z₀ ∈ A.nearDiagonal
  · refine ⟨A.nearDiagonal, hV.mem_nhds hz, ?_⟩
    refine (((hc.dependsSmoothly_map _).mono subset_rfl inter_subset_left).comp_param
      (φ := Prod.fst) (T' := univ ×ˢ Icc (0 : ℝ) 1) contDiff_fst fun q _ => mem_univ _).congr
        (fun _ _ _ _ => .rfl) fun q hq z hz v => ?_
    exact hJV q.1 q.2 hq.2 _ (mem_image_of_mem _ hz.2) v
  · refine ⟨{x | ∀ p ∈ points x, p ∈ O}, (isOpen_setOf_forall_mem hO).mem_nhds (hA _ hz), ?_⟩
    have h1 : DependsSmoothly (E := Fin D.d → ℂ) (E' := fun _ : ℝ × ℝ => Fin D.d → ℂ)
        (Y := fun _ => SymmetricProductSpace Y.Carrier D.d) (fun _ => id) (fun q => J q.2)
        (univ ×ˢ Icc (0 : ℝ) 1) univ := by
      refine ⟨fun q => J q.2, fun q _ z _ v => ?_, ?_⟩
      · rw [mfderiv_id]
        rfl
      · exact hJ.1.2.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk
          contMDiff_snd).contMDiffOn fun q hq => ⟨hq.1.2, mem_univ _⟩
    refine (h1.comp (m := map Y.map) (mapsTo_univ _ _) (fun z hz => isLocalDiffeomorphAt_map _ hz.1)
      fun _ _ _ _ => mdifferentiableAt_id).congr ?_ fun _ _ _ _ _ => rfl
    rintro q - z hz
    filter_upwards [(isOpen_setOf_forall_mem hO).mem_nhds hz.2] with x hx
    exact map_congr fun p hp => congrArg Y.map (he q.1 p (hx p hp))

end Isotopy

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {S : Set D.Generator} (m : Fin D.k) (f : Flavour) (hk : D.k = 1)
  (hS : IsClassClosed D S) (hord : HasDomainOrder D S)

/-- **Isotopies away from the circles.**  Over each marked surface there is a path for which the
identification over the end of the isotopy is the identity of the chains. -/
theorem exists_transport_eq_of_isIsotopyOn {K P : Set D.Surface} (hK : IsCompact K)
    (hl : ∀ i t, D.lower i t ∉ K) (hu : ∀ i t, D.upper i t ∉ K)
    {φ : ℝ → D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface} (hφ : IsIsotopyOn K P φ)
    (hor : IsOrientationPreservingOn (φ 1) univ) (Y : MarkedSurface D.Surface) :
    ∃ (r : PathDatum S Y) (q : PathDatum S (markedThrough ⟨D.Surface, φ 1, hor⟩ Y)),
      q.2.1 = r.2.1 ∧ ∃ h, (transport m f hk hS hord q r).hom =
        VariableComplex.homMk (C := lowComplex m f S (markedThrough ⟨D.Surface, φ 1, hor⟩ Y) q.2.1)
          (C' := lowComplex m f S Y r.2.1)
          (LinearMap.id (R := ZMod 2) (M := S × f.levels →₀ ZMod 2)) h := by
  have hO : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  obtain ⟨A, hA⟩ := exists_analyticData_of_isOpen hO hl hu
  obtain ⟨⟨J, hJ, hreg⟩⟩ := nonempty_lowPath (A := A) (p := 3) (S := S) (by norm_num)
    ENNReal.ofNat_ne_top Y
  have hor' := FarFloer.Signs.isOrientationPreservingOn_of_diffeotopy φ hφ.contMDiff hφ.apply_zero
  have hq : ∀ t, (markedData (markedThrough ⟨D.Surface, φ t, hor' t⟩ Y) A).IsPath J ∧
      IsLowRegular (D := markedDiagram D (markedThrough ⟨D.Surface, φ t, hor' t⟩ Y)) 3
        (markedGenerator D (markedThrough ⟨D.Surface, φ t, hor' t⟩ Y) '' S) J := fun t =>
    ⟨isPath_of_rest hO hA (hor' t) (hφ.eq_of_notMem t) Y hJ,
      isLowRegular_of_rest hA (hor' t) (hφ.eq_of_notMem t) Y hl hu hreg⟩
  refine ⟨⟨A, J, hJ, hreg⟩, ⟨A, J, hq 1⟩, rfl, ?_⟩
  have h0 : ∀ (g : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface) (hg) (_ : g = .refl _ _ _)
      (p : LowPath A 3 S (markedThrough ⟨D.Surface, g, hg⟩ Y)) (q : PathDatum S
        (markedThrough ⟨D.Surface, φ 1, hor⟩ Y)) (_ : p.1 = J),
      (∃ h, (transport m f hk hS hord q ⟨A, p⟩).hom =
        VariableComplex.homMk (C := lowComplex m f S (markedThrough ⟨D.Surface, φ 1, hor⟩ Y) q.2.1)
          (C' := lowComplex m f S (markedThrough ⟨D.Surface, g, hg⟩ Y) p.1)
          (LinearMap.id (R := ZMod 2) (M := S × f.levels →₀ ZMod 2)) h) →
      ∃ h, (transport m f hk hS hord q ⟨A, J, hJ, hreg⟩).hom =
        VariableComplex.homMk (C := lowComplex m f S (markedThrough ⟨D.Surface, φ 1, hor⟩ Y) q.2.1)
          (C' := lowComplex m f S Y J)
          (LinearMap.id (R := ZMod 2) (M := S × f.levels →₀ ZMod 2)) h := by
    rintro _ _ rfl ⟨_, _⟩ q rfl h
    exact h
  exact h0 (φ 0) (hor' 0) (Diffeomorph.ext hφ.apply_zero) ⟨J, hq 0⟩ ⟨A, J, hq 1⟩ rfl
    (transport_eq_homMk_id m f hk hS hord
      (c := fun t => markedThrough ⟨D.Surface, φ t, hor' t⟩ Y) (r := fun t => ⟨A, J, hq t⟩)
      (fun t₀ => ⟨A, fun t => ⟨J, hq (t₀ + t)⟩, rfl, isContinuousCurve_of_rest hO hA
        (φ := fun t => φ (t₀ + t)) (hφ.contMDiff.comp ((contMDiff_const.add contMDiff_fst).prodMk
          contMDiff_snd)) (fun t => hor' (t₀ + t)) (fun t => hφ.eq_of_notMem (t₀ + t)) Y hJ⟩) 1 0)

end FurtherProofs.FloerNaturality
