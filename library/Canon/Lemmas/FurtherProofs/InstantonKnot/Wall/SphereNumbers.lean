/-
The numbers of the product of a large sphere and a torus.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.FamilySpaces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Line
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.MetricPath
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.SurfaceFactor
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.WallNumbers

/-!
# The numbers of large spheres

The numbers of the product of a sphere and a torus are known near the wall, for a round sphere which
is a little larger than the torus.  First the torus becomes very small.  Then the sphere gets its
metric, and the torus grows again.  As long as the area of the sphere is large compared with that of
the torus, all anti-self-dual connections are regular, so the numbers stay the same.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.hasNumbers_of_area`: **the numbers**.
-/

open scoped Manifold ContDiff Quaternion Real
open Set Manifold MeasureTheory Metric Filter Topology
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The area form of a surface in other frames of the two factors. -/
private theorem sum_productTurn_surfaceBivector (A B : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ)
    (k l : Fin 4) :
    ∑ p : Fin 4, ∑ q : Fin 4, productTurn A B p k * productTurn A B q l * surfaceBivector c p q =
      surfaceBivector (A.det * c) k l := by
  have h (l : Fin 4) (i : Fin 2) :
      productTurn A B (Fin.castAdd 2 i) l = ![A i 0, A i 1, 0, 0] l := by
    fin_cases l
    exacts [productTurn_castAdd_castAdd A B i 0, productTurn_castAdd_castAdd A B i 1,
      productTurn_castAdd_natAdd A B i 0, productTurn_castAdd_natAdd A B i 1]
  have h0 : productTurn A B 0 = ![A 0 0, A 0 1, 0, 0] := funext fun l => h l 0
  have h1 : productTurn A B 1 = ![A 1 0, A 1 1, 0, 0] := funext fun l => h l 1
  simp only [surfaceBivector_apply, planeForm, Fin.sum_univ_four, h0, h1, Matrix.det_fin_two,
    Matrix.sub_apply, Matrix.single_apply]
  fin_cases k <;> fin_cases l <;> simp <;> ring

private theorem toQuaternionBundle_wallLine (r : ℝ) :
    (wallLine r).toQuaternionBundle = wallBundle.stretch (wallStretch r) :=
  LineBundle.toQuaternionBundle_stretch (T := wallFrame) _ _

/-- The product of the sphere and a square torus with other metrics. -/
private def factorStretch (G : roundSphere.Stretch) (r : ℝ) : wallFrame.Stretch :=
  G.prod (squareTorus.homothety r)

private theorem stretch_factorStretch (G : roundSphere.Stretch) (r : ℝ) :
    wallFrame.stretch (factorStretch G r) =
      (roundSphere.stretch G).prod (squareTorus.stretch (squareTorus.homothety r)) :=
  MetricFrame.stretch_prod _ _

/-- The area form of the sphere for the other metrics. -/
private theorem carryBivector_factorStretch (G : roundSphere.Stretch) (r c : ℝ) :
    wallFrame.carryBivector (wallFrame.stretch (factorStretch G r)) (fun _ => surfaceBivector c) =
      fun _ => surfaceBivector (Real.exp r ^ 2 * c) := by
  have h1 : (wallFrame.stretch (factorStretch G r)).carryBivector wallFrame
      (fun _ => surfaceBivector (Real.exp r ^ 2 * c)) = fun _ => surfaceBivector c :=
    funext fun x => by
      have h1 : (wallFrame.stretch (factorStretch G r)).derivMatrix wallFrame id x =
          productTurn (G.toFun x.1) (Real.exp r • 1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        refine wallFrame.eq_of_sum_smul_frame_eq (x := x) fun i =>
          (MetricFrame.mfderiv_frame_eq_sum (wallFrame.stretch (factorStretch G r)) wallFrame id x
            i).symm.trans ?_
        rw [mfderiv_id]
        rfl
      have h2 := (G.det_pos x.1).ne'
      refine PiLp.ext fun p => PiLp.ext fun q => ?_
      rw [MetricFrame.carryBivector_apply, h1, sum_productTurn_surfaceBivector, det_productTurn,
        Matrix.det_smul, Matrix.det_one, Fintype.card_fin, surfaceBivector_apply,
        surfaceBivector_apply]
      field_simp
  rw [← h1, MetricFrame.carryBivector_carryBivector, MetricFrame.carryBivector_self]

/-- The bundle of the wall over these products. -/
private def factorBundle (G : roundSphere.Stretch) (r : ℝ) :
    QuaternionBundle (wallFrame.stretch (factorStretch G r)) :=
  wallBundle.stretch (factorStretch G r)

/-- The charge and the dimension do not depend on the metric. -/
private theorem isEquivalence_factorBundle (G : roundSphere.Stretch) (r : ℝ) :
    (factorBundle G r).IsEquivalence (wallLine 0).toQuaternionBundle (.refl _)
      (fun _ => .refl ℝ ℍ[ℝ]) univ := by
  refine .of_compactSpace rfl rfl ?_ (fun _ _ _ => rfl) fun k l x hx hk hl =>
    wallBundle.toMetricBundle.isIdentification_refl.isCovered k l x hx hk hl
  have h := (wallFrame.isPositive_stretch (factorStretch G r)).trans
    (wallFrame.isPositive_stretch (wallStretch 0)).symm
  rwa [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans] at h

/-- **Regular solutions**: the sphere is large compared with the torus. -/
private theorem isRegularPoint_of_area {G : roundSphere.Stretch} {r : ℝ}
    (hG : 400 * π ^ 3 / Real.exp r ^ 2 < (roundSphere.stretch G).volume.real univ)
    {A : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace}
    (hA : (factorBundle G r).IsSolution 0 A) :
    (0 : Perturbation (factorBundle G r)).IsRegularPoint 4 A := by
  have h := stretch_factorStretch G r
  obtain ⟨κ, hκ⟩ := (roundSphere.stretch G).exists_hasPlaneFactor_prod
    (isParallel_squareTorus.stretch_homothety r)
  rw [← h] at hκ
  have hE := isEquivalence_factorBundle G r
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  refine QuaternionBundle.isRegularPoint_of_surjective (hE.hasDimension_four hA.isConnection le_rfl)
    (hκ.surjective_of_sides (congrArg MetricFrame.frame h) (hasSides_homothety r) hA (fun x => ?_)
      ?_)
  · have h1 := isOddTorus_wallLine (r := 0) (x := x)
    obtain ⟨V, p, q, h2, h3⟩ := h1.exists_frame
    exact ⟨h1.1, h1.2, h1.3, V, p, q, ⟨h2.1, h2.2⟩, h3⟩
  · have h1 := hE.charge_eq_half QuaternionBundle.isConnection_zero
    rw [QuaternionBundle.charge, inv_mul_eq_iff_eq_mul₀ (by positivity)] at h1
    have h2 : √π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
    rw [h1, div_mul_div_comm, ← sq, ← sq, div_pow, h2]
    exact lt_of_eq_of_lt (by ring) (mul_lt_mul_of_pos_left hG (by positivity))

/-- The numbers of the bundle of the wall over such a product. -/
private def HasWallNumbers (G : roundSphere.Stretch) (r : ℝ) : Prop :=
  (factorBundle G r).HasNumbers (fun _ => surfaceBivector (Real.exp r ^ 2 / π)) (-2) 2

/-- The numbers are the same along a path of regular metrics. -/
private theorem HasWallNumbers.of_path {g : ℝ → roundSphere.Stretch}
    (hg : MetricFrame.IsSmoothFamily g) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ A, (factorBundle (g s) (ρ s)).IsSolution 0 A →
      (0 : Perturbation (factorBundle (g s) (ρ s))).IsRegularPoint 4 A)
    (h : HasWallNumbers (g 0) (ρ 0)) : HasWallNumbers (g 1) (ρ 1) := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : ConnectedSpace (FlatTorus 2) := inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 2)))
  have h1 : MetricFrame.IsSmoothFamily fun s => factorStretch (g s) (ρ s) :=
    hg.prod (squareTorus.isSmoothFamily_homothety.comp hρ)
  have h2 := (isEquivalence_factorBundle 1 0).charge_eq_half
    ((wallBundle.isConnection_components _).2 wallBundle.isConnection_zero)
  have h3 (s : ℝ) := carryBivector_factorStretch (g s) (ρ s) (1 / π)
  simp only [mul_one_div] at h3
  rw [HasWallNumbers, ← h3] at h ⊢
  refine QuaternionBundle.HasNumbers.of_metrics h1
    (isOddTorus_wallLine (r := 0) (x := Classical.arbitrary _)).source_ne_univ ?_ hreg
    ((MetricFrame.isSurfaceTimesPlane_iff.1 isSurfaceTimesPlane_wallFrame).isClosedBivector _) h
  rw [factorBundle, QuaternionBundle.charge_stretch _ wallBundle.isConnection_zero,
    QuaternionBundle.charge, inv_mul_eq_iff_eq_mul₀ (by positivity)] at h2
  rw [h2]
  linarith [sq_pos_of_pos Real.pi_pos]

/-- The bundles near the wall are those for the round sphere. -/
private theorem of_wallLine {r : ℝ} {p : ∀ G : wallFrame.Stretch,
      QuaternionBundle (wallFrame.stretch G) → Prop}
    (h : p (wallStretch r) (wallLine r).toQuaternionBundle) :
    p (factorStretch 1 r) (factorBundle 1 r) := by
  have h1 : p (wallStretch r) (wallBundle.stretch (wallStretch r)) :=
    toQuaternionBundle_wallLine r ▸ h
  rwa [wallStretch_eq_prod] at h1

/-- **Round spheres**: the torus is smaller than the sphere. -/
private theorem hasWallNumbers_one {r : ℝ} (hr : 0 < r) : HasWallNumbers 1 r := by
  obtain ⟨δ, hδ, h⟩ := exists_hasNumbers_wallLine
  obtain ⟨r₀, hr₀⟩ : (Ioo 0 δ).Nonempty := nonempty_Ioo.2 hδ
  have h0 : HasWallNumbers 1 r₀ := of_wallLine (p := fun _ F => F.HasNumbers
    (fun _ => surfaceBivector (Real.exp r₀ ^ 2 / π)) (-2) 2) (h r₀ hr₀)
  have h1 := HasWallNumbers.of_path (g := fun _ => 1) (MetricFrame.isSmoothFamily_const 1)
    (ρ := fun s => (1 - s) * r₀ + s * r) (by fun_prop) (fun s hs => of_wallLine
      (p := fun _ F => ∀ A, F.IsSolution 0 A → (0 : Perturbation F).IsRegularPoint 4 A) fun A hA =>
        (exists_hasGap_and_isRegularPoint (convex_Ioi (0 : ℝ) hr₀.1 hr (sub_nonneg.2 hs.2) hs.1
          (sub_add_cancel 1 s)) hA).2) (by simpa using h0)
  simpa using h1

/-- The areas for the metrics of a path are bounded below. -/
private theorem exists_forall_lt_volume {g : ℝ → roundSphere.Stretch}
    (hg : MetricFrame.IsSmoothFamily g) (c : ℝ) : ∃ r > 0, ∀ s ∈ Icc (0 : ℝ) 1,
      c / Real.exp r ^ 2 < (roundSphere.stretch (g s)).volume.real univ := by
  have h1 : {z : ℝ × ℝ | c / Real.exp z.1 ^ 2 < (roundSphere.stretch (g z.2)).volume.real univ} ∈
      atTop ×ˢ 𝓝ˢ (Icc 0 1) := isCompact_Icc.mem_prod_nhdsSet_of_forall fun s _ => by
    obtain ⟨C, hC, h1⟩ := hg.exists_volume_le isCompact_univ (fun _ x hx => (hx trivial).elim) s
    have hC0 : (0 : ℝ) < C := zero_lt_one.trans_le hC
    have h2 : Tendsto (fun r => c / Real.exp r ^ 2) atTop (𝓝 0) :=
      ((tendsto_pow_atTop two_ne_zero).comp Real.tendsto_exp_atTop).const_div_atTop c
    filter_upwards [(h2.eventually_lt_const (div_pos Real.pi_pos hC0)).prod_mk h1] with z hz
    refine hz.1.trans_le ((div_le_iff₀' hC0).2 ?_)
    have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _))
      (hz.2.2 univ)
    rwa [← Measure.real_def, volume_roundSphere, ENNReal.toReal_mul] at h3
  obtain ⟨r, hr, hr0⟩ := ((Eventually.curry h1).and (eventually_gt_atTop 0)).exists
  exact ⟨r, hr0, fun s hs => hr.self_of_nhdsSet s hs⟩

/-- **Metrics of large area** on the sphere. -/
private theorem hasWallNumbers_zero {G : roundSphere.Stretch} (hG : ∀ x, (G.toFun x).PosDef)
    (hv : 400 * π ^ 3 < (roundSphere.stretch G).volume.real univ) : HasWallNumbers G 0 := by
  have h01 (s : ℝ) : Real.smoothTransition s ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  let g (s : ℝ) : roundSphere.Stretch :=
    MetricFrame.Stretch.line 1 G (fun _ => .one) hG ⟨Real.smoothTransition s, h01 s⟩
  have hg : MetricFrame.IsSmoothFamily g := (MetricFrame.isSmoothFamily_const 1).line
    (MetricFrame.isSmoothFamily_const G) _ _ Real.smoothTransition.contDiff h01
  have hg0 : g 0 = 1 := MetricFrame.Stretch.ext (funext fun x => by
    simp [g, MetricFrame.Stretch.line])
  have hg1 : g 1 = G := MetricFrame.Stretch.ext (funext fun x => by
    simp [g, MetricFrame.Stretch.line])
  obtain ⟨r, hr, h⟩ := exists_forall_lt_volume hg (400 * π ^ 3)
  have h1 := HasWallNumbers.of_path hg (ρ := fun _ => r) contDiff_const
    (fun s hs A => isRegularPoint_of_area (h s hs)) (hg0 ▸ hasWallNumbers_one hr)
  have h2 := HasWallNumbers.of_path (MetricFrame.isSmoothFamily_const G)
    (ρ := fun s => (1 - s) * r) (by fun_prop) (fun s hs A => isRegularPoint_of_area
      ((div_le_self (by positivity) (one_le_pow₀ (Real.one_le_exp
        (mul_nonneg (sub_nonneg.2 hs.2) hr.le)))).trans_lt hv)) (by simpa [hg1] using h1)
  simpa using h2

/-- The product for the metric `G` of the sphere. -/
private theorem stretch_factorStretch_zero (G : roundSphere.Stretch) :
    wallFrame.stretch (factorStretch G 0) = (roundSphere.stretch G).prod squareTorus := by
  have h : squareTorus.homothety 0 = 1 := MetricFrame.Stretch.ext (funext fun _ => by
    show Real.exp 0 • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1
    rw [Real.exp_zero, one_smul])
  rw [stretch_factorStretch, h, MetricFrame.stretch_one]

variable {S : MetricFrame (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 2}
  {T : MetricFrame ((𝓡 2).prod (𝓡 2)) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) 4}
  {φ : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)} (hT : T.frame = (S.prod squareTorus).frame)
include hT

/-- The area forms of isometric spheres. -/
private theorem surfaceBivector_eq_sum {G : roundSphere.Stretch}
    (hφ : S.IsIsometry (roundSphere.stretch G) φ) (c : ℝ)
    {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2} (hx : x.1 ∈ φ.source)
    (k l : Fin 4) : surfaceBivector c k l = ∑ p, ∑ q,
      T.derivMatrix (wallFrame.stretch (factorStretch G 0)) (φ.prod (.refl _)) x p k *
        T.derivMatrix (wallFrame.stretch (factorStretch G 0)) (φ.prod (.refl _)) x q l *
          surfaceBivector c p q := by
  obtain ⟨R, hR, h1⟩ := hφ.exists_turn x.1 hx
  have h2 : T.derivMatrix (wallFrame.stretch (factorStretch G 0)) (φ.prod (.refl _)) x =
      productTurn R (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine MetricFrame.eq_of_sum_smul_frame_eq _ (x := φ.prod (.refl _) x) fun i =>
      (MetricFrame.mfderiv_frame_eq_sum T _ _ x i).symm.trans ?_
    rw [hT, stretch_factorStretch_zero]
    exact MetricFrame.mfderiv_prodMap_frame (T₁ := S) (T := roundSphere.stretch G)
      (T₁' := squareTorus) (T' := squareTorus) (g := id) (B := 1)
      ((hφ.isPositive.contMDiffAt hx).mdifferentiableAt (by simp)) mdifferentiableAt_id h1
      (fun j => by
        rw [mfderiv_id]
        simp [Matrix.one_apply]) i
  rw [h2, sum_productTurn_surfaceBivector, (Matrix.mem_specialOrthogonalGroup_iff.1 hR).2, one_mul]

variable {F : QuaternionBundle T} {U : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 →
  ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

omit hT in
/-- Isomorphisms of bundles do not depend on the metric. -/
private theorem isCovered_stretch {B : QuaternionBundle wallFrame} {G : wallFrame.Stretch}
    (h : F.IsCovered (B.stretch G).toMetricBundle (φ.prod (.refl _)) U) (G' : wallFrame.Stretch) :
    F.IsCovered (B.stretch G').toMetricBundle (φ.prod (.refl _)) U := fun k l x => h k l x

variable (hU : F.IsEquivalence (wallLine 0).toQuaternionBundle (φ.prod (.refl _)) U univ)
include hU

/-- The metric of the sphere in the frames of the round one. -/
private theorem exists_isIsometry : φ.source = univ ∧ ∃ G : roundSphere.Stretch,
    (∀ x, (G.toFun x).PosDef) ∧ S.IsIsometry (roundSphere.stretch G) φ ∧
      S.volume.real univ = (roundSphere.stretch G).volume.real univ := by
  have h1 : φ.source ×ˢ (univ : Set (FlatTorus 2)) = univ := hU.source_eq
  have h2 : φ.target ×ˢ (univ : Set (FlatTorus 2)) = univ := hU.target_eq
  have hs : φ.source = univ := eq_univ_of_forall fun x => (h1.ge (mem_univ (x, 0))).1
  have ht : φ.target = univ := eq_univ_of_forall fun x => (h2.ge (mem_univ (x, 0))).1
  have h3 := hU.isPositive.trans (wallFrame.isPositive_stretch (wallStretch 0))
  rw [OpenPartialHomeomorph.trans_refl] at h3
  have h4 : S.IsPositive roundSphere φ := .of_prod (T' := squareTorus)
    ⟨h3.contMDiffOn, h3.contMDiffOn_symm, hT ▸ h3.exists_matrix⟩
  obtain ⟨G, hG, h5⟩ := MetricFrame.exists_isIsometry_stretch h4 (φ := fun _ => 1) contMDiff_const
    (fun _ => zero_le_one) (fun _ => le_rfl) (ht ▸ subset_univ _)
  have h6 : S.IsIsometry (roundSphere.stretch G) φ :=
    ⟨h4.contMDiffOn, h4.contMDiffOn_symm, fun x hx =>
      (h5 isOpen_univ fun _ _ => rfl).exists_turn x ⟨hx, mem_univ x⟩⟩
  refine ⟨hs, G, fun x => (hG x).1, h6, ?_⟩
  have h7 := h6.setIntegral_image (s := univ) hs.ge fun _ => (1 : ℝ)
  rw [← hs, φ.image_source_eq_target, ht, hs] at h7
  simpa using h7.symm

/-- **The numbers of a sphere of large area**, times the square torus: that of a point is `-2`, and
that of two copies of the sphere is `2`. -/
theorem QuaternionBundle.hasNumbers_of_area
    {κ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → ℝ} (hκ : T.HasPlaneFactor κ)
    (hS : 400 * π ^ 3 < S.volume.real univ) :
    F.HasNumbers (fun _ => surfaceBivector (1 / π)) (-2) 2 := by
  obtain ⟨hs, G, hG, hφ, hv⟩ := exists_isIsometry hT hU
  have hr := hasWallNumbers_zero hG (hv ▸ hS)
  have h1 := stretch_factorStretch_zero G
  obtain ⟨κ', hκ'⟩ := (roundSphere.stretch G).exists_hasPlaneFactor_prod isParallel_squareTorus
  have h2 : T.IsIsometry (wallFrame.stretch (factorStretch G 0)) (φ.prod (.refl _)) := by
    have h2 := hφ.prod (MetricFrame.isIdentification_refl_iff (T := squareTorus).2 rfl).isIsometry
    rw [h1]
    exact ⟨h2.contMDiffOn, h2.contMDiffOn_symm, hT ▸ h2.exists_turn⟩
  have h3 := hU.isCovered
  rw [toQuaternionBundle_wallLine] at h3
  have h4 : F.IsEquivalence (factorBundle G 0) (φ.prod (.refl _)) U univ :=
    .of_compactSpace hU.source_eq hU.target_eq h2.isPositive hU.map_mul (isCovered_stretch h3 _)
  rw [HasWallNumbers, Real.exp_zero, one_pow] at hr
  exact hr.of_isEquivalence h4 h2 ((h1 ▸ hκ').isClosedBivector _) (hκ.isClosedBivector _)
    fun x k l => surfaceBivector_eq_sum hT hφ _ (hs ▸ mem_univ _) k l

end FurtherProofs.InstantonKnot
