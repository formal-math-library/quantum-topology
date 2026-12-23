/-
Admissible curves of closed 3-manifolds and the closed oriented surfaces that they cross.
-/
import Canon.Lemmas.InstantonFloer.Admissible.AdmissibleCurve
import Canon.Lemmas.InstantonFloer.SmoothSurface
import Canon.Lemmas.Links5.SuturedClosure.DualMap
import Canon.Lemmas.Manifold.AngularFibre
import Canon.Lemmas.Manifold.EquationBicollar

/-!
# Admissible curves and surfaces

The surfaces in the definition of an admissible curve are regular fibres of maps to the circle.  In
a closed oriented 3-manifold these are the embedded closed oriented surfaces.

## Main results

* `InstantonFloer.Admissible.exists_surface_of_circleMap`,
  `InstantonFloer.Admissible.exists_circleMap_of_surface`: regular fibres and surfaces.
* `InstantonFloer.Admissible.isAdmissibleCurve_iff_exists_surface`: the admissible curves are those
  that cross a closed oriented surface an odd number of times.
-/

open Function Manifold Module Set Topology Filter
open scoped ContDiff

namespace InstantonFloer.Admissible

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y]

/-- The part of a regular fibre of a map to the circle in an open and closed set is a closed
oriented surface. -/
theorem exists_surface_of_circleMap (o : Manifold.Orientation (𝓡 3) Y) {θ : Y → ℂ}
    (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) (hn : ∀ x, ‖θ x‖ = 1)
    (hr : ∀ x, θ x = 1 → Manifold.angularForm (𝓡 3) θ x ≠ 0) {P : Set Y} (hP : IsClopen P) :
    ∃ (X : BordismB.ClosedOrientedManifold 2) (f : X.carrier → Y),
      IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f ∧ range f = P ∩ {x | θ x = 1} := by
  let O : TopologicalSpace.Opens Y := ⟨P ∩ {x | 0 < (θ x).re}, hP.isOpen.inter
    (isOpen_lt continuous_const (Complex.continuous_re.comp hθ.continuous))⟩
  have hO : ∀ x ∈ O, ((θ x).im = 0 ↔ θ x = 1) := fun x hx =>
    ⟨fun h => Complex.ext ((abs_of_pos hx.2).symm.trans ((Complex.abs_re_eq_norm.2 h).trans (hn x)))
      h, fun h => by simp [h]⟩
  have hval : ContMDiff (𝓡 3) (𝓡 3) ∞ (Subtype.val : O → Y) := contMDiff_subtype_val
  have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (θ y).im :=
    Complex.imCLM.contMDiff.comp hθ
  obtain ⟨X, _, _, _, oX, ι, hι, hιr, hιs, hιd⟩ := exists_orientedLevel (k := 2)
    (o.restrictOpens O) (him.comp hval) (fun _ _ => BoundarylessManifold.isInteriorPoint)
    (fun x hx h0 => by
      rw [mfderiv_comp x (him.mdifferentiableAt (by simp)) (hval.mdifferentiableAt (by simp)),
        mfderiv_opens_subtype_val] at h0
      exact mfderiv_im_ne_zero (hθ.mdifferentiableAt (by simp)) ((hO x x.2).1 hx)
        (hr x ((hO x x.2).1 hx)) h0) (by simp)
  let f : X → Y := Subtype.val ∘ ι
  have hfe : IsEmbedding f := IsEmbedding.subtypeVal.comp hι
  have hfs : ContMDiff (𝓡 2) (𝓡 3) ∞ f := hval.comp hιs
  have hfd : ∀ a, Injective (mfderiv (𝓡 2) (𝓡 3) f a) := fun a => by
    rw [mfderiv_comp a (hval.mdifferentiableAt (by simp)) (hιs.mdifferentiableAt (by simp)),
      mfderiv_opens_subtype_val]
    exact hιd a
  have hfr : range f = P ∩ {x | θ x = 1} := by
    ext y
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨(ι a).2.1, (hO _ (ι a).2).1 (hιr.subset (mem_range_self a))⟩
    · rintro ⟨hy, h1⟩
      have hyO : y ∈ O := ⟨hy, by
        show 0 < (θ y).re
        rw [show θ y = 1 from h1, Complex.one_re]; exact one_pos⟩
      obtain ⟨a, ha⟩ := hιr.superset (show (⟨y, hyO⟩ : O) ∈ _ from (hO y hyO).2 h1)
      exact ⟨a, congrArg Subtype.val ha⟩
  have : CompactSpace X := ⟨hfe.isCompact_iff.2 (by
    rw [image_univ, hfr]
    exact (hP.isClosed.inter (isClosed_singleton.preimage hθ.continuous)).isCompact)⟩
  have : T2Space X := hfe.t2Space
  exact ⟨{ carrier := X, orientation := oX }, f,
    isSmoothEmbedding_of_injective_mfderiv (by simp) hfs hfe.injective hfd, hfr⟩

/-- A closed oriented surface in an oriented 3-manifold is a regular fibre of a map to the
circle. -/
theorem exists_circleMap_of_surface (o : Manifold.Orientation (𝓡 3) Y)
    {X : BordismB.ClosedOrientedManifold 2} {f : X.carrier → Y}
    (hf : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f) :
    ∃ θ : C^∞⟮𝓡 3, Y; 𝓡 1, Circle⟯, (∀ x, θ x = 1 ↔ x ∈ range f) ∧
      ∀ x, θ x = 1 → mfderiv (𝓡 3) (𝓡 1) θ x ≠ 0 := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have hf' := Published3.isEmbeddedSubmanifold_of_isSmoothEmbedding hf
  obtain ⟨u, hu, hu0⟩ := exists_surfaceEquation o hf'
  obtain ⟨c, ε, hε, hc, hc0, -, hcu⟩ := exists_bicollar_of_equation hu hf'.contMDiff
    hf'.isEmbedding.injective hf'.injective_mfderiv (by simp) (fun x => (hu0 x).1)
    (fun x => (hu0 x).2) (fun _ => BoundarylessManifold.isInteriorPoint) isOpen_univ
    (fun _ => mem_univ _)
  have huc := hu.continuous
  have hn : ∀ x, map c (𝓝 (0, x)) = 𝓝 (f x) := fun x => by rw [(hc (0, x)).map_nhds_eq', hc0]
  have hs (x : X.carrier) : ∀ᶠ p : ℝ × X.carrier in 𝓝 (0, x), |p.1| < ε :=
    (isOpen_lt continuous_fst.abs continuous_const).mem_nhds (by simpa using hε)
  -- near the surface the equation has no other zeros
  have hmem : ∀ y ∈ range f, ∀ᶠ z in 𝓝 y, u z = 0 → z ∈ range f := by
    rintro _ ⟨x, rfl⟩
    rw [← hn, eventually_map]
    filter_upwards [hs x] with ⟨t, x'⟩ ht h
    obtain rfl : t = 0 := (hcu _ ht).2.symm.trans h
    exact ⟨x', (hc0 x').symm⟩
  have hcl : ∀ x (s : Set ℝ), (0 : ℝ) ∈ closure s → f x ∈ closure {z | u z ∈ s} := fun x s h0 => by
    have hcx : Tendsto (fun t => c (t, x)) (𝓝 0) (𝓝 (f x)) := by
      rw [← hc0]
      exact (hc.contMDiff.continuous.comp (.prodMk_left x)).tendsto 0
    have hε0 : ∀ᶠ t : ℝ in 𝓝 0, |t| < ε :=
      (isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hε)
    refine mem_closure_iff_frequently.2 (hcx.frequently
      (((mem_closure_iff_frequently.1 h0).and_eventually hε0).mono fun t ht => ?_))
    rw [mem_ofPred_eq, (hcu (t, x) ht.2).2]
    exact ht.1
  have hR : Links5.SuturedClosure.IsTwoSided (𝓡 3) (range f) {z | u z < 0} {z | 0 < u z} := by
    refine ⟨(isCompact_range hf'.contMDiff.continuous).isClosed, ?_, isOpen_lt huc continuous_const,
      isOpen_lt continuous_const huc, ?_, fun y hy => ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨u, .of_forall fun z => hu z, (hu0 x).2, (hmem _ ⟨x, rfl⟩).mono fun z hz => ⟨hz, by
        rintro ⟨x', rfl⟩; exact (hu0 x').1⟩⟩
    · exact disjoint_left.2 fun z (h1 : u z < 0) (h2 : 0 < u z) => h1.not_gt h2
    · filter_upwards [hmem y hy] with z hz
      rcases lt_trichotomy (u z) 0 with h | h | h
      exacts [.inr (.inl h), .inl (hz h), .inr (.inr h)]
    · rintro _ ⟨x, rfl⟩
      exact ⟨hcl x (Iio 0) (by simp), hcl x (Ioi 0) (by simp)⟩
  obtain ⟨θ, hθ⟩ := Links5.SuturedClosure.exists_isDualMap hR
  have hmem : ∀ x, θ x ∈ Metric.sphere (0 : ℂ) 1 := fun x =>
    mem_sphere_zero_iff_norm.2 (hθ.norm_eq_one x)
  let Θ : C^∞⟮𝓡 3, Y; 𝓡 1, Circle⟯ :=
    ⟨fun x => ⟨θ x, hmem x⟩, hθ.contMDiff.codRestrict_sphere hmem⟩
  have hΘ : ∀ x, Θ x = 1 ↔ θ x = 1 := fun x => Subtype.ext_iff
  exact ⟨Θ, fun x => (hΘ x).trans (hθ.eq_one_iff x), fun x hx h => hθ.regular x ((hΘ x).1 hx)
    ((angularForm_coe_circle_eq_zero (Θ.contMDiff.mdifferentiableAt (by simp))).2 h)⟩

omit [T2Space Y] [CompactSpace Y] in
/-- A curve crosses a surface that consists of regular zeros of the angle of `θ` transversely
exactly when the angle has no critical point on the curve there. -/
theorem transverse_iff_of_range_eq {X : BordismB.ClosedOrientedManifold 2} {f : X.carrier → Y}
    (hf : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f) {θ : C^∞⟮𝓡 3, Y; 𝓡 1, Circle⟯} {P : Set Y}
    (hr : range f = P ∩ {x | θ x = 1}) (hθ : ∀ x, θ x = 1 → mfderiv (𝓡 3) (𝓡 1) θ x ≠ 0)
    {c : C^∞⟮𝓡 1, Circle; 𝓡 3, Y⟯} (hc : ∀ z, Injective (mfderiv (𝓡 1) (𝓡 3) c z)) :
    Transverse (𝓡 2) (𝓡 1) (𝓡 3) f c ↔
      ∀ z, c z ∈ P → θ (c z) = 1 → mfderiv (𝓡 1) (𝓡 1) (θ ∘ c) z ≠ 0 := by
  have hf' := Published3.isEmbeddedSubmanifold_of_isSmoothEmbedding hf
  have hθd : ∀ x, MDifferentiableAt (𝓡 3) (𝓡 1) θ x := fun x =>
    θ.contMDiff.mdifferentiableAt (by simp)
  rw [FurtherTheory.transverse_iff_range_inf_eq_bot (by simp) hf'.injective_mfderiv hc]
  have key : ∀ a z, f a = c z → (LinearMap.range (show EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡 2) (𝓡 3) f a).toLinearMap ⊓
      LinearMap.range (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 3) from
        mfderiv (𝓡 1) (𝓡 3) c z).toLinearMap = ⊥ ↔ mfderiv (𝓡 1) (𝓡 1) (θ ∘ c) z ≠ 0) := by
    intro a z haz
    let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 2) (𝓡 3) f a
    let B : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 1) (𝓡 3) c z
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      mfderiv (𝓡 3) (𝓡 1) θ (c z)
    have h1 : θ (c z) = 1 := haz ▸ (hr.subset (mem_range_self a)).2
    have hD : D ≠ 0 := hθ _ h1
    have hDA : ∀ u, D (A u) = 0 := fun u => by
      have h2 : mfderiv (𝓡 2) (𝓡 1) (θ ∘ f) a = (mfderiv (𝓡 3) (𝓡 1) θ (f a)).comp A :=
        mfderiv_comp a (hθd _) (hf'.contMDiff.mdifferentiableAt (by simp))
      rw [show θ ∘ f = fun _ => 1 from funext fun x => (hr.subset (mem_range_self x)).2,
        mfderiv_const, haz] at h2
      exact (DFunLike.congr_fun h2 u).symm
    have hDB : mfderiv (𝓡 1) (𝓡 1) (θ ∘ c) z = D.comp B :=
      mfderiv_comp z (hθd _) (c.contMDiff.mdifferentiableAt (by simp))
    have hAD : LinearMap.range A.toLinearMap = LinearMap.ker D.toLinearMap := by
      refine Submodule.eq_of_le_of_finrank_le (by rintro _ ⟨u, rfl⟩; exact hDA u) ?_
      have h2 := D.toLinearMap.finrank_range_add_finrank_ker
      have h3 := Submodule.one_le_finrank_iff.2 (mt LinearMap.range_eq_bot.1 fun h =>
        hD (ContinuousLinearMap.coe_injective h))
      have h4 : finrank ℝ (LinearMap.range A.toLinearMap) = finrank ℝ (EuclideanSpace ℝ (Fin 2)) :=
        LinearMap.finrank_range_of_inj (hf'.injective_mfderiv a)
      simp only [finrank_euclideanSpace_fin] at h2 h4
      omega
    have h1d : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
    show LinearMap.range A.toLinearMap ⊓ LinearMap.range B.toLinearMap = ⊥ ↔ _
    rw [hDB, hAD]
    refine ⟨fun h h0 => ?_, fun h => (Submodule.eq_bot_iff _).2 ?_⟩
    · let v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
      have h2 : B v ∈ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) :=
        h ▸ ⟨DFunLike.congr_fun h0 v, v, rfl⟩
      have h3 : v = 0 := hc z (((Submodule.mem_bot ℝ).1 h2).trans (map_zero B).symm)
      simp [v] at h3
    · rintro _ ⟨h2, v, rfl⟩
      by_contra h3
      have hv : v ≠ 0 := fun h0 => h3 (by rw [h0, map_zero])
      refine h (ContinuousLinearMap.ext fun v' => ?_)
      obtain ⟨r, rfl⟩ := exists_smul_eq_of_finrank_eq_one h1d hv v'
      exact ((D.comp B).map_smul r v).trans ((congrArg (r • ·) h2).trans (smul_zero r))
  refine ⟨fun h z hz h1 => ?_, fun h a z haz => ?_⟩
  · obtain ⟨a, ha⟩ := hr.superset ⟨hz, h1⟩
    exact (key a z ha).1 (h a z ha)
  · obtain ⟨hz, h1⟩ := hr.subset (mem_range_self a)
    exact (key a z haz).2 (h z (haz ▸ hz) (haz ▸ h1))

/-- **Admissible curves and surfaces.** A subset `w` of a closed oriented 3-manifold is an
admissible curve if and only if it is the union of finitely many disjoint smoothly embedded circles
and in every component of the manifold there is an embedded closed oriented surface that crosses `w`
transversely in an odd number of points. -/
theorem isAdmissibleCurve_iff_exists_surface (o : Manifold.Orientation (𝓡 3) Y) {w : Set Y} :
    IsAdmissibleCurve o w ↔ ∃ (n : ℕ) (c : Fin n → C^∞⟮𝓡 1, Circle; 𝓡 3, Y⟯),
      (∀ k, IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (c k)) ∧
      (Pairwise fun k l => Disjoint (range (c k)) (range (c l))) ∧ w = ⋃ k, range (c k) ∧
      ∀ y : Y, ∃ (X : BordismB.ClosedOrientedManifold 2) (f : X.carrier → Y),
        IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f ∧ range f ⊆ connectedComponent y ∧
          (∀ k, Transverse (𝓡 2) (𝓡 1) (𝓡 3) f (c k)) ∧ Odd (w ∩ range f).ncard := by
  have : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have : LocallyConnectedSpace Y := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
  have hinj {L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 3)} (hL : L ≠ 0) :
      Injective L := (injective_iff_map_eq_zero L).2 fun v hv => by_contra fun h0 => hL <|
    ContinuousLinearMap.ext fun v' => by
      obtain ⟨r, rfl⟩ := exists_smul_eq_of_finrank_eq_one (K := ℝ) finrank_euclideanSpace_fin h0 v'
      rw [map_smul, hv, smul_zero, zero_apply]
  constructor
  · rintro ⟨n, c, hc, hd, rfl, h⟩
    refine ⟨n, c, fun k => isSmoothEmbedding_of_injective_mfderiv (by simp) (c k).contMDiff
      (hc k).1.injective fun z => hinj ((hc k).2 z), hd, rfl, fun y => ?_⟩
    obtain ⟨θ, hr, ht, ho⟩ := h y
    have hθd : ∀ x, MDifferentiableAt (𝓡 3) (𝓡 1) θ x := fun x =>
      θ.contMDiff.mdifferentiableAt (by simp)
    obtain ⟨X, f, hf, hfr⟩ := exists_surface_of_circleMap o (θ := fun x => θ x)
      (contMDiff_coe_sphere.comp θ.contMDiff) (fun x => Circle.norm_coe _)
      (fun x hx h0 => hr x (Circle.coe_eq_one.1 hx) ((angularForm_coe_circle_eq_zero (hθd x)).1 h0))
      ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩ (P := connectedComponent y)
    simp only [Circle.coe_eq_one] at hfr
    refine ⟨X, f, hf, hfr.trans_subset inter_subset_left, fun k =>
      (transverse_iff_of_range_eq hf hfr hr fun z => hinj ((hc k).2 z)).2 fun z _ => ht k z, ?_⟩
    convert! ho using 2
    rw [hfr]
    ext x
    simp [and_comm]
  · rintro ⟨n, c, hc, hd, rfl, h⟩
    have hc' := fun k => Published3.isEmbeddedSubmanifold_of_isSmoothEmbedding (hc k)
    refine ⟨n, c, fun k => ⟨(hc' k).isEmbedding, fun z h0 => ?_⟩, hd, rfl, fun y => ?_⟩
    · have h1 : EuclideanSpace.single (0 : Fin 1) (1 : ℝ) = 0 := (hc' k).injective_mfderiv z
        ((DFunLike.congr_fun h0 _).trans (DFunLike.congr_fun h0 0).symm)
      simp at h1
    · obtain ⟨X, f, hf, hfy, ht, ho⟩ := h y
      obtain ⟨θ, hθ, hr⟩ := exists_circleMap_of_surface o hf
      have hfr : range f = univ ∩ {x | θ x = 1} := by ext x; simp [hθ]
      refine ⟨θ, hr, fun k z => (transverse_iff_of_range_eq hf hfr hr
        (hc' k).injective_mfderiv).1 (ht k) z (mem_univ _), ?_⟩
      convert! ho using 2
      ext x
      simp only [hθ]
      exact and_congr_right fun _ => ⟨fun h => h.1, fun h => ⟨h, hfy h⟩⟩

end InstantonFloer.Admissible
