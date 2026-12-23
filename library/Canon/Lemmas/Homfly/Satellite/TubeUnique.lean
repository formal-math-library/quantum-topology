/-
Satellites do not depend on the tubular family.
-/
import Canon.Homfly.SkeinPushMap
import Canon.Lemmas.Homfly.Satellite.TubeExistence
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Independence of the tubular family

Two tubular families of a framed link agree on the core circles, and at a point of a core the
convex combinations of their differentials have positive determinant, because there both send the
core direction to the velocity and the vertical direction to a positive multiple of the framing
plus a multiple of the velocity.  So the straight homotopy between them consists of embeddings
near the cores, and a radial squeeze carries the thickened annulus there.

## Main results

* `Homfly.IsTubularFamily.mk_push_eq`: the satellites of two families are isotopic.
* `Homfly.IsTubularFamily.pushMap_eq`: the two maps of skeins are equal.
* `Homfly.IsTubularFamily.mk_push_eq_of_isEmbeddingFamily`,
  `Homfly.IsTubularFamily.pushMap_eq_of_isEmbeddingFamily`: the same over a surface that holds
  both families.
-/

noncomputable section

namespace Homfly

open Set Function Filter Annulus
open Braid.ClosedBraid (cyl)
open scoped ContDiff Topology

/-- A map with bijective differential, made a map over the parameter line, is injective near each
point. -/
theorem exists_injOn_nhds_paramMap {P : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {q : ℝ × EuclideanSpace ℝ (Fin 3)} (hP : ContDiffAt ℝ ∞ P q)
    (hdet : (fderiv ℝ (fun x => P (q.1, x)) q.2).det ≠ 0) :
    ∃ U ∈ 𝓝 q, InjOn (fun r => (r.1, P r)) U := by
  have hd : HasFDerivAt P (fderiv ℝ P q) q := (hP.differentiableAt (by simp)).hasFDerivAt
  have hx : HasFDerivAt (fun x => P (q.1, x)) _ q.2 :=
    hd.comp q.2 (hasFDerivAt_prodMk_right q.1 q.2)
  let A := (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))).prod (fderiv ℝ P q)
  have hA : Injective A.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨a, w⟩ h
    obtain ⟨ha, hw⟩ := Prod.mk.inj h
    change a = 0 at ha
    subst a
    have h2 : fderiv ℝ (fun x => P (q.1, x)) q.2 w = 0 := by
      rw [hx.fderiv]
      exact hw
    let B := (fderiv ℝ (fun x => P (q.1, x)) q.2).toContinuousLinearEquivOfDetNeZero hdet
    have : B w = B 0 := by
      rw [map_zero]
      exact h2
    rw [B.injective this]
    rfl
  let e := (LinearEquiv.ofBijective A.toLinearMap
    ⟨hA, LinearMap.surjective_of_injective hA⟩).toContinuousLinearEquiv
  have hS : HasStrictFDerivAt (fun r => (r.1, P r))
      (e : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3)) q := by
    refine (contDiffAt_fst.prodMk hP).hasStrictFDerivAt' ?_ (n := ∞) (by simp)
    exact (hasFDerivAt_fst.prodMk hd).congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  exact ⟨_, (hS.toOpenPartialHomeomorph _).open_source.mem_nhds
    hS.mem_toOpenPartialHomeomorph_source, (hS.toOpenPartialHomeomorph _).injOn⟩

/-- Finitely many paths of maps that are injective together on a compact set, with invertible
differentials there, are injective together near it, the time being kept. -/
theorem exists_injOn_paramMaps {k : ℕ} {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : IsCompact C)
    {P : Fin k → ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hP : ∀ i, ∀ q : ℝ × EuclideanSpace ℝ (Fin 3), q.2 ∈ C → ContDiffAt ℝ ∞ (P i) q)
    (hdet : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ C, (fderiv ℝ (fun x => P i (u, x)) p).det ≠ 0)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j, ∀ p ∈ C, ∀ q ∈ C,
      P i (u, p) = P j (u, q) → i = j ∧ p = q) :
    ∃ V : Set (Fin k × ℝ × EuclideanSpace ℝ (Fin 3)), IsOpen V ∧ univ ×ˢ (Icc 0 1 ×ˢ C) ⊆ V ∧
      InjOn (fun q => (q.2.1, P q.1 q.2)) V := by
  have hK : InjOn (fun q : Fin k × ℝ × EuclideanSpace ℝ (Fin 3) => (q.2.1, P q.1 q.2))
      (univ ×ˢ (Icc 0 1 ×ˢ C)) := by
    rintro ⟨i, u, p⟩ ⟨-, hu, hp⟩ ⟨j, u', q⟩ ⟨-, -, hq⟩ e
    obtain ⟨rfl, e2⟩ := Prod.mk.inj e
    obtain ⟨rfl, rfl⟩ := hinj u hu i j p hp q hq e2
    rfl
  refine hK.exists_isOpen_superset (isCompact_univ.prod (isCompact_Icc.prod hC)) ?_ ?_
  · rintro ⟨i, q⟩ ⟨-, -, hq⟩
    exact continuousAt_prod_of_discrete_left.2
      (continuousAt_fst.prodMk (hP i q hq).continuousAt)
  · rintro ⟨i, u, p⟩ ⟨-, hu, hp⟩
    obtain ⟨U, hU, hUi⟩ := exists_injOn_nhds_paramMap (hP i (u, p) hp) (hdet i u hu p hp)
    refine ⟨{i} ×ˢ U, prod_mem_nhds (by simp) hU, ?_⟩
    rintro ⟨a, x⟩ ⟨ha, hx⟩ ⟨b, y⟩ ⟨hb, hy⟩ e
    change a = i at ha
    change b = i at hb
    subst ha hb
    exact Prod.ext rfl (hUi hx hy e)

namespace IsTubularFamily

variable {k : ℕ} {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k}
  {E E' : Fin k → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- The differential of a tube on the core: the images of the core direction and of the vertical,
and its orientation against the velocity and the field. -/
theorem exists_fderiv_core (hE : IsTubularFamily L E) (i : Fin k) (θ : ℝ) :
    ∃ (D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (e b : ℝ), 0 < e ∧
      HasFDerivAt (E i) D (cyl (3 / 2, 0) θ) ∧
      D !₂[-(3 / 2 * Real.sin θ), 3 / 2 * Real.cos θ, 0] = deriv (L.toFun i) θ ∧
      D vertical = e • L.framing i θ + b • deriv (L.toFun i) θ ∧
      0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        ![D !₂[Real.cos θ, Real.sin θ, 0], deriv (L.toFun i) θ, L.framing i θ] := by
  obtain ⟨e, b, he, hv⟩ := (hE.2 i θ).2
  have hd := (hE.1.differentiableAt i (mem_thickening_core θ)).hasFDerivAt
  set D := fderiv ℝ (E i) (cyl (3 / 2, 0) θ)
  have hc : D !₂[-(3 / 2 * Real.sin θ), 3 / 2 * Real.cos θ, 0] = deriv (L.toFun i) θ := by
    have hP : HasDerivAt (fun s => cyl (3 / 2, 0) s)
        !₂[-(3 / 2 * Real.sin θ), 3 / 2 * Real.cos θ, 0] θ := by
      refine hasDerivAt_of_coord fun l => ?_
      fin_cases l <;> simp [cyl]
      exacts [by simpa using (Real.hasDerivAt_cos θ).const_mul (3 / 2 : ℝ),
        (Real.hasDerivAt_sin θ).const_mul _, hasDerivAt_const _ _]
    have h := (hd.comp_hasDerivAt θ hP).congr_of_eventuallyEq
      (f₁ := L.toFun i) (.of_forall fun s => (hE.2 i s).1.symm)
    exact h.deriv.symm
  refine ⟨D, e, b, he, hd, hc, hv, ?_⟩
  let B := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let v : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
    ![!₂[Real.cos θ, Real.sin θ, 0], !₂[-(3 / 2 * Real.sin θ), 3 / 2 * Real.cos θ, 0], vertical]
  have hv' : B.det v = 3 / 2 := by
    rw [Module.Basis.det_apply, Matrix.det_fin_three]
    simp [B, v, Module.Basis.toMatrix_apply, vertical]
    linear_combination Real.sin_sq_add_cos_sq θ * (3 / 2)
  have h1 : B.det ((D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∘ v) =
      e * B.det ![D !₂[Real.cos θ, Real.sin θ, 0], deriv (L.toFun i) θ, L.framing i θ] := by
    rw [Module.Basis.det_apply, Module.Basis.det_apply, Matrix.det_fin_three,
      Matrix.det_fin_three]
    simp [B, v, Module.Basis.toMatrix_apply, hc, hv]
    ring
  rw [Module.Basis.det_comp, hv'] at h1
  have hpos := Manifold.Orientation.euclidean_preservesAt_iff_det_pos.1
    (hE.1.preservesAt i _ (mem_thickening_core θ))
  have h2 : (fun j => fderiv ℝ (E i) (cyl (3 / 2, 0) θ) (EuclideanSpace.single j (1 : ℝ))) =
      (D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∘ B := by
    funext j
    simp [B, D]
  rw [h2, Module.Basis.det_comp, Module.Basis.det_self, mul_one] at hpos
  exact pos_of_mul_pos_right (h1 ▸ mul_pos hpos (by norm_num)) he.le

/-- The straight homotopy between two families has positive Jacobian determinant on the cores. -/
theorem det_homotopy_pos (hE : IsTubularFamily L E) (hE' : IsTubularFamily L E') (i : Fin k)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (θ : ℝ) :
    0 < (fderiv ℝ (fun x => (1 - u) • E i x + u • E' i x) (cyl (3 / 2, 0) θ)).det := by
  obtain ⟨D, e, b, he, hD, hc, hv, hp⟩ := hE.exists_fderiv_core i θ
  obtain ⟨D', e', b', he', hD', hc', hv', hp'⟩ := hE'.exists_fderiv_core i θ
  have hH : HasFDerivAt (fun x => (1 - u) • E i x + u • E' i x) ((1 - u) • D + u • D')
      (cyl (3 / 2, 0) θ) := (hD.const_smul (1 - u)).add (hD'.const_smul u)
  rw [hH.fderiv]
  let B := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let v : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
    ![!₂[Real.cos θ, Real.sin θ, 0], !₂[-(3 / 2 * Real.sin θ), 3 / 2 * Real.cos θ, 0], vertical]
  have hv0 : B.det v = 3 / 2 := by
    rw [Module.Basis.det_apply, Matrix.det_fin_three]
    simp [B, v, Module.Basis.toMatrix_apply, vertical]
    linear_combination Real.sin_sq_add_cos_sq θ * (3 / 2)
  have h1 : B.det ((((1 - u) • D + u • D' :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∘ v) =
      ((1 - u) * e + u * e') *
        ((1 - u) * B.det ![D !₂[Real.cos θ, Real.sin θ, 0], deriv (L.toFun i) θ, L.framing i θ] +
          u * B.det ![D' !₂[Real.cos θ, Real.sin θ, 0], deriv (L.toFun i) θ, L.framing i θ]) := by
    simp only [Module.Basis.det_apply, Matrix.det_fin_three]
    simp [B, v, Module.Basis.toMatrix_apply, hc, hv, hc', hv']
    ring
  rw [Module.Basis.det_comp, hv0] at h1
  have hconv : ∀ {x y : ℝ}, 0 < x → 0 < y → 0 < (1 - u) * x + u * y := fun {x y} hx hy => by
    rcases lt_or_eq_of_le hu.1 with h | h
    · nlinarith [mul_pos h hy, mul_nonneg (sub_nonneg.2 hu.2) hx.le]
    · rw [← h]; simpa using hx
  have := mul_pos (hconv he he') (hconv hp hp')
  rw [← h1] at this
  exact pos_of_mul_pos_left this (by norm_num)

/-- After a small squeeze the straight homotopy between two families is a path of embeddings. -/
theorem exists_isEmbeddingPath_homotopy (hE : IsTubularFamily L E) (hE' : IsTubularFamily L E')
    {F : Set ℂ} (hF : ∀ i θ, L.toFun i θ ∈ thickening F) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ IsEmbeddingPath region F
      fun i u p => (1 - u) • E i (coreSqueeze ε p) + u • E' i (coreSqueeze ε p) := by
  let P : Fin k → ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun i q => (1 - q.1) • E i q.2 + q.1 • E' i q.2
  have hPs : ∀ i q, q.2 ∈ thickening region → ContDiffAt ℝ ∞ (P i) q := fun i q hq =>
    ((contDiffAt_const.sub contDiffAt_fst).smul ((hE.1.contDiffAt i hq).comp q contDiffAt_snd)).add
      (contDiffAt_fst.smul ((hE'.1.contDiffAt i hq).comp q contDiffAt_snd))
  let C : Set (EuclideanSpace ℝ (Fin 3)) := range fun θ => cyl (3 / 2, 0) θ
  let K : Set (Fin k × ℝ × EuclideanSpace ℝ (Fin 3)) := univ ×ˢ (Icc 0 1 ×ˢ C)
  let Φ : Fin k × ℝ × EuclideanSpace ℝ (Fin 3) → ℝ × EuclideanSpace ℝ (Fin 3) :=
    fun q => (q.2.1, P q.1 q.2)
  have hPcore : ∀ i u θ, P i (u, cyl (3 / 2, 0) θ) = L.toFun i θ := fun i u θ => by
    simp only [P, (hE.2 i θ).1, (hE'.2 i θ).1, ← add_smul, sub_add_cancel, one_smul]
  obtain ⟨V, hV, hKV, hinj⟩ := exists_injOn_paramMaps (C := C) (P := P) isCompact_core
    (fun i q hq => by obtain ⟨θ, hθ⟩ := hq; exact hPs i q (hθ ▸ mem_thickening_core θ))
    (fun i u hu p hp => by obtain ⟨θ, rfl⟩ := hp; exact (det_homotopy_pos hE hE' i hu θ).ne')
    (fun u _ i j p hp q hq e => by
      obtain ⟨a, rfl⟩ := hp
      obtain ⟨b, rfl⟩ := hq
      simp only [hPcore] at e
      obtain ⟨rfl, m, hm⟩ := L.injective' i j a b e
      dsimp only
      rw [show a = b + m * (2 * Real.pi) by linarith, Braid.ClosedBraid.cyl_add_int_mul_two_pi]
      exact ⟨rfl, rfl⟩)
  let T : Set (EuclideanSpace ℝ (Fin 3)) :=
    {p | p ∈ thickening region ∧ ∀ i, ∀ u ∈ Icc (0 : ℝ) 1,
      (i, u, p) ∈ V ∧ 0 < (fderiv ℝ (fun x => P i (u, x)) p).det ∧ P i (u, p) ∈ thickening F}
  have hT : C ⊆ interior T := by
    rintro _ ⟨θ, rfl⟩
    refine mem_interior_iff_mem_nhds.2 ?_
    have h : ∀ᶠ p in 𝓝 (cyl (3 / 2, 0) θ), ∀ i, ∀ u ∈ Icc (0 : ℝ) 1,
        (i, u, p) ∈ V ∧ 0 < (fderiv ℝ (fun x => P i (u, x)) p).det ∧
          P i (u, p) ∈ thickening F := by
      refine eventually_all.2 fun i => isCompact_Icc.eventually_forall_of_forall_eventually ?_
      intro u hu
      rw [nhds_swap (cyl (3 / 2, 0) θ) u, eventually_map]
      have hdc : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin 3) =>
          (fderiv ℝ (fun x => P i (q.1, x)) q.2).det) (u, cyl (3 / 2, 0) θ) := by
        have h1 : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin 3) =>
            (fderiv ℝ (P i) q).comp
              (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3)))) (u, cyl (3 / 2, 0) θ) :=
          (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 3))
            (ℝ × EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))).flip
            (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3)))).continuous.continuousAt).comp
            ((hPs i (u, _) (mem_thickening_core θ)).fderiv_right (m := 0) (by simp)).continuousAt
        refine (ContinuousLinearMap.continuous_det.continuousAt.comp h1).congr ?_
        filter_upwards [((isOpen_univ.prod (isOpen_thickening region)).mem_nhds
          (show (u, cyl (3 / 2, 0) θ) ∈ univ ×ˢ thickening region from
            ⟨mem_univ u, mem_thickening_core θ⟩))] with q hq
        have hx := HasFDerivAt.comp (g := P i) (f := Prod.mk q.1) q.2
          ((hPs i q hq.2).differentiableAt (by simp)).hasFDerivAt
          (hasFDerivAt_prodMk_right q.1 q.2)
        rw [comp_apply, show (fun x => P i (q.1, x)) = P i ∘ Prod.mk q.1 from rfl, hx.fderiv]
      filter_upwards [(hV.preimage (Continuous.prodMk_right i)).mem_nhds
          (hKV ⟨mem_univ i, hu, mem_range_self θ⟩),
        hdc.eventually (lt_mem_nhds (det_homotopy_pos hE hE' i hu θ)),
        (hPs i (u, cyl (3 / 2, 0) θ) (mem_thickening_core θ)).continuousAt.eventually_mem
          ((isOpen_thickening F).mem_nhds (by rw [hPcore]; exact hF i θ))] with q h1 h2 h3
      exact ⟨h1, h2, h3⟩
    filter_upwards [(isOpen_thickening region).mem_nhds (mem_thickening_core θ), h] with p h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨δ, hδ, hδT⟩ := isCompact_core.exists_thickening_subset_open isOpen_interior hT
  obtain ⟨ε, hε, hε1, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 3 * ε ≤ δ :=
    ⟨min 1 (δ / 3), lt_min one_pos (by positivity), min_le_left _ _, by
      have := min_le_right (1 : ℝ) (δ / 3); linarith⟩
  have hσ := isEmbeddingFamily_coreSqueeze hε hε1
  have hσT : ∀ p ∈ thickening region, coreSqueeze ε p ∈ T := fun p hp =>
    interior_subset (hδT (Metric.thickening_mono hεδ _ (coreSqueeze_mem_thickening hε hp)))
  -- the straight homotopy after the squeeze
  refine ⟨ε, hε, hε1, ?_⟩
  refine ⟨fun i q hq => ?_, fun u hu => ⟨fun i p hp => ?_, fun i p hp => ?_,
      fun i j p hp q hq e => ?_, fun i p hp => ((hσT p hp).2 i u hu).2.2⟩⟩
  · exact ((hPs i (q.1, coreSqueeze ε q.2) (hσT q.2 hq.2).1).comp q (contDiffAt_fst.prodMk
      ((hσ.contDiffAt 0 hq.2).comp q contDiffAt_snd))).contDiffWithinAt
  · exact ((hPs i (u, coreSqueeze ε p) (hσT p hp).1).comp p (contDiffAt_const.prodMk
      (hσ.contDiffAt 0 hp))).contDiffWithinAt
  · have hd : DifferentiableAt ℝ (fun x => P i (u, x)) (coreSqueeze ε p) :=
      ((hPs i (u, _) (hσT p hp).1).comp _
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    exact (preservesAt_euclidean_of_det_pos ((hσT p hp).2 i u hu).2.1).comp (f := coreSqueeze ε)
      (hσ.preservesAt 0 p hp) hd.mdifferentiableAt (hσ.differentiableAt 0 hp).mdifferentiableAt
  · have h := hinj ((hσT p hp).2 i u hu).1 ((hσT q hq).2 j u hu).1 (Prod.ext rfl e)
    exact ⟨congrArg Prod.fst h,
      (hσ.eq_imp 0 0 p hp q hq (congrArg (fun r => r.2.2) h)).2⟩

end IsTubularFamily

/-- Pushing by a family and pushing by the family after a squeeze give isotopic links. -/
theorem IsEmbeddingFamily.mk_push_coreSqueeze {k : ℕ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {F : Set ℂ} {G : Fin k → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hG : IsEmbeddingFamily (fun _ => region) F G) (D : Fin k → ClosedLink region) (M : ClosedLink F)
    (hM : M.1.points = ⋃ i, pushPoints (G i ∘ coreSqueeze ε) '' (D i).1.points) :
    Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle F ∅ ∅)) (hG.push D) = Quot.mk _ M := by
  have hτ : ∀ u ∈ Icc (0 : ℝ) 1, IsEmbeddingFamily (fun _ => region) F
      fun i => G i ∘ coreSqueezePath ε u := fun u hu => by
    have hs := isEmbeddingFamily_coreSqueezePath hε hε1 hu
    exact ⟨fun i p hp => ((hG.contDiffAt i (hs.mapsTo 0 hp)).comp p
        (hs.contDiffAt 0 hp)).contDiffWithinAt,
      fun i p hp => (hG.preservesAt i _ (hs.mapsTo 0 hp)).comp (f := coreSqueezePath ε u)
        (hs.preservesAt 0 p hp) (hG.differentiableAt i (hs.mapsTo 0 hp)).mdifferentiableAt
        (hs.differentiableAt 0 hp).mdifferentiableAt,
      fun i j p hp q hq e => by
        obtain ⟨h1, h2⟩ := hG.eq_imp i j _ (hs.mapsTo 0 hp) _ (hs.mapsTo 0 hq) e
        exact ⟨h1, (hs.eq_imp 0 0 p hp q hq h2).2⟩,
      fun i p hp => hG.mapsTo i (hs.mapsTo 0 hp)⟩
  refine IsEmbeddingPath.mk_eq (H := fun i u => G i ∘ coreSqueezePath (ε : ℝ)
    (Real.smoothTransition u)) ⟨fun i q hq => ?_, fun u _ => hτ _ ⟨Real.smoothTransition.nonneg u,
      Real.smoothTransition.le_one u⟩⟩ D _ M ?_ ?_
  · have hs := isEmbeddingFamily_coreSqueezePath hε hε1
      (u := Real.smoothTransition q.1) ⟨Real.smoothTransition.nonneg _,
        Real.smoothTransition.le_one _⟩
    have hσd : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
    have h1 : ContDiffOn ℝ ∞ (fun r : ℝ × EuclideanSpace ℝ (Fin 3) =>
        coreSqueezePath ε (Real.smoothTransition r.1) r.2)
        (univ ×ˢ {p | 0 < axisDist p}) :=
      contDiffOn_radialMap (a := fun u => 1 - Real.smoothTransition u * (1 - ε))
      (b := fun u => 3 / 2 * (Real.smoothTransition u * (1 - ε)))
      (g := fun u h => (1 - Real.smoothTransition u) * h +
        Real.smoothTransition u * (ε * Real.arctan h))
      (by fun_prop) (by fun_prop)
      (((contDiff_const.sub (hσd.comp contDiff_fst)).mul contDiff_snd).add
        ((hσd.comp contDiff_fst).mul
          (contDiff_const.mul (Real.contDiff_arctan.comp contDiff_snd))))
    have ho : IsOpen (univ ×ˢ {p | 0 < axisDist p} : Set (ℝ × EuclideanSpace ℝ (Fin 3))) :=
      isOpen_univ.prod (isOpen_lt continuous_const
        (show Continuous fun p : EuclideanSpace ℝ (Fin 3) =>
          Real.sqrt (p 0 * p 0 + p 1 * p 1) by fun_prop))
    refine ((hG.contDiffAt i (hs.mapsTo 0 hq.2)).comp q (h1.contDiffAt
      (ho.mem_nhds ⟨mem_univ _, ?_⟩))).contDiffWithinAt
    have := (mem_thickening_region_axisDist.1 hq.2).1
    exact show 0 < axisDist q.2 by linarith
  · simp only [Real.smoothTransition.zero]
    refine (hG.points_pushUnion fun i => (D i).2).trans (iUnion_congr fun i => ?_)
    refine (image_congr fun q hq => pushPoints_congr (isOpen_thickening region) ?_
      (IsEmbeddingFamily.fst_mem_thickening (D i).2 hq)).symm
    intro p hp
    simp [coreSqueezePath_zero_eqOn ε hp]
  · simp only [Real.smoothTransition.one, coreSqueezePath_one, hM]

namespace IsTubularFamily

variable {k : ℕ} {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k}
  {E E' : Fin k → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- **Independence of the family**, over any surface that holds both families. -/
theorem mk_push_eq_of_isEmbeddingFamily (hE : IsTubularFamily L E) (hE' : IsTubularFamily L E')
    {F : Set ℂ} (hEF : IsEmbeddingFamily (fun _ => region) F E) (hEF' : IsEmbeddingFamily (fun _ => region) F E')
    (D : Fin k → ClosedLink region) :
    Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle F ∅ ∅)) (hEF.push D) =
      Quot.mk _ (hEF'.push D) := by
  obtain ⟨ε, hε, hε1, hH⟩ := exists_isEmbeddingPath_homotopy hE hE' (F := F)
    fun i θ => (hE.2 i θ).1 ▸ hEF.mapsTo i (mem_thickening_core θ)
  let H : Fin k → ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun i u p => (1 - u) • E i (coreSqueeze ε p) + u • E' i (coreSqueeze ε p)
  have h0 := hH.isEmbeddingFamily 0 (left_mem_Icc.2 zero_le_one)
  have h1 := hH.isEmbeddingFamily 1 (right_mem_Icc.2 zero_le_one)
  have e0 : ∀ i, H i 0 = E i ∘ coreSqueeze ε := fun i => funext fun p => by simp [H]
  have e1 : ∀ i, H i 1 = E' i ∘ coreSqueeze ε := fun i => funext fun p => by simp [H]
  calc Quot.mk _ (hEF.push D) = Quot.mk _ (h0.push D) :=
        hEF.mk_push_coreSqueeze hε hε1 D _ ((h0.points_pushUnion fun i => (D i).2).trans
          (iUnion_congr fun i => congrArg (pushPoints · '' (D i).1.points) (e0 i)))
    _ = Quot.mk _ (h1.push D) := hH.mk_eq D _ _ (h0.points_pushUnion fun i => (D i).2)
        (h1.points_pushUnion fun i => (D i).2)
    _ = Quot.mk _ (hEF'.push D) :=
        (hEF'.mk_push_coreSqueeze hε hε1 D _ ((h1.points_pushUnion fun i => (D i).2).trans
          (iUnion_congr fun i => congrArg (pushPoints · '' (D i).1.points) (e1 i)))).symm

/-- **Independence of the family.**  The satellites along two tubular families of one framed link
are isotopic. -/
theorem mk_push_eq (hE : IsTubularFamily L E) (hE' : IsTubularFamily L E')
    (D : Fin k → ClosedLink region) :
    Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle univ ∅ ∅)) (hE.1.push D) =
      Quot.mk _ (hE'.1.push D) :=
  hE.mk_push_eq_of_isEmbeddingFamily hE' hE.1 hE'.1 D

/-- The maps of skeins are equal over any surface that holds both families. -/
theorem pushMap_eq_of_isEmbeddingFamily (hE : IsTubularFamily L E) (hE' : IsTubularFamily L E')
    {F : Set ℂ} (hEF : IsEmbeddingFamily (fun _ => region) F E) (hEF' : IsEmbeddingFamily (fun _ => region) F E')
    {R : Type*} [CommRing R] (x v : Rˣ) (z : R) :
    ClosedSkein.pushMap hEF x v z = ClosedSkein.pushMap hEF' x v z := by
  have hc : hEF.pushClass = hEF'.pushClass :=
    funext fun q => hE.mk_push_eq_of_isEmbeddingFamily hE' hEF hEF' _
  have hf : hEF.pushFinsupp x v z = hEF'.pushFinsupp x v z := by
    simp only [IsEmbeddingFamily.pushFinsupp, hc]
  exact MultilinearMap.ext fun P => by
    change hEF.pushFinsupp x v z _ = hEF'.pushFinsupp x v z _
    rw [hf]

/-- The maps of skeins of two tubular families of one framed link are equal. -/
theorem pushMap_eq (hE : IsTubularFamily L E) (hE' : IsTubularFamily L E') {R : Type*}
    [CommRing R] (x v : Rˣ) (z : R) :
    ClosedSkein.pushMap hE.1 x v z = ClosedSkein.pushMap hE'.1 x v z :=
  hE.pushMap_eq_of_isEmbeddingFamily hE' hE.1 hE'.1 x v z

end IsTubularFamily

end Homfly
