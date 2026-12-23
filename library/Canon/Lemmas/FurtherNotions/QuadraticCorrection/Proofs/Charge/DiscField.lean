/-
A second field on the meridian disc of a new solid torus, and its winding along the rim.
-/
import Canon.Bridge.Proofs.CGP.Torsion.Phase.Adapted
import Canon.Bridge.Proofs.Knot.SphereLink
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Disc
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Proofs.Charge.LongitudeWinding

/-!
# A second field on the meridian discs

Let a manifold be obtained by surgery on a link, and let `u` be a field homotopic to one with a
charge.  Outside the tubes let `u` be the first of two independent vectors that are joined with two
independent fields of the whole of space.  On a meridian disc of a new solid torus there is a vector
independent of `u`.  On the rim it winds about the second vector: the charge less one, up to odd
multiples of the linking numbers.

## Main definitions

* `FurtherNotions.QuadraticCorrection.SpacePair`: two independent vectors of space.
* `FurtherNotions.QuadraticCorrection.outerLongitude`: the longitudes outside the tubes.

## Main results

* `FurtherNotions.QuadraticCorrection.exists_odd_discField`
-/

noncomputable section

open scoped Manifold ContDiff Real Topology
open Set Function Metric Filter Canon Canon.SphereThree Canon.FieldDegree Canon.Link.IsSurgeryGluing
  FloerTheory.NegativeDefinite

namespace FurtherNotions.QuadraticCorrection

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Two independent vectors of space. -/
abbrev SpacePair : Type := {p : E3 × E3 // LinearIndependent ℝ ![p.1, p.2]}

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {F : SpatialFramedLink} {C : Canon.Link}
  {τ : Fin F.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
  {σ : Fin F.numComponents → ℝ × ℂ → M} {v : NonsingularVectorField 3 M}
  {w : ∀ x : M, TangentSpace (𝓡 3) x}

/-- The longitudes outside the tubes. -/
def outerLongitude (g : F.toLink.IsSurgeryGluing o τ ψ σ) (l : Fin F.numComponents) {r : ℝ}
    (hr : 0 < r) : C(Circle, ↥(outerSpace τ r)) :=
  ⟨fun a => ⟨g.longPoint l r a, apply_mem_outerSpace g.tubes (by
    simp [abs_of_pos hr])⟩, (g.longPoint l r).continuous.subtype_mk _⟩

/-- A map of negative determinant reverses the winding. -/
theorem hasLogShift_acrossCoord_map_neg {a b d : ℝ → E3} (ha : Continuous a) (hb : Continuous b)
    (hd : Continuous d) (hap : Periodic a 1) (hbp : Periodic b 1) (hdp : Periodic d 1)
    {D : ℝ → E3 →L[ℝ] E3} (hD : Continuous D) (hDp : Periodic D 1)
    (hdet : ∀ t, LinearMap.det (D t : E3 →ₗ[ℝ] E3) < 0)
    (hab : ∀ t, LinearIndependent ℝ ![a t, b t]) (had : ∀ t, LinearIndependent ℝ ![a t, d t])
    {k : ℤ} (hk : HasLogShift (fun t => acrossCoord (a t) (b t) (d t)) k) :
    HasLogShift (fun t => acrossCoord (D t (a t)) (D t (b t)) (D t (d t))) (-k) := by
  have h1 := hasLogShift_acrossCoord_map ha hb hd hap hbp hdp (D := fun t => -D t) hD.neg
    (fun t => by simp only [hDp t]) (fun t => by
      rw [ContinuousLinearMap.toLinearMap_neg, ← neg_one_smul ℝ, LinearMap.det_smul,
        finrank_euclideanSpace_fin]
      linarith [hdet t]) hab had hk
  refine h1.conjugate.congr fun t => Complex.ext ?_ ?_
  · simp [re_acrossCoord]
  · simp [im_acrossCoord, tripleProduct, Matrix.det_fin_three]
    ring

/-- The axis and a vector of the disc are independent. -/
theorem linearIndependent_neg_axis_vec {z : ℂ} (hz : z ≠ 0) :
    LinearIndependent ℝ ![-axis, vec 0 z] := by
  refine LinearIndependent.pair_iff.2 fun a b h => ?_
  have e : a • -axis + b • vec 0 z = vec (-a) (b * z) := by
    simp only [axis, vec, ← map_smul, ← map_neg, ← map_add]
    refine congrArg UnknotTube.splitEquiv.symm ?_
    ext <;> simp
  rw [e, vec_eq_zero] at h
  simpa [hz] using h

/-- Across the axis run backwards the circle of radius `r` winds backwards. -/
theorem hasLogShift_acrossCoord_axis {r : ℝ} (hr : 0 < r) : HasLogShift
    (fun t => acrossCoord (-axis) (vec 0 1) (vec 0 ((r : ℂ) * Circle.exp (2 * π * t)))) (-1) := by
  refine ((hasLogShift_exp (Real.log r : ℂ) 1).conjugate).congr fun t => ?_
  have e : Complex.exp ((Real.log r : ℂ) + t * ((1 : ℤ) * (2 * π * Complex.I))) =
      (r : ℂ) * Circle.exp (2 * π * t) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr, Circle.coe_exp]
    push_cast
    ring_nf
  rw [e]
  generalize (r : ℂ) * Circle.exp (2 * π * t) = z
  apply Complex.ext
  · simp [re_acrossCoord, axis, vec, UnknotTube.splitEquiv, PiLp.inner_apply, Fin.sum_univ_three,
      EuclideanSpace.norm_eq]
  · simp [im_acrossCoord, axis, vec, UnknotTube.splitEquiv, tripleProduct, Matrix.det_fin_three,
      EuclideanSpace.norm_eq, Fin.sum_univ_three]

/-- The frame along a longitude as a family of linear maps. -/
def longMap (g : F.toLink.IsSurgeryGluing o τ ψ σ) (l : Fin F.numComponents) {r : ℝ} (hr : 0 < r) :
    C(Circle, E3 →L[ℝ] E3) :=
  ⟨fun a => solidReadMap ψ (σ l) (g.longPoint l r a) (1, (r : ℂ) * a),
    g.continuous_solidReadMap l (g.longPoint l r) ⟨fun a => (1, (r : ℂ) * a), by fun_prop⟩
      (g.longPoint_notMem l hr) fun a => (by
        rw [← g.longPoint_eq l hr a]
        simp [Canon.Link.onSolidTorus])⟩

theorem longMap_injective (g : F.toLink.IsSurgeryGluing o τ ψ σ) (l : Fin F.numComponents) {r : ℝ}
    (hr : 0 < r) (a : Circle) : Injective (longMap g l hr a) :=
  g.solidReadMap_injective l (g.longPoint_notMem l hr a) (1, (r : ℂ) * a)

/-- The frame along a longitude of a positive tube reverses orientation. -/
theorem det_longMap_neg (g : F.toLink.IsSurgeryGluing o τ ψ σ) (l : Fin F.numComponents)
    (hs : tubeSign (τ l) = 1) {r : ℝ} (hr : 0 < r) (a : Circle) : (longMap g l hr a).det < 0 := by
  have hdet : ∀ a, (longMap g l hr a).det ≠ 0 := fun a h0 =>
    (LinearEquiv.ofBijective (longMap g l hr a).toLinearMap ⟨longMap_injective g l hr a,
      LinearMap.injective_iff_surjective.1 (longMap_injective g l hr a)⟩).isUnit_det'.ne_zero h0
  have h1 : (longMap g l hr 1).det < 0 := by
    have h := (hasTurnDegree_of_linear (A := g.longFrame l hr) (longMap g l hr) (fun _ _ => rfl)
      hdet).unique (g.hasTurnDegree_longFrame l hr hs)
    rcases (hdet 1).lt_or_gt with h0 | h0
    · exact h0
    · rw [sign_pos h0] at h
      simp at h
  obtain ⟨t, rfl⟩ := Circle.exp_surjective a
  by_contra! h
  have hc : Continuous fun t => (longMap g l hr (Circle.exp t)).det :=
    ContinuousLinearMap.continuous_det.comp ((longMap g l hr).continuous.comp Circle.exp.continuous)
  obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨0, by simpa using h1.le⟩ ⟨t, h⟩
  exact hdet _ hs

/-- **A second field on the meridian discs.** -/
theorem exists_odd_discField (g : F.toLink.IsSurgeryGluing o τ ψ σ)
    (hF : F.toLink.HasTubeFramings τ F.framingNumber) (hs : ∀ i, tubeSign (τ i) = 1)
    (hc : F.toLink.IsChargeField τ ψ σ v w C)
    (hk : ∀ i j, AreDisjointLoops (C.curve j) (F.curve i)) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    {u : ∀ x : M, TangentSpace (𝓡 3) x} (hu : AreHomotopicOn {ψ northPole}ᶜ u fun x => v x)
    {P : C(E3, SpacePair)} {Q : C(↥(outerSpace τ r), SpacePair)}
    (hPQ : (P.comp ⟨Subtype.val, continuous_subtype_val⟩).Homotopic Q)
    (hQ : ∀ x : outerSpace τ r, (Q x).1.1 = pullVector (ψ ∘ toSphereThree) u x) :
    ∃ d : Fin F.numComponents → ℤ, (∀ i, Odd (d i)) ∧
      ∀ l : Fin F.numComponents, ∃ e : C(closedBall (0 : ℂ) 1, E3),
        (∀ z : closedBall (0 : ℂ) 1,
          LinearIndependent ℝ ![coordField (σ l) u (0, (r : ℂ) * z), e z]) ∧
        HasLogShift (fun t => acrossCoord (Q (outerLongitude g l hr (Circle.exp (2 * π * t)))).1.1
          (Q (outerLongitude g l hr (Circle.exp (2 * π * t)))).1.2
          (g.longFrame l hr (Circle.exp (2 * π * t), e (discRim (Circle.exp (2 * π * t))))))
          (F.toLink.locusCharge C hk l + ∑ i, F.linkingMatrix l i * d i - 1) := by
  classical
  obtain ⟨H, hHc, hH0, hHu, hHv⟩ := hu
  have hτ := g.tubes
  have hout : ∀ x : outerSpace τ r, x.1 ∉ F.toLink.image := fun x =>
    outerSpace_subset_complement hτ hr x.2
  -- the homotopy outside the tubes
  let V : C(unitInterval × ↥(outerSpace τ r), E3) :=
    ⟨fun q => pullVector (ψ ∘ toSphereThree) (punctureField H (q.1 : ℝ)) q.2,
      (g.continuousOn_pullVector_punctureField rfl hHc).comp_continuous
        (f := fun q : unitInterval × ↥(outerSpace τ r) => ((q.1 : ℝ), (q.2 : E3))) (by fun_prop)
        fun q => ⟨mem_univ _, hout q.2⟩⟩
  have hV0 : ∀ x : outerSpace τ r, V (0, x) = (Q x).1.1 := fun x => by
    rw [hQ]
    exact g.pullVector_punctureField_of_apply rfl hHu (hout x)
  have hV1 : ∀ x : outerSpace τ r,
      V (1, x) = pullVector (ψ ∘ toSphereThree) (fun q => v q) x := fun x =>
    g.pullVector_punctureField_of_apply rfl hHv (hout x)
  obtain ⟨B, hB, hB0⟩ := exists_independent_family V
    (fun q => g.pullVector_punctureField_ne_zero rfl hH0 _ (hout q.2))
    (⟨fun x => (Q x).1.2, by fun_prop⟩ : C(↥(outerSpace τ r), E3)) fun x => by
      rw [hV0]
      exact (Q x).2
  obtain ⟨K⟩ : (P.comp ⟨Subtype.val, continuous_subtype_val⟩).Homotopic
      (⟨fun x => ⟨(V (1, x), B (1, x)), hB (1, x)⟩, by fun_prop⟩ : C(↥(outerSpace τ r), SpacePair)) :=
    hPQ.trans ⟨{
      toFun := fun q => ⟨(V q, B q), hB q⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun x => Subtype.ext (Prod.ext (hV0 x) (hB0 x))
      map_one_left := fun x => rfl }⟩
  obtain ⟨d, hd, hlong⟩ := exists_odd_hasLogShift_longitude g hF hc hk hr hr1
    (P := ⟨fun x => (P x).1.1, by fun_prop⟩) (Q := ⟨fun x => (P x).1.2, by fun_prop⟩)
    (fun x => (P x).2) (A := ⟨fun q => (K q).1.1, by fun_prop⟩)
    (B := ⟨fun q => (K q).1.2, by fun_prop⟩) (fun q => (K q).2)
    (fun x => by
      have := K.map_zero_left x
      exact ⟨congrArg (fun p : SpacePair => p.1.1) this, congrArg (fun p : SpacePair => p.1.2) this⟩)
    fun x => (congrArg (fun p : SpacePair => p.1.1) (K.map_one_left x)).trans (hV1 x)
  refine ⟨d, hd, fun l => ?_⟩
  -- the coordinates on the disc
  have hσ : Continuous (σ l) := continuous_iff_continuousAt.2 fun p =>
    (g.solid_localDiffeomorph l p).contMDiffAt.continuousAt
  have hpole : ∀ p, σ l p ≠ ψ northPole := fun p =>
    _root_.Knot.spherePole_eq_northPole ▸ g.solid_ne_pole l p
  let N : C(unitInterval × closedBall (0 : ℂ) 1, E3) :=
    ⟨fun q => coordField (σ l) (punctureField H ((unitInterval.symm q.1 : unitInterval) : ℝ))
      (0, (r : ℂ) * q.2), continuous_iff_continuousAt.2 fun q => by
        refine g.continuousAt_coordField l
          (q := fun q : unitInterval × closedBall (0 : ℂ) 1 => (0, (r : ℂ) * q.2)) (by fun_prop)
          (V := fun q => punctureField H ((unitInterval.symm q.1 : unitInterval) : ℝ) _)
          (Continuous.continuousAt ?_)
        refine (hHc.comp (f := fun q : unitInterval × closedBall (0 : ℂ) 1 =>
          (unitInterval.symm q.1, (⟨σ l (0, (r : ℂ) * q.2), hpole _⟩ : ({ψ northPole}ᶜ : Set M))))
          ((by fun_prop : Continuous fun q : unitInterval × closedBall (0 : ℂ) 1 =>
            unitInterval.symm q.1).prodMk (Continuous.subtype_mk (hσ.comp (by fun_prop)) _))).congr
            fun q => congrArg (Bundle.TotalSpace.mk _) ?_
        rw [punctureField_apply _ (hpole _), projIcc_val]⟩
  have hN0 : ∀ q, N q ≠ 0 := fun q hq => by
    have h3 := congrArg (fun v => differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ l)
      (0, (r : ℂ) * q.2) (UnknotTube.splitEquiv v)) hq
    simp only [N, ContinuousMap.coe_mk, coordField, ContinuousLinearEquiv.apply_symm_apply,
      map_zero] at h3
    have h4 := (g.differential_solid_inverse l _ _).symm.trans h3
    rw [punctureField_apply _ (hpole _)] at h4
    exact hH0 _ _ h4
  have hrz : ∀ z : closedBall (0 : ℂ) 1, ‖((0 : ℝ), (r : ℂ) * z).2‖ < 1 := fun z => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact (mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 z.2)).trans_lt hr1
  have hNend : ∀ (s : unitInterval) {X : ∀ x : M, TangentSpace (𝓡 3) x},
      (∀ x : ({ψ northPole}ᶜ : Set M), H (unitInterval.symm s) x = X x) → ∀ z,
      N (s, z) = coordField (σ l) X (0, (r : ℂ) * z) := fun s X hX z => by
    simp only [N, ContinuousMap.coe_mk, coordField]
    rw [punctureField_apply _ (hpole _), projIcc_val, hX]
  obtain ⟨E, hE, hE0⟩ := exists_independent_family N hN0
    (ContinuousMap.const (closedBall (0 : ℂ) 1) (vec 0 1)) fun z => by
      rw [hNend 0 (by simpa using hHv) z, hc.coordField_left g hs l (hrz z)]
      exact linearIndependent_neg_axis_vec one_ne_zero
  refine ⟨⟨fun z => E (1, z), by fun_prop⟩, fun z => ?_, ?_⟩
  · have := hE (1, z)
    rwa [hNend 1 (by simpa using hHu) z] at this
  -- the winding
  let a : ℝ → Circle := fun t => Circle.exp (2 * π * t)
  have ha : Continuous a := by fun_prop
  have hap : Periodic a 1 := fun t => by simp [a, mul_add, Circle.exp_add, Circle.exp_two_pi]
  let x : ℝ → ↥(outerSpace τ r) := fun t => outerLongitude g l hr (a t)
  have hxc : Continuous x := (outerLongitude g l hr).continuous.comp ha
  have hxp : Periodic x 1 := fun t => congrArg (outerLongitude g l hr) (hap t)
  let D := longMap g l hr
  have hpair : ∀ (b : Circle) {y z : E3}, LinearIndependent ℝ ![y, z] →
      LinearIndependent ℝ ![D b y, D b z] := fun b y z h =>
    LinearIndependent.pair_iff.2 fun s t e => LinearIndependent.pair_iff.1 h s t
      (longMap_injective g l hr b (by simpa [D] using e))
  have hVN : ∀ s t, V (s, x t) = D (a t) (N (unitInterval.symm s, discRim (a t))) := fun s t => by
    refine (g.pullVector_longPoint l hr _ (a t)).trans ?_
    simp only [N, ContinuousMap.coe_mk, unitInterval.symm_symm]
    rfl
  have hVE : ∀ s t, LinearIndependent ℝ
      ![V (s, x t), D (a t) (E (unitInterval.symm s, discRim (a t)))] := fun s t => by
    rw [hVN]
    exact hpair _ (hE _)
  let f : ℝ → ℝ → ℂ := fun s t => acrossCoord (V (projIcc 0 1 zero_le_one s, x t))
    (B (projIcc 0 1 zero_le_one s, x t))
    (D (a t) (E (unitInterval.symm (projIcc 0 1 zero_le_one s), discRim (a t))))
  have p0 : projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : unitInterval) := projIcc_left _
  have p1 : projIcc (0 : ℝ) 1 zero_le_one 1 = (1 : unitInterval) := projIcc_right _
  have hpI : Continuous fun q : ℝ × ℝ => projIcc (0 : ℝ) 1 zero_le_one q.1 :=
    continuous_projIcc.comp continuous_fst
  have hfc : Continuous (uncurry f) := by
    refine continuous_acrossCoord (V.continuous.comp (hpI.prodMk (hxc.comp continuous_snd)))
      (B.continuous.comp (hpI.prodMk (hxc.comp continuous_snd))) ?_
    exact (D.continuous.comp (ha.comp continuous_snd)).clm_apply (E.continuous.comp
      ((unitInterval.continuous_symm.comp hpI).prodMk
        (discRim.continuous.comp (ha.comp continuous_snd))))
  have hfp : ∀ s, Periodic (f s) 1 := fun s t => by
    simp only [f, hxp t, hap t]
  have hf0 : ∀ s t, f s t ≠ 0 := fun s t => acrossCoord_ne_zero (hB _) (hVE _ _)
  suffices h : HasLogShift (f 1) (F.toLink.locusCharge C hk l + ∑ i, F.linkingMatrix l i * d i - 1) by
    refine (hasLogShift_of_homotopy hfc hfp hf0 h 0).congr fun t => ?_
    simp only [f, p0, hV0, hB0, unitInterval.symm_zero]
    rfl
  -- the end of the homotopy
  have hf1 : ∀ t, f 1 t = acrossCoord (V (1, x t)) (B (1, x t)) (D (a t) (vec 0 1)) := fun t => by
    simp only [f, p1, unitInterval.symm_one, hE0, ContinuousMap.const_apply]
  have hV1' : ∀ t, V (1, x t) = D (a t) (-axis) := fun t => by
    rw [hVN, unitInterval.symm_one, hNend 0 (by simpa using hHv), hc.coordField_left g hs l (hrz _)]
  obtain ⟨m, hm⟩ := exists_hasLogShift (hfc.comp (by fun_prop : Continuous fun t : ℝ => ((1 : ℝ), t)))
    (hfp 1) (hf0 1)
  have h1 : HasLogShift (fun t => acrossCoord (V (1, x t)) (D (a t) (vec 0 1))
      (D (a t) (vec 0 ((r : ℂ) * a t)))) 1 := by
    have h := hasLogShift_acrossCoord_map_neg (a := fun _ => -axis) (b := fun _ => vec 0 1)
      (d := fun t => vec 0 ((r : ℂ) * a t)) continuous_const continuous_const
      (UnknotTube.splitEquiv.symm.continuous.comp (by fun_prop)) (fun _ => rfl) (fun _ => rfl)
      (fun t => by simp only [hap t]) (D := fun t => D (a t)) (D.continuous.comp ha)
      (fun t => by simp only [hap t]) (fun t => det_longMap_neg g l (hs l) hr _)
      (fun _ => linearIndependent_neg_axis_vec one_ne_zero)
      (fun _ => linearIndependent_neg_axis_vec (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne')
        (Circle.coe_ne_zero _))) (hasLogShift_acrossCoord_axis hr)
    simpa only [hV1', neg_neg] using h
  have h2 : HasLogShift (fun t => acrossCoord (V (1, x t)) (B (1, x t))
      (D (a t) (vec 0 ((r : ℂ) * a t))))
      (F.toLink.locusCharge C hk l + ∑ i, F.linkingMatrix l i * d i) := by
    have hl : ∀ t, τ l (t, (r : ℂ)) ∈ outerSpace τ r := fun t =>
      apply_mem_outerSpace hτ (by simp [abs_of_pos hr])
    refine (hlong l hl).congr fun t => ?_
    have hx : (⟨τ l (t, (r : ℂ)), hl t⟩ : ↥(outerSpace τ r)) = x t := Subtype.ext
      (Canon.Link.onSolidTorus_tubeCover (hτ.periodic l) (t, (r : ℂ))).symm
    have hK : (K (1, x t)).1 = (V (1, x t), B (1, x t)) := congrArg Subtype.val (K.map_one_left _)
    rw [← hV1 ⟨_, hl t⟩, hx]
    refine congrArg₂ (acrossCoord (V (1, x t))) (congrArg Prod.snd hK) ?_
    rw [show τ l (t, (r : ℂ)) = (x t).1 from congrArg Subtype.val hx]
    exact (g.pullVector_longPoint l hr w (a t)).trans (congrArg (D (a t))
      (hc.coordField_right g l (hrz (discRim (a t)))))
  have hV1c : Continuous fun t => V (1, x t) := by fun_prop
  have hDc : Continuous fun t => D (a t) (vec 0 1) :=
    (D.continuous.comp ha).clm_apply continuous_const
  have hVD : ∀ t, LinearIndependent ℝ ![V (1, x t), D (a t) (vec 0 1)] := fun t => by
    rw [hV1']
    exact hpair _ (linearIndependent_neg_axis_vec one_ne_zero)
  have h3 := h2.mul_slitPlane
    (g := fun t => acrossCoord (V (1, x t)) (D (a t) (vec 0 1)) (D (a t) (vec 0 1)))
    (continuous_acrossCoord hV1c hDc hDc) (fun t => by simp only [hxp t, hap t])
    fun t => Complex.mem_slitPlane_iff.2 (.inl (re_acrossCoord_self_pos (hVD t)))
  rw [h3.unique ((hm.mul h1).congr fun t => (congrArg (· * _) (hf1 t)).trans (acrossCoord_mul _ _ _ _)),
    add_sub_cancel_right]
  exact hm

end FurtherNotions.QuadraticCorrection

end
