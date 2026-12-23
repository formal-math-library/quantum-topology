/-
A connected sum with a topologically slice knot is topologically concordant to the other summand.
-/
import Canon.Lemmas.Knot.TopologicallySlice.Concordance
import Canon.Lemmas.Knot.TopologicallySlice.Lens
import Canon.Lemmas.Knot.TopologicallySlice.Subgroup
import Canon.Lemmas.TopManifold.FlatCurtain

/-!
# Connected sums with topologically slice knots

Let `S` be a connected sum of the knots `J` and `L` of the 3-sphere, and let `L` be topologically
slice.  Then `S` and `J` are joined by a locally flat annulus.

Route: in sum position `J` contains the right half of the great circle, `L` the left half, and `S`
is `J` with the right half of `L` in the place of its own.  The cylinder over `J` meets the lens
under the right hemisphere of the top in a flat disc.  The lens is a ball, and the disc is replaced
by the slice disc of `L`, continued by a radial collar, so that it is the old disc near the lower
boundary of the lens.

## Main results

* `Knot.exists_disc_of_isTopologicallySliceKnot`: a slice disc with a prescribed parametrisation of
  its boundary.
* `Knot.SliceLens.IsSumPair.topologicallyConcordant`: the annulus.
* `Knot.TopologicallyConcordant.of_isSphereConnectedSum`: the sum and the other summand are
  topologically concordant.
-/

open Set Metric Topology TopManifold
open Knot.CappedTube (Sphere₃)
open scoped unitInterval NNReal Manifold

noncomputable section

namespace Knot

theorem coe_homeomorphEuclideanSphere (z : Circle) :
    (Circle.homeomorphEuclideanSphere z : EuclideanSpace ℝ (Fin 2)) =
      !₂[(z : ℂ).re, (z : ℂ).im] := by
  refine PiLp.ext fun i => ?_
  have h := congrFun (Complex.orthonormalBasisOneI_repr_apply (z : ℂ)) i
  exact h

/-- A topologically slice knot bounds a disc that is parametrised as the knot along the circle. -/
theorem exists_disc_of_isTopologicallySliceKnot {f : Circle → Sphere₃} (hf : Continuous f)
    (hi : Function.Injective f) (h : IsTopologicallySliceKnot (range f)) :
    ∃ (D : Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (d : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ D), IsProperSubmanifold 4 2 D ∧
      (∀ p, ‖((d p).1 : EuclideanSpace ℝ (Fin 4))‖ = 1 ↔ ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1) ∧
      ∀ (z : Circle) (p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
        (p : EuclideanSpace ℝ (Fin 2)) = !₂[(z : ℂ).re, (z : ℂ).im] →
          ((d p).1 : EuclideanSpace ℝ (Fin 4)) = f z := by
  obtain ⟨D, hD, h₀, h₀K⟩ := h
  have hs : IsSliceDisc D ({p | ∃ q ∈ range f, (q : EuclideanSpace ℝ (Fin 4)) = p} :
      Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) := ⟨hD, h₀, h₀K⟩
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  let a : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun p => (h₀ ⟨p, sphere_subset_closedBall p.2⟩).1
  let b : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun p => ballInclusion (f (Circle.homeomorphEuclideanSphere.symm p))
  have hac : Continuous a := by fun_prop
  have hai : Function.Injective a := fun p q hpq =>
    Subtype.ext (congrArg Subtype.val (h₀.injective (Subtype.ext hpq)) :)
  have hbc : Continuous b := by fun_prop
  have hbi : Function.Injective b := fun p q hpq =>
    Circle.homeomorphEuclideanSphere.symm.injective
      (hi (Subtype.ext (congrArg Subtype.val hpq :)))
  have ha : IsEmbedding a := (hac.isClosedEmbedding hai).isEmbedding
  have hb : IsEmbedding b := (hbc.isClosedEmbedding hbi).isEmbedding
  have hab : range b = range a := by
    have h₁ : range a = (fun p => ((h₀ p : D) : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) ''
        {p | ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1} := by
      ext x
      constructor
      · rintro ⟨p, rfl⟩
        exact ⟨⟨p, sphere_subset_closedBall p.2⟩, mem_sphere_zero_iff_norm.1 p.2, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨⟨p, mem_sphere_zero_iff_norm.2 hp⟩, rfl⟩
    rw [h₁, h₀K]
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨_, ⟨_, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z, rfl⟩, hx⟩
      exact ⟨Circle.homeomorphEuclideanSphere z, Subtype.ext (by simpa [b] using hx)⟩
  let φ := hb.toHomeomorph.trans ((Homeomorph.setCongr hab).trans ha.toHomeomorph.symm)
  have hφ : ∀ p, a (φ p) = b p := fun p =>
    (congrArg Subtype.val (ha.toHomeomorph.apply_symm_apply _)).trans rfl
  refine ⟨D, (Homeomorph.SphereCone.coneHomeomorph φ).trans h₀, hD, fun p => ?_, fun z p hp => ?_⟩
  · set q := Homeomorph.SphereCone.coneHomeomorph φ p with hq
    have hn : ‖(q : EuclideanSpace ℝ (Fin 2))‖ = ‖(p : EuclideanSpace ℝ (Fin 2))‖ :=
      Homeomorph.SphereCone.norm_cone φ p
    rw [← hn]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hK : (h₀ q).1 ∈ ({p | ∃ q ∈ range f, (q : EuclideanSpace ℝ (Fin 4)) = p} :
          Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
        hs.boundary_eq_inter_sphere.superset ⟨(h₀ q).2, h⟩
      rw [← h₀K] at hK
      obtain ⟨q', hq', he⟩ := hK
      rwa [h₀.injective (Subtype.ext he)] at hq'
    · exact (hs.boundary_eq_inter_sphere.subset (h₀K.subset ⟨q, h, rfl⟩)).2
  · have hp1 : ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      rw [hp, ← coe_homeomorphEuclideanSphere]
      exact mem_sphere_zero_iff_norm.1 (Circle.homeomorphEuclideanSphere z).2
    have hpz : (⟨p, mem_sphere_zero_iff_norm.2 hp1⟩ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) =
        Circle.homeomorphEuclideanSphere z :=
      Subtype.ext (hp.trans (coe_homeomorphEuclideanSphere z).symm)
    have hc : Homeomorph.SphereCone.coneHomeomorph φ p =
        ⟨φ (Circle.homeomorphEuclideanSphere z), sphere_subset_closedBall (φ _).2⟩ :=
      Subtype.ext (by
        rw [Homeomorph.SphereCone.coneHomeomorph_apply,
          Homeomorph.SphereCone.cone_of_norm_eq_one _ hp1, hpz])
    rw [Homeomorph.trans_apply, hc]
    exact (congrArg Subtype.val (hφ (Circle.homeomorphEuclideanSphere z))).trans (by
      simp [b])

namespace SliceLens

/-- A point of the circle, as a point of the great circle in the plane of the first two
coordinates. -/
def greatCircle (z : Circle) : Sphere₃ :=
  ⟨!₂[(z : ℂ).re, (z : ℂ).im, 0, 0], by
    rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
      norm_sq_eq]
    have h := Circle.normSq_coe z
    rw [Complex.normSq_apply] at h
    show (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 + 0 ^ 2 + 0 ^ 2 = 1
    linarith⟩

/-- The point of the circle with given coordinates. -/
theorem exists_circle {a b : ℝ} (h : a * a + b * b = 1) :
    ∃ z : Circle, (z : ℂ).re = a ∧ (z : ℂ).im = b := by
  refine ⟨⟨⟨a, b⟩, mem_sphere_zero_iff_norm.2 ?_⟩, rfl, rfl⟩
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_mk, h]

/-- A point of the sphere on the plane of the first two coordinates is on the great circle. -/
theorem exists_greatCircle_eq {x : Sphere₃} (h2 : x.1 2 = 0) (h3 : x.1 3 = 0) :
    ∃ z, greatCircle z = x := by
  have h := sum_sq_eq_one x
  rw [h2, h3] at h
  obtain ⟨z, hre, him⟩ := exists_circle (a := x.1 0) (b := x.1 1) (by linarith)
  refine ⟨z, Subtype.ext (PiLp.ext fun i => ?_)⟩
  fin_cases i
  exacts [hre, him, h2.symm, h3.symm]

/-- The point of the plane to which a point of the cylinder over the great circle is shifted. -/
def planePoint (p : Circle × I) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(p.1 : ℂ).re - 4 * (1 - p.2), (p.1 : ℂ).im]

theorem continuous_planePoint : Continuous planePoint := by
  unfold planePoint
  fun_prop

theorem shift_greatCircle (p : Circle × I) :
    shift (greatCircle p.1, p.2) = !₂[planePoint p 0, planePoint p 1, 0, 0] := rfl

theorem norm_planePoint (p : Circle × I) : ‖planePoint p‖ = ‖shift (greatCircle p.1, p.2)‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two]
  show _ = planePoint p 0 ^ 2 + planePoint p 1 ^ 2 + 0 ^ 2 + 0 ^ 2
  ring

/-- In the lens a point of the cylinder over the great circle is determined by its point in the
plane. -/
theorem planePoint_injOn :
    InjOn planePoint {p | 2 * (1 - (p.2 : ℝ)) ≤ (p.1 : ℂ).re} := by
  intro p hp p' hp' h
  have h1 := norm_shift_le_one (q := (greatCircle p.1, p.2)) hp
  have h2 : shift (greatCircle p.1, p.2) = shift (greatCircle p'.1, p'.2) := by
    rw [shift_greatCircle, shift_greatCircle, h]
  have h3 := lens_shift (q := (greatCircle p.1, p.2)) hp
    (y := ⟨_, mem_closedBall_zero_iff.2 h1⟩) rfl
  rw [lens_shift (q := (greatCircle p'.1, p'.2)) hp' h2] at h3
  have h4 := congrArg (fun q : Sphere₃ × I => q.1.1) h3
  refine Prod.ext (Circle.ext (Complex.ext ?_ ?_)) (congrArg Prod.snd h3 :).symm
  · exact (congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h4).symm
  · exact (congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h4).symm

/-- Every point of the unit disc of the plane comes from the lens. -/
theorem exists_planePoint_eq {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ ≤ 1) :
    ∃ p : Circle × I, 2 * (1 - (p.2 : ℝ)) ≤ (p.1 : ℂ).re ∧ planePoint p = v := by
  have hn : ‖(!₂[v 0, v 1, 0, 0] : EuclideanSpace ℝ (Fin 4))‖ ≤ 1 := by
    have h := EuclideanSpace.real_norm_sq_eq v
    rw [Fin.sum_univ_two] at h
    rw [norm_le_one_iff]
    show v 0 ^ 2 + v 1 ^ 2 + 0 ^ 2 + 0 ^ 2 ≤ 1
    nlinarith [norm_nonneg v]
  set q := lens ⟨_, mem_closedBall_zero_iff.2 hn⟩ with hq
  obtain ⟨z, hz⟩ := exists_greatCircle_eq (x := q.1) rfl rfl
  have hre : (z : ℂ).re = q.1.1 0 := congrArg (fun x : Sphere₃ => x.1 0) hz
  have him : (z : ℂ).im = q.1.1 1 := congrArg (fun x : Sphere₃ => x.1 1) hz
  have hs := shift_lens ⟨_, mem_closedBall_zero_iff.2 hn⟩
  refine ⟨(z, q.2), by rw [hre]; exact lens_mem _, PiLp.ext fun i => ?_⟩
  fin_cases i
  · show (z : ℂ).re - 4 * (1 - (q.2 : ℝ)) = v 0
    rw [hre]
    exact congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 0) hs
  · show (z : ℂ).im = v 1
    rw [him]
    exact congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 1) hs

/-- Over a point at which the curve `K` is locally flat the cylinder over `K` is locally flat, with
charts into the half-space at the two ends. -/
theorem exists_charts_cylinder {K : Set Sphere₃} {x : Sphere₃} (h : HasFlatChartAt 3 1 K x)
    (s : I) :
    ((x, s) ∉ {q : Sphere₃ × I | q.2 = 0 ∨ q.2 = 1} →
      HasFlatChartAt 4 2 {q : Sphere₃ × I | q.1 ∈ K} (x, s)) ∧
      ((x, s) ∈ {q : Sphere₃ × I | q.2 = 0 ∨ q.2 = 1} →
        ∃ Φ : OpenPartialHomeomorph (Sphere₃ × I) (ℝ≥0 × (Fin 3 → ℝ)), (x, s) ∈ Φ.source ∧
          (∀ q ∈ Φ.source, q ∈ {q : Sphere₃ × I | q.1 ∈ K} ↔ OnAxis (Φ q).2) ∧
            ∀ q ∈ Φ.source, q ∈ {q : Sphere₃ × I | q.2 = 0 ∨ q.2 = 1} ↔ (Φ q).1 = 0) := by
  refine ⟨fun hs => ?_, fun hs =>
    ConcordanceDisc.exists_splitChart_end h hs Filter.univ_mem fun _ _ => Iff.rfl⟩
  have h0 : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 fun h => hs (Or.inl (Subtype.ext h.symm))
  have h1 : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 fun h => hs (Or.inr (Subtype.ext h))
  obtain ⟨Φ, hx, hΦ⟩ := h.prod_univ (s : ℝ)
  let e : OpenPartialHomeomorph (Sphere₃ × I) (Sphere₃ × ℝ) :=
    (OpenPartialHomeomorph.refl Sphere₃).prod
      { toFun := Subtype.val
        invFun := projIcc 0 1 zero_le_one
        source := {t | 0 < (t : ℝ) ∧ (t : ℝ) < 1}
        target := Ioo 0 1
        map_source' := fun _ h => h
        map_target' := fun r h => by
          rw [projIcc_of_mem zero_le_one ⟨h.1.le, h.2.le⟩]
          exact h
        left_inv' := fun t _ => projIcc_val _ t
        right_inv' := fun r h => congrArg Subtype.val (projIcc_of_mem _ ⟨h.1.le, h.2.le⟩)
        open_source := isOpen_Ioo.preimage continuous_subtype_val
        open_target := isOpen_Ioo
        continuousOn_toFun := continuous_subtype_val.continuousOn
        continuousOn_invFun := continuous_projIcc.continuousOn }
  refine ⟨e.trans Φ, ⟨⟨trivial, h0, h1⟩, hx⟩, image_source_inter_eq_of_mem_iff _ _ _ ?_⟩
  rintro q ⟨-, hq⟩
  exact Iff.trans (by simp [e]) (mem_iff_of_image_source_inter_eq Φ hΦ hq)

open CassonGordon

/-- Two circles `f₁`, `f₂` in the sphere in sum position: the first runs along the right half of the
great circle and is otherwise on the left, the second runs along the left half and is otherwise on
the right, and in the part `x₀ < ε` of the sphere it is the great circle. -/
structure IsSumPair (f₁ f₂ : Circle → Sphere₃) (ε : ℝ) : Prop where
  continuous₁ : Continuous f₁
  continuous₂ : Continuous f₂
  injective₁ : Function.Injective f₁
  injective₂ : Function.Injective f₂
  right₁ : ∀ z : Circle, 0 ≤ (z : ℂ).re → f₁ z = greatCircle z
  left₁ : ∀ z : Circle, (z : ℂ).re < 0 → (f₁ z).1 0 < 0
  left₂ : ∀ z : Circle, (z : ℂ).re ≤ 0 → f₂ z = greatCircle z
  right₂ : ∀ z : Circle, 0 < (z : ℂ).re → 0 < (f₂ z).1 0
  pos : 0 < ε
  near : ∀ x : Sphere₃, x.1 0 < ε → (x ∈ range f₂ ↔ x.1 2 = 0 ∧ x.1 3 = 0)

variable {f₁ f₂ : Circle → Sphere₃} {ε : ℝ} (h : IsSumPair f₁ f₂ ε)
  {D : Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {d : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ D}
  (hdn : ∀ p, ‖((d p).1 : EuclideanSpace ℝ (Fin 4))‖ = 1 ↔ ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1)
  (hdf : ∀ (z : Circle) (p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
    (p : EuclideanSpace ℝ (Fin 2)) = !₂[(z : ℂ).re, (z : ℂ).im] →
      ((d p).1 : EuclideanSpace ℝ (Fin 4)) = f₂ z)

include hdn in
/-- The radial extension of the disc preserves the norm outside the disc. -/
theorem norm_radialExtensionHomeomorph {v : EuclideanSpace ℝ (Fin 2)} (hv : 1 ≤ ‖v‖) :
    ‖(radialExtensionHomeomorph d hdn v : EuclideanSpace ℝ (Fin 4))‖ = ‖v‖ := by
  show ‖max 1 ‖v‖ • ((d (radialRetract v)).1 : EuclideanSpace ℝ (Fin 4))‖ = ‖v‖
  rw [norm_smul, (hdn _).2 ((norm_radialRetract_eq_one_iff v).2 hv), max_eq_right hv, mul_one,
    norm_norm]

include hdn in
theorem norm_radialExtensionHomeomorph_le {v : EuclideanSpace ℝ (Fin 2)} :
    ‖(radialExtensionHomeomorph d hdn v : EuclideanSpace ℝ (Fin 4))‖ ≤ 2 ↔ ‖v‖ ≤ 2 := by
  rcases le_total 1 ‖v‖ with hv | hv
  · rw [norm_radialExtensionHomeomorph hdn hv]
  · refine iff_of_true ?_ (hv.trans one_le_two)
    show ‖max 1 ‖v‖ • ((d (radialRetract v)).1 : EuclideanSpace ℝ (Fin 4))‖ ≤ 2
    rw [max_eq_left hv, one_smul]
    exact (mem_closedBall_zero_iff.1 (d (radialRetract v)).1.2).trans one_le_two

/-- The cylinder over the first knot, with the slice disc of the second one, extended radially by a
collar, in the place of the disc in which it meets the lens. -/
def annulus (f₁ : Circle → Sphere₃)
    (hdn : ∀ p, ‖((d p).1 : EuclideanSpace ℝ (Fin 4))‖ = 1 ↔ ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1)
    (p : Circle × I) : Sphere₃ × I :=
  if 2 * (1 - (p.2 : ℝ)) ≤ (p.1 : ℂ).re then
    lens (radialRetract ((2 : ℝ)⁻¹ •
      (radialExtensionHomeomorph d hdn ((2 : ℝ) • planePoint p) : EuclideanSpace ℝ (Fin 4))))
  else (f₁ p.1, p.2)

theorem annulus_of_le {p : Circle × I} (hp : 2 * (1 - (p.2 : ℝ)) ≤ (p.1 : ℂ).re) :
    shift (annulus f₁ hdn p) = (2 : ℝ)⁻¹ •
      (radialExtensionHomeomorph d hdn ((2 : ℝ) • planePoint p) : EuclideanSpace ℝ (Fin 4)) := by
  rw [annulus, if_pos hp, shift_lens]
  refine radialRetract_of_norm_le ?_
  have h1 : ‖(2 : ℝ) • planePoint p‖ ≤ 2 := by
    rw [norm_smul, Real.norm_of_nonneg zero_le_two, norm_planePoint]
    linarith [norm_shift_le_one (q := (greatCircle p.1, p.2)) hp]
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  linarith [(norm_radialExtensionHomeomorph_le hdn).2 h1]

theorem norm_circle (z : Circle) :
    ‖(!₂[(z : ℂ).re, (z : ℂ).im] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  rw [← coe_homeomorphEuclideanSphere]
  exact mem_sphere_zero_iff_norm.1 (Circle.homeomorphEuclideanSphere z).2

include hdf in
/-- Outside the disc its radial extension is the cone on the knot. -/
theorem radialExtensionHomeomorph_smul (z : Circle) {r : ℝ} (hr : 1 ≤ r) :
    (radialExtensionHomeomorph d hdn (r • !₂[(z : ℂ).re, (z : ℂ).im]) :
      EuclideanSpace ℝ (Fin 4)) = r • (f₂ z : EuclideanSpace ℝ (Fin 4)) := by
  have hn : ‖r • (!₂[(z : ℂ).re, (z : ℂ).im] : EuclideanSpace ℝ (Fin 2))‖ = r := by
    rw [norm_smul, norm_circle, mul_one, Real.norm_of_nonneg (zero_le_one.trans hr)]
  show max 1 ‖r • (!₂[(z : ℂ).re, (z : ℂ).im] : EuclideanSpace ℝ (Fin 2))‖ •
    ((d (radialRetract _)).1 : EuclideanSpace ℝ (Fin 4)) = _
  rw [hdf z, hn, max_eq_right hr]
  rw [coe_radialRetract_of_one_le (hn.symm ▸ hr), hn, inv_smul_smul₀ (zero_lt_one.trans_le hr).ne']

include h hdf in
/-- On the lower boundary of the lens the disc is the great circle. -/
theorem annulus_eq_of_eq {p : Circle × I} (hp : 2 * (1 - (p.2 : ℝ)) = (p.1 : ℂ).re) :
    lens (radialRetract ((2 : ℝ)⁻¹ •
      (radialExtensionHomeomorph d hdn ((2 : ℝ) • planePoint p) : EuclideanSpace ℝ (Fin 4)))) =
        (f₁ p.1, p.2) := by
  have h0 : 0 ≤ (p.1 : ℂ).re := by linarith [p.2.2.2]
  obtain ⟨z, hre, him⟩ := exists_circle (a := -(p.1 : ℂ).re) (b := (p.1 : ℂ).im) (by
    have h := Circle.normSq_coe p.1
    rw [Complex.normSq_apply] at h
    linarith)
  have hP : planePoint p = !₂[(z : ℂ).re, (z : ℂ).im] := by
    rw [hre, him, planePoint, show 4 * (1 - (p.2 : ℝ)) = 2 * (p.1 : ℂ).re by linarith]
    congr 2
    ring_nf
  have hS : (f₂ z : EuclideanSpace ℝ (Fin 4)) = shift (greatCircle p.1, p.2) := by
    rw [h.left₂ z (by linarith), shift_greatCircle, hP]
    rfl
  rw [hP, radialExtensionHomeomorph_smul hdn hdf z one_le_two, inv_smul_smul₀ two_ne_zero, hS,
    lens_shift (q := (greatCircle p.1, p.2)) hp.le
      (radialRetract_of_norm_le (norm_shift_le_one (q := (greatCircle p.1, p.2)) hp.le)),
    h.right₁ _ h0]

include h hdf in
theorem continuous_annulus : Continuous (annulus f₁ hdn) := by
  refine Continuous.if_le ?_ ?_ (by fun_prop) (by fun_prop) fun p hp =>
    annulus_eq_of_eq h hdn hdf hp
  · exact continuous_lens.comp (continuous_radialRetract.comp ((continuous_subtype_val.comp
      ((radialExtensionHomeomorph d hdn).continuous.comp
        (continuous_planePoint.const_smul (2 : ℝ)))).const_smul (2 : ℝ)⁻¹))
  · exact (h.continuous₁.comp continuous_fst).prodMk continuous_snd

theorem annulus_of_lt {p : Circle × I} (hp : (p.1 : ℂ).re < 2 * (1 - (p.2 : ℝ))) :
    annulus f₁ hdn p = (f₁ p.1, p.2) :=
  if_neg hp.not_ge

theorem annulus_mem {p : Circle × I} (hp : 2 * (1 - (p.2 : ℝ)) ≤ (p.1 : ℂ).re) :
    2 * (1 - ((annulus f₁ hdn p).2 : ℝ)) ≤ (annulus f₁ hdn p).1.1 0 := by
  rw [annulus, if_pos hp]
  exact lens_mem _

include h in
/-- Outside the lens the points of the annulus are outside the lens. -/
theorem lt_of_lt {z : Circle} {s : I} (hz : (z : ℂ).re < 2 * (1 - (s : ℝ))) :
    (f₁ z).1 0 < 2 * (1 - (s : ℝ)) := by
  rcases le_or_gt 0 (z : ℂ).re with h0 | h0
  · rw [h.right₁ z h0]
    exact hz
  · linarith [h.left₁ z h0, s.2.2]

include h in
theorem injective_annulus : Function.Injective (annulus f₁ hdn) := by
  have hmix : ∀ p p' : Circle × I, 2 * (1 - (p.2 : ℝ)) ≤ (p.1 : ℂ).re →
      (p'.1 : ℂ).re < 2 * (1 - (p'.2 : ℝ)) → annulus f₁ hdn p ≠ annulus f₁ hdn p' := by
    intro p p' hp hp' he
    have h1 := annulus_mem (f₁ := f₁) hdn hp
    rw [he, annulus_of_lt hdn hp'] at h1
    exact h1.not_gt (lt_of_lt h hp')
  intro p p' he
  rcases le_or_gt (2 * (1 - (p.2 : ℝ))) (p.1 : ℂ).re with hp | hp <;>
    rcases le_or_gt (2 * (1 - (p'.2 : ℝ))) (p'.1 : ℂ).re with hp' | hp'
  · have h1 := congrArg shift he
    rw [annulus_of_le hdn hp, annulus_of_le hdn hp'] at h1
    have h2 := (radialExtensionHomeomorph d hdn).injective
      (Subtype.ext (smul_right_injective _ (inv_ne_zero two_ne_zero) h1))
    exact planePoint_injOn hp hp' (smul_right_injective _ (two_ne_zero (α := ℝ)) h2)
  · exact absurd he (hmix p p' hp hp')
  · exact absurd he.symm (hmix p' p hp' hp)
  · rw [annulus_of_lt hdn hp, annulus_of_lt hdn hp'] at he
    exact Prod.ext (h.injective₁ (congrArg Prod.fst he :)) (congrArg Prod.snd he :)

include h in
/-- In the lens the annulus is the extended disc. -/
theorem mem_range_annulus_of_le {q : Sphere₃ × I} (hq : 2 * (1 - (q.2 : ℝ)) ≤ q.1.1 0) :
    q ∈ range (annulus f₁ hdn) ↔ (2 : ℝ) • shift q ∈ radialExtension D := by
  constructor
  · rintro ⟨p, rfl⟩
    rcases le_or_gt (2 * (1 - (p.2 : ℝ))) (p.1 : ℂ).re with hp | hp
    · rw [annulus_of_le hdn hp, smul_inv_smul₀ two_ne_zero]
      exact (radialExtensionHomeomorph d hdn _).2
    · rw [annulus_of_lt hdn hp] at hq
      exact absurd hq (lt_of_lt h hp).not_ge
  · intro hD
    obtain ⟨v, hv⟩ := (radialExtensionHomeomorph d hdn).surjective ⟨_, hD⟩
    have hv' := congrArg Subtype.val hv
    have hn : ‖(2 : ℝ)⁻¹ • v‖ ≤ 1 := by
      have h2 : ‖v‖ ≤ 2 := by
        rw [← norm_radialExtensionHomeomorph_le hdn, hv', norm_smul,
          Real.norm_of_nonneg zero_le_two]
        linarith [norm_shift_le_one hq]
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith
    obtain ⟨p, hp, hpv⟩ := exists_planePoint_eq hn
    refine ⟨p, ?_⟩
    rw [annulus, if_pos hp, hpv, smul_inv_smul₀ two_ne_zero, hv', inv_smul_smul₀ two_ne_zero]
    exact lens_shift hq (radialRetract_of_norm_le (norm_shift_le_one hq))

include h in
/-- Outside the lens the annulus is the cylinder over the first knot. -/
theorem mem_range_annulus_of_lt {q : Sphere₃ × I} (hq : q.1.1 0 < 2 * (1 - (q.2 : ℝ))) :
    q ∈ range (annulus f₁ hdn) ↔ q.1 ∈ range f₁ := by
  constructor
  · rintro ⟨p, rfl⟩
    rcases le_or_gt (2 * (1 - (p.2 : ℝ))) (p.1 : ℂ).re with hp | hp
    · exact absurd hq (annulus_mem hdn hp).not_gt
    · rw [annulus_of_lt hdn hp]
      exact mem_range_self _
  · rintro ⟨z, hz⟩
    refine ⟨(z, q.2), ?_⟩
    rw [annulus_of_lt hdn, hz]
    rcases le_or_gt 0 (z : ℂ).re with h0 | h0
    · rw [← hz, h.right₁ z h0] at hq
      exact hq
    · exact h0.trans_le (by linarith [q.2.2.2])

include h in
/-- On the right the first knot is the great circle. -/
theorem mem_range_iff_of_nonneg {x : Sphere₃} (hx : 0 ≤ x.1 0) :
    x ∈ range f₁ ↔ x.1 2 = 0 ∧ x.1 3 = 0 := by
  constructor
  · rintro ⟨z, rfl⟩
    rcases le_or_gt 0 (z : ℂ).re with h0 | h0
    · rw [h.right₁ z h0]
      exact ⟨rfl, rfl⟩
    · exact absurd hx (h.left₁ z h0).not_ge
  · rintro ⟨h2, h3⟩
    obtain ⟨z, rfl⟩ := exists_greatCircle_eq h2 h3
    exact ⟨z, h.right₁ z hx⟩

include hdn hdf in
/-- Outside the ball the radial extension of the disc is the cone on the knot. -/
theorem smul_mem_radialExtension_iff {x : Sphere₃} {r : ℝ} (hr : 1 ≤ r) :
    r • (x : EuclideanSpace ℝ (Fin 4)) ∈ radialExtension D ↔ x ∈ range f₂ := by
  have hx : ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
  have hr' : radialRetract (r • (x : EuclideanSpace ℝ (Fin 4))) = ballInclusion x :=
    radialRetract_smul (y := ballInclusion x) hr (Or.inr hx)
  show radialRetract _ ∈ D ↔ _
  rw [hr']
  constructor
  · intro hD
    have hp : d (d.symm ⟨_, hD⟩) = ⟨_, hD⟩ := d.apply_symm_apply _
    set p := d.symm ⟨_, hD⟩
    have hpn : ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1 := (hdn p).1 (by rw [hp]; exact hx)
    have h := EuclideanSpace.real_norm_sq_eq (p : EuclideanSpace ℝ (Fin 2))
    rw [hpn, Fin.sum_univ_two] at h
    obtain ⟨z, hre, him⟩ := exists_circle (a := p.1 0) (b := p.1 1) (by linarith)
    refine ⟨z, Subtype.ext ?_⟩
    rw [← hdf z p (PiLp.ext fun i => by fin_cases i; exacts [hre.symm, him.symm]), hp]
  · rintro ⟨z, rfl⟩
    have h := hdf z ⟨_, mem_closedBall_zero_iff.2 (norm_circle z).le⟩ rfl
    rw [← show (d ⟨_, mem_closedBall_zero_iff.2 (norm_circle z).le⟩).1 = ballInclusion (f₂ z) from
      Subtype.ext h]
    exact Subtype.coe_prop _

include h hdf in
/-- Outside the part of the lens in which the disc is not the great circle the annulus is the
cylinder over the first knot. -/
theorem mem_range_annulus_of_standard {q : Sphere₃ × I}
    (hq : q.1.1 0 < 2 * (1 - (q.2 : ℝ)) ∨ 1 / 2 < ‖shift q‖ ∧ shift q 0 < ε * ‖shift q‖) :
    q ∈ range (annulus f₁ hdn) ↔ q.1 ∈ range f₁ := by
  rcases lt_or_ge (q.1.1 0) (2 * (1 - (q.2 : ℝ))) with h0 | h0
  · exact mem_range_annulus_of_lt h hdn h0
  obtain ⟨hn, hε⟩ := hq.resolve_left h0.not_gt
  have hn0 : 0 < ‖shift q‖ := lt_trans (by norm_num) hn
  let x : Sphere₃ := ⟨‖shift q‖⁻¹ • shift q, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn0.ne']⟩
  have hx : (2 : ℝ) • shift q = (2 * ‖shift q‖) • (x : EuclideanSpace ℝ (Fin 4)) := by
    show _ = (2 * ‖shift q‖) • (‖shift q‖⁻¹ • shift q)
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hn0.ne', mul_one]
  have hx0 : x.1 0 < ε := by
    show ‖shift q‖⁻¹ * shift q 0 < ε
    rwa [inv_mul_lt_iff₀ hn0, mul_comm]
  have hxi : ∀ i, x.1 i = 0 ↔ shift q i = 0 := fun i => by
    show ‖shift q‖⁻¹ * shift q i = 0 ↔ _
    rw [mul_eq_zero_iff_left (inv_ne_zero hn0.ne')]
  rw [mem_range_annulus_of_le h hdn h0, hx,
    smul_mem_radialExtension_iff hdn hdf (by linarith), h.near x hx0, hxi, hxi,
    mem_range_iff_of_nonneg h (by linarith [q.2.2.2])]
  exact Iff.rfl

/-- Charts of a set at a point, flat off `B` and into the half-space on `B`, are carried back by
charts between spaces. -/
theorem exists_charts_of_charts {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) {A B : Set X} {A' B' : Set Y}
    (hA : ∀ y ∈ e.source, y ∈ A ↔ e y ∈ A') (hB : ∀ y ∈ e.source, y ∈ B ↔ e y ∈ B') {x : X}
    (hx : x ∈ e.source)
    (hc : (e x ∉ B' → HasFlatChartAt 4 2 A' (e x)) ∧
      (e x ∈ B' → ∃ Φ : OpenPartialHomeomorph Y (ℝ≥0 × (Fin 3 → ℝ)), e x ∈ Φ.source ∧
        (∀ y ∈ Φ.source, y ∈ A' ↔ OnAxis (Φ y).2) ∧ ∀ y ∈ Φ.source, y ∈ B' ↔ (Φ y).1 = 0)) :
    (x ∉ B → HasFlatChartAt 4 2 A x) ∧
      (x ∈ B → ∃ Φ : OpenPartialHomeomorph X (ℝ≥0 × (Fin 3 → ℝ)), x ∈ Φ.source ∧
        (∀ y ∈ Φ.source, y ∈ A ↔ OnAxis (Φ y).2) ∧ ∀ y ∈ Φ.source, y ∈ B ↔ (Φ y).1 = 0) := by
  constructor
  · intro hxB
    obtain ⟨Φ, hxΦ, hΦ⟩ := hc.1 fun h => hxB ((hB x hx).2 h)
    exact ⟨e.trans Φ, ⟨hx, hxΦ⟩, image_source_inter_eq_of_mem_iff _ _ _ fun y hy =>
      (hA y hy.1).trans (mem_iff_of_image_source_inter_eq Φ hΦ hy.2)⟩
  · intro hxB
    obtain ⟨Φ, hxΦ, hΦA, hΦB⟩ := hc.2 ((hB x hx).1 hxB)
    exact ⟨e.trans Φ, ⟨hx, hxΦ⟩, fun y hy => (hA y hy.1).trans (hΦA _ hy.2),
      fun y hy => (hB y hy.1).trans (hΦB _ hy.2)⟩

include h hdf in
/-- **The annulus is locally flat.** -/
theorem isLocallyFlatEmbedding_annulus (hD : IsProperSubmanifold 4 2 D)
    (hK₁ : ∀ x ∈ range f₁, HasFlatChartAt 3 1 (range f₁) x)
    (hK₂ : ∀ x ∈ range f₂, HasFlatChartAt 3 1 (range f₂) x) :
    IsLocallyFlatEmbedding {q : Sphere₃ × I | q.2 = 0 ∨ q.2 = 1} (annulus f₁ hdn) := by
  have key : ∀ q ∈ range (annulus f₁ hdn), (q ∉ {q : Sphere₃ × I | q.2 = 0 ∨ q.2 = 1} →
      HasFlatChartAt 4 2 (range (annulus f₁ hdn)) q) ∧ (q ∈ {q : Sphere₃ × I | q.2 = 0 ∨ q.2 = 1} →
      ∃ Φ : OpenPartialHomeomorph (Sphere₃ × I) (ℝ≥0 × (Fin 3 → ℝ)), q ∈ Φ.source ∧
        (∀ y ∈ Φ.source, y ∈ range (annulus f₁ hdn) ↔ OnAxis (Φ y).2) ∧
        ∀ y ∈ Φ.source, y ∈ {q : Sphere₃ × I | q.2 = 0 ∨ q.2 = 1} ↔ (Φ y).1 = 0) := by
    intro q hq
    by_cases hstd : q.1.1 0 < 2 * (1 - (q.2 : ℝ)) ∨ 1 / 2 < ‖shift q‖ ∧ shift q 0 < ε * ‖shift q‖
    · have hO : IsOpen {q : Sphere₃ × I | q.1.1 0 < 2 * (1 - (q.2 : ℝ)) ∨
          1 / 2 < ‖shift q‖ ∧ shift q 0 < ε * ‖shift q‖} := by
        have hs := continuous_shift
        have h0 : Continuous fun q : Sphere₃ × I => q.1.1 0 := by fun_prop
        have h2 : Continuous fun q : Sphere₃ × I => 2 * (1 - (q.2 : ℝ)) := by fun_prop
        exact (isOpen_lt h0 h2).union
          ((isOpen_lt continuous_const hs.norm).inter
            (isOpen_lt ((PiLp.continuous_apply 2 _ 0).comp hs) (continuous_const.mul hs.norm)))
      exact exists_charts_of_charts (OpenPartialHomeomorph.ofSet _ hO)
        (fun y hy => mem_range_annulus_of_standard h hdn hdf hy) (fun _ _ => Iff.rfl) hstd
        (exists_charts_cylinder (hK₁ _ ((mem_range_annulus_of_standard h hdn hdf hstd).1 hq)) q.2)
    rw [not_or, not_lt, not_and, not_lt] at hstd
    obtain ⟨h0, hstd⟩ := hstd
    have hlt : 2 * (1 - (q.2 : ℝ)) < q.1.1 0 := by
      refine lt_of_le_of_ne h0 fun he => ?_
      have hn : ‖shift q‖ = 1 := by
        rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, norm_shift_sq, ← he]
        ring
      have h1 := hstd (by rw [hn]; norm_num)
      rw [hn, mul_one, show shift q 0 = q.1.1 0 - 4 * (1 - q.2) from rfl, ← he] at h1
      linarith [h.pos, q.2.2.2]
    have hle := fun y (hy : 2 * (1 - ((y : Sphere₃ × I).2 : ℝ)) < y.1.1 0) =>
      mem_range_annulus_of_le h hdn hy.le
    have hpos : ∀ y : Sphere₃ × I, 2 * (1 - (y.2 : ℝ)) < y.1.1 0 → y.2 ≠ 0 := by
      intro y hy h0
      have h1 : |y.1.1 0| ≤ 1 :=
        (PiLp.norm_apply_le _ 0).trans_eq (mem_sphere_zero_iff_norm.1 y.1.2)
      rw [h0] at hy
      norm_num at hy
      linarith [(abs_le.1 h1).2]
    by_cases h1 : q.2 = 1
    · have hqs : q ∈ (outerChart (greatCircle 1)).source :=
        ⟨hlt, by rw [(norm_shift_eq_one_iff hlt).2 h1]; norm_num⟩
      have hA : ∀ y ∈ (outerChart (greatCircle 1)).source, y ∈ range (annulus f₁ hdn) ↔
          (outerChart (greatCircle 1) y).1 ∈ range f₂ := by
        intro y hy
        have hn0 : 0 < ‖shift y‖ := lt_trans (by norm_num) hy.2
        rw [hle y hy.1, ← smul_mem_radialExtension_iff hdn hdf (r := 2 * ‖shift y‖)
          (by linarith [hy.2])]
        show _ ↔ (2 * ‖shift y‖) • (Manifold.SphereCone.radial (greatCircle 1) (shift y) :
          EuclideanSpace ℝ (Fin 4)) ∈ _
        rw [mul_smul, Manifold.SphereCone.norm_smul_radial _ (norm_pos_iff.1 hn0)]
      refine exists_charts_of_charts (outerChart (greatCircle 1)) (A' := {p | p.1 ∈ range f₂})
        (B' := {p | p.2 = 0 ∨ p.2 = 1}) hA (fun y hy => ?_) hqs
        (exists_charts_cylinder (hK₂ _ ((hA q hqs).1 hq)) _)
      have h2 : ((outerChart (greatCircle 1) y).2 : ℝ) = 2 * ‖shift y‖ - 1 :=
        congrArg Subtype.val (projIcc_of_mem zero_le_one
          ⟨by linarith [hy.2], by linarith [norm_shift_le_one hy.1.le]⟩)
      show y.2 = 0 ∨ y.2 = 1 ↔ (outerChart (greatCircle 1) y).2 = 0 ∨ _ = 1
      rw [or_iff_right (hpos y hy.1), or_iff_right (fun h0 => by
        rw [h0, Icc.coe_zero] at h2
        linarith [hy.2]), ← norm_shift_eq_one_iff hy.1, Subtype.ext_iff, h2, Icc.coe_one]
      constructor <;> intro h <;> linarith
    · have hqs : q ∈ innerChart.source :=
        ⟨hlt, lt_of_le_of_ne q.2.2.2 fun h => h1 (Subtype.ext h)⟩
      refine ⟨fun _ => ?_, fun hB => absurd hB (not_or.2 ⟨hpos q hlt, h1⟩)⟩
      obtain ⟨Φ, hx, hΦ⟩ := hasFlatChartAt_radialExtension hD ((hle q hlt).1 hq)
      exact ⟨innerChart.trans Φ, ⟨hqs, hx⟩, image_source_inter_eq_of_mem_iff _ _ _ fun y hy =>
        (hle y hy.1.1).trans (mem_iff_of_image_source_inter_eq Φ hΦ hy.2)⟩
  exact StackedConcordance.isLocallyFlatEmbedding_of_charts
    ((continuous_annulus h hdn hdf).isClosedEmbedding (injective_annulus h hdn)).isEmbedding
    (fun q hq => (key q hq).1) fun q hq => (key q hq).2

include h hdf in
/-- Only the ends of the annulus lie in the ends of the cylinder. -/
theorem eq_zero_or_eq_one_of_annulus {p : Circle × I}
    (hp : (annulus f₁ hdn p).2 = 0 ∨ (annulus f₁ hdn p).2 = 1) : p.2 = 0 ∨ p.2 = 1 := by
  rcases lt_or_ge (p.1 : ℂ).re (2 * (1 - (p.2 : ℝ))) with h0 | h0
  · rwa [annulus_of_lt hdn h0] at hp
  rcases h0.eq_or_lt with h1 | h1
  · rwa [annulus, if_pos h1.le, annulus_eq_of_eq h hdn hdf h1] at hp
  have hm := annulus_mem (f₁ := f₁) hdn h0
  have hs := annulus_of_le (f₁ := f₁) hdn h0
  have hx : |(annulus f₁ hdn p).1.1 0| ≤ 1 :=
    (PiLp.norm_apply_le _ 0).trans_eq (mem_sphere_zero_iff_norm.1 (annulus f₁ hdn p).1.2)
  refine Or.inr ((norm_shift_eq_one_iff (q := (greatCircle p.1, p.2)) h1).1 ?_)
  rcases hp with hp | hp
  · rw [hp] at hm
    norm_num at hm
    linarith [(abs_le.1 hx).2]
  · have h2 : ‖shift (annulus f₁ hdn p)‖ = 1 := by
      rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, norm_shift_sq, hp]
      simp
    rw [hs, norm_smul, Real.norm_of_nonneg (by norm_num)] at h2
    have h3 : ‖(2 : ℝ) • planePoint p‖ = 2 * ‖planePoint p‖ := by
      rw [norm_smul, Real.norm_of_nonneg zero_le_two]
    rw [← norm_planePoint]
    rcases le_total 1 ‖(2 : ℝ) • planePoint p‖ with hv | hv
    · rw [norm_radialExtensionHomeomorph hdn hv] at h2
      linarith
    · have h4 := mem_closedBall_zero_iff.1 (d (radialRetract ((2 : ℝ) • planePoint p))).1.2
      rw [show (radialExtensionHomeomorph d hdn ((2 : ℝ) • planePoint p) :
        EuclideanSpace ℝ (Fin 4)) = (d (radialRetract ((2 : ℝ) • planePoint p))).1 by
          show max 1 _ • _ = _
          rw [max_eq_left hv, one_smul]] at h2
      linarith

/-- **The sum is concordant to the first knot** if the second one is topologically slice. -/
theorem IsSumPair.topologicallyConcordant (h : IsSumPair f₁ f₂ ε)
    (hs : IsTopologicallySliceKnot (range f₂))
    (hK₁ : ∀ x ∈ range f₁, HasFlatChartAt 3 1 (range f₁) x)
    (hK₂ : ∀ x ∈ range f₂, HasFlatChartAt 3 1 (range f₂) x) {f : Circle → Sphere₃}
    (hf₁ : ∀ z : Circle, (z : ℂ).re < 0 → f z = f₁ z)
    (hf₂ : ∀ z : Circle, 0 ≤ (z : ℂ).re → f z = f₂ z) :
    TopologicallyConcordant (fun p : Fin 1 × Circle => f₁ p.2) fun p => f p.2 := by
  obtain ⟨D, d, hD, hdn, hdf⟩ :=
    exists_disc_of_isTopologicallySliceKnot h.continuous₂ h.injective₂ hs
  have hflat := isLocallyFlatEmbedding_annulus h hdn hdf hD hK₁ hK₂
  refine ⟨fun p => annulus f₁ hdn p.2, fun _ z => annulus_of_lt hdn ?_, fun _ z => ?_,
    fun p hp => eq_zero_or_eq_one_of_annulus h hdn hdf hp, ?_, ?_⟩
  · have h1 := (Complex.re_le_norm (z : ℂ)).trans_eq (Circle.norm_coe z)
    show (z : ℂ).re < 2 * (1 - 0)
    linarith
  · show annulus f₁ hdn (z, 1) = (f z, 1)
    rcases lt_or_ge (z : ℂ).re 0 with h0 | h0
    · rw [annulus_of_lt hdn (by simpa using h0), hf₁ z h0]
    · have hx : 0 ≤ (f₂ z).1 0 := by
        rcases h0.eq_or_lt with h1 | h1
        · rw [h.left₂ z h1.ge]
          exact h0
        · exact (h.right₂ z h1).le
      have hs : shift (f₂ z, 1) = f₂ z := PiLp.ext fun i => by fin_cases i <;> simp [shift]
      have hp : planePoint (z, 1) = !₂[(z : ℂ).re, (z : ℂ).im] := by simp [planePoint]
      rw [annulus, if_pos (by simpa using h0), hp,
        radialExtensionHomeomorph_smul hdn hdf z one_le_two, inv_smul_smul₀ two_ne_zero, hf₂ z h0]
      exact lens_shift (q := (f₂ z, 1)) (by simpa using hx) (by
        rw [hs]
        exact radialRetract_of_norm_le (mem_sphere_zero_iff_norm.1 (f₂ z).2).le)
  · exact hflat.1.comp (Homeomorph.uniqueProd (Fin 1) (Circle × I)).isEmbedding
  · have hr : range (fun p : Fin 1 × Circle × I => annulus f₁ hdn p.2) =
        range (annulus f₁ hdn) :=
      (Homeomorph.uniqueProd (Fin 1) (Circle × I)).surjective.range_comp (annulus f₁ hdn)
    rw [hr]
    exact hflat.2

/-- Two knots of `ℝ³` in sum position, seen in the sphere. -/
theorem exists_isSumPair {k₁ k₂ k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsSumPosition (k₁ 0) (k₂ 0) (k 0)) :
    ∃ ε, IsSumPair (k₁.toSphere.toCircle 0) (k₂.toSphere.toCircle 0) ε := by
  obtain ⟨⟨c₁, hc₁, hk₁, hx₁⟩, ⟨c₂, hc₂, hk₂, hx₂⟩, -, -⟩ := h
  have hcos : ∀ t, ((Circle.exp t : Circle) : ℂ).re = Real.cos t := fun t => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have hsin : ∀ t, ((Circle.exp t : Circle) : ℂ).im = Real.sin t := fun t => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have hstd : ∀ (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ),
      k 0 t = !₂[Real.cos t, Real.sin t, 0] →
        k.toSphere.toCircle 0 (Circle.exp t) = greatCircle (Circle.exp t) := by
    intro k t hk
    have hn : ‖k 0 t‖ = 1 := by
      rw [hk, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, norm_sq_eq_sum_three]
      simp [Real.cos_sq_add_sin_sq]
    refine Subtype.ext ?_
    show _ = !₂[((Circle.exp t : Circle) : ℂ).re, ((Circle.exp t : Circle) : ℂ).im, 0, 0]
    rw [Link.toCircle_exp, Link.toSphere_apply, stereoInv_of_norm_eq_one hn, hk, hcos, hsin]
    simp
  have hsgn : ∀ (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ),
      ∃ r > 0, (k.toSphere.toCircle 0 (Circle.exp t)).1 0 = r * k 0 t 0 := by
    intro k t
    refine ⟨2 / (‖k 0 t‖ ^ 2 + 1), by positivity, ?_⟩
    rw [Link.toCircle_exp, Link.toSphere_apply, stereoInv_apply]
    simp [div_mul_eq_mul_div]
  have hc : ∀ k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, Continuous (k.toSphere.toCircle 0) :=
    fun k => (k.toSphere.contMDiff_toCircle 0).continuous
  have hright : ∀ z : Circle, 0 < (z : ℂ).re → 0 < (k₂.toSphere.toCircle 0 z).1 0 := fun z hz => by
    rw [← Circle.exp_arg z] at hz ⊢
    obtain ⟨r, hr, h⟩ := hsgn k₂ (Complex.arg z)
    rw [h]
    exact mul_pos hr (hx₂ _ (hcos _ ▸ hz))
  have hleft : ∀ z : Circle, (z : ℂ).re < c₂ → k₂.toSphere.toCircle 0 z = greatCircle z :=
    fun z hz => by
      rw [← Circle.exp_arg z] at hz ⊢
      exact hstd k₂ _ (hk₂ _ (hcos _ ▸ hz))
  obtain ⟨δ, hδ, hδ'⟩ := (isClosed_le continuous_const (by fun_prop) :
    IsClosed {z : Circle | c₂ ≤ (z : ℂ).re}).isCompact.exists_forall_le'
      (f := fun z => (k₂.toSphere.toCircle 0 z).1 0)
      ((PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp (hc k₂))).continuousOn
      fun z hz => hright z (hc₂.trans_le hz)
  refine ⟨min c₂ δ, hc k₁, hc k₂, k₁.toSphere.injective_toCircle 0,
    k₂.toSphere.injective_toCircle 0, fun z hz => ?_, fun z hz => ?_,
    fun z hz => hleft z (hz.trans_lt hc₂), hright, lt_min hc₂ hδ, fun x hx => ⟨?_, fun h => ?_⟩⟩
  · rw [← Circle.exp_arg z] at hz ⊢
    exact hstd k₁ _ (hk₁ _ (hc₁.trans_le (hcos _ ▸ hz)))
  · rw [← Circle.exp_arg z] at hz ⊢
    obtain ⟨r, hr, h⟩ := hsgn k₁ (Complex.arg z)
    rw [h]
    exact mul_neg_of_pos_of_neg hr (hx₁ _ (hcos _ ▸ hz))
  · rintro ⟨z, rfl⟩
    rw [hleft z (not_le.1 fun h => (hx.trans_le (min_le_right _ _)).not_ge (hδ' z h))]
    exact ⟨rfl, rfl⟩
  · obtain ⟨z, rfl⟩ := exists_greatCircle_eq h.1 h.2
    exact ⟨z, hleft z (hx.trans_le (min_le_left _ _))⟩

end SliceLens

/-- **A connected sum with a topologically slice knot** is topologically concordant to the other
summand. -/
theorem TopologicallyConcordant.of_isSphereConnectedSum
    {J L S : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {j s : Fin 1 × Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hL : IsTopologicallySliceKnot L.carrier) (hS : IsSphereConnectedSum J L S)
    (hj : ∀ i t, j (i, Circle.exp t) = J i t) (hs : ∀ i t, s (i, Circle.exp t) = S i t) :
    TopologicallyConcordant s j := by
  obtain ⟨L₁, L₂, L', i₁, i₂, i, k₁, k₂, k, j₁, j₂, j', hp⟩ := hS
  obtain ⟨ε, hε⟩ := SliceLens.exists_isSumPair hp
  have hcos : ∀ t, ((Circle.exp t : Circle) : ℂ).re = Real.cos t := fun t => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have hr : range (k₂.toSphere.toCircle 0) = k₂.toSphere.carrier := by
    rw [Link.carrier_eq_iUnion_range_toCircle]
    exact (iSup_unique fun i : Fin 1 => range (k₂.toSphere.toCircle i)).symm
  have hflat : ∀ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      ∀ x ∈ range (K.toCircle 0), HasFlatChartAt 3 1 (range (K.toCircle 0)) x := by
    rintro K _ ⟨z, rfl⟩
    exact hasFlatChartAt_of_isSmoothEmbedding (K.isSmoothEmbedding_toCircle 0) z
      ⟨univ, isOpen_univ, trivial, rfl⟩
  have key := hε.topologicallyConcordant
    (hr ▸ isTopologicallySliceKnot_of_isotopic (i₂.trans j₂.toSphere.symm) hL)
    (hflat k₁.toSphere) (hflat k₂.toSphere) (f := k.toSphere.toCircle 0) (fun z hz => ?_)
    fun z hz => ?_
  · have h₁ : Concordant J k₁.toSphere := (i₁.trans j₁.toSphere.symm).concordant
    have h₂ : Concordant k.toSphere S := (i.trans j'.toSphere.symm).symm.concordant
    refine ((h₁.topologicallyConcordant hj fun i t => ?_).trans
      (key.trans (h₂.topologicallyConcordant (fun i t => ?_) hs))).symm
    all_goals
      obtain rfl := Subsingleton.elim i 0
      exact Link.toCircle_exp _ _ _
  · rw [← Circle.exp_arg z, hcos] at hz
    rw [← Circle.exp_arg z, Link.toCircle_exp, Link.toCircle_exp, Link.toSphere_apply,
      Link.toSphere_apply, hp.2.2.2 _ hz.le]
  · rw [← Circle.exp_arg z, hcos] at hz
    rw [← Circle.exp_arg z, Link.toCircle_exp, Link.toCircle_exp, Link.toSphere_apply,
      Link.toSphere_apply, hp.2.2.1 _ hz]

end Knot
