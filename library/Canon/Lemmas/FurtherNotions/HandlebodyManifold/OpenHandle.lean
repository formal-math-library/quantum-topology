/-
The open 2-handle of dimension four and its polar coordinates.
-/
import Canon.Lemmas.CassonGordon.Filling.Direction
import Canon.Lemmas.Manifold.RegularSublevelChart
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.Attachment
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.HalfSpace

/-!
# The open 2-handle

The open 2-handle is the product of the plane and the closed disc, with charts in the half-space of
dimension four.  Polar coordinates in the plane and stereographic projection of half-spheres turn
the handle without its cocore into the product of the circle and a half-space without its origin.

## Main definitions

* `FurtherNotions.RelativeHandlebody.openHandle`: the open 2-handle.
* `FurtherNotions.RelativeHandlebody.handleDiffeomorph`: it is the product of the plane and the disc.
* `FurtherNotions.RelativeHandlebody.toTube`: the polar coordinates.

## Main results

* `FurtherNotions.RelativeHandlebody.isLocalDiffeomorphAt_toTube`: off the cocore they are a local
  diffeomorphism.
* `FurtherNotions.RelativeHandlebody.ofTube_toTube`, `FurtherNotions.RelativeHandlebody.toTube_ofTube`: they
  are a bijection.
-/

open Set Function Filter Metric Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The open 2-handle, the product of the plane and the closed disc. -/
def openHandle : Set (ℂ × EuclideanSpace ℝ (Fin 2)) :=
  {p | ‖p.2‖ ≤ 1}

instance : Nonempty openHandle :=
  ⟨⟨0, norm_zero.trans_le zero_le_one⟩⟩

/-- Every point of the open 2-handle lies in a chart with values in the half-space of dimension
four. -/
theorem exists_chart_openHandle (x : openHandle) :
    ∃ c : Manifold.DomainChart (𝓡∂ 4) openHandle,
      (x : ℂ × EuclideanSpace ℝ (Fin 2)) ∈ c.source := by
  have hV : finrank ℝ (ℂ × EuclideanSpace ℝ (Fin 2)) = 4 := by simp
  have hF : ContDiff ℝ ∞ fun p : ℂ × EuclideanSpace ℝ (Fin 2) => 1 - ‖p.2‖ ^ 2 :=
    contDiff_const.sub (contDiff_snd.norm_sq ℝ)
  rcases x with ⟨p, hp⟩
  rcases (show ‖p.2‖ ≤ 1 from hp).lt_or_eq with h | h
  · refine Manifold.DomainChart.exists_of_mem_interior hV
      (mem_interior.2 ⟨{q | ‖q.2‖ < 1}, fun q hq => ?_,
        isOpen_lt continuous_snd.norm continuous_const, h⟩)
    exact le_of_lt (show ‖q.2‖ < 1 from hq)
  · refine Manifold.DomainChart.exists_of_regular hV isOpen_univ (mem_univ p) hF.contDiffOn ?_
      fun q _ => by rw [sub_nonneg, sq_le_one_iff₀ (norm_nonneg _)]; rfl
    intro h0
    have h1 : HasFDerivAt (fun p : ℂ × EuclideanSpace ℝ (Fin 2) => 1 - ‖p.2‖ ^ 2)
        (0 : ℂ × EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) p := by
      rw [← h0]
      exact (hF.differentiable (by simp) p).hasFDerivAt
    have h2 := ((hasStrictFDerivAt_norm_sq p.2).hasFDerivAt.comp p
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℂ) (F := EuclideanSpace ℝ (Fin 2)) (p := p))).const_sub 1
    have h3 := congrArg (fun L : ℂ × EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L (0, p.2)) (h1.unique h2)
    simp [h] at h3

instance : ChartedSpace (EuclideanHalfSpace 4) openHandle :=
  Manifold.DomainChart.chartedSpace exists_chart_openHandle

instance : IsManifold (𝓡∂ 4) ∞ openHandle :=
  Manifold.DomainChart.isManifold exists_chart_openHandle

instance : IsManifold (𝓡∂ 4) 1 openHandle :=
  IsManifold.of_le (n := ∞) (by simp)

open Kirby.UnknotZeroTrace in
/-- The product of the plane and the disc is the open handle. -/
def handleDiffeomorph : (ℂ × Disc) ≃ₘ^∞⟮𝓘(ℝ, ℂ).prod (𝓡∂ 2), 𝓡∂ 4⟯ openHandle where
  toFun p := ⟨(p.1, p.2.val), p.2.norm_val_le⟩
  invFun p := (p.1.1, toDisc p.1.2)
  left_inv p := Prod.ext rfl (Disc.ext (val_toDisc p.2.norm_val_le))
  right_inv p := Subtype.ext (Prod.ext rfl (val_toDisc p.2))
  contMDiff_toFun := fun p =>
    Manifold.DomainChart.contMDiffAt_of_comp_val exists_chart_openHandle _ _ _
      (contMDiffAt_fst.prodMk_space (Disc.contMDiff_val.contMDiffAt.comp p contMDiffAt_snd))
  contMDiff_invFun := by
    have hval := Manifold.DomainChart.contMDiff_val (I := 𝓡∂ 4) exists_chart_openHandle
    refine (contDiff_fst.contMDiff.comp hval).prodMk fun p => ?_
    rw [← contMDiffWithinAt_univ]
    exact (contMDiffWithinAt_toDisc_comp (f := Prod.snd) contDiffAt_snd (fun q hq => hq) p.2).comp
      p (hval p).contMDiffWithinAt fun q _ => q.2

/-! ### Stereographic projection -/

/-- The square of the norm in coordinates. -/
theorem norm_sq_halfSpace (w : EuclideanHalfSpace 3) :
    ‖w.1‖ ^ 2 = w.1 0 ^ 2 + w.1 1 ^ 2 + w.1 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

/-- The point of the disc below a point of the half-space, by stereographic projection of the
half-sphere through the point. -/
def discPoint (w : EuclideanHalfSpace 3) : EuclideanSpace ℝ (Fin 2) :=
  !₂[w.1 1 / (‖w.1‖ + w.1 0), w.1 2 / (‖w.1‖ + w.1 0)]

/-- The square of the norm of the point of the disc below a point of the half-space. -/
theorem norm_discPoint_sq (w : EuclideanHalfSpace 3) :
    ‖discPoint w‖ ^ 2 = (w.1 1 ^ 2 + w.1 2 ^ 2) / (‖w.1‖ + w.1 0) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, add_div]
  simp [discPoint, div_pow]

/-- The point of the disc below a point of the half-space has norm at most `1`. -/
theorem norm_discPoint_le (w : EuclideanHalfSpace 3) : ‖discPoint w‖ ≤ 1 := by
  have hw : 0 ≤ w.1 0 := w.2
  rw [← sq_le_one_iff₀ (norm_nonneg _), norm_discPoint_sq]
  refine div_le_one_of_le₀ ?_ (sq_nonneg _)
  nlinarith [norm_sq_halfSpace w, norm_nonneg w.1]

/-- The point of the disc below a point of a half-sphere is the point of the disc that gives it. -/
theorem discPoint_bowl {r : ℝ} (hr : 0 < r) {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ ≤ 1) :
    discPoint (bowl r v) = v := by
  have h0 : (0 : ℝ) < 1 + ‖v‖ ^ 2 := by positivity
  have h1 : 0 ≤ r * (1 - ‖v‖ ^ 2) / (1 + ‖v‖ ^ 2) := by
    have := (sq_le_one_iff₀ (norm_nonneg v)).2 hv
    exact div_nonneg (mul_nonneg hr.le (by linarith)) h0.le
  have h2 : ‖(bowl r v).1‖ + (bowl r v).1 0 = 2 * r / (1 + ‖v‖ ^ 2) := by
    rw [norm_bowl, abs_of_pos hr]
    show r + |r * (1 - ‖v‖ ^ 2) / (1 + ‖v‖ ^ 2)| = _
    rw [abs_of_nonneg h1]
    field_simp
    ring
  ext i
  fin_cases i
  · show 2 * r * v 0 / (1 + ‖v‖ ^ 2) / (‖(bowl r v).1‖ + (bowl r v).1 0) = v 0
    rw [h2]
    field_simp
  · show 2 * r * v 1 / (1 + ‖v‖ ^ 2) / (‖(bowl r v).1‖ + (bowl r v).1 0) = v 1
    rw [h2]
    field_simp

/-- A point of the half-space other than the origin lies on the half-sphere over the point of the
disc below it. -/
theorem bowl_discPoint {w : EuclideanHalfSpace 3} (hw : w.1 ≠ 0) :
    bowl ‖w.1‖ (discPoint w) = w := by
  have h0 : 0 < ‖w.1‖ := norm_pos_iff.2 hw
  have hw0 : 0 ≤ w.1 0 := w.2
  have h1 : 0 < ‖w.1‖ + w.1 0 := by linarith
  have h2 : ‖discPoint w‖ ^ 2 = (‖w.1‖ - w.1 0) / (‖w.1‖ + w.1 0) := by
    rw [norm_discPoint_sq]
    field_simp
    linarith [norm_sq_halfSpace w]
  have h3 : 1 + ‖discPoint w‖ ^ 2 = 2 * ‖w.1‖ / (‖w.1‖ + w.1 0) := by
    rw [h2]
    field_simp
    ring
  have h4 : 1 - ‖discPoint w‖ ^ 2 = 2 * w.1 0 / (‖w.1‖ + w.1 0) := by
    rw [h2]
    field_simp
    ring
  refine Subtype.ext ?_
  ext i
  fin_cases i
  · show |‖w.1‖ * (1 - ‖discPoint w‖ ^ 2) / (1 + ‖discPoint w‖ ^ 2)| = w.1 0
    rw [h3, h4, abs_of_nonneg (by positivity)]
    field_simp
  · show 2 * ‖w.1‖ * (w.1 1 / (‖w.1‖ + w.1 0)) / (1 + ‖discPoint w‖ ^ 2) = w.1 1
    rw [h3]
    field_simp
  · show 2 * ‖w.1‖ * (w.1 2 / (‖w.1‖ + w.1 0)) / (1 + ‖discPoint w‖ ^ 2) = w.1 2
    rw [h3]
    field_simp

/-- The half-spheres of radius `r ≠ 0` do not contain the origin. -/
theorem bowl_ne_zero {r : ℝ} (hr : r ≠ 0) (v : EuclideanSpace ℝ (Fin 2)) : (bowl r v).1 ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_bowl]
  exact abs_ne_zero.2 hr

/-! ### Polar coordinates -/

/-- The polar coordinates of a point of the open handle: the argument of the first coordinate, and
the point over the second one on the half-sphere whose radius is the norm of the first. -/
def toTube (p : openHandle) : Circle × EuclideanHalfSpace 3 :=
  (Complex.circleArg p.1.1, bowl ‖p.1.1‖ p.1.2)

/-- The point of the open handle with the given polar coordinates. -/
def ofTube (q : Circle × EuclideanHalfSpace 3) : openHandle :=
  ⟨(‖q.2.1‖ * q.1, discPoint q.2), norm_discPoint_le q.2⟩

/-- A point of the open handle off the cocore is given by its polar coordinates. -/
theorem ofTube_toTube {p : openHandle} (hp : p.1.1 ≠ 0) : ofTube (toTube p) = p := by
  refine Subtype.ext (Prod.ext ?_ (discPoint_bowl (norm_pos_iff.2 hp) p.2))
  show ((‖(bowl ‖p.1.1‖ p.1.2).1‖ : ℝ) : ℂ) * Complex.circleArg p.1.1 = p.1.1
  rw [norm_bowl, abs_norm, Complex.norm_mul_circleArg]

/-- The polar coordinates of the point of the open handle with given polar coordinates. -/
theorem toTube_ofTube {q : Circle × EuclideanHalfSpace 3} (hq : q.2.1 ≠ 0) :
    toTube (ofTube q) = q := by
  refine Prod.ext (Complex.circleArg_ofReal_mul_coe (norm_pos_iff.2 hq) q.1) ?_
  have h1 : ‖(ofTube q).1.1‖ = ‖q.2.1‖ := by simp [ofTube, Circle.norm_coe]
  show bowl ‖(ofTube q).1.1‖ (discPoint q.2) = q.2
  rw [h1, bowl_discPoint hq]

/-- The polar coordinates are smooth off the cocore. -/
theorem contMDiffAt_toTube {p : openHandle} (hp : p.1.1 ≠ 0) :
    ContMDiffAt (𝓡∂ 4) ((𝓡 1).prod (𝓡∂ 3)) ∞ toTube p := by
  have hval := Manifold.DomainChart.contMDiff_val exists_chart_openHandle p
  refine ContMDiffAt.prodMk ?_ (isSmoothDomain_halfSpace.lift _ _ _ ?_)
  · exact ContMDiffAt.comp (g := Complex.circleArg) (f := fun q : openHandle => q.1.1) p
      (Complex.contMDiffAt_circleArg hp) (contDiff_fst.contMDiff.contMDiffAt.comp p hval)
  · let G : ℂ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun q =>
      !₂[‖q.1‖ * (1 - ‖q.2‖ ^ 2) / (1 + ‖q.2‖ ^ 2), 2 * ‖q.1‖ * q.2 0 / (1 + ‖q.2‖ ^ 2),
        2 * ‖q.1‖ * q.2 1 / (1 + ‖q.2‖ ^ 2)]
    have h1 : ContDiffAt ℝ ∞ (fun q : ℂ × EuclideanSpace ℝ (Fin 2) => ‖q.1‖) p.1 :=
      contDiffAt_fst.norm ℝ hp
    have h2 : ContDiffAt ℝ ∞ (fun q : ℂ × EuclideanSpace ℝ (Fin 2) => ‖q.2‖ ^ 2) p.1 :=
      contDiffAt_snd.norm_sq ℝ
    have h3 : 1 + ‖p.1.2‖ ^ 2 ≠ 0 := by positivity
    have h4 : ∀ i, ContDiffAt ℝ ∞ (fun q : ℂ × EuclideanSpace ℝ (Fin 2) => q.2 i) p.1 := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp _ contDiffAt_snd
    have hG : ContDiffAt ℝ ∞ G p.1 := by
      rw [contDiffAt_euclidean]
      intro i
      fin_cases i
      · exact (h1.mul (contDiffAt_const.sub h2)).div (contDiffAt_const.add h2) h3
      · exact ((contDiffAt_const.mul h1).mul (h4 0)).div (contDiffAt_const.add h2) h3
      · exact ((contDiffAt_const.mul h1).mul (h4 1)).div (contDiffAt_const.add h2) h3
    refine (hG.contMDiffAt.comp p hval).congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
    have h5 : 0 ≤ ‖q.1.1‖ * (1 - ‖q.1.2‖ ^ 2) / (1 + ‖q.1.2‖ ^ 2) := by
      have := (sq_le_one_iff₀ (norm_nonneg q.1.2)).2 q.2
      exact div_nonneg (mul_nonneg (norm_nonneg _) (by linarith)) (by positivity)
    simp [bowl, G, abs_of_nonneg h5]

/-- The point of the open handle depends smoothly on its polar coordinates. -/
theorem contMDiffAt_ofTube {q : Circle × EuclideanHalfSpace 3} (hq : q.2.1 ≠ 0) :
    ContMDiffAt ((𝓡 1).prod (𝓡∂ 3)) (𝓡∂ 4) ∞ ofTube q := by
  refine Manifold.DomainChart.contMDiffAt_of_comp_val exists_chart_openHandle _ _ _ ?_
  have h0 : 0 < ‖q.2.1‖ := norm_pos_iff.2 hq
  have hw0 : 0 ≤ q.2.1 0 := q.2.2
  have h1 : ‖q.2.1‖ + q.2.1 0 ≠ 0 := by linarith
  let G : ℂ × EuclideanSpace ℝ (Fin 3) → ℂ × EuclideanSpace ℝ (Fin 2) := fun x =>
    (‖x.2‖ * x.1, !₂[x.2 1 / (‖x.2‖ + x.2 0), x.2 2 / (‖x.2‖ + x.2 0)])
  have h2 : ContDiffAt ℝ ∞ (fun x : ℂ × EuclideanSpace ℝ (Fin 3) => ‖x.2‖) (q.1, q.2.1) :=
    contDiffAt_snd.norm ℝ hq
  have h3 : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun x : ℂ × EuclideanSpace ℝ (Fin 3) => x.2 i)
      (q.1, q.2.1) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp _ contDiffAt_snd
  have hG : ContDiffAt ℝ ∞ G (q.1, q.2.1) := by
    refine ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ h2).mul contDiffAt_fst).prodMk ?_
    rw [contDiffAt_euclidean]
    intro i
    fin_cases i
    · exact (h3 1).div (h2.add (h3 0)) h1
    · exact (h3 2).div (h2.add (h3 0)) h1
  have : Fact (finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have h4 : ContMDiffAt ((𝓡 1).prod (𝓡∂ 3)) 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 3)) ∞
      (fun q : Circle × EuclideanHalfSpace 3 => ((q.1 : ℂ), q.2.1)) q :=
    ContMDiffAt.prodMk_space ((contMDiff_coe_sphere (E := ℂ)).contMDiffAt.comp q contMDiffAt_fst)
      ((𝓡∂ 3).contMDiff.contMDiffAt.comp q contMDiffAt_snd)
  exact ContMDiffAt.comp (g := G) (f := fun x : Circle × EuclideanHalfSpace 3 => ((x.1 : ℂ), x.2.1))
    q hG.contMDiffAt h4

/-- Off the cocore the polar coordinates are a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_toTube {p : openHandle} (hp : p.1.1 ≠ 0) :
    IsLocalDiffeomorphAt (𝓡∂ 4) ((𝓡 1).prod (𝓡∂ 3)) ∞ toTube p := by
  exact ⟨{
      toFun := toTube
      invFun := ofTube
      source := {p | p.1.1 ≠ 0}
      target := {q | q.2.1 ≠ 0}
      map_source' := fun p hp => bowl_ne_zero (norm_ne_zero_iff.2 hp) _
      map_target' := fun q hq =>
        mul_ne_zero (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hq)) q.1.coe_ne_zero
      left_inv' := fun p hp => ofTube_toTube hp
      right_inv' := fun q hq => toTube_ofTube hq
      open_source := isOpen_ne_fun continuous_subtype_val.fst continuous_const
      open_target := isOpen_ne_fun (continuous_subtype_val.comp continuous_snd) continuous_const
      contMDiffOn_toFun := fun p hp => (contMDiffAt_toTube hp).contMDiffWithinAt
      contMDiffOn_invFun := fun q hq => (contMDiffAt_ofTube hq).contMDiffWithinAt }, hp,
    fun _ _ => rfl⟩

end FurtherNotions.RelativeHandlebody

end
