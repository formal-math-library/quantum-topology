/-
The marked tube of a foam moves into every slice.
-/
import Canon.InstantonFloer.Webs.Cobordism
import Canon.Lemmas.GaugeAnalysis.WebAtlas.SphereFrames

/-!
# The marked tube of a foam

The marked region of the cobordism of a foam is a tube round the line at infinity.  The foam does
not meet it, and the Hopf links in it scale with its size: it is the product of the line with the
unit ball.

## Main results

* `IsBallPath.exists_chart`, `IsBallPath.mem_foamSharpSet_iff`: the product.
* `IsBallPath.exists_homotopy`: the tube may be moved into the slice at any time.
-/

open Set Metric InstantonWeb.SphereModel
open GaugeAnalysis.WebAtlas (signedPoint_false signedPoint_injective)

noncomputable section

namespace InstantonWeb

variable {K₀ K₁ : Web} {F : Foam K₀ K₁} {r₀ r₁ : ℝ} {ρ : ℝ → ℝ}

/-- **Coordinates at infinity** in which the marked tube has constant size. -/
theorem IsBallPath.exists_chart (hρ : IsBallPath F r₀ r₁ ρ) :
    ∃ φ : OpenPartialHomeomorph (ℝ × Space) CylinderSpace, φ.source = univ ∧
      ∀ q, φ q = (q.1, fromInfinity (ρ q.1 • q.2)) := by
  have h0 (t) : ρ t ≠ 0 := (hρ.2.1 t).ne'
  have h1 : Continuous fun q : ℝ × Space => ρ q.1 • q.2 :=
    (hρ.1.continuous.comp continuous_fst).smul continuous_snd
  have h2 : ContinuousOn (fun p : CylinderSpace => coords (standardSigns false) p.2)
      {p | (p.2 : EuclideanSpace ℝ (Fin 4)) ∈ half (standardSigns false)} :=
    (contDiffOn_coords _).continuousOn.comp
      (continuous_subtype_val.comp continuous_snd).continuousOn fun _ hp => hp
  exact ⟨{
    toFun := fun q => (q.1, signedPoint (standardSigns false) (ρ q.1 • q.2))
    invFun := fun p => (p.1, (ρ p.1)⁻¹ • coords (standardSigns false) p.2)
    source := univ
    target := {p | (p.2 : EuclideanSpace ℝ (Fin 4)) ∈ half (standardSigns false)}
    map_source' := fun _ _ => signedPoint_mem_half _ _
    map_target' := fun _ _ => trivial
    left_inv' := fun q _ => by rw [coords_signedPoint, inv_smul_smul₀ (h0 _)]
    right_inv' := fun p hp => by rw [smul_inv_smul₀ (h0 _), signedPoint_coords _ hp]
    open_source := isOpen_univ
    open_target := (isOpen_half _).preimage (continuous_subtype_val.comp continuous_snd)
    continuousOn_toFun :=
      (continuous_fst.prodMk ((continuous_signedPoint _).comp h1)).continuousOn
    continuousOn_invFun := continuous_fst.continuousOn.prodMk
      (((hρ.1.continuous.comp continuous_fst).inv₀ fun p => h0 p.1).continuousOn.smul h2) }, rfl,
    fun q => congrArg (fun f : Space → ThreeSphere => (q.1, f (ρ q.1 • q.2))) signedPoint_false⟩

/-- **The singular set** in the marked tube is a product. -/
theorem IsBallPath.mem_foamSharpSet_iff (hρ : IsBallPath F r₀ r₁ ρ) {t : ℝ} {y : Space}
    (hy : y ∈ closedBall 0 1) :
    (t, fromInfinity (ρ t • y)) ∈ foamSharpSet F ρ ↔ y ∈ hopfLink 1 := by
  have hr := hρ.2.1 t
  have h1 : ρ t • y ∈ closedBall 0 (ρ t) := by
    simpa [norm_smul, abs_of_pos hr, hr] using hy
  have h2 {s : ℝ} (hs : ρ s = ρ t) {x : Space} (hx : (s, x) ∈ F.carrier) :
      toSphere x ≠ fromInfinity (ρ t • y) := fun e =>
    hρ.2.2.2.2 s x hx ⟨_, hs.symm ▸ h1, e.symm⟩
  refine (or_iff_right ?_).trans ((signedPoint_false ▸ signedPoint_injective _ :
    Function.Injective fromInfinity).mem_set_image.trans ?_)
  · obtain ⟨ε, hε, hF⟩ := F.exists_collar
    rintro ⟨x, hx | ⟨ht, hx⟩ | ⟨ht, hx⟩, e⟩
    · exact h2 rfl hx e
    · exact h2 ((hρ.2.2.1 0 le_rfl).trans (hρ.2.2.1 t ht.le).symm)
        (((hF 0 x).1 le_rfl hε).2 hx) e
    · exact h2 ((hρ.2.2.2.1 1 le_rfl).trans (hρ.2.2.2.1 t ht.le).symm)
        (((hF 1 x).2 (by linarith) le_rfl).2 hx) e
  · have e (a b : ℝ) : (ρ t * a) ^ 2 + (ρ t * b) ^ 2 = (ρ t / 4) ^ 2 ↔
        a ^ 2 + b ^ 2 = (1 / 4) ^ 2 := by
      rw [mul_pow, mul_pow, ← mul_add, div_eq_mul_one_div, mul_pow, mul_right_inj' (by positivity)]
    have e1 : ρ t * y 0 + ρ t / 8 = ρ t * (y 0 + 1 / 8) := by ring
    have e2 : ρ t * y 0 - ρ t / 8 = ρ t * (y 0 - 1 / 8) := by ring
    simp [hopfLink, hr.ne', e1, e2, e]

/-- **The marked tube** of a foam, off the foam and the Hopf links, is a product. -/
theorem IsBallPath.mem_markedTube_sdiff_iff (hρ : IsBallPath F r₀ r₁ ρ) {t : ℝ} {y : Space} :
    (t, fromInfinity (ρ t • y)) ∈ markedTube ρ \ (foamSharpSet F ρ ∪ hopfBand ρ) ↔
      y ∈ ball 0 1 \ (hopfLink 1 ∪ hopfSegment 1) := by
  have hr := hρ.2.1 t
  have inj : Function.Injective fromInfinity := signedPoint_false ▸ signedPoint_injective _
  refine (and_congr_left fun _ => inj.mem_set_image.trans ?_).trans (and_congr_right fun hy =>
    not_congr (or_congr (hρ.mem_foamSharpSet_iff (ball_subset_closedBall hy))
      (inj.mem_set_image.trans ?_)))
  · simp [norm_smul, abs_of_pos hr, hr]
  · have e1 : -(3 * ρ t / 8) ≤ ρ t * y 0 ↔ -(3 / 8) ≤ y 0 := by
      rw [← mul_le_mul_iff_right₀ hr (b := -(3 / 8)), mul_neg, mul_div_left_comm, mul_div_assoc]
    have e2 : ρ t * y 0 ≤ -(ρ t / 8) ↔ y 0 ≤ -(1 / 8) := by
      rw [← mul_le_mul_iff_right₀ hr (c := -(1 / 8)), mul_neg, mul_one_div]
    simp [hopfSegment, hr.ne', e1, e2]

/-- **The marked tube** of a foam may be moved into the slice at any time, off the foam and the
Hopf links. -/
theorem IsBallPath.exists_homotopy (hρ : IsBallPath F r₀ r₁ ρ) (t₀ : ℝ) :
    IsOpen (markedTube ρ \ (foamSharpSet F ρ ∪ hopfBand ρ)) ∧
      ∃ h : ℝ × CylinderSpace → CylinderSpace,
        ContinuousOn h (Icc 0 1 ×ˢ (markedTube ρ \ (foamSharpSet F ρ ∪ hopfBand ρ))) ∧
        MapsTo h (Icc 0 1 ×ˢ (markedTube ρ \ (foamSharpSet F ρ ∪ hopfBand ρ)))
          (markedTube ρ \ (foamSharpSet F ρ ∪ hopfBand ρ)) ∧
        ∀ m ∈ markedTube ρ \ (foamSharpSet F ρ ∪ hopfBand ρ), h (0, m) = m ∧ (h (1, m)).1 = t₀ := by
  obtain ⟨φ, hs, hφ⟩ := hρ.exists_chart
  let B : Set Space := ball 0 1 \ (hopfLink 1 ∪ hopfSegment 1)
  have hT : markedTube ρ \ (foamSharpSet F ρ ∪ hopfBand ρ) = φ '' (univ ×ˢ B) := by
    refine subset_antisymm (fun m hm => ?_) ?_
    · obtain ⟨y, -, hy⟩ := hm.1
      have h1 : φ (m.1, (ρ m.1)⁻¹ • y) = m := by
        rw [hφ, smul_inv_smul₀ (hρ.2.1 _).ne', hy]
      exact ⟨_, ⟨trivial, hρ.mem_markedTube_sdiff_iff.1 (by rwa [← hφ (m.1, _), h1])⟩, h1⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact hφ q ▸ hρ.mem_markedTube_sdiff_iff.2 hq.2
  have hB : IsOpen B := by
    have c (k : Fin 3) : Continuous fun x : Space => x k := PiLp.continuous_apply 2 _ k
    refine isOpen_ball.sdiff ((IsClosed.union ?_ ?_).union ?_)
    · exact (isClosed_eq (c 2) continuous_const).inter (isClosed_eq (by fun_prop) continuous_const)
    · exact (isClosed_eq (c 1) continuous_const).inter (isClosed_eq (by fun_prop) continuous_const)
    · exact (isClosed_eq (c 1) continuous_const).inter ((isClosed_eq (c 2) continuous_const).inter
        ((isClosed_le continuous_const (c 0)).inter (isClosed_le (c 0) continuous_const)))
  have hu (q : ℝ × Space) : q ∈ φ.source := hs ▸ trivial
  rw [hT]
  refine ⟨φ.isOpen_image_of_subset_source (isOpen_univ.prod hB) fun q _ => hu q, fun z =>
    φ ((1 - z.1) * z.2.1 + z.1 * t₀, (φ.symm z.2).2), ?_, ?_, ?_⟩
  · refine φ.continuousOn.comp (ContinuousOn.prodMk (by fun_prop) (continuous_snd.comp_continuousOn
      (φ.symm.continuousOn.comp continuous_snd.continuousOn ?_))) fun _ _ => hu _
    rintro ⟨s, _⟩ ⟨-, q, -, rfl⟩
    exact φ.map_source (hu q)
  · rintro ⟨s, _⟩ ⟨-, q, hq, rfl⟩
    exact ⟨_, ⟨trivial, by rw [φ.left_inv (hu q)]; exact hq.2⟩, rfl⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨by simp [φ.left_inv (hu q), congrArg Prod.fst (hφ q)],
      (congrArg Prod.fst (hφ _)).trans (by simp)⟩

end InstantonWeb
