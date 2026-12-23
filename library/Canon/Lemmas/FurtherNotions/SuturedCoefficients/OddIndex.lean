/-
Lemmas only: a disk with a sign has odd Maslov index.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.DiscHalfTurn
import Canon.Lemmas.HeegaardFloer.MaslovParity
import Canon.Lemmas.FurtherNotions.TriangleIndex.GaugeIndex
import Canon.Lemmas.Sutured.Orientations.FramedTori
import Canon.Lemmas.Sutured.Orientations.TamedPaths

/-!
# Disks with a sign have odd Maslov index

Along a connected torus a frame has one orientation relative to the velocities of the curves.  So
the sign of a common point of the two tori is, up to one sign for all of them, the parity of the
half turns in the angles of the frames there.  The index of the linearised operator of a disk is
counted by these half turns, so it has the parity of the Maslov index of its class, and a disk with
a sign has index one.

## Main results

* `FurtherNotions.SuturedCoefficients.exists_cornerSign_eq`: the sign of a common point from a frame.
* `FurtherNotions.SuturedCoefficients.diskSign_eq_zero_of_even`: in a class of even index no disk has a
  sign.
* `FurtherNotions.SuturedCoefficients.signedCount_eq_zero_of_even`: so the signed count over such
  classes is zero.
-/

open scoped Manifold ContDiff Real Topology
open Set HeegaardFloer HeegaardFloer.ClassMaslov HeegaardFloer.CurveFamily Sutured
open HeegaardFloer.TrivializationFamily (change dom change_comp change_self)
open FloerAnalysis hiding direction
open FloerAnalysis.Orientation FloerTheory.RectangleSigns
open FloerAnalysis.IndexBridge (toComplex toComplex_apply continuous_toComplex
  mfderiv_extChartAt_eq_change)
open FarFloer.Signs (levelSum)

noncomputable section

namespace FurtherNotions.SuturedCoefficients

variable {d : ℕ}

section Frames

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] {T : Set X}
  {f g : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}

/-- The determinant of a frame, read in the chart at a point. -/
theorem exists_det_eq_mul (hf : ExtendsLocallyAlong T f) {x : X} (hx : x ∈ T) :
    ∃ D : X → ℂ, ContinuousWithinAt D T x ∧ ∀ᶠ z in 𝓝[T] x,
      (change d z x z).det ≠ 0 ∧ D z = (change d z x z).det * (f z).det := by
  obtain ⟨O, hO, hxO, hOs, F, hF, hFz⟩ := hf x hx
  refine ⟨fun z => (toComplex (F (extChartAt 𝓘(ℝ, Fin d → ℂ) x z))).det, ?_, ?_⟩
  · have h1 : ContinuousWithinAt (fun z => F (extChartAt 𝓘(ℝ, Fin d → ℂ) x z)) O x :=
      (hF.continuousOn.comp ((continuousOn_extChartAt x).mono hOs) (mapsTo_image _ _)) x hxO
    have h2 := ContinuousLinearMap.continuous_det.comp (continuous_toComplex (d := d))
    exact h2.continuousAt.comp_continuousWithinAt
      (h1.continuousAt (hO.mem_nhds hxO)).continuousWithinAt
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hxO)]
      with z hzT hzO
    have hz : z ∈ dom d x := by
      have := hOs hzO
      rwa [extChartAt_source] at this
    have hmul : ∀ A B : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ), (A.comp B).det = A.det * B.det :=
      fun A B => LinearMap.det_comp _ _
    have h1 : (change d x z z).det * (change d z x z).det = 1 := by
      rw [← hmul, change_comp (mem_chart_source _ _) hz (mem_chart_source _ _),
        change_self (mem_chart_source _ _)]
      exact LinearMap.det_id
    refine ⟨right_ne_zero_of_mul_eq_one h1, ?_⟩
    rw [← hmul]
    refine congrArg ContinuousLinearMap.det (ContinuousLinearMap.ext fun w => ?_)
    have h2 : F (extChartAt 𝓘(ℝ, Fin d → ℂ) x z) =
        ((change d z x z).comp (f z)).restrictScalars ℝ := by
      rw [← hFz z ⟨hzT, hzO⟩, chartDeriv, mfderiv_extChartAt_eq_change hz]
      rfl
    rw [h2, toComplex_apply fun w => ?_]
    · rfl
    · exact map_smul ((change d z x z).comp (f z)) Complex.I w

/-- **One orientation along a connected set**: two frames along it with a real ratio of determinants
differ by one sign. -/
theorem exists_direction_eq (hT : IsPreconnected T) (hf : ExtendsLocallyAlong T f)
    (hg : ExtendsLocallyAlong T g) (hf0 : ∀ x ∈ T, (f x).det ≠ 0) (hg0 : ∀ x ∈ T, (g x).det ≠ 0)
    (hr : ∀ x ∈ T, ∃ r : ℝ, (f x).det = r * (g x).det) :
    ∃ ε : ℤˣ, ∀ x ∈ T, direction (f x).det = ((ε : ℤ) : ℂ) * direction (g x).det := by
  choose! r hr using hr
  have hr0 : ∀ x ∈ T, r x ≠ 0 := fun x hx h => hf0 x hx (by rw [hr x hx, h]; simp)
  have hrc : ContinuousOn r T := fun x hx => by
    obtain ⟨D, hD, hDz⟩ := exists_det_eq_mul hf hx
    obtain ⟨E, hE, hEz⟩ := exists_det_eq_mul hg hx
    have hx' := hEz.self_of_nhdsWithin hx
    have h := Complex.continuous_re.continuousAt.comp_continuousWithinAt
      (hD.div hE (hx'.2 ▸ mul_ne_zero hx'.1 (hg0 x hx)))
    refine h.congr_of_eventuallyEq_of_mem ?_ hx
    filter_upwards [hDz, hEz, self_mem_nhdsWithin] with z h1 h2 hz
    have h3 : D z / E z = r z := by
      rw [h1.2, h2.2, hr z hz]
      have := h2.1
      have := hg0 z hz
      field_simp
    simp only [Function.comp_apply, Pi.div_apply, h3, Complex.ofReal_re]
  have hdir : ∀ x ∈ T, ∀ ε : ℤˣ, 0 < ((ε : ℤ) : ℝ) * r x →
      direction (f x).det = ((ε : ℤ) : ℂ) * direction (g x).det := fun x hx ε hε => by
    rw [hr x hx, direction_mul]
    congr 1
    rcases Int.units_eq_one_or ε with rfl | rfl
    · have : 0 < r x := by simpa using hε
      simp [direction, abs_of_pos this, this.ne']
    · have : r x < 0 := by simpa using hε
      have h0 : (r x : ℂ) ≠ 0 := by exact_mod_cast this.ne
      simp [direction, abs_of_neg this, h0]
  rcases T.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨1, fun _ h => h.elim⟩
  rcases (hr0 x₀ hx₀).lt_or_gt with h | h
  · refine ⟨-1, fun x hx => hdir x hx _ ?_⟩
    by_contra h'
    have h' : 0 < r x := (hr0 x hx).symm.lt_of_le (by simpa using h')
    obtain ⟨z, hz, hz0⟩ := hT.intermediate_value hx₀ hx hrc ⟨h.le, h'.le⟩
    exact hr0 z hz hz0
  · refine ⟨1, fun x hx => hdir x hx _ ?_⟩
    by_contra h'
    have h' : r x < 0 := (hr0 x hx).lt_of_le (by simpa using h')
    obtain ⟨z, hz, hz0⟩ := hT.intermediate_value hx hx₀ hrc ⟨h'.le, h.le⟩
    exact hr0 z hz hz0

end Frames

section Torus

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {a b c : Fin d → Circle → S}

/-- Two numbers off zero with one turn have a real ratio. -/
theorem exists_eq_ofReal_mul {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (h : turn z = turn w) :
    ∃ r : ℝ, z = r * w := by
  have hz' : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
  have hw' : (‖w‖ : ℂ) ≠ 0 := by simpa using hw
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
  · refine ⟨‖z‖ / ‖w‖, ?_⟩
    rw [div_eq_iff hz'] at h
    refine h.trans ?_
    push_cast
    field_simp
  · refine ⟨-(‖z‖ / ‖w‖), ?_⟩
    rw [div_eq_iff hz'] at h
    refine h.trans ?_
    push_cast
    field_simp

/-- The determinant of the velocities is that of the frame they make. -/
theorem frameDet_id (σ : Fin d → Circle) :
    frameDet SymmetricProductSpace.mk c σ (ContinuousLinearMap.id ℂ _) =
      (torusFrame c σ 1).det := by
  rw [frameDet_eq, torusFrame, show (ContinuousLinearMap.id ℂ (Fin d → ℂ)).det = 1 from
    LinearMap.det_id, one_mul]
  refine (Eq.trans (LinearMap.det_comp _ _) (congrArg (_ * ·) ?_)).symm
  rw [LinearMap.coe_toContinuousLinearMap, LinearMap.det_toLin']
  simp

/-- **A frame of a torus has one orientation** relative to the velocities of the curves. -/
theorem exists_direction_frameDet (hc : IsCurveFamily c)
    (hcs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ))
    {f : SymmetricProductSpace S d → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
    (hf : ExtendsLocallyAlong (torus (range ∘ c)) f)
    (hb : ∀ x ∈ torus (range ∘ c), Function.Bijective (f x))
    (hi : ∀ x ∈ torus (range ∘ c), f x '' realVectors d = tangentVectors (torus (range ∘ c)) x) :
    ∃ ε : ℤˣ, ∀ σ, direction (frameDet SymmetricProductSpace.mk c σ (ContinuousLinearMap.id ℂ _)) =
      ((ε : ℤ) : ℂ) * direction (f (SymmetricProductSpace.mk fun k => c k (σ k))).det := by
  have : IsManifold 𝓘(ℂ, Fin d → ℂ) 1 (SymmetricProductSpace S d) :=
    IsManifold.of_le (n := ω) le_top
  have hdet : ∀ {A : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}, Function.Bijective A → A.det ≠ 0 :=
    fun {A} h => (LinearEquiv.ofBijective A.toLinearMap h).isUnit_det'.ne_zero
  have hT : IsPreconnected (torus (range ∘ c)) := by
    convert isPreconnected_range (continuous_torusPoint hc)
    ext x
    refine ⟨fun hx => ?_, ?_⟩
    · obtain ⟨σ, rfl⟩ := exists_param_of_mem_torus hx
      choose φ hφ using fun k => Circle.exp_surjective (σ k)
      exact ⟨φ, congrArg _ (funext fun k => congrArg _ (hφ k))⟩
    · rintro ⟨φ, rfl⟩
      exact ⟨_, fun k => ⟨_, rfl⟩, rfl⟩
  have hV : ∀ σ, Function.Bijective (torusFrame c σ 1) := fun σ =>
    bijective_torusFrame hc σ (by simp)
  obtain ⟨ε, hε⟩ := exists_direction_eq hT
    (extendsLocallyAlong_torusFrame hc hcs (M := fun _ => 1) fun _ _ => contDiff_const) hf
    (fun x _ => hdet (hV _)) (fun x hx => hdet (hb x hx)) fun x hx => by
      obtain ⟨σ, rfl⟩ := exists_param_of_mem_torus hx
      rw [torusParam_apply hc, ← frameDet_id]
      refine exists_eq_ofReal_mul (by rw [frameDet_id]; exact hdet (hV _)) (hdet (hb _ hx)) ?_
      rw [TriangleIndex.turn_frameDet_eq_det hc hcs σ _ (hb _ hx) (hi _ hx),
        show (ContinuousLinearMap.id ℂ (Fin d → ℂ)).det = 1 from LinearMap.det_id, one_mul]
  refine ⟨ε, fun σ => ?_⟩
  have h := hε (SymmetricProductSpace.mk fun k => c k (σ k)) ⟨_, fun k => ⟨_, rfl⟩, rfl⟩
  rwa [torusParam_apply hc, ← frameDet_id] at h

/-- **The sign of a common point of the tori** is, up to one sign for all of them, the parity of the
half turns in the angles of frames along the tori. -/
theorem exists_cornerSign_eq (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ))
    {F : FramedTori (d := d) (torus (range ∘ a)) (torus (range ∘ b))} (hF : F.ExtendsLocally) :
    ∃ ε : ℤˣ, ∀ (σ τ : Fin d → Circle) (ρ : Equiv.Perm (Fin d)),
      (fun j => b j (τ j)) = (fun j => a j (σ j)) ∘ ρ → cornerSign a b σ τ ρ =
        ε * (levelSum F (SymmetricProductSpace.mk fun k => a k (σ k))).negOnePow := by
  obtain ⟨εa, hεa⟩ := exists_direction_frameDet ha has hF.1 F.bijective_α F.image_α
  obtain ⟨εb, hεb⟩ := exists_direction_frameDet hb hbs hF.2 F.bijective_β F.image_β
  refine ⟨εa * εb * (d : ℤ).negOnePow, fun σ τ ρ hρ => ?_⟩
  set x : SymmetricProductSpace S d := SymmetricProductSpace.mk fun k => a k (σ k) with hx
  have hxb : (SymmetricProductSpace.mk fun k => b k (τ k)) = x :=
    ((SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨ρ, hρ⟩).symm
  have hxI : x ∈ torus (range ∘ a) ∩ torus (range ∘ b) :=
    ⟨⟨_, fun k => ⟨_, rfl⟩, rfl⟩, ⟨_, fun k => ⟨_, rfl⟩, hxb⟩⟩
  have : IsManifold 𝓘(ℂ, Fin d → ℂ) 1 (SymmetricProductSpace S d) :=
    IsManifold.of_le (n := ω) le_top
  set Θ := cornerAngle a b σ τ ρ
  set D := direction (F.frameβ x).det
  have hD : D ≠ 0 := by
    have h : (F.frameβ x).det ≠ 0 :=
      (LinearEquiv.ofBijective _ (F.bijective_β x hxI.2)).isUnit_det'.ne_zero
    exact div_ne_zero h (by simpa using h)
  have hsum := TriangleIndex.sum_angle_add_cornerAngle ha hb hab has hbs F hxI (Θ := Θ)
    (isCornerAngle_cornerAngle ha hb hρ)
  -- the rotation of the frames
  have hrot : direction (F.frameα x).det =
      D * Complex.exp ((∑ k, F.angle x k : ℝ) * Complex.I) := by
    have h := TriangleIndex.det_toComplex_mul_endRotation (F.frameβ x) (F.angle x) 1
    rw [one_mul] at h
    have h' : toComplex ((F.frameβ x).restrictScalars ℝ * TR.endRotation (F.angle x) 1) =
        F.frameα x := ContinuousLinearMap.ext fun w => by
      rw [toComplex_apply fun w => ?_]
      · exact (F.rotation x hxI w).symm
      · exact (F.rotation x hxI _).symm.trans ((map_smul _ _ _).trans
          (congrArg _ (F.rotation x hxI w)))
    rw [← h', h, direction_mul]
    congr 1
    rw [direction, Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, div_one]
  have key := direction_frameDet (SymmetricProductSpace.contMDiff_mk.mdifferentiable one_ne_zero)
    SymmetricProductSpace.mk_eq_mk_iff ha hb hρ (ContinuousLinearMap.id ℂ _)
  rw [hεa, hεb, hxb, hrot] at key
  have hexp : Complex.exp ((Θ : ℝ) * Complex.I) *
      Complex.exp ((∑ k, F.angle x k : ℝ) * Complex.I) =
        (((levelSum F x + d).negOnePow : ℤ) : ℂ) := by
    change _ = π * ((levelSum F x : ℤ) + (d : ℝ)) at hsum
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, add_comm Θ, hsum,
      show ((π * ((levelSum F x : ℤ) + d) : ℝ) : ℂ) * Complex.I =
        ((levelSum F x + d : ℤ) : ℂ) * ((π : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_int_mul, Complex.exp_pi_mul_I, Int.cast_negOnePow ℂ]
  have h : ((εb : ℤ) : ℂ) = ((cornerSign a b σ τ ρ : ℤ) : ℂ) * ((εa : ℤ) : ℂ) *
      (((levelSum F x + d).negOnePow : ℤ) : ℂ) := by
    refine mul_right_cancel₀ hD (key.trans ?_)
    rw [← hexp]
    ring
  have h' : εb = cornerSign a b σ τ ρ * εa * (levelSum F x + d).negOnePow :=
    Units.ext (by exact_mod_cast h)
  have hunits : ∀ t u v w : ℤˣ, u = t * (u * t * (v * w)) * w * v := by decide
  rw [h', Int.negOnePow_add]
  exact hunits _ _ _ _

end Torus

section Disks

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface] [NeZero D.size]
  {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)} {x y : D.Generator}

/-- **A disk in a class of even index has no sign.** -/
theorem diskSign_eq_zero_of_even (J : T.Path) (or : T.Orientations)
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y}
    {μ : ℤ} (hμ : HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
      φ μ) (he : Even μ) (O : Set C(Metric.closedBall (0 : ℂ) 1, D.SymProduct)) :
    or.diskSign J.1 φ O = 0 := by
  have h : ∀ ε, ¬or.HasDiskSign J.1 φ O ε := by
    rintro ε ⟨hJ, -, -, -, r, b, hr, -, -, hm, hn, hb, -⟩
    obtain ⟨F, hF⟩ := D.exists_framedTori
    obtain ⟨k, G, hG, -⟩ := exists_gauge hF hr.1
    have hi := gauge_shift_index hF (SurfaceFloerData.isTamedPath hJ) hr.1 hG hb
    obtain ⟨δ, hδ⟩ := exists_cornerSign_eq D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
      (fun k => (D.lower_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
      (fun k => (D.upper_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp) hF
    have hpar : ∀ z : D.Generator, ∃ (σ τ : Fin D.size → Circle) (ρ : Equiv.Perm (Fin D.size)),
        (SymmetricProductSpace.mk fun j => D.lower j (σ j)) = z.1 ∧
          (fun j => D.upper j (τ j)) = (fun j => D.lower j (σ j)) ∘ ρ := fun z => by
      obtain ⟨σ, hσ⟩ := exists_param_of_mem_torus z.2.1
      obtain ⟨τ, hτ⟩ := exists_param_of_mem_torus z.2.2
      obtain ⟨ρ, hρ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (hσ.trans hτ.symm)
      exact ⟨σ, τ, ρ, hσ, hρ⟩
    obtain ⟨σx, τx, ρx, hx, hρx⟩ := hpar x
    obtain ⟨σy, τy, ρy, hy, hρy⟩ := hpar y
    have hμ' := MaslovParity.negOnePow_eq_of_isMaslovIndex D.isCurveFamily_lower
      D.isCurveFamily_upper D.crosses hμ hx hρx hy hρy
    rw [hδ _ _ _ hρx, hδ _ _ _ hρy, hx, hy, Int.negOnePow_even _ he] at hμ'
    have hy' : levelSum F y.1 = levelSum F x.1 + (1 - 2 * k) := by omega
    have hunits : ∀ u v : ℤˣ, u * v * (u * (v * -1)) ≠ 1 := by decide
    rw [hy', Int.negOnePow_add, Int.negOnePow_odd (1 - 2 * k) ⟨-k, by ring⟩] at hμ'
    exact hunits _ _ hμ'.symm
  simp [CoherentOrientation.diskSign, h]

/-- **No signed disks in classes of even index.** -/
theorem signedCount_eq_zero_of_even (J : T.Path) (or : T.Orientations)
    {P : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y →
      Prop}
    (hP : ∀ φ, P φ → ∃ μ : ℤ, Even μ ∧ HasClassMaslovIndex SymmetricProductSpace.mk
      (range ∘ D.lower) (range ∘ D.upper) φ μ) : or.signedCount J.1 x y P = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun φ => ?_
  split_ifs with h
  · obtain ⟨μ, he, hμ⟩ := hP φ h
    exact finsum_mem_eq_zero_of_forall_eq_zero fun O _ => diskSign_eq_zero_of_even J or hμ he O
  · rfl

end Disks

end FurtherNotions.SuturedCoefficients
