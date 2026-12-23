/-
Products of turned products: one turn on one strand suffices.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Defs
import Canon.Lemmas.Lasagna.TwoHandle.Unique.Shell.Turned

/-!
# Composites of turned products

A turned product inserted into another one is, after a change of the radius and a homotopy of
the field, the turned product of the sums of the turns.  So the turns which act as the identity on
the cabled homology form a group, and they are all turns as soon as one turn of one sign on any
single strand is one of them.

## Main results

* `Lasagna.TwistModel.cabledValue_twisted_add`: composites.
* `Lasagna.TwistModel.twistInvariant_of_single`: one turn on one strand suffices.
-/

open scoped Manifold ContDiff DirectSum Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna.TwistModel

universe v w

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {A : Theory.{v} R N} {T : Knot.Tube L}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} {n n' : Strand k → ℤ}

/-- The paths of strands at rest. -/
theorem isBraidPath_const :
    IsBraidPath (1 : CablePerm k) (fun (a : Strand k) (_ : ℝ) => a.point) := by
  refine ⟨fun _ => contDiff_const, fun a => ⟨rfl, ?_⟩, fun a _ _ => a.norm_point_lt,
    fun a b _ _ hi he => Strand.point_injective hi he⟩
  obtain ⟨i, j | j⟩ := a <;> rfl

/-- Turning vectors are smooth. -/
theorem contDiff_turnVec (j : ℤ) : ContDiff ℝ ∞ (turnVec j) :=
  contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul contDiff_turnProfile)).mul contDiff_const).cexp

/-- A turned product has the positive bases of the cylinders and the field of its vectors. -/
theorem IsTwisted.surface_eq {E : Diagram (fun _ : Unit => cable T k) (cable T k)}
    (hE : IsTwisted T n E) :
    E.surface.frames = sheetFrames T (fun (a : Strand k) (_ : ℝ) => a.point) ∧
      E.surface.normal = sheetVectors T (fun (a : Strand k) (_ : ℝ) => a.point)
        (fun a r => turnVec (n a) r) (Icc (1 / 2 : ℝ) 1) := by
  obtain ⟨hb, hc, hn⟩ := hE
  obtain ⟨E₀, hb₀, hc₀, hf₀, -⟩ := isBraidPath_const.exists_isBraidDiagram T
  refine ⟨(Surface.frames_eq_of_carrier_eq (hc.trans hc₀.symm) fun x hx => ?_).trans hf₀,
    hn.trans (Set.ext fun x => exists_congr fun a => ?_)⟩
  · rw [hc] at hx
    obtain ⟨a, r, θ, hr, rfl⟩ := mem_strandCylinders_iff.1 hx
    refine ⟨strandSheet T (fun (a : Strand k) (_ : ℝ) => a.point) a ''
        (Icc (1 / 2 : ℝ) 1 ×ˢ univ), ?_, ?_, ⟨(r, θ), ⟨hr, trivial⟩, rfl⟩,
      _, ⟨(1 / 2, 0), ⟨⟨le_rfl, by norm_num⟩, trivial⟩, rfl⟩, ?_⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact hc ▸ strandSheet_mem_strandCylinders a hq.1 q.2
    · exact (((convex_Icc _ _).prod convex_univ).isPreconnected).image _
        (contDiff_strandSheet T a contDiff_const).continuous.continuousOn
    · have e : strandSheet T (fun (a : Strand k) (_ : ℝ) => a.point) a (1 / 2, 0) =
          (1 / 2 : ℝ) • (strandCurve T a 0 : E4) := by
        simp only [strandSheet, strandCurve, tubeFun, mul_zero]
      rw [e]
      exact agreeAt_of_crosses hb hb₀ (E.crosses' ()) (E₀.crosses' ())
        (v := ⟨strandCurve T a 0, (1 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (strandCurve T a) 0 (1 : ℝ)⟩)
        ⟨a, 0, 1, one_pos, rfl⟩
  · constructor
    · rintro ⟨t, r, hr, rfl⟩
      refine ⟨r, a.direction * t, hr, ?_⟩
      rw [turnField, radialField_parallelField]
      have h2 : a.direction * (a.direction * t) = t := by
        rcases a.direction_eq with e | e <;> simp [e]
      simp only [strandSheet, strandSheetField]
      rw [h2]
    · rintro ⟨r, θ, hr, rfl⟩
      exact ⟨a.direction * θ, r, hr, (radialField_parallelField ..).symm⟩

/-- Turned products exist. -/
theorem exists_isTwisted (T : Knot.Tube L) (n : Strand k → ℤ) :
    ∃ E : Diagram (fun _ : Unit => cable T k) (cable T k), IsTwisted T n E := by
  obtain ⟨E, hb, hc, -, hn⟩ := isBraidPath_const.exists_fieldDiagram T
    (V := fun (a : Strand k) r => turnVec (n a) r) (fun a => contDiff_turnVec _)
    (fun a r _ => mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _))
    fun a => ⟨(turnVec_ends _).1 _ (by norm_num), (turnVec_ends _).2⟩
  refine ⟨E, hb, hc, hn.trans (Set.ext fun x => exists_congr fun a => ?_)⟩
  constructor
  · rintro ⟨r, θ, hr, rfl⟩
    exact ⟨a.direction * θ, r, hr, (radialField_parallelField ..).symm⟩
  · rintro ⟨t, r, hr, rfl⟩
    refine ⟨r, a.direction * t, hr, ?_⟩
    rw [turnField, radialField_parallelField]
    have h2 : a.direction * (a.direction * t) = t := by
      rcases a.direction_eq with e | e <;> simp [e]
    simp only [strandSheet, strandSheetField]
    rw [h2]

/-- The turns `n` act as the identity. -/
def ActsTrivially (A : Theory.{v} R N) (T : Knot.Tube L) (n : Strand k → ℤ) : Prop :=
  ∀ E : Diagram (fun _ : Unit => cable T k) (cable T k), IsTwisted T n E →
    ∀ (d : ℤ × ℤ) (v : A.space (cable T k) d),
      cabledValue A E (fun _ => d) (fun _ => v) =
        cableClass A T k (DirectSum.of (fun p => A.space (cable T k) p) d v)

/-- No turns act as the identity. -/
theorem actsTrivially_zero : ActsTrivially A T (0 : Strand k → ℤ) := by
  intro E hE d v
  refine cabledValue_isBraid (b := ⟨1, fun a _ => a.point, isBraidPath_const⟩) ?_ d v
  refine ⟨hE.1, hE.2.1, hE.surface_eq.2.trans ((sheetVectors_congr (fun _ _ _ => rfl)
    fun a r _ => ?_).trans (Set.ext fun x => mem_strandCylinderField_iff.symm))⟩
  simp [turnVec]

/-- **Composites of turned products**: if the turns `n` act as the identity, the turns `n + n'`
act like the turns `n'`. -/
theorem cabledValue_twisted_add (hn : ActsTrivially A T n)
    {E E' : Diagram (fun _ : Unit => cable T k) (cable T k)} (hE : IsTwisted T (n + n') E)
    (hE' : IsTwisted T n' E') (d : ℤ × ℤ) (v : A.space (cable T k) d) :
    cabledValue A E (fun _ => d) (fun _ => v) = cabledValue A E' (fun _ => d) (fun _ => v) := by
  set J : Set ℝ := Icc (1 / 2 : ℝ) 1 with hJ
  set γ : Strand k → ℝ → ℂ := fun (a : Strand k) (_ : ℝ) => a.point with hγ
  obtain ⟨Θ, Θ', κ, κ', hκ, hκ', -, hback, hforth⟩ :=
    exists_isRadialChange (a := 1 / 2) (b := 1 / 4) ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩
  have himg : κ '' J = Icc (1 / 4 : ℝ) 1 :=
    Subset.antisymm hκ.mapsTo.image_subset fun η hη => ⟨κ' η, hκ'.mapsTo hη, hforth η hη⟩
  -- the two turns one after the other
  set U : Strand k → ℝ → ℂ := fun a η => Complex.I * Complex.exp
    ((2 * Real.pi * (n a * turnProfile η + n' a * turnProfile (2 * η)) : ℝ) * Complex.I) with hU
  have hUs : ∀ a, ContDiff ℝ ∞ (U a) := fun a =>
    contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
      ((contDiff_const.mul contDiff_turnProfile).add (contDiff_const.mul
        (contDiff_turnProfile.comp (contDiff_const.mul contDiff_id)))))).mul contDiff_const).cexp
  have hUlo : ∀ a, EqOn (fun r => U a (1 / 2 * r)) (fun r => turnVec (n' a) r) J :=
    fun a r hr => by
      simp only [hU, turnVec, turnProfile_eq_zero (show 1 / 2 * r ≤ (5 / 8 : ℝ) by linarith [hr.2]),
        mul_zero, zero_add, ← mul_assoc, show (2 * (1 / 2) : ℝ) = 1 by norm_num, one_mul]
  have hUhi : ∀ a, EqOn (U a) (fun r => turnVec (n a) r) J := fun a r hr => by
    simp only [hU, turnVec, turnProfile_eq_one (show (7 / 8 : ℝ) ≤ 2 * r by linarith [hr.1]),
      mul_one]
    congr 1
    rw [show ((2 * Real.pi * (n a * turnProfile r + n' a) : ℝ) : ℂ) * Complex.I =
      ((2 * Real.pi * n a * turnProfile r : ℝ) : ℂ) * Complex.I +
        (n' a : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring, Complex.exp_add,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  obtain ⟨E₁, hE₁, hE₁c, hE₁f, hE₁n⟩ := isBraidPath_const.exists_fieldDiagram T
    (V := fun (a : Strand k) r => U a (κ r)) (fun a => (hUs a).comp hκ.contDiff_radius)
    (fun a r _ => mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)) fun a => by
      refine ⟨?_, ?_⟩
      · simp only [hU, hκ.map_radius, turnProfile_eq_zero (show (1 / 4 : ℝ) ≤ 5 / 8 by norm_num),
          turnProfile_eq_zero (show 2 * (1 / 4 : ℝ) ≤ 5 / 8 by norm_num)]
        simp
      · rw [hκ.map_one, hUhi a ⟨by norm_num, le_rfl⟩]
        exact (turnVec_ends _).2
  -- the fields are homotopic
  let V : ℝ → Strand k → ℝ → ℂ := fun s a r => Complex.I * Complex.exp
    ((2 * Real.pi * ((1 - s) * ((n a + n' a) * turnProfile r) +
      s * (n a * turnProfile (κ r) + n' a * turnProfile (2 * κ r))) : ℝ) * Complex.I)
  have hiso : E.IsIsotopicRel E₁ := by
    refine isBraidPath_const.isIsotopicRel_of_vectors hE.1 hE₁ hE.2.1 hE₁c hE.surface_eq.1 hE₁f V
      (fun a => ?_) (fun s _ a r _ => mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _))
      (fun s _ a => ⟨?_, ?_⟩) (hE.surface_eq.2.trans (sheetVectors_congr (fun _ _ _ => rfl)
        fun a r _ => ?_)) (hE₁n.trans (sheetVectors_congr (fun _ _ _ => rfl) fun a r _ => ?_))
    · have hp := contDiff_turnProfile.continuous
      have hk := hκ.contDiff_radius.continuous
      exact (continuous_const.mul ((Complex.continuous_ofReal.comp (continuous_const.mul
        (((continuous_const.sub continuous_fst).mul (continuous_const.mul
          (hp.comp continuous_snd))).add (continuous_fst.mul
            ((continuous_const.mul (hp.comp (hk.comp continuous_snd))).add (continuous_const.mul
              (hp.comp (continuous_const.mul (hk.comp continuous_snd))))))))).mul
                continuous_const).cexp).continuousOn
    · simp only [V, hκ.map_radius, turnProfile_eq_zero (show (1 / 2 : ℝ) ≤ 5 / 8 by norm_num),
        turnProfile_eq_zero (show (1 / 4 : ℝ) ≤ 5 / 8 by norm_num),
        turnProfile_eq_zero (show 2 * (1 / 4 : ℝ) ≤ 5 / 8 by norm_num), mul_zero, add_zero]
    · simp only [V, hκ.map_one, turnProfile_eq_one (show (7 / 8 : ℝ) ≤ 1 by norm_num),
        turnProfile_eq_one (show (7 / 8 : ℝ) ≤ 2 * 1 by norm_num)]
      congr 3
      push_cast
      ring
    · simp only [V, turnVec, Pi.add_apply]
      congr 3
      push_cast
      ring
    · simp only [V, hU]
      congr 3
      push_cast
      ring
  -- after the change of the radius it is one product inside the other
  obtain ⟨E₂, hE₂, -⟩ := (isBallIsotopy_of_supportedFamily hκ.supported).exists_image_diagram 1 E₁
  obtain ⟨En, hEn⟩ := exists_isTwisted T n
  have hact : ActsOnRays (Θ 1) κ J :=
    ⟨(hκ.supported.contDiff 1).differentiable (by simp), hκ.contDiff_radius,
      hκ.deriv_pos (by norm_num) (by norm_num) (by norm_num),
      fun r hr => hκ.eventually_apply_smul (by linarith [hr.1])⟩
  have hγs : ∀ a, ContDiff ℝ ∞ (γ a) := fun _ => contDiff_const
  have hE₂c : E₂.surface.carrier = sheetPoints T γ (Icc (1 / 4) 1) := by
    rw [← hE₂.2.1, hE₁c, ← himg, ← hact.image_sheetPoints]
    exact congrArg _ (Set.ext fun _ => mem_strandCylinders_iff)
  have hE₂f : E₂.surface.frames = sheetBases T γ (Icc (1 / 4) 1) := by
    rw [← hE₂.2.2.1, hE₁f, ← himg, ← hact.image_sheetBases hγs]
    rfl
  have hE₂n : E₂.surface.normal = sheetVectors T γ U (Icc (1 / 4) 1) := by
    rw [← hE₂.2.2.2, hE₁n, ← himg, ← hact.image_sheetVectors]
  have hsplit : Icc (1 / 4 : ℝ) 1 = J ∪ Icc (1 / 4) (1 / 2) := by
    rw [union_comm, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
  have hhalf : (fun η : ℝ => 1 / 2 * η) '' J = Icc (1 / 4) (1 / 2) := by
    rw [hJ, image_mul_left_Icc (by norm_num) (by norm_num)]
    norm_num
  have hs := actsOnRays_smul (show (0 : ℝ) < 1 / 2 by norm_num) J
  have htan : ∀ q : TangentBundle (𝓡 4) E4, q.proj ∈ closedBall (0 : E4) 1 →
      tangentMap (𝓡 4) (𝓡 4) (En.ball ()).toFun q =
        tangentMap (𝓡 4) (𝓡 4) (fun x : E4 => (1 / 2 : ℝ) • x) q := fun q hq => by
    have he : fderiv ℝ (fun x : E4 => (1 / 2 : ℝ) • x) q.proj =
        (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E4 :=
      ((hasFDerivAt_id q.proj).fun_const_smul (1 / 2 : ℝ)).fderiv
    rw [tangentMap_euclidean_apply, tangentMap_euclidean_apply,
      hEn.1.fderiv_eq (mem_closedBall_zero_iff.1 hq), hEn.1 _ hq, he]
  have hunion : Surface.IsUnionAlong (En.ball ()) En.surface E'.surface E₂.surface := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hE₂c, hsplit, sheetPoints_union, hEn.2.1, ← hhalf, ← hs.image_sheetPoints]
      congr 1
      · exact (Set.ext fun _ => mem_strandCylinders_iff).symm
      · rw [image_congr fun p hp => hEn.1 p (E'.carrier_subset' hp), hE'.2.1]
        exact congrArg _ (Set.ext fun _ => mem_strandCylinders_iff).symm
    · rw [hE₂f, hsplit, sheetBases_union, hEn.surface_eq.1, ← hhalf, ← hs.image_sheetBases hγs]
      congr 1
      rw [image_congr (g := Prod.map (tangentMap (𝓡 4) (𝓡 4) fun x : E4 => (1 / 2 : ℝ) • x)
          (tangentMap (𝓡 4) (𝓡 4) fun x : E4 => (1 / 2 : ℝ) • x)) fun q hq => Prod.ext
        (htan q.1 (E'.carrier_subset' (E'.surface.proj_mem_carrier_of_mem_frames hq).1))
        (htan q.2 (E'.carrier_subset' (E'.surface.proj_mem_carrier_of_mem_frames hq).2)),
        hE'.surface_eq.1]
      rfl
    · rw [hE₂n, hsplit, sheetVectors_union, sheetVectors_congr (fun _ _ _ => rfl) hUhi,
        hEn.surface_eq.2, ← hhalf, ← hs.image_sheetVectors,
        sheetVectors_congr (fun _ _ _ => rfl) hUlo]
      congr 1
      rw [image_congr fun q hq => htan q (E'.carrier_subset'
        (E'.surface.proj_mem_carrier_of_mem_normal hq)), hE'.surface_eq.2]
  have hins : ∀ j, ∀ p ∈ closedBall (0 : E4) 1,
      (E₂.ball j).toFun p = (En.ball ()).toFun ((E'.ball j).toFun p) := fun _ p hp => by
    have hn : ‖(1 / 2 : ℝ) • p‖ ≤ 1 / 2 := by
      rw [norm_smul]
      norm_num
      linarith [mem_closedBall_zero_iff.1 hp]
    rw [hEn.1 _ (ball_subset_closedBall (E'.image_subset' _ (mem_image_of_mem _ hp))),
      hE₂.1 () p hp, hE₁ p hp, hκ.apply_of_le _ hn, hE'.1 p hp]
    simp only [smul_smul]
    norm_num
  calc cabledValue A E (fun _ => d) (fun _ => v)
      = cabledValue A E₁ (fun _ => d) (fun _ => v) := (cabledValue_eq_of_isIsotopicRel hiso _ _).symm
    _ = cabledValue A E₂ (fun _ => d) (fun _ => v) :=
        (cabledValue_eq_of_isImageUnder hκ.supported hE₂ _ _).symm
    _ = cabledValue A En (fun _ => E'.surface.degree N fun _ => d)
          (fun _ => A.evaluate E' (fun _ => d) fun _ => v) :=
        cabledValue_of_oneBall E' En E₂ hins hunion _ _
    _ = cabledValue A E' (fun _ => d) (fun _ => v) := by rw [hn En hEn, cabledValue_eq E']

/-- Sums of turns which act as the identity do so. -/
theorem ActsTrivially.add (hn : ActsTrivially A T n) (hn' : ActsTrivially A T n') :
    ActsTrivially A T (n + n') := fun E hE d v => by
  obtain ⟨E', hE'⟩ := exists_isTwisted T n'
  exact (cabledValue_twisted_add hn hE hE' d v).trans (hn' E' hE' d v)

/-- So do their opposites. -/
theorem ActsTrivially.neg (hn : ActsTrivially A T n) : ActsTrivially A T (-n) := fun E hE d v => by
  obtain ⟨E₀, hE₀⟩ := exists_isTwisted T (n + -n)
  refine (cabledValue_twisted_add hn hE₀ hE d v).symm.trans ?_
  rw [add_neg_cancel] at hE₀
  exact actsTrivially_zero E₀ hE₀ d v

/-- **One turn on one strand suffices.** -/
theorem twistInvariant_of_single {e : ℤ} (he : e = 1 ∨ e = -1)
    (h : ∀ (k : (Fin m → ℕ) × (Fin m → ℕ)) (a : Strand k)
      (E : Diagram (fun _ : Unit => cable T k) (cable T k)), IsTwisted T (Pi.single a e) E →
      ∀ (d : ℤ × ℤ) (v : A.space (cable T k) d),
        cabledValue A E (fun _ => d) (fun _ => v) =
          cableClass A T k (DirectSum.of (fun p => A.space (cable T k) p) d v)) :
    TwistInvariant A T := by
  intro k n
  let G : AddSubgroup (Strand k → ℤ) :=
    { carrier := {n | ActsTrivially A T n}
      add_mem' := fun ha hb => ActsTrivially.add ha hb
      zero_mem' := actsTrivially_zero
      neg_mem' := fun ha => ActsTrivially.neg ha }
  suffices n ∈ G from this
  rw [← Finset.univ_sum_single n]
  refine G.sum_mem fun a _ => ?_
  have h1 : Pi.single a (1 : ℤ) ∈ G := by
    rcases he with rfl | rfl
    · exact h k a
    · have := G.neg_mem (x := Pi.single a (-1 : ℤ)) (h k a)
      rwa [← Pi.single_neg, neg_neg] at this
  simpa [← Pi.single_smul] using G.zsmul_mem h1 (n a)

end Lasagna.TwistModel

end
