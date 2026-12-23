/-
Lemmas only: tubes about lifted closed strands in the cover of the solid torus.
-/
import Canon.Lemmas.CassonGordon.BranchedCover.DefiningFunction
import Canon.Lemmas.FloerLinks.GrigsbyNi.ClosedStrands
import Canon.Lemmas.FloerLinks.GrigsbyNi.Pair.Proofs.TorusCover
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Manifold3.SlamDunk.Squash
import Canon.Lemmas.Manifold3.SolidTorusOrientation

/-!
# Tubes about lifted closed strands

The strands of a strand family at time `0`, one for each cycle and run with period `2π`, are lifts
of a link in the complement of a great circle.  Positively oriented tubes of this link inside a
thinner solid torus lift to tubes about them in `ℂ × ℝ`, which the angle carries to themselves
raised by the period of the cycle.

## Main definitions

* `FloerLinks.GrigsbyNi.closedLift`, `FloerLinks.GrigsbyNi.IsLiftedTube`

## Main results

* `FloerLinks.GrigsbyNi.frameDet_comp`
* `FloerLinks.GrigsbyNi.exists_isLiftedTube`
-/

noncomputable section

open Set Metric Function Filter Topology Canon Knot Braid.ClosedBraid
open scoped Manifold ContDiff Real

namespace FloerLinks.GrigsbyNi

/-- The frame determinant of a composite is multiplied by the determinant of the inner map. -/
theorem frameDet_comp {f : ℝ × ℂ → EuclideanSpace ℝ (Fin 4)} {g : ℝ × ℂ → ℝ × ℂ} {x : ℝ × ℂ}
    (hf : DifferentiableAt ℝ f (g x)) (hg : DifferentiableAt ℝ g x) :
    Tube.frameDet (f ∘ g) x = (fderiv ℝ g x).det * Tube.frameDet f (g x) := by
  set A := fderiv ℝ g x
  set D := fderiv ℝ f (g x)
  let v : Fin 3 → ℝ × ℂ := ![(1, 0), (0, 1), (0, Complex.I)]
  have hlin : ∀ u : ℝ × ℂ, u = u.1 • v 0 + u.2.re • v 1 + u.2.im • v 2 := fun u => by
    refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp [v]
  have hD : ∀ (u : ℝ × ℂ) (b : Fin 4),
      D u b = u.1 * D (v 0) b + u.2.re * D (v 1) b + u.2.im * D (v 2) b := fun u b => by
    conv_lhs => rw [hlin u]
    simp [map_add, map_smul]
  have hcomp : ∀ u, fderiv ℝ (f ∘ g) x u = D (A u) := fun u => by
    rw [fderiv_comp x hf hg]
    rfl
  have hA : A.det = Matrix.det (Matrix.of fun i j : Fin 3 =>
      Manifold3.realComplexBasis.repr (A (Manifold3.realComplexBasis j)) i) :=
    Manifold3.det_eq_det_matrix _
  rw [hA, Matrix.det_fin_three]
  unfold Tube.frameDet
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.submatrix_apply,
    Matrix.of_apply, hcomp, comp_apply, Manifold3.realComplexBasis_zero,
    Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two,
    Manifold3.realComplexBasis_repr_zero, Manifold3.realComplexBasis_repr_one,
    Manifold3.realComplexBasis_repr_two]
  simp [Fin.succAbove, hD (A (1, 0)), hD (A (0, 1)), hD (A (0, Complex.I)), v]
  ring

variable {n : ℕ} (E : StrandFamily n)

/-- The strand through a slot at time `0`, lifted and run with period `2π` through the period of
its cycle. -/
def closedLift (i : Fin n) (θ : ℝ) : ℂ × ℝ :=
  E.curve 0 i ((Function.minimalPeriod E.next i : ℝ) / (2 * π) * θ)

/-- A whole angle raises a lifted closed strand by the period. -/
theorem closedLift_add_two_pi (i : Fin n) (θ : ℝ) :
    closedLift E i (θ + 2 * π) =
      ((closedLift E i θ).1, (closedLift E i θ).2 + Function.minimalPeriod E.next i) := by
  have h : (Function.minimalPeriod E.next i : ℝ) / (2 * π) * (θ + 2 * π) =
      (Function.minimalPeriod E.next i : ℝ) / (2 * π) * θ +
        ((Function.minimalPeriod E.next i : ℤ) : ℝ) := by
    field_simp
    push_cast
    ring
  rw [closedLift, h, E.curve_add_int, zpow_natCast, pow_minimalPeriod_apply]
  norm_num [closedLift]

/-- A lifted closed strand is smooth. -/
theorem contDiff_closedLift (i : Fin n) : ContDiff ℝ ∞ (closedLift E i) :=
  (E.contDiff_curve 0 i).comp (contDiff_const.mul contDiff_id)

/-- A lifted closed strand is immersed. -/
theorem deriv_closedLift_ne_zero (i : Fin n) (θ : ℝ) : deriv (closedLift E i) θ ≠ 0 := by
  have h0 : (Function.minimalPeriod E.next i : ℝ) / (2 * π) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.2 (minimalPeriod_pos E.next i).ne') Real.two_pi_pos.ne'
  unfold closedLift
  rw [deriv_comp_mul_left ((Function.minimalPeriod E.next i : ℝ) / (2 * π)) (E.curve 0 i)]
  exact smul_ne_zero h0 (E.deriv_ne_zero _ _ _)

/-- Lifted closed strands meet over the solid torus only trivially. -/
theorem closedLift_eq_imp {j l : Fin (numCycles E.next)} {θ θ' : ℝ} {k : ℤ}
    (h : closedLift E (cycleMin E.next l) θ' =
      ((closedLift E (cycleMin E.next j) θ).1, (closedLift E (cycleMin E.next j) θ).2 + k)) :
    j = l ∧ ∃ i : ℤ, θ - θ' = i * (2 * π) := by
  refine closedStrand_eq_imp E (existsUnique_sameCycle_cycleMin E.next)
    (a := j) (b := l) ?_
  show closureMap (closedLift E (cycleMin E.next j) θ) =
    closureMap (closedLift E (cycleMin E.next l) θ')
  rw [h, closureMap_add_int]

/-- The lifted closed strands stay in a thinner solid torus. -/
theorem exists_norm_closedLift_lt :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ (j : Fin (numCycles E.next)) θ, ‖(closedLift E (cycleMin E.next j) θ).1‖ < ρ := by
  have hcont : ∀ i, Continuous fun θ => ‖(closedLift E i θ).1‖ := fun i =>
    (contDiff_closedLift E i).continuous.fst.norm
  choose x hx hmax using fun i : Fin n => (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_isMaxOn
    (nonempty_Icc.2 Real.two_pi_pos.le) (hcont i).continuousOn
  obtain ⟨M, hM1, hM⟩ : ∃ M < (1 : ℝ), ∀ i, ‖(closedLift E i (x i)).1‖ ≤ M := by
    rcases isEmpty_or_nonempty (Fin n) with h | h
    · exact ⟨0, one_pos, fun i => isEmptyElim i⟩
    · obtain ⟨i, -, hi⟩ := Finset.univ.exists_max_image (fun i => ‖(closedLift E i (x i)).1‖)
        Finset.univ_nonempty
      exact ⟨_, E.mem_disc _ _ _, fun j => hi j (Finset.mem_univ j)⟩
  refine ⟨(max M 0 + 1) / 2, by positivity, by
    linarith [max_lt hM1 zero_lt_one], fun j θ => ?_⟩
  set i := cycleMin E.next j
  have hper : Periodic (fun θ => ‖(closedLift E i θ).1‖) (2 * π) := fun θ => by
    simp [closedLift_add_two_pi]
  obtain ⟨y, hy, he⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos θ
  have h1 := (hmax i (Ico_subset_Icc_self hy)).trans (hM i)
  have h2 : ‖(closedLift E i θ).1‖ ≤ max M 0 := by
    rw [he]
    exact h1.trans (le_max_left _ _)
  linarith [max_lt hM1 zero_lt_one]

/-- Positive tubes about the lifted closed strands, one for each cycle, inside radius `ρ` and
embedded over the solid torus. -/
structure IsLiftedTube (ρ : ℝ) (τ : Fin (numCycles E.next) → ℝ × ℂ → ℂ × ℝ) : Prop where
  /-- The tubes are smooth. -/
  contDiff : ∀ j, ContDiff ℝ ∞ (τ j)
  /-- A whole angle raises a tube by the period of its cycle. -/
  add_two_pi : ∀ j θ w, τ j (θ + 2 * π, w) =
    ((τ j (θ, w)).1, (τ j (θ, w)).2 + Function.minimalPeriod E.next (cycleMin E.next j))
  /-- The cores are the lifted closed strands. -/
  core : ∀ j θ, τ j (θ, 0) = closedLift E (cycleMin E.next j) θ
  /-- The tubes lie inside radius `ρ`. -/
  norm_lt : ∀ j p, ‖(τ j p).1‖ < ρ
  /-- The tubes are embedded over the solid torus. -/
  injective : ∀ j l p q, ∀ k : ℤ, τ l q = ((τ j p).1, (τ j p).2 + k) →
    j = l ∧ p.2 = q.2 ∧ ∃ i : ℤ, p.1 - q.1 = i * (2 * π)
  /-- The tubes are positive. -/
  det_pos : ∀ j p, 0 < (fderiv ℝ (fun q => angleCoords (τ j q)) p).det

/-- A point off the axis is under the point with its two coordinates. -/
theorem torusProj_eq_of_coords {x : SphereThree} (hx : x ∈ offAxis) {t : ℝ}
    (ht : (Circle.exp (2 * π * t) : ℂ) = SphereTube.zCoord (x : EuclideanSpace ℝ (Fin 4)) /
      (‖SphereTube.zCoord (x : EuclideanSpace ℝ (Fin 4))‖ : ℂ)) :
    torusProj 0 (SphereTube.wCoord (x : EuclideanSpace ℝ (Fin 4)) /
      (‖SphereTube.zCoord (x : EuclideanSpace ℝ (Fin 4))‖ : ℂ), t) = x := by
  obtain ⟨q, rfl⟩ := (range_torusProj 0).ge hx
  have hx' : (torusProj 0 q : EuclideanSpace ℝ (Fin 4)) = SphereTube.tubeFun 0 (angleCoords q) :=
    SphereTube.coe_tubeMap 0 _
  rw [hx', SphereTube.zCoord_tubeFun] at ht
  rw [hx', SphereTube.wCoord_tubeFun, SphereTube.norm_zCoord_tubeFun]
  have hρ : (((SphereTube.rho (angleCoords q))⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (inv_pos.2 (SphereTube.rho_pos _)).ne'
  have hw : SphereTube.twist 0 (angleCoords q) = q.1 := by simp [SphereTube.twist]
  have hnorm : ‖(((SphereTube.rho (angleCoords q))⁻¹ : ℝ) : ℂ) *
      Complex.exp ((angleCoords q).1 * Complex.I)‖ = (SphereTube.rho (angleCoords q))⁻¹ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (inv_pos.2 (SphereTube.rho_pos _)).le]
  rw [hnorm, mul_div_cancel_left₀ _ hρ, ← Circle.coe_exp] at ht
  rw [mul_div_cancel_left₀ _ hρ, hw]
  obtain ⟨i, hi⟩ := Circle.exp_eq_exp.1 (Subtype.ext ht)
  have hq : (angleCoords q).1 = 2 * π * q.2 := rfl
  have ht' : t = q.2 + i := mul_left_cancel₀ Real.two_pi_pos.ne' (by rw [hi, hq]; ring)
  rw [ht', torusProj_add_int]

/-- Two continuous lifts of one map differ by a constant raise. -/
theorem exists_int_of_torusProj_eq {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    {g h : Y → ℂ × ℝ} (hg : Continuous g) (hh : Continuous h)
    (he : ∀ y, torusProj 0 (g y) = torusProj 0 (h y)) (y₀ : Y) :
    ∃ k : ℤ, ∀ y, h y = ((g y).1, (g y).2 + k) := by
  have hy : ∀ y, ∃ k : ℤ, h y = ((g y).1, (g y).2 + k) := fun y => (torusProj_eq_iff 0).1 (he y)
  choose k hk using hy
  have hc : Continuous k := Int.isUniformEmbedding_coe_real.isEmbedding.continuous_iff.2 <| by
    have e : ((↑) : ℤ → ℝ) ∘ k = fun y => (h y).2 - (g y).2 := funext fun y => by simp [hk y]
    rw [e]
    exact hh.snd.sub hg.snd
  exact ⟨k y₀, fun y => by rw [hk y, PreconnectedSpace.constant inferInstance hc (x := y) (y := y₀)]⟩

/-- **Tubes about the lifted closed strands exist.** -/
theorem exists_isLiftedTube :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∃ τ, IsLiftedTube E ρ τ := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_norm_closedLift_lt E
  set f := cycleMin E.next
  let L : Link (𝓡 3) SphereThree (numCycles E.next) :=
    { toFun := fun j θ => torusProj 0 (closedLift E (f j) θ)
      contMDiff' := fun j =>
        (contMDiff_torusProj 0).comp (contDiff_closedLift E (f j)).contMDiff
      periodic' := fun j θ => by
        show torusProj 0 (closedLift E (f j) (θ + 2 * π)) = _
        rw [closedLift_add_two_pi]
        exact torusProj_add_int 0 _ (Function.minimalPeriod E.next (f j))
      mfderiv_ne_zero' := fun j θ h0 => by
        have hd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ × ℝ) (closedLift E (f j)) θ :=
          ((contDiff_closedLift E (f j)).differentiable (by simp) θ).mdifferentiableAt
        have hc := mfderiv_comp θ ((contMDiff_torusProj 0).mdifferentiableAt (by simp)) hd
        refine Link.mfderiv_ne_zero_of_deriv_ne_zero (deriv_closedLift_ne_zero E (f j) θ)
          (ContinuousLinearMap.ext fun v => (bijective_mfderiv_torusProj 0 _).1 ?_)
        exact ((DFunLike.congr_fun hc v).symm.trans (DFunLike.congr_fun h0 v)).trans
          (ContinuousLinearMap.map_zero _).symm
      injective' := fun j l θ θ' h => by
        obtain ⟨k, hk⟩ := (torusProj_eq_iff 0).1 h
        exact closedLift_eq_imp E hk }
  have hLx : ∀ j θ, L j θ = torusProj 0 (closedLift E (f j) θ) := fun _ _ => rfl
  set U : Set SphereThree := torusProj 0 '' {p | ‖p.1‖ < ρ}
  have hU : IsOpen U := (isLocalDiffeomorph_torusProj 0).isLocalHomeomorph.isOpenMap _
    (isOpen_lt continuous_fst.norm continuous_const)
  obtain ⟨T₀, -, hT₀, hTU⟩ := Tube.exists_isZeroFramed_preservesOrientation_sphere L hU fun x hx => by
    obtain ⟨j, θ, rfl⟩ := mem_iUnion.1 hx
    exact ⟨_, hρ j θ, rfl⟩
  set T := T₀.squash (fun _ => 1) fun _ => zero_le_one
  have hT : T.PreservesOrientation (Manifold.sphereOrientation 3) :=
    Tube.squash_preservesOrientation hT₀ _ _
  have hTmem : ∀ j p, T j p ∈ U := fun j p => hTU (mem_iUnion.2
    ⟨j, (p.1, radialShrink 1 p.2), ⟨trivial, mem_closedBall_zero_iff.2
      (norm_radialShrink_lt one_pos (by norm_num) p.2).le⟩, rfl⟩)
  have hUoff : U ⊆ offAxis := (image_subset_range _ _).trans (range_torusProj 0).le
  have hcd : ∀ j, ContDiff ℝ ∞ fun p => (T j p : EuclideanSpace ℝ (Fin 4)) := T.contDiff_coe
  set u : Fin (numCycles E.next) → ℝ × ℂ → ℂ := fun j p =>
    SphereTube.zCoord (T j p : EuclideanSpace ℝ (Fin 4))
  have hu0 : ∀ j p, u j p ≠ 0 := fun j p => hUoff (hTmem j p)
  have hzs : ContDiff ℝ ∞ SphereTube.zCoord := by
    have : SphereTube.zCoord = fun y : EuclideanSpace ℝ (Fin 4) =>
        ((y 0 : ℝ) : ℂ) + ((y 1 : ℝ) : ℂ) * Complex.I :=
      funext fun y => by apply Complex.ext <;> simp [SphereTube.zCoord]
    rw [this]
    exact (Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) _).contDiff).add
      ((Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) _).contDiff).mul contDiff_const)
  have hws : ContDiff ℝ ∞ SphereTube.wCoord := by
    have : SphereTube.wCoord = fun y : EuclideanSpace ℝ (Fin 4) =>
        ((y 2 : ℝ) : ℂ) + ((y 3 : ℝ) : ℂ) * Complex.I :=
      funext fun y => by apply Complex.ext <;> simp [SphereTube.wCoord]
    rw [this]
    exact (Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) _).contDiff).add
      ((Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) _).contDiff).mul contDiff_const)
  have hus : ∀ j, ContDiff ℝ ∞ (u j) := fun j => hzs.comp (hcd j)
  have hn : ∀ j, ContDiff ℝ ∞ fun p => (‖u j p‖ : ℂ) := fun j =>
    Complex.ofRealCLM.contDiff.comp ((hus j).norm ℝ (hu0 j))
  let c : Fin (numCycles E.next) → ℝ × ℂ → Circle := fun j p =>
    ⟨u j p / (‖u j p‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hu0 j p))])⟩
  have hn0 : ∀ j p, (‖u j p‖ : ℂ) ≠ 0 := fun j p =>
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hu0 j p))
  choose φ hφs hφ using fun j => Circle.exists_contDiff_lift (c := c j) (by
    show ContDiff ℝ ∞ fun p => u j p / (‖u j p‖ : ℂ)
    simp only [div_eq_mul_inv]
    exact (hus j).mul ((hn j).inv (hn0 j)))
  set g : Fin (numCycles E.next) → ℝ × ℂ → ℂ × ℝ := fun j p =>
    (SphereTube.wCoord (T j p : EuclideanSpace ℝ (Fin 4)) / (‖u j p‖ : ℂ), φ j p / (2 * π))
  have hgs : ∀ j, ContDiff ℝ ∞ (g j) := fun j => by
    refine ContDiff.prodMk ?_ ((hφs j).div_const _)
    simp only [div_eq_mul_inv]
    exact (hws.comp (hcd j)).mul ((hn j).inv (hn0 j))
  have hproj : ∀ j p, torusProj 0 (g j p) = T j p := fun j p => by
    refine torusProj_eq_of_coords (hUoff (hTmem j p)) ?_
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', hφ]
  choose k hk using fun j => exists_int_of_torusProj_eq
    (contDiff_closedLift E (f j)).continuous ((hgs j).continuous.comp (Continuous.prodMk_left 0))
    (fun θ => by
      show _ = torusProj 0 (g j (θ, 0))
      rw [hproj, T.core, hLx]) 0
  set τ : Fin (numCycles E.next) → ℝ × ℂ → ℂ × ℝ :=
    fun j p => ((g j p).1, (g j p).2 - k j)
  have hτs : ∀ j, ContDiff ℝ ∞ (τ j) := fun j =>
    (hgs j).fst.prodMk ((hgs j).snd.sub contDiff_const)
  have hτT : ∀ j p, torusProj 0 (τ j p) = T j p := fun j p => by
    rw [← hproj j p, ← torusProj_add_int 0 (g j p) (-k j)]
    simp [τ, sub_eq_add_neg]
  have hcore : ∀ j θ, τ j (θ, 0) = closedLift E (f j) θ := fun j θ => by
    have h := hk j θ
    simp only [comp_apply] at h
    simp [τ, h]
  refine ⟨ρ, hρ0, hρ1, τ, hτs, fun j θ w => ?_, hcore, fun j p => ?_, ?_, fun j p => ?_⟩
  · obtain ⟨i, hi⟩ := exists_int_of_torusProj_eq (hτs j).continuous
      ((hτs j).continuous.comp (Continuous.prodMap (continuous_add_const (2 * π)) continuous_id))
      (fun p => by
        obtain ⟨θ, w⟩ := p
        show torusProj 0 (τ j (θ, w)) = torusProj 0 (τ j (θ + 2 * π, w))
        rw [hτT, hτT, T.periodic]) ((0 : ℝ), (0 : ℂ))
    have h0 := congrArg Prod.snd (hi (0, 0))
    simp only [comp_apply, Prod.map_apply, id_eq] at h0
    rw [hcore, hcore, closedLift_add_two_pi] at h0
    have e : (i : ℝ) = Function.minimalPeriod E.next (f j) := by linarith
    have h := hi (θ, w)
    rwa [e] at h
  · obtain ⟨q, hq, hqT⟩ := hTmem j p
    obtain ⟨i, hi⟩ := (torusProj_eq_iff 0).1 (hqT.trans (hτT j p).symm)
    rw [hi]
    exact hq
  · intro j l p q i h
    have h' : T j p = T l q := by rw [← hτT, ← hτT, h, torusProj_add_int]
    exact T.injective (s := p.1) (t := q.1) (w := p.2) (w' := q.2) h'
  · have hd : ∀ q, 0 < Tube.frameDet (fun p => (T j p : EuclideanSpace ℝ (Fin 4))) q := fun q =>
      (Tube.preservesOrientation_sphere_iff T).1 hT j q
    have hgd : DifferentiableAt ℝ (fun q => angleCoords (τ j q)) p :=
      (angleCoords.contDiff.comp (hτs j)).differentiable (by simp) p
    have hfd : DifferentiableAt ℝ (SphereTube.tubeFun 0) (angleCoords (τ j p)) :=
      (SphereTube.contDiff_tubeFun 0).differentiable (by simp) _
    have he : (fun q => (T j q : EuclideanSpace ℝ (Fin 4))) =
        SphereTube.tubeFun 0 ∘ fun q => angleCoords (τ j q) := funext fun q => by
      rw [← hτT]
      exact SphereTube.coe_tubeMap 0 _
    have h := hd p
    rw [he, frameDet_comp hfd hgd] at h
    have hpos : 0 < Tube.frameDet (SphereTube.tubeFun 0) (angleCoords (τ j p)) :=
      SphereTube.frameDet_tube_pos 0 0 _
    exact pos_of_mul_pos_left h hpos.le

end FloerLinks.GrigsbyNi

end
