/-
Crossing changes of oriented links in a coordinate ball: the two crossings of a skein triple,
and the symmetry of the relation.
-/
import Canon.Lemmas.Knot.SkeinTriple.Mirror

/-!
# Crossing changes in a coordinate ball

Two oriented links `L₊`, `L₋` of a manifold `M` differ by a crossing change when there is a
coordinate ball `φ : ℝ³ → M`, smooth with bijective differential and injective on the standard
ball, in which `L₊` shows the standard crossing and `L₋` its mirror image, the two links having
the same parametrization outside the ball.  The statements below spell this condition out, so
that they can be used where a definition with this body is in scope.

## Main results

* `Knot.IsSkeinTriple.exists_crossingChange_ball`: the links `L₊` and `L₋` of a skein triple
  differ by a crossing change.
* `Knot.exists_crossingChange_ball_symm`: the relation is symmetric, the ball of the exchanged
  pair being the ball composed with the reflection in the plane `z = 0`.
* `Knot.exists_crossingChange_ball_neg_iff`: the direction in which the upper strand is run
  through does not matter, by the reflection `Knot.flipMap` in the plane `x = 0`.
* `Knot.ne_of_crossingChange_ball`: the two links of a pair are different.
* `Knot.finrank_eq_of_crossingChange_ball`: such a pair exists only in dimension three.
-/

open scoped Manifold ContDiff

open Set Skein

noncomputable section

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n m : ℕ}

/-- **The two crossings of a skein triple differ by a crossing change**: the oriented ball of the
triple is a coordinate ball in which `L₊` shows the standard crossing and `L₋` its mirror
image. -/
theorem IsSkeinTriple.exists_crossingChange_ball {o : Manifold.Orientation I M}
    {Lp Lm : Link I M n} {L0 : Link I M m} (h : IsSkeinTriple o Lp Lm L0) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → M,
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ ∧
      (∀ p, Function.Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ p)) ∧
      Set.InjOn φ Skein.standardBall ∧
      (∃ (i j : Fin n) (a b c d : ℝ), 0 < c ∧ 0 < d ∧
        (∀ t ∈ Set.Icc (-3 : ℝ) 3, Lp i (a + c * t) = φ (overArc t) ∧
          Lm i (a + c * t) = φ (mirrorMap (overArc t))) ∧
        ∀ t ∈ Set.Icc (-3 : ℝ) 3, Lp j (b + d * t) = φ (underArc t) ∧
          Lm j (b + d * t) = φ (mirrorMap (underArc t))) ∧
      Lp.carrier ∩ φ '' Skein.standardBall = φ '' (crossingArcs ∩ Skein.standardBall) ∧
      ∀ k s, Lp k s ∉ φ '' Skein.standardBall → Lm k s = Lp k s := by
  obtain ⟨φ, hφ, hstr, hcar, hout, -⟩ := h
  refine ⟨φ, hφ.1, fun p => ?_, hφ.2.2, hstr, hcar, hout⟩
  obtain ⟨A, hA, -⟩ := hφ.2.1 p
  have e : ⇑(mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ p) = ⇑A := funext fun v => (hA v).symm
  rw [e]
  exact A.bijective

omit [IsManifold I ∞ M] in
/-- **Crossing changes are symmetric**: if `L₋` is `L₊` with a crossing changed in the ball `φ`,
then `L₊` is `L₋` with a crossing changed in the ball `φ` composed with the reflection in the
plane `z = 0`. -/
theorem exists_crossingChange_ball_symm [T2Space M] {Lp Lm : Link I M n}
    (h : ∃ φ : EuclideanSpace ℝ (Fin 3) → M,
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ ∧
      (∀ p, Function.Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ p)) ∧
      Set.InjOn φ Skein.standardBall ∧
      (∃ (i j : Fin n) (a b c d : ℝ), 0 < c ∧ 0 < d ∧
        (∀ t ∈ Set.Icc (-3 : ℝ) 3, Lp i (a + c * t) = φ (overArc t) ∧
          Lm i (a + c * t) = φ (mirrorMap (overArc t))) ∧
        ∀ t ∈ Set.Icc (-3 : ℝ) 3, Lp j (b + d * t) = φ (underArc t) ∧
          Lm j (b + d * t) = φ (mirrorMap (underArc t))) ∧
      Lp.carrier ∩ φ '' Skein.standardBall = φ '' (crossingArcs ∩ Skein.standardBall) ∧
      ∀ k s, Lp k s ∉ φ '' Skein.standardBall → Lm k s = Lp k s) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → M,
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ ∧
      (∀ p, Function.Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ p)) ∧
      Set.InjOn φ Skein.standardBall ∧
      (∃ (i j : Fin n) (a b c d : ℝ), 0 < c ∧ 0 < d ∧
        (∀ t ∈ Set.Icc (-3 : ℝ) 3, Lm i (a + c * t) = φ (overArc t) ∧
          Lp i (a + c * t) = φ (mirrorMap (overArc t))) ∧
        ∀ t ∈ Set.Icc (-3 : ℝ) 3, Lm j (b + d * t) = φ (underArc t) ∧
          Lp j (b + d * t) = φ (mirrorMap (underArc t))) ∧
      Lm.carrier ∩ φ '' Skein.standardBall = φ '' (crossingArcs ∩ Skein.standardBall) ∧
      ∀ k s, Lm k s ∉ φ '' Skein.standardBall → Lp k s = Lm k s := by
  obtain ⟨φ, hsm, hbij, hinj, ⟨i, j, a, b, c, d, hc, hd, hov, hun⟩, hcar, hout⟩ := h
  have hball : (φ ∘ mirrorMap) '' standardBall = φ '' standardBall := by
    rw [image_comp, image_mirrorMap_standardBall]
  have key := fun k s => exists_mirrorMap_of_mem_image_standardBall hov hun hcar k s
  have hin : ∀ k s, Lp k s ∈ φ '' standardBall → Lm k s ∈ φ '' standardBall := by
    intro k s hks
    obtain ⟨p, hp, -, hpm⟩ := key k s hks
    exact hpm ▸ mem_image_of_mem φ (mirrorMap_mem_standardBall hp.2)
  have hout' : ∀ k s, Lm k s ∉ φ '' standardBall → Lp k s = Lm k s := fun k s hks =>
    (hout k s fun hp => hks (hin k s hp)).symm
  have hm : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      mirrorMap := (mirrorMap.contDiff (n := ∞)).contMDiff
  refine ⟨φ ∘ mirrorMap, hsm.comp hm, fun p => ?_, ?_, ⟨i, j, a, b, c, d, hc, hd, fun t ht => ?_,
    fun t ht => ?_⟩, ?_, ?_⟩
  · -- the differential of the composite
    have hd1 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ (mirrorMap p) :=
      hsm.mdifferentiableAt (by simp)
    have hd2 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        mirrorMap p := hm.mdifferentiableAt (by simp)
    rw [mfderiv_comp p hd1 hd2]
    refine (hbij (mirrorMap p)).comp ?_
    rw [mfderiv_eq_fderiv, mirrorMap.fderiv]
    exact mirrorMap.bijective
  · intro p hp q hq hpq
    have e := hinj (mirrorMap_mem_standardBall hp) (mirrorMap_mem_standardBall hq) hpq
    rw [← mirrorMap_mirrorMap p, e, mirrorMap_mirrorMap]
  · exact ⟨(hov t ht).2, by
      rw [Function.comp_apply, mirrorMap_mirrorMap]
      exact (hov t ht).1⟩
  · exact ⟨(hun t ht).2, by
      rw [Function.comp_apply, mirrorMap_mirrorMap]
      exact (hun t ht).1⟩
  · -- the crossing of `Lm` in the ball
    rw [hball]
    ext q
    constructor
    · rintro ⟨hq, hqb⟩
      obtain ⟨k, s, rfl⟩ := Link.mem_carrier.1 hq
      have hks : Lp k s ∈ φ '' standardBall := by
        by_contra hks
        exact hks (hout k s hks ▸ hqb)
      obtain ⟨p, hp, -, hpm⟩ := key k s hks
      exact ⟨p, hp, hpm.symm⟩
    · rintro ⟨p, hp, rfl⟩
      have hmem : φ p ∈ Lp.carrier ∩ φ '' standardBall := by
        rw [hcar]
        exact mem_image_of_mem φ hp
      obtain ⟨k, s, hks⟩ := Link.mem_carrier.1 hmem.1
      obtain ⟨p', hp', hpe, hpm⟩ := key k s (hks ▸ hmem.2)
      have e : p' = p := hinj hp'.2 hp.2 (hpe.symm.trans hks)
      rw [e] at hpm
      refine ⟨?_, mem_image_of_mem φ (mirrorMap_mem_standardBall hp.2)⟩
      rw [Function.comp_apply, ← hpm]
      exact Link.apply_mem_carrier Lm k s
  · intro k s hks
    rw [hball] at hks
    exact hout' k s hks

/-! ### The directions of the two strands do not matter -/

/-- The reflection of `ℝ³` in the plane `x = 0`: `(x, y, z) ↦ (-x, y, z)`. -/
def flipMap : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    (LinearEquiv.ofInvolutive
      { toFun := fun p => !₂[-p 0, p 1, p 2]
        map_add' := fun p q => by
          ext i
          fin_cases i <;> simp [add_comm]
        map_smul' := fun c p => by
          ext i
          fin_cases i <;> simp }
      (fun p => by
        ext i
        fin_cases i <;> simp))

/-- The reflection `Knot.flipMap` in coordinates. -/
theorem flipMap_apply (p : EuclideanSpace ℝ (Fin 3)) : flipMap p = !₂[-p 0, p 1, p 2] := rfl

/-- The reflection in the plane `x = 0` is an involution. -/
theorem flipMap_flipMap (p : EuclideanSpace ℝ (Fin 3)) : flipMap (flipMap p) = p := by
  ext k
  fin_cases k <;> simp [flipMap_apply]

/-- The reflection in the plane `x = 0` maps the standard ball to itself. -/
theorem flipMap_mem_standardBall {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardBall) :
    flipMap p ∈ standardBall := by
  rw [Skein.mem_standardBall_iff] at hp ⊢
  simp only [flipMap_apply, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, abs_neg]
  exact hp

/-- The reflection in the plane `x = 0` maps the standard cube onto itself. -/
theorem image_flipMap_standardBall : flipMap '' standardBall = standardBall := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact flipMap_mem_standardBall hq
  · intro hp
    exact ⟨flipMap p, flipMap_mem_standardBall hp, flipMap_flipMap p⟩

/-- The reflection in the plane `x = 0` reverses the upper strand of the standard crossing. -/
theorem flipMap_overArc (t : ℝ) : flipMap (overArc t) = overArc (-t) := by
  ext k
  fin_cases k <;> simp [flipMap_apply, overArc, hill]

/-- The reflection in the plane `x = 0` fixes the lower strand of the standard crossing. -/
theorem flipMap_underArc (t : ℝ) : flipMap (underArc t) = underArc t := by
  ext k
  fin_cases k <;> simp [flipMap_apply, underArc]

/-- The reflections in the planes `x = 0` and `z = 0` commute. -/
theorem flipMap_mirrorMap (p : EuclideanSpace ℝ (Fin 3)) :
    flipMap (mirrorMap p) = mirrorMap (flipMap p) := by
  ext k
  fin_cases k <;> simp [flipMap_apply, mirrorMap_apply]

/-- The reflection in the plane `x = 0` maps the standard crossing in the standard cube onto
itself. -/
theorem image_flipMap_crossingArcs :
    flipMap '' (crossingArcs ∩ standardBall) = crossingArcs ∩ standardBall := by
  have key : ∀ p ∈ crossingArcs ∩ standardBall, flipMap p ∈ crossingArcs ∩ standardBall := by
    intro p hp
    obtain ⟨t, ht, rfl | rfl⟩ := exists_arc_of_mem_crossingArcs hp
    · rw [flipMap_overArc]
      have ht' : -t ∈ Icc (-3 : ℝ) 3 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      refine ⟨Or.inl ?_, overArc_mem_standardBall ht'⟩
      simp [overArc]
    · rw [flipMap_underArc]
      exact hp
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact key q hq
  · intro hp
    exact ⟨flipMap p, key p hp, flipMap_flipMap p⟩

omit [IsManifold I ∞ M] in
/-- **Reversing the direction of the upper strand**: a coordinate ball in which `L₊` shows the
standard crossing and `L₋` its mirror image, the upper strand being run through with the speed
`c`, composed with the reflection in the plane `x = 0`, is such a ball with the speed `-c`. -/
theorem crossingChange_ball_comp_flipMap {Lp Lm : Link I M n}
    {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hsm : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ)
    (hbij : ∀ p, Function.Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ p))
    (hinj : Set.InjOn φ Skein.standardBall) {i j : Fin n} {a b c d : ℝ}
    (hov : ∀ t ∈ Set.Icc (-3 : ℝ) 3, Lp i (a + c * t) = φ (overArc t) ∧
      Lm i (a + c * t) = φ (mirrorMap (overArc t)))
    (hun : ∀ t ∈ Set.Icc (-3 : ℝ) 3, Lp j (b + d * t) = φ (underArc t) ∧
      Lm j (b + d * t) = φ (mirrorMap (underArc t)))
    (hcar : Lp.carrier ∩ φ '' Skein.standardBall = φ '' (crossingArcs ∩ Skein.standardBall))
    (hout : ∀ k s, Lp k s ∉ φ '' Skein.standardBall → Lm k s = Lp k s) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ (φ ∘ flipMap) ∧
      (∀ p, Function.Bijective
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I (φ ∘ flipMap) p)) ∧
      Set.InjOn (φ ∘ flipMap) Skein.standardBall ∧
      (∀ t ∈ Set.Icc (-3 : ℝ) 3, Lp i (a + -c * t) = (φ ∘ flipMap) (overArc t) ∧
        Lm i (a + -c * t) = (φ ∘ flipMap) (mirrorMap (overArc t))) ∧
      (∀ t ∈ Set.Icc (-3 : ℝ) 3, Lp j (b + d * t) = (φ ∘ flipMap) (underArc t) ∧
        Lm j (b + d * t) = (φ ∘ flipMap) (mirrorMap (underArc t))) ∧
      Lp.carrier ∩ (φ ∘ flipMap) '' Skein.standardBall =
        (φ ∘ flipMap) '' (crossingArcs ∩ Skein.standardBall) ∧
      ∀ k s, Lp k s ∉ (φ ∘ flipMap) '' Skein.standardBall → Lm k s = Lp k s := by
  have hball : (φ ∘ flipMap) '' standardBall = φ '' standardBall := by
    rw [image_comp, image_flipMap_standardBall]
  have hm : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      flipMap := (flipMap.contDiff (n := ∞)).contMDiff
  refine ⟨hsm.comp hm, fun p => ?_, ?_, fun t ht => ?_, fun t ht => ?_, ?_, ?_⟩
  · have hd1 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ (flipMap p) :=
      hsm.mdifferentiableAt (by simp)
    have hd2 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        flipMap p := hm.mdifferentiableAt (by simp)
    rw [mfderiv_comp p hd1 hd2]
    refine (hbij (flipMap p)).comp ?_
    rw [mfderiv_eq_fderiv, flipMap.fderiv]
    exact flipMap.bijective
  · intro p hp q hq hpq
    have e := hinj (flipMap_mem_standardBall hp) (flipMap_mem_standardBall hq) hpq
    rw [← flipMap_flipMap p, e, flipMap_flipMap]
  · have ht' : -t ∈ Icc (-3 : ℝ) 3 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have e : a + -c * t = a + c * -t := by ring
    rw [e, Function.comp_apply, Function.comp_apply, flipMap_mirrorMap, flipMap_overArc]
    exact hov (-t) ht'
  · rw [Function.comp_apply, Function.comp_apply, flipMap_mirrorMap, flipMap_underArc]
    exact hun t ht
  · rw [hball, image_comp, image_flipMap_crossingArcs]
    exact hcar
  · rw [hball]
    exact hout

omit [IsManifold I ∞ M] in
/-- **The direction of the upper strand does not matter**: the two links differ by a crossing
change in a ball in which the upper strand is run through backwards, with a negative speed, if
and only if they differ by a crossing change in a ball in which it is run through forwards.  The
two balls differ by the reflection in the plane `x = 0`. -/
theorem exists_crossingChange_ball_neg_iff {Lp Lm : Link I M n} :
    (∃ φ : EuclideanSpace ℝ (Fin 3) → M,
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ ∧
      (∀ p, Function.Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ p)) ∧
      Set.InjOn φ Skein.standardBall ∧
      (∃ (i j : Fin n) (a b c d : ℝ), 0 > c ∧ 0 < d ∧
        (∀ t ∈ Set.Icc (-3 : ℝ) 3, Lp i (a + c * t) = φ (overArc t) ∧
          Lm i (a + c * t) = φ (mirrorMap (overArc t))) ∧
        ∀ t ∈ Set.Icc (-3 : ℝ) 3, Lp j (b + d * t) = φ (underArc t) ∧
          Lm j (b + d * t) = φ (mirrorMap (underArc t))) ∧
      Lp.carrier ∩ φ '' Skein.standardBall = φ '' (crossingArcs ∩ Skein.standardBall) ∧
      ∀ k s, Lp k s ∉ φ '' Skein.standardBall → Lm k s = Lp k s) ↔
    ∃ φ : EuclideanSpace ℝ (Fin 3) → M,
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ ∧
      (∀ p, Function.Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ p)) ∧
      Set.InjOn φ Skein.standardBall ∧
      (∃ (i j : Fin n) (a b c d : ℝ), 0 < c ∧ 0 < d ∧
        (∀ t ∈ Set.Icc (-3 : ℝ) 3, Lp i (a + c * t) = φ (overArc t) ∧
          Lm i (a + c * t) = φ (mirrorMap (overArc t))) ∧
        ∀ t ∈ Set.Icc (-3 : ℝ) 3, Lp j (b + d * t) = φ (underArc t) ∧
          Lm j (b + d * t) = φ (mirrorMap (underArc t))) ∧
      Lp.carrier ∩ φ '' Skein.standardBall = φ '' (crossingArcs ∩ Skein.standardBall) ∧
      ∀ k s, Lp k s ∉ φ '' Skein.standardBall → Lm k s = Lp k s := by
  constructor
  · rintro ⟨φ, hsm, hbij, hinj, ⟨i, j, a, b, c, d, hc, hd, hov, hun⟩, hcar, hout⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
      crossingChange_ball_comp_flipMap hsm hbij hinj hov hun hcar hout
    exact ⟨φ ∘ flipMap, h1, h2, h3, ⟨i, j, a, b, -c, d, by linarith, hd, h4, h5⟩, h6, h7⟩
  · rintro ⟨φ, hsm, hbij, hinj, ⟨i, j, a, b, c, d, hc, hd, hov, hun⟩, hcar, hout⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
      crossingChange_ball_comp_flipMap hsm hbij hinj hov hun hcar hout
    exact ⟨φ ∘ flipMap, h1, h2, h3, ⟨i, j, a, b, -c, d, by linarith, hd, h4, h5⟩, h6, h7⟩


omit [IsManifold I ∞ M] in
/-- **The two links of a crossing change are different**: over the centre of the crossing the
upper strand of `L₊` is at the height `1` and the strand of `L₋` with the same parameter is at
the height `-1`. -/
theorem ne_of_crossingChange_ball {Lp Lm : Link I M n} {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hinj : Set.InjOn φ Skein.standardBall) {i : Fin n} {a c : ℝ}
    (hov : ∀ t ∈ Set.Icc (-3 : ℝ) 3, Lp i (a + c * t) = φ (overArc t) ∧
      Lm i (a + c * t) = φ (mirrorMap (overArc t))) : Lp ≠ Lm := by
  rintro rfl
  obtain ⟨h1, h2⟩ := hov 0 (by norm_num)
  have hmem : overArc 0 ∈ standardBall := overArc_mem_standardBall (by norm_num)
  have e := hinj hmem (mirrorMap_mem_standardBall hmem) (h1.symm.trans h2)
  have e2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) e
  simp [overArc, mirrorMap_apply, hill_zero] at e2
  linarith

omit [IsManifold I ∞ M] in
/-- A smooth map of `ℝ³` to a manifold with a bijective differential at some point exists only
when the manifold has dimension three. -/
theorem finrank_eq_of_crossingChange_ball {φ : EuclideanSpace ℝ (Fin 3) → M}
    {p : EuclideanSpace ℝ (Fin 3)}
    (hbij : Function.Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ p)) :
    Module.finrank ℝ E = 3 := by
  have B : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p ≃ₗ[ℝ] TangentSpace I (φ p) :=
    LinearEquiv.ofBijective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ p).toLinearMap hbij
  have h4 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = Module.finrank ℝ E := B.finrank_eq
  rw [← h4, finrank_euclideanSpace_fin]

end Knot
