import Canon.Lemmas.FundamentalGroup.CircleDisplacement
import Canon.Other.Proofs.Lemmas.Topology.CircleEuler
import Canon.RelativeModular.Spherical.ClassPullback

/-!
# Classes of maps to the circle as first cohomology classes

A proof of the library reads the first integral cohomology group of a space as the group of maps to
the circle modulo those with a real lift, and pulls such classes back by composition. The official
first cohomology classes are functions on loops. The turns along loops turn one into the other.
This is compatible with the two pullbacks for all spaces and maps, injective for a locally path
connected space, and bijective for a path connected paracompact space in which every point has a
simply connected open neighbourhood, such as a connected manifold.

## Main definitions

* `Published3.Links.CircleClasses.firstClass`: the turns along loops of a class of circle maps.

## Main results

* `Published3.Links.CircleClasses.firstClass_classesPullback`
* `Published3.Links.CircleClasses.firstClass_injective`
* `Published3.Links.CircleClasses.firstClass_bijective`
-/

noncomputable section

open Canon.CircleMaps
open scoped unitInterval Real

namespace Published3.Links.CircleClasses

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A loop makes a whole number of turns. -/
theorem round_displacement (f : C(X, Circle)) {x : X} (γ : Path x x) :
    (round (Circle.displacement f γ) : ℝ) = Circle.displacement f γ := by
  obtain ⟨L, hL⟩ := Circle.exists_angle f γ
  have h : Circle.exp (L 1) = Circle.exp (L 0) := by rw [hL, hL, γ.source, γ.target]
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
  have : Circle.displacement f γ = k := by
    rw [Circle.displacement_eq f γ L hL, hk]
    field_simp
    ring
  rw [this, round_intCast]

/-- The turns of a product of maps to the circle are the sums of the turns. -/
theorem displacement_mul (f g : C(X, Circle)) {x y : X} (γ : Path x y) :
    Circle.displacement (f * g) γ = Circle.displacement f γ + Circle.displacement g γ := by
  obtain ⟨L, hL⟩ := Circle.exists_angle f γ
  obtain ⟨M, hM⟩ := Circle.exists_angle g γ
  rw [Circle.displacement_eq f γ L hL, Circle.displacement_eq g γ M hM,
    Circle.displacement_eq (f * g) γ (L + M) fun s => by simp [Circle.exp_add, hL, hM]]
  simp only [ContinuousMap.add_apply]
  ring

/-- The whole number of turns along a loop, on classes of maps to the circle. -/
def turns {x : X} (γ : Path x x) : CircleClasses X →+ ℤ :=
  QuotientAddGroup.lift _
    { toFun := fun f => round (Circle.displacement f.toMul γ)
      map_zero' := by
        have h := displacement_mul (1 : C(X, Circle)) 1 γ
        rw [one_mul, left_eq_add] at h
        exact (congrArg round h).trans round_zero
      map_add' := fun f g => by
        have h : (round (Circle.displacement (f.toMul * g.toMul) γ) : ℝ) =
            round (Circle.displacement f.toMul γ) + round (Circle.displacement g.toMul γ) := by
          rw [round_displacement, round_displacement, round_displacement, displacement_mul]
        exact_mod_cast h }
    (by
      rintro _ ⟨θ, rfl⟩
      have h : Circle.displacement ((Circle.exp : C(ℝ, Circle)).comp θ) γ = 0 := by
        rw [Circle.displacement_eq _ γ (θ.comp γ.toContinuousMap) fun _ => rfl]
        simp
      exact (congrArg round h).trans round_zero)

/-- The number of turns of the class of a map. -/
theorem turns_circleClass (f : C(X, Circle)) {x : X} (γ : Path x x) :
    (turns γ (circleClass f) : ℝ) = Circle.displacement f γ :=
  round_displacement f γ

/-- The official first cohomology class of a class of maps to the circle: on a loop it is the
number of turns. -/
def firstClass (u : CircleClasses X) : FirstCohomologyClass X ℤ where
  toFun γ := turns γ u
  homotopic h := by
    obtain ⟨f, rfl⟩ := circleClass_surjective u
    exact congrArg round (Circle.displacement_homotopic f h)
  trans γ γ' := by
    obtain ⟨f, rfl⟩ := circleClass_surjective u
    have h := Circle.displacement_trans f γ γ'
    rw [← turns_circleClass, ← turns_circleClass, ← turns_circleClass] at h
    exact_mod_cast h
  conj p γ := by
    obtain ⟨f, rfl⟩ := circleClass_surjective u
    refine congrArg round ?_
    rw [Circle.displacement_trans, Circle.displacement_trans, Circle.displacement_symm]
    ring

/-- The class of a sum is the sum of the classes. -/
theorem firstClass_add (u v : CircleClasses X) {x : X} (γ : Path x x) :
    (firstClass (u + v)).toFun γ = (firstClass u).toFun γ + (firstClass v).toFun γ :=
  map_add (turns γ) u v

/-- Pulling back classes of maps to the circle is the official pullback of first cohomology
classes. -/
theorem firstClass_classesPullback (φ : C(X, Y)) (u : CircleClasses Y) :
    firstClass (classesPullback φ u) = (firstClass u).comap φ := by
  obtain ⟨f, rfl⟩ := circleClass_surjective u
  have h {x : X} (γ : Path x x) :
      turns γ (circleClass (f.comp φ)) = turns (γ.map φ.continuous) (circleClass f) := by
    obtain ⟨L, hL⟩ := Circle.exists_angle (f.comp φ) γ
    have e : Circle.displacement (f.comp φ) γ = Circle.displacement f (γ.map φ.continuous) :=
      (Circle.displacement_eq _ γ L hL).trans (Circle.displacement_eq _ _ L hL).symm
    exact congrArg round e
  rw [classesPullback_circleClass]
  simp only [firstClass, FirstCohomologyClass.comap, h]

/-- The turns of a path lead from the value at its start to the value at its end. -/
theorem exp_displacement (f : C(X, Circle)) {x y : X} (γ : Path x y) :
    f x * Circle.exp (2 * π * Circle.displacement f γ) = f y := by
  obtain ⟨L, hL⟩ := Circle.exists_angle f γ
  have h0 := hL 0
  have h1 := hL 1
  rw [γ.source] at h0
  rw [γ.target] at h1
  rw [Circle.displacement_eq f γ L hL, mul_div_cancel₀ _ (by positivity), ← h0, ← h1,
    ← Circle.exp_add, add_sub_cancel]

/-- Along a path whose image stays in a half circle about its start, the turns are read from the
argument. -/
theorem displacement_of_re_pos (f : C(X, Circle)) {x y : X} (γ : Path x y)
    (h : ∀ s, 0 < ((f (γ s) / f x : Circle) : ℂ).re) :
    2 * π * Circle.displacement f γ = Complex.arg (f y / f x : Circle) := by
  have hc : Continuous fun s => Complex.arg (f (γ s) / f x : Circle) :=
    continuous_iff_continuousAt.2 fun s =>
      (Complex.continuousAt_arg (Or.inl (h s))).comp
        (f := fun s => ((f (γ s) / f x : Circle) : ℂ)) (by fun_prop)
  rw [Circle.displacement_eq f γ (⟨_, hc⟩ + .const _ (Complex.arg (f x)))
    fun s => by simp [Circle.exp_add, Circle.exp_arg, -Circle.coe_div],
    mul_div_cancel₀ _ (by positivity)]
  simp [-Circle.coe_div]

/-- A map to the circle without turns along loops has a real lift. -/
theorem exists_lift [LocallyPathConnectedSpace X] (f : C(X, Circle))
    (h : ∀ (x : X) (γ : Path x x), Circle.displacement f γ = 0) :
    ∃ θ : C(X, ℝ), ∀ x, Circle.exp (θ x) = f x := by
  let b (x : X) : X := (Quotient.mk (pathSetoid X) x).out
  let p (x : X) : Path (b x) x := (Quotient.mk_out (s := pathSetoid X) x : Joined _ x).somePath
  let θ (x : X) : ℝ := Complex.arg (f (b x)) + 2 * π * Circle.displacement f (p x)
  have hθ (x y : X) (w : Path x y) : θ y = θ x + 2 * π * Circle.displacement f w := by
    have e : b y = b x := congrArg Quotient.out (Quotient.sound (s := pathSetoid X) ⟨w.symm⟩)
    have key (z : X) (q : Path z y) (e : z = b x) :
        Circle.displacement f q = Circle.displacement f (p x) + Circle.displacement f w := by
      subst e
      have := h _ (((p x).trans w).trans q.symm)
      rw [Circle.displacement_trans, Circle.displacement_trans, Circle.displacement_symm] at this
      linarith
    simp only [θ, e, key _ (p y) e]
    ring
  refine ⟨⟨θ, continuous_iff_continuousAt.2 fun x => ?_⟩, fun x => ?_⟩
  · have hV : {y | 0 < ((f y / f x : Circle) : ℂ).re} ∈ nhds x :=
      (isOpen_lt continuous_const (by fun_prop)).mem_nhds (by simp)
    have hc : ContinuousAt (fun y => θ x + Complex.arg (f y / f x : Circle)) x :=
      continuousAt_const.add <| (Complex.continuousAt_arg (by simp)).comp
        (f := fun y => ((f y / f x : Circle) : ℂ)) (by fun_prop)
    refine hc.congr ?_
    filter_upwards [pathComponentIn_mem_nhds hV] with y hy
    obtain ⟨w, hw⟩ : ∃ w : Path x y, ∀ t, w t ∈ {y | 0 < ((f y / f x : Circle) : ℂ).re} := hy
    rw [hθ x y w, displacement_of_re_pos f w hw]
  · show Circle.exp (θ x) = f x
    rw [Circle.exp_add, Circle.exp_arg, exp_displacement]

/-- On a locally path connected space the classes of maps to the circle are determined by their
turns along loops. -/
theorem firstClass_injective [LocallyPathConnectedSpace X] :
    Function.Injective (firstClass (X := X)) := by
  intro u v h
  obtain ⟨f, hf⟩ := circleClass_surjective (u - v)
  rw [← sub_eq_zero, ← hf, circleClass_eq_zero_iff]
  refine exists_lift f fun x γ => ?_
  have e : turns γ u = turns γ v := congrArg (fun c => FirstCohomologyClass.toFun c γ) h
  rw [← turns_circleClass, hf, map_sub, e, sub_self, Int.cast_zero]

/-- On a path connected paracompact space in which every point has a simply connected open
neighbourhood, classes of maps to the circle are the same as first cohomology classes. -/
theorem firstClass_bijective [T2Space X] [ParacompactSpace X] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X]
    (hloc : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ SimplyConnectedSpace U) :
    Function.Bijective (firstClass (X := X)) := by
  refine ⟨firstClass_injective, fun c => ?_⟩
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  let φ₀ : FundamentalGroup X x₀ →* Multiplicative ℤ := MonoidHom.mk'
    (fun γ => Quotient.liftOn γ (fun l => Multiplicative.ofAdd (c.toFun l))
      fun _ _ h => congrArg Multiplicative.ofAdd (c.homotopic h)) fun γ δ => by
    induction γ using Quotient.inductionOn with | _ p
    induction δ using Quotient.inductionOn with | _ q
    exact congrArg Multiplicative.ofAdd ((c.trans q p).trans (add_comm _ _))
  let φ : Canon.AbelianizedFundamentalGroup X x₀ →+ ℤ := (Abelianization.lift φ₀).toAdditiveLeft
  have hφ (q : Path x₀ x₀) :
      φ (Canon.abelianizedClass (FundamentalGroup.fromPath ⟦q⟧)) = c.toFun q := rfl
  obtain ⟨f, a, ha, hf⟩ := exists_circleMap hloc x₀ φ
  have hloop (q : Path x₀ x₀) : turns q (circleClass f) = c.toFun q := by
    obtain ⟨L, hL⟩ := Circle.exists_angle f q
    have hL0 : Circle.exp (L 0) = Circle.exp a := by rw [hL, q.source, ha]
    have h := Canon.circleTurns_abelianizedClass f x₀ a ha q (L + .const _ (a - L 0)) (by simp)
      fun s => by simp [Circle.exp_add, Circle.exp_sub, hL0, hL]
    rw [hf, hφ] at h
    have e : (turns q (circleClass f) : ℝ) = c.toFun q := by
      rw [turns_circleClass, Circle.displacement_eq f q L hL, div_eq_iff (by positivity),
        mul_comm, h]
      simp only [ContinuousMap.add_apply, ContinuousMap.const_apply]
      ring
    exact_mod_cast e
  have hall {x : X} (γ : Path x x) : (firstClass (circleClass f)).toFun γ = c.toFun γ := by
    let p : Path x x₀ := PathConnectedSpace.somePath x x₀
    rw [← FirstCohomologyClass.conj _ p γ, ← c.conj p γ]
    exact hloop _
  refine ⟨circleClass f, ?_⟩
  generalize firstClass (circleClass f) = d at hall
  cases c
  cases d
  congr
  funext x γ
  exact hall γ

end Published3.Links.CircleClasses
