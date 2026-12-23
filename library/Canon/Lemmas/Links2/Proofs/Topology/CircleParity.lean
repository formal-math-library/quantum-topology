/-
Parities of maps to the circle: the proofs and the official notions.
-/
import Canon.Lemmas.SingularCohomology.Basic
import Canon.Lemmas.SingularCohomology.EvalLoop
import Canon.Lemmas.Surface.TwistTransvection.ParityForm
import Canon.Published2.Bruschlinsky.Parity
import Canon.Published2.Cohomology.LoopValue

/-!
# Parities of maps to the circle

The proofs work with the classes of maps to the circle modulo two and with the parities of their
winding numbers. Every such class has an official class in the first singular cohomology modulo two,
the pullback of the generator of the circle.

## Main statements

* `Published2.Links.Topology.parity_eq`: the parities agree.
* `Published2.Links.Topology.parityLifts_iff_paritiesLift`: they lift to the Heisenberg group of the
  proofs if and only if they lift to the official one.
* `Published2.Links.Topology.modTwoClass`: the official class of a class modulo two of maps.
* `Published2.Links.Topology.loopValue_modTwoClass`: the degree modulo two along a circle is the
  official value on its loop.
* `Published2.Links.Topology.modTwoClass_pullbackModTwo`: the maps induced by continuous maps agree.
* `Published2.Links.Topology.modTwoClass_injective`: on a path-connected and locally path-connected
  space a class modulo two is determined by its official class.
-/

noncomputable section

open AlgebraicTopology

namespace Published2.Links.Topology

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- **The parity of the proofs is the official one**, for every space, base point and map. -/
theorem parity_eq (x : X) (u : C(X, Circle)) :
    _root_.Bruschlinsky.parity x u = Published2.Bruschlinsky.parity x u :=
  MonoidHom.ext fun γ => (congrArg (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod 2)))
    (Circle.ofAdd_round_monodromy_exp (u x) (FundamentalGroup.map u x γ))).symm

/-- Two characters modulo two lift to the group of order eight of the proofs if and only if they
lift to the official Heisenberg group of the field with two elements. -/
theorem lifts_iff_liftsToHeisenberg {G : Type*} [Group G] (f g : G →* Multiplicative (ZMod 2)) :
    HeisenbergTwo.Lifts (fun a => (f a).toAdd) (fun a => (g a).toAdd) ↔
      Bruschlinsky.LiftsToHeisenberg f g := by
  constructor
  · rintro ⟨θ, hθ⟩
    refine ⟨⟨⟨fun a => !![1, (f a).toAdd, (θ a).centre; 0, 1, (g a).toAdd; 0, 0, 1], ?_⟩,
      fun a b => ?_⟩, fun a => ⟨_, rfl⟩⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [HeisenbergTwo.one_def]
    · have h : (θ a * θ b).centre = (θ a).centre + (θ b).centre + (f a).toAdd * (g b).toAdd := by
        rw [HeisenbergTwo.mul_def, (hθ a).1, (hθ b).2]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, h, add_comm, add_assoc]
  · rintro ⟨φ, hφ⟩
    choose c hc using hφ
    refine ⟨MonoidHom.mk' (fun a => ⟨(f a).toAdd, (g a).toAdd, c a⟩) fun a b => ?_,
      fun a => ⟨rfl, rfl⟩⟩
    have h := congrFun (congrFun (map_mul φ a b) 0) 2
    rw [hc, hc, hc] at h
    simp only [Matrix.mul_apply, Fin.sum_univ_three] at h
    ext
    · simp [HeisenbergTwo.mul_def]
    · simp [HeisenbergTwo.mul_def]
    · simpa [HeisenbergTwo.mul_def, add_comm, add_left_comm, add_assoc] using h

/-- **The parities of two maps lift in the proofs if and only if they lift officially.** -/
theorem parityLifts_iff_paritiesLift (u v : C(X, Circle)) :
    _root_.Bruschlinsky.ParityLifts u v ↔ Bruschlinsky.ParitiesLift u v :=
  forall_congr' fun x => by
    rw [← parity_eq, ← parity_eq]
    exact lifts_iff_liftsToHeisenberg _ _

/-! ### The classes modulo two -/

instance : PathConnectedSpace (ULift.{u} Circle) :=
  ULift.up_surjective.pathConnectedSpace continuous_uliftUp

/-- The identity of the circle, on a copy of the circle in any universe. -/
def circleDown : C(ULift.{u} Circle, Circle) := ⟨ULift.down, continuous_uliftDown⟩

/-- The map to the circle as a map to a copy of the circle in the universe of `X`. -/
def liftCircle (u : C(X, Circle)) : C(X, ULift.{u} Circle) :=
  ⟨fun x => ⟨u x⟩, continuous_uliftUp.comp u.continuous⟩

/-- The class modulo two of the circle, which takes on a loop the parity of its winding number. -/
def circleClassTwo : singularCohomologyB (ZMod 2) (ULift.{u} Circle) (ZMod 2) 1 :=
  (singularCohomologyOneEquivHom (ZMod 2) (ULift.{u} Circle) (ZMod 2) ⟨1⟩).symm
    (AddMonoidHom.toMultiplicativeRight.symm (_root_.Bruschlinsky.parity ⟨1⟩ circleDown))

/-- The value of the class of the circle on a loop. -/
theorem evalLoop_circleClassTwo {z : ULift.{u} Circle} (γ : Path z z) :
    singularCohomologyB.evalLoop (ZMod 2) (ZMod 2) γ circleClassTwo =
      (_root_.Bruschlinsky.parity z circleDown (FundamentalGroup.fromPath (.mk γ))).toAdd := by
  have p : Path z ⟨1⟩ := PathConnectedSpace.somePath z _
  rw [circleClassTwo, singularCohomologyB.evalLoop_equivHom_symm _ _ γ p]
  change (_root_.Bruschlinsky.parity ⟨1⟩ circleDown
    (FundamentalGroup.fundamentalGroupMulEquivOfPath p (.fromPath (.mk γ)))).toAdd = _
  rw [_root_.Bruschlinsky.parity_mulEquivOfPath]

/-- The class modulo two of a map to the circle: the pullback of the class of the circle. -/
def classTwo (u : C(X, Circle)) : singularCohomologyB (ZMod 2) X (ZMod 2) 1 :=
  singularCohomologyB.map (ZMod 2) (ZMod 2) 1 (liftCircle u) circleClassTwo

/-- The class of a map takes on a loop the parity of the winding number. -/
theorem loopValue_classTwo (u : C(X, Circle)) {x : X} (γ : Path x x) :
    Cohomology.loopValue (ZMod 2) (ZMod 2) γ (classTwo u) =
      (_root_.Bruschlinsky.parity x u (FundamentalGroup.fromPath (.mk γ))).toAdd := by
  rw [Cohomology.loopValue, classTwo, singularCohomologyB.evalLoop_map, evalLoop_circleClassTwo]
  exact congrArg Multiplicative.toAdd
    (_root_.Bruschlinsky.parity_comp (liftCircle u) circleDown x (.fromPath (.mk γ))).symm

/-- Two classes of a path-connected space with the same values on all loops are equal. -/
theorem eq_of_loopValue_eq [PathConnectedSpace X] {a b : singularCohomologyB (ZMod 2) X (ZMod 2) 1}
    (h : ∀ (x : X) (γ : Path x x), Cohomology.loopValue (ZMod 2) (ZMod 2) γ a =
      Cohomology.loopValue (ZMod 2) (ZMod 2) γ b) : a = b := by
  obtain ⟨x⟩ : Nonempty X := inferInstance
  refine (singularCohomologyOneEquivHom (ZMod 2) X (ZMod 2) x).injective
    (AddMonoidHom.ext fun q => ?_)
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath q.toMul)
  obtain ⟨α, rfl⟩ := singularCohomologyB.exists_mk_eq a
  obtain ⟨β, rfl⟩ := singularCohomologyB.exists_mk_eq b
  have hq : q = Additive.ofMul (FundamentalGroup.fromPath (.mk γ)) := by rw [hγ]; rfl
  rw [hq]
  exact h x γ

/-- The class of a map that a continuous map precedes. -/
theorem classTwo_comp (u : C(Y, Circle)) (f : C(X, Y)) :
    classTwo (u.comp f) = singularCohomologyB.map (ZMod 2) (ZMod 2) 1 f (classTwo u) := by
  rw [classTwo, classTwo, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
  rfl

/-- The class of a product of maps is the sum of the classes. -/
theorem classTwo_mul (u v : C(X, Circle)) : classTwo (u * v) = classTwo u + classTwo v := by
  let T := ULift.{u} Circle × ULift.{u} Circle
  let a : C(T, Circle) := circleDown.comp .fst
  let b : C(T, Circle) := circleDown.comp .snd
  let f : C(X, T) := (liftCircle u).prodMk (liftCircle v)
  have h : classTwo (a * b) = classTwo a + classTwo b := eq_of_loopValue_eq fun x γ => by
    rw [map_add, loopValue_classTwo, loopValue_classTwo, loopValue_classTwo]
    simp only [_root_.Bruschlinsky.parity, _root_.Bruschlinsky.loopDegree_mul]
    simp
  calc classTwo (u * v) = classTwo ((a * b).comp f) := rfl
    _ = classTwo (a.comp f) + classTwo (b.comp f) := by
      rw [classTwo_comp (a * b), h, map_add, ← classTwo_comp, ← classTwo_comp]
    _ = classTwo u + classTwo v := rfl

/-- The class of a map with a continuous logarithm vanishes. -/
theorem classTwo_eq_zero {u : C(X, Circle)} (hu : _root_.Bruschlinsky.IsNull u) :
    classTwo u = 0 := by
  obtain ⟨F, hF⟩ := hu
  let e : C(ULift.{u} ℝ, Circle) := Circle.exp.comp ⟨ULift.down, continuous_uliftDown⟩
  have : PathConnectedSpace (ULift.{u} ℝ) :=
    ULift.up_surjective.pathConnectedSpace continuous_uliftUp
  have h : classTwo e = 0 := eq_of_loopValue_eq fun x γ => by
    rw [map_zero, loopValue_classTwo, _root_.Bruschlinsky.parity,
      _root_.Bruschlinsky.loopDegree_eq_one_of_isNull x ⟨⟨ULift.down, continuous_uliftDown⟩,
        fun _ => rfl⟩]
    rfl
  have h1 : u = e.comp ⟨fun x => ⟨F x⟩, continuous_uliftUp.comp F.continuous⟩ :=
    ContinuousMap.ext hF
  rw [h1, classTwo_comp, h, map_zero]

variable (X) in
/-- The classes modulo two of maps to the circle, as classes of the official cohomology. -/
def modTwoClass :
    ModN (_root_.Bruschlinsky.H1 X) 2 →ₗ[ZMod 2] singularCohomologyB (ZMod 2) X (ZMod 2) 1 :=
  ModN.liftEquiv'.symm ⟨QuotientAddGroup.lift _
    (AddMonoidHom.mk' (fun u : Additive C(X, Circle) => classTwo u.toMul)
      fun u v => classTwo_mul u.toMul v.toMul) fun _ hu => classTwo_eq_zero hu,
    fun _ => ZModModule.char_nsmul_eq_zero 2 _⟩

/-- The class of a map modulo two goes to its official class. -/
@[simp]
theorem modTwoClass_mkQ_cls (u : C(X, Circle)) :
    modTwoClass X (ModN.mkQ 2 (_root_.Bruschlinsky.cls u)) = classTwo u :=
  rfl

/-- **The pullback modulo two of the proofs is that of the official cohomology.** -/
theorem modTwoClass_pullbackModTwo (f : C(X, Y)) (a : ModN (_root_.Bruschlinsky.H1 Y) 2) :
    modTwoClass X (_root_.Bruschlinsky.pullbackModTwo f a) =
      singularCohomologyB.map (ZMod 2) (ZMod 2) 1 f (modTwoClass Y a) := by
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨u, rfl⟩ := _root_.Bruschlinsky.cls_surjective b
  exact classTwo_comp u f

/-- **The degree modulo two along a circle is the official value on its loop.** -/
theorem loopValue_modTwoClass (γ : C(Circle, X)) (a : ModN (_root_.Bruschlinsky.H1 X) 2) :
    Cohomology.loopValue (ZMod 2) (ZMod 2) ((Circle.loop 0 1).map γ.continuous) (modTwoClass X a) =
      _root_.Bruschlinsky.degreeModTwo γ a := by
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨u, rfl⟩ := _root_.Bruschlinsky.cls_surjective b
  refine (loopValue_classTwo u _).trans (congrArg (Int.cast : ℤ → ZMod 2) ?_)
  obtain ⟨F, hF⟩ := Circle.exists_lift (u.comp γ)
  refine congrArg Multiplicative.toAdd ((Circle.fundamentalGroupEquiv_apply_eq_iff
    (((Circle.loop 0 1).map γ.continuous).map u.continuous)
    ⟨fun t => F (0 + (1 : ℤ) * t * (2 * Real.pi)), by fun_prop⟩ (fun t => hF _)
    (Circle.degree (u.comp γ))).2 ?_)
  have h := Circle.lift_add_two_pi F.continuous hF 0
  simpa using h

/-- On a path-connected and locally path-connected space the classes modulo two are determined by
their official classes. -/
theorem modTwoClass_injective [PathConnectedSpace X] [LocallyPathConnectedSpace X] :
    Function.Injective (modTwoClass X) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨u, rfl⟩ := _root_.Bruschlinsky.cls_surjective b
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨w, hw⟩ := Circle.exists_zpow_eq_of_fundamentalGroupEquiv_map u x two_pos fun q => by
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath q)
    have h0 := (loopValue_classTwo u γ).symm.trans
      ((congrArg (Cohomology.loopValue (ZMod 2) (ZMod 2) γ) ha).trans (map_zero _))
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h0
    refine ⟨Multiplicative.ofAdd k, Multiplicative.toAdd.injective ?_⟩
    rw [toAdd_zpow, ← _root_.Bruschlinsky.loopDegree_apply]
    exact hk
  refine (Submodule.Quotient.mk_eq_zero _).2 ⟨_root_.Bruschlinsky.cls w, ?_⟩
  have hu : u = w ^ (2 : ℤ) := ContinuousMap.ext fun x => (hw x).symm
  rw [hu, _root_.Bruschlinsky.cls_zsmul]
  rfl

end Published2.Links.Topology
