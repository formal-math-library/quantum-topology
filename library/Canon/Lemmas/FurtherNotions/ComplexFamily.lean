import Canon.Lemmas.FurtherNotions.RealScalars
import Canon.Lemmas.Supergeometry.FreeFamily
import Mathlib.Analysis.Complex.Basic

/-!
# Complexifications of families of real vector spaces

The sections of the complexification of a family `V` are the pairs of sections of `V`, the real and
the imaginary part, as the family `V.power (Fin 2)`.

## Main definitions

* `FurtherNotions.complexScalars V`: the multiplication of such pairs by complex numbers.
* `FurtherNotions.complexOperator`: the extension of an operator to the complexification.
* `FurtherNotions.complexBilinear`: the complexification of a bilinear map.

## Main results

* `FurtherNotions.isTensor_complexBilinear`: complexifications of tensor products are tensor products.
* `FurtherNotions.isFreeOn_complexScalars`: complexifications of free families are free.
-/

open TopologicalSpace Supermanifold ModuleSheaf

noncomputable section

universe u

namespace FurtherNotions

variable {S : Supermanifold.{u}} {V V' W : ModuleSheaf S}

/-- Multiplication of pairs of sections by the imaginary unit. -/
def imaginaryUnit (V : ModuleSheaf S) : Operator (V.power (Fin 2)) (V.power (Fin 2)) where
  app U := LinearMap.pi (φ := fun _ => V.sections U) ![-LinearMap.proj 1, LinearMap.proj 0]
  continuous U := continuous_pi fun i => by
    fin_cases i
    · exact (continuous_apply (A := fun _ : Fin 2 => V.sections U) 1).neg
    · exact continuous_apply (A := fun _ : Fin 2 => V.sections U) 0
  natural h x := funext fun i => by
    fin_cases i
    · exact (map_neg (V.restrict h) (x 1)).symm
    · rfl
  map_smul _ a x := funext fun i => by
    fin_cases i
    · exact (smul_neg a (x 1)).symm
    · rfl
  map_parity U x := funext fun i => by
    fin_cases i
    · exact (map_neg (V.parity U) (x 1)).symm
    · rfl

/-- The multiplication of pairs of sections, a real and an imaginary part, by complex numbers. -/
def complexScalars (V : ModuleSheaf S) : Scalars ℂ (V.power (Fin 2)) where
  app U := Complex.lift ⟨(imaginaryUnit V).app U, LinearMap.ext fun x => funext fun i => by
    fin_cases i <;> rfl⟩
  continuous U c := (continuous_const_smul c.re).add
    (((imaginaryUnit V).continuous U).const_smul c.im)
  natural {U U'} h c x := by
    let R := (V.power (Fin 2)).restrict h
    refine Eq.trans ?_ (map_add R (c.re • x) (c.im • (imaginaryUnit V).app U' x)).symm
    refine congrArg₂ (· + ·) (map_smul R c.re x).symm (Eq.trans ?_ (map_smul R c.im _).symm)
    exact congrArg (c.im • ·) ((imaginaryUnit V).natural h x)
  app_smul U c a x := by
    refine Eq.trans ?_ (smul_add a (c.re • x) (c.im • (imaginaryUnit V).app U x)).symm
    refine congrArg₂ (· + ·) (smul_comm c.re a x) (Eq.trans ?_ (smul_comm c.im a _))
    exact congrArg (c.im • ·) ((imaginaryUnit V).map_smul U a x)
  app_parity U c x := by
    let R := (V.power (Fin 2)).parity U
    refine Eq.trans ?_ (map_add R (c.re • x) (c.im • (imaginaryUnit V).app U x)).symm
    refine congrArg₂ (· + ·) (map_smul R c.re x).symm (Eq.trans ?_ (map_smul R c.im _).symm)
    exact congrArg (c.im • ·) ((imaginaryUnit V).map_parity U x)

theorem complexScalars_apply {U : Opens S.space} (c : ℂ) (x : (V.power (Fin 2)).sections U) :
    (complexScalars V).app U c x = c.re • x + c.im • (imaginaryUnit V).app U x :=
  rfl

/-- The sections with imaginary part zero. -/
def realSection (V : ModuleSheaf S) : Operator V (V.power (Fin 2)) where
  app U := LinearMap.pi ![.id, 0]
  continuous U := continuous_pi fun i => by
    fin_cases i
    · exact continuous_id
    · exact continuous_const
  natural h x := funext fun i => by
    fin_cases i
    · rfl
    · exact (map_zero (V.restrict h)).symm
  map_smul _ a _ := funext fun i => by
    fin_cases i
    · rfl
    · exact (smul_zero a).symm
  map_parity U _ := funext fun i => by
    fin_cases i
    · rfl
    · exact (map_zero (V.parity U)).symm

theorem realSection_add_imaginaryUnit {U : Opens S.space} (x : (V.power (Fin 2)).sections U) :
    (realSection V).app U (x 0) + (imaginaryUnit V).app U ((realSection V).app U (x 1)) = x :=
  funext fun i => by
    fin_cases i
    · exact (congrArg (x 0 + ·) neg_zero).trans (add_zero (x 0))
    · exact zero_add (x 1)

/-- Complex numbers act through their real and imaginary part. -/
theorem app_complex (t : Scalars ℂ W) {U : Opens S.space} (c : ℂ) (y : W.sections U) :
    t.app U c y = c.re • y + c.im • t.app U Complex.I y := by
  have h : c = algebraMap ℝ ℂ c.re + c.im • Complex.I := by simp
  conv_lhs => rw [h, map_add, map_smul, AlgHom.commutes]
  rfl

/-- The extension of an operator to the complexification. -/
def complexOperator (t : Scalars ℂ W) (L : Operator V W) : Operator (V.power (Fin 2)) W where
  app U := L.app U ∘ₗ LinearMap.proj 0 + t.app U Complex.I ∘ₗ L.app U ∘ₗ LinearMap.proj 1
  continuous U := ((L.continuous U).comp (continuous_apply 0)).add
    ((t.continuous U _).comp ((L.continuous U).comp (continuous_apply 1)))
  natural h x := by
    refine Eq.trans ?_ (map_add (W.restrict h) _ _).symm
    refine congrArg₂ (· + ·) (L.natural h _) (Eq.trans ?_ (t.natural h _ _))
    exact congrArg (t.app _ _) (L.natural h _)
  map_smul U a x := by
    refine Eq.trans ?_ (smul_add a _ _).symm
    refine congrArg₂ (· + ·) (L.map_smul U a _) (Eq.trans ?_ (t.app_smul U _ a _))
    exact congrArg (t.app U _) (L.map_smul U a _)
  map_parity U x := by
    refine Eq.trans ?_ (map_add (W.parity U) _ _).symm
    refine congrArg₂ (· + ·) (L.map_parity U _) (Eq.trans ?_ (t.app_parity U _ _))
    exact congrArg (t.app U _) (L.map_parity U _)

variable {t : Scalars ℂ W} {L L' : Operator V W}

theorem complexOperator_realSection {U : Opens S.space} (x : V.sections U) :
    (complexOperator t L).app U ((realSection V).app U x) = L.app U x :=
  (congrArg (L.app U x + ·) ((congrArg (t.app U _) (map_zero (L.app U))).trans (map_zero _))).trans
    (add_zero _)

theorem isLinear_complexOperator : (complexScalars V).IsLinear t (complexOperator t L) :=
  fun U c x => by
    have h : (complexOperator t L).app U ((imaginaryUnit V).app U x) =
        t.app U Complex.I ((complexOperator t L).app U x) := by
      change L.app U (-x 1) + t.app U Complex.I (L.app U (x 0)) =
        t.app U Complex.I (L.app U (x 0) + t.app U Complex.I (L.app U (x 1)))
      rw [map_add, ← Module.End.mul_apply, ← map_mul, Complex.I_mul_I, map_neg, map_neg, map_one,
        add_comm]
      rfl
    rw [complexScalars_apply, app_complex, map_add, map_smul, map_smul, h]

/-- A complex linear operator is determined by the sections with imaginary part zero. -/
theorem complexOperator_comp {L : Operator (V.power (Fin 2)) W}
    (hL : (complexScalars V).IsLinear t L) : complexOperator t (L.comp (realSection V)) = L := by
  refine Operator.ext (funext fun U => LinearMap.ext fun x => ?_)
  conv_rhs => rw [← realSection_add_imaginaryUnit x, map_add]
  refine congrArg (L.app U ((realSection V).app U (x 0)) + ·) ?_
  refine (hL U Complex.I _).symm.trans (congrArg (L.app U) ?_)
  rw [complexScalars_apply, Complex.I_re, Complex.I_im, zero_smul, zero_add, one_smul]
  rfl

/-- Complex linear operators from the complexification correspond to operators. -/
theorem existsUnique_complexOperator {P : Operator V W → Prop} (h : ∃! L : Operator V W, P L) :
    ∃! L : Operator (V.power (Fin 2)) W, (complexScalars V).IsLinear t L ∧
      P (L.comp (realSection V)) := by
  obtain ⟨L, hP, hu⟩ := h
  have hc : (complexOperator t L).comp (realSection V) = L :=
    Operator.ext (funext fun _ => LinearMap.ext complexOperator_realSection)
  refine ⟨complexOperator t L, ⟨isLinear_complexOperator, hc.symm ▸ hP⟩, fun L' hL' => ?_⟩
  rw [← complexOperator_comp hL'.1, hu (L'.comp (realSection V)) hL'.2]

/-- **The complexification of a free family is free.** -/
theorem isFreeOn_complexScalars {s : Scalars ℝ V} {e : V.sections ⊤} (h : s.IsFreeOn e) :
    (complexScalars V).IsFreeOn ((realSection V).app ⊤ e) :=
  ⟨((realSection V).map_parity ⊤ e).symm.trans (congrArg ((realSection V).app ⊤) h.1),
    fun W _ w hw => existsUnique_complexOperator (P := fun L => L.app ⊤ e = w)
      ((existsUnique_congr fun L => and_iff_right (Scalars.isLinear_real L)).1
        (h.2 W (.real W) w hw))⟩

/-- The complexification of a bilinear map in its second argument. -/
def complexAction (b : Bilinear V V' W) : Bilinear V (V'.power (Fin 2)) (W.power (Fin 2)) :=
  .pi fun i =>
    { app := fun U => (b.app U).compl₂ (LinearMap.proj i)
      continuous := fun U => (b.continuous U).comp
        (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
      natural := fun h x y => b.natural h x (y i)
      app_smul_left := fun U a x y => b.app_smul_left U a x (y i)
      app_smul_right := fun U a x y => b.app_smul_right U a x (y i)
      app_parity := fun U x y => b.app_parity U x (y i) }

theorem complexAction_imaginaryUnit (b : Bilinear V V' W) {U : Opens S.space} (x : V.sections U)
    (y : (V'.power (Fin 2)).sections U) : (complexAction b).app U x ((imaginaryUnit V').app U y) =
      (imaginaryUnit W).app U ((complexAction b).app U x y) := funext fun i => by
  fin_cases i
  · exact map_neg (b.app U x) (y 1)
  · rfl

theorem complexAction_app (b : Bilinear V V' W) {U : Opens S.space} (x : V.sections U) (c : ℂ)
    (y : (V'.power (Fin 2)).sections U) :
    (complexAction b).app U x ((complexScalars V').app U c y) =
      (complexScalars W).app U c ((complexAction b).app U x y) := by
  rw [complexScalars_apply, complexScalars_apply, map_add, map_smul, map_smul,
    complexAction_imaginaryUnit]

/-- The complexification of a bilinear map. -/
def complexBilinear (b : Bilinear V V' W) :
    Bilinear (V.power (Fin 2)) (V'.power (Fin 2)) (W.power (Fin 2)) where
  app U := (complexAction b).app U ∘ₗ LinearMap.proj 0 +
    ((complexAction b).app U ∘ₗ LinearMap.proj 1).compr₂ ((imaginaryUnit W).app U)
  continuous U := by
    have h (i : Fin 2) : Continuous fun p : (Fin 2 → V.sections U) × (Fin 2 → V'.sections U) =>
        (p.1 i, p.2) := ((continuous_apply i).comp continuous_fst).prodMk continuous_snd
    exact (((complexAction b).continuous U).comp (h 0)).add
      (((imaginaryUnit W).continuous U).comp (((complexAction b).continuous U).comp (h 1)))
  natural h x y := by
    refine Eq.trans ?_ (map_add ((W.power (Fin 2)).restrict h) _ _).symm
    refine congrArg₂ (· + ·) ((complexAction b).natural h (x 0) y)
      (Eq.trans ?_ ((imaginaryUnit W).natural h _))
    exact congrArg ((imaginaryUnit W).app _) ((complexAction b).natural h (x 1) y)
  app_smul_left U a x y := by
    refine Eq.trans ?_ (smul_add a _ _).symm
    refine congrArg₂ (· + ·) ((complexAction b).app_smul_left U a (x 0) y)
      (Eq.trans ?_ ((imaginaryUnit W).map_smul U a _))
    exact congrArg ((imaginaryUnit W).app U) ((complexAction b).app_smul_left U a (x 1) y)
  app_smul_right U a x y := by
    have h : (imaginaryUnit W).app U ((complexAction b).app U (x 1) (a • y)) = _ :=
      (congrArg ((imaginaryUnit W).app U) ((complexAction b).app_smul_right U a (x 1) y)).trans
        ((map_add ((imaginaryUnit W).app U) _ _).trans
          (congrArg₂ (· + ·) ((imaginaryUnit W).map_smul U _ _) ((imaginaryUnit W).map_smul U _ _)))
    refine (congrArg₂ (· + ·) ((complexAction b).app_smul_right U a (x 0) y) h).trans ?_
    refine (add_add_add_comm _ _ _ _).trans ?_
    exact congrArg₂ (· + ·) (smul_add _ _ _).symm (smul_add _ _ _).symm
  app_parity U x y := by
    refine (map_add ((W.power (Fin 2)).parity U) _ _).trans ?_
    refine congrArg₂ (· + ·) ((complexAction b).app_parity U (x 0) y)
      (((imaginaryUnit W).map_parity U _).symm.trans ?_)
    exact congrArg ((imaginaryUnit W).app U) ((complexAction b).app_parity U (x 1) y)

theorem app_I {U : Opens S.space} (x : (V.power (Fin 2)).sections U) :
    (complexScalars V).app U Complex.I x = (imaginaryUnit V).app U x := by
  rw [complexScalars_apply, Complex.I_re, Complex.I_im, zero_smul, zero_add, one_smul]

theorem complexBilinear_realSection (b : Bilinear V V' W) {U : Opens S.space} (x : V.sections U)
    (y : V'.sections U) : (complexBilinear b).app U ((realSection V).app U x)
      ((realSection V').app U y) = (realSection W).app U (b.app U x y) := funext fun i => by
  fin_cases i
  · change b.app U x y + -b.app U 0 0 = b.app U x y
    rw [map_zero, neg_zero, add_zero]
  · change b.app U x 0 + b.app U 0 y = 0
    rw [map_zero, map_zero, LinearMap.zero_apply, zero_add]

theorem isBilinear_complexBilinear (b : Bilinear V V' W) :
    (complexScalars V).IsBilinear (complexScalars V') (complexScalars W) (complexBilinear b) := by
  have hJ {U : Opens S.space} (z : (W.power (Fin 2)).sections U) :
      (imaginaryUnit W).app U ((imaginaryUnit W).app U z) = -z := funext fun i => by
    fin_cases i <;> rfl
  refine fun U c x y => ⟨?_, ?_⟩
  · have h : (complexBilinear b).app U ((imaginaryUnit V).app U x) y =
        (imaginaryUnit W).app U ((complexBilinear b).app U x y) := by
      change (complexAction b).app U (-x 1) y +
        (imaginaryUnit W).app U ((complexAction b).app U (x 0) y) =
          (imaginaryUnit W).app U ((complexAction b).app U (x 0) y +
            (imaginaryUnit W).app U ((complexAction b).app U (x 1) y))
      rw [map_add, hJ, map_neg, LinearMap.neg_apply, add_comm]
    rw [complexScalars_apply, complexScalars_apply, map_add, map_smul, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, h]
  · have h : (complexBilinear b).app U x ((imaginaryUnit V').app U y) =
        (imaginaryUnit W).app U ((complexBilinear b).app U x y) := by
      change (complexAction b).app U (x 0) ((imaginaryUnit V').app U y) +
        (imaginaryUnit W).app U ((complexAction b).app U (x 1) ((imaginaryUnit V').app U y)) =
          (imaginaryUnit W).app U ((complexAction b).app U (x 0) y +
            (imaginaryUnit W).app U ((complexAction b).app U (x 1) y))
      rw [map_add, complexAction_imaginaryUnit, complexAction_imaginaryUnit]
    rw [complexScalars_apply, complexScalars_apply, map_add, map_smul, map_smul, h]

/-- A complex bilinear map in terms of its values at real sections. -/
theorem bilinear_apply {b : Bilinear (V.power (Fin 2)) (V'.power (Fin 2)) W}
    (hb : (complexScalars V).IsBilinear (complexScalars V') t b) {U : Opens S.space}
    (x : (V.power (Fin 2)).sections U) (y : (V'.power (Fin 2)).sections U) :
    let r i j := b.app U ((realSection V).app U (x i)) ((realSection V').app U (y j))
    b.app U x y = r 0 0 + t.app U Complex.I (r 0 1) +
      t.app U Complex.I (r 1 0 + t.app U Complex.I (r 1 1)) := by
  have h (p p' : (V.power (Fin 2)).sections U) (q q' : (V'.power (Fin 2)).sections U) :
      b.app U (p + (complexScalars V).app U Complex.I p')
        (q + (complexScalars V').app U Complex.I q') =
      b.app U p q + t.app U Complex.I (b.app U p q') +
        t.app U Complex.I (b.app U p' q + t.app U Complex.I (b.app U p' q')) := by
    rw [map_add (b.app U), LinearMap.add_apply, (hb U _ _ _).1, map_add, map_add, (hb U _ _ _).2,
      (hb U _ _ _).2]
  refine Eq.trans ?_ (h _ _ _ _)
  rw [app_I, app_I, realSection_add_imaginaryUnit, realSection_add_imaginaryUnit]

/-- **The complexification of a tensor product is a tensor product.** -/
theorem isTensor_complexBilinear {m : Bilinear V V' W} (hm : m.IsTensor) :
    (complexScalars V).IsTensor (complexScalars V') (complexScalars W) (complexBilinear m) := by
  refine ⟨isBilinear_complexBilinear m, fun W' t' b hb => ?_⟩
  let b' : Bilinear V V' W' :=
    { app := fun U => (b.app U).compl₁₂ ((realSection V).app U) ((realSection V').app U)
      continuous := fun U => (b.continuous U).comp ((((realSection V).continuous U).comp
        continuous_fst).prodMk (((realSection V').continuous U).comp continuous_snd))
      natural := fun h x y => by
        refine Eq.trans ?_ (b.natural h _ _)
        exact congrArg₂ (b.app _ · ·) ((realSection V).natural h x) ((realSection V').natural h y)
      app_smul_left := fun U a x y => by
        refine Eq.trans ?_ (b.app_smul_left U a _ _)
        exact congrArg (b.app U · _) ((realSection V).map_smul U a x)
      app_smul_right := fun U a x y => by
        refine (congrArg (b.app U _) ((realSection V').map_smul U a y)).trans ?_
        refine (b.app_smul_right U a _ _).trans ?_
        rw [← (realSection V).map_parity]
        rfl
      app_parity := fun U x y => by
        refine (b.app_parity U _ _).trans ?_
        rw [← (realSection V).map_parity, ← (realSection V').map_parity]
        rfl }
  refine (existsUnique_congr fun L => and_congr_right fun hL => ⟨fun h U x y => ?_,
    fun h U x y => ?_⟩).1 (existsUnique_complexOperator (t := t') (hm W' b'))
  · have h' (i j : Fin 2) : L.app U ((realSection W).app U (m.app U (x i) (y j))) =
      b.app U ((realSection V).app U (x i)) ((realSection V').app U (y j)) := h U (x i) (y j)
    refine Eq.trans ?_ (bilinear_apply hb x y).symm
    refine (congrArg (L.app U) (bilinear_apply (isBilinear_complexBilinear m) x y)).trans ?_
    simp only [complexBilinear_realSection, map_add, hL _ _ _, h']
  · exact (congrArg (L.app U) (complexBilinear_realSection m x y)).symm.trans (h U _ _)

section Maps

variable {S' : Supermanifold.{u}} {f : Supermanifold.Hom S' S} {Z : ModuleSheaf S'}

/-- The complexification of a map of families. -/
def complexMap (φ : Cohomomorphism f V Z) :
    Cohomomorphism f (V.power (Fin 2)) (Z.power (Fin 2)) where
  app U := AddMonoidHom.pi fun i => (φ.app U).comp (Pi.evalAddMonoidHom _ i)
  continuous U := continuous_pi fun i => (φ.continuous U).comp (continuous_apply i)
  natural h x := funext fun i => φ.natural h (x i)
  app_smul U a x := funext fun i => φ.app_smul U a (x i)
  app_parity U x := funext fun i => φ.app_parity U (x i)

theorem complexMap_app (φ : Cohomomorphism f V Z) {U : Opens S.space} (c : ℂ)
    (x : (V.power (Fin 2)).sections U) : (complexMap φ).app U ((complexScalars V).app U c x) =
      (complexScalars Z).app _ c ((complexMap φ).app U x) := funext fun i => by
  have h (r : ℝ) (y : V.sections U) : φ.app U (r • y) = r • φ.app U y :=
    Scalars.map_real φ (.real V) (.real Z) U r y
  have h' (y y' : V.sections U) : φ.app U (c.re • y + c.im • y') =
      c.re • φ.app U y + c.im • φ.app U y' := by rw [map_add, h, h]
  fin_cases i
  · exact (h' (x 0) (-x 1)).trans (congrArg (c.re • φ.app U (x 0) + c.im • ·) (map_neg _ (x 1)))
  · exact h' (x 1) (x 0)

/-- A map of families after an operator. -/
def mapAfter {Z' : ModuleSheaf S'} (ψ : Cohomomorphism f W Z') (E : Operator V W) :
    Cohomomorphism f V Z' where
  app U := (ψ.app U).comp (E.app U).toAddMonoidHom
  continuous U := (ψ.continuous U).comp (E.continuous U)
  natural h x := (congrArg (ψ.app _) (E.natural h x)).trans (ψ.natural h _)
  app_smul U a x := (congrArg (ψ.app U) (E.map_smul U a x)).trans (ψ.app_smul U a _)
  app_parity U x := (congrArg (ψ.app U) (E.map_parity U x)).trans (ψ.app_parity U _)

/-- The complexification of a pullback is a pullback. -/
theorem isPullback_complexMap {φ : Cohomomorphism f V Z} (hφ : φ.IsPullback) :
    (complexMap φ).IsPullback := fun Z' ψ => by
  obtain ⟨L₀, hL₀, hu₀⟩ := hφ Z' (mapAfter ψ (realSection V))
  obtain ⟨L₁, hL₁, hu₁⟩ := hφ Z' (mapAfter ψ ((imaginaryUnit V).comp (realSection V)))
  let L : Operator (Z.power (Fin 2)) Z' :=
    { app := fun U => L₀.app U ∘ₗ LinearMap.proj 0 + L₁.app U ∘ₗ LinearMap.proj 1
      continuous := fun U => ((L₀.continuous U).comp (continuous_apply 0)).add
        ((L₁.continuous U).comp (continuous_apply 1))
      natural := fun h x => (congrArg₂ (· + ·) (L₀.natural h _) (L₁.natural h _)).trans
        (map_add (Z'.restrict h) _ _).symm
      map_smul := fun U a x => (congrArg₂ (· + ·) (L₀.map_smul U a _) (L₁.map_smul U a _)).trans
        (smul_add a _ _).symm
      map_parity := fun U x => (congrArg₂ (· + ·) (L₀.map_parity U _) (L₁.map_parity U _)).trans
        (map_add (Z'.parity U) _ _).symm }
  refine ⟨L, fun U x => ?_, fun K hK => ?_⟩
  · refine (congrArg₂ (· + ·) (hL₀ U (x 0)) (hL₁ U (x 1))).trans ?_
    exact (map_add (ψ.app U) _ _).symm.trans
      (congrArg (ψ.app U) (realSection_add_imaginaryUnit x))
  · have h₀ : K.comp (realSection Z) = L₀ := hu₀ _ fun U x =>
      (congrArg (K.app _) (funext fun i => ?_)).trans (hK U ((realSection V).app U x))
    · have h₁ : K.comp ((imaginaryUnit Z).comp (realSection Z)) = L₁ := hu₁ _ fun U x =>
        (congrArg (K.app _) (funext fun i => ?_)).trans
          (hK U ((imaginaryUnit V).app U ((realSection V).app U x)))
      · refine Operator.ext (funext fun U => LinearMap.ext fun z => ?_)
        change K.app U z = L₀.app U (z 0) + L₁.app U (z 1)
        rw [← h₀, ← h₁]
        exact (congrArg (K.app U) (realSection_add_imaginaryUnit z).symm).trans
          (map_add (K.app U) _ _)
      · fin_cases i
        · change -(0 : Z.sections _) = φ.app U (-0)
          rw [neg_zero, neg_zero, map_zero]
        · rfl
    · fin_cases i
      · rfl
      · exact (map_zero (φ.app U)).symm

end Maps

end FurtherNotions

end
