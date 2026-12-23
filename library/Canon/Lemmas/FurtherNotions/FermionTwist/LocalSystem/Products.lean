import Canon.Lemmas.FurtherNotions.FermionTwist.LocalSystem.Maps
import Canon.Supergeometry.EuclideanLine.Twist

/-!
# Bilinear maps of local systems

## Main definitions

* `FurtherNotions.LocalSystem.Mul L₂ L₁ L`: the flat families of even bilinear maps of the fibres.
* `FurtherNotions.LocalSystem.Mul.bilinear`: the product of functions with values in local systems.
-/

open TopologicalSpace Set Filter TensorProduct
open scoped Topology

noncomputable section

universe u

namespace FurtherNotions.LocalSystem

open Supermanifold ModuleSheaf

variable {S : Supermanifold.{u}} {U V : Opens S.space}

theorem restrict_evenPart (h : V ≤ U) (a : S.functions U) :
    S.restrict h (evenPart a) = evenPart (S.restrict h a) := by
  rw [evenPart, evenPart, ← (S.restrict h).map_parity]
  exact (map_smul (S.restrict h).toAlgHom _ _).trans
    (congrArg _ (map_add (S.restrict h).toAlgHom _ _))

theorem restrict_oddComponent (h : V ≤ U) (a : S.functions U) :
    S.restrict h (oddComponent a) = oddComponent (S.restrict h a) := by
  rw [oddComponent, oddComponent, ← (S.restrict h).map_parity]
  exact (map_smul (S.restrict h).toAlgHom _ _).trans
    (congrArg _ (map_sub (S.restrict h).toAlgHom _ _))

/-- The flat families of even bilinear maps of the fibres of local systems. -/
structure Mul (L₂ L₁ L : LocalSystem S) where
  /-- The bilinear maps of the fibres. -/
  app : ∀ s, L₂.fibre s →ₗ[ℝ] L₁.fibre s →ₗ[ℝ] L.fibre s
  app_parity : ∀ s x y, L.parity s (app s x y) = app s (L₂.parity s x) (L₁.parity s y)
  app_move : ∀ s, ∀ᶠ t in 𝓝 s, ∀ x y,
    L.move s t (app s x y) = app t (L₂.move s t x) (L₁.move s t y)

/-- The functions with values in a local system with all coefficients replaced by their images under
the grading involution. -/
def conj {L : LocalSystem S} : L.sheaf.sections U →ₗ[ℝ] L.sheaf.sections U where
  toFun x := ⟨fun V l => (functionsSheaf S).parity V.1 (x.1 V l), fun V V' h l => by
    rw [(functionsSheaf S).restrict_parity, x.2.1 V V' h l], fun V => by
      obtain ⟨f, hf⟩ := x.2.2 V
      exact ⟨((functionsSheaf S).parity V.1).comp f,
        funext fun l => congrArg ((functionsSheaf S).parity V.1) (congrFun hf l)⟩⟩
  map_add' x y := Subtype.ext (funext fun V => funext fun l => map_add _ _ _)
  map_smul' c x := Subtype.ext (funext fun V => funext fun l => map_smul _ _ _)

theorem conj_smul {L : LocalSystem S} (a : S.functions U) (x : L.sheaf.sections U) :
    conj (a • x) = (S.functions U).parity a • conj x :=
  Subtype.ext (funext fun V => funext fun l => ((functionsSheaf S).parity_smul _ _ _).trans
    (congrArg (· • (functionsSheaf S).parity _ (x.1 V l)) ((S.restrict V.2).map_parity a).symm))

namespace Mul

variable {A L₂ L₁ L : LocalSystem S} (m : Mul L₂ L₁ L)

/-- The product of flat sections. -/
def onFlat : L₂.FlatSection U →ₗ[ℝ] L₁.FlatSection U →ₗ[ℝ] L.FlatSection U :=
  LinearMap.mk₂ ℝ (fun x y => ⟨fun s => m.app s (x.1 s) (y.1 s), fun s => by
      filter_upwards [x.2 s, y.2 s, continuous_subtype_val.continuousAt.eventually (m.app_move s)]
        with t hx hy hm
      exact (hm _ _).trans (congrArg₂ (fun x y => m.app t x y) hx hy)⟩)
    (fun x x' y => Subtype.ext (funext fun s => LinearMap.map_add₂ (m.app s) _ _ _))
    (fun c x y => Subtype.ext (funext fun s => LinearMap.map_smul₂ (m.app s) c _ _))
    (fun x y y' => Subtype.ext (funext fun s => map_add (m.app s _) _ _))
    fun c x y => Subtype.ext (funext fun s => map_smul (m.app s _) c _)

/-- The composite of a flat form with the product with a flat section. -/
def form : L₂.FlatSection U →ₗ[ℝ] L.FlatForm U →ₗ[ℝ] L₁.FlatForm U :=
  LinearMap.mk₂ ℝ (fun e l => ⟨fun s => (l.1 s).comp (m.app s (e.1 s)), fun s => by
      filter_upwards [e.2 s, l.2 s, continuous_subtype_val.continuousAt.eventually (m.app_move s)]
        with t he hl hm y
      refine Eq.trans ?_ (hl _)
      exact congrArg (l.1 t) ((congrArg (fun x => m.app t x _) he.symm).trans (hm _ _).symm)⟩)
    (fun e e' l => Subtype.ext (funext fun s => LinearMap.ext fun y =>
      (congrArg (l.1 s) (LinearMap.map_add₂ (m.app s) _ _ _)).trans (map_add (l.1 s) _ _)))
    (fun c e l => Subtype.ext (funext fun s => LinearMap.ext fun y =>
      (congrArg (l.1 s) (LinearMap.map_smul₂ (m.app s) _ _ _)).trans (map_smul (l.1 s) _ _)))
    (fun _ _ _ => rfl) fun _ _ _ => rfl

/-- The product with a flat section, coefficient by coefficient. -/
def times : L₂.FlatSection U →ₗ[ℝ] L₁.sheaf.sections U →ₗ[ℝ] L.sheaf.sections U :=
  LinearMap.mk₂ ℝ (fun e x => ⟨fun V l => value V.2 (m.form (e.restrict V.2) l) x,
      fun V V' h l => restrict_value V.2 h _ x, fun V =>
        ⟨((value V.2).flip x).comp (m.form (e.restrict V.2)), rfl⟩⟩)
    (fun e e' x => Subtype.ext (funext fun V => funext fun l => by
      simp only [map_add, LinearMap.add_apply]
      rfl))
    (fun c e x => Subtype.ext (funext fun V => funext fun l => by
      simp only [map_smul, LinearMap.smul_apply]
      rfl))
    (fun _ _ _ => rfl) fun _ _ _ => rfl

theorem continuous_times (e : L₂.FlatSection U) : Continuous (m.times e) :=
  continuous_induced_rng.2 (continuous_pi fun V => continuous_pi fun _ => continuous_value V.2 _)

theorem times_smul (e : L₂.FlatSection U) (a : S.functions U) (x : L₁.sheaf.sections U) :
    m.times e (a • x) = a • m.times e x :=
  rfl

theorem times_flat (e : L₂.FlatSection U) (y : L₁.FlatSection U) :
    m.times e (L₁.flat y) = L.flat (m.onFlat e y) :=
  rfl

theorem parity_times (e : L₂.FlatSection U) (x : L₁.sheaf.sections U) :
    L.sheaf.parity U (m.times e x) = m.times e.flip (L₁.sheaf.parity U x) := by
  refine ext_value fun V h l => congrArg (fun l => (functionsSheaf S).parity V (value h l x)) ?_
  exact Subtype.ext (funext fun s => LinearMap.ext fun y => congrArg (l.1 s) (m.app_parity s _ y))

/-- The product with a flat section, with the sign of exchanging it with the coefficients. -/
def mulFlat : L₂.FlatSection U →ₗ[ℝ] L₁.sheaf.sections U →ₗ[ℝ] L.sheaf.sections U :=
  m.times.comp (FlatSection.part 0) + (m.times.comp (FlatSection.part 1)).compl₂ conj

theorem mulFlat_apply (e : L₂.FlatSection U) (x : L₁.sheaf.sections U) :
    m.mulFlat e x = m.times (e.part 0) x + m.times (e.part 1) (conj x) :=
  rfl

theorem continuous_mulFlat (e : L₂.FlatSection U) : Continuous (m.mulFlat e) := by
  refine ((m.continuous_times _).add ((m.continuous_times _).comp ?_))
  exact continuous_induced_rng.2 (continuous_pi fun V => continuous_pi fun l =>
    ((functionsSheaf S).continuous_parity V.1).comp (L₁.continuous_values V l))

theorem mulFlat_flat (e : L₂.FlatSection U) (y : L₁.FlatSection U) :
    m.mulFlat e (L₁.flat y) = L.flat (m.onFlat e y) := by
  have h : conj (L₁.flat y) = L₁.flat y :=
    Subtype.ext (funext fun _ => funext fun _ => parity_locallyConstant _)
  rw [mulFlat_apply, h, times_flat, times_flat, ← map_add, ← LinearMap.add_apply, ← map_add,
    FlatSection.part_zero_add_part_one]

theorem mulFlat_smul (e : L₂.FlatSection U) (a : S.functions U) (x : L₁.sheaf.sections U) :
    m.mulFlat e (a • x) = evenPart a • m.mulFlat e x + oddComponent a • m.mulFlat e.flip x := by
  have h : evenPart a - oddComponent a = (S.functions U).parity a := by
    rw [evenPart, oddComponent]
    module
  have h' : a • m.times (e.part 0) x =
      evenPart a • m.times (e.part 0) x + oddComponent a • m.times (e.part 0) x := by
    rw [← add_smul, evenPart_add_oddComponent]
  rw [mulFlat_apply, mulFlat_apply, mulFlat_apply, FlatSection.part_flip, FlatSection.part_flip,
    FlatSection.flip_part, FlatSection.flip_part, pow_zero, pow_one, one_smul, neg_smul, one_smul,
    map_neg, LinearMap.neg_apply, conj_smul, times_smul, times_smul, h', ← h, sub_smul, smul_add,
    smul_add, smul_neg]
  abel

theorem parity_mulFlat (e : L₂.FlatSection U) (x : L₁.sheaf.sections U) :
    L.sheaf.parity U (m.mulFlat e x) = m.mulFlat e.flip (L₁.sheaf.parity U x) := by
  rw [mulFlat_apply, map_add, parity_times, parity_times, ← FlatSection.part_flip,
    ← FlatSection.part_flip]
  rfl

/-- The products with a function with values in a local system, as maps of flat sections. -/
def flatMap (x : L₁.sheaf.sections U) : FlatMap (.id S) L₂ L.sheaf U where
  app h (h' : _ ≤ _) := (m.mulFlat.flip (L₁.sheaf.restrict h x)).comp (FlatSection.restrict h')
  natural _ _ _ _ _ _ := rfl

variable (U) in
/-- The product of functions with values in local systems. -/
def mul (y : L₁.sheaf.sections U) : L₂.sheaf.sections U →ₗ[ℝ] L.sheaf.sections U :=
  (m.flatMap y).extend le_rfl (le_refl U)

theorem mul_smul_flat (a : S.functions U) (e : L₂.FlatSection U) (y : L₁.sheaf.sections U) :
    m.mul U y (a • L₂.flat e) = a • m.mulFlat e y := by
  refine ((m.flatMap y).extend_smul le_rfl (le_refl U) a _).trans ?_
  refine congrArg₂ (· • ·) (S.restrict_refl U a) ?_
  exact (m.flatMap y).extend_flat le_rfl (le_refl U) e

theorem restrict_mul (h : V ≤ U) (x : L₂.sheaf.sections U) (y : L₁.sheaf.sections U) :
    L.sheaf.restrict h (m.mul U y x) = m.mul V (L₁.sheaf.restrict h y) (L₂.sheaf.restrict h x) := by
  refine ((m.flatMap y).restrict_extend le_rfl _ h h le_rfl x).trans ?_
  exact FlatMap.extend_congr _ _ _ _ (fun _ hV e => congrArg (m.mulFlat (e.restrict hV))
    (L₁.sheaf.restrict_restrict _ _ y).symm) _

/-- Products are determined by those with multiples of flat sections. -/
theorem ext_mul {F G : ∀ V : Opens S.space, V ≤ U → L₂.sheaf.sections V →ₗ[ℝ] L.sheaf.sections V}
    (hF : ∀ {V V' : Opens S.space} (h : V' ≤ V) (hV : V ≤ U) x,
      L.sheaf.restrict h (F V hV x) = F V' (h.trans hV) (L₂.sheaf.restrict h x))
    (hG : ∀ {V V' : Opens S.space} (h : V' ≤ V) (hV : V ≤ U) x,
      L.sheaf.restrict h (G V hV x) = G V' (h.trans hV) (L₂.sheaf.restrict h x))
    (h : ∀ V hV (a : S.functions V) (e : L₂.FlatSection V),
      F V hV (a • L₂.flat e) = G V hV (a • L₂.flat e)) (x : L₂.sheaf.sections U) :
    F U le_rfl x = G U le_rfl x :=
  ext_flat (f := .id S) (F := fun V hV => (F V hV).toAddMonoidHom)
    (G := fun V hV => (G V hV).toAddMonoidHom) hF hG h x

theorem mul_smul_left (a : S.functions U) (x : L₂.sheaf.sections U) (y : L₁.sheaf.sections U) :
    m.mul U y (a • x) = a • m.mul U y x :=
  ((m.flatMap y).extend_smul le_rfl (le_refl U) a x).trans
    (congrArg (· • m.mul U y x) (S.restrict_refl U a))

theorem mul_add_right (x : L₂.sheaf.sections U) (y y' : L₁.sheaf.sections U) :
    m.mul U (y + y') x = m.mul U y x + m.mul U y' x :=
  ext_mul (F := fun V hV => m.mul V (L₁.sheaf.restrict hV (y + y')))
    (G := fun V hV => m.mul V (L₁.sheaf.restrict hV y) + m.mul V (L₁.sheaf.restrict hV y'))
    (fun _ _ _ => m.restrict_mul _ _ _) (fun _ _ _ => by
      rw [LinearMap.add_apply, map_add, restrict_mul, restrict_mul]
      rfl) (fun _ _ _ _ => by
      rw [LinearMap.add_apply, mul_smul_flat, mul_smul_flat, mul_smul_flat, map_add, map_add,
        smul_add]) x

theorem mul_real_smul (c : ℝ) (x : L₂.sheaf.sections U) (y : L₁.sheaf.sections U) :
    m.mul U (c • y) x = c • m.mul U y x :=
  ext_mul (F := fun V hV => m.mul V (L₁.sheaf.restrict hV (c • y)))
    (G := fun V hV => c • m.mul V (L₁.sheaf.restrict hV y))
    (fun _ _ _ => m.restrict_mul _ _ _) (fun _ _ _ => by
      rw [LinearMap.smul_apply, map_smul, restrict_mul]
      rfl) (fun V _ a _ => by
      rw [LinearMap.smul_apply, mul_smul_flat, mul_smul_flat, map_smul, map_smul, smul_comm]) x

theorem continuous_uncurry_mul :
    Continuous fun p : L₂.sheaf.sections U × L₁.sheaf.sections U => m.mul U p.2 p.1 :=
  FlatMap.continuous_extend (ψ := fun p : L₂.sheaf.sections U × L₁.sheaf.sections U =>
    m.flatMap p.2) (fun h _ _ => (m.continuous_mulFlat _).comp
      ((L₁.sheaf.continuous_restrict h).comp continuous_snd)) continuous_fst le_rfl (le_refl U)

theorem parity_mul (x : L₂.sheaf.sections U) (y : L₁.sheaf.sections U) :
    L.sheaf.parity U (m.mul U y x) = m.mul U (L₁.sheaf.parity U y) (L₂.sheaf.parity U x) :=
  ext_mul (F := fun V hV => (L.sheaf.parity V).comp (m.mul V (L₁.sheaf.restrict hV y)))
    (G := fun V hV => (m.mul V (L₁.sheaf.restrict hV (L₁.sheaf.parity U y))).comp
      (L₂.sheaf.parity V)) (fun _ _ _ => by
      rw [LinearMap.comp_apply, L.sheaf.restrict_parity, restrict_mul]
      rfl) (fun _ _ _ => by
      rw [LinearMap.comp_apply, restrict_mul, L₂.sheaf.restrict_parity]
      rfl) (fun V _ a _ => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, mul_smul_flat, L.sheaf.parity_smul,
        L₂.sheaf.parity_smul, parity_flat, mul_smul_flat, parity_mulFlat,
        L₁.sheaf.restrict_parity]) x

theorem mul_smul_right (a : S.functions U) (x : L₂.sheaf.sections U) (y : L₁.sheaf.sections U) :
    m.mul U (a • y) x =
      evenPart a • m.mul U y x + oddComponent a • m.mul U y (L₂.sheaf.parity U x) := by
  have key := ext_flat (f := .id S) (N := L.sheaf)
    (F := fun V hV => (m.mul V (L₁.sheaf.restrict hV (a • y))).toAddMonoidHom)
    (G := fun V hV =>
      evenPart (S.restrict hV a) • (m.mul V (L₁.sheaf.restrict hV y)).toAddMonoidHom +
        oddComponent (S.restrict hV a) • ((m.mul V (L₁.sheaf.restrict hV y)).comp
          (L₂.sheaf.parity V)).toAddMonoidHom) (fun _ _ _ => m.restrict_mul _ _ _)
    (fun {V V'} h hV x => ?_) (fun V hV b e => ?_) x
  · rw [S.restrict_refl] at key
    exact key
  · refine (map_add (L.sheaf.restrict h) _ _).trans (congrArg₂ (· + ·)
      ((L.sheaf.restrict_smul h _ _).trans (congrArg₂ (· • ·) ?_ (m.restrict_mul h _ _)))
      ((L.sheaf.restrict_smul h _ _).trans
        (congrArg₂ (· • ·) ?_ ((m.restrict_mul h _ _).trans ?_))))
    · exact (restrict_evenPart h _).trans (congrArg evenPart (S.restrict_restrict _ _ a))
    · exact (restrict_oddComponent h _).trans (congrArg oddComponent (S.restrict_restrict _ _ a))
    · exact congrArg _ (L₂.sheaf.restrict_parity h x)
  · change m.mul V (L₁.sheaf.restrict hV (a • y)) (b • L₂.flat e) =
      evenPart (S.restrict hV a) • m.mul V (L₁.sheaf.restrict hV y) (b • L₂.flat e) +
        oddComponent (S.restrict hV a) • m.mul V (L₁.sheaf.restrict hV y)
          (L₂.sheaf.parity V (b • L₂.flat e))
    rw [mul_smul_flat, mul_smul_flat, L₂.sheaf.parity_smul, parity_flat, mul_smul_flat,
      L₁.sheaf.restrict_smul, mulFlat_smul, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
      (S.functions V).even_comm _ b (parity_evenPart _),
      (S.functions V).odd_comm _ ((S.functions V).parity b) (parity_oddComponent _),
      (S.functions V).parity_parity]

/-- The product of functions with values in local systems. -/
def bilinear (m : Mul L₂ L₁ L) : Bilinear L₂.sheaf L₁.sheaf L.sheaf where
  app U := (LinearMap.mk₂ ℝ (fun y x => m.mul U y x) (fun y y' x => m.mul_add_right x y y')
    (fun c y x => m.mul_real_smul c x y) (fun _ _ _ => map_add _ _ _)
      fun _ _ _ => map_smul _ _ _).flip
  continuous _ := m.continuous_uncurry_mul
  natural h x y := (m.restrict_mul h x y).symm
  app_smul_left _ := m.mul_smul_left
  app_smul_right _ := m.mul_smul_right
  app_parity _ := m.parity_mul

theorem bilinear_flat (x : L₂.FlatSection U) (y : L₁.FlatSection U) :
    m.bilinear.app U (L₂.flat x) (L₁.flat y) = L.flat (m.onFlat x y) :=
  ((m.flatMap (L₁.flat y)).extend_flat le_rfl (le_refl U) x).trans (m.mulFlat_flat x y)

end Mul

end FurtherNotions.LocalSystem

end
