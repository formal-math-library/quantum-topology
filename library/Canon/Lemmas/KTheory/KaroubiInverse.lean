import Canon.KTheory.RealK
import Canon.KTheory.TwistedBundle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Inverses in Karoubi's group

Interchanging the two gradations of a triple gives the inverse class: on the double of the bundle
a rotation by real scalars, which commute with linear and with conjugate-linear maps, joins
`(b, a)` to `(a, b)`.

## Main definitions

* `KTheory.TwistedBundle.sum E F`: the direct sum of two twisted bundles.
* `KTheory.TwistedBundle.Gradation.rotated`: a pair of gradations turned by an angle.

## Main results

* `KTheory.KaroubiK.mk_swap`: the reversed triple has the negative class.
* `KTheory.KaroubiK.mk_of_homotopic`: the class is constant if both gradations move.
* `KTheory.KaroubiK.mk_add_mk`: pairs of gradations compose.
-/

noncomputable section

open Bundle Topology

namespace KTheory

/-- Fibrewise linear combinations with continuous coefficients are continuous. -/
theorem continuous_total_lincomb {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (ξ : ComplexVectorBundle X) {f : Y → X} (hf : Continuous f) {c d : Y → ℂ} (hc : Continuous c)
    (hd : Continuous d) {u v : ∀ y, ξ.E (f y)}
    (hu : Continuous fun y => (⟨f y, u y⟩ : TotalSpace ℂ ξ.E))
    (hv : Continuous fun y => (⟨f y, v y⟩ : TotalSpace ℂ ξ.E)) :
    Continuous fun y => (⟨f y, c y • u y + d y • v y⟩ : TotalSpace ℂ ξ.E) := by
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  obtain ⟨F, i₁, i₂, i₃, U, φ, ψ, hU, hy, h₁, -, hφ, hψ⟩ := ξ.locallyTrivial (f y₀)
  have hV : IsOpen (f ⁻¹' U) := hU.preimage hf
  have hφu : ContinuousOn (fun y => φ (f y) (u y)) (f ⁻¹' U) :=
    (continuous_snd.comp_continuousOn hφ).comp hu.continuousOn fun y hy => hy
  have hφv : ContinuousOn (fun y => φ (f y) (v y)) (f ⁻¹' U) :=
    (continuous_snd.comp_continuousOn hφ).comp hv.continuousOn fun y hy => hy
  have h : ContinuousOn (fun y => (⟨f y, c y • u y + d y • v y⟩ : TotalSpace ℂ ξ.E))
      (f ⁻¹' U) := by
    refine (hψ.comp (hf.continuousOn.prodMk
      ((hc.continuousOn.smul hφu).add (hd.continuousOn.smul hφv)))
        fun y hy => ⟨hy, trivial⟩).congr fun y hy => ?_
    show (⟨f y, _⟩ : TotalSpace ℂ ξ.E) = ⟨f y, ψ (f y) (c y • φ (f y) (u y) + d y • φ (f y) (v y))⟩
    rw [map_add, map_smul, map_smul, h₁ _ hy, h₁ _ hy]
  exact h.continuousAt (hV.mem_nhds hy)

namespace TwistedBundle

variable {τ : EquivariantTwist} (E : TwistedBundle τ)

/-- The direct sum of two twisted bundles, the action componentwise. -/
def sum (F : TwistedBundle τ) : TwistedBundle τ where
  bundle := E.bundle.whitneySum F.bundle
  op e {_ _} h :=
    { toFun := fun v => (E.op e h v.1, F.op e h v.2)
      map_add' := fun v w =>
        Prod.ext (map_add (E.op e h) v.1 w.1) (map_add (F.op e h) v.2 w.2)
      map_smul' := fun a v =>
        Prod.ext (LinearMap.map_smulₛₗ (E.op e h) a v.1)
          (LinearMap.map_smulₛₗ (F.op e h) a v.2) }
  op_mul e e' {_ _ _} h h' h'' v :=
    Prod.ext (E.op_mul e e' h h' h'' v.1) (F.op_mul e e' h h' h'' v.2)
  op_inl z {_} h v := Prod.ext (E.op_inl z h v.1) (F.op_inl z h v.2)
  op_lift n {_} h v := Prod.ext (E.op_lift n h v.1) (F.op_lift n h v.2)
  continuous_op e :=
    have hd := RealBundle.sum_isInducing E.bundle F.bundle
    hd.continuous_iff.2 (((E.continuous_op e).comp (continuous_fst.comp hd.continuous)).prodMk
      ((F.continuous_op e).comp (continuous_snd.comp hd.continuous)))

variable {E}

/-- The componentwise gradation of a direct sum. -/
def Gradation.sum (a : E.Gradation) {F : TwistedBundle τ} (b : F.Gradation) :
    (E.sum F).Gradation where
  toFun x := (a.toFun x).prodMap (b.toFun x)
  toFun_toFun x v := Prod.ext (a.toFun_toFun x v.1) (b.toFun_toFun x v.2)
  continuous_toFun :=
    have hd := RealBundle.sum_isInducing E.bundle F.bundle
    hd.continuous_iff.2 ((a.continuous_toFun.comp (continuous_fst.comp hd.continuous)).prodMk
      (b.continuous_toFun.comp (continuous_snd.comp hd.continuous)))
  op_toFun e {_ _} h v := Prod.ext (a.op_toFun e h v.1) (b.op_toFun e h v.2)

/-- Gradations with the same values are equal. -/
theorem Gradation.ext_toFun {η θ : E.Gradation} (h : ∀ x v, η.toFun x v = θ.toFun x v) :
    η = θ := by
  obtain ⟨f, _, _, _⟩ := η
  obtain ⟨g, _, _, _⟩ := θ
  obtain rfl : f = g := funext fun x => LinearMap.ext (h x)
  rfl

/-- A real number is fixed by both signs. -/
theorem signConj_ofReal (s : ℤˣ) (r : ℝ) : signConj s (r : ℂ) = r := by
  unfold signConj
  split_ifs <;> simp

/-- The linear map of the double which applies `a` and `b` in axes turned by an angle. -/
def rotatedMap (a b : E.Gradation) (θ : ℝ) (x : τ.space) :
    E.bundle.E x × E.bundle.E x →ₗ[ℂ] E.bundle.E x × E.bundle.E x :=
  let c : ℂ := (Real.cos θ : ℂ)
  let s : ℂ := (Real.sin θ : ℂ)
  let X : E.bundle.E x × E.bundle.E x →ₗ[ℂ] E.bundle.E x :=
    c • LinearMap.fst ℂ _ _ + s • LinearMap.snd ℂ _ _
  let Y : E.bundle.E x × E.bundle.E x →ₗ[ℂ] E.bundle.E x :=
    (-s) • LinearMap.fst ℂ _ _ + c • LinearMap.snd ℂ _ _
  (c • (a.toFun x).comp X + (-s) • (b.toFun x).comp Y).prod
    (s • (a.toFun x).comp X + c • (b.toFun x).comp Y)

/-- Its values. -/
theorem rotatedMap_apply (a b : E.Gradation) (θ : ℝ) (x : τ.space)
    (v : E.bundle.E x × E.bundle.E x) :
    rotatedMap a b θ x v =
      ((Real.cos θ : ℂ) • a.toFun x ((Real.cos θ : ℂ) • v.1 + (Real.sin θ : ℂ) • v.2) +
          (-(Real.sin θ : ℂ)) • b.toFun x ((-(Real.sin θ : ℂ)) • v.1 + (Real.cos θ : ℂ) • v.2),
        (Real.sin θ : ℂ) • a.toFun x ((Real.cos θ : ℂ) • v.1 + (Real.sin θ : ℂ) • v.2) +
          (Real.cos θ : ℂ) • b.toFun x ((-(Real.sin θ : ℂ)) • v.1 + (Real.cos θ : ℂ) • v.2)) :=
  rfl

/-- The rotated maps depend continuously on the gradations, the angle and the point. -/
theorem continuous_rotatedMap {Y : Type} [TopologicalSpace Y] {a b : Y → E.Gradation} {θ : Y → ℝ}
    (ha : ∀ {q : Y → TotalSpace ℂ E.bundle.E}, Continuous q →
      Continuous fun y => (⟨(q y).proj, (a y).toFun _ (q y).snd⟩ : TotalSpace ℂ E.bundle.E))
    (hb : ∀ {q : Y → TotalSpace ℂ E.bundle.E}, Continuous q →
      Continuous fun y => (⟨(q y).proj, (b y).toFun _ (q y).snd⟩ : TotalSpace ℂ E.bundle.E))
    (hθ : Continuous θ) {p : Y → TotalSpace ℂ (E.sum E).bundle.E} (hp : Continuous p) :
    Continuous fun y => (⟨(p y).proj, rotatedMap (a y) (b y) (θ y) (p y).proj (p y).snd⟩ :
      TotalSpace ℂ (E.sum E).bundle.E) := by
  have hd := RealBundle.sum_isInducing E.bundle E.bundle
  have h₁ : Continuous fun y => (⟨(p y).proj, (p y).snd.1⟩ : TotalSpace ℂ E.bundle.E) :=
    continuous_fst.comp (hd.continuous.comp hp)
  have h₂ : Continuous fun y => (⟨(p y).proj, (p y).snd.2⟩ : TotalSpace ℂ E.bundle.E) :=
    continuous_snd.comp (hd.continuous.comp hp)
  have hf : Continuous fun y => (p y).proj := (E.sum E).bundle.continuous_proj.comp hp
  have hc : Continuous fun y => (Real.cos (θ y) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_cos.comp hθ)
  have hs : Continuous fun y => (Real.sin (θ y) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_sin.comp hθ)
  have hX := ha (continuous_total_lincomb E.bundle hf hc hs h₁ h₂)
  have hY := hb (continuous_total_lincomb E.bundle hf hs.neg hc h₁ h₂)
  exact hd.continuous_iff.2 ((continuous_total_lincomb E.bundle hf hc hs.neg hX hY).prodMk
    (continuous_total_lincomb E.bundle hf hs hc hX hY))

/-- The rotated maps are involutions. -/
theorem rotatedMap_rotatedMap (a b : E.Gradation) (θ : ℝ) (x : τ.space)
    (v : E.bundle.E x × E.bundle.E x) : rotatedMap a b θ x (rotatedMap a b θ x v) = v := by
  have h : (Real.cos θ : ℂ) * Real.cos θ + (Real.sin θ : ℂ) * Real.sin θ = 1 := by
    have := Real.cos_sq_add_sin_sq θ
    exact_mod_cast show Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1 by
      rw [← this]; ring
  simp only [rotatedMap_apply]
  generalize (Real.cos θ : ℂ) = c, (Real.sin θ : ℂ) = s at h ⊢
  set A := a.toFun x (c • v.1 + s • v.2) with hA
  set B := b.toFun x ((-s) • v.1 + c • v.2) with hB
  have eA : c • (c • A + (-s) • B) + s • (s • A + c • B) = A := by
    match_scalars <;> first | linear_combination h | linear_combination -h | ring
  have eB : (-s) • (c • A + (-s) • B) + c • (s • A + c • B) = B := by
    match_scalars <;> first | linear_combination h | linear_combination -h | ring
  rw [eA, eB, hA, hB, a.toFun_toFun, b.toFun_toFun]
  refine Prod.ext ?_ ?_ <;>
    · dsimp only
      match_scalars <;> first | linear_combination h | linear_combination -h | ring

/-- The rotated maps have the parity of the gradations. -/
theorem rotatedMap_op (a b : E.Gradation) (θ : ℝ) (e : τ.extension.carrier) {x y : τ.space}
    (h : y = τ.act (τ.extension.ext.rightHom e) x) (v : E.bundle.E x × E.bundle.E x) :
    (E.op e h (rotatedMap a b θ x v).1, E.op e h (rotatedMap a b θ x v).2) =
      ((τ.paritySign (τ.extension.ext.rightHom e) : ℤ) : ℂ) •
        rotatedMap a b θ y (E.op e h v.1, E.op e h v.2) := by
  simp only [rotatedMap_apply, Prod.smul_mk, map_add, LinearMap.map_smulₛₗ, signConj_ofReal,
    map_neg, map_mul, a.op_toFun, b.op_toFun, smul_add, smul_smul, map_smul, mul_comm]

/-- Two gradations of `E` applied in axes of the double turned by an angle. -/
def Gradation.rotated (a b : E.Gradation) (θ : ℝ) : (E.sum E).Gradation where
  toFun := rotatedMap a b θ
  toFun_toFun := rotatedMap_rotatedMap a b θ
  continuous_toFun := continuous_rotatedMap a.continuous_toFun.comp b.continuous_toFun.comp
    continuous_const continuous_id
  op_toFun := rotatedMap_op a b θ

/-- At the angle `0` the gradations act componentwise. -/
@[simp]
theorem Gradation.rotated_zero (a b : E.Gradation) : a.rotated b 0 = a.sum b :=
  ext_toFun fun x v => (rotatedMap_apply a b 0 x v).trans
    (show _ = (a.toFun x v.1, b.toFun x v.2) by simp)

/-- At a right angle they are interchanged. -/
@[simp]
theorem Gradation.rotated_pi_div_two (a b : E.Gradation) : a.rotated b (Real.pi / 2) = b.sum a :=
  ext_toFun fun x v => (rotatedMap_apply a b _ x v).trans
    (show _ = (b.toFun x v.1, a.toFun x v.2) by simp)

end TwistedBundle

open TwistedBundle

namespace KaroubiK

variable {τ : EquivariantTwist} {E : TwistedBundle τ}

/-- A direct sum of triples has the sum of the classes. -/
theorem mk_of_isDirectSum {P Q R : GradationTriple τ} (h : P.IsDirectSum Q R) :
    mk P = mk Q + mk R := by
  have h0 : (QuotientAddGroup.mk (FreeAbelianGroup.of P - .of Q - .of R) : KaroubiK τ) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure (Or.inl ⟨P, Q, R, h, rfl⟩))
  exact sub_eq_zero.1 ((sub_sub _ _ _).symm.trans h0)

/-- A triple with homotopic gradations has class zero. -/
theorem mk_eq_zero {P : GradationTriple τ} (h : P.Homotopic) : mk P = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure (Or.inr ⟨P, h, rfl⟩))

/-- A triple with equal gradations has class zero. -/
theorem mk_of_eq {P : GradationTriple τ} (h : P.first = P.second) : mk P = 0 :=
  mk_eq_zero ⟨fun _ => P.first, P.first.continuous_toFun.comp continuous_snd, rfl, h⟩

/-- The class of a sum of pairs of gradations. -/
theorem mk_sum (a b : E.Gradation) {F : TwistedBundle τ} (c d : F.Gradation) :
    mk ⟨E.sum F, a.sum c, b.sum d⟩ = mk ⟨E, a, b⟩ + mk ⟨F, c, d⟩ :=
  mk_of_isDirectSum ⟨fun _ => LinearEquiv.refl ℂ _,
    ⟨continuous_id, continuous_id, fun _ _ _ _ _ => rfl⟩, fun _ _ => rfl, fun _ _ => rfl⟩

/-- If `a` and `b` move, the class of `(b 1, a 1)` is the negative of that of `(a 0, b 0)`. -/
theorem mk_add_mk_eq_zero {a b : unitInterval → E.Gradation}
    (ha : Continuous fun p : unitInterval × TotalSpace ℂ E.bundle.E =>
      (⟨p.2.proj, (a p.1).toFun p.2.proj p.2.snd⟩ : TotalSpace ℂ E.bundle.E))
    (hb : Continuous fun p : unitInterval × TotalSpace ℂ E.bundle.E =>
      (⟨p.2.proj, (b p.1).toFun p.2.proj p.2.snd⟩ : TotalSpace ℂ E.bundle.E)) :
    mk ⟨E, a 0, b 0⟩ + mk ⟨E, b 1, a 1⟩ = 0 := by
  have hc := continuous_rotatedMap (Y := unitInterval × TotalSpace ℂ (E.sum E).bundle.E)
    (a := fun p => a p.1) (b := fun p => b (unitInterval.symm p.1))
    (fun hq => ha.comp (continuous_fst.prodMk hq))
    (fun hq => hb.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk hq))
    ((continuous_subtype_val.comp continuous_fst).mul_const (Real.pi / 2)) continuous_snd
  rw [← mk_sum]
  exact mk_eq_zero ⟨fun t => (a t).rotated (b (unitInterval.symm t)) (t * (Real.pi / 2)), hc,
    by simp, by simp⟩

/-- The relations of Karoubi's group give the inverse. -/
theorem mk_swap (P : GradationTriple τ) :
    mk (⟨P.toTwistedBundle, P.second, P.first⟩ : GradationTriple τ) = -mk P :=
  eq_neg_of_add_eq_zero_right (mk_add_mk_eq_zero (a := fun _ => P.first) (b := fun _ => P.second)
    (P.first.continuous_toFun.comp continuous_snd) (P.second.continuous_toFun.comp continuous_snd))

/-- If paths of gradations join the gradations of two triples, the triples have one class. -/
theorem mk_of_homotopic {P Q : GradationTriple τ} (h : ∃ (E : TwistedBundle τ)
    (a b : unitInterval → E.Gradation),
    Continuous (fun p : unitInterval × TotalSpace ℂ E.bundle.E =>
      (⟨p.2.proj, (a p.1).toFun p.2.proj p.2.snd⟩ : TotalSpace ℂ E.bundle.E)) ∧
    Continuous (fun p : unitInterval × TotalSpace ℂ E.bundle.E =>
      (⟨p.2.proj, (b p.1).toFun p.2.proj p.2.snd⟩ : TotalSpace ℂ E.bundle.E)) ∧
    P = ⟨E, a 0, b 0⟩ ∧ Q = ⟨E, a 1, b 1⟩) : mk P = mk Q := by
  obtain ⟨E, a, b, ha, hb, rfl, rfl⟩ := h
  rw [eq_neg_of_add_eq_zero_left (mk_add_mk_eq_zero ha hb), ← mk_swap]

/-- **Gradations compose**: the class of `(a, c)` is the sum of those of `(a, b)` and `(b, c)`. -/
theorem mk_add_mk (E : TwistedBundle τ) (a b c : E.Gradation) :
    mk ⟨E, a, b⟩ + mk ⟨E, b, c⟩ = mk ⟨E, a, c⟩ := by
  have hc := continuous_rotatedMap (Y := unitInterval × TotalSpace ℂ (E.sum E).bundle.E)
    b.continuous_toFun.comp c.continuous_toFun.comp
    ((continuous_subtype_val.comp continuous_fst).mul_const (Real.pi / 2)) continuous_snd
  have h := mk_of_homotopic ⟨E.sum E, fun _ => a.sum b, fun t => b.rotated c (t * (Real.pi / 2)),
    (a.sum b).continuous_toFun.comp continuous_snd, hc, rfl, rfl⟩
  simp only [Set.Icc.coe_zero, Set.Icc.coe_one, zero_mul, one_mul, Gradation.rotated_zero,
    Gradation.rotated_pi_div_two] at h
  rw [← mk_sum, h, mk_sum, mk_of_eq (P := ⟨E, b, b⟩) rfl, add_zero]

end KaroubiK

end KTheory

end
