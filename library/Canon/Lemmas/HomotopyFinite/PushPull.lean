/-
Push-pull of functions on path components along spans of π-finite spaces.
-/
import Canon.Lemmas.HomotopyFinite.FibrationCardinality

/-!
# Push-pull along spans of π-finite spaces

A span `A ← E → B` whose right leg is a Serre fibration sends a function `f` on the components of
`A` to the function whose value at the component of `y` is the sum, over the components `C` of the
fibre over `y`, of the weight of `C` times the value of `f` below `C`.  The value does not depend on
`y` in its component, spans compose by fibre products, a span whose right leg is bijective on
homotopy groups transports functions, and products of spans give products of values.

## Main results

* `HomotopyFinite.pushPull_mk`: the value at the component of a point.
* `HomotopyFinite.pushPull_fibreProduct`: composition.
* `HomotopyFinite.pushPull_of_isPiBijective`: cylinders.
* `HomotopyFinite.pushPull_prod`: products.
-/

open DeltaGeneratedQuillen Topology
open scoped unitInterval Topology.Homotopy

noncomputable section

namespace HomotopyFinite

/-- The composite of two Serre fibrations is a Serre fibration. -/
theorem isSerreFibration_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : C(X, Y)} {g : C(Y, Z)} (hf : IsSerreFibration f)
    (hg : IsSerreFibration g) : IsSerreFibration (g.comp f) := by
  intro n a H hH
  obtain ⟨G, hG0, hG⟩ := hg n (f.comp a) H hH
  obtain ⟨L, hL0, hL⟩ := hf n a G hG0
  exact ⟨L, hL0, by rw [ContinuousMap.comp_assoc, hL, hG]⟩

variable {E A B : Type*} [TopologicalSpace E] [TopologicalSpace A] [TopologicalSpace B]
  {K : Type*} [Field K]

/-- Push-pull of a function on the components along the span `A ← E → B`. -/
def pushPull (r₀ : C(E, A)) (r₁ : C(E, B)) (f : ZerothHomotopy A → K) : ZerothHomotopy B → K :=
  fun β => weightSum (Fibre r₁ β.out) fun C => f (pi0Map r₀ (pi0Map (fibreIncl r₁ β.out) C))

/-- Weighted sums are additive on finitely many components. -/
theorem weightSum_add [Finite (ZerothHomotopy E)] (φ ψ : ZerothHomotopy E → K) :
    weightSum E (φ + ψ) = weightSum E φ + weightSum E ψ := by
  have := Fintype.ofFinite (ZerothHomotopy E)
  simp only [weightSum_eq_sum, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Weighted sums commute with scalars. -/
theorem weightSum_smul [Finite (ZerothHomotopy E)] (c : K) (φ : ZerothHomotopy E → K) :
    weightSum E (c • φ) = c * weightSum E φ := by
  have := Fintype.ofFinite (ZerothHomotopy E)
  simp only [weightSum_eq_sum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun C _ => mul_left_comm _ _ _

section Basic

variable [CharZero K] {r₀ : C(E, A)} {r₁ : C(E, B)} (hr : IsSerreFibration r₁)
  (hE : HasFiniteTotalHomotopy E) (hB : HasFiniteTotalHomotopy B)
include hr hE hB

/-- **The value at the component of a point** is the sum over the fibre over that point. -/
theorem pushPull_mk (f : ZerothHomotopy A → K) (y : B) :
    pushPull r₀ r₁ f (ZerothHomotopy.mk y) =
      weightSum (Fibre r₁ y) fun C => f (pi0Map r₀ (pi0Map (fibreIncl r₁ y) C)) :=
  weightSum_fibre_eq_of_joined hr hE hB (Quotient.mk_out (s := pathSetoid B) y)
    (fun D => f (pi0Map r₀ D))

open scoped Classical in
/-- The value as a weighted sum over the components of `E` above the component. -/
theorem pushPull_eq_weightSum (f : ZerothHomotopy A → K) (y : B) :
    pushPull r₀ r₁ f (ZerothHomotopy.mk y) = (homotopyWeight B y : K)⁻¹ *
      weightSum E fun D => if pi0Map r₁ D = ZerothHomotopy.mk y then f (pi0Map r₀ D) else 0 :=
  (pushPull_mk hr hE hB f y).trans (weightSum_fibre hr hE hB y fun D => f (pi0Map r₀ D))

omit [CharZero K] in
/-- Push-pull is additive. -/
theorem pushPull_add (f g : ZerothHomotopy A → K) :
    pushPull r₀ r₁ (f + g) = pushPull r₀ r₁ f + pushPull r₀ r₁ g := by
  funext β
  obtain ⟨n, hn⟩ := hasFiniteTotalHomotopy_fibre hr hE hB β.out
  have := hn.finite_zerothHomotopy
  exact weightSum_add _ _

omit [CharZero K] in
/-- Push-pull commutes with scalars. -/
theorem pushPull_smul (c : K) (f : ZerothHomotopy A → K) :
    pushPull r₀ r₁ (c • f) = c • pushPull r₀ r₁ f := by
  funext β
  obtain ⟨n, hn⟩ := hasFiniteTotalHomotopy_fibre hr hE hB β.out
  have := hn.finite_zerothHomotopy
  exact weightSum_smul _ _

/-- **Cylinders**: when the right leg is bijective on all homotopy groups, push-pull transports a
function. -/
theorem pushPull_of_isPiBijective (hbij : IsPiBijective r₁) (f : ZerothHomotopy A → K)
    (D : ZerothHomotopy E) : pushPull r₀ r₁ f (pi0Map r₁ D) = f (pi0Map r₀ D) := by
  classical
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective D
  rw [pi0Map_mk, pi0Map_mk, pushPull_eq_weightSum hr hE hB, weightSum,
    finsum_eq_single _ (ZerothHomotopy.mk x) fun C hC => ?_]
  · simp only [pi0Map_mk, if_true, homotopyWeight_out, homotopyWeight_map hbij]
    rw [← mul_assoc, inv_mul_cancel₀ (Rat.cast_ne_zero.2 (homotopyWeight_pos hE x).ne'), one_mul]
  · rw [if_neg fun h => hC (hbij.1.1 (h.trans (pi0Map_mk r₁ x).symm)), mul_zero]

/-- **Closed manifolds**: over a contractible space, push-pull of a function from a path connected
one is multiplication by the homotopy cardinality. -/
theorem pushPull_of_contractibleSpace [ContractibleSpace B] [PathConnectedSpace A]
    (f : ZerothHomotopy A → K) (y : B) (a : A) :
    pushPull r₀ r₁ f (ZerothHomotopy.mk y) =
      (homotopyCardinality E : K) * f (ZerothHomotopy.mk a) := by
  classical
  obtain ⟨n, hn⟩ := hE
  have := hn.finite_zerothHomotopy
  rw [pushPull_eq_weightSum hr ⟨n, hn⟩ hB, homotopyWeight_of_contractibleSpace, Rat.cast_one,
    inv_one, one_mul, ← weightSum_one (X := E) (K := K), mul_comm (weightSum E _),
    ← weightSum_smul]
  refine congrArg (weightSum E) (funext fun D => ?_)
  rw [if_pos (Subsingleton.elim _ _), Subsingleton.elim (pi0Map r₀ D) (ZerothHomotopy.mk a)]
  simp

omit hr hE hB [CharZero K] in
/-- A homeomorphism over both legs keeps push-pull. -/
theorem pushPull_congr {E' : Type*} [TopologicalSpace E'] (e : E' ≃ₜ E) {r₀' : C(E', A)}
    {r₁' : C(E', B)} (h₀ : ∀ x, r₀' x = r₀ (e x)) (h₁ : ∀ x, r₁' x = r₁ (e x))
    (f : ZerothHomotopy A → K) : pushPull r₀' r₁' f = pushPull r₀ r₁ f := by
  funext β
  refine Eq.trans ?_ (weightSum_comp_pi0Map (isPiBijective_homeomorph
    (e.subtype fun x => by rw [h₁] : Fibre r₁' β.out ≃ₜ Fibre r₁ β.out)) _)
  refine congrArg _ (funext fun C => ?_)
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective C
  exact congrArg f (congrArg ZerothHomotopy.mk (h₀ x.1))

end Basic

section Composition

variable {E' D G : Type*} [TopologicalSpace E'] [TopologicalSpace D] [TopologicalSpace G]
  [CharZero K]

/-- **Composition**: push-pull along the fibre product of two spans is the composite of the two
push-pulls. -/
theorem pushPull_fibreProduct {s₀ : C(E, A)} {s₁ : C(E, B)} {t₀ : C(E', B)} {t₁ : C(E', D)}
    {r₀ : C(G, A)} {r₁ : C(G, D)} (e : G ≃ₜ {z : E' × E // t₀ z.1 = s₁ z.2})
    (h₀ : ∀ g, r₀ g = s₀ (e g).1.2) (h₁ : ∀ g, r₁ g = t₁ (e g).1.1)
    (hs : IsSerreFibration s₁) (ht : IsSerreFibration t₁) (hr : IsSerreFibration r₁)
    (hE : HasFiniteTotalHomotopy E) (hB : HasFiniteTotalHomotopy B)
    (hE' : HasFiniteTotalHomotopy E') (hD : HasFiniteTotalHomotopy D)
    (hG : HasFiniteTotalHomotopy G) (f : ZerothHomotopy A → K) :
    pushPull r₀ r₁ f = pushPull t₀ t₁ (pushPull s₀ s₁ f) := by
  funext δ
  set y := δ.out
  let i : C(Fibre t₁ y, B) := t₀.comp (fibreIncl t₁ y)
  let P := {z : Fibre t₁ y × E // i z.1 = s₁ z.2}
  let q : C(P, Fibre t₁ y) := ⟨fun z => z.1.1, continuous_fst.comp continuous_subtype_val⟩
  have hq : IsSerreFibration q := isSerreFibration_pullback hs i
  let eF : Fibre r₁ y ≃ₜ P :=
    { toFun := fun g => ⟨(⟨(e g.1).1.1, (h₁ g.1).symm.trans g.2⟩, (e g.1).1.2), (e g.1).2⟩
      invFun := fun z => ⟨e.symm ⟨(z.1.1.1, z.1.2), z.2⟩, by
        rw [h₁, e.apply_symm_apply]; exact z.1.1.2⟩
      left_inv := fun g => Subtype.ext (e.symm_apply_apply g.1)
      right_inv := fun z => by
        have h := e.apply_symm_apply ⟨(z.1.1.1, z.1.2), z.2⟩
        exact Subtype.ext (Prod.ext (Subtype.ext (congrArg (fun w => w.1.1) h))
          (congrArg (fun w => w.1.2) h))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hP : HasFiniteTotalHomotopy P :=
    hasFiniteTotalHomotopy_map (isPiBijective_homeomorph eF)
      (hasFiniteTotalHomotopy_fibre hr hG hD y)
  let a : C(P, A) := s₀.comp ⟨fun z => z.1.2, continuous_snd.comp continuous_subtype_val⟩
  have step₁ : pushPull r₀ r₁ f δ = weightSum P fun C => f (pi0Map a C) := by
    refine Eq.trans ?_ (weightSum_comp_pi0Map (isPiBijective_homeomorph eF) _)
    refine congrArg _ (funext fun C => ?_)
    obtain ⟨g, rfl⟩ := ZerothHomotopy.mk_surjective C
    exact congrArg f (congrArg ZerothHomotopy.mk (h₀ g.1))
  rw [step₁, weightSum_total hq hP (hasFiniteTotalHomotopy_fibre ht hE' hD y)]
  refine congrArg (weightSum (Fibre t₁ y)) (funext fun β => ?_)
  obtain ⟨x, hx⟩ : ∃ x, β.out = x := ⟨_, rfl⟩
  rw [show pi0Map t₀ (pi0Map (fibreIncl t₁ y) β) = ZerothHomotopy.mk (i x) by
    rw [← hx]; conv_lhs => rw [← Quotient.out_eq β]
    rfl, pushPull_mk hs hE hB, hx]
  let eQ : Fibre q x ≃ₜ Fibre s₁ (i x) :=
    { toFun := fun z => ⟨z.1.1.2, z.1.2.symm.trans (congrArg i z.2)⟩
      invFun := fun w => ⟨⟨(x, w.1), w.2.symm⟩, rfl⟩
      left_inv := fun z => Subtype.ext (Subtype.ext (Prod.ext z.2.symm rfl))
      right_inv := fun w => rfl
      continuous_toFun := ((continuous_snd.comp continuous_subtype_val).comp
        continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        ((continuous_const.prodMk continuous_subtype_val).subtype_mk _).subtype_mk _ }
  refine Eq.trans ?_ (weightSum_comp_pi0Map (isPiBijective_homeomorph eQ) _)
  refine congrArg _ (funext fun C => ?_)
  obtain ⟨z, rfl⟩ := ZerothHomotopy.mk_surjective C
  rfl

end Composition

section Product

variable {E' A' B' : Type*} [TopologicalSpace E'] [TopologicalSpace A'] [TopologicalSpace B']
  [CharZero K]

/-- The fibre of a product of maps is the product of the fibres. -/
def fibreProdHomeomorph (r₁ : C(E, B)) (r₁' : C(E', B')) (y : B) (y' : B') :
    Fibre (r₁.prodMap r₁') (y, y') ≃ₜ Fibre r₁ y × Fibre r₁' y' where
  toFun z := (⟨z.1.1, congrArg Prod.fst z.2⟩, ⟨z.1.2, congrArg Prod.snd z.2⟩)
  invFun z := ⟨(z.1.1, z.2.1), Prod.ext z.1.2 z.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The product of two Serre fibrations is a Serre fibration. -/
theorem isSerreFibration_prodMap {r₁ : C(E, B)} {r₁' : C(E', B')} (hr : IsSerreFibration r₁)
    (hr' : IsSerreFibration r₁') : IsSerreFibration (r₁.prodMap r₁') := by
  intro n g H hH
  obtain ⟨G, hG0, hG⟩ := hr n (ContinuousMap.fst.comp g) (ContinuousMap.fst.comp H)
    fun c => congrArg Prod.fst (hH c)
  obtain ⟨G', hG0', hG'⟩ := hr' n (ContinuousMap.snd.comp g) (ContinuousMap.snd.comp H)
    fun c => congrArg Prod.snd (hH c)
  exact ⟨G.prodMk G', fun c => Prod.ext (hG0 c) (hG0' c),
    ContinuousMap.ext fun z => Prod.ext (DFunLike.congr_fun hG z) (DFunLike.congr_fun hG' z)⟩

/-- **Products**: push-pull along a product of spans. -/
theorem pushPull_prod {r₀ : C(E, A)} {r₁ : C(E, B)} {r₀' : C(E', A')} {r₁' : C(E', B')}
    (hr : IsSerreFibration r₁) (hr' : IsSerreFibration r₁') (hE : HasFiniteTotalHomotopy E)
    (hB : HasFiniteTotalHomotopy B) (hE' : HasFiniteTotalHomotopy E')
    (hB' : HasFiniteTotalHomotopy B') (f : ZerothHomotopy A → K) (f' : ZerothHomotopy A' → K)
    (y : B) (y' : B') :
    pushPull (r₀.prodMap r₀') (r₁.prodMap r₁')
        (fun C => f (pi0Map ContinuousMap.fst C) * f' (pi0Map ContinuousMap.snd C))
        (ZerothHomotopy.mk (y, y')) =
      pushPull r₀ r₁ f (ZerothHomotopy.mk y) * pushPull r₀' r₁' f' (ZerothHomotopy.mk y') := by
  obtain ⟨m, hm⟩ := hE
  obtain ⟨n, hn⟩ := hE'
  obtain ⟨k, hk⟩ := hB
  obtain ⟨l, hl⟩ := hB'
  have hEE' : HasFiniteTotalHomotopy (E × E') := ⟨max m n, isFiniteGroupoid_prod
    (isFiniteGroupoid_mono hm (le_max_left m n)) (isFiniteGroupoid_mono hn (le_max_right m n))⟩
  have hBB' : HasFiniteTotalHomotopy (B × B') := ⟨max k l, isFiniteGroupoid_prod
    (isFiniteGroupoid_mono hk (le_max_left k l)) (isFiniteGroupoid_mono hl (le_max_right k l))⟩
  have hF := hasFiniteTotalHomotopy_fibre hr ⟨m, hm⟩ ⟨k, hk⟩ y
  have hF' := hasFiniteTotalHomotopy_fibre hr' ⟨n, hn⟩ ⟨l, hl⟩ y'
  rw [pushPull_mk (isSerreFibration_prodMap hr hr') hEE' hBB',
    pushPull_mk hr ⟨m, hm⟩ ⟨k, hk⟩, pushPull_mk hr' ⟨n, hn⟩ ⟨l, hl⟩]
  let φ := fun C => f (pi0Map r₀ (pi0Map (fibreIncl r₁ y) C))
  let φ' := fun C => f' (pi0Map r₀' (pi0Map (fibreIncl r₁' y') C))
  refine Eq.trans ?_ ((weightSum_comp_pi0Map
    (isPiBijective_homeomorph (fibreProdHomeomorph r₁ r₁' y y')) fun C =>
      φ (pi0Map ContinuousMap.fst C) * φ' (pi0Map ContinuousMap.snd C)).trans
    ((weightSum_prod hF hF' fun q => φ q.1 * φ' q.2).trans ?_))
  · refine congrArg _ (funext fun C => ?_)
    obtain ⟨z, rfl⟩ := ZerothHomotopy.mk_surjective C
    rfl
  · obtain ⟨i, hi⟩ := hF
    obtain ⟨j, hj⟩ := hF'
    have := hi.finite_zerothHomotopy
    have := hj.finite_zerothHomotopy
    rw [mul_comm, ← weightSum_smul (weightSum (Fibre r₁' y') φ') φ]
    refine congrArg _ (funext fun C => ?_)
    exact (weightSum_smul (φ C) φ').trans (mul_comm _ _)

end Product

end HomotopyFinite
