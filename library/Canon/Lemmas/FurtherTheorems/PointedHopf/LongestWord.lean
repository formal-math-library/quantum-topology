import Canon.Lemmas.FurtherTheorems.PointedHopf.CartanType
import Canon.Lemmas.FurtherTheorems.PointedHopf.ComponentRootVector
import Canon.Lemmas.FurtherTheorems.PointedHopf.Components
import Canon.Lemmas.FurtherTheorems.PointedHopf.RootVector

/-!
# The positive components of a longest word

The letters of a longest word in each component are a longest word for that component.  So a
longest word of the whole Weyl group gives the positive components of a datum of finite Cartan type,
whose positive roots are the positions in the word.

## Main definitions

* `FurtherTheorems.PointedHopf.PositiveComponents.ofWord`: the positive components of a longest word.
* `FurtherTheorems.PointedHopf.PositiveComponents.position`: the positive root at a position.

## Main statements

* `FurtherTheorems.PointedHopf.PositiveComponents.position_bijective`.
* `FurtherTheorems.PointedHopf.PositiveComponents.exists_eq_smul_rootVec`: the root vectors.
-/

noncomputable section

open QuantumGroup QuantumGroup.Uq FreeAlgebra GarsideBaxter.FiniteGeneration.Pointed

namespace FurtherTheorems.PointedHopf

/-- Elements of odd order with the same square are equal. -/
theorem eq_of_sq_eq_sq {M : Type*} [Monoid M] {x y : M} (hx : Odd (orderOf x))
    (hy : Odd (orderOf y)) (h : x ^ 2 = y ^ 2) : x = y := by
  obtain ⟨m, hm⟩ := hx.mul hy
  have key : ∀ z : M, z ^ (orderOf x * orderOf y) = 1 → (z ^ 2) ^ (m + 1) = z := fun z hz => by
    rw [← pow_mul, show 2 * (m + 1) = orderOf x * orderOf y + 1 by omega, pow_succ, hz, one_mul]
  rw [← key x (by rw [pow_mul, pow_orderOf_eq_one, one_pow]), h,
    key y (by rw [mul_comm, pow_mul, pow_orderOf_eq_one, one_pow])]

namespace PositiveComponents

variable {k ι Γ : Type*} [Field k] [Fintype ι] [DecidableEq ι] [CommGroup Γ] {D : Datum k Γ ι}

/-- Words that are equal modulo the Serre elements of a component are equal where the Serre
elements vanish. -/
theorem lift_incl_eq {A : Type*} [Ring A] [Algebra k A] (P : PositiveComponents D) {y : ι → A}
    (hy : ∀ u ∈ P.serreRelations, lift k y u = 0) {n : ℕ} {u v : FreeAlgebra k {i // P.comp i = n}}
    (h : (P.part n).proj u = (P.part n).proj v) : lift k y (incl u) = lift k y (incl v) := by
  refine sub_eq_zero.1 ?_
  rw [← map_sub, ← map_sub]
  refine eq_zero_of_serreMk_eq_zero ((lift k y).comp incl).toLinearMap (fun a b i j hij => ?_)
    (show (P.part n).proj (u - v) = 0 by rw [map_sub, h, sub_self])
  have h0 : lift k y (incl (adString (P.part n).q i j ((P.part n).C.serreExp i j))) = 0 := by
    rw [incl_adString (P.q_eq n)]
    exact hy _ ⟨n, i, j, hij, rfl⟩
  simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply, map_mul, h0, mul_zero, zero_mul]

variable [IsAlgClosed k] [CharZero k] {C : CartanDatum ι}
  (h : IsCartanType C fun i => D.χ i (D.g i))
  (hD : ∀ i j, D.χ j (D.g i) * D.χ i (D.g j) = D.χ i (D.g i) ^ C.cartan i j) {w : List ι}
  (hw : C.IsLongestWord w)

include h in
omit [DecidableEq ι] in
/-- The root of unity of a component, which may be empty. -/
theorem exists_component_root (n : ℕ) : ∃ ζ : kˣ, 1 < orderOf ζ ∧ Odd (orderOf ζ) ∧
    ∀ j, component C j = n → orderOf (D.χ j (D.g j)) = orderOf ζ ∧
      D.χ j (D.g j) = ζ ^ (2 * C.d j) := by
  by_cases hn : ∃ i, component C i = n
  · obtain ⟨i, rfl⟩ := hn
    obtain ⟨ζ, hζ, hj⟩ := h.exists_root i
    have h1 : orderOf ζ ≠ 1 := fun e => h.ne_one i (orderOf_eq_one_iff.1 (hζ.symm.trans e))
    have hodd : Odd (orderOf ζ) := hζ ▸ h.odd i
    exact ⟨ζ, by have := hodd.pos; omega, hodd,
      fun j hj' => ⟨(h.orderOf_eq hj').trans hζ.symm, hj j hj'⟩⟩
  · obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k 3
    obtain ⟨ζ, rfl⟩ := hζ.isUnit (by norm_num)
    have e := (IsPrimitiveRoot.coe_units_iff.1 hζ).eq_orderOf
    exact ⟨ζ, e ▸ by norm_num, e ▸ by decide, fun j hj => absurd ⟨j, hj⟩ hn⟩

/-- **The positive components of a longest word.** -/
def ofWord : PositiveComponents D where
  comp := component C
  part n :=
    { C := restrictCartan C fun i => component C i = n
      finite := isFiniteType_restrictCartan C _ h.semisimple.1
      ζ := (exists_component_root h n).choose
      l := orderOf (exists_component_root h n).choose
      one_lt := (exists_component_root h n).choose_spec.1
      odd := (exists_component_root h n).choose_spec.2.1
      coprime := fun i => by
        rw [← ((exists_component_root h n).choose_spec.2.2 i i.2).1]
        exact h.coprime_d rfl
      primitive := IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf _)
      isolated := fun h3 a b hab m hma hmb => h.isolated a b
        (((exists_component_root h n).choose_spec.2.2 a a.2).1.trans h3) hab m
        (Subtype.coe_injective.ne hma) (Subtype.coe_injective.ne hmb)
      w := subword (fun i => component C i = n) w
      longest := isLongestWord_subword cartan_eq_zero_of_component hw
      q := fun a b => D.braiding a b
      diag := fun i => by
        have e := ((exists_component_root h n).choose_spec.2.2 i i.2).2
        rw [← Units.val_pow_eq_pow_val]
        exact congrArg Units.val e
      edge := fun a b => by
        have e := congrArg Units.val (hD a b)
        rw [Units.val_mul, Units.val_zpow_eq_zpow_val] at e
        exact e }
  q_eq _ _ _ := rfl
  edge a b hab := by
    have e := hD a b
    rw [GarsideBaxter.FiniteGeneration.Pointed.cartan_eq_zero_of_component_ne hab, zpow_zero] at e
    exact congrArg Units.val e

/-- The positive root at a position of the word. -/
def position (r : Fin w.length) : (ofWord h hD hw).Position :=
  ⟨⟨component C (w.get r), (ofWord h hD hw).comp_lt_bound _⟩,
    subPos (p := fun i => component C i = component C (w.get r)) r rfl⟩

/-- The positive root at a position whose letter lies in a given component. -/
theorem position_eq {r : Fin w.length} {n : ℕ} (hr : component C (w.get r) = n) :
    position h hD hw r = ⟨⟨n, hr ▸ (ofWord h hD hw).comp_lt_bound _⟩,
      subPos (p := fun i => component C i = n) r hr⟩ := by
  subst hr
  rfl

/-- **The positive roots are the positions of the word.** -/
theorem position_bijective : Function.Bijective (position h hD hw) := by
  refine ⟨fun r r' e => ?_, fun s => ?_⟩
  · have h1 : component C (w.get r) = component C (w.get r') := congrArg (fun s => (s.1 : ℕ)) e
    rw [position_eq h hD hw h1] at e
    exact subPos_inj (eq_of_heq (Sigma.mk.inj e).2)
  · obtain ⟨⟨n, hn⟩, s⟩ := s
    obtain ⟨r, hr, e⟩ := exists_subPos_eq (p := fun i => component C i = n) (w := w) s
    exact ⟨r, (position_eq h hD hw hr).trans (by rw [e])⟩

/-- The powers of the root vectors are those of the orders of the diagonal entries. -/
theorem l_position (r : Fin w.length) : ((ofWord h hD hw).part (position h hD hw r).1).l =
    orderOf (D.χ (w.get r) (D.g (w.get r))) :=
  ((exists_component_root h _).choose_spec.2.2 _ rfl).1.symm

/-- The root at a position of the word is the one of the component. -/
theorem wordRoot_eq_rootDegree (r : Fin w.length)
    (i : {i // component C i = component C (w.get r)}) :
    C.wordRoot w r i = (((ofWord h hD hw).part (component C (w.get r))).rootDegree
      (subPos (p := fun i => component C i = component C (w.get r)) r rfl) i : ℤ) := by
  refine Eq.trans ?_ (PositiveDatum.cast_rootDegree _ _ i).symm
  rw [wordRoot_eq_mapDomain (p := fun i => component C i = component C (w.get r))
    cartan_eq_zero_of_component r rfl]
  exact Finsupp.mapDomain_apply Subtype.val_injective _ _

variable {ζ : kˣ} (hodd : Odd (orderOf ζ)) {r : Fin w.length}
  (hζ : ∀ j, C.component j = C.component (w.get r) → D.χ j (D.g j) = ζ ^ (2 * C.d j))
include hodd hζ

/-- The root of unity of a component is determined by the diagonal entries. -/
theorem ofWord_ζ : ((ofWord h hD hw).part (component C (w.get r))).ζ = ζ := by
  obtain ⟨j, hj, hd⟩ := exists_d_eq_one h.semisimple.2 (w.get r)
  have h1 := (exists_component_root h (component C (w.get r))).choose_spec
  refine eq_of_sq_eq_sq h1.2.1 hodd ?_
  have h2 := (h1.2.2 j hj).2
  have h3 := hζ j (component_eq_component_iff.1 hj)
  rw [hd] at h2 h3
  exact h2.symm.trans h3

/-- **The root vectors of a longest word.**  The homogeneous elements that a twist carries to the
root vector of `U_ζ` at a position of the word are equal to the root vector of this position up to
one scalar, modulo the Serre elements. -/
theorem exists_eq_smul_rootVec {δ : ι → ι → k} (hδ0 : ∀ a b, δ a b ≠ 0)
    (hδ : ∀ a b, C.component a = C.component (w.get r) → C.component b = C.component (w.get r) →
      baseBraiding C ζ a b * δ a b = D.braiding a b * δ b a) :
    ∃ c : kˣ, ∀ x ∈ freePiece k (C.wordRoot w r),
      toSpec C ζ (twist δ x) = deConciniKacSpecialization.posRootVector k C ζ w r →
      ∀ {A : Type*} [Ring A] [Algebra k A] (y : ι → A),
        (∀ u ∈ (ofWord h hD hw).serreRelations, lift k y u = 0) →
          lift k y x = (c : k) • lift k y ((ofWord h hD hw).rootVec (position h hD hw r)) := by
  have e := ofWord_ζ h hD hw hodd hζ
  subst e
  let P := (ofWord h hD hw).part (component C (w.get r))
  let s : Fin P.w.length := subPos (p := fun i => component C i = component C (w.get r)) r rfl
  obtain ⟨c, hc⟩ := exists_proj_eq_smul P (δ := fun a b => δ a b) (fun a b => hδ0 a b)
    (fun a b => hδ a b (component_eq_component_iff.1 a.2) (component_eq_component_iff.1 b.2)) s
  refine ⟨c, fun x hx hx' _ _ _ y hy => ?_⟩
  obtain ⟨u, hu, rfl⟩ := exists_incl_eq (p := fun i => component C i = component C (w.get r))
    (fun i hi => of_not_not fun h0 => hi (component_of_wordRoot_ne_zero h0)) hx
  rw [twist_incl, toSpec_incl_eq_posRootVector_iff cartan_eq_zero_of_component _ _ r rfl] at hx'
  have h1 := hc u (funext (wordRoot_eq_rootDegree h hD hw r) ▸ hu) hx'
  rw [← map_smul] at h1 ⊢
  refine ((ofWord h hD hw).lift_incl_eq hy h1).trans ?_
  rw [map_smul]
  rfl

end PositiveComponents

end FurtherTheorems.PointedHopf
