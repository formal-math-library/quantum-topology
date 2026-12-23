import Canon.Lemmas.FurtherNotions.FermionTwist.Descent
import Canon.Lemmas.FurtherNotions.FermionTwist.FibreSum
import Canon.Lemmas.FurtherNotions.FermionTwist.Sides
import Canon.Lemmas.FurtherNotions.FermionTwist.Spinors
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# The pairing of spinors on an object

## Main definitions

* `FurtherNotions.pairing Y s`: the pairing of spinors on the core of an object.
-/

open TopologicalSpace Set Filter Topology Supermanifold

noncomputable section

namespace FurtherNotions

variable {S S' : Supermanifold.{0}} {f : Supermanifold.Hom S' S}

/-- The spinors on the core of an object over a parameter. -/
abbrev ObjectSpinors (Y : LineObject S) (s : S.space) : Type :=
  Spinors Y.toLineFamily (range Y.incl) s

theorem isLocalHomeomorph_range_incl (Y : LineObject S) :
    IsLocalHomeomorph fun y : range Y.incl => Y.proj y.1 := by
  let e := Y.isEmbedding_incl.1.toHomeomorph
  refine (congrArg IsLocalHomeomorph (funext fun y => ?_)).mp
    (Y.isLocalHomeomorph_core.comp e.symm.isLocalHomeomorph)
  exact congrArg (fun x : range Y.incl => Y.proj x.1) (e.apply_symm_apply y)

instance (Y : LineObject S) (s : S.space) :
    DiscreteTopology {y : range Y.incl // Y.proj y.1 = s} :=
  (IsDiscrete.of_openPartialHomeomorph _ subset_rfl fun y _ =>
    (isLocalHomeomorph_range_incl Y y).imp fun _ h => ⟨h.1, h.2.symm⟩).1

instance (Y : LineObject S) (s : S.space) : Fintype {y : range Y.incl // Y.proj y.1 = s} :=
  have := finite_of_compact_of_discrete (X := {y : range Y.incl // Y.proj y.1 = s})
  .ofFinite _

/-- Every function on the points of the core of an object over a parameter is a spinor. -/
theorem exists_objectSpinor (Y : LineObject S) (s : S.space)
    (v : {y : range Y.incl // Y.proj y.1 = s} → ℝ) : ∃ a : ObjectSpinors Y s, a.1 = v := by
  refine ⟨⟨v, fun x => ?_⟩, rfl⟩
  rw [nhds_discrete, eventually_pure, SignSystem.sign_self, one_smul]

/-- The pairing of spinors on the core of an object. -/
def pairing (Y : LineObject S) (s : S.space) : LinearMap.BilinForm ℝ (ObjectSpinors Y s) :=
  LinearMap.mk₂ ℝ (fun a b => ∑ y, sideSign Y y.1 • (a.1 y * b.1 y))
    (fun a a' b => by simp [add_mul, Finset.sum_add_distrib])
    (fun c a b => by simp [mul_assoc, Finset.mul_sum, mul_smul_comm])
    (fun a b b' => by simp [mul_add, Finset.sum_add_distrib])
    (fun c a b => by simp [mul_left_comm, Finset.mul_sum, mul_smul_comm])

theorem pairing_apply (Y : LineObject S) (s : S.space) (a b : ObjectSpinors Y s) :
    pairing Y s a b = ∑ y, sideSign Y y.1 • (a.1 y * b.1 y) := rfl

theorem isSymm_pairing (Y : LineObject S) (s : S.space) : (pairing Y s).IsSymm :=
  ⟨fun a b => Finset.sum_congr rfl fun y _ => by rw [mul_comm]⟩

theorem nondegenerate_pairing (Y : LineObject S) (s : S.space) : (pairing Y s).Nondegenerate := by
  classical
  refine (isSymm_pairing Y s).isRefl.nondegenerate_iff_separatingLeft.2 fun a ha =>
    Subtype.ext (funext fun y => ?_)
  obtain ⟨b, hb⟩ := exists_objectSpinor Y s (Pi.single y 1)
  simpa [pairing, hb, Pi.single_apply, smul_eq_zero_iff_eq] using ha b

/-- The sign of the positive side is locally constant on the core. -/
theorem eventually_sideSign_eq (Y : LineObject S) (y : range Y.incl) :
    ∀ᶠ z in 𝓝 y, sideSign Y z = sideSign Y y := by
  let c := nearChart Y.toLineFamily y.1
  have hc : c ∈ Y.atlas := nearChart_mem _ _
  have hy : y.1 ∈ c.domain := mem_nearChart _ _
  filter_upwards [continuous_subtype_val.continuousAt.eventually
      (eventually_eventually_nhds.2 (eventually_mem_side_iff Y y hc hy)),
    continuous_subtype_val.continuousAt.eventually (c.domain.2.mem_nhds hy)] with z hz hzc
  obtain ⟨w, ⟨⟨h, h'⟩, hw⟩, hwp⟩ := mem_closure_iff_nhds.1 (Y.core_subset_closure z.2).1 _
    (inter_mem (hz.and (eventually_mem_side_iff Y z hc hzc)) (c.domain.2.mem_nhds hzc))
  have h := (h hw).1.1 hwp
  have h' := (h' hw).1.1 hwp
  rcases Int.units_eq_one_or (sideSign Y z) with e | e <;>
    rcases Int.units_eq_one_or (sideSign Y y) with e' | e' <;> rw [e, e'] <;> rw [e'] at h <;>
    rw [e] at h' <;> simp at h h' <;> linarith

theorem eventually_pairing_move (Y : LineObject S) (s : S.space) : ∀ᶠ t in 𝓝 s, ∀ a b,
    pairing Y t (moveSpinors _ _ s t a) (moveSpinors _ _ s t b) = pairing Y s a b := by
  have hs : Finite ((fun y : range Y.incl => Y.proj y.1) ⁻¹' {s}) :=
    inferInstanceAs (Finite {y : range Y.incl // Y.proj y.1 = s})
  have hq := IsClosedMap.isEvenlyCovered_of_openPartialHomeomorph
    (IsFibrewiseCompact.isProperMap (Y := Y.toLineFamily) (A := range Y.incl)).isClosedMap
    hs fun y _ => (isLocalHomeomorph_range_incl Y y).imp fun _ h => ⟨h.1, h.2.symm⟩
  have key (a b : ObjectSpinors Y s) : ∀ᶠ t in 𝓝 s,
      pairing Y t (moveSpinors _ _ s t a) (moveSpinors _ _ s t b) = pairing Y s a b := by
    let g (y : range Y.incl) : ℝ := sideSign Y y • ((moveSpinors _ _ s (Y.proj y.1) a).1 ⟨y, rfl⟩ *
      (moveSpinors _ _ s (Y.proj y.1) b).1 ⟨y, rfl⟩)
    have hg (t : S.space) : ∑ y : {y : range Y.incl // Y.proj y.1 = t}, g y.1 =
        pairing Y t (moveSpinors _ _ s t a) (moveSpinors _ _ s t b) :=
      Finset.sum_congr rfl fun ⟨y, hy⟩ _ => by
        subst hy
        rfl
    have hg' (y : range Y.incl) (hy : Y.proj y.1 = s) : ∀ᶠ z in 𝓝 y, g z = g y := by
      subst hy
      filter_upwards [eventually_sideSign_eq Y y, isFlatAt_move _ a ⟨y, rfl⟩,
        isFlatAt_move _ b ⟨y, rfl⟩] with z h₁ h₂ h₃
      simp only [g, h₁, h₂, h₃, smul_mul_smul_comm, Int.units_mul_self, one_smul]
    filter_upwards [hq.eventually_sum_eq hg'] with t ht
    rw [← hg, ht, hg, moveSpinors_self]
    rfl
  let e := Module.finBasis ℝ (ObjectSpinors Y s)
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => key (e i) (e j)] with t ht
  exact LinearMap.congr_fun₂ (LinearMap.BilinForm.ext_basis (B := (pairing Y t).compl₁₂
    (moveSpinors _ _ s t) (moveSpinors _ _ s t)) e ht)

/-- The pullback of spinors along a map of objects. -/
abbrev pullObject {Y' : LineObject S'} {Y : LineObject S} (φ : LineObject.Map f Y' Y)
    (t : S'.space) : ObjectSpinors Y (f t) →ₗ[ℝ] ObjectSpinors Y' t :=
  pullSpinors φ.isIsometric t

section Map

variable {Y' : LineObject S'} {Y : LineObject S} {φ : LineObject.Map f Y' Y}

theorem bijective_pullObject (h : φ.IsFibrewise) (t : S'.space) :
    Function.Bijective (pullObject φ t) :=
  SignSystem.bijective_pull _ _ (h t)

variable (φ) in
/-- The map of the points of the cores over a parameter. -/
def onFiber (t : S'.space) (y : {y : range Y'.incl // Y'.proj y.1 = t}) :
    {y : range Y.incl // Y.proj y.1 = f t} :=
  ⟨φ.germ.toFun y.1, (φ.proj_toFun y.1).trans (congrArg f y.2)⟩

theorem pairing_pullObject_eq_sum (t : S'.space) (a b : ObjectSpinors Y (f t)) :
    pairing Y' t (pullObject φ t a) (pullObject φ t b) =
      ∑ y, sideSign Y (onFiber φ t y).1 • (a.1 (onFiber φ t y) * b.1 (onFiber φ t y)) := by
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [pullSpinors_apply, pullSpinors_apply, smul_mul_smul_comm, Int.units_mul_self, one_smul,
    ← sideSign_eq φ]
  rfl

theorem pairing_pullObject (h : φ.IsFibrewise) (t : S'.space) (a b : ObjectSpinors Y (f t)) :
    pairing Y' t (pullObject φ t a) (pullObject φ t b) = pairing Y (f t) a b := by
  have hi : Function.Bijective (onFiber φ t) := by
    refine ⟨fun x y e => Subtype.ext ((h t).injOn x.2 y.2 (congrArg Subtype.val e)), fun y => ?_⟩
    obtain ⟨x, hx, e⟩ := (h t).surjOn y.2
    exact ⟨⟨x, hx⟩, Subtype.ext e⟩
  rw [pairing_pullObject_eq_sum, pairing_apply, ← hi.sum_comp]

end Map

section Union

variable {Y Z W : LineObject S} {φ : LineObject.Map (.id S) Y W} {ψ : LineObject.Map (.id S) Z W}

/-- Spinors on two objects are restrictions of a unique spinor on the disjoint union. -/
theorem existsUnique_objectUnion (w : φ.IsUnion ψ) (s : S.space) (a : ObjectSpinors Y s)
    (b : ObjectSpinors Z s) :
    ∃! h : ObjectSpinors W s, pullObject φ s h = a ∧ pullObject ψ s h = b :=
  SignSystem.existsUnique_pull_of_union _ _ _ _ (fun _ _ h => h) w b a

theorem pairing_union (w : φ.IsUnion ψ) (s : S.space) (a b : ObjectSpinors W s) :
    pairing W s a b = pairing Y s (pullObject φ s a) (pullObject φ s b) +
      pairing Z s (pullObject ψ s a) (pullObject ψ s b) := by
  have hi : Function.Bijective (Sum.elim (onFiber φ s) (onFiber ψ s)) := by
    have e : Subtype.val ∘ Sum.elim (onFiber φ s) (onFiber ψ s) =
        Sum.elim φ.germ.toFun ψ.germ.toFun ∘ Sum.map Subtype.val Subtype.val :=
      funext (Sum.rec (fun _ => rfl) fun _ => rfl)
    refine ⟨.of_comp (f := Subtype.val) (e ▸ w.1.comp
      (Subtype.val_injective.sumMap Subtype.val_injective)), fun y => ?_⟩
    obtain ⟨x | x, hx⟩ := w.2 y.1
    · exact ⟨.inl ⟨x, (φ.proj_toFun x).symm.trans ((congrArg (W.proj ·.1) hx).trans y.2)⟩,
        Subtype.ext hx⟩
    · exact ⟨.inr ⟨x, (ψ.proj_toFun x).symm.trans ((congrArg (W.proj ·.1) hx).trans y.2)⟩,
        Subtype.ext hx⟩
  let F (y : {y : range W.incl // W.proj y.1 = s}) : ℝ := sideSign W y.1 • (a.1 y * b.1 y)
  calc
    pairing W s a b = ∑ x, F (Sum.elim (onFiber φ s) (onFiber ψ s) x) := (hi.sum_comp F).symm
    _ = ∑ y, F (onFiber φ s y) + ∑ y, F (onFiber ψ s y) := Fintype.sum_sum_type _
    _ = _ := congrArg₂ (· + ·) (pairing_pullObject_eq_sum (φ := φ) s a b).symm
      (pairing_pullObject_eq_sum (φ := ψ) s a b).symm

end Union

end FurtherNotions

end
