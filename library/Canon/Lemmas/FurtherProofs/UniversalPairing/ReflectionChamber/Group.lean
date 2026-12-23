/-
The chamber of a discrete representation of an extended right-angled Coxeter group by reflections.
-/
import Canon.Lemmas.GroupTheory.CoxeterExtension.Realisation
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Canon.Lemmas.Hyperbolic.Reflection.HalfPairs
import Canon.Lemmas.Hyperbolic.Reflection.WallTransport
import Canon.Lemmas.FurtherProofs.UniversalPairing.ReflectionChamber.Family
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# The chamber of a reflection representation

Let an extension of a right-angled Coxeter group act discretely and faithfully on hyperbolic
3-space, the generators by reflections in planes.  The planes of all reflections form a family
closed under its reflections.  The elements of the extension that keep its chamber form a subgroup
that meets the Coxeter group in the identity and every coset of it, so the acting group acts on the
chamber.

## Main definitions and results

* `UniversalPairing.IsReflectionRep`, `UniversalPairing.Reflection`.
* `UniversalPairing.IsReflectionRep.exists_family`: the planes of the reflections.
* `UniversalPairing.IsFamilyOf.chamberGroup`: the elements that keep the chamber.
* `UniversalPairing.IsFamilyOf.exists_mem_chamberGroup`,
  `UniversalPairing.IsFamilyOf.eq_of_right_eq`: one in every coset.
-/

open CoxeterExtension Hyperbolic Set Metric

noncomputable section

namespace UniversalPairing

variable {G F : Type*} [Group G] [MulAction G F] {D : SimpleGraph F} {hD : IsInvariant G D}
  {ρ : Ext hD →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- The reflections of the extension: the conjugates of the generators. -/
def Reflection (hD : IsInvariant G D) : Type _ :=
  {z : Ext hD // ∃ e x, z = e * gen hD x * e⁻¹}

namespace Reflection

/-- A generator is a reflection. -/
def ofGen (hD : IsInvariant G D) (x : F) : Reflection hD := ⟨gen hD x, 1, x, by simp⟩

/-- The conjugate of a reflection. -/
def conj (e : Ext hD) (z : Reflection hD) : Reflection hD :=
  ⟨e * z.1 * e⁻¹, by
    obtain ⟨f, x, h⟩ := z.2
    exact ⟨e * f, x, by rw [h, mul_inv_rev]; simp only [mul_assoc]⟩⟩

/-- Conjugating back. -/
theorem conj_conj_inv (e : Ext hD) (z : Reflection hD) : conj e (conj e⁻¹ z) = z :=
  Subtype.ext (by simp [conj, mul_assoc])

/-- Reflections are involutions. -/
theorem mul_self (z : Reflection hD) : z.1 * z.1 = 1 := by
  obtain ⟨e, x, h⟩ := z.2
  rw [h]
  have := gen_mul_self hD x
  calc e * gen hD x * e⁻¹ * (e * gen hD x * e⁻¹) = e * (gen hD x * gen hD x) * e⁻¹ := by group
    _ = 1 := by rw [this]; group

/-- Reflections lie in the Coxeter group. -/
theorem right_eq_one (z : Reflection hD) : z.1.right = 1 := by
  obtain ⟨e, x, h⟩ := z.2
  rw [h]
  simp

/-- A reflection is conjugate to a generator by an element of the Coxeter group. -/
theorem exists_eq_conj (z : Reflection hD) :
    ∃ e x, e.right = 1 ∧ z = conj e (ofGen hD x) := by
  obtain ⟨e, x, h⟩ := z.2
  refine ⟨e * (incl hD e.right)⁻¹, e.right • x, by simp, Subtype.ext ?_⟩
  change z.1 = e * (incl hD e.right)⁻¹ * gen hD (e.right • x) * (e * (incl hD e.right)⁻¹)⁻¹
  rw [h, ← incl_mul_gen_mul_inv]
  group

end Reflection

/-- A discrete faithful representation in which the generators are reflections in planes, and
reflections whose product has finite order commute. -/
structure IsReflectionRep (ρ : Ext hD →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)) : Prop where
  /-- It is faithful. -/
  injective : Function.Injective ρ
  /-- It is discrete. -/
  finite_dist : ∀ p r, {z | dist (ρ z p) p ≤ r}.Finite
  /-- The generators are reflections in planes. -/
  exists_refl : ∀ x, ∃ u : Wall, u.refl = ρ (gen hD x)
  /-- Reflections whose product has finite order commute. -/
  commute : ∀ z z' : Reflection hD, IsOfFinOrder (z.1 * z'.1) → Commute z.1 z'.1

/-- The family consists of the planes of the reflections. -/
def IsFamilyOf (P : ReflectionFamily (Reflection hD))
    (ρ : Ext hD →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)) : Prop :=
  ∀ z, (P.wall z).refl = ρ z.1

namespace IsReflectionRep

variable (h : IsReflectionRep ρ)
include h

/-- Every reflection acts as the reflection in a plane. -/
theorem exists_wall (z : Reflection hD) : ∃ u : Wall, u.refl = ρ z.1 := by
  obtain ⟨e, x, hz⟩ := z.2
  obtain ⟨u, hu⟩ := h.exists_refl x
  obtain ⟨v, hv⟩ := Wall.exists_value_apply_eq (ρ e) u
  exact ⟨v, by rw [← Wall.conj_refl hv, hu, hz, map_mul, map_mul, map_inv]⟩

/-- The extension is countable. -/
theorem countable : Countable (Ext hD) := by
  have : (univ : Set (Ext hD)) = ⋃ n : ℕ, {z | dist (ρ z UpperHalfSpace.basePoint)
      UpperHalfSpace.basePoint ≤ n} := by
    exact (eq_univ_of_forall fun z => mem_iUnion.2 (exists_nat_ge (dist _ _))).symm
  exact countable_univ_iff.1 (this ▸ countable_iUnion fun n => (h.finite_dist _ n).countable)

/-- **The planes of the reflections**, oriented towards a point on none of them. -/
theorem exists_family : ∃ P : ReflectionFamily (Reflection hD), IsFamilyOf P ρ := by
  choose w hw using h.exists_wall
  have := h.countable
  have : Countable (Reflection hD) := Subtype.countable
  obtain ⟨o, ho⟩ : ∃ o, ∀ z, (w z).value o ≠ 0 := by
    have hd : Dense (⋂ z, {p : UpperHalfSpace | (w z).value p ≠ 0}) := by
      refine dense_iInter_of_isOpen
        (fun z => isOpen_ne.preimage (w z).continuous_value) fun z p => ?_
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      by_cases hp : (w z).value p = 0
      · obtain ⟨r, hr, k, hk, δ, hδ, hval⟩ := (w z).exists_step hp hε
        refine ⟨r, ?_, by rwa [dist_comm] at hr ⊢⟩
        show (w z).value r ≠ 0
        rw [hval, hp, Wall.inner_self]
        simp [hk.ne', hδ.ne']
      · exact ⟨p, hp, by rwa [dist_self]⟩
    obtain ⟨o, ho⟩ := hd.nonempty
    exact ⟨o, fun z => mem_iInter.1 ho z⟩
  have hor : ∀ z : Reflection hD, ∃ u : Wall, u.refl = ρ z.1 ∧ 0 < u.value o := fun z => by
    rcases (ho z).lt_or_gt with hn | hp
    · exact ⟨(w z).neg, by rw [Wall.refl_neg, hw], by rw [Wall.value_neg]; linarith⟩
    · exact ⟨w z, hw z, hp⟩
  choose wall hwall hpos using hor
  have hinj : Function.Injective fun z => (wall z).refl := fun z z' e =>
    Subtype.ext (h.injective (by simpa only [hwall] using e))
  refine ⟨⟨wall, o, hpos, hinj, fun z z' hne => ?_, fun R => ?_, fun z z' => ?_⟩, hwall⟩
  · by_contra! hc
    obtain ⟨hc0, hc1⟩ := hc
    obtain ⟨q, hq, hq'⟩ := Wall.exists_value_eq_zero_pair hc1
    have hfix : ρ (z.1 * z'.1) q = q := by
      rw [map_mul, IsometryEquiv.mul_apply, ← hwall, ← hwall, Wall.refl_eq_self hq',
        Wall.refl_eq_self hq]
    have hfin : IsOfFinOrder (z.1 * z'.1) := by
      refine isOfFinOrder_iff_pow_eq_one.2 ?_
      by_contra! hno
      have hinf : ¬ IsOfFinOrder (z.1 * z'.1) := fun hf => by
        obtain ⟨n, hn, hn1⟩ := isOfFinOrder_iff_pow_eq_one.1 hf
        exact hno n hn hn1
      refine infinite_range_of_injective (injective_pow_iff_not_isOfFinOrder.2 hinf)
        ((h.finite_dist q 0).subset ?_)
      rintro _ ⟨n, rfl⟩
      have hn : ρ ((z.1 * z'.1) ^ n) q = q := by
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ, map_mul, IsometryEquiv.mul_apply, hfix, ih]
      exact (dist_eq_zero.2 hn).le
    have hcomm : Commute (wall z).refl (wall z').refl := by
      rw [hwall, hwall]
      exact (h.commute z z' hfin).map ρ
    exact hc0 (Wall.inner_eq_zero_of_commute hcomm fun e => hne (hinj e))
  · have := Wall.finite_near_of_finite_dist wall hinj (Γ := ρ.range)
      (fun z => ⟨z.1, (hwall z).symm⟩) (fun p r => ?_) o R
    · exact this.subset fun z hz => (abs_of_pos (hpos z)).trans_le hz
    · refine ((h.finite_dist p r).image ρ).subset ?_
      rintro _ ⟨⟨z, rfl⟩, hz⟩
      exact ⟨z, hz, rfl⟩
  · refine ⟨z'.conj z.1, ?_⟩
    rw [hwall, hwall, hwall]
    change ρ (z.1 * z'.1 * z.1⁻¹) = _
    rw [map_mul, map_mul, inv_eq_of_mul_eq_one_right z.mul_self]

end IsReflectionRep

namespace IsFamilyOf

variable {P : ReflectionFamily (Reflection hD)} (hP : IsFamilyOf P ρ)
include hP

/-- An element carries the plane of a reflection to that of the conjugate, up to orientation. -/
theorem value_conj_or (e : Ext hD) (z : Reflection hD) :
    (∀ p, (P.wall (z.conj e)).value (ρ e p) = (P.wall z).value p) ∨
      ∀ p, (P.wall (z.conj e)).value (ρ e p) = -(P.wall z).value p := by
  obtain ⟨v, hv⟩ := Wall.exists_value_apply_eq (ρ e) (P.wall z)
  have hr : v.refl = (P.wall (z.conj e)).refl := by
    rw [← Wall.conj_refl hv, hP, hP, ← map_inv, ← map_mul, ← map_mul]
    rfl
  rcases Wall.eq_or_eq_neg_of_refl_eq hr with h | h
  · exact Or.inl fun p => by rw [h, hv]
  · exact Or.inr fun p => by rw [h, Wall.value_neg, hv]

/-- The element keeps the chamber. -/
def Keeps (_ : IsFamilyOf P ρ) (e : Ext hD) : Prop := ∀ z, 0 < (P.wall z).value (ρ e P.base)

/-- An element that keeps the chamber carries planes to planes with their orientation. -/
theorem value_conj {e : Ext hD} (he : hP.Keeps e) (z : Reflection hD) (p : UpperHalfSpace) :
    (P.wall (z.conj e)).value (ρ e p) = (P.wall z).value p := by
  refine (hP.value_conj_or e z).resolve_right (fun h => ?_) p
  have h1 := he (z.conj e)
  rw [h] at h1
  linarith [P.value_base_pos z]

/-- The elements that keep the chamber. -/
def chamberGroup : Subgroup (Ext hD) where
  carrier := {e | hP.Keeps e}
  one_mem' z := by simpa using P.value_base_pos z
  mul_mem' {e e'} he he' z := by
    rw [← z.conj_conj_inv e, map_mul, IsometryEquiv.mul_apply, hP.value_conj he]
    exact he' _
  inv_mem' {e} he z := by
    rw [← hP.value_conj he, ← IsometryEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    exact P.value_base_pos _

/-- Elements that keep the chamber carry simple planes to simple planes. -/
theorem isSimple_conj {e : Ext hD} (he : hP.Keeps e) {z : Reflection hD} (hz : P.IsSimple z) :
    P.IsSimple (z.conj e) := fun j => by
  obtain ⟨p, hp⟩ := hz (j.conj e⁻¹)
  refine ⟨ρ e p, ?_⟩
  rwa [hP.value_conj he, ← j.conj_conj_inv e, hP.value_conj he]

/-- An element of the Coxeter group acts as a product of reflections in simple planes. -/
theorem map_mem_group {e : Ext hD} (he : e.right = 1) : ρ e ∈ P.simpleWalls.group := by
  have h : e = SemidirectProduct.inl e.left := SemidirectProduct.ext rfl he
  rw [h]
  generalize e.left = w
  have hw : w ∈ Subgroup.closure (range D.coxeterMatrix.toCoxeterSystem.simple) := by
    rw [CoxeterSystem.subgroup_closure_range_simple]
    exact Subgroup.mem_top w
  induction hw using Subgroup.closure_induction with
  | one => simp
  | mem x hx =>
    obtain ⟨x, rfl⟩ := hx
    exact hP (Reflection.ofGen hD x) ▸ P.refl_mem _
  | inv x _ hx => rw [map_inv, map_inv]; exact inv_mem hx
  | mul x y _ _ hx hy => rw [map_mul, map_mul]; exact mul_mem hx hy

/-- A product of reflections in simple planes is the action of an element of the Coxeter group. -/
theorem exists_of_mem_group {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hg : g ∈ P.simpleWalls.group) :
    ∃ e : Ext hD, e.right = 1 ∧ ρ e = g := by
  have hle : P.simpleWalls.group ≤ (SemidirectProduct.rightHom (φ := autHom hD)).ker.map ρ := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨z, rfl⟩
    exact ⟨z.1.1, z.1.right_eq_one, (hP z.1).symm⟩
  obtain ⟨e, he, h⟩ := hle hg
  exact ⟨e, he, h⟩

/-- An element of the Coxeter group that keeps the chamber is trivial. -/
theorem eq_one (hρ : Function.Injective ρ) {e : Ext hD} (he : e.right = 1) (hk : hP.Keeps e) :
    e = 1 := by
  have := P.simpleWalls.eq_one_of_apply_mem (hP.map_mem_group he) P.simpleWalls.base_mem_openChamber
    fun z => (hk z.1).le
  exact hρ (by rw [this, map_one])

/-- Elements of one coset that keep the chamber are equal. -/
theorem eq_of_right_eq (hρ : Function.Injective ρ) {e e' : Ext hD} (he : hP.Keeps e)
    (he' : hP.Keeps e') (h : e.right = e'.right) : e = e' :=
  mul_inv_eq_one.1 (hP.eq_one hρ (by simp [h])
    (hP.chamberGroup.mul_mem he (hP.chamberGroup.inv_mem he')))

/-- Every coset of the Coxeter group has an element that keeps the chamber. -/
theorem exists_mem_chamberGroup (hfin : ∀ p r, {z | dist (ρ z p) p ≤ r}.Finite) (g : G) :
    ∃ e : Ext hD, hP.Keeps e ∧ e.right = g := by
  obtain ⟨f, hf, hmem, -⟩ := P.simpleWalls.exists_apply_mem_closedChamber_of_finite
    (fun c R => ((hfin P.base (R + dist c P.base)).image ρ).subset fun f hf => by
      obtain ⟨e, -, rfl⟩ := hP.exists_of_mem_group hf.1
      exact ⟨e, (dist_triangle _ c _).trans (by gcongr; exact hf.2), rfl⟩) (ρ (incl hD g) P.base)
  obtain ⟨e, he, rfl⟩ := hP.exists_of_mem_group hf
  refine ⟨e * incl hD g, fun z => P.value_pos_of_simple (fun i hi => ?_) z, by simp [he]⟩
  have h0 : 0 ≤ (P.wall i).value (ρ (e * incl hD g) P.base) := by
    rw [map_mul]
    exact hmem ⟨i, hi⟩
  refine h0.lt_of_ne' ?_
  rw [← i.conj_conj_inv (e * incl hD g)]
  rcases hP.value_conj_or (e * incl hD g) (i.conj (e * incl hD g)⁻¹) with h | h <;> rw [h]
  · exact (P.value_base_pos _).ne'
  · exact neg_ne_zero.2 (P.value_base_pos _).ne'

end IsFamilyOf

end UniversalPairing

end
