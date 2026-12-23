/-
The orbit space of the reflection group with the right-angled chamber: the subgroup of index
eight acts freely, has finite covolume, and its orbit space is covered by eight closed copies of
the chamber.
-/
import Canon.Lemmas.Hyperbolic.Borromean.Chamber
import Canon.Lemmas.Hyperbolic.Borromean.Discrete
import Canon.Lemmas.Hyperbolic.Borromean.Reduction
import Canon.Lemmas.Hyperbolic.Borromean.Strict
import Canon.Lemmas.Hyperbolic.Borromean.Volume
import Canon.Lemmas.Hyperbolic.HalfSpaceIsometry
import Canon.Hyperbolic.Manifold

/-!
# The orbit space of the index eight subgroup of the right-angled reflection group

The elements of the reflection group `Hyperbolic.Borromean.labelled` whose sign vector is trivial
form the group `Hyperbolic.Borromean.group`.  From the facts that every orbit of the reflection
group meets the chamber, that the chamber is a strict fundamental domain, that the group is
discrete and that the chamber has finite volume, this file deduces:

* `Hyperbolic.Borromean.eq_one_of_mem_group_of_apply_eq`: only the identity of `group` has a
  fixed point;
* `Hyperbolic.Borromean.exists_measurableSet_volume_lt_top`: a measurable set of finite volume
  meets every orbit of `group`;
* `Hyperbolic.Borromean.exists_closed_cover_orbit`: the orbit space of `group` is the union of
  eight closed images of the chamber, one for each sign vector, and two of them are glued along
  the walls whose colours are the places where the sign vectors differ.
-/

open Matrix Complex Metric ComplexConjugate

noncomputable section

namespace Hyperbolic

namespace Borromean

open UpperHalfSpace

/-- Each reflection, recorded with the sign vector of its colour, lies in the labelled group. -/
private theorem refl_sign_mem_labelled (f : Fin 6) : (refl f, sign (colour f)) ∈ labelled :=
  Subgroup.subset_closure ⟨f, rfl⟩

/-- If the sign vectors of two elements of the labelled group multiply to the trivial vector,
then the product of their isometries lies in the group. -/
private theorem mul_mem_group {x y : (UpperHalfSpace ≃ᵢ UpperHalfSpace) × (Fin 3 → ℤˣ)}
    (hx : x ∈ labelled) (hy : y ∈ labelled) (h : x.2 * y.2 = 1) : x.1 * y.1 ∈ group := by
  have hxy := labelled.mul_mem hx hy
  have e : x * y = (x.1 * y.1, 1) := Prod.ext rfl h
  rw [e] at hxy
  exact hxy

/-- A vector of three signs is the product, over the places where it is not `1`, of the vectors
with a single `-1`. -/
private theorem eq_mul_sign (δ : Fin 3 → ℤˣ) :
    δ = (if δ 0 = 1 then 1 else sign 0) * (if δ 1 = 1 then 1 else sign 1) *
      (if δ 2 = 1 then 1 else sign 2) := by
  funext i
  rcases Int.units_eq_one_or (δ 0) with h0 | h0 <;>
    rcases Int.units_eq_one_or (δ 1) with h1 | h1 <;>
    rcases Int.units_eq_one_or (δ 2) with h2 | h2 <;>
    fin_cases i <;> simp [sign, h0, h1, h2]

/-- If a point lies on a wall of colour `i` for every place `i` where the sign vector `δ` is not
`1`, then some element of the labelled group fixes the point and has sign vector `δ`. -/
private theorem exists_mem_labelled_apply_eq_self {p : UpperHalfSpace} {δ : Fin 3 → ℤˣ}
    (h : ∀ i, δ i ≠ 1 → p ∈ wall i) : ∃ z ∈ labelled, z.1 p = p ∧ z.2 = δ := by
  have key : ∀ i : Fin 3, ∃ z ∈ labelled, z.1 p = p ∧ z.2 = if δ i = 1 then 1 else sign i := by
    intro i
    by_cases hi : δ i = 1
    · exact ⟨1, labelled.one_mem, rfl, by rw [if_pos hi]; rfl⟩
    · obtain ⟨f, hf, hpf⟩ := h i hi
      refine ⟨(refl f, sign (colour f)), refl_sign_mem_labelled f, refl_apply_of_mem_wallOf hpf, ?_⟩
      rw [if_neg hi, hf]
  obtain ⟨z0, hz0, hp0, hs0⟩ := key 0
  obtain ⟨z1, hz1, hp1, hs1⟩ := key 1
  obtain ⟨z2, hz2, hp2, hs2⟩ := key 2
  refine ⟨z0 * z1 * z2, labelled.mul_mem (labelled.mul_mem hz0 hz1) hz2, ?_, ?_⟩
  · change z0.1 (z1.1 (z2.1 p)) = p
    rw [hp2, hp1, hp0]
  · change z0.2 * z1.2 * z2.2 = δ
    rw [hs0, hs1, hs2]
    exact (eq_mul_sign δ).symm

/-- The point `(0, 1)` lies on a wall of each colour. -/
private theorem basePoint_mem_wall (i : Fin 3) : basePoint ∈ wall i := by
  fin_cases i
  · refine ⟨4, rfl, ?_⟩
    change normSq basePoint.z + basePoint.t ^ 2 = 1
    rw [basePoint_z, basePoint_t]
    simp
  · refine ⟨2, rfl, ?_⟩
    change basePoint.z.im = 0
    rw [basePoint_z]
    rfl
  · refine ⟨0, rfl, ?_⟩
    change basePoint.z.re = 0
    rw [basePoint_z]
    rfl

/-- Every vector of three signs is the sign vector of an element of the labelled group. -/
private theorem exists_mem_labelled_snd_eq (ε : Fin 3 → ℤˣ) : ∃ x ∈ labelled, x.2 = ε := by
  obtain ⟨z, hz, -, h⟩ :=
    exists_mem_labelled_apply_eq_self (δ := ε) fun i _ => basePoint_mem_wall i
  exact ⟨z, hz, h⟩

/-- Two points of hyperbolic 3-space have the same image in the orbit space of the group exactly
when an element of the group carries the second to the first. -/
private theorem mk_eq_mk_iff (a b : UpperHalfSpace) :
    (Quotient.mk'' a : MulAction.orbitRel.Quotient group UpperHalfSpace) = Quotient.mk'' b ↔
      ∃ γ ∈ group, γ b = a := by
  rw [Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨γ, h⟩
    exact ⟨γ.1, γ.2, h⟩
  · rintro ⟨γ, hγ, h⟩
    exact ⟨⟨γ, hγ⟩, h⟩

/-- Only the identity of the group has a fixed point in hyperbolic 3-space. -/
theorem eq_one_of_mem_group_of_apply_eq {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hg : g ∈ group)
    {p : UpperHalfSpace} (h : g p = p) : g = 1 := by
  obtain ⟨x, hx, hxp⟩ := exists_mem_labelled_apply_mem_chamber p
  have hy : x * (g, 1) * x⁻¹ ∈ labelled :=
    labelled.mul_mem (labelled.mul_mem hx hg) (labelled.inv_mem hx)
  have hfix : (x * (g, 1) * x⁻¹).1 (x.1 p) = x.1 p := by
    change x.1 (g (x.1⁻¹ (x.1 p))) = x.1 p
    rw [IsometryEquiv.inv_apply_self, h]
  have h2 : (x * (g, 1) * x⁻¹).2 = 1 := by
    change x.2 * 1 * x.2⁻¹ = 1
    rw [mul_one, mul_inv_cancel]
  have h1 : x.1 * g * x.1⁻¹ = 1 :=
    (apply_eq_self_of_mem_labelled hy hxp (by rw [hfix]; exact hxp)).2.2 h2
  have h3 : g = x.1⁻¹ * (x.1 * g * x.1⁻¹) * x.1 := by group
  rw [h3, h1]
  group

/-- A measurable set of finite hyperbolic volume meets every orbit of the group: the union of
eight isometric copies of the chamber. -/
theorem exists_measurableSet_volume_lt_top :
    ∃ F : Set UpperHalfSpace, MeasurableSet F ∧ MeasureTheory.volume F < ⊤ ∧
      ∀ p : UpperHalfSpace, ∃ g ∈ group, g p ∈ F := by
  choose rep hrep hsign using exists_mem_labelled_snd_eq
  refine ⟨⋃ ε, (rep ε).1 ⁻¹' chamber, ?_, ?_, fun p => ?_⟩
  · exact MeasurableSet.iUnion fun ε => (rep ε).1.continuous.measurable measurableSet_chamber
  · refine lt_of_le_of_lt (MeasureTheory.measure_iUnion_le _) ?_
    rw [tsum_fintype]
    refine ENNReal.sum_lt_top.2 fun ε _ => ?_
    rw [(measurePreserving_isometryEquiv (rep ε).1).measure_preimage
      measurableSet_chamber.nullMeasurableSet]
    exact volume_chamber_lt_top
  · obtain ⟨x, hx, hxp⟩ := exists_mem_labelled_apply_mem_chamber p
    refine ⟨(rep x.2).1⁻¹ * x.1, mul_mem_group (labelled.inv_mem (hrep _)) hx ?_, ?_⟩
    · change (rep x.2).2⁻¹ * x.2 = 1
      rw [hsign, inv_mul_cancel]
    · refine Set.mem_iUnion.2 ⟨x.2, ?_⟩
      change (rep x.2).1 ((rep x.2).1⁻¹ (x.1 p)) ∈ chamber
      rw [IsometryEquiv.apply_inv_self]
      exact hxp

/-- The orbit space of the group is covered by eight closed copies of the chamber, one for each
vector of three signs: each copy is the image of the chamber under a continuous closed map, the
copies cover the orbit space, and a point of one copy is equal to a point of another exactly when
they come from the same point of the chamber and this point lies on a wall of colour `i` for
every place `i` where the two sign vectors differ. -/
theorem exists_closed_cover_orbit :
    ∃ g : (Fin 3 → ℤˣ) → ↥chamber → MulAction.orbitRel.Quotient group UpperHalfSpace,
      (∀ ε, Continuous (g ε)) ∧ (∀ ε, IsClosedMap (g ε)) ∧ (∀ q, ∃ ε p, g ε p = q) ∧
      ∀ ε ε' p p', g ε p = g ε' p' ↔
        (p = p' ∧ ∀ i, ε i ≠ ε' i → (p : UpperHalfSpace) ∈ wall i) := by
  choose rep hrep hsign using exists_mem_labelled_snd_eq
  refine ⟨fun ε p => Quotient.mk'' ((rep ε).1 p), fun ε => ?_, fun ε K hK => ?_, fun q => ?_,
    fun ε ε' p p' => ?_⟩
  · exact continuous_quotient_mk'.comp ((rep ε).1.continuous.comp continuous_subtype_val)
  · have hA : IsClosed (Subtype.val '' K) := isClosed_chamber.isClosedMap_subtype_val K hK
    rw [← isQuotientMap_quotient_mk'.isClosed_preimage]
    have hpre : (@Quotient.mk' UpperHalfSpace (MulAction.orbitRel group UpperHalfSpace)) ⁻¹'
        ((fun p : ↥chamber => (Quotient.mk'' ((rep ε).1 p) :
          MulAction.orbitRel.Quotient group UpperHalfSpace)) '' K) =
        ⋃ γ : group, (fun q => (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) ((rep ε).1 q)) ''
          (Subtype.val '' K) := by
      ext q
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
      constructor
      · rintro ⟨p, hpK, hpq⟩
        obtain ⟨γ, hγ, h⟩ := (mk_eq_mk_iff _ _).1 hpq.symm
        exact ⟨⟨γ, hγ⟩, p, ⟨p, hpK, rfl⟩, h⟩
      · rintro ⟨γ, _, ⟨p, hpK, rfl⟩, h⟩
        exact ⟨p, hpK, ((mk_eq_mk_iff _ _).2 ⟨γ, γ.2, h⟩).symm⟩
    rw [hpre]
    refine LocallyFinite.isClosed_iUnion (fun q => ?_) fun γ =>
      ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) * (rep ε).1).toHomeomorph.isClosedMap _ hA
    obtain ⟨R, hR⟩ := exists_closedBall_of_apply_mem_closedBall q 1
    have hfin := finite_group_closedBall_inter ((rep ε).1 basePoint)
      (max R (dist q ((rep ε).1 basePoint) + 1))
    refine ⟨closedBall q 1, closedBall_mem_nhds q one_pos,
      (hfin.preimage Subtype.val_injective.injOn).subset ?_⟩
    rintro γ ⟨y, ⟨_, ⟨p, hpK, rfl⟩, rfl⟩, hy⟩
    have hp : (p : UpperHalfSpace) ∈ closedBall basePoint R :=
      hR (((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace), 1) * rep ε)
        (labelled.mul_mem γ.2 (hrep ε)) p p.2 hy
    refine ⟨γ.2, (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) ((rep ε).1 p),
      ⟨(rep ε).1 p, ?_, rfl⟩, ?_⟩
    · rw [mem_closedBall, (rep ε).1.dist_eq]
      exact (mem_closedBall.1 hp).trans (le_max_left _ _)
    · rw [mem_closedBall] at hy ⊢
      calc dist ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) ((rep ε).1 p)) ((rep ε).1 basePoint)
          ≤ dist ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) ((rep ε).1 p)) q +
            dist q ((rep ε).1 basePoint) := dist_triangle _ _ _
        _ ≤ 1 + dist q ((rep ε).1 basePoint) := by gcongr
        _ ≤ max R (dist q ((rep ε).1 basePoint) + 1) := by
          rw [add_comm]
          exact le_max_right _ _
  · obtain ⟨q₀, rfl⟩ := Quotient.mk''_surjective q
    obtain ⟨x, hx, hxq⟩ := exists_mem_labelled_apply_mem_chamber q₀
    refine ⟨x.2⁻¹, ⟨x.1 q₀, hxq⟩, (mk_eq_mk_iff _ _).2 ⟨(rep x.2⁻¹).1 * x.1, ?_, rfl⟩⟩
    refine mul_mem_group (hrep _) hx ?_
    rw [hsign, inv_mul_cancel]
  · rw [mk_eq_mk_iff]
    constructor
    · rintro ⟨γ, hγ, h⟩
      have hx : (rep ε)⁻¹ * ((γ, 1) * rep ε') ∈ labelled :=
        labelled.mul_mem (labelled.inv_mem (hrep ε)) (labelled.mul_mem hγ (hrep ε'))
      have hxp : ((rep ε)⁻¹ * ((γ, 1) * rep ε')).1 (p' : UpperHalfSpace) =
          (p : UpperHalfSpace) := by
        change (rep ε).1⁻¹ (γ ((rep ε').1 p')) = (p : UpperHalfSpace)
        rw [h, IsometryEquiv.inv_apply_self]
      have hx2 : ((rep ε)⁻¹ * ((γ, 1) * rep ε')).2 = ε⁻¹ * ε' := by
        change (rep ε).2⁻¹ * (1 * (rep ε').2) = _
        rw [hsign, hsign, one_mul]
      obtain ⟨h1, h2, -⟩ := apply_eq_self_of_mem_labelled hx p'.2 (by rw [hxp]; exact p.2)
      have hpp : p = p' := Subtype.ext (by rw [← hxp, h1])
      refine ⟨hpp, fun i hi => ?_⟩
      rw [hpp]
      apply h2
      rw [hx2]
      change (ε i)⁻¹ * ε' i = -1
      rcases Int.units_eq_one_or (ε i) with a | a <;>
        rcases Int.units_eq_one_or (ε' i) with b | b <;> simp_all
    · rintro ⟨rfl, hw⟩
      obtain ⟨z, hz, hzp, hz2⟩ := exists_mem_labelled_apply_eq_self (p := (p : UpperHalfSpace))
        (δ := ε⁻¹ * ε') fun i hi => hw i fun he => hi (by
          change (ε i)⁻¹ * ε' i = 1
          rw [he, inv_mul_cancel])
      refine ⟨(rep ε).1 * z.1 * (rep ε').1⁻¹, ?_, ?_⟩
      · refine mul_mem_group (labelled.mul_mem (hrep ε) hz) (labelled.inv_mem (hrep ε')) ?_
        change (rep ε).2 * z.2 * (rep ε').2⁻¹ = 1
        rw [hsign, hsign, hz2, mul_inv_cancel_left, mul_inv_cancel]
      · change (rep ε).1 (z.1 ((rep ε').1⁻¹ ((rep ε').1 p))) = (rep ε).1 p
        rw [IsometryEquiv.inv_apply_self, hzp]

end Borromean

end Hyperbolic
