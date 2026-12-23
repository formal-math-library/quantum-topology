import Canon.GarsideBaxter.DualArtin
import Canon.Lemmas.GarsideBaxter.Artin.IncreasingFactorization
import Canon.Lemmas.GarsideBaxter.DualArtin.Lift
import Canon.Lemmas.GarsideBaxter.Garside.FlagNull
import Canon.Lemmas.GarsideBaxter.Garside.GermInterval
import Canon.Lemmas.GarsideBaxter.Polyhedron.Injective

/-!
# The dual Artin group of a lattice interval is the group of its germ

When the interval `[1, w]` of the absolute order is a balanced lattice, the lift `dualLift` of
the interval to the dual Artin group gives an isomorphism from the group of the germ, so the flag
complex of the lifted interval is finitely null.

* `GarsideBaxter.germDualEquiv`: the isomorphism.
* `GarsideBaxter.isFinitelyNull_flag_germDual`: the nullity.
-/

namespace GarsideBaxter

open Polyhedron

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {w : W}

variable (I : LengthGerm W) (hlen : I.len = reflectionLength cs) (hdelta : I.delta = w)

include hlen hdelta in
/-- The interval of such a germ is the reflection interval. -/
theorem mem_belowSet_iff {u : W} : u ∈ I.belowSet ↔ u ∈ reflectionInterval cs w := by
  simp [BalancedInterval.belowSet, reflectionInterval, hlen, hdelta]

/-- A reflection of the interval as an element of the germ. -/
def germReflection (r : IntervalReflection cs w) : I.belowSet :=
  ⟨r, (mem_belowSet_iff I hlen hdelta).2 r.2.2⟩

include hlen hdelta in
/-- A reduced word in reflections of the interval multiplies in the germ. -/
theorem prod_map_gen (l : List (IntervalReflection cs w)) {u : I.belowSet}
    (hl : intervalWordProd cs l = (u : W)) (hn : l.length = reflectionLength cs (u : W)) :
    (l.map fun r => I.toGerm.gen (germReflection I hlen hdelta r)).prod = I.toGerm.gen u := by
  induction l generalizing u with
  | nil =>
    rw [show u = I.toGerm.one from Subtype.ext hl.symm]
    simp
  | cons r l ih =>
    have hr := reflectionLength_of_isReflection r.2.1
    have hle : reflectionLength cs (intervalWordProd cs l) ≤ l.length :=
      (reflectionLength_prod_le cs fun t ht => by
        obtain ⟨s, -, rfl⟩ := List.mem_map.1 ht
        exact s.2.1).trans_eq (List.length_map _)
    have hcons : (u : W) = (r : W) * intervalWordProd cs l := by simp [← hl, intervalWordProd]
    have hge := reflectionLength_mul_le cs (r : W) (intervalWordProd cs l)
    rw [← hcons, hr] at hge
    rw [List.length_cons] at hn
    have hlt : reflectionLength cs (intervalWordProd cs l) = l.length := by omega
    have hmem : intervalWordProd cs l ∈ I.belowSet := by
      refine BalancedInterval.mem_belowSet_of_right (a := (r : W)) (hcons ▸ u.2) ?_
      rw [← hcons, hlen, hr, hlt, ← hn, add_comm]
    rw [List.map_cons, List.prod_cons, ih (u := ⟨_, hmem⟩) rfl hlt.symm]
    refine I.toGerm.gen_mul_gen ⟨hcons.symm, ?_⟩
    rw [hlen]
    change reflectionLength cs (r : W) + reflectionLength cs (intervalWordProd cs l) = _
    omega

/-- The map from the group of the germ to the dual Artin group: the lift. -/
noncomputable def germToDual : I.toGerm.Group →* DualArtinGroup cs w :=
  I.toGerm.lift (fun u => dualLift cs w (u : W)) fun a b c h => by
    have hab : (a : W) * b = c := h.1
    rw [← hab]
    refine ((isGradedMap_dualLift cs w).map_mul _ ((mem_belowSet_iff I hlen hdelta).1 a.2) _
      ((mem_belowSet_iff I hlen hdelta).1 b.2)
      (hab ▸ (mem_belowSet_iff I hlen hdelta).1 c.2) ?_).symm
    rw [hab, ← hlen]
    exact h.2.symm

/-- The map from the dual Artin group to the group of the germ. -/
noncomputable def dualToGerm : DualArtinGroup cs w →* I.toGerm.Group :=
  PresentedGroup.toGroup (f := fun r => I.toGerm.gen (germReflection I hlen hdelta r))
    (rels := dualArtinRelators cs w) <| by
    intro x hx
    obtain ⟨l, l', hll', hm, hn, hn', rfl⟩ := hx
    rw [map_mul, map_inv, map_list_prod, map_list_prod, List.map_map, List.map_map,
      mul_inv_eq_one]
    simp only [Function.comp_def, FreeGroup.lift_apply_of]
    have hm' := (mem_belowSet_iff I hlen hdelta).2 hm
    rw [prod_map_gen I hlen hdelta l (u := ⟨_, hm'⟩) rfl hn.symm,
      prod_map_gen I hlen hdelta l' (u := ⟨_, hm'⟩) hll'.symm (hn'.trans hn.symm)]

/-- The lift on a generator of the germ. -/
theorem germToDual_gen (u : I.belowSet) :
    germToDual I hlen hdelta (I.toGerm.gen u) = dualLift cs w (u : W) :=
  GarsideGerm.lift_gen _ _ _ _

/-- The inverse on a generator of the dual Artin group. -/
theorem dualToGerm_of (r : IntervalReflection cs w) :
    dualToGerm I hlen hdelta (DualArtinGroup.of cs w r) =
      I.toGerm.gen (germReflection I hlen hdelta r) :=
  PresentedGroup.toGroup.of _

/-- The group of the germ of a lattice interval is the dual Artin group. -/
noncomputable def germDualEquiv : I.toGerm.Group ≃* DualArtinGroup cs w :=
  MonoidHom.toMulEquiv (germToDual I hlen hdelta) (dualToGerm I hlen hdelta)
    (PresentedGroup.ext fun u => by
      obtain ⟨l, hl, hn⟩ := exists_intervalWord ((mem_belowSet_iff I hlen hdelta).1 u.2)
      change dualToGerm I hlen hdelta (germToDual I hlen hdelta (I.toGerm.gen u)) = I.toGerm.gen u
      rw [germToDual_gen, ← prod_map_gen I hlen hdelta l hl hn, ← hl,
        dualLift_intervalWordProd (hl.symm ▸ (mem_belowSet_iff I hlen hdelta).1 u.2)
          (hl.symm ▸ hn), map_list_prod, List.map_map]
      exact congrArg List.prod (List.map_congr_left fun r _ => dualToGerm_of I hlen hdelta r))
    (PresentedGroup.ext fun r => by
      change germToDual I hlen hdelta (dualToGerm I hlen hdelta (DualArtinGroup.of cs w r)) =
        DualArtinGroup.of cs w r
      rw [dualToGerm_of, germToDual_gen]
      exact dualLift_of r)

/-- The isomorphism on a generator. -/
@[simp] theorem germDualEquiv_gen (u : I.belowSet) :
    germDualEquiv I hlen hdelta (I.toGerm.gen u) = dualLift cs w (u : W) :=
  germToDual_gen I hlen hdelta u

include I hlen hdelta in
/-- The flag complex of the lifted interval on the dual Artin group is finitely null. -/
theorem isFinitelyNull_flag_germDual :
    IsFinitelyNull (flag (dualLift cs w '' reflectionInterval cs w)) := by
  classical
  let e := germDualEquiv I hlen hdelta
  have hI : dualLift cs w '' reflectionInterval cs w = e '' Set.range I.toGerm.gen := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨_, ⟨⟨u, (mem_belowSet_iff I hlen hdelta).2 hu⟩, rfl⟩, germDualEquiv_gen _ _ _ _⟩
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨u, (mem_belowSet_iff I hlen hdelta).1 u.2, (germDualEquiv_gen _ _ _ _).symm⟩
  rw [hI]
  convert I.toGerm.isFinitelyNull_flag.map_injective e.injective using 1
  refine PreAbstractSimplicialComplex.ext (Set.ext fun σ => ⟨fun hσ => ?_, ?_⟩)
  · refine ⟨σ.image e.symm, ⟨hσ.1.image _, fun a ha b hb => ?_⟩, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb
      refine (hσ.2 x hx y hy).imp ?_ ?_ <;> rintro ⟨g, hg, hgx⟩ <;>
        rwa [← map_inv, ← map_mul, ← hgx, MulEquiv.symm_apply_apply]
    · simp [Finset.image_image, Function.comp_def]
  · rintro ⟨τ, hτ, rfl⟩
    refine ⟨hτ.1.image _, fun a ha b hb => ?_⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb
    exact (hτ.2 x hx y hy).imp (fun h => ⟨_, h, by simp⟩) fun h => ⟨_, h, by simp⟩

end GarsideBaxter
