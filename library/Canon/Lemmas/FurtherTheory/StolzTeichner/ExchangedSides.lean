import Canon.Lemmas.FurtherTheory.StolzTeichner.CylinderMaps
import Canon.Lemmas.FurtherTheory.StolzTeichner.HalfTurn

/-!
# Collars with exchanged sides

The half turn is a map of the circle to the circle with the two sides exchanged, but not to itself.

## Main definitions

* `FurtherTheory.Collar.exchange`: a collar with its two sides exchanged.
* `FurtherTheory.SuperCylinder.halfTurnMap V`: the half turn as a map of collars.
-/

open TopologicalSpace Set
open scoped ContDiff

noncomputable section

universe u

namespace FurtherTheory

open CSManifold

/-- The collar with its two sides exchanged. -/
def Collar.exchange {S : CSManifold.{u}} (Y : Collar S) : Collar S :=
  { Y with
    plus := Y.minus
    minus := Y.plus
    disjoint_sides := Y.disjoint_sides.symm
    compl_core := Y.compl_core.trans (union_comm _ _)
    core_subset_closure := Y.core_subset_closure.trans (inter_comm _ _).subset }

namespace SuperCylinder

variable {p : ℕ} {V : Opens (EuclideanSpace ℝ (Fin p))}

theorem isMap_halfTurn : Collar.IsMap (.id _) (circle V 0) (circle V 0).exchange
    (.ofHom (halfTurn V)) := by
  have h0 : (cylinderFamily V 0).IsAxial ((halfTurn V).comp
      (((planeDomain 0 (cylinderOpens V)).incl ⊤).comp
        ((isAxis_circle V 0).incl.lift fun _ => trivial))) :=
    isAxial_halfTurn_comp ((incl_comp_lift _ _).symm ▸ (isAxis_circle V 0).isAxial_incl)
  refine Collar.isMap_ofAxis (Y := cylinderFamily V 0) (h := isAxis_circle V 0) (plus := below V)
    (minus := above V) (hc := (compl_height V).trans (union_comm _ _))
    (hC' := fun _ hy => (mem_closure_cylinder hy).symm) (halfTurnIsometry (V := V)).isIsometry
      (fun _ => trivial) (fun y => (height_halfTurn _).trans (neg_eq_zero.2 y.2)) h0 ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact (height_halfTurn y.1).trans_lt (neg_lt_zero.2 (show 0 < cylinderHeight y.1 from hy))
  · rintro _ ⟨y, hy, rfl⟩
    exact (neg_pos.2 (show cylinderHeight y.1 < 0 from hy)).trans_eq (height_halfTurn y.1).symm

variable (V) in
/-- The half turn as a map of the circle to the circle with exchanged sides. -/
def halfTurnMap : Collar.Map (.id _) (circle V 0) (circle V 0).exchange where
  germ := Quot.mk _ ⟨.ofHom (halfTurn V), fun _ _ => trivial, by
    rintro _ ⟨y, hy, rfl⟩
    refine (range_incl_circle V 0).symm.subset ((height_halfTurn y.1).trans ?_)
    exact neg_eq_zero.2 ((range_incl_circle V 0).subset hy)⟩
  exists_isMap := ⟨_, rfl, isMap_halfTurn⟩

/-- The half turn is no map of the circle to itself. -/
theorem not_exists_map_halfTurn [Nonempty V] :
    ¬ ∃ φ : Collar.Map (.id _) (circle V 0) (circle V 0), ∀ y,
      (φ.germ.toFun y).1 = halfTurn V y.1 := by
  rintro ⟨φ, hφ⟩
  obtain ⟨s⟩ := ‹Nonempty V›
  obtain ⟨c, hc⟩ := exists_rotation φ s
  have key (x : ℝ) : ∃ n : ℤ, -x = c + x + n := by
    have e := hc x ⟨_, cover_mem_circle s x⟩ rfl
    rw [hφ, halfTurn_cover] at e
    obtain ⟨n, hn⟩ := wind_eq_iff.1 (cover_eq_iff.1 e).2
    refine ⟨n, Complex.ofReal_injective ?_⟩
    rw [Complex.ofReal_neg, Complex.ofReal_add _ (n : ℝ), Complex.ofReal_intCast]
    exact hn
  obtain ⟨n, hn⟩ := key 0
  obtain ⟨m, hm⟩ := key 4⁻¹
  have h : (1 : ℝ) = ((2 * (n - m) : ℤ) : ℝ) := by
    push_cast
    linarith
  have h' : (1 : ℤ) = 2 * (n - m) := by exact_mod_cast h
  omega

end SuperCylinder

end FurtherTheory

end
