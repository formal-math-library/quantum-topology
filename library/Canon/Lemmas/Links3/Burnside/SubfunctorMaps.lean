/-
Wedges of spheres of a subset of the labels and disjoint box maps.
-/
import Canon.Lemmas.Burnside.RestrictMaps

/-!
# Wedges of spheres of a subset of the labels

Let `A` be a correspondence from `X` to `Y` and `e` a collection of little boxes labelled by `A`.
For subsets `P ⊆ X` and `Q ⊆ Y` the boxes with source in `P` and target in `Q` give a disjoint box
map of the wedges of spheres of `P` and `Q`. It commutes with the inclusions of these wedges if `A`
leads from `P` into `Q`, and with the maps that collapse the other spheres if only elements of `P`
lead into `Q`.

## Main definition

* `Published3.BurnsideFunctor.wedgeCollapse Q`: the collapse of the spheres outside `Q`.

## Main results

* `Published3.BurnsideFunctor.induced_map_val`: the inclusions commute with the box maps.
* `Published3.BurnsideFunctor.wedgeCollapse_induced`: the collapses commute with the box maps.
-/

universe u

open CategoryTheory BoxMap Burnside

namespace Published3.BurnsideFunctor

section Collapse

variable {X : Type u} {k : ℕ} (Q : Set X)

/-- The map from the wedge of the spheres `S^k` of all the elements of `X` to the wedge of the
spheres of the elements of `Q` that is the identity on the spheres of `Q` and sends the other
spheres to the base point. -/
noncomputable def wedgeCollapse : C(Wedge X k, Wedge {x // x ∈ Q} k) where
  toFun z := Wedge.subsetMap Set.univ Q (Wedge.map (fun x => ⟨x, Set.mem_univ x⟩) z)
  continuous_toFun := (Wedge.continuous_subsetMap _ _).comp (Wedge.continuous_map _)

/-- The collapse is the identity on the spheres of the elements of `Q`. -/
theorem wedgeCollapse_mk_of_mem {Q : Set X} {x : X} (h : x ∈ Q) (p : Fin k → unitInterval) :
    wedgeCollapse Q (Wedge.mk x p) = Wedge.mk ⟨x, h⟩ p :=
  Wedge.subsetMap_mk_of_mem Set.univ ⟨x, Set.mem_univ x⟩ h p

/-- The collapse sends the spheres of the elements outside `Q` to the base point. -/
theorem wedgeCollapse_mk_of_notMem {Q : Set X} {x : X} (h : x ∉ Q) (p : Fin k → unitInterval) :
    wedgeCollapse Q (Wedge.mk x p) = Wedge.base :=
  Wedge.subsetMap_mk_of_notMem Set.univ ⟨x, Set.mem_univ x⟩ h p

/-- The collapse preserves the base point. -/
theorem wedgeCollapse_base : wedgeCollapse Q (Wedge.base : Wedge X k) = Wedge.base :=
  rfl

/-- The collapse is a retraction of the inclusion of the spheres of `Q`. -/
theorem wedgeCollapse_map_val (z : Wedge {x // x ∈ Q} k) :
    wedgeCollapse Q (Wedge.map Subtype.val z) = z := by
  induction z using Wedge.ind with
  | hbase => rfl
  | hmk x p => exact wedgeCollapse_mk_of_mem x.2 p

/-- The inclusion of the spheres of the elements of `Q` is injective. -/
theorem wedge_map_val_injective :
    Function.Injective (Wedge.map Subtype.val : Wedge {x // x ∈ Q} k → Wedge X k) :=
  Function.LeftInverse.injective (wedgeCollapse_map_val Q)

/-- The collapse is surjective. -/
theorem wedgeCollapse_surjective : Function.Surjective (wedgeCollapse (k := k) Q) :=
  Function.RightInverse.surjective (wedgeCollapse_map_val Q)

/-- Two points with the same image under the collapse are equal, unless the image is the base
point. -/
theorem eq_of_wedgeCollapse_eq {z z' : Wedge X k} (h : wedgeCollapse Q z = wedgeCollapse Q z')
    (hz : wedgeCollapse Q z ≠ Wedge.base) : z = z' := by
  have key : ∀ w : Wedge X k, wedgeCollapse Q w ≠ Wedge.base →
      Wedge.map Subtype.val (wedgeCollapse Q w) = w := by
    intro w hw
    induction w using Wedge.ind with
    | hbase => exact absurd rfl hw
    | hmk x p =>
      by_cases hx : x ∈ Q
      · rw [wedgeCollapse_mk_of_mem hx]
        rfl
      · exact absurd (wedgeCollapse_mk_of_notMem hx p) hw
  rw [← key z hz, h, key z' (h ▸ hz)]

/-- The collapse of the spheres of the elements of `P` sends to the base point exactly the points of
these spheres. -/
theorem wedgeCollapse_compl_eq_base_iff (P : Set X) (z : Wedge X k) :
    wedgeCollapse Pᶜ z = Wedge.base ↔
      z ∈ Set.range (Wedge.map Subtype.val : Wedge {x // x ∈ P} k → Wedge X k) := by
  constructor
  · intro h
    induction z using Wedge.ind with
    | hbase => exact ⟨Wedge.base, rfl⟩
    | hmk x p =>
      by_cases hx : x ∈ P
      · exact ⟨Wedge.mk ⟨x, hx⟩ p, rfl⟩
      · rw [wedgeCollapse_mk_of_mem (Q := Pᶜ) hx, Wedge.mk_eq_base_iff] at h
        exact ⟨Wedge.base, (Wedge.mk_eq_base x h).symm⟩
  · rintro ⟨w, rfl⟩
    induction w using Wedge.ind with
    | hbase => rfl
    | hmk x p => exact wedgeCollapse_mk_of_notMem (Q := Pᶜ) (fun h => h x.2) p

end Collapse

variable {k : ℕ} {X Y : FiniteSet.{u}} {A : X ⟶ Y} (e : Config k A.source) {P : Set X.carrier}
  {Q : Set Y.carrier}

/-- **The inclusions of wedges commute with the disjoint box maps** if every element of the
correspondence with source in `P` has its target in `Q`. -/
theorem induced_map_val (h : ∀ a, A.source a ∈ P → A.target a ∈ Q) (z : Wedge {x // x ∈ P} k) :
    induced A.source A.target e (Wedge.map Subtype.val z) =
      Wedge.map Subtype.val (induced (A.restrict P Q).source (A.restrict P Q).target
        (restrictConfig P Q e) z) := by
  induction z using Wedge.ind with
  | hbase => rfl
  | hmk x p =>
    obtain ⟨x, hx⟩ := x
    by_cases hex : ∃ a, A.source a = x ∧ ∀ j, e.lower a j < p j ∧ (p j : ℝ) < e.upper a j
    · obtain ⟨a, rfl, hp⟩ := hex
      exact (induced_mk_of_mem A.source A.target e a p hp).trans
        (congrArg (Wedge.map Subtype.val)
          (induced_restrictConfig_mk_of_mem e P Q a hx (h a hx) p hp)).symm
    · exact (induced_mk_of_forall_not A.source A.target e x p
        fun a ha hp => hex ⟨a, ha, hp⟩).trans (congrArg (Wedge.map Subtype.val)
          (induced_restrictConfig_mk_of_forall_not e P Q ⟨x, hx⟩ p
            fun a ha _ hp => hex ⟨a, ha, hp⟩)).symm

/-- **The collapses of wedges commute with the disjoint box maps** if every element of the
correspondence with target in `Q` has its source in `P`. -/
theorem wedgeCollapse_induced (h : ∀ a, A.target a ∈ Q → A.source a ∈ P) (z : Wedge X.carrier k) :
    wedgeCollapse Q (induced A.source A.target e z) =
      induced (A.restrict P Q).source (A.restrict P Q).target (restrictConfig P Q e)
        (wedgeCollapse P z) := by
  induction z using Wedge.ind with
  | hbase => rfl
  | hmk x p =>
    have hbase : (∀ a, A.source a = x → A.target a ∈ Q →
        ¬ ∀ j, e.lower a j < p j ∧ (p j : ℝ) < e.upper a j) →
        induced (A.restrict P Q).source (A.restrict P Q).target (restrictConfig P Q e)
          (wedgeCollapse P (Wedge.mk x p)) = Wedge.base := by
      intro hn
      by_cases hx : x ∈ P
      · rw [wedgeCollapse_mk_of_mem hx]
        exact induced_restrictConfig_mk_of_forall_not e P Q ⟨x, hx⟩ p hn
      · rw [wedgeCollapse_mk_of_notMem hx]
        rfl
    by_cases hex : ∃ a, A.source a = x ∧ ∀ j, e.lower a j < p j ∧ (p j : ℝ) < e.upper a j
    · obtain ⟨a, rfl, hp⟩ := hex
      rw [induced_mk_of_mem A.source A.target e a p hp]
      by_cases hQ : A.target a ∈ Q
      · rw [wedgeCollapse_mk_of_mem hQ, wedgeCollapse_mk_of_mem (h a hQ)]
        exact (induced_restrictConfig_mk_of_mem e P Q a (h a hQ) hQ p hp).symm
      · rw [wedgeCollapse_mk_of_notMem hQ]
        refine (hbase fun b hb hbQ hpb => hQ ?_).symm
        have hba : b = a := Config.eq_of_mem_Icc A.source e hb (p := fun j => (p j : ℝ))
          ⟨fun j => (hpb j).1.le, fun j => (hpb j).2.le⟩
          ⟨fun j => (hp j).1.le, fun j => (hp j).2.le⟩
        exact hba ▸ hbQ
    · rw [induced_mk_of_forall_not A.source A.target e x p fun a ha hp => hex ⟨a, ha, hp⟩]
      exact (hbase fun a ha _ hp => hex ⟨a, ha, hp⟩).symm

end Published3.BurnsideFunctor
