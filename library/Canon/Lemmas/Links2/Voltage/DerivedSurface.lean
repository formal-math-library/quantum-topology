import Canon.Lemmas.Surface.IdealRealization.Chart
import Canon.Published2.Voltage.DerivedSurface
import Mathlib.Topology.Covering.Basic

/-!
# The derived surface of a voltage assignment is a covering

For triangles that are glued to a surface, with at most two sides on each edge, the natural
projection of the derived surface of a permutation voltage assignment is a covering map, and its
fibres are copies of the set of sheets.

## Main results

* `Published2.Voltage.proj_eq_mk_iff`: the fibre of the projection over a point of a triangle
  consists of the copies of this point in all the sheets.
* `Published2.Voltage.isCoveringMap_proj`: the projection is a covering map.
-/

open Surface Surface.IdealRealization Topology

namespace Published2.Voltage

/-- A point of an open set `V` is evenly covered by a continuous open map if the part of the total
space over `V` is covered by disjoint open sets each of which the map sends injectively onto a set
containing `V`. -/
theorem isEvenlyCovered_of_sheets {T B I : Type*} [TopologicalSpace T] [TopologicalSpace B]
    {p : T → B} (hp : Continuous p) (ho : IsOpenMap p) {U : I → Set T} {V : Set B}
    (hU : ∀ i, IsOpen (U i)) (hV : IsOpen V) (inj : ∀ i, (U i).InjOn p)
    (surj : ∀ i, (U i).SurjOn p V) (disj : Pairwise (Function.onFun Disjoint U))
    (exh : p ⁻¹' V ⊆ ⋃ i, U i) {x : B} (hx : x ∈ V) : IsEvenlyCovered p x (p ⁻¹' {x}) := by
  rcases isEmpty_or_nonempty I with h | ⟨⟨i⟩⟩
  · rw [Set.iUnion_of_empty, Set.subset_empty_iff] at exh
    exact (IsEvenlyCovered.of_preimage_eq_empty Empty
      (hV.mem_nhds hx) exh).to_isEvenlyCovered_preimage
  · let _ : TopologicalSpace I := ⊥
    have _ : DiscreteTopology I := ⟨rfl⟩
    have _ : Nonempty I := ⟨i⟩
    have _ : Nonempty (B → T) := ⟨fun _ => (surj i hx).choose⟩
    refine (IsEvenlyCovered.of_trivialization (t := hV.trivializationDiscrete U V
      (fun i W hW => ⟨fun h => (h.preimage hp).inter (hU i), fun h => ?_⟩) inj surj disj exh)
      hx).to_isEvenlyCovered_preimage
    have : W = p '' (p ⁻¹' W ∩ U i) := by
      refine Set.Subset.antisymm (fun w hw => ?_) ?_
      · obtain ⟨e, he, rfl⟩ := surj i (hW hw)
        exact ⟨e, ⟨hw, he⟩, rfl⟩
      · rintro _ ⟨e, he, rfl⟩
        exact he.1
    rw [this]
    exact ho _ h

variable {F E X : Type*} {side : F → Fin 3 → E} {σ : F → Fin 3 → Equiv.Perm X}

theorem sideLeTwo_derivedSide (hs : SideLeTwo side) : SideLeTwo (derivedSide side σ) := by
  rintro ⟨⟨f, i⟩, k⟩ ⟨⟨g, j⟩, l⟩ ⟨⟨h, m⟩, n⟩ h1 h2
  obtain ⟨a1, b1⟩ := Prod.ext_iff.1 h1
  obtain ⟨a2, b2⟩ := Prod.ext_iff.1 h2
  rcases hs (f, k) (g, l) (h, n) a1 a2 with e | e | e <;> obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
  · exact Or.inl (congrArg (fun i => ((f, i), k)) ((σ f k).injective b1))
  · exact Or.inr (Or.inl (congrArg (fun i => ((g, i), l)) ((σ g l).injective b2)))
  · exact Or.inr (Or.inr (congrArg (fun i => ((f, i), k)) ((σ f k).injective (b1.trans b2))))

@[simp]
theorem proj_mk (p : F × X) (x : idealTriangle) :
    proj side σ (mk (derivedSide side σ) p x) = mk side p.1 x :=
  rfl

theorem continuous_proj : Continuous (proj side σ) :=
  continuous_quot_lift _ <| continuous_sigma fun p => continuous_mk side p.1

/-- Crossing from the side `k` of the triangle `f` to the side `l` of the triangle `g`, one passes
from the copy `i` of `f` to the copy `(σ g l)⁻¹ (σ f k i)` of `g`. -/
theorem mk_eq_mk {f g : F} {k l : Fin 3} (hne : (f, k) ≠ (g, l)) (hs : side f k = side g l)
    {x y : idealTriangle} (hx : (x : Fin 3 → ℝ) (k + 2) = 0) (hy : (y : Fin 3 → ℝ) (l + 2) = 0)
    (h1 : (y : Fin 3 → ℝ) l = (x : Fin 3 → ℝ) (k + 1))
    (h2 : (y : Fin 3 → ℝ) (l + 1) = (x : Fin 3 → ℝ) k) (i : X) :
    mk (derivedSide side σ) (f, i) x =
      mk (derivedSide side σ) (g, (σ g l).symm (σ f k i)) y := by
  refine Quot.sound ⟨k, l, fun e => hne ?_, Prod.ext hs ?_, hx, hy, h1, h2⟩
  · exact congrArg (fun p : (F × X) × Fin 3 => (p.1.1, p.2)) e
  · exact ((σ g l).apply_symm_apply _).symm

/-- The points over the point `x` of the triangle `f` are its copies in the sheets. -/
theorem proj_eq_mk_iff (hs : SideLeTwo side) {w : DerivedSurface side σ} {f : F}
    {x : idealTriangle} :
    proj side σ w = mk side f x ↔ ∃ i, mk (derivedSide side σ) (f, i) x = w := by
  constructor
  · intro h
    obtain ⟨⟨g, j⟩, y, rfl⟩ := exists_rep w
    rcases (mk_eq_mk_iff hs).1 h with ⟨rfl, rfl⟩ | ⟨k, l, hne, hl, hx, hy, h1, h2⟩
    · exact ⟨j, rfl⟩
    · exact ⟨_, (mk_eq_mk hne hl hx hy h1 h2 j).symm⟩
  · rintro ⟨i, rfl⟩
    rfl

theorem isOpenMap_proj (hs : SideLeTwo side) : IsOpenMap (proj side σ) := by
  intro W hW
  rw [isOpen_iff]
  intro f
  have : {x | mk side f x ∈ proj side σ '' W} =
      ⋃ i, {x | mk (derivedSide side σ) (f, i) x ∈ W} := by
    ext x
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨w, hw, h⟩
      obtain ⟨i, rfl⟩ := (proj_eq_mk_iff hs).1 h
      exact ⟨i, hw⟩
    · rintro ⟨i, hi⟩
      exact ⟨_, hi, rfl⟩
  rw [this]
  exact isOpen_iUnion fun i => isOpen_iff.1 hW (f, i)

/-- The natural projection of the derived surface is a covering map. -/
theorem isCoveringMap_proj (hs : SideLeTwo side) : IsCoveringMap (proj side σ) := by
  have hs' : SideLeTwo (derivedSide side σ) := sideLeTwo_derivedSide hs
  intro z
  obtain ⟨f, x, rfl⟩ := exists_rep z
  by_cases hpos : ∀ i, 0 < (x : Fin 3 → ℝ) i
  · refine isEvenlyCovered_of_sheets (V := faceNhd side f)
      (U := fun i => faceNhd (derivedSide side σ) (f, i)) continuous_proj (isOpenMap_proj hs)
      (fun i => isOpen_faceNhd hs' _) (isOpen_faceNhd hs f) (fun i w hw w' hw' h => ?_)
      (fun i w hw => ?_) (fun i j hij => ?_) (fun w hw => ?_) ⟨x, rfl, hpos⟩
    · obtain ⟨y, rfl, hy⟩ := hw
      obtain ⟨y', rfl, -⟩ := hw'
      rcases (mk_eq_mk_iff hs).1 h with ⟨-, rfl⟩ | h
      · rfl
      · exact absurd h (not_sideGlued_of_pos hy)
    · obtain ⟨y, rfl, hy⟩ := hw
      exact ⟨_, ⟨y, rfl, hy⟩, rfl⟩
    · refine Set.disjoint_left.2 fun w hi hj => hij ?_
      obtain ⟨y, rfl, -⟩ := hi
      exact congrArg Prod.snd (eq_of_mk_mem_faceNhd hs' hj)
    · obtain ⟨y, hy, hpos⟩ := id hw
      obtain ⟨i, rfl⟩ := (proj_eq_mk_iff hs).1 hy.symm
      exact Set.mem_iUnion.2 ⟨i, y, rfl, hpos⟩
  · push Not at hpos
    obtain ⟨i, hi⟩ := hpos
    obtain ⟨k, hk⟩ := exists_side_of_eq_zero (le_antisymm hi (idealTriangle_nonneg x.2 i))
    refine isEvenlyCovered_of_sheets (V := edgeNhd side (side f k))
      (U := fun i => edgeNhd (derivedSide side σ) (side f k, i)) continuous_proj
      (isOpenMap_proj hs) (fun i => isOpen_edgeNhd hs' _) (isOpen_edgeNhd hs _)
      (fun i w hw w' hw' h => ?_) (fun i w hw => ?_) (fun i j hij => ?_) (fun w hw => ?_)
      ⟨f, x, k, rfl, nearSide_of_side x.2 hk, rfl⟩
    · obtain ⟨⟨g, a⟩, y, j, rfl, hj, he⟩ := hw
      obtain ⟨b, rfl⟩ := (proj_eq_mk_iff hs).1 h.symm
      obtain ⟨j', hj', he'⟩ := (mk_mem_edgeNhd_iff hs').1 hw'
      obtain rfl := hj'.unique hj
      exact congrArg (fun c => mk (derivedSide side σ) (g, c) y)
        ((σ g j').injective (congrArg Prod.snd (he.trans he'.symm)))
    · obtain ⟨g, y, j, rfl, hj, he⟩ := hw
      exact ⟨mk _ (g, (σ g j).symm i) y,
        ⟨_, y, j, rfl, hj, Prod.ext he ((σ g j).apply_symm_apply i)⟩, rfl⟩
    · refine Set.disjoint_left.2 fun w hi hj => hij ?_
      exact congrArg Prod.snd (edgeNhd_disjoint hs' hi hj)
    · obtain ⟨⟨g, a⟩, y, rfl⟩ := exists_rep w
      obtain ⟨j, hj, he⟩ := (mk_mem_edgeNhd_iff hs).1 hw
      exact Set.mem_iUnion.2 ⟨σ g j a, _, y, j, rfl, hj, Prod.ext he rfl⟩

end Published2.Voltage
