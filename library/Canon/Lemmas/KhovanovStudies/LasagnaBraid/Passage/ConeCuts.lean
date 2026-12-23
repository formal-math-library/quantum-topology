/-
The components of the chain maps of matched split cubes at the moving crossing.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.ConeMaps
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.PlacedMaps

/-!
# Cuts of the chain maps of the cones

The map of the faces keeps the edge at the moving crossing thick or smooth, and its correction
moves it only the way that crossing steps.  So the chain maps are monotone there and have the
components of the map of the faces where the edge stays, whatever the signs.  On the smooth face
there and back is one.

* `KhovanovStudies.LasagnaBraid.cornerComponent_comp`: the components of a composite.
* `KhovanovStudies.LasagnaBraid.SplitMatch.firstToLastMap_component_eq_zero`,
  `SplitMatch.lastToFirstMap_component_eq_zero`: monotone.
* `KhovanovStudies.LasagnaBraid.SplitMatch.firstToLastMap_component`,
  `SplitMatch.lastToFirstMap_component`: the cuts.
* `KhovanovStudies.LasagnaBraid.SplitMatch.there_back_first`,
  `SplitMatch.sum_there_back_first`, `SplitMatch.there_back_last`,
  `SplitMatch.sum_there_back_last`: there and back on the smooth face.
-/

open GlFoam GlFoam.BraidCorner FloerLinks.ThirdMove

noncomputable section

namespace KhovanovStudies.LasagnaBraid

variable {R : Type} [CommRing R] {S S' S'' : BraidCorner → Type} [∀ x, AddCommGroup (S x)]
  [∀ x, Module R (S x)] [∀ x, AddCommGroup (S' x)] [∀ x, Module R (S' x)]
  [∀ x, AddCommGroup (S'' x)] [∀ x, Module R (S'' x)]

/-- A component of a map given by components. -/
theorem cornerComponent_crossMap (e : ∀ x y, S x →ₗ[R] S' y) (x y : BraidCorner) :
    cornerComponent (crossMap e) x y = e x y :=
  LinearMap.ext fun v => crossMap_single e x v y

/-- **The components of a composite.** -/
theorem cornerComponent_comp (g : (∀ x, S' x) →ₗ[R] ∀ x, S'' x)
    (f : (∀ x, S x) →ₗ[R] ∀ x, S' x) (x z : BraidCorner) :
    cornerComponent (g ∘ₗ f) x z = ∑ y, cornerComponent g y z ∘ₗ cornerComponent f x y := by
  refine LinearMap.ext fun v => ?_
  rw [cornerComponent_apply, LinearMap.comp_apply,
    ← Finset.univ_sum_single (f (Pi.single x v)), map_sum, Finset.sum_apply,
    LinearMap.sum_apply]
  rfl

/-- A composite through corners that one of the factors does not see has no component. -/
theorem cornerComponent_comp_eq_zero (g : (∀ x, S' x) →ₗ[R] ∀ x, S'' x)
    (f : (∀ x, S x) →ₗ[R] ∀ x, S' x) {x z : BraidCorner}
    (h : ∀ y, cornerComponent f x y = 0 ∨ cornerComponent g y z = 0) :
    cornerComponent (g ∘ₗ f) x z = 0 := by
  rw [cornerComponent_comp]
  refine Finset.sum_eq_zero fun y _ => ?_
  rcases h y with e | e
  · rw [e, LinearMap.comp_zero]
  · rw [e, LinearMap.zero_comp]

/-- The identity at a corner. -/
theorem cornerComponent_id_self (x : BraidCorner) :
    cornerComponent (LinearMap.id : (∀ x, S x) →ₗ[R] ∀ x, S x) x x = LinearMap.id :=
  LinearMap.ext fun v => by simp [cornerComponent_apply]

/-- The identity between two corners. -/
theorem cornerComponent_id_of_ne {x y : BraidCorner} (h : x ≠ y) :
    cornerComponent (LinearMap.id : (∀ x, S x) →ₗ[R] ∀ x, S x) x y = 0 :=
  LinearMap.ext fun v => by simp [cornerComponent_apply, Ne.symm h]

namespace TwoWayCube

variable (K : TwoWayCube R S)

/-- The part of the differential at a crossing changes the edge there the way it steps. -/
theorem edge_component_eq_zero {i : Fin 3} {s : Bool} {x y : BraidCorner}
    (h : ¬ (x.mask i = (bif s then 0 else 1) ∧ y.mask i = bif s then 1 else 0)) :
    cornerComponent (K.edge i s) x y = 0 := by
  rw [edge, cornerComponent_crossMap, edgeEntry]
  cases s
  · rw [if_neg Bool.false_ne_true, dif_neg fun h' => h ⟨h'.1, h'.2.1⟩]
  · rw [if_pos rfl, dif_neg fun h' => h ⟨h'.2.1, h'.1⟩]

end TwoWayCube

/-- The correction of a map that keeps the edge at the moving crossing moves it only the way that
crossing steps. -/
theorem correction_component_eq_zero {K : TwoWayCube R S} {L : TwoWayCube R S'} {i j : Fin 3}
    {s : Bool} {F : (∀ x, S x) →ₗ[R] ∀ x, S' x}
    (hF : ∀ x y, x.mask i ≠ y.mask j → cornerComponent F x y = 0)
    {x y : BraidCorner}
    (h : ¬ (x.mask i = (bif s then 0 else 1) ∧ y.mask j = bif s then 1 else 0)) :
    (∀ H : (∀ x, S x) →ₗ[R] ∀ x, S x,
        (∀ x y, x.mask i ≠ y.mask i → cornerComponent H x y = 0) →
        cornerComponent ((F ∘ₗ K.edge i s - L.edge j s ∘ₗ F) ∘ₗ H) x y = 0) ∧
      ∀ H : (∀ x, S' x) →ₗ[R] ∀ x, S' x,
        (∀ x y, x.mask j ≠ y.mask j → cornerComponent H x y = 0) →
        cornerComponent (H ∘ₗ (F ∘ₗ K.edge i s - L.edge j s ∘ₗ F)) x y = 0 := by
  have key : ∀ x y : BraidCorner,
      ¬ (x.mask i = (bif s then 0 else 1) ∧ y.mask j = bif s then 1 else 0) →
      cornerComponent (F ∘ₗ K.edge i s - L.edge j s ∘ₗ F) x y = 0 := by
    intro x y h
    refine Eq.trans (show _ = cornerComponent (F ∘ₗ K.edge i s) x y -
      cornerComponent (L.edge j s ∘ₗ F) x y from rfl) ?_
    rw [cornerComponent_comp_eq_zero, cornerComponent_comp_eq_zero, sub_zero]
    · intro t
      by_cases e : x.mask i = t.mask j
      · exact .inr (L.edge_component_eq_zero fun h' => h ⟨e.trans h'.1, h'.2⟩)
      · exact .inl (hF x t e)
    · intro t
      by_cases e : t.mask i = y.mask j
      · exact .inl (K.edge_component_eq_zero fun h' => h ⟨h'.1, e.symm.trans h'.2⟩)
      · exact .inr (hF t y e)
  refine ⟨fun H hH => cornerComponent_comp_eq_zero _ _ fun t => ?_,
    fun H hH => cornerComponent_comp_eq_zero _ _ fun t => ?_⟩
  · by_cases e : x.mask i = t.mask i
    · exact .inr (key t y fun h' => h ⟨e.trans h'.1, h'.2⟩)
    · exact .inl (hH x t e)
  · by_cases e : t.mask j = y.mask j
    · exact .inl (key x t fun h' => h ⟨h'.1, e.symm.trans h'.2⟩)
    · exact .inr (hH t y e)

namespace SplitCube

variable (K : SplitCube R S)

/-- The homotopy of the face at `a` keeps the edge there. -/
theorem firstHomotopy_component_eq_zero (u : Bool) (x y : BraidCorner)
    (h : x.mask 0 ≠ y.mask 0) : cornerComponent (K.firstHomotopy u) x y = 0 := by
  rw [firstHomotopy, cornerComponent_crossMap]
  cases u <;> cases x <;> cases y <;> first | exact absurd rfl h | rfl

/-- The homotopy of the face at `c` keeps the edge there. -/
theorem lastHomotopy_component_eq_zero (u : Bool) (x y : BraidCorner)
    (h : x.mask 2 ≠ y.mask 2) : cornerComponent (K.lastHomotopy u) x y = 0 := by
  rw [lastHomotopy, cornerComponent_crossMap]
  cases u <;> cases x <;> cases y <;> first | exact absurd rfl h | rfl

/-- On the smooth face at `a` the projection is one. -/
theorem firstProj_component {x z : BraidCorner} (hx : x.mask 0 = 0) (hz : z.mask 0 = 0) :
    cornerComponent K.firstProj x z = cornerComponent LinearMap.id x z := by
  rw [firstProj, cornerComponent_crossMap]
  by_cases e : x = z
  · subst e
    rw [cornerComponent_id_self]
    cases x <;> first | exact absurd hx (by decide) | rfl
  · rw [cornerComponent_id_of_ne e]
    cases x <;> cases z <;>
      first | exact absurd hx (by decide) | exact absurd hz (by decide) | exact absurd rfl e | rfl

/-- On the smooth face at `c` the projection is one. -/
theorem lastProj_component {x z : BraidCorner} (hx : x.mask 2 = 0) (hz : z.mask 2 = 0) :
    cornerComponent K.lastProj x z = cornerComponent LinearMap.id x z := by
  rw [lastProj, cornerComponent_crossMap]
  by_cases e : x = z
  · subst e
    rw [cornerComponent_id_self]
    cases x <;> first | exact absurd hx (by decide) | rfl
  · rw [cornerComponent_id_of_ne e]
    cases x <;> cases z <;>
      first | exact absurd hx (by decide) | exact absurd hz (by decide) | exact absurd rfl e | rfl

end SplitCube

namespace SplitMatch

variable {K : SplitCube R S} {L : SplitCube R S'} (m : SplitMatch K L) (u s : Bool)
  {x y z : BraidCorner}

/-- The map of the faces keeps the edge at the moving crossing. -/
theorem firstToLast_component_eq_zero (x y : BraidCorner) (h : x.mask 0 ≠ y.mask 2) :
    cornerComponent m.firstToLast x y = 0 := by
  rw [firstToLast, cornerComponent_crossMap]
  cases x <;> cases y <;> first | exact absurd rfl h | rfl

/-- The map of the faces keeps the edge at the moving crossing. -/
theorem lastToFirst_component_eq_zero (x y : BraidCorner) (h : x.mask 2 ≠ y.mask 0) :
    cornerComponent m.lastToFirst x y = 0 := by
  rw [lastToFirst, cornerComponent_crossMap]
  cases x <;> cases y <;> first | exact absurd rfl h | rfl

/-- The chain map differs from the map of the faces only the way the moving crossing steps. -/
theorem firstToLastMap_component_of_not
    (h : ¬ (x.mask 0 = (bif s then 0 else 1) ∧ y.mask 2 = bif s then 1 else 0)) :
    cornerComponent (m.firstToLastMap u s) x y = cornerComponent m.firstToLast x y := by
  have hc := correction_component_eq_zero (K := K.toTwoWayCube) (L := L.toTwoWayCube) (i := 0)
    (j := 2) (F := m.firstToLast) m.firstToLast_component_eq_zero h
  cases s
  · refine Eq.trans (show _ = cornerComponent m.firstToLast x y + cornerComponent
      (m.firstToLastDefect false ∘ₗ K.firstHomotopy u) x y from rfl) ?_
    rw [firstToLastDefect, hc.1 _ (K.firstHomotopy_component_eq_zero u), add_zero]
  · refine Eq.trans (show _ = cornerComponent m.firstToLast x y - cornerComponent
      (L.lastHomotopy u ∘ₗ m.firstToLastDefect true) x y from rfl) ?_
    rw [firstToLastDefect, hc.2 _ (L.lastHomotopy_component_eq_zero u), sub_zero]

/-- The chain map differs from the map of the faces only the way the moving crossing steps. -/
theorem lastToFirstMap_component_of_not
    (h : ¬ (x.mask 2 = (bif s then 0 else 1) ∧ y.mask 0 = bif s then 1 else 0)) :
    cornerComponent (m.lastToFirstMap u s) x y = cornerComponent m.lastToFirst x y := by
  have hc := correction_component_eq_zero (K := K.toTwoWayCube) (L := L.toTwoWayCube) (i := 2)
    (j := 0) (F := m.lastToFirst) m.lastToFirst_component_eq_zero h
  cases s
  · refine Eq.trans (show _ = cornerComponent m.lastToFirst x y + cornerComponent
      (m.lastToFirstDefect false ∘ₗ K.lastHomotopy u) x y from rfl) ?_
    rw [lastToFirstDefect, hc.1 _ (K.lastHomotopy_component_eq_zero u), add_zero]
  · refine Eq.trans (show _ = cornerComponent m.lastToFirst x y - cornerComponent
      (L.firstHomotopy u ∘ₗ m.lastToFirstDefect true) x y from rfl) ?_
    rw [lastToFirstDefect, hc.2 _ (L.firstHomotopy_component_eq_zero u), sub_zero]

/-- **The map from the first crossing is monotone at the moving crossing.** -/
theorem firstToLastMap_component_eq_zero
    (h : s = false ∧ x.mask 0 < y.mask 2 ∨ s = true ∧ y.mask 2 < x.mask 0) :
    cornerComponent (m.firstToLastMap u s) x y = 0 := by
  rw [m.firstToLastMap_component_of_not u s, m.firstToLast_component_eq_zero]
  · rcases h with ⟨-, h⟩ | ⟨-, h⟩
    exacts [h.ne, h.ne']
  · rintro ⟨ex, ey⟩
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rw [ex, ey] at h <;> exact absurd h (by decide)

/-- **The map from the last crossing is monotone at the moving crossing.** -/
theorem lastToFirstMap_component_eq_zero
    (h : s = false ∧ x.mask 2 < y.mask 0 ∨ s = true ∧ y.mask 0 < x.mask 2) :
    cornerComponent (m.lastToFirstMap u s) x y = 0 := by
  rw [m.lastToFirstMap_component_of_not u s, m.lastToFirst_component_eq_zero]
  · rcases h with ⟨-, h⟩ | ⟨-, h⟩
    exacts [h.ne, h.ne']
  · rintro ⟨ex, ey⟩
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rw [ex, ey] at h <;> exact absurd h (by decide)

/-- **The cut**: where the edge stays, the components are those of the map of the faces. -/
theorem firstToLastMap_component (h : x.mask 0 = y.mask 2) :
    cornerComponent (m.firstToLastMap u s) x y = cornerComponent m.firstToLast x y :=
  m.firstToLastMap_component_of_not u s fun ⟨ex, ey⟩ => by
    rw [ex, ey] at h
    cases s <;> exact absurd h (by decide)

/-- **The cut**: where the edge stays, the components are those of the map of the faces. -/
theorem lastToFirstMap_component (h : x.mask 2 = y.mask 0) :
    cornerComponent (m.lastToFirstMap u s) x y = cornerComponent m.lastToFirst x y :=
  m.lastToFirstMap_component_of_not u s fun ⟨ex, ey⟩ => by
    rw [ex, ey] at h
    cases s <;> exact absurd h (by decide)

/-- **There and back on the smooth face, by components**, the moving crossing first. -/
theorem sum_there_back_first (hx : x.mask 0 = 0) (hz : z.mask 0 = 0) :
    ∑ y ∈ Finset.univ.filter (fun y : BraidCorner => y.mask 2 = 0),
        cornerComponent (m.symm.lastToFirstMap u s) y z ∘ₗ
          cornerComponent (m.firstToLastMap u s) x y =
      cornerComponent LinearMap.id x z := by
  have e : m.symm.lastToFirst ∘ₗ m.firstToLast = K.firstProj :=
    LinearMap.ext fun v => m.lastToFirst_firstToLast v
  rw [← K.firstProj_component hx hz, ← e, cornerComponent_comp, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs with hy
  · rw [m.firstToLastMap_component u s (hx.trans hy.symm),
      m.symm.lastToFirstMap_component u s (hy.trans hz.symm)]
  · rw [m.firstToLast_component_eq_zero x y fun e => hy (e.symm.trans hx), LinearMap.comp_zero]

/-- **There and back on the smooth face**, the moving crossing first. -/
theorem there_back_first (hx : x.mask 0 = 0) (hz : z.mask 0 = 0) :
    cornerComponent (m.symm.lastToFirstMap u s ∘ₗ m.firstToLastMap u s) x z =
      cornerComponent LinearMap.id x z := by
  rw [← m.sum_there_back_first u s hx hz, cornerComponent_comp, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs with hy
  · rfl
  have h1 : y.mask 2 = 1 := Fin.eq_one_of_ne_zero _ hy
  cases s
  · rw [m.firstToLastMap_component_eq_zero u false (x := x) (y := y)
      (.inl ⟨rfl, by rw [hx, h1]; decide⟩), LinearMap.comp_zero]
  · rw [m.symm.lastToFirstMap_component_eq_zero u true (x := y) (y := z)
      (.inr ⟨rfl, by rw [hz, h1]; decide⟩), LinearMap.zero_comp]

/-- **There and back on the smooth face, by components**, the moving crossing last. -/
theorem sum_there_back_last (hx : x.mask 2 = 0) (hz : z.mask 2 = 0) :
    ∑ y ∈ Finset.univ.filter (fun y : BraidCorner => y.mask 0 = 0),
        cornerComponent (m.symm.firstToLastMap u s) y z ∘ₗ
          cornerComponent (m.lastToFirstMap u s) x y =
      cornerComponent LinearMap.id x z := by
  have e : m.symm.firstToLast ∘ₗ m.lastToFirst = K.lastProj :=
    LinearMap.ext fun v => m.firstToLast_lastToFirst v
  rw [← K.lastProj_component hx hz, ← e, cornerComponent_comp, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs with hy
  · rw [m.lastToFirstMap_component u s (hx.trans hy.symm),
      m.symm.firstToLastMap_component u s (hy.trans hz.symm)]
  · rw [m.lastToFirst_component_eq_zero x y fun e => hy (e.symm.trans hx), LinearMap.comp_zero]

/-- **There and back on the smooth face**, the moving crossing last. -/
theorem there_back_last (hx : x.mask 2 = 0) (hz : z.mask 2 = 0) :
    cornerComponent (m.symm.firstToLastMap u s ∘ₗ m.lastToFirstMap u s) x z =
      cornerComponent LinearMap.id x z := by
  rw [← m.sum_there_back_last u s hx hz, cornerComponent_comp, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs with hy
  · rfl
  have h1 : y.mask 0 = 1 := Fin.eq_one_of_ne_zero _ hy
  cases s
  · rw [m.lastToFirstMap_component_eq_zero u false (x := x) (y := y)
      (.inl ⟨rfl, by rw [hx, h1]; decide⟩), LinearMap.comp_zero]
  · rw [m.symm.firstToLastMap_component_eq_zero u true (x := y) (y := z)
      (.inr ⟨rfl, by rw [hz, h1]; decide⟩), LinearMap.zero_comp]

end SplitMatch

end KhovanovStudies.LasagnaBraid

end
