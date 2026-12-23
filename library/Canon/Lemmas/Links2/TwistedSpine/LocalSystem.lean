/-
The restriction of a local system to the dual spine of a triangulation.
-/
import Canon.Lemmas.KnotResurgence.EdgeLoops
import Canon.Lemmas.Links2.TwistedSpine.Sheets
import Canon.Published2.LocalCoefficients.LocalSystem
import Canon.Published2.TwistedSpine.Boundary

/-!
# Local systems on the dual spine

A system of local coefficients on a triangulated space restricts to the dual spine: the fibres are
those over the centres of the tetrahedra, and the transport through a face is that along the path
between the centres.  The monodromy around a disc of the spine is trivial because each of its
sheets can be reached from the middle of the edge.

* `Published2.TwistedSpine.ofLocalSystem`: the restriction of a local system.
-/

universe u v w

open CategoryTheory FundamentalGroupoid TuraevViro TuraevViro.GluedTetrahedra
open PotentialHolonomy hiding transport
open EdgeLoops

noncomputable section

namespace Published2.TwistedSpine

variable {M : Type u} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The middle of the edge at a sheet, as a point of the tetrahedron. -/
def middle (t : T.Tet) {b d : Fin 4} (h : b ≠ d) : truncatedTetrahedron (T.ideal t) :=
  ⟨fun a => if a = b ∨ a = d then 0 else 1 / 2, by
    have hs : ∀ b d : Fin 4, b ≠ d →
        (Finset.univ.filter fun a => ¬(a = b ∨ a = d)).card = 2 := by decide
    refine ⟨⟨fun a => ?_, ?_⟩, fun a _ => ?_⟩
    · dsimp only
      split_ifs <;> norm_num
    · rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, hs b d h]
      norm_num
    · dsimp only
      split_ifs <;> norm_num⟩

/-- The middles of the edges at two neighbouring sheets are glued. -/
theorem step_middle {f : T.Face} {b : Fin 4} (h : b ≠ (T.side (f, false)).2)
    (h' : (T.side (f, true)).2 ≠ T.perm f b) :
    Step f (⟨_, middle (T.side (f, false)).1 h⟩ : Point T) ⟨_, middle (T.side (f, true)).1 h'⟩ := by
  refine ⟨rfl, if_pos (.inr rfl), rfl, funext fun a => ?_⟩
  obtain ⟨a, rfl⟩ := (T.perm f).surjective a
  simp only [middle, ← T.perm_apex, Function.comp_apply, Equiv.symm_apply_apply,
    EmbeddingLike.apply_eq_iff_eq, or_comm]

variable {R : Type v} [CommRing R] (L : LocalCoefficients.LocalSystem.{u, v, w} R M)

open scoped Classical in
/-- The vector `w` over `x`, carried to the centre of the tetrahedron of a point over `x`. -/
def value {x : M} (w : L.obj ⟨x⟩) (p : Point T) : L.obj ⟨T.centre p.1⟩ :=
  if h : T.homeo (cls p) = x then (L.map (fromPath (toPoint p h).symm)).hom w else 0

/-- The transport through a face carries the values at glued points into each other. -/
theorem map_value {x : M} (w : L.obj ⟨x⟩) {f : T.Face}
    {p : truncatedTetrahedron (T.ideal (T.side (f, false)).1)}
    {q : truncatedTetrahedron (T.ideal (T.side (f, true)).1)}
    (h : Step f (⟨_, p⟩ : Point T) ⟨_, q⟩) :
    (L.map (fromPath (.mk (T.crossingPath f)))).hom (value L w ⟨_, p⟩) = value L w ⟨_, q⟩ := by
  by_cases hx : T.homeo (cls (⟨_, p⟩ : Point T)) = x
  · have hx' : T.homeo (cls (⟨_, q⟩ : Point T)) = x := (congrArg T.homeo h.cls_eq.symm).trans hx
    rw [value, value, dif_pos hx, dif_pos hx']
    have := trans_symm_toPoint h hx
    rw [Path.Homotopic.Quotient.cast_rfl_rfl] at this
    rw [← ModuleCat.comp_apply, ← L.map_comp, ← this]
    congr 3
    show Path.Homotopic.Quotient.trans _ (Path.Homotopic.Quotient.trans _ _) = _
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  · have hx' : ¬T.homeo (cls (⟨_, q⟩ : Point T)) = x := fun h' =>
      hx ((congrArg T.homeo h.cls_eq).trans h')
    rw [value, value, dif_neg hx, dif_neg hx', map_zero]

open scoped Classical in
/-- The sign of a sheet in the cycle of a sheet `s`, or in that of its reverse. -/
def cycleSign (s u : Sheet T) : ℤ :=
  if (nextSheet T).SameCycle s u then 1
  else if (nextSheet T).SameCycle s (reverseSheet T u) then -1 else 0

theorem cycleSign_reverse (s u : Sheet T) : cycleSign s (reverseSheet T u) = -cycleSign s u := by
  have hr : reverseSheet T (reverseSheet T u) = u := rfl
  by_cases h1 : (nextSheet T).SameCycle s u
  · have h2 : ¬(nextSheet T).SameCycle s (reverseSheet T u) := fun h2 =>
      u.not_sameCycle_reverse (h1.symm.trans h2)
    rw [cycleSign, cycleSign, if_neg h2, hr, if_pos h1, if_pos h1]
  · rw [cycleSign, cycleSign, hr, if_neg h1, if_neg h1]
    split_ifs <;> simp

theorem cycleSign_next (s u : Sheet T) : cycleSign s u.next = cycleSign s u := by
  classical
  have h1 : (nextSheet T).SameCycle s u.next ↔ (nextSheet T).SameCycle s u :=
    Equiv.Perm.sameCycle_apply_right
  have h2 : (nextSheet T).SameCycle s (reverseSheet T u.next) ↔
      (nextSheet T).SameCycle s (reverseSheet T u) := by
    rw [← u.next_reverse_next]
    exact Equiv.Perm.sameCycle_apply_right.symm
  exact if_congr h1 rfl (if_congr h2 rfl rfl)

variable (T) in
/-- The restriction of a system of local coefficients on a triangulated space to the dual spine. -/
def ofLocalSystem : Coefficients T R fun t => L.obj ⟨T.centre t⟩ where
  transport f := (asIso (L.map (fromPath (.mk (T.crossingPath f))))).toLinearEquiv
  exists_edgeChain t b d hbd v := by
    let s : Sheet T := ⟨(t, b, d), hbd⟩
    let x : M := T.homeo (cls ⟨t, middle t hbd⟩)
    let w : L.obj ⟨x⟩ := (L.map (fromPath (toPoint (T := T) ⟨t, middle t hbd⟩ rfl))).hom v
    refine ⟨fun t b d => if h : b ≠ d then cycleSign s ⟨(t, b, d), h⟩ • value L w ⟨t, middle t h⟩
      else 0, ⟨fun t b => dif_neg fun h => h rfl, fun t b d => ?_, fun f b hb => ?_⟩, ?_⟩
    · by_cases h : b = d
      · simp [h]
      · have hm : middle t (Ne.symm h) = middle t h :=
          Subtype.ext (funext fun a => if_congr or_comm rfl rfl)
        have hv : (value L w ⟨t, middle t (Ne.symm h)⟩ : L.obj ⟨T.centre t⟩) =
            value L w ⟨t, middle t h⟩ := by rw [hm]
        simp only [dif_pos (Ne.symm h : d ≠ b), dif_pos (h : b ≠ d)]
        exact (congrArg₂ (· • ·) (cycleSign_reverse s ⟨(t, b, d), h⟩) hv).trans (neg_smul _ _)
    · have hb' : (T.side (f, true)).2 ≠ T.perm f b := by
        rw [← T.perm_apex]
        exact fun h => hb ((T.perm f).injective h).symm
      have hn : Sheet.next ⟨((T.side (f, false)).1, b, (T.side (f, false)).2), hb⟩ =
          ⟨((T.side (f, true)).1, (T.side (f, true)).2, T.perm f b), hb'⟩ :=
        Subtype.ext (Sheet.next_of_side rfl)
      simp only [dif_pos hb', dif_pos hb]
      rw [map_zsmul, ← hn, cycleSign_next]
      exact congrArg _ (map_value L w (step_middle hb hb')).symm
    · have h1 : cycleSign s s = 1 := if_pos (.refl _ _)
      simp only [dif_pos hbd]
      rw [show (⟨(t, b, d), hbd⟩ : Sheet T) = s from rfl, h1, one_smul, value, dif_pos rfl,
        ← ModuleCat.comp_apply, ← L.map_comp]
      refine (congrArg (fun g => (L.map g).hom v) (?_ : _ = 𝟙 _)).trans (by simp)
      exact Path.Homotopic.Quotient.trans_symm _

end Published2.TwistedSpine
