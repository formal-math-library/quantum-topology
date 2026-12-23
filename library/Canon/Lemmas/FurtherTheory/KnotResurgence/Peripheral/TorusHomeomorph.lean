/-
The cusp tori of an ideal triangulation with torus cusps are tori.
-/
import Canon.Lemmas.FurtherTheory.KnotResurgence.Peripheral.Surface
import Canon.Lemmas.SpineCalculus.Peripheral.CuspPattern
import Canon.Lemmas.SpineCalculus.Peripheral.Segment

/-!
# Cusp tori are tori

The truncation triangles at a cusp, glued as closed triangles by the pattern of the cusp, map
homeomorphically onto the cusp torus, which is therefore homeomorphic to `Circle × Circle` when
the cusp has Euler characteristic zero.

## Main results

* `SpineCalculus.Peripheral.exists_closedRealization_homeomorph`: the triangles at a cusp glue to
  the cusp torus.
* `SpineCalculus.Peripheral.nonempty_homeomorph_cuspTorus`: a cusp torus of Euler characteristic
  zero is a torus.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra Set
open Equiv (Perm)

namespace SpineCalculus.Peripheral

open CuspPattern Published2 Published2.CuspTriangulation

/-- The point of the truncation triangle at `a` with the coordinates of a point of the standard
triangle at the vertices in positive order, scaled by `1 / 3`. -/
def toTriangle (a : Fin 4) (x : stdSimplex ℝ (Fin 3)) : trianglePoints a :=
  ⟨fun c => if c = a then 2 / 3 else ∑ k, if slot a k = c then x.1 k / 3 else 0, by
    refine ⟨⟨fun c => ?_, ?_⟩, by simp⟩
    · dsimp only
      split_ifs
      · norm_num
      · exact Finset.sum_nonneg fun k _ => by
          split_ifs
          exacts [div_nonneg (x.2.1 k) (by norm_num), le_rfl]
    · have := x.2.2
      simp only [Fin.sum_univ_three] at this
      change x.1 0 + x.1 1 + x.1 2 = 1 at this
      fin_cases a <;>
        simp [Fin.sum_univ_four, Fin.sum_univ_three, slot] <;> linarith⟩

/-- The coordinate at a place. -/
theorem toTriangle_slot (a : Fin 4) (x : stdSimplex ℝ (Fin 3)) (k : Fin 3) :
    (toTriangle a x).1 (slot a k) = x.1 k / 3 := by
  simp only [toTriangle, slot_ne a k, if_false]
  rw [Finset.sum_eq_single k (fun l _ hl => if_neg fun e => hl (slot_injective _ _ _ e))
    (by simp), if_pos rfl]

/-- The point of the standard triangle of a point of a truncation triangle. -/
def ofTriangle (a : Fin 4) (y : trianglePoints a) : stdSimplex ℝ (Fin 3) :=
  ⟨fun k => 3 * y.1 (slot a k), fun k => mul_nonneg (by norm_num) (y.2.1.1 _), by
    have h1 := y.2.1.2
    have h2 := y.2.2
    simp only [Fin.sum_univ_four] at h1
    fin_cases a <;> simp [Fin.sum_univ_three, slot] at h2 ⊢ <;> linarith⟩

/-- The two translations are inverse. -/
theorem ofTriangle_toTriangle (a : Fin 4) (x : stdSimplex ℝ (Fin 3)) :
    ofTriangle a (toTriangle a x) = x :=
  Subtype.ext <| funext fun k => by
    show 3 * (toTriangle a x).1 (slot a k) = _
    rw [toTriangle_slot]
    ring

/-- The two translations are inverse. -/
theorem toTriangle_ofTriangle (a : Fin 4) (y : trianglePoints a) :
    toTriangle a (ofTriangle a y) = y :=
  Subtype.ext <| funext fun c => by
    rcases eq_or_ne c a with rfl | hc
    · exact ((toTriangle c _).2.2).trans y.2.2.symm
    · obtain ⟨k, rfl⟩ := exists_slot a c hc
      rw [toTriangle_slot]
      show 3 * y.1 (slot a k) / 3 = _
      ring

/-- The translation is continuous. -/
theorem continuous_toTriangle (a : Fin 4) : Continuous (toTriangle a) := by
  refine (continuous_pi fun c => ?_).subtype_mk _
  refine Continuous.if_const _ continuous_const (continuous_finsetSum _ fun k _ => ?_)
  exact Continuous.if_const _ (((continuous_apply k).comp continuous_subtype_val).div_const _)
    continuous_const

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {h : T.Cusp}

/-- A point of a triangle at a cusp in the space. -/
def pointMap (p : (_ : Triangle T h) × stdSimplex ℝ (Fin 3)) : M :=
  surfaceMap T ⟨(p.1.1.1, p.1.1.2), toTriangle _ p.2⟩

/-- **The glued closed triangles of a cusp are the cusp torus**, by the map of the triangles. -/
theorem exists_closedRealization_homeomorph (hT : T.IsOrientedIdeal) (h : T.Cusp) :
    ∃ e : Surface.ClosedRealization (cuspTriangulation T h) ≃ₜ T.cuspTorus h,
      ∀ q x, (e (Surface.ClosedRealization.mk _ q x) : M) = pointMap ⟨q, x⟩ := by
  classical
  have hI := hT.1
  have := t2Space T
  have hglue : ∀ p q : (_ : Triangle T h) × stdSimplex ℝ (Fin 3),
      Surface.ClosedSideGlued (cuspTriangulation T h) p q → pointMap p = pointMap q := by
    rintro ⟨q₁, x⟩ ⟨q₂, y⟩ ⟨k, l, hne, hs, hx, hy, hl, hl'⟩
    dsimp only at hne hs hx hy hl hl'
    change x.1 (k + 2) = 0 at hx
    change y.1 (l + 2) = 0 at hy
    change y.1 l = x.1 (k + 1) at hl
    change y.1 (l + 1) = x.1 k at hl'
    obtain ⟨p', hp', -, h1, h2, h3, h4⟩ := exists_partner hT (q₁, k)
    rcases cuspTriangulation_eq_iff (p := (q₁, k)) (p' := (q₂, l)) |>.1 hs with e | e
    · exact absurd e hne
    obtain rfl : p' = (q₂, l) := sideName_injective (hp'.trans e.symm)
    obtain ⟨⟨t₁, a₁⟩, hq₁⟩ := q₁
    obtain ⟨⟨t₂, a₂⟩, hq₂⟩ := q₂
    dsimp only at h1 h2 h3 h4
    subst h1 h2
    have hname : slot (T.gluingPerm t₁ (slot a₁ (k + 2)) a₁) (l + 2) =
        T.gluingPerm t₁ (slot a₁ (k + 2)) (slot a₁ (k + 2)) := by
      rw [T.gluingPerm_apply_self]
      simpa [sideName, gluedTriangleSide] using congrArg (fun z => z.2.2) e
    refine surfaceMap_gluing t₁ (slot a₁ (k + 2)) a₁ (toTriangle _ x) (toTriangle _ y)
      (by rw [toTriangle_slot, hx, zero_div]) (funext fun c => ?_)
    obtain ⟨c, rfl⟩ := (T.gluingPerm t₁ (slot a₁ (k + 2))).surjective c
    rw [Function.comp_apply, Equiv.symm_apply_apply]
    rcases eq_or_ne c a₁ with rfl | hc
    · exact ((toTriangle _ y).2.2).trans (toTriangle _ x).2.2.symm
    obtain ⟨m, rfl⟩ := exists_slot a₁ c hc
    rcases (by decide : ∀ k m : Fin 3, m = k ∨ m = k + 1 ∨ m = k + 2) k m with rfl | rfl | rfl
    · rw [← h4, toTriangle_slot, toTriangle_slot, hl']
    · rw [← h3, toTriangle_slot, toTriangle_slot, hl]
    · rw [← hname, toTriangle_slot, toTriangle_slot, hy, hx]
  let φ : Surface.ClosedRealization (cuspTriangulation T h) → T.cuspTorus h :=
    Quot.lift (fun p => ⟨pointMap p, (surfaceMap_mem_cuspTorus_iff hI _).2 p.1.2⟩)
      fun p q e => Subtype.ext (hglue p q e)
  have hcont : Continuous φ := by
    refine continuous_quot_lift _ (Continuous.subtype_mk (f := pointMap) ?_ _)
    exact continuous_sigma fun q : Triangle T h => (surfaceMap T).continuous.comp
      ((continuous_sigmaMk (σ := fun z : T.Tet × Fin 4 => trianglePoints z.2) (i := q.1)).comp
        (continuous_toTriangle q.1.2))
  have hinj : Function.Injective φ := by
    let F : SurfacePoint T → Option (Surface.ClosedRealization (cuspTriangulation T h)) := fun s =>
      if hs : T.cuspAt s.1.1 s.1.2 = h then
        some (Surface.ClosedRealization.mk _ ⟨s.1, hs⟩ (ofTriangle _ s.2)) else none
    have hF : ∀ (f : T.Face) (a : Fin 4) (x : trianglePoints a)
        (y : trianglePoints (T.perm f a)), a ≠ (T.side (f, false)).2 →
        x.1 (T.side (f, false)).2 = 0 → y.1 = x.1 ∘ (T.perm f).symm →
        F ⟨((T.side (f, false)).1, a), x⟩ = F ⟨((T.side (f, true)).1, T.perm f a), y⟩ := by
      intro f a x y hab hx hy
      have hcusp : T.cuspAt (T.side (f, false)).1 a = T.cuspAt (T.side (f, true)).1 (T.perm f a) :=
        Quot.sound ⟨f, rfl, hab, rfl⟩
      by_cases hz : T.cuspAt (T.side (f, false)).1 a = h
      swap
      · simp only [F, hz, ← hcusp, dite_false]
      simp only [F, hz, ← hcusp, dite_true, Option.some.injEq]
      obtain ⟨m, hm⟩ := exists_slot a _ (Ne.symm hab)
      obtain ⟨k, rfl⟩ : ∃ k, k + 2 = m := ⟨m + 1, (by decide : ∀ m : Fin 3, m + 1 + 2 = m) m⟩
      obtain ⟨⟨⟨⟨t', a'⟩, hq'⟩, l⟩, hp', hne, h1, h2, h3, h4⟩ :=
        exists_partner hT (h := h) (⟨(_, a), hz⟩, k)
      simp only [hm, neighbourSide_side_false, gluingPerm_side_false] at h1 h2 h3 h4
      subst h1 h2
      have hl2 : slot (T.perm f a) (l + 2) = T.perm f (slot a (k + 2)) := by
        have := congrArg (fun z => z.2.2) hp'
        simp only [sideName, gluedTriangleSide] at this
        rw [this, hm, neighbourSide_side_false, T.perm_apex]
      refine Quot.sound ⟨k, l, fun e => hne e.symm, cuspTriangulation_eq_iff.2 (Or.inr hp'),
        ?_, ?_, ?_, ?_⟩
      · show 3 * x.1 (slot a (k + 2)) = 0
        rw [hm, hx, mul_zero]
      · show 3 * y.1 (slot (T.perm f a) (l + 2)) = 0
        rw [hl2, hy, Function.comp_apply, Equiv.symm_apply_apply, hm, hx, mul_zero]
      · show 3 * y.1 (slot (T.perm f a) l) = 3 * x.1 (slot a (k + 1))
        rw [h3, hy, Function.comp_apply, Equiv.symm_apply_apply]
      · show 3 * y.1 (slot (T.perm f a) (l + 1)) = 3 * x.1 (slot a k)
        rw [h4, hy, Function.comp_apply, Equiv.symm_apply_apply]
    refine fun u v huv => ?_
    induction u using Quot.ind with | _ p =>
    induction v using Quot.ind with | _ q =>
    have := eq_of_surfaceMap_eq F hF (congrArg Subtype.val huv :)
    simp only [F, p.1.2, q.1.2, dite_true, Option.some.injEq, ofTriangle_toTriangle] at this
    exact this
  have hsurj : Function.Surjective φ := by
    rintro ⟨y, hy⟩
    obtain ⟨⟨z, x⟩, hp, rfl⟩ := (cuspTorus_eq_image hI h).subset hy
    exact ⟨Surface.ClosedRealization.mk _ ⟨z, hp⟩ (ofTriangle _ x), Subtype.ext
      (by show surfaceMap T _ = _; rw [toTriangle_ofTriangle])⟩
  have : CompactSpace (Surface.ClosedRealization (cuspTriangulation T h)) :=
    inferInstanceAs (CompactSpace (Quot (Surface.ClosedSideGlued (cuspTriangulation T h))))
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ ⟨hinj, hsurj⟩) hcont,
    fun _ _ => rfl⟩

/-- The glued closed triangles of a cusp are homeomorphic to the cusp torus. -/
theorem nonempty_closedRealization_homeomorph (hT : T.IsOrientedIdeal) (h : T.Cusp) :
    Nonempty (Surface.ClosedRealization (cuspTriangulation T h) ≃ₜ T.cuspTorus h) :=
  let ⟨e, _⟩ := exists_closedRealization_homeomorph hT h
  ⟨e⟩

/-- **The cusp torus is a torus** when the cusp has Euler characteristic zero. -/
theorem nonempty_homeomorph_cuspTorus (hT : T.IsTorusCusped) (h : T.Cusp) :
    Nonempty (T.cuspTorus h ≃ₜ Circle × Circle) := by
  obtain ⟨e⟩ := nonempty_closedRealization_homeomorph hT.1 h
  obtain ⟨e'⟩ := CuspPattern.nonempty_homeomorph_torus hT h
  exact ⟨e.symm.trans e'⟩

end SpineCalculus.Peripheral

end
