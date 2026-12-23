import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.Flags
import Canon.Lemmas.LatticeConjectures.Skein.Reflection.Curves

/-!
# The space of reflected curves

Reflection carries the flags of plaquette curves to flags, exchanging the two sides at the
reflected vertices, and commutes with the four changes of a flag. Thus the cellulated space of
the reflected curves is homeomorphic to that of the curves, by a map that keeps barycentric
coordinates.

## Main definitions

* `LatticeConjectures.Reflection.flag`: the bijection of the flags.
* `LatticeConjectures.Reflection.spaceHomeomorph`: the homeomorphism of the cellulated spaces.

## Main results

* `LatticeConjectures.Reflection.change_flag`: reflection commutes with the changes.
-/

namespace LatticeConjectures.Reflection

open CombinatorialMapB Function

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D]
  {Γ : CombinatorialMapB D V E F} (σ : V → Bool) {P : Type*} (L : PlaquetteCurves Γ P)
  (hσ : ∀ d, σ (Γ.vert (Γ.flip d)) = σ (Γ.vert d))

/-- A point of a side and a side of the curve there, reflected. -/
def sided : Γ.SidePoint L.mid L.corner × Bool ≃
    (map Γ σ).SidePoint L.mid (corner Γ σ L.corner) × Bool where
  toFun y := (point Γ σ L.mid L.corner y.1, xor y.2 (σ (Γ.vert y.1.1)))
  invFun y := ((point Γ σ L.mid L.corner).symm y.1, xor y.2 (σ ((map Γ σ).vert y.1.1)))
  left_inv y := by
    refine Prod.ext (Equiv.symm_apply_apply _ _) ?_
    change xor (xor _ _) (σ ((map Γ σ).vert (point Γ σ L.mid L.corner y.1).1)) = _
    rw [vert_point, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  right_inv y := by
    obtain ⟨y, s⟩ := y
    obtain ⟨x, rfl⟩ := (point Γ σ L.mid L.corner).surjective y
    simp only [Equiv.symm_apply_apply, vert_point, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-- The bijection of the flags: where `σ` holds the two sides change places. -/
def flag : L.Flag ≃ (curves σ L hσ).Flag where
  toFun f := (⟨point Γ σ L.mid L.corner f.1.1, f.1.2⟩, xor f.2 (σ (Γ.vert f.1.1.1)))
  invFun f := (⟨(point Γ σ L.mid L.corner).symm f.1.1, f.1.2⟩,
    xor f.2 (σ ((map Γ σ).vert f.1.1.1)))
  left_inv f := by
    refine Prod.ext (Subtype.ext (Equiv.symm_apply_apply _ _)) ?_
    change xor (xor _ _) (σ ((map Γ σ).vert (point Γ σ L.mid L.corner f.1.1).1)) = _
    rw [vert_point, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  right_inv f := by
    obtain ⟨⟨y, hy⟩, s⟩ := f
    obtain ⟨x, rfl⟩ := (point Γ σ L.mid L.corner).surjective y
    refine Prod.ext (Subtype.ext (Equiv.apply_symm_apply _ _)) ?_
    simp only [Equiv.symm_apply_apply, vert_point, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-- The point of a reflected flag. -/
theorem flag_point (f : L.Flag) :
    (flag σ L hσ f).1.1 = point Γ σ L.mid L.corner f.1.1 :=
  rfl

/-- The side of a reflected flag. -/
theorem flag_side (f : L.Flag) : (flag σ L hσ f).2 = xor f.2 (σ (Γ.vert f.1.1.1)) :=
  rfl

/-- A step across a corner commutes with reflection. -/
theorem sided_cornerStep :
    Semiconj (sided σ L) L.cornerStep (curves σ L hσ).cornerStep := fun y => by
  obtain ⟨⟨d, c, t, i⟩, s⟩ := y
  cases c
  · rfl
  · change sided σ L (L.chord (joinPoint ⟨d, true, t, i⟩), !s) =
      ((curves σ L hσ).chord (joinPoint (point Γ σ L.mid L.corner ⟨d, true, t, i⟩)),
        !(xor s (σ (Γ.vert d))))
    rw [← point_joinPoint hσ, curves_chord]
    refine Prod.ext rfl ?_
    change xor (!s) (σ (Γ.vert (L.chord _).1)) = _
    rw [L.chord_vert]
    simp [joinPoint]

/-- Reflection commutes with the change of the vertex. -/
theorem otherEnd_flag :
    ∀ f : L.Flag, (curves σ L hσ).otherEnd (flag σ L hσ f) = flag σ L hσ (L.otherEnd f)
  | (⟨⟨d, false, t, i⟩, _⟩, s) => by
    refine Prod.ext (Subtype.ext ?_) ?_
    · exact (point_joinPoint hσ ⟨d, false, t, i⟩).symm
    change (!(xor s (σ (Γ.vert d)))) = xor (!s) (σ (Γ.vert (Γ.flip d)))
    rw [hσ, Bool.not_xor]
  | (⟨⟨_, true, _, _⟩, h⟩, _) => nomatch h

/-- Reflection commutes with the change of the edge. -/
theorem otherEdge_flag (f : L.Flag) :
    (curves σ L hσ).otherEdge (flag σ L hσ f) = flag σ L hσ (L.otherEdge f) := by
  obtain ⟨k, hk, hend⟩ := L.exists_next_middle f
  have hz : (L.cornerStep^[k] (L.chord f.1.1, !f.2)).1.2.1 = false := by
    rw [L.iterate_cornerStep _ _ hk k le_rfl]
    rwa [iterate_succ_apply', PlaquetteCurves.next, joinPoint_side] at hend
  have hy : (curves σ L hσ).cornerStep^[k]
      ((curves σ L hσ).chord (flag σ L hσ f).1.1, !(flag σ L hσ f).2) =
      sided σ L (L.cornerStep^[k] (L.chord f.1.1, !f.2)) := by
    rw [((sided_cornerStep σ L hσ).iterate_right k).eq, flag_point, curves_chord, flag_side]
    refine congrArg _ (Prod.ext rfl ?_)
    change _ = xor (!f.2) (σ (Γ.vert (L.chord f.1.1).1))
    rw [L.chord_vert, Bool.not_xor]
  rw [(curves σ L hσ).otherEdge_eq_iterate_cornerStep (flag σ L hσ f)
      ((congrArg (fun y => y.1.2.1) hy).trans hz),
    L.otherEdge_eq_iterate_cornerStep f hz]
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hy :)) (congrArg Prod.snd hy :)

/-- At a reflected vertex a flag becomes the opposite one. -/
theorem flag_of_true {d : D} (h : σ (Γ.vert d) = true) {t : Bool}
    (i : Fin (Γ.sidePoints L.mid L.corner d false t)) (s : Bool) :
    flag σ L hσ (⟨⟨d, false, t, i⟩, rfl⟩, s) = (⟨⟨d, false, t, i.rev⟩, rfl⟩, !s) := by
  refine Prod.ext (Subtype.ext (sidePoint_ext rfl rfl rfl ?_)) ?_
  · change flipNum (σ (Γ.vert d)) _ _ = _
    simp [h, flipNum, Fin.val_rev]
  · change xor s (σ (Γ.vert d)) = !s
    simp [h]

/-- Elsewhere a flag is unchanged. -/
theorem flag_of_false {d : D} (h : σ (Γ.vert d) = false) {t : Bool}
    (i : Fin (Γ.sidePoints L.mid L.corner d false t)) (s : Bool) :
    flag σ L hσ (⟨⟨d, false, t, i⟩, rfl⟩, s) = (⟨⟨d, false, t, i⟩, rfl⟩, s) := by
  refine Prod.ext (Subtype.ext (sidePoint_ext rfl rfl rfl ?_)) ?_
  · change flipNum (σ (Γ.vert d)) _ _ = _
    simp [h, flipNum]
  · change xor s (σ (Γ.vert d)) = s
    simp [h]

/-- Reflection commutes with the change of the two-cell. -/
theorem otherCell_flag :
    ∀ f : L.Flag, (curves σ L hσ).otherCell (flag σ L hσ f) = flag σ L hσ (L.otherCell f)
  | (⟨⟨d, false, t, i⟩, _⟩, s) => by
    have hi : (i : ℕ) < L.mid (Γ.edge d) t := i.isLt
    cases hs : σ (Γ.vert d) <;> cases s
    all_goals
      first
        | rw [flag_of_false σ L hσ hs]
        | rw [flag_of_true σ L hσ hs]
      simp only [PlaquetteCurves.otherCell, Bool.not_false, Bool.not_true, Fin.val_rev,
        show (map Γ σ).edge d = Γ.edge d from rfl,
        show Γ.sidePoints L.mid L.corner d false t = L.mid (Γ.edge d) t from rfl]
      split_ifs <;> first
        | (exfalso; simp only [sidePoints] at *; omega)
        | (first | rw [flag_of_false σ L hσ hs] | rw [flag_of_true σ L hσ hs]
           refine Prod.ext (Subtype.ext (sidePoint_ext rfl rfl rfl ?_)) ?_ <;>
             first
              | rfl
              | (simp only [Fin.val_rev, sidePoints, cond_false]; omega))
  | (⟨⟨_, true, _, _⟩, h⟩, _) => nomatch h

/-- Reflection commutes with the four changes of a flag. -/
theorem change_flag (k : Fin 4) (f : L.Flag) :
    (curves σ L hσ).change k (flag σ L hσ f) = flag σ L hσ (L.change k f) := by
  fin_cases k
  · exact otherEnd_flag σ L hσ f
  · exact otherEdge_flag σ L hσ f
  · exact otherCell_flag σ L hσ f
  · exact Prod.ext rfl (Bool.not_xor _ _).symm

/-- The cellulated space of reflected curves is that of the curves, tetrahedron by tetrahedron. -/
noncomputable def spaceHomeomorph :
    (L.cellulatedSpace : Type u) ≃ₜ ((curves σ L hσ).cellulatedSpace : Type u) where
  toFun := Quot.lift (fun a => (curves σ L hσ).toCellulatedSpace (flag σ L hσ a.1) a.2)
    fun a b ⟨k, hk, ht, h0⟩ => Quot.sound ⟨k, by
      simp [hk, change_flag, PlaquetteCurves.coe_facePairing], ht, h0⟩
  invFun := Quot.lift (fun a => L.toCellulatedSpace ((flag σ L hσ).symm a.1) a.2)
    fun a b ⟨k, hk, ht, h0⟩ => Quot.sound ⟨k, by
      rw [hk, PlaquetteCurves.coe_facePairing, PlaquetteCurves.coe_facePairing,
        Equiv.symm_apply_eq, ← change_flag, Equiv.apply_symm_apply], ht, h0⟩
  left_inv := Quot.ind fun a => congrArg (fun f => L.toCellulatedSpace f a.2)
    ((flag σ L hσ).symm_apply_apply a.1)
  right_inv := Quot.ind fun a => congrArg (fun f => (curves σ L hσ).toCellulatedSpace f a.2)
    ((flag σ L hσ).apply_symm_apply a.1)
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp
    (continuous_sigma fun f =>
      @continuous_sigmaMk _ (fun _ : (curves σ L hσ).Flag => stdSimplex ℝ (Fin 4)) _
        (flag σ L hσ f)))
  continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp
    (continuous_sigma fun f =>
      @continuous_sigmaMk _ (fun _ : L.Flag => stdSimplex ℝ (Fin 4)) _ ((flag σ L hσ).symm f)))

/-- The homeomorphism keeps the coordinates and carries each flag to the reflected flag. -/
theorem spaceHomeomorph_toCellulatedSpace (f : L.Flag) (t : stdSimplex ℝ (Fin 4)) :
    spaceHomeomorph σ L hσ (L.toCellulatedSpace f t) =
      (curves σ L hσ).toCellulatedSpace (flag σ L hσ f) t :=
  rfl

end LatticeConjectures.Reflection
