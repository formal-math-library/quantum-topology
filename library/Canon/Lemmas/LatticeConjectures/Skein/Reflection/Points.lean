import Canon.CombinatorialMap.PlaquetteSystem
import Canon.Lemmas.LatticeConjectures.Skein.Reflection.Map
import Mathlib.Data.Fin.Rev

/-!
# Reflection of the points on the sides of the hexagons

Where the rotation is inverted the points on every side are counted the other way, and a corner
after a dart becomes the corner after the next one.

## Main definitions

* `LatticeConjectures.Reflection.corner`: the point counts of the corners of the reflected map.
* `LatticeConjectures.Reflection.point`: the bijection of the points.

## Main results

* `LatticeConjectures.Reflection.point_joinPoint`: it commutes with passing to the next hexagon.
-/

namespace LatticeConjectures.Reflection

open CombinatorialMapB

universe u

variable {D : Type u} {V E F : Type*} [Finite D] (Γ : CombinatorialMapB D V E F) (σ : V → Bool)
  (mid : E → Bool → ℕ) (cornerCount : D → ℕ)

/-- Points on the sides are equal when dart, side, sheet and number agree. -/
theorem sidePoint_ext {G : CombinatorialMapB D V E F} {m : E → Bool → ℕ} {k : D → ℕ}
    {x y : G.SidePoint m k} (h₁ : x.1 = y.1) (h₂ : x.2.1 = y.2.1) (h₃ : x.2.2.1 = y.2.2.1)
    (h₄ : (x.2.2.2 : ℕ) = y.2.2.2) : x = y := by
  obtain ⟨d, c, t, i⟩ := x
  obtain ⟨d', c', t', i'⟩ := y
  dsimp only at h₁ h₂ h₃ h₄
  subst h₁ h₂ h₃
  rw [Fin.ext h₄]

/-- A number counted the other way round when `b` holds. -/
def flipNum (b : Bool) (n i : ℕ) : ℕ :=
  if b then n - (i + 1) else i

/-- A number counted either way stays below the count. -/
theorem flipNum_lt {b : Bool} {n i : ℕ} (h : i < n) : flipNum b n i < n := by
  unfold flipNum
  split_ifs <;> omega

/-- Counting the other way twice gives the number back. -/
theorem flipNum_flipNum {b : Bool} {n i : ℕ} (h : i < n) : flipNum b n (flipNum b n i) = i := by
  unfold flipNum
  split_ifs <;> omega

/-- The corner after `d` of the reflected map is the old corner after this dart. -/
def cornerSource (d : D) : D :=
  if σ (Γ.vert d) then Γ.rot.symm d else d

/-- The corner after `d` becomes the new corner after this dart. -/
def cornerTarget (d : D) : D :=
  if σ (Γ.vert d) then Γ.rot d else d

/-- A turn backwards keeps the vertex. -/
theorem vert_rot_symm (d : D) : Γ.vert (Γ.rot.symm d) = Γ.vert d := by
  simpa using (Γ.vert_rot_apply (Γ.rot.symm d)).symm

/-- The source of the target of a corner is the corner. -/
theorem cornerSource_cornerTarget (d : D) :
    cornerSource Γ σ (cornerTarget Γ σ d) = d := by
  cases h : σ (Γ.vert d) <;> simp [cornerSource, cornerTarget, h, Γ.vert_rot_apply]

/-- The target of the source of a corner is the corner. -/
theorem cornerTarget_cornerSource (d : D) :
    cornerTarget Γ σ (cornerSource Γ σ d) = d := by
  cases h : σ (Γ.vert d) <;> simp [cornerSource, cornerTarget, h, vert_rot_symm]

/-- A moved corner stays at its vertex. -/
theorem vert_cornerTarget (d : D) : Γ.vert (cornerTarget Γ σ d) = Γ.vert d := by
  unfold cornerTarget
  split_ifs
  · exact Γ.vert_rot_apply d
  · rfl

/-- A moved corner comes from the same vertex. -/
theorem vert_cornerSource (d : D) : Γ.vert (cornerSource Γ σ d) = Γ.vert d := by
  rw [← vert_cornerTarget Γ σ, cornerTarget_cornerSource]

/-- The number of points on the corner after `d` of the reflected map. -/
def corner (d : D) : ℕ :=
  cornerCount (cornerSource Γ σ d)

variable {Γ σ mid cornerCount}

/-- The dart of a reflected point. -/
def pointDart (x : Γ.SidePoint mid cornerCount) : D :=
  bif x.2.1 then cornerTarget Γ σ x.1 else x.1

/-- The point count of the side of a reflected point is that of the side of the point. -/
theorem sidePoints_pointDart (x : Γ.SidePoint mid cornerCount) :
    (map Γ σ).sidePoints mid (corner Γ σ cornerCount) (pointDart (σ := σ) x) x.2.1 x.2.2.1 =
      Γ.sidePoints mid cornerCount x.1 x.2.1 x.2.2.1 := by
  obtain ⟨d, c, t, i⟩ := x
  cases c
  · rfl
  · exact congrArg cornerCount (cornerSource_cornerTarget Γ σ d)

/-- The reflected point. -/
def pointFun (x : Γ.SidePoint mid cornerCount) :
    (map Γ σ).SidePoint mid (corner Γ σ cornerCount) :=
  ⟨pointDart (σ := σ) x, x.2.1, x.2.2.1,
    ⟨flipNum (σ (Γ.vert x.1)) (Γ.sidePoints mid cornerCount x.1 x.2.1 x.2.2.1) x.2.2.2,
      by rw [sidePoints_pointDart]; exact flipNum_lt x.2.2.2.isLt⟩⟩

/-- The dart of the point that reflects to a point. -/
def pointInvDart (y : (map Γ σ).SidePoint mid (corner Γ σ cornerCount)) : D :=
  bif y.2.1 then cornerSource Γ σ y.1 else y.1

/-- The point count of the side from which a point is reflected. -/
theorem sidePoints_pointInvDart (y : (map Γ σ).SidePoint mid (corner Γ σ cornerCount)) :
    Γ.sidePoints mid cornerCount (pointInvDart y) y.2.1 y.2.2.1 =
      (map Γ σ).sidePoints mid (corner Γ σ cornerCount) y.1 y.2.1 y.2.2.1 := by
  obtain ⟨d, c, t, i⟩ := y
  cases c <;> rfl

variable (Γ σ mid cornerCount) in
/-- The bijection between the points of a map and of the reflected map. -/
def point : Γ.SidePoint mid cornerCount ≃ (map Γ σ).SidePoint mid (corner Γ σ cornerCount) where
  toFun := pointFun
  invFun y := ⟨pointInvDart y, y.2.1, y.2.2.1,
    ⟨flipNum (σ (Γ.vert y.1)) ((map Γ σ).sidePoints mid (corner Γ σ cornerCount) y.1 y.2.1 y.2.2.1)
      y.2.2.2, by rw [sidePoints_pointInvDart]; exact flipNum_lt y.2.2.2.isLt⟩⟩
  left_inv x := by
    obtain ⟨d, c, t, i⟩ := x
    refine sidePoint_ext ?_ rfl rfl ?_
    · cases c
      · rfl
      · exact cornerSource_cornerTarget Γ σ d
    · cases c
      · exact flipNum_flipNum i.isLt
      · simp only [pointFun, pointDart, cond_true, vert_cornerTarget, sidePoints, corner,
          cornerSource_cornerTarget]
        exact flipNum_flipNum i.isLt
  right_inv y := by
    obtain ⟨d, c, t, i⟩ := y
    refine sidePoint_ext ?_ rfl rfl ?_
    · cases c
      · rfl
      · exact cornerTarget_cornerSource Γ σ d
    · cases c
      · exact flipNum_flipNum i.isLt
      · simp only [pointFun, pointInvDart, cond_true, sidePoints, corner]
        rw [vert_cornerSource]
        exact flipNum_flipNum i.isLt

/-- A reflected point has the sheet of the point. -/
theorem point_sheet (x : Γ.SidePoint mid cornerCount) :
    (point Γ σ mid cornerCount x).2.2.1 = x.2.2.1 :=
  rfl

/-- A reflected point is at the vertex of the point. -/
theorem vert_point (x : Γ.SidePoint mid cornerCount) :
    (map Γ σ).vert (point Γ σ mid cornerCount x).1 = Γ.vert x.1 := by
  change Γ.vert (pointDart (σ := σ) x) = Γ.vert x.1
  obtain ⟨d, c, t, i⟩ := x
  cases c
  · rfl
  · exact vert_cornerTarget Γ σ d

/-- Reflection commutes with passing to the next hexagon. -/
theorem point_joinPoint (hσ : ∀ d, σ (Γ.vert (Γ.flip d)) = σ (Γ.vert d)) :
    ∀ x : Γ.SidePoint mid cornerCount,
      point Γ σ mid cornerCount (joinPoint x) = joinPoint (point Γ σ mid cornerCount x)
  | ⟨_, true, _, _⟩ => sidePoint_ext rfl rfl rfl rfl
  | ⟨d, false, t, i⟩ => by
    refine sidePoint_ext rfl rfl rfl ?_
    change flipNum (σ (Γ.vert (Γ.flip d))) (mid (Γ.edge (Γ.flip d)) t)
        (mid (Γ.edge d) t - (i + 1)) =
      mid (Γ.edge d) t - (flipNum (σ (Γ.vert d)) (mid (Γ.edge d) t) i + 1)
    have hi : (i : ℕ) < mid (Γ.edge d) t := i.isLt
    rw [hσ, Γ.edge_flip_apply]
    unfold flipNum
    split_ifs <;> omega

end LatticeConjectures.Reflection
