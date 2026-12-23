/-
The value of a framed tangle with disks: rings in place of the disks.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.Moved
import Canon.Lemmas.FurtherNotions.CubeReplace.AllCubes
import Canon.Lemmas.FurtherNotions.KirbyValue.DrawnTangle

/-!
# The value of a framed tangle with disks

A Kirby tangle consists of a framed tangle and of disks, which are spanned by the dotted unknots.
Suppose that the tangle is drawn as a ribbon diagram of strands and that it passes through each disk
in a row of vertical strands, seen through a window: an embedding of the cube that keeps the levels.
The value of the Kirby tangle is that of the ribbon diagram with rings in the windows.  In general
an isotopy of the box first brings the Kirby tangle into such a position.

## Main definitions

* `Kirby.DiskValue.IsWindow`: windows of disks.
* `Kirby.DiskValue.IsRinged`: a ribbon diagram with rings in place of disks.
* `Kirby.DiskValue.HasArrow`, `Kirby.DiskValue.HasVal`: the value of a framed tangle with disks.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB TangleB Manifold
open Kirby.KirbyTangleCat FurtherNotions FurtherNotions.KirbyPlug FurtherNotions.KirbyPlug.Enlargement
open FurtherNotions.CubeReplace FurtherNotions.KirbyValue
open scoped ContDiff

universe w v u

noncomputable section

namespace Kirby.DiskValue

/-- **A window** of the disk `Δ` is an embedding `Ω` of the cube into the open cube that keeps the
levels.  It carries a round disk about the centre of the middle level to `Δ`.  In the window the
figure `T` is the row of vertical strands over `X`, which pass through the disk. -/
structure IsWindow {V : Type u} [Category.{v} V] (T : Figure V) (Δ : Set (ℝ × ℝ × ℝ))
    (Ω : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (X : Boundary V) : Prop where
  contDiff : ContDiff ℝ ∞ Ω
  injOn : InjOn Ω (Icc 0 1)
  mem_openCube : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, Ω x ∈ openCube
  det_pos : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
    0 < det3 (fderiv ℝ Ω x (1, 0, 0)) (fderiv ℝ Ω x (0, 1, 0)) (fderiv ℝ Ω x (0, 0, 1))
  level : ∃ h r : ℝ, 0 < r ∧ ∀ x, (Ω x).2.2 = h + r * x.2.2
  isCentred : X.IsCentred
  meetsIn : MeetsIn T Ω X.cylinder
  disk : ∃ r ∈ Ioo (0 : ℝ) (1 / 2),
    Δ = Ω '' {x | (x.1 - 1 / 2) ^ 2 + (x.2.1 - 1 / 2) ^ 2 ≤ r ^ 2 ∧ x.2.2 = 1 / 2} ∧
      ∀ a ∈ X.pts, |a.1.2 - 1 / 2| < r

attribute [local instance] KirbyValue.rightRigidCategory strandPairing

variable {E : Enlargement.{w} kirbyRings} {A B : Boundary E.Obj}

/-- **Rings in place of disks.**  The diagram `D` of strands has disjoint windows for the disks `𝒟`.
The diagram `R` agrees with it outside the windows, and in each window it consists of a diagram with
the value of the ring round the strands. -/
def IsRinged (D R : Diagram A B) (𝒟 : Set (Set (ℝ × ℝ × ℝ))) : Prop :=
  D.graph.coupons = 0 ∧ IsColoured ⟨strand⟩ D ∧
    ∃ (n : ℕ) (Δ : Fin n → Set (ℝ × ℝ × ℝ)) (Ω : Fin n → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
      (X : Fin n → Boundary E.Obj) (F : ∀ i, Diagram (X i) (X i)), 𝒟 = range Δ ∧
      (Pairwise fun i j => Disjoint (Ω i '' Icc 0 1) (Ω j '' Icc 0 1)) ∧
      outside (⋃ i, Ω i '' Icc 0 1) R.figure = outside (⋃ i, Ω i '' Icc 0 1) D.figure ∧
      ∀ i, MeetsIn R.figure (Ω i) (F i).figure ∧ ∃ h : IsWindow D.figure (Δ i) (Ω i) (X i),
        (F i).presentedVal (E.isRibbon_twistIso isRibbon_twist) h.isCentred h.isCentred =
          E.rings.ring (X i).evalObj

/-- The point of the unit cube for a point of the box `[0, 1] × [-1, 1] × [0, 1]`. -/
def toCube (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((1 - p.2.1) / 2, p.1, p.2.2)

/-- **The value** of the framed tangle `T` in the box `[0, 1] × [-1, 1] × [0, 1]` with the disks `𝒟`
is the morphism `f`: an isotopy of the box carries the half planes of `T` to those of a diagram of
strands, which has the value `f` after the disks have been replaced by rings. -/
def HasArrow (E : Enlargement.{w} kirbyRings) {a c : ℕ} (T : FramedTangleB a c)
    (𝒟 : Set (Set (ℝ × ℝ × ℝ))) (f : Arrow E.Obj) : Prop :=
  ∃ (Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (A B : Boundary E.Obj) (hA : A.IsCentred) (hB : B.IsCentred)
    (D R : Diagram A B), IsSupportedFamily (openBox 1 1) Θ ∧
      (fun z => (z.1, z.2.2.1)) '' D.figure.1 = pushPair (toCube ∘ Θ 1) '' halfPlanes T ∧
      IsRinged D R ((toCube ∘ Θ 1 '' ·) '' 𝒟) ∧
      Arrow.mk (R.presentedVal (E.isRibbon_twistIso isRibbon_twist) hA hB) = f

/-- The value of the framed tangle `T` with the disks `𝒟` is the morphism `v` of Kirby tangles. -/
def HasVal (E : Enlargement.{w} kirbyRings) {a c : ℕ} (T : FramedTangleB a c)
    (𝒟 : Set (Set (ℝ × ℝ × ℝ))) {k l : ℕ} (v : KirbyTangleCat.mk k ⟶ .mk l) : Prop :=
  HasArrow E T 𝒟 (Arrow.mk (incl v : (⟨.mk k⟩ : E.Obj) ⟶ ⟨.mk l⟩))

end Kirby.DiskValue

end
