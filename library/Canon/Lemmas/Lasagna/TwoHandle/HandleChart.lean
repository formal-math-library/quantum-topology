/-
Charts of the open 2-handles of a 2-handlebody that run straight into the 0-handle.
-/
import Canon.Lasagna.Cable
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Handle charts

A handle chart of a 2-handlebody with maps `g` of the 0-handle and `η` of the handles gives for
every handle an open embedding of the product of the discs of radii `2` and `1` in the interior.
Over `‖w‖ ≤ 1` it lies in the handle, and over `1 ≤ ‖w‖ < 2` it is the radial product
`g ((2 - ‖w‖) • T (arg w, z))` in the 0-handle: so the flat discs `w ↦ H (w, p)` continue the
rays of the parallels smoothly, and in these coordinates all standard pieces of fillings are flat.

The discs `H ({0} × D)` are the cocores.  Composing the first coordinate with a diffeomorphism
that is the identity outside the open unit disc moves them and keeps all flat discs.

## Main definitions

* `Lasagna.HandleChart o g η T`: handle charts.
* `Lasagna.HandleChart.shift`: the chart with moved cocores.
* `Lasagna.HandleChart.coreCarrier`, `coreFrames`, `coreNormal`: the parallel flat discs outside
  the ball `g (r B)`, oriented and framed like the strands of a cable.
* `Lasagna.HandleChart.IsStandard`: a filling made of these discs and a diagram shrunk into
  `g (r B)`.
* `Lasagna.HandleChart.IsTransverse`: balls off the cocores and surface transverse to them.
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace Lasagna

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {W : Type}
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]

/-- The domain of the chart of a handle: the product of the open discs of radii `2` and `1`. -/
def handleDomain : Set (ℂ × ℂ) := ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) 1

/-- Charts of the open handles that continue the radial products of the 0-handle. -/
structure HandleChart (o : Manifold.Orientation (𝓡∂ 4) W) (g : EuclideanSpace ℝ (Fin 4) → W)
    (η : Fin m → ℂ × ℂ → W) (T : Knot.Tube L) where
  /-- The chart of the `i`-th handle. -/
  toFun : Fin m → ℂ × ℂ → W
  /-- It is an open smooth map with bijective differential. -/
  isLocalDiffeomorphAt' : ∀ i, ∀ q ∈ handleDomain,
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (toFun i) q
  /-- The charts are injective and disjoint. -/
  injective' : ∀ i j, ∀ q ∈ handleDomain, ∀ q' ∈ handleDomain,
    toFun i q = toFun j q' → i = j ∧ q = q'
  /-- The charts lie in the interior. -/
  isInteriorPoint' : ∀ i, ∀ q ∈ handleDomain, (𝓡∂ 4).IsInteriorPoint (toFun i q)
  /-- Outside the unit disc the chart is the radial product in the 0-handle. -/
  eq_radial' : ∀ i (w z : ℂ), 1 ≤ ‖w‖ → ‖w‖ < 2 → ‖z‖ < 1 →
    toFun i (w, z) = g ((2 - ‖w‖) • (T i (Complex.arg w, z) : EuclideanSpace ℝ (Fin 4)))
  /-- Over the closed unit disc the chart lies in the handle. -/
  mem_handle' : ∀ i (w z : ℂ), ‖w‖ ≤ 1 → ‖z‖ < 1 →
    toFun i (w, z) ∈ η i '' (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1)
  /-- Over the closed unit disc the chart misses the open 0-handle. -/
  notMem_ball' : ∀ i (w z : ℂ), ‖w‖ ≤ 1 → ‖z‖ < 1 →
    toFun i (w, z) ∉ g '' ball (0 : EuclideanSpace ℝ (Fin 4)) 1
  /-- The open 0-handle and the charts cover the interior. -/
  exists_of_isInteriorPoint' : ∀ x, (𝓡∂ 4).IsInteriorPoint x →
    x ∈ g '' ball (0 : EuclideanSpace ℝ (Fin 4)) 1 ∨ ∃ i, ∃ q ∈ handleDomain, toFun i q = x

namespace HandleChart

variable {o : Manifold.Orientation (𝓡∂ 4) W} {g : EuclideanSpace ℝ (Fin 4) → W}
  {η : Fin m → ℂ × ℂ → W} {T : Knot.Tube L}

instance : CoeFun (HandleChart o g η T) fun _ => Fin m → ℂ × ℂ → W := ⟨toFun⟩

variable (H : HandleChart o g η T)

/-- A bijection of the plane that fixes the points outside the open unit disc keeps the disc. -/
theorem norm_apply_lt_one (A : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) (hA : ∀ w, 1 ≤ ‖w‖ → A w = w)
    {w : ℂ} (hw : ‖w‖ < 1) : ‖A w‖ < 1 := by
  by_contra h
  have h' : A w = w := A.injective (hA _ (not_lt.1 h))
  rw [h'] at h
  exact h hw

/-- The handle chart with the first coordinates composed with the diffeomorphisms `A i`, which
fix the points outside the open unit disc: its cocores lie at `A i 0`. -/
def shift (A : Fin m → ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) (hA : ∀ i w, 1 ≤ ‖w‖ → A i w = w) :
    HandleChart o g η T where
  toFun i q := H i (A i q.1, q.2)
  isLocalDiffeomorphAt' i q hq := by
    have hq' : (A i q.1, q.2) ∈ handleDomain := by
      refine ⟨?_, hq.2⟩
      rw [mem_ball_zero_iff]
      rcases lt_or_ge ‖q.1‖ 1 with h | h
      · exact (norm_apply_lt_one (A i) (hA i) h).trans one_lt_two
      · rw [hA i _ h]; exact mem_ball_zero_iff.1 hq.1
    let P : Diffeomorph 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) (ℂ × ℂ) ∞ :=
      { toEquiv := Equiv.prodCongr (A i).toEquiv (Equiv.refl ℂ)
        contMDiff_toFun := contMDiff_iff_contDiff.2
          ((contMDiff_iff_contDiff.1 (A i).contMDiff).prodMap contDiff_id)
        contMDiff_invFun := contMDiff_iff_contDiff.2
          ((contMDiff_iff_contDiff.1 (A i).symm.contMDiff).prodMap contDiff_id) }
    exact IsLocalDiffeomorphAt.comp (hf := P.isLocalDiffeomorph q)
      (hg := H.isLocalDiffeomorphAt' i _ hq')
  injective' i j q hq q' hq' e := by
    have hd : ∀ k, ∀ r ∈ handleDomain, (A k r.1, r.2) ∈ handleDomain := fun k r hr => by
      refine ⟨?_, hr.2⟩
      rw [mem_ball_zero_iff]
      rcases lt_or_ge ‖r.1‖ 1 with h | h
      · exact (norm_apply_lt_one (A k) (hA k) h).trans one_lt_two
      · rw [hA k _ h]; exact mem_ball_zero_iff.1 hr.1
    obtain ⟨rfl, h⟩ := H.injective' i j _ (hd i q hq) _ (hd j q' hq') e
    exact ⟨rfl, Prod.ext ((A i).injective (congrArg Prod.fst h)) (congrArg Prod.snd h :)⟩
  isInteriorPoint' i q hq := by
    refine H.isInteriorPoint' i _ ⟨?_, hq.2⟩
    rw [mem_ball_zero_iff]
    rcases lt_or_ge ‖q.1‖ 1 with h | h
    · exact (norm_apply_lt_one (A i) (hA i) h).trans one_lt_two
    · rw [hA i _ h]; exact mem_ball_zero_iff.1 hq.1
  eq_radial' i w z h1 h2 h3 := by
    show H i (A i w, z) = _
    rw [hA i w h1]
    exact H.eq_radial' i w z h1 h2 h3
  mem_handle' i w z h1 h2 := by
    refine H.mem_handle' i _ z ?_ h2
    rcases h1.lt_or_eq with h | h
    · exact (norm_apply_lt_one (A i) (hA i) h).le
    · rw [hA i _ h.ge]; exact h.le
  notMem_ball' i w z h1 h2 := by
    refine H.notMem_ball' i _ z ?_ h2
    rcases h1.lt_or_eq with h | h
    · exact (norm_apply_lt_one (A i) (hA i) h).le
    · rw [hA i _ h.ge]; exact h.le
  exists_of_isInteriorPoint' x hx := by
    rcases H.exists_of_isInteriorPoint' x hx with h | ⟨i, q, hq, rfl⟩
    · exact Or.inl h
    refine Or.inr ⟨i, ((A i).symm q.1, q.2), ⟨?_, hq.2⟩, by simp⟩
    rw [mem_ball_zero_iff]
    rcases lt_or_ge ‖(A i).symm q.1‖ 1 with h | h
    · exact h.trans one_lt_two
    · have h' := hA i _ h
      rw [Diffeomorph.apply_symm_apply] at h'
      rw [← h']
      exact mem_ball_zero_iff.1 hq.1

/-- The cocores of the chart: the discs `w = 0`. -/
def cocores : Set W := ⋃ i, (fun z : ℂ => H i (0, z)) '' ball 0 1

/-- The tangent vector `v` of `ℂ × ℂ` at `q`, carried by the chart. -/
def push (i : Fin m) (q v : ℂ × ℂ) : TangentBundle (𝓡∂ 4) W :=
  tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H i) ⟨q, v⟩

variable (k : (Fin m → ℕ) × (Fin m → ℕ)) (r : ℝ)

/-- The flat discs through the coordinates of the strands of a cable, as far as `g (r B)`. -/
def coreCarrier : Set W :=
  {x | ∃ (a : Strand k) (w : ℂ), ‖w‖ ≤ 2 - r ∧ x = H a.1 (w, a.point)}

/-- The positive bases of these discs: (out of the ball, direction of the strand) is positive. -/
def coreFrames : Set (TangentBundle (𝓡∂ 4) W × TangentBundle (𝓡∂ 4) W) :=
  {p | ∃ (a : Strand k) (w u v : ℂ), ‖w‖ ≤ 2 - r ∧
    a.direction * (u.re * v.im - u.im * v.re) < 0 ∧
    p = (H.push a.1 (w, a.point) (u, 0), H.push a.1 (w, a.point) (v, 0))}

/-- The framing of these discs: the constant vector `I` of the second coordinate. -/
def coreNormal : Set (TangentBundle (𝓡∂ 4) W) :=
  {x | ∃ (a : Strand k) (w : ℂ), ‖w‖ ≤ 2 - r ∧ x = H.push a.1 (w, a.point) (0, Complex.I)}

variable [T2Space W] {k}

/-- The filling `F` is standard, with the diagram `D`: its balls and, inside `g (r B)`, its
surface are those of `D` shrunk by `r` into the 0-handle, and the rest of its surface consists of
the flat discs. -/
def IsStandard {ι : Type} [Finite ι] {Ls : ι → SphereLink} (D : Diagram Ls (cable T k))
    (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls) : Prop :=
  r ∈ Ioo (0 : ℝ) 1 ∧
    (∀ j, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (F.ball j).toFun p = g (r • (D.ball j).toFun p)) ∧
    F.surface.carrier = H.coreCarrier k r ∪ (fun x => g (r • x)) '' D.surface.carrier ∧
    F.surface.frames = H.coreFrames k r ∪
      Prod.map (tangentMap (𝓡 4) (𝓡∂ 4) fun x => g (r • x))
        (tangentMap (𝓡 4) (𝓡∂ 4) fun x => g (r • x)) '' D.surface.frames ∧
    F.surface.normal = H.coreNormal k r ∪
      tangentMap (𝓡 4) (𝓡∂ 4) (fun x => g (r • x)) '' D.surface.normal

/-- The filling `C` is made of the flat discs around one ball `g (r B)`. -/
def IsCores (C : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k) :
    Prop :=
  r ∈ Ioo (0 : ℝ) 1 ∧
    (∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (C.ball 0).toFun p = g (r • p)) ∧
    C.surface.carrier = H.coreCarrier k r ∧ C.surface.frames = H.coreFrames k r ∧
    C.surface.normal = H.coreNormal k r

variable {r}

/-- Balls with images `B` and a surface with positive bases `P` are transverse to the cocores:
the balls miss them and at every common point the plane of the surface and that of the cocore
span the tangent space. -/
def IsTransverse {ι : Type} (B : ι → Set W)
    (P : Set (TangentBundle (𝓡∂ 4) W × TangentBundle (𝓡∂ 4) W)) : Prop :=
  (∀ j, Disjoint (B j) H.cocores) ∧
    ∀ p ∈ P, ∀ (i : Fin m) (z : ℂ), ‖z‖ < 1 → p.1.proj = H i (0, z) →
      Submodule.span ℝ
          ({p.1.snd, p.2.snd} : Set (EuclideanSpace ℝ (Fin 4))) ⊔
        Submodule.span ℝ (range fun v : ℂ =>
          ((H.push i (0, z) (0, v)).snd : EuclideanSpace ℝ (Fin 4))) = ⊤

end HandleChart

end Lasagna

end
