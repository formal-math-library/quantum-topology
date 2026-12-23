import Canon.Lemmas.FloerAnalysis.SURG.WindingMaps
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.KnotFloer.SurgeryFormula.LevelTriangles

/-!
# The map of a large surgery over `F₂[U]`

In the triple of a winding frame with the basepoint `w` the classes of triangles whose
multiplicities at `z` and at `w` differ by `t - A v`, for their third corner `v`, give a map over
`F₂[U]` from the surgered diagram to the knot's diagram of level at most `t`.  Its part onto the
hook of `t` consists of the counts of the column and of the row, so it is bijective on a class on
which those are triangular; then the plus complex of the class is `A⁺ₜ` of the knot.

## Main definitions

* `FurtherProofs.DInvariant.FloerAnalysis.Surgery.WindingFrame.levelSelection`: the classes.
* `FurtherProofs.DInvariant.FloerAnalysis.Surgery.WindingFrame.HasMinusCounts`: what is used of
  the counts.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.Surgery.WindingFrame.exists_classMap`: the map on a
  class, with bijective part onto the hook. -/

noncomputable section

open scoped Manifold ContDiff

open HeegaardFloer KnotFloer FurtherProofs.DInvariant.KnotFloer.SurgeryFormula Set Finsupp

namespace FurtherProofs.DInvariant.FloerAnalysis.Surgery

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery

open FurtherProofs.DInvariant

/-- The coefficient ring, polynomials in one variable over the field with two elements. -/
@[reducible] private def FU : Type := MvPolynomial (Fin 1) (ZMod 2)

namespace WindingFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (F : WindingFrame S d) (a b : ℕ) (A : SymmetricProductSpace S d → ℤ) (t : ℤ)

/-- The classes of triangles whose multiplicities at `z` and at `w` differ by `t - A v` for their
third corner `v`. -/
@[reducible] def levelSelection (x y v : SymmetricProductSpace S d)
    (ψ : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ F.winding a b))
      (torus (range ∘ F.core)) x y v) : Prop :=
  LevelTriangles.selection (range ∘ F.lower) (range ∘ F.winding a b) (range ∘ F.core) F.wPoint
    F.zPoint A t x y v ψ

/-- The counts of the winding triple for the levels `A`, the class `t`, the paths `Jab`, `Jbc`,
`Jac`, the family `K` and the second vertex `θ` have the properties that the map over `F₂[U]`
needs. -/
@[reducible] def HasMinusCounts
    (Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (K : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (θ : ↥(torus (range ∘ F.winding a b) ∩ torus (range ∘ F.core))) : Prop :=
  LevelTriangles.HasCounts (range ∘ F.lower) (range ∘ F.winding a b) (range ∘ F.core) F.wPoint
    F.zPoint A t Jab Jbc Jac K θ

variable {F a b A t}

/-- The two basepoints are off the circles of each of the three families. -/
theorem points_notMem_circles :
    ((∀ k, F.wPoint ∉ (range ∘ F.lower) k) ∧ (∀ k, F.wPoint ∉ (range ∘ F.winding a b) k) ∧
        ∀ k, F.wPoint ∉ (range ∘ F.core) k) ∧
      (∀ k, F.zPoint ∉ (range ∘ F.lower) k) ∧ (∀ k, F.zPoint ∉ (range ∘ F.winding a b) k) ∧
        ∀ k, F.zPoint ∉ (range ∘ F.core) k :=
  let ⟨hw, hz⟩ := F.points_notMem_familySet a b
  ⟨⟨(F.tripleW a b).notMem_circle hw 0, (F.tripleW a b).notMem_circle hw 1,
      (F.tripleW a b).notMem_circle hw 2⟩,
    (F.tripleW a b).notMem_circle hz 0, (F.tripleW a b).notMem_circle hz 1,
    (F.tripleW a b).notMem_circle hz 2⟩

variable {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {K : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {θ : ↥(torus (range ∘ F.winding a b) ∩ torus (range ∘ F.core))}

/-- On the column the selected triangles are those of the hat theory at `w`. -/
theorem natCard_selected_eq_column (x : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.winding a b)))
    (v : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core))) :
    Nat.card {u : MinusTriangle.SelectedTriangles (range ∘ F.lower) (range ∘ F.winding a b)
        (range ∘ F.core) K (F.levelSelection a b A t) x.1 θ.1 v.1 //
      IsTriangleMultiplicity F.wPoint u.1.1.1 (0 : ℤ)} =
    Nat.card ((F.tripleW a b).TrianglePoints (F.columnSelection a b (fun v => A v.1) t) 0
      (fun _ _ _ ψ => ↥(triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ)) x θ v) := by
  obtain ⟨-, hz₁, hz₂, hz₃⟩ := points_notMem_circles (F := F) (a := a) (b := b)
  refine Nat.card_congr
    { toFun := fun u => ⟨⟨u.1.1.1.1, (F.tripleW a b).isWFreeTriangle_of_zero fun _ => u.2,
        u.1.1.1.2, ?_⟩, u.1.1.2⟩
      invFun := fun u => ⟨⟨⟨⟨u.1.1, u.1.2.2.1⟩, u.2⟩, 0, t - A v.1,
        (u.1.2.1 ⟨0, one_pos⟩ 0).2 rfl,
        u.1.2.2.2, sub_zero _⟩, (u.1.2.1 ⟨0, one_pos⟩ 0).2 rfl⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  obtain ⟨n, hn, -⟩ := existsUnique_isTriangleMultiplicity hz₁ hz₂ hz₃ u.1.1.1.1
  have := (LevelTriangles.selection_iff points_notMem_circles.1 points_notMem_circles.2 u.2 hn).1 u.1.2
  obtain rfl : n = t - A v.1 := by omega
  exact hn

/-- On the row they are those of the hat theory at `z`. -/
theorem natCard_selected_eq_row (x : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.winding a b)))
    (v : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core))) :
    Nat.card {u : MinusTriangle.SelectedTriangles (range ∘ F.lower) (range ∘ F.winding a b)
        (range ∘ F.core) K (F.levelSelection a b A t) x.1 θ.1 v.1 //
      IsTriangleMultiplicity F.wPoint u.1.1.1 (A v.1 - t)} =
    Nat.card ((F.tripleZ a b).TrianglePoints (F.rowSelection a b (fun v => A v.1) t) 0
      (fun _ _ _ ψ => ↥(triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ)) x θ v) := by
  obtain ⟨-, hz₁, hz₂, hz₃⟩ := points_notMem_circles (F := F) (a := a) (b := b)
  refine Nat.card_congr
    { toFun := fun u => ⟨⟨u.1.1.1.1, (F.tripleZ a b).isWFreeTriangle_of_zero fun _ => ?_,
        u.1.1.1.2, u.2⟩, u.1.1.2⟩
      invFun := fun u => ⟨⟨⟨⟨u.1.1, u.1.2.2.1⟩, u.2⟩, A v.1 - t, 0, u.1.2.2.2,
        (u.1.2.1 ⟨0, one_pos⟩ 0).2 rfl,
        (zero_sub _).trans (neg_sub _ _)⟩, u.1.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  obtain ⟨n, hn, -⟩ := existsUnique_isTriangleMultiplicity hz₁ hz₂ hz₃ u.1.1.1.1
  have := (LevelTriangles.selection_iff points_notMem_circles.1 points_notMem_circles.2 u.2 hn).1 u.1.2
  obtain rfl : n = 0 := by omega
  exact hn

/-- **The map on one class.**  Where the label is kept by the discs of index one and the counts of
the column and of the row are triangular, it is a chain map with bijective part onto the hook. -/
theorem exists_classMap (h : F.HasMinusCounts a b A t Jab Jbc Jac K θ) {L : Type*}
    {lab : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.winding a b)) → L} {l : L}
    (hlab : ∀ x y, minusDifferential (range ∘ F.lower) (range ∘ F.winding a b)
      (fun _ : Fin 1 => F.wPoint) Jab (single x 1) y ≠ 0 → lab y = lab x)
    (e : {x // lab x ∈ ({l} : Set L)} ≃
      ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)))
    (diag : ∀ x, ((if A (e x).1 ≤ t then
        Nat.card ((F.tripleW a b).TrianglePoints (F.columnSelection a b (fun v => A v.1) t) 0
          (fun _ _ _ ψ => ↥(triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ)) x.1 θ (e x))
      else Nat.card ((F.tripleZ a b).TrianglePoints (F.rowSelection a b (fun v => A v.1) t) 0
          (fun _ _ _ ψ => ↥(triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ)) x.1 θ (e x))) : ZMod 2) = 1)
    {R : {x // lab x ∈ ({l} : Set L)} → {x // lab x ∈ ({l} : Set L)} → Prop}
    (offDiag : ∀ x y, x ≠ y → ((if A (e y).1 ≤ t then
        Nat.card ((F.tripleW a b).TrianglePoints (F.columnSelection a b (fun v => A v.1) t) 0
          (fun _ _ _ ψ => ↥(triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ)) x.1 θ (e y))
      else Nat.card ((F.tripleZ a b).TrianglePoints (F.rowSelection a b (fun v => A v.1) t) 0
          (fun _ _ _ ψ => ↥(triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ)) x.1 θ (e y))) : ZMod 2) ≠ 0 →
      R x y)
    (acyclic : ∀ x, ¬ Relation.TransGen R x x) :
    ∃ f : ({x // lab x ∈ ({l} : Set L)} →₀ FU) →ₗ[FU]
        (↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) →₀ FU),
      HasLevelLE f (fun v => A v.1) t ∧ Function.Bijective (hookPart f (fun v => A v.1) t) ∧
      (∀ x v (k : ℕ), (f (single x 1) v).coeff (single 0 k) =
        (Nat.card {u : MinusTriangle.SelectedTriangles (range ∘ F.lower) (range ∘ F.winding a b)
            (range ∘ F.core) K (F.levelSelection a b A t) x.1.1 θ.1 v.1 //
          IsTriangleMultiplicity F.wPoint u.1.1.1 (k : ℤ)} : ZMod 2)) ∧
      f ∘ₗ classPart lab l (minusDifferential (range ∘ F.lower) (range ∘ F.winding a b)
          (fun _ : Fin 1 => F.wPoint) Jab) =
        minusDifferential (range ∘ F.lower) (range ∘ F.core) (fun _ : Fin 1 => F.wPoint) Jac ∘ₗ
          f := by
  obtain ⟨hw, hz⟩ := points_notMem_circles (F := F) (a := a) (b := b)
  have key : ∀ x y : {x // lab x ∈ ({l} : Set L)},
      (Nat.card {u : MinusTriangle.SelectedTriangles (range ∘ F.lower) (range ∘ F.winding a b)
          (range ∘ F.core) K (F.levelSelection a b A t) x.1.1 θ.1 (e y).1 //
        IsTriangleMultiplicity F.wPoint u.1.1.1 ((A (e y).1 - t).toNat : ℤ)} : ZMod 2) =
      ((if A (e y).1 ≤ t then
        Nat.card ((F.tripleW a b).TrianglePoints (F.columnSelection a b (fun v => A v.1) t) 0
          (fun _ _ _ ψ => ↥(triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ)) x.1 θ (e y))
      else Nat.card ((F.tripleZ a b).TrianglePoints (F.rowSelection a b (fun v => A v.1) t) 0
          (fun _ _ _ ψ => ↥(triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ)) x.1 θ (e y))) : ZMod 2) :=
    fun x y => by
    split_ifs with hle
    · rw [← natCard_selected_eq_column, Int.toNat_of_nonpos (show A (e y).1 - t ≤ 0 by omega)]
      rfl
    · rw [← natCard_selected_eq_row, Int.toNat_of_nonneg (show 0 ≤ A (e y).1 - t by omega)]
  exact LevelTriangles.HasCounts.exists_classMap hw hz h F.isCurveFamily_lower
    (F.isCurveFamily_winding a b) F.isCurveFamily_core (F.crosses_lower_winding a b)
    (F.crosses_winding_core a b) F.crosses_lower_core hlab e
    (fun x => (key x x).trans (diag x))
    (fun x y hxy hne => offDiag x y hxy fun e' => hne ((key x y).trans e'))
    acyclic

end WindingFrame

end FurtherProofs.DInvariant.FloerAnalysis.Surgery
