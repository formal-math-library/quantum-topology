/-
A closure of a sutured manifold as a quotient of its pieces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Fold
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Height
import Canon.Sutured.Closure

/-!
# Closures as foldings

A closure of a sutured manifold is the disjoint union of the manifold and the product piece, with
the top glued to the bottom and the annuli glued.  Closures of one sutured manifold whose auxiliary
surfaces correspond, with their boundary circles, glue the same points at each height.

## Main definitions

* `InstantonKnot.pieces C τ`: the map of the pieces to the closure, the auxiliary surface being
  replaced by another one.
* `InstantonKnot.piecesHeight f g`: the height of the pieces.

## Main results

* `InstantonKnot.isFolding_pieces`: the closure is a folding of the pieces.
* `InstantonKnot.pieces_eq_iff`: which points of one height are glued.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

open Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
  {oY : Manifold.Orientation I Y} {T : Type*} [TopologicalSpace T]

/-- The map of the pieces to a closure. -/
def pieces (C : γ.Closure oY) (τ : T ≃ₜ C.T) : M ⊕ Icc (-1 : ℝ) 1 × T → Y :=
  Sum.elim C.inclM fun p => C.inclT (p.1, τ p.2)

/-- The height of the pieces. -/
def piecesHeight (f : M → ℝ) (g : ℝ → ℝ) : M ⊕ Icc (-1 : ℝ) 1 × T → ℝ :=
  Sum.elim f fun p => g p.1

variable {f : M → ℝ} {g : ℝ → ℝ}

theorem continuous_piecesHeight (h : IsHeight γ f g) :
    Continuous (piecesHeight (T := T) f g) :=
  h.continuous.sumElim (h.continuous'.comp (continuous_subtype_val.comp continuous_fst))

/-- The image of the top is the surface of the closure. -/
theorem image_pieces_top (h : IsHeight γ f g) (C : γ.Closure oY) (τ : T ≃ₜ C.T) :
    pieces C τ '' {x | piecesHeight f g x = 1} = C.surface := by
  ext y
  constructor
  · rintro ⟨x | ⟨t, p⟩, hx, rfl⟩
    · exact .inl ⟨x, (h.eq_one_iff x).1 hx, rfl⟩
    · exact .inr ⟨(t, τ p), (h.eq_one_iff' t t.2).1 hx, rfl⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨⟨t, p⟩, ht, rfl⟩)
    · exact ⟨.inl x, (h.eq_one_iff x).2 hx, rfl⟩
    · exact ⟨.inr (t, τ.symm p), (h.eq_one_iff' t t.2).2 ht, by simp [pieces]⟩

/-- The image of the bottom is the surface of the closure. -/
theorem image_pieces_bottom (h : IsHeight γ f g) (C : γ.Closure oY) (τ : T ≃ₜ C.T) :
    pieces C τ '' {x | piecesHeight f g x = -1} = C.surface := by
  rw [SuturedManifold.Closure.surface, C.top_eq_bottom]
  ext y
  constructor
  · rintro ⟨x | ⟨t, p⟩, hx, rfl⟩
    · exact .inl ⟨x, (h.eq_neg_one_iff x).1 hx, rfl⟩
    · exact .inr ⟨(t, τ p), (h.eq_neg_one_iff' t t.2).1 hx, rfl⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨⟨t, p⟩, ht, rfl⟩)
    · exact ⟨.inl x, (h.eq_neg_one_iff x).2 hx, rfl⟩
    · exact ⟨.inr (t, τ.symm p), (h.eq_neg_one_iff' t t.2).2 ht, by simp [pieces]⟩

/-- The points that are glued along the annuli. -/
def Glued (C : γ.Closure oY) (τ : T ≃ₜ C.T) : M ⊕ Icc (-1 : ℝ) 1 × T → M ⊕ Icc (-1 : ℝ) 1 × T → Prop
  | .inl x, .inl x' => x = x'
  | .inr p, .inr p' => p = p'
  | .inl x, .inr p => ∃ i z, τ p.2 = C.edge i z ∧ x = γ.collar i (z, (p.1 : ℝ))
  | .inr p, .inl x => ∃ i z, τ p.2 = C.edge i z ∧ x = γ.collar i (z, (p.1 : ℝ))

/-- Off the bottom only the annuli are glued. -/
theorem glued_of_ne_bottom (h : IsHeight γ f g) (C : γ.Closure oY) (τ : T ≃ₜ C.T)
    {x x' : M ⊕ Icc (-1 : ℝ) 1 × T} (hx : piecesHeight f g x ≠ -1)
    (hx' : piecesHeight f g x' ≠ -1) (he : pieces C τ x = pieces C τ x') : Glued C τ x x' := by
  rcases x with x | p <;> rcases x' with x' | p'
  · exact C.injOn_inclM_plus (fun h' => hx ((h.eq_neg_one_iff x).2 h'))
      (fun h' => hx' ((h.eq_neg_one_iff x').2 h')) he
  · exact C.meet_plus x (fun h' => hx ((h.eq_neg_one_iff x).2 h')) _
      (fun h' => hx' ((h.eq_neg_one_iff' _ p'.1.2).2 h')) _ he
  · exact C.meet_plus x' (fun h' => hx' ((h.eq_neg_one_iff x').2 h')) _
      (fun h' => hx ((h.eq_neg_one_iff' _ p.1.2).2 h')) _ he.symm
  · have := C.injOn_inclT_plus (x₁ := (p.1, τ p.2)) (x₂ := (p'.1, τ p'.2))
      (fun h' => hx ((h.eq_neg_one_iff' _ p.1.2).2 h'))
      (fun h' => hx' ((h.eq_neg_one_iff' _ p'.1.2).2 h')) he
    exact Prod.ext (Prod.mk.inj this).1 (τ.injective (Prod.mk.inj this).2)

/-- Off the top only the annuli are glued. -/
theorem glued_of_ne_top (h : IsHeight γ f g) (C : γ.Closure oY) (τ : T ≃ₜ C.T)
    {x x' : M ⊕ Icc (-1 : ℝ) 1 × T} (hx : piecesHeight f g x ≠ 1)
    (hx' : piecesHeight f g x' ≠ 1) (he : pieces C τ x = pieces C τ x') : Glued C τ x x' := by
  rcases x with x | p <;> rcases x' with x' | p'
  · exact C.injOn_inclM_minus (fun h' => hx ((h.eq_one_iff x).2 h'))
      (fun h' => hx' ((h.eq_one_iff x').2 h')) he
  · exact C.meet_minus x (fun h' => hx ((h.eq_one_iff x).2 h')) _
      (fun h' => hx' ((h.eq_one_iff' _ p'.1.2).2 h')) _ he
  · exact C.meet_minus x' (fun h' => hx' ((h.eq_one_iff x').2 h')) _
      (fun h' => hx ((h.eq_one_iff' _ p.1.2).2 h')) _ he.symm
  · have := C.injOn_inclT_minus (x₁ := (p.1, τ p.2)) (x₂ := (p'.1, τ p'.2))
      (fun h' => hx ((h.eq_one_iff' _ p.1.2).2 h'))
      (fun h' => hx' ((h.eq_one_iff' _ p'.1.2).2 h')) he
    exact Prod.ext (Prod.mk.inj this).1 (τ.injective (Prod.mk.inj this).2)

/-- Glued points have one height and one image. -/
theorem Glued.apply_eq (h : IsHeight γ f g) {C : γ.Closure oY} {τ : T ≃ₜ C.T}
    {x x' : M ⊕ Icc (-1 : ℝ) 1 × T} (hg : Glued C τ x x') :
    piecesHeight f g x = piecesHeight f g x' ∧ pieces C τ x = pieces C τ x' := by
  have key : ∀ i z (p : Icc (-1 : ℝ) 1 × T), τ p.2 = C.edge i z →
      f (γ.collar i (z, (p.1 : ℝ))) = g p.1 ∧
        C.inclM (γ.collar i (z, (p.1 : ℝ))) = C.inclT (p.1, τ p.2) := fun i z p hp =>
    ⟨h.apply_collar i z _ p.1.2, by rw [hp, C.glue]⟩
  rcases x with x | p <;> rcases x' with x' | p'
  · obtain rfl : x = x' := hg
    exact ⟨rfl, rfl⟩
  · obtain ⟨i, z, hp, rfl⟩ := hg
    exact key i z p' hp
  · obtain ⟨i, z, hp, rfl⟩ := hg
    exact (key i z p hp).imp Eq.symm Eq.symm
  · obtain rfl : p = p' := hg
    exact ⟨rfl, rfl⟩

/-- At each height only the annuli are glued. -/
theorem pieces_eq_iff (h : IsHeight γ f g) (C : γ.Closure oY) (τ : T ≃ₜ C.T)
    {x x' : M ⊕ Icc (-1 : ℝ) 1 × T} (he : piecesHeight f g x = piecesHeight f g x') :
    pieces C τ x = pieces C τ x' ↔ Glued C τ x x' := by
  refine ⟨fun hx => ?_, fun hg => (hg.apply_eq h).2⟩
  by_cases h1 : piecesHeight f g x = -1
  · refine glued_of_ne_top h C τ ?_ ?_ hx
    · rw [h1]; norm_num
    · rw [← he, h1]; norm_num
  · exact glued_of_ne_bottom h C τ h1 (he ▸ h1) hx

/-- **A closure is a folding of its pieces.** -/
theorem isFolding_pieces (h : IsHeight γ f g) (C : γ.Closure oY) (τ : T ≃ₜ C.T) :
    IsFolding (piecesHeight f g) (pieces C τ) where
  continuous := C.inclM.continuous.sumElim (C.inclT.continuous.comp
    (continuous_fst.prodMk (τ.continuous.comp continuous_snd)))
  surjective y := by
    rcases C.cover.superset (mem_univ y) with ⟨x, rfl⟩ | ⟨⟨t, p⟩, rfl⟩
    · exact ⟨.inl x, rfl⟩
    · exact ⟨.inr (t, τ.symm p), by simp [pieces]⟩
  height x x' hx := by
    by_cases h1 : piecesHeight f g x ≠ -1 ∧ piecesHeight f g x' ≠ -1
    · exact .inl ((glued_of_ne_bottom h C τ h1.1 h1.2 hx).apply_eq h).1
    by_cases h2 : piecesHeight f g x ≠ 1 ∧ piecesHeight f g x' ≠ 1
    · exact .inl ((glued_of_ne_top h C τ h2.1 h2.2 hx).apply_eq h).1
    rw [not_and_or, not_not, not_not] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · rw [h1] at h2; norm_num at h2
    · exact .inr (.inr ⟨h1, h2⟩)
    · exact .inr (.inl ⟨h2, h1⟩)
    · rw [h1] at h2; norm_num at h2
  top_eq_bottom := (image_pieces_top h C τ).trans (image_pieces_bottom h C τ).symm

/-- Closures whose auxiliary surfaces correspond glue the same points. -/
theorem glued_iff {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
    [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M'] {o' : Manifold.Orientation (𝓡∂ 3) M'}
    {γ' : SuturedManifold o'} {Z : Type*} [TopologicalSpace Z] [ChartedSpace H Z]
    [IsManifold I ∞ Z] {oZ : Manifold.Orientation I Z} {C : γ.Closure oY} {D : γ'.Closure oZ}
    {μ : M ≃ₜ M'} {e : Fin γ.numAnnuli ≃ Fin γ'.numAnnuli}
    {r : Fin γ.numAnnuli → Circle ≃ₜ Circle} (hμ : IsSuturedHomeomorph γ γ' μ e r) {τ : C.T ≃ₜ D.T}
    (hτ : ∀ i z, τ (C.edge i z) = D.edge (e i) (r i z)) (x x' : M ⊕ Icc (-1 : ℝ) 1 × C.T) :
    Glued C (.refl C.T) x x' ↔ Glued D τ (Sum.map μ id x) (Sum.map μ id x') := by
  have key : ∀ x (p : Icc (-1 : ℝ) 1 × C.T),
      (∃ i z, p.2 = C.edge i z ∧ x = γ.collar i (z, (p.1 : ℝ))) ↔
        ∃ i z, τ p.2 = D.edge i z ∧ μ x = γ'.collar i (z, (p.1 : ℝ)) := fun x p => by
    constructor
    · rintro ⟨i, z, h1, rfl⟩
      exact ⟨e i, r i z, by rw [h1, hτ], hμ.apply_collar i z _ p.1.2⟩
    · rintro ⟨j, w, h1, h2⟩
      obtain ⟨i, rfl⟩ := e.surjective j
      obtain ⟨z, rfl⟩ := (r i).surjective w
      rw [← hτ, τ.injective.eq_iff] at h1
      rw [← hμ.apply_collar i z _ p.1.2, μ.injective.eq_iff] at h2
      exact ⟨i, z, h1, h2⟩
  rcases x with x | p <;> rcases x' with x' | p'
  · exact μ.injective.eq_iff.symm
  · exact key x p'
  · exact key x' p
  · exact Iff.rfl

end FurtherProofs.InstantonKnot
