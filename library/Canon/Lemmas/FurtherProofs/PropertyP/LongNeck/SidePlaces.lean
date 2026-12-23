/-
Surfaces in the parts of a twisted space without a neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NeckRest
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NetNumber

/-!
# Surfaces in the parts of a rest

The rest of a twisted space without its neck is a disjoint union of halves.  If every surface in the
space lies in one of them, then the surfaces are given by lists of surfaces in the halves.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsRest.exists_places_parts`: the surfaces.
* `FurtherProofs.PropertyP.TwistedHalf.IsRest.compl_range_subset_iUnion`: the parts fill the
  space off the neck.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf.IsRest

variable {N Q E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [TopologicalSpace Q] [ChartedSpace H' Q] [MulAction (Fin 2 → ℤˣ) N] [MulAction (Fin 2 → ℤˣ) Q]
  {f₁ : Fin 3 → (y : Q) → TangentSpace J y} {A : Q → Matrix (Fin 4) (Fin 4) ℝ} {c : Q → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {B : N → Matrix (Fin 4) (Fin 4) ℝ} {b : N → ℍ[ℝ]}
  {α : Type} [Fintype α] {K : α → Type} [∀ a, TopologicalSpace (K a)]
  [∀ a, ChartedSpace H' (K a)] [∀ a, MulAction (Fin 2 → ℤˣ) (K a)]
  {e : ∀ a, Fin 3 → (y : K a) → TangentSpace J y} {B' : ∀ a, K a → Matrix (Fin 4) (Fin 4) ℝ}
  {b' : ∀ a, K a → ℍ[ℝ]} {O : TwistedHalf f B b} {M : ∀ a, TwistedHalf (e a) (B' a) (b' a)}
  {φ : ∀ a, K a → N} {m : ∀ a, (M a).toPiece → O.toPiece} {φ₁ : ℤˣ → Q → N} {X : TwistedSpace}
  {Ψ : ℝ × Q → X.toPiece} {g : O.toPiece → X.toPiece} {ε : ℤˣ}

omit [Fintype α] in
/-- The components of the rest meet its neck. -/
theorem exists_neck_mem [Nonempty N] (h : O.IsRest f₁ A c φ₁ X Ψ g ε) (hX : X.IsConnected)
    (y : O.toPiece) : ∃ z, O.neck (1, z) ∈ connectedComponent y := by
  obtain ⟨R, τ, j, X', i, k, F, -, hX', ⟨hF, hFs, -⟩, -⟩ := h
  exact hX'.exists_neck_mem ((hF.isConnected_iff hFs).2 hX) y

omit [Fintype α] in
/-- The parts of the rest are parts of the space, off the neck. -/
theorem isPartOn_part (h : O.IsRest f₁ A c φ₁ X Ψ g ε) (hM : O.IsSum M φ m) (a : α) :
    Piece.IsPartOn (fun x => g (m a x)) {x | (M a).neckTime x < 1 / 2} :=
  h.isPartOn.comp ((Piece.isPartOn_univ.2 (hM.isEmbedding a).isPart).mono
    (isOpen_lt (M a).isNeckTimeFunction.contMDiff.continuous continuous_const)
    (fun g x hx => ((M a).isNeckTimeFunction.smul g x).trans_lt hx) (subset_univ _))
      fun x hx => (hM.neckTime_eq a x).trans_lt hx

omit [Fintype α] in
/-- **The parts of the rest** fill the space off the neck. -/
theorem compl_range_subset_iUnion (h : O.IsRest f₁ A c φ₁ X Ψ g ε) (hM : O.IsSum M φ m) :
    (range Ψ)ᶜ ⊆ ⋃ a, (fun x => g (m a x)) '' {x | (M a).neckTime x < 1 / 2} := by
  obtain ⟨R, τ, j, X', i, k, F, -, -, -, h1, -⟩ := h
  intro x hx
  obtain ⟨y, hy, rfl⟩ := h1 hx
  obtain ⟨⟨a, y⟩, rfl⟩ := hM.bijective.2 y
  exact mem_iUnion.2 ⟨a, y, (hM.neckTime_eq a y).symm.trans_lt hy, rfl⟩

omit [Fintype α] in
/-- The parts of the rest are disjoint in the space, off the neck. -/
theorem disjoint_parts (h : O.IsRest f₁ A c φ₁ X Ψ g ε) (hM : O.IsSum M φ m) {a a' : α}
    (ha : a ≠ a') : Disjoint ((fun x => g (m a x)) '' {x | (M a).neckTime x < 1 / 2})
      ((fun x => g (m a' x)) '' {x | (M a').neckTime x < 1 / 2}) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  exact ha (congrArg Sigma.fst (hM.bijective.1 (a₁ := ⟨a', y⟩) (a₂ := ⟨a, x⟩)
    (h.isPartOn.injOn ((hM.neckTime_eq a' y).trans_lt hy) ((hM.neckTime_eq a x).trans_lt hx)
      hxy))).symm

/-- **Surfaces in the parts of the rest** are given by lists of surfaces in the parts. -/
theorem exists_places_parts (h : O.IsRest f₁ A c φ₁ X Ψ g ε) (hM : O.IsSum M φ m)
    {l : List (Place X.toPiece)} (hl : IsSeparated l)
    (hlM : ∀ p ∈ l, ∃ a, p.zeros ⊆ (fun x => g (m a x)) '' {x | (M a).neckTime x < 1 / 2}) :
    ∃ (n : ∀ a, List (Place (M a).toPiece)) (l' : List (Place O.toPiece))
      (i : (Σ a, Fin (n a).length) ≃ Fin l'.length) (l₁ l₂ : List (Place X.toPiece)),
      (∀ a, IsSeparated (n a)) ∧ (∀ a, ∀ p ∈ n a, p.region ⊆ {x | (M a).neckTime x < 1 / 2}) ∧
      (∀ a b, ((n a).get b).IsImage (m a) (l'.get (i ⟨a, b⟩))) ∧
      (∀ p ∈ l', p.region ⊆ {x | O.neckTime x < 1 / 2}) ∧ List.Forall₂ (Place.IsImage g) l' l₁ ∧
      l₁.Perm l₂ ∧ List.Forall₂ (fun p p' => p.zeros = p'.zeros ∧ p.IsMove p') l l₂ := by
  obtain ⟨n, k, l₂, h1, h2, h3, h4, h5⟩ := Piece.IsPartOn.exists_places_parts
    (h.isPartOn_part hM) hlM
  obtain ⟨l', i, hi⟩ := Piece.exists_sigma_places hM.isEmbedding n
  obtain ⟨l₁, h6, h7⟩ := Place.exists_forall₂_of_sigma hi h3
  refine ⟨n, l', i, l₁, l₂, h2 hl, fun a p hp => (h1 a p hp).1, hi, fun p hp => ?_, h6,
    Multiset.coe_eq_coe.1 (h7.trans h4.symm), h5⟩
  obtain ⟨r, rfl⟩ := List.get_of_mem hp
  obtain ⟨⟨a, b⟩, rfl⟩ := i.surjective r
  rw [(hi a b).region_eq]
  rintro _ ⟨x, hx, rfl⟩
  exact (hM.neckTime_eq a x).trans_lt ((h1 a _ (List.get_mem _ b)).1 hx)

end FurtherProofs.PropertyP.TwistedHalf.IsRest
