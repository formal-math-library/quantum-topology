/-
Surfaces in connected parts of a twisted space off its necks.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SidePlaces

/-!
# Surfaces in connected parts

The rest of a twisted space without its necks is a disjoint union of halves.  If a surface lies in a
connected set off the necks, up to translations, then it lies in one component of a half, for the
components of the slices are invariant.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.smul_mem_connectedComponent`: invariant components.
* `FurtherProofs.PropertyP.TwistedHalf.IsRest.exists_zeros_subset_connectedComponent`
-/

open scoped Manifold Quaternion
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf

variable {N Q E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [TopologicalSpace Q] [ChartedSpace H' Q] [MulAction (Fin 2 → ℤˣ) N] [MulAction (Fin 2 → ℤˣ) Q]
  {f₁ : Fin 3 → (y : Q) → TangentSpace J y} {A : Q → Matrix (Fin 4) (Fin 4) ℝ} {c : Q → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {B : N → Matrix (Fin 4) (Fin 4) ℝ} {b : N → ℍ[ℝ]}

/-- **The components of a half are invariant** if those of the slices are, and if every component
meets the neck. -/
theorem smul_mem_connectedComponent {L : TwistedHalf f B b}
    (hL : ∀ x, ∃ z, L.neck (1, z) ∈ connectedComponent x)
    (hN : ∀ (g : Fin 2 → ℤˣ) (y : N), g • y ∈ connectedComponent y) (g : Fin 2 → ℤˣ)
    (x : L.toPiece) : g • x ∈ connectedComponent x := by
  obtain ⟨z, hz⟩ := hL x
  have h1 : g • L.neck (1, z) ∈ connectedComponent (g • x) :=
    (L.toPiece.isTwist.contMDiff_smul g).continuous.mapsTo_connectedComponent x hz
  rw [← L.isProductEnd.smul g _ _ one_pos] at h1
  rw [connectedComponent_eq hz, connectedComponent_eq (L.neck_mem_connectedComponent one_pos one_pos
    (hN g z)), ← connectedComponent_eq h1]
  exact mem_connectedComponent

variable {α : Type} {K : α → Type} [∀ a, TopologicalSpace (K a)]
  [∀ a, ChartedSpace H' (K a)] [∀ a, MulAction (Fin 2 → ℤˣ) (K a)] [∀ a, Nonempty (K a)]
  {e : ∀ a, Fin 3 → (y : K a) → TangentSpace J y} {B' : ∀ a, K a → Matrix (Fin 4) (Fin 4) ℝ}
  {b' : ∀ a, K a → ℍ[ℝ]} {O : TwistedHalf f B b} {M : ∀ a, TwistedHalf (e a) (B' a) (b' a)}
  {φ : ∀ a, K a → N} {m : ∀ a, (M a).toPiece → O.toPiece} {φ₁ : ℤˣ → Q → N} {X : TwistedSpace}
  {Ψ : ℝ × Q → X.toPiece} {p : O.toPiece → X.toPiece} {ε : ℤˣ}

/-- **Surfaces in connected parts of the space** off the necks, up to translations, lie in
components of the parts of the rest. -/
theorem IsRest.exists_zeros_subset_connectedComponent (h : O.IsRest f₁ A c φ₁ X Ψ p ε)
    (hM : O.IsSum M φ m) {a : α}
    (hG : ∀ (g : Fin 2 → ℤˣ) (x : (M a).toPiece), g • x ∈ connectedComponent x)
    {D : Set X.toPiece} (hD : IsPreconnected D) (hDΨ : Disjoint D (range Ψ))
    {q : Place (M a).toPiece} {r : Place X.toPiece} (hqr : q.IsImage (fun x => p (m a x)) r)
    (hq : q.region ⊆ {x | (M a).neckTime x < 1 / 2})
    (hr : ∀ x ∈ r.zeros, ∃ g : Fin 2 → ℤˣ, g • x ∈ D) : ∃ z, q.zeros ⊆ connectedComponent z := by
  have : Nonempty (M a).toPiece := ⟨(M a).neck (1, Classical.arbitrary _)⟩
  let W (a : α) : Set X.toPiece := (fun x => p (m a x)) '' {x | (M a).neckTime x < 1 / 2}
  have hp := h.isPartOn_part hM a
  obtain ⟨i, hi, hi'⟩ := hp.exists_inverse
  have h1 : ∀ x ∈ q.zeros, ∃ g : Fin 2 → ℤˣ, p (m a (g • x)) ∈ D ∧ i (p (m a (g • x))) = g • x :=
    fun x hx => by
    obtain ⟨g, hg⟩ := hr _ (hqr.zeros_eq.superset ⟨x, hx, rfl⟩)
    have hx' := hq hx.1
    exact ⟨g, (hp.map_smul g hx').symm ▸ hg, hi' _ (hp.smul_mem g hx')⟩
  rcases q.zeros.eq_empty_or_nonempty with h0 | ⟨x₀, hx₀⟩
  · exact ⟨Classical.arbitrary _, h0 ▸ empty_subset _⟩
  obtain ⟨g₀, hg₀, hg₀'⟩ := h1 x₀ hx₀
  have h2 : D ⊆ W a := by
    refine hD.subset_left_of_subset_union (v := ⋃ a' : {a' // a' ≠ a}, W a') hp.isOpen_image
      (isOpen_iUnion fun a' => (h.isPartOn_part hM a'.1).isOpen_image)
      (disjoint_iUnion_right.2 fun a' => h.disjoint_parts hM (Ne.symm a'.2)) (fun x hx => ?_)
      ⟨_, hg₀, g₀ • x₀, hp.smul_mem g₀ (hq hx₀.1), rfl⟩
    obtain ⟨a', ha'⟩ := mem_iUnion.1 (h.compl_range_subset_iUnion hM (disjoint_left.1 hDΨ hx))
    by_cases h3 : a' = a
    · exact .inl (h3 ▸ ha')
    · exact .inr (mem_iUnion.2 ⟨⟨a', h3⟩, ha'⟩)
  have h3 : IsPreconnected (i '' D) := hD.image i fun x hx =>
    (hi.contMDiffAt (h2 hx)).continuousAt.continuousWithinAt
  refine ⟨g₀ • x₀, fun x hx => ?_⟩
  obtain ⟨g, hg, hg'⟩ := h1 x hx
  rw [connectedComponent_eq (h3.subset_connectedComponent ⟨_, hg₀, hg₀'⟩ ⟨_, hg, hg'⟩)]
  simpa using hG g⁻¹ (g • x)

end FurtherProofs.PropertyP.TwistedHalf
