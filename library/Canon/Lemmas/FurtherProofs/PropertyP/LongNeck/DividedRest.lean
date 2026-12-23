/-
Surfaces in the components of a twisted space without a neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ConnectedHalf
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NeckRest

/-!
# Surfaces off a neck

A neck with connected slices is taken out of a twisted space.  The rest has at most two components.
If every surface lies in one of two disjoint open sets, then each of them lies in one component of
the rest.

## Main result

* `FurtherProofs.PropertyP.TwistedHalf.IsRest.exists_divided`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

variable {Q E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace Q] [ChartedSpace H' Q]
  [MulAction (Fin 2 → ℤˣ) Q] {f₁ : Fin 3 → (y : Q) → TangentSpace J y}
  {A : Q → Matrix (Fin 4) (Fin 4) ℝ} {c : Q → ℍ[ℝ]}
  {e₀ : Fin 3 → (y : Sheets ℤˣ Q) → TangentSpace J y}
  {B₀ : Sheets ℤˣ Q → Matrix (Fin 4) (Fin 4) ℝ} {b₀ : Sheets ℤˣ Q → ℍ[ℝ]}
  {O : TwistedHalf e₀ B₀ b₀} {X : TwistedSpace} {Ψ : ℝ × Q → X.toPiece}
  {g : O.toPiece → X.toPiece} {ε : ℤˣ}

/-- **Surfaces off a neck with connected slices** lie in components of the rest, if each of them
lies in one of two open sets. -/
theorem TwistedHalf.IsRest.exists_divided [ConnectedSpace Q]
    (h : O.IsRest f₁ A c Sheets.mk X Ψ g ε) (hX : X.IsConnected) :
    ∃ V W : Set X.toPiece, (IsOpen V ∧ IsOpen W) ∧
      ((∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V, g • x ∈ V) ∧ ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ W, g • x ∈ W) ∧
      Disjoint V W ∧ (range Ψ)ᶜ ⊆ V ∪ W ∧ ∀ l : List (Place X.toPiece),
        (∀ p ∈ l, Disjoint p.zeros (range Ψ)) → (∀ p ∈ l, p.zeros ⊆ V ∨ p.zeros ⊆ W) →
        ∃ (l' : List (Place O.toPiece)) (l₁ : List (Place X.toPiece)),
          (∀ p ∈ l', p.region ⊆ {x | O.neckTime x < 1 / 2} ∧ ∃ z, p.zeros ⊆ connectedComponent z) ∧
          List.Forall₂ (Place.IsImage g) l' l₁ ∧
            List.Forall₂ (fun p p' => p.zeros = p'.zeros ∧ p.IsMove p') l l₁ := by
  have hg := h.isPartOn
  obtain ⟨R, τ, j, X', i, k, F, -, hX', ⟨hF, hFs, -⟩, hsub, -⟩ := id h
  have hneck := hX'.exists_neck_mem ((hF.isConnected_iff hFs).2 hX)
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 4)) O.toPiece
  obtain ⟨y₀⟩ := (inferInstance : Nonempty Q)
  let x₀ (s : ℤˣ) : O.toPiece := O.neck (1, Sheets.mk s y₀)
  have h1 (s : ℤˣ) (y : Q) : O.neck (1, Sheets.mk s y) ∈ connectedComponent (x₀ s) :=
    O.neck_mem_connectedComponent one_pos one_pos
      ((Sheets.isOpenEmbedding_mk s).continuous.mapsTo_connectedComponent y₀
        (PreconnectedSpace.connectedComponent_eq_univ y₀ ▸ trivial))
  have h2 (y : O.toPiece) : connectedComponent y = connectedComponent (x₀ 1) ∨
      connectedComponent y = connectedComponent (x₀ (-1)) := by
    obtain ⟨z, hz⟩ := hneck y
    have h3 : O.neck (1, z) ∈ connectedComponent (x₀ (Sheets.index z)) := h1 _ (Sheets.proj z)
    rw [connectedComponent_eq hz, ← connectedComponent_eq h3]
    exact (Int.units_eq_one_or (Sheets.index z)).imp (congrArg _ <| congrArg x₀ ·)
      (congrArg _ <| congrArg x₀ ·)
  let C : Set O.toPiece := connectedComponent (x₀ 1)
  have hCG (g : Fin 2 → ℤˣ) (x : O.toPiece) (hx : x ∈ C) : g • x ∈ C := by
    have h3 := (O.toPiece.isTwist.contMDiff_smul g).continuous.mapsTo_connectedComponent (x₀ 1) hx
    rw [← O.isProductEnd.smul g _ _ one_pos, Sheets.smul_mk, ← connectedComponent_eq (h1 _ _)] at h3
    exact h3
  have hCc (g : Fin 2 → ℤˣ) (x : O.toPiece) (hx : x ∈ Cᶜ) : g • x ∈ Cᶜ := fun h3 =>
    hx (inv_smul_smul g x ▸ hCG g⁻¹ _ h3)
  have hC : IsClopen C := isClopen_connectedComponent
  have h3 {D : Set O.toPiece} (hD : IsOpen D) (hDG : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ D, g • x ∈ D) :
      IsOpen (g '' (D ∩ {x | O.neckTime x < 1 / 2})) ∧ ∀ (g' : Fin 2 → ℤˣ),
        ∀ x ∈ g '' (D ∩ {x | O.neckTime x < 1 / 2}),
          g' • x ∈ g '' (D ∩ {x | O.neckTime x < 1 / 2}) := by
    have h4 := hg.mono (V := D ∩ {x | O.neckTime x < 1 / 2}) (hD.inter hg.isOpen)
      (fun g x hx => ⟨hDG g x hx.1, hg.smul_mem g hx.2⟩) inter_subset_right
    refine ⟨h4.isOpen_image, ?_⟩
    rintro g' _ ⟨x, hx, rfl⟩
    exact ⟨g' • x, h4.smul_mem g' hx, h4.map_smul g' hx⟩
  have h4 {D : Set O.toPiece} {p : Place O.toPiece} {p₁ : Place X.toPiece} (hp : p.IsImage g p₁)
      (hpr : p.region ⊆ {x | O.neckTime x < 1 / 2})
      (hp₁ : p₁.zeros ⊆ g '' (D ∩ {x | O.neckTime x < 1 / 2})) : p.zeros ⊆ D := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := hp₁ (hp.zeros_eq.superset ⟨x, hx, rfl⟩)
    exact hg.injOn hy.2 (hpr hx.1) hyx ▸ hy.1
  refine ⟨_, _, ⟨(h3 hC.isOpen hCG).1, (h3 hC.compl.isOpen hCc).1⟩,
    ⟨(h3 hC.isOpen hCG).2, (h3 hC.compl.isOpen hCc).2⟩, ?_, fun x hx => ?_, fun l hl hlD => ?_⟩
  · exact disjoint_image_image fun x hx y hy h5 => hy.1 (hg.injOn hx.2 hy.2 h5 ▸ hx.1)
  · obtain ⟨y, hy, rfl⟩ := hsub hx
    exact (em (y ∈ C)).imp (fun h5 => ⟨y, ⟨h5, hy⟩, rfl⟩) fun h5 => ⟨y, ⟨h5, hy⟩, rfl⟩
  · obtain ⟨l', l₁, h5, h6, h7⟩ := h.exists_places hl
    refine ⟨l', l₁, fun p hp => ⟨h5 p hp, ?_⟩, h6, h7⟩
    obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 hp
    obtain ⟨h8, h9⟩ := List.forall₂_iff_get.1 h6
    obtain ⟨h10, h11⟩ := List.forall₂_iff_get.1 h7
    have h12 := h9 n hn (h8 ▸ hn)
    have h13 := (h11 n (h10 ▸ h8 ▸ hn) (h8 ▸ hn)).1
    obtain h14 | h14 := hlD _ (List.get_mem l ⟨n, h10 ▸ h8 ▸ hn⟩)
    · exact ⟨x₀ 1, h4 h12 (h5 _ hp) (h13.symm.trans_subset h14)⟩
    · exact ⟨x₀ (-1), fun x hx => (h2 x).elim
        (fun h15 => (h4 h12 (h5 _ hp) (h13.symm.trans_subset h14) hx (h15.subset
          mem_connectedComponent)).elim) fun h15 => h15.subset mem_connectedComponent⟩

end FurtherProofs.PropertyP
