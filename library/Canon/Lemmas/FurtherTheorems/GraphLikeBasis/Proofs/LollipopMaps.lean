/-
Flat vectors over an arch from lollipops at a coloured point.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.ArchFlat
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.DoorLollipops
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.DoorSides
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.LollipopLines

/-!
# Lollipops over an arch

A handlebody with one banded point of colour `2 c` is glued to the inner part of an arch over this
point.  The planar handlebody that results has one more hole, and the states of its graph are flat
vectors: the images of the states of the old handlebody under the linear maps of lollipops that hang
from the point and run round the hole.

## Main results

* `FurtherTheorems.GraphLikeBasis.Arch.exists_lollipops`
-/

open scoped Manifold ContDiff
open BordismB hiding cylinder
open Function GilmerMasbaum FurtherNotions.PointAction Set Skein TemperleyLiebB WRT WRT.PointStateSpace
open Canon (PlanarMatching)
open Canon.BHMVPlanar (petalRow)
open Canon.Skein (IsPlanarTangle)
open Canon.Skein.LineKink (Space)
open FurtherNotions.QuantumAction (cylinder)

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {nV nE g : ℕ} {G : StripGraph F nV nE} {loop : Fin g → Fin nE}
  {h : Fin nE × Bool} {ρ : F → ℝ} {X : ℝ × ℝ → F}

variable {p : ℕ} {A : ℂˣ} (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
  {S E : ExtendedSurface} [IsEmpty E.surface.carrier] {P : BandedPoints S} {i : Fin P.count}
  {o : Manifold.Orientation (𝓡 2) F} {H : ExtendedBordismB E S} {κ : H.toBordismB.carrier → F × ℝ}
  (a : Arch o P i ρ κ)

include a in
/-- **The linear maps of lollipops at the coloured point.** -/
theorem Arch.exists_lollipops (hP : P.count = 1) {θ τ : ℝ → ℝ} (hθ : IsPictureLevels θ 1)
    (hl : ∀ v ∈ Icc (-22 : ℝ) 22, θ v = a.level (v - 7))
    {Ψ : (cylinder S).toBordismB.carrier → (cylinder S).toBordismB.carrier} (hΨ : Injective Ψ)
    (hΨθ : ∀ z ∈ pictureWindow, Ψ (pictureChart P θ i z) = pictureChart P stripLevel i z)
    (hg : a.inner.IsGluing a.outer (cylinder S) (Ψ ∘ a.left) (Ψ ∘ a.right))
    {Φ : Space → (cylinder S).toBordismB.carrier}
    (hΦ : IsDoorChart P i (range (Ψ ∘ a.left)) (range (Ψ ∘ a.right)) Φ τ (1 / 20))
    (hτ : ∀ v ∈ Icc (-22 : ℝ) 22, τ (v - 7) = stripLevel v) (hs : IsArchSite G h ρ a.plane)
    (hG : IsGraphLikeTree G loop) {c : ℕ}
    (hκ : IsFlatPresentation G o (fun _ => 2 * c) (P.recolour (update P.colour i (c + c))) H κ)
    {Y : ExtendedBordismB E a.surface} {j₁ : H.toBordismB.carrier → Y.toBordismB.carrier}
    {j₂ : a.inner.toBordismB.carrier → Y.toBordismB.carrier} (hj : H.IsGluing a.inner Y j₁ j₂)
    {o' : Manifold.Orientation (𝓡 2) (punctured (a.plane (3, 0)))} {point' : Fin nV → ℕ}
    {κ' : Y.toBordismB.carrier → punctured (a.plane (3, 0)) × ℝ}
    (hκ' : IsFlatPresentation (holeGraph hs) o' point' (.empty a.surface) Y κ') {g' : ℕ}
    (hY : Nonempty (Y.toBordismB.carrier ≃ₜ Manifold3.handlebody g'))
    (h₁ : ∀ w, (((κ' (j₁ w)).1 : F), (κ' (j₁ w)).2) = κ w)
    (h₂ : ∀ w, (((κ' (j₂ w)).1 : F), (κ' (j₂ w)).2) = a.outside (a.left w)) :
    ∃ (R : Diagram (c + c) (c + c) ≃ Diagram (c + c) (c + c))
      (T : Diagram (c + c) (c + c) → Diagram c c → ℕ → Set (ℝ × ℝ))
      (W : Diagram (c + c) (c + c) → Diagram c c → ℕ → Set a.inner.toBordismB.carrier)
      (hW : ∀ D₀ D₁ j, IsLowerLollipop P i P.colour (Ψ ∘ a.left) (Ψ ∘ a.right) (c + j) (c + c)
        (T D₀ D₁ j) (W D₀ D₁ j)),
      (∀ {δ : ℂ}, (∀ j : ℕ, j < c + c → IsUnit ((Polynomial.Chebyshev.S ℂ j).eval δ)) → ∀ D,
        (TL.basis ℂ δ (c + c)).repr (jonesWenzl ℂ δ (c + c)) (R D) =
          (TL.basis ℂ δ (c + c)).repr (jonesWenzl ℂ δ (c + c)) D) ∧
      (∀ D₀ D₁ j, IsPlanarTangle (fun r => 3 + 3 / 2 * Skein.cableCentre (c + c) r)
        (petalRow ![c + j]) (-2) (-(4 / 5)) (T D₀ D₁ j)
        ((Diagram.toMatching (R D₀)).comp (gatedMatching c j (Diagram.toMatching D₁)))
        (PlanarMatching.loopCount (Diagram.toMatching (R D₀))
          (gatedMatching c j (Diagram.toMatching D₁)))) ∧
      ∀ {σ : Fin (nE + 1) → ℕ} (D : ∀ e, Diagram (σ e) (σ e)) {n : Fin (g + 1) → ℕ}
        (s : Finset (Σ i, Fin (n i))) (h1 : σ h.1.castSucc = c + c) (h2 : σ (Fin.last nE) = c)
        {C : Set F} {K : Set H.toBordismB.carrier}
        (hK : (P.recolour (update P.colour i (c + c))).IsTangle H.toBordismB.outCollar K),
        G.IsTangleState (fun e => σ e.castSucc)
          (update (fun e => D e.castSucc) h.1 (Diagram.id _)) C →
        IsFlatTangle G (P.recolour (update P.colour i (c + c))) H κ
          (fun q : Σ i : Fin g, Fin (n i.castSucc) => loop q.1)
          {q | (⟨q.1.castSucc, q.2⟩ : Σ i, Fin (n i)) ∈ s} C K →
        IsFlatVector (holeGraph hs) (addLoop loop) Y κ' σ D s (toState p A (.empty a.surface)
          (throughMap hp hA ((hW (h1 ▸ D h.1.castSucc) (h2 ▸ D (Fin.last nE))
            (Finset.card {k | (⟨Fin.last g, k⟩ : Σ i, Fin (n i)) ∈ s})).isThrough hg)
            (rawMk p A ⟨⟨E, inferInstance⟩, H, K, hK⟩))) := by
  obtain ⟨R, hR, hclass⟩ := hs.exists_equiv_mk_eq (c := c) rfl
  choose T hT r M r' N hM hN hMN hNN hTN using fun D₀ D₁ j =>
    exists_gatedPictures c j (Diagram.toMatching (R D₀)) (Diagram.toMatching D₁)
  have hT' : ∀ D₀ D₁ j, ∀ z ∈ T D₀ D₁ j, z.2 ∈ Icc (-2 : ℝ) (-(4 / 5)) := fun D₀ D₁ j z hz => by
    obtain ⟨K, O, hKO, hK, hO, -⟩ := (hT D₀ D₁ j).1.exists_pieces
    rw [hKO] at hz
    rcases hz with hz | hz <;> obtain ⟨k, hk⟩ := mem_iUnion.1 hz
    exacts [((hK k).2.2.2.2 z hk).1, Ioo_subset_Icc_self ((hO k).2.2 z hk)]
  choose W hW using fun D₀ D₁ j => exists_isLowerLollipop (c := P.colour) hP hg hΦ le_rfl hτ
    (fun z hz => (hT' D₀ D₁ j z hz).1) (hT D₀ D₁ j).2.2.2 (hT D₀ D₁ j).2.2.1
  refine ⟨R, T, W, hW, hR, fun D₀ D₁ j => (hT D₀ D₁ j).1, ?_⟩
  intro σ D n s h1 h2 C K hK hC hKC
  obtain ⟨B, hB, hBM, hB0⟩ := (hW (h1 ▸ D h.1.castSucc) (h2 ▸ D (Fin.last nE))
    (Finset.card {k | (⟨Fin.last g, k⟩ : Σ i, Fin (n i)) ∈ s})).exists_isCollaredFraming a hP hθ hl
      hΨ hΨθ hg fun z hz => ⟨(hT' _ _ _ z hz).1, (hT' _ _ _ z hz).2.trans (by norm_num)⟩
  rw [hTN] at hBM
  exact isFlatVector_throughMap hp hA hG hκ hs hκ' hY hj h₁ _ hB
    ((image_congr fun w _ => h₂ w).trans hBM)
    (fun w hw => (congrArg Prod.snd (h₂ w)).trans (hB0 w hw)) (hM _ _ _).isCompact (hN _ _ _)
    (hMN _ _ _) (hNN _ _ _) h1 h2 rfl hK hC hKC
    fun hC C₀ hC₀ V₀ V hV₀ hV => hclass h1 h2 hC (hM _ _ _) hC₀ o' A V₀ V hV₀ hV

end FurtherTheorems.GraphLikeBasis
