import Canon.Lemmas.Links3.Proofs.Knot.CobordismSlice
import Canon.Published3.LinkCobordism.IsotopyPieces

/-!
# Isotopies over a part of the plane in the movie of a link cobordism

Two descriptions of the pieces of a movie in which the slices move only over a part of the plane
agree.  The proofs take the cobordism to be a surface in the slab `ℝ³ × [0, 1]`
(`Knot.LinkCobordism.toSlab`) and name the links at both ends of the piece.  The official piece
names the whole isotopy.  The proofs also demand that no component of the link lies wholly over
that part of the plane.

## Main result

* `Published3.Links.LocalIsotopyPiece.isLocalIsotopyPiece_toSlab_iff`
-/

noncomputable section

open Knot Set
open Canon (cylinderOver)
open scoped Manifold

namespace Published3.Links.LocalIsotopyPiece

variable {n₀ n₁ : ℕ} {L₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁} {a b : ℝ}

/-- The two coordinates of a point of the plane. -/
def coords : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

/-- The cylinder over a set of the plane, in the two notations. -/
theorem mem_coords_image_iff {V : Set (EuclideanSpace ℝ (Fin 2))} {x : EuclideanSpace ℝ (Fin 3)} :
    (x 0, x 1) ∈ coords '' V ↔ x ∈ vertCylinder V :=
  coords.injective.mem_set_image (a := Diagram.vertProj x)

/-- **Local isotopies agree**: between two times of the slab the slices lead from the link `M` to
the link `M'` and move only over a part `U` of the plane, in the sense of the proofs, exactly when
they form an official isotopy over `U` that begins with `M` and ends with `M'`, up to the numbering
and the parameters of the components of `M'`, and no component of `M` lies over the closure of
`U`. -/
theorem isLocalIsotopyPiece_toSlab_iff (S : Knot.LinkCobordism L₀ L₁) (ha : 0 ≤ a) (hb : b ≤ 1)
    (M M' : Canon.Link) (U : Set (EuclideanSpace ℝ (Fin 2))) :
    S.toSlab.IsLocalIsotopyPiece a b M M' (coords '' U) ↔
      (∀ i, ∃ s, M.shadow i s ∉ closure (coords '' U)) ∧
      ∃ Φ, LinkCobordism.IsLocalIsotopyPiece S a b Φ U ∧
        Φ a = Link.ofPeriodOne M (Equiv.refl _) ∧
        ∃ σ : Fin M.numComponents ≃ Fin M'.numComponents, ∀ i, ∃ h : Canon.CircleReparam,
          ∀ s, M'.curve (σ i) (h.toFun s) = Φ b i (2 * Real.pi * s) := by
  have hI : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc ha hb
  have hrest (Φ) (hΦ : LinkCobordism.IsIsotopyPiece S a b Φ)
      (h0 : Φ a = Link.ofPeriodOne M (Equiv.refl _)) (γ : S.toSlab.Sweep a b M M') :
      (∀ t ∈ Icc a b, (γ.link t).image \ cylinderOver (coords '' U) =
        M.image \ cylinderOver (coords '' U)) ↔
      ∀ t ∈ Icc a b, ∀ x ∉ vertCylinder U, (x, t) ∈ S.carrier ↔ (x, a) ∈ S.carrier := by
    have ha' : a ∈ Icc a b := left_mem_Icc.2 hΦ.1
    refine forall₂_congr fun t ht => ?_
    rw [← (γ.isSliceAt t ht).1, ← ((isSliceAt_iff S (hI ha') M _).1 (h0 ▸ hΦ.2.2 a ha')).1,
      Set.ext_iff]
    refine forall_congr' fun x => and_congr_left_iff.trans ?_
    exact imp_congr (not_congr mem_coords_image_iff)
      (iff_congr (and_iff_left (hI ht)) (and_iff_left (hI ha')))
  constructor
  · rintro ⟨h1, γ, h2⟩
    obtain ⟨Φ, hΦ, h0, hσ⟩ := (nonempty_sweep_iff S ha hb M M').1 ⟨γ⟩
    exact ⟨h1, Φ, ⟨hΦ, (hrest Φ hΦ h0 γ).1 h2⟩, h0, hσ⟩
  · rintro ⟨h2, Φ, ⟨hΦ, h1⟩, h0, hσ⟩
    obtain ⟨γ⟩ := (nonempty_sweep_iff S ha hb M M').2 ⟨Φ, hΦ, h0, hσ⟩
    exact ⟨h2, γ, (hrest Φ hΦ h0 γ).2 h1⟩

end Published3.Links.LocalIsotopyPiece
