/-
Pieces of an oriented manifold as subsets with collars and as embedded bordisms.
-/
import Canon.Bordism.Unoriented.Forget
import Canon.Lemmas.Links2.Bordism.OrientedPiece
import Canon.Lemmas.Links2.Proofs.Bordism.Cylinder
import Canon.Lemmas.Links2.Proofs.BordismPiece.SmoothPiece
import Canon.Other.Proofs.Lemmas.TQFT.Surface.Piece

/-!
# Pieces of an oriented manifold

The proofs about surfaces cut an oriented manifold `M`, for instance a bordism, into pieces: a piece
is a compact subset of `M` with collars, read in `M`, of the two halves of its boundary.  An
official piece is an abstract oriented bordism with an embedding in `M` that preserves orientation.
Every piece of the proofs is the image of an official piece, and every official piece arises so from
one piece of the proofs, up to isomorphism.

The half line is the last factor of a collar in the proofs and the first one officially, so the
orientation of `M` gets the sign `(-1) ^ d`, for ends of dimension `d`.

## Main definitions

* `Published2.Links.BordismPiece.officialPiece`: the official piece of a piece of the proofs.

## Main results

* `Published2.Links.BordismPiece.existsUnique_officialPiece`
-/

open Function Set
open scoped Manifold ContDiff
open BordismB (halfLine)
open BordismB.ClosedOrientedManifold (ofOther)
open Published2.Bordism (OrientedPiece)
open Published2.Links.Bordism

noncomputable section

namespace Published2.Links.BordismPiece

variable {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M]
  [IsManifold (Canon.collarModel d) ∞ M] {o : Canon.ManifoldOrientation (Canon.collarModel d) M}
  {A B : Canon.ClosedOrientedManifold d}
  {E H M' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M'] [T2Space M']
  [ChartedSpace H M'] [IsManifold I ∞ M'] {o' : Manifold.Orientation I M'}
  (Φ : M ≃ₘ^∞⟮Canon.collarModel d, I⟯ M')
  (hΦ : (signed d (Manifold.Orientation.ofOther o)).Preserves o' Φ)

/-- A piece of the proofs as an official piece: its bordism with the inclusion of its points, where
the manifold may be read through a diffeomorphism `Φ`. -/
def officialPiece (P : Canon.CollaredPiece o A B) : OrientedPiece o' (ofOther A) (ofOther B) :=
  .ofPreserves (official P.toBordism) (Φ ∘ P.val ∘ (officialDiffeomorph P.toBordism).symm)
    (Φ.injective.comp (P.val_injective.comp (officialDiffeomorph P.toBordism).symm.injective))
    (Φ.contMDiff.comp (P.contMDiff_val.comp (officialDiffeomorph P.toBordism).symm.contMDiff))
    fun x => by
      have h1 : (signed d (Manifold.Orientation.ofOther P.orientation)).Preserves
          (signed d (Manifold.Orientation.ofOther o)) P.val :=
        (preserves_signed_iff d).2 ((Manifold.Orientation.preserves_ofOther_iff _ _ _).2
          P.isOrientationPreserving_val)
      exact (hΦ _).comp ((h1 _).comp (preserves_officialDiffeomorph_symm P.toBordism x)
        (P.contMDiff_val.mdifferentiable (by simp) _)
        ((officialDiffeomorph P.toBordism).symm.mdifferentiable (by simp) _))
        (Φ.mdifferentiable (by simp) _)
        ((P.contMDiff_val.comp (officialDiffeomorph P.toBordism).symm.contMDiff).mdifferentiable
          (by simp) _)

/-- The points of the official piece. -/
theorem range_officialPiece (P : Canon.CollaredPiece o A B) :
    range (officialPiece Φ hΦ P).incl = Φ '' P.carrier := by
  rw [← P.range_val, ← range_comp]
  exact (officialDiffeomorph P.toBordism).symm.surjective.range_comp (Φ ∘ P.val)

omit [T2Space M] in
/-- A collar with the half line first, read in the manifold of the proofs with the half line
second. -/
theorem preserves_comp_collar {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace (d + 1)) W] [IsManifold (𝓡∂ (d + 1)) 1 W]
    {o₁ : Manifold.Orientation (𝓡∂ (d + 1)) W} {o₂ : Manifold.Orientation (Canon.collarModel d) M}
    {g : W → M} (hg : ContMDiff (𝓡∂ (d + 1)) (Canon.collarModel d) ∞ g)
    (h : o₁.Preserves (signed d o₂) g) {C : BordismB.ClosedOrientedManifold d}
    {c : EuclideanHalfSpace 1 × C.carrier → W}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 d)) (𝓡∂ (d + 1)) ∞ c)
    (ho : (halfLine.prod C.orientation).Preserves o₁ c) :
    (C.orientation.prod halfLine).Preserves o₂ (g ∘ c ∘ Prod.swap) := fun p => by
  have h1 := (preserves_signed_iff d).2 h
  rw [signed_signed] at h1
  exact (h1 _).comp (preserves_comp_swap_symm hc ho p) (hg.mdifferentiable (by simp) _)
    ((hc.contMDiff.comp (contMDiff_snd.prodMk contMDiff_fst)).mdifferentiable (by simp) _)

omit [FiniteDimensional ℝ E] [T2Space M'] in
include hΦ in
/-- The points and the collars of an official piece make a piece of the proofs. -/
theorem exists_collaredPiece (Q : OrientedPiece o' (ofOther A) (ofOther B)) :
    ∃ P : Canon.CollaredPiece o A B, Φ '' P.carrier = range Q.incl ∧
      (∀ p, Φ (P.inMap p) = Q.incl (Q.inCollar p.swap)) ∧
        ∀ p, Φ (P.outMap p) = Q.incl (Q.outCollar p.swap) := by
  have hs : ContMDiff (𝓡∂ (d + 1)) (Canon.collarModel d) ∞ (Φ.symm ∘ Q.incl) :=
    Φ.symm.contMDiff.comp Q.isDomain_incl.2.1
  have ho : Q.orientation.Preserves (signed d (Manifold.Orientation.ofOther o))
      (Φ.symm ∘ Q.incl) := fun x =>
    (hΦ.diffeomorph_symm _).comp (Q.isDomain_incl.2.2.2 x) (Φ.symm.mdifferentiable (by simp) _)
      (Q.isDomain_incl.2.1.mdifferentiable (by simp) _)
  let R : Published2.Bordism.Piece (Canon.collarModel d) M (ofOther A).forget (ofOther B).forget :=
    { Q.toBordismB.forget with
      incl := Φ.symm ∘ Q.incl
      contMDiff_incl := hs
      injective_incl := Φ.symm.injective.comp Q.isDomain_incl.1
      bijective_mfderiv_incl := fun x => OrientedPiece.bijective_mfderiv_of_preservesAt (ho x) }
  refine ⟨{ ofPiece R with
    isOrientationPreserving_inMap := ?_
    isOrientationReversing_outMap := ?_ }, ?_, fun _ => Φ.apply_symm_apply _,
    fun _ => Φ.apply_symm_apply _⟩
  · have h := preserves_comp_collar hs ho Q.isLocalDiffeomorph_inCollar Q.preserves_inCollar
    rw [← Manifold.Orientation.preserves_toOther_iff, toOther_prod_halfLine] at h
    exact h
  · have h := preserves_comp_collar (o₂ := -Manifold.Orientation.ofOther o) hs
      (by rw [signed_neg]; exact Manifold.Orientation.preserves_neg_neg_iff.2 ho)
      Q.isLocalDiffeomorph_outCollar Q.reverses_outCollar
    rw [← Manifold.Orientation.preserves_toOther_iff, toOther_prod_halfLine] at h
    exact h
  · exact (range_comp Φ R.incl).symm.trans
      (congrArg range (funext fun x => Φ.apply_symm_apply (Q.incl x)))

/-- **Pieces of an oriented manifold.**  Every official piece is isomorphic to the official piece of
exactly one piece of the proofs, by a diffeomorphism that preserves orientation and respects the
embeddings and the collars. -/
theorem existsUnique_officialPiece (Q : OrientedPiece o' (ofOther A) (ofOther B)) :
    ∃! P : Canon.CollaredPiece o A B,
      ∃ φ : (officialPiece Φ hΦ P).carrier ≃ₘ^∞⟮𝓡∂ (d + 1), 𝓡∂ (d + 1)⟯ Q.carrier,
        (officialPiece Φ hΦ P).orientation.Preserves Q.orientation φ ∧
          (∀ x, Q.incl (φ x) = (officialPiece Φ hΦ P).incl x) ∧
            (∀ p, φ ((officialPiece Φ hΦ P).inCollar p) = Q.inCollar p) ∧
              ∀ p, φ ((officialPiece Φ hΦ P).outCollar p) = Q.outCollar p := by
  obtain ⟨P, h, hi, ho⟩ := exists_collaredPiece Φ hΦ Q
  obtain ⟨φ, hφ, hφ'⟩ := (officialPiece Φ hΦ P).exists_diffeomorph Q
    ((range_officialPiece Φ hΦ P).trans h)
  refine ⟨P, ⟨φ, hφ, hφ', fun p => Q.isDomain_incl.1 ((hφ' _).trans (hi p.swap)),
    fun p => Q.isDomain_incl.1 ((hφ' _).trans (ho p.swap))⟩, ?_⟩
  rintro P' ⟨ψ, -, hψ, hi', ho'⟩
  have h1 : Φ '' P'.carrier = Φ '' P.carrier := by
    rw [h, ← range_officialPiece Φ hΦ, ← ψ.surjective.range_comp Q.incl]
    exact congrArg range (funext fun x => (hψ x).symm)
  have h2 : ∀ p, Φ (P'.inMap p) = Φ (P.inMap p) := fun p =>
    ((hψ _).symm.trans (congrArg Q.incl (hi' p.swap))).trans (hi p).symm
  have h3 : ∀ p, Φ (P'.outMap p) = Φ (P.outMap p) := fun p =>
    ((hψ _).symm.trans (congrArg Q.incl (ho' p.swap))).trans (ho p).symm
  have h4 : P'.toSmoothPiece = P.toSmoothPiece :=
    smoothPiece_ext (A := (ofOther A).forget) (B := (ofOther B).forget)
      (Φ.injective.image_injective h1) (funext fun p => Φ.injective (h2 p))
      (funext fun p => Φ.injective (h3 p))
  cases P
  cases P'
  rw [Canon.CollaredPiece.mk.injEq]
  exact h4

end Published2.Links.BordismPiece
