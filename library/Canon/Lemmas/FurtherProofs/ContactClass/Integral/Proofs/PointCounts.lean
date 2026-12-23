/-
In dimension zero all systems of orientations are images of each other, with their counts.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.PointStrips
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Diagram
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.SignedImages
import Canon.StatementNotions.SignedPerturbation

/-!
# Systems of orientations in dimension zero

The zero-fold symmetric product of a surface is a point.  Its operators have the signs of their
determinants in every system of orientations, and no disc has index one.  So between two points
every system is the image of every other one, with the counts of the hat complexes, and it is
carried to every other one along any choices for one diagram of genus zero.

## Main results

* `FurtherProofs.ContactClass.isImageOrientation_of_eq_zero`: the signs.
* `FurtherProofs.ContactClass.isCarriedAlong_of_genus_eq_zero`: diagrams of genus zero.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer HeegaardFloer.PointOrientation SingularInstanton FloerAnalysis StatementNotions
open FarFloer.ContactIndependence (IsImageOrientation)
open FarFloer.ContactIndependence.PointStrips (sign_point)
open FarFloer.Signs (restrictPaths)
open FloerAnalysis.Orientation (isContinuousFamily_const)

noncomputable section

namespace FurtherProofs.ContactClass

/-- **Without circles** every system of orientations is the image of every other one. -/
theorem isImageOrientation_of_eq_zero {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
    [Nonempty S'] {d d' : ℕ} (hd : d = 0) (hd' : d' = 0) {a b : Fin d → Set S}
    {a' b' : Fin d' → Set S'}
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) (SymmetricProductSpace S' d'))}
    (Φ : SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d' → ℂ)⟯
      SymmetricProductSpace S' d')
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} (hJ : J ∈ 𝒥)
    {J' : EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) (SymmetricProductSpace S' d')} (hJ' : J' ∈ 𝒥')
    (o : CoherentOrientation 𝒥 (torus a) (torus b))
    (o' : CoherentOrientation 𝒥' (torus a') (torus b')) : IsImageOrientation Φ J J' o o' := by
  subst hd hd'
  have h (c : Fin 0 → Set S) (c' : Fin 0 → Set S') : Φ '' torus c = torus c' := by
    obtain ⟨p⟩ : Nonempty (Fin 0 → S) := ⟨Fin.elim0⟩
    have h1 : SymmetricProductSpace.mk p ∈ torus c := ⟨p, fun i => i.elim0, rfl⟩
    have h2 : Φ (SymmetricProductSpace.mk p) ∈ torus c' := by
      obtain ⟨q, hq⟩ := SymmetricProductSpace.mk_surjective (Φ (SymmetricProductSpace.mk p))
      exact ⟨q, fun i => i.elim0, hq⟩
    exact Subset.antisymm (fun y _ => Subsingleton.elim _ y ▸ h2)
      fun y _ => ⟨_, h1, Subsingleton.elim _ _⟩
  exact
    { dim_eq := rfl
      image_lower := h _ _
      image_upper := h _ _
      mem := hJ
      mem' := hJ'
      intertwines := fun _ _ _ _ => Subsingleton.elim (α := Fin 0 → ℂ) _ _
      sign_eq := fun x y x' y' φ φ' r b _ _ hb => by
        rw [operator_eq] at hb
        exact (sign_point o' φ' hJ' _ hb).trans (sign_point o φ hJ r hb).symm }

/-- **Diagrams of genus zero**: along any choices for one diagram every system of orientations on
one side is carried to every one on the other side. -/
theorem isCarriedAlong_of_genus_eq_zero {X : BasedThreeManifold}
    {E : ℝ → AnalyticDiagram X.orientation} (h0 : ∀ t, (E t).genus = 0)
    (h : ∀ t, (E 0).Surface ≃ₜ (E t).Surface) {K : ∀ t, (E t).StructurePath}
    (hK : ∀ t, IsNearlySymmetricPathFor SymmetricProductSpace.mk (E t).nearDiagonal (E t).metric
      (K t)) (G : Set (E 0).Generator) (o : (E 0).Orientations) (o' : (E 1).Orientations) :
    IsCarriedAlong K h o o' ∧
      MatchCounts (h 1) G (E 0).basepoint (E 1).basepoint (K 0) (K 1) o o' := by
  have hd (t : ℝ) : (E t).genus + 1 - 1 = 0 := by rw [h0]
  have hi (t : ℝ) : IsEmpty (Fin ((E t).genus + 1 - 1)) := hd t ▸ Fin.isEmpty
  have hE (t : ℝ) (x : (E t).SymProduct) : SymmetricProductSpace.mk isEmptyElim = x := by
    obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
    exact congrArg _ (Subsingleton.elim _ _)
  let Φ (t : ℝ) : (E 0).SymProduct ≃ₘ^∞⟮𝓘(ℝ, Fin ((E 0).genus + 1 - 1) → ℂ),
      𝓘(ℝ, Fin ((E t).genus + 1 - 1) → ℂ)⟯ (E t).SymProduct :=
    { toFun := fun _ => SymmetricProductSpace.mk isEmptyElim
      invFun := fun _ => SymmetricProductSpace.mk isEmptyElim
      left_inv := hE 0
      right_inv := hE t
      contMDiff_toFun := contMDiff_const
      contMDiff_invFun := contMDiff_const }
  refine ⟨⟨Φ, fun _ => K 0, restrictPaths o (singleton_subset_iff.2 (hK 0)), fun t _ =>
    ⟨⟨fun _ x => x, continuousOn_snd, fun _ _ => ⟨Function.bijective_id, fun _ _ => rfl⟩,
      fun _ => rfl, fun x => ?_⟩, fun _ _ _ _ => Subsingleton.elim (α := Fin _ → ℂ) _ _⟩, rfl,
    ⟨continuousOn_const, fun _ _ => isFormTamed_of_isTamedPath ((extendsToTamed _).1 _ (hK 0)),
      fun x y φ r b b' σ hr hσ => CoherentOrientation.sign_transport o φ (fun _ => K 0)
        (fun _ => r) b b' σ (fun _ _ => ⟨hK 0, hr⟩) continuousOn_const (isContinuousFamily_const hr)
        (hσ.isFraming σ.ne_zero).1 (hσ.isFraming σ.ne_zero).2 hσ⟩,
    isImageOrientation_of_eq_zero (hd 0) (hd 1) (Φ 1) (mem_singleton _) (hK 1) _ o'⟩,
    fun x _ y _ x' y' _ _ => (signedCount_zeroDim (hd 1) o' (K 1) x' y' _).trans
      (signedCount_zeroDim (hd 0) o (K 0) x y _).symm⟩
  obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective x
  exact ⟨p, Equiv.equivOfIsEmpty _ _, hp, congrArg _ (Subsingleton.elim _ _)⟩

end FurtherProofs.ContactClass

end
