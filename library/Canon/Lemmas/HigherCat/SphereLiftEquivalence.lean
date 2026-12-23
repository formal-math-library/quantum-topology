import Canon.HigherCat.HomotopyFiberProduct
import Canon.Lemmas.HigherCat.CoherentExhaust
import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.HigherCat.LoopingPath
import Canon.Lemmas.HigherCat.PathSpaceRetract

/-!
# Maps of Kan complexes that lift spheres up to homotopy

Let `f` be a map of Kan complexes such that a sphere in the source whose image is filled has a
filler whose image is homotopic to the given one relative to the boundary. Then the projection of
the mapping path space of `f` to the target lifts against the boundaries, so `f` is a weak
homotopy equivalence.

* `HigherCat.isWeakEquivalence_of_sphere_lifts`: the criterion.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
  Opposite

open scoped SSet.modelCategoryQuillen

namespace HigherCat

/-- A map of Kan complexes that lifts filled spheres up to homotopy relative to the boundary is a
weak homotopy equivalence. -/
theorem isWeakEquivalence_of_sphere_lifts {E T : SSet.{u}} [SSet.KanComplex E] [SSet.KanComplex T]
    (f : E ⟶ T)
    (h : ∀ (n : ℕ) (b : (∂Δ[n] : SSet.{u}) ⟶ E) (c : Δ[n] ⟶ T), ∂Δ[n].ι ≫ c = b ≫ f →
      ∃ a : Δ[n] ⟶ E, ∂Δ[n].ι ≫ a = b ∧ ∃ K : Δ[n] ⊗ Δ[1] ⟶ T,
        SSet.ι₀ ≫ K = c ∧ SSet.ι₁ ≫ K = a ≫ f ∧
          ∂Δ[n].ι ▷ Δ[1] ≫ K = fst _ _ ≫ ∂Δ[n].ι ≫ c) :
    IsWeakEquivalence f := by
  have hf : hoPullback.lift (a := 𝟙 E) (b := f) (f := f) (g := 𝟙 T) (by simp) ≫
      hoPullback.snd f (𝟙 T) = f := hoPullback.lift_snd _
  rw [← hf]
  refine (isWeakEquivalence_hoPullback_lift_id f).comp
    (isWeakEquivalence_of_rlp_monomorphisms ?_)
  rw [SSet.rlp_monomorphisms]
  rintro A B i ⟨n⟩
  constructor
  intro b' c sq
  have := fibration_lift_pathSpace_ev T
  have : Fibration (snd T T) := fibration_snd T T
  have hev : Fibration (pathSpace.ev T 1) := by
    rw [show pathSpace.ev T 1 = lift (pathSpace.ev T 0) (pathSpace.ev T 1) ≫ snd T T from
      (lift_snd _ _).symm]
    infer_instance
  have : SSet.KanComplex (pathSpace T) := isFibrant_of_fibration (pathSpace.ev T 1)
  let b := b' ≫ hoPullback.fst f (𝟙 T)
  let H := b' ≫ hoPullback.path f (𝟙 T)
  have hH₀ : H ≫ pathSpace.ev T 0 = b ≫ f := by
    simp only [H, b, Category.assoc, ← hoPullback.condition₀]
  have hH₁ : H ≫ pathSpace.ev T 1 = ∂Δ[n].ι ≫ c := by
    simp only [H, Category.assoc, ← hoPullback.condition₁, Category.comp_id]
    exact sq.w
  have := hasLiftingProperty_of_fibration_of_isWeakEquivalence
    (isWeakEquivalence_pathSpace_ev T 1) ∂Δ[n].ι
  have sqH : CommSq H ∂Δ[n].ι (pathSpace.ev T 1) c := ⟨hH₁⟩
  obtain ⟨a, ha, K, hK₀, hK₁, hK⟩ := h n b (sqH.lift ≫ pathSpace.ev T 0)
    (by rw [sqH.fac_left_assoc, hH₀])
  obtain ⟨G, hG, hGb, -⟩ := exists_lift_cylinder_of_mono ∂Δ[n].ι
    (lift K (fst _ _ ≫ c)) (fst _ _ ≫ H) (p := lift (pathSpace.ev T 0) (pathSpace.ev T 1)) 0
    sqH.lift (by
      simp only [comp_lift, Category.assoc, hH₀, hH₁, hK, whiskerRight_fst_assoc,
        sqH.fac_left_assoc])
    (by
      rw [comp_lift, comp_lift, lift_fst_assoc, Category.id_comp, sqH.fac_right]
      exact congrArg (lift · c) hK₀.symm)
    (by rw [sqH.fac_left, lift_fst_assoc, Category.id_comp])
  let H' : Δ[n] ⟶ pathSpace T := SSet.ι₁ ≫ G
  have hH' : ∂Δ[n].ι ≫ H' = H := by
    have h₁ : ∂Δ[n].ι ≫ (SSet.ι₁ : (Δ[n] : SSet.{u}) ⟶ Δ[n] ⊗ Δ[1]) =
        SSet.ι₁ ≫ ∂Δ[n].ι ▷ Δ[1] :=
      lift_id_const_whiskerRight ∂Δ[n].ι 1
    simp only [H', reassoc_of% h₁, hGb, SSet.ι₁_fst_assoc]
  have hH'₀ : H' ≫ pathSpace.ev T 0 = a ≫ f := by
    have e := congrArg (fun t => SSet.ι₁ ≫ t ≫ fst T T) hG
    simp only [Category.assoc, lift_fst, hK₁] at e
    simpa [H'] using e
  have hH'₁ : H' ≫ pathSpace.ev T 1 = c := by
    have e := congrArg (fun t => SSet.ι₁ ≫ t ≫ snd T T) hG
    simp only [Category.assoc, lift_snd, SSet.ι₁_fst_assoc] at e
    simpa [H'] using e
  refine CommSq.HasLift.mk'
    { l := hoPullback.mk a c H' hH'₀.symm (by rw [hH'₁, Category.comp_id])
      fac_left := hoPullback.hom_ext ?_ ?_ ?_
      fac_right := hoPullback.mk_snd _ _ _ _ _ }
  · rw [Category.assoc, hoPullback.mk_fst, ha]
  · rw [Category.assoc, hoPullback.mk_snd, sq.w]
  · rw [Category.assoc, hoPullback.mk_path, hH']

end HigherCat
