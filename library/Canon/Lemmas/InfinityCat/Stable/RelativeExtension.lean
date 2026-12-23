import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.PrismLifting
import Canon.Lemmas.InfinityCat.RelativeColimitComposite
import Canon.Lemmas.InfinityCat.Stable.DiagramExtension
import Canon.Lemmas.SSet.HomotopyEdge

/-!
# Initial extensions over a base

Let `p : X ⟶ Y` be an inner fibration over a quasicategory.  A diagram that is an initial
extension and has an image that is one extends families of diagrams over any given image: the
two images of an extension and of the given one are homotopic relative to the family, and this
homotopy lifts.

## Main results

* `InfinityCat.IsInitialExtension.exists_extension_over`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {B X Y : SSet.{u}} {S : B.Subcomplex}

/-- **Initial extensions over a base.** -/
theorem IsInitialExtension.exists_extension_over [Quasicategory Y] {p : X ⟶ Y} [InnerFibration p]
    {z : B ⟶ X} (hz : IsInitialExtension S.ι z) (hzp : IsInitialExtension S.ι (z ≫ p)) {n : ℕ}
    (f : (S.unionProd (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ X)
    (hf : lift (𝟙 B) (const (boundaryVertex n 0)) ≫ Subcomplex.unionProd.ι₁ _ _ ≫ f = z)
    (W : B ⊗ Δ[n + 1] ⟶ Y)
    (hW : f ≫ p = (S.unionProd (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex)).ι ≫ W) :
    ∃ F : B ⊗ Δ[n + 1] ⟶ X,
      (S.unionProd (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex)).ι ≫ F = f ∧ F ≫ p = W := by
  obtain ⟨F₀, hF₀⟩ := isInitialExtension_iff_unionProd.1 hz n f hf
  let U := S.unionProd (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex)
  have hU : U.ι ≫ F₀ ≫ p = U.ι ≫ W := by rw [← Category.assoc, hF₀, hW]
  let u₀ := MonoidalClosed.curry (F₀ ≫ p)
  let u₁ := MonoidalClosed.curry W
  -- the two images are homotopic relative to the family
  obtain ⟨H, hH₀, hH₁, hHD, hHS⟩ := IsInitialOver.exists_homotopy
    (π := (MonoidalClosed.pre S.ι).app Y) (u₀ := u₀) (u₁ := u₁)
    (MonoidalClosed.uncurry_injective (by
      simp only [u₀, u₁, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
      rw [← Subcomplex.unionProd.ι₁_ι_assoc (X := B) S, hU, Subcomplex.unionProd.ι₁_ι_assoc]))
    (MonoidalClosed.uncurry_injective (by
      simp only [u₀, u₁, uncurry_comp_pre, MonoidalClosed.uncurry_curry]
      rw [← Subcomplex.unionProd.ι₂_ι_assoc, ← hU, Subcomplex.unionProd.ι₂_ι_assoc]))
    (by
      refine (congrArg (IsInitialOver _) ?_).mpr hzp
      refine (Equiv.symm_apply_eq _).1 ?_
      rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry, ← hf,
        ← hF₀]
      rfl)
  let v : Δ[1] ⊗ (B ⊗ Δ[n + 1]) ⟶ Y :=
    lift (snd _ _ ≫ fst _ _) (lift (snd _ _ ≫ snd _ _) (fst _ _)) ≫ MonoidalClosed.uncurry H
  have hA : ∀ b : (B ⊗ Δ[n + 1] : SSet.{u}) _⦋0⦌, b ∈ U.obj (op ⦋0⦌) := fun b =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [boundary_obj_eq_univ]))
  have hD' := congrArg MonoidalClosed.uncurry hHD
  have hS' := congrArg MonoidalClosed.uncurry hHS
  simp only [u₀, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry] at hD'
  simp only [u₀, ← Category.assoc] at hS'
  rw [uncurry_comp_pre, uncurry_comp_pre, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry] at hS'
  obtain ⟨l, hl, -, hlp⟩ := exists_lift_homotopy_zero (p := p) U hA (snd _ _ ≫ f) F₀ v
    (by rw [lift_snd_assoc, Category.id_comp, hF₀])
    (by
      ext d ⟨t, ⟨⟨b, y⟩, hy⟩⟩
      refine (congrArg (fun φ => φ.app d ⟨(b, y), hy⟩) (hW.trans hU.symm)).trans ?_
      rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hy with h | h
      · exact (congrArg (fun φ => φ.app d (b, ((⟨y, h⟩, t) :
          ((∂Δ[n + 1] : SSet.{u}) ⊗ Δ[1] : SSet.{u}).obj d))) hD').symm
      · exact (congrArg (fun φ => φ.app d ((⟨b, h⟩ : (S : SSet.{u}).obj d), (y, t))) hS').symm)
    (by
      have h := congrArg MonoidalClosed.uncurry hH₀
      simp only [u₀, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry] at h
      rw [← h]
      rfl)
    (fun m b _ _ => by
      rw [lift_snd_assoc]
      refine (congrArg (fun φ => IsCoCartesianEdge _ (SSet.yonedaEquiv φ))
        (SSet.const_comp _ _)).mpr ?_
      rw [SSet.yonedaEquiv_const_one]
      exact isCoCartesianEdge_σ inferInstance _)
  refine ⟨lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ l, ?_, ?_⟩
  · have h := lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (U : SSet.{u})) ≫= hl
    rw [lift_snd_assoc, Category.id_comp] at h
    exact Eq.trans rfl h
  · rw [Category.assoc, hlp]
    have h := congrArg MonoidalClosed.uncurry hH₁
    simp only [u₁, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry] at h
    rw [← h]
    rfl

end InfinityCat
