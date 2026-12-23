/-
The tensor product formula for the skein module of a union of two solid tori.
-/
import Canon.Lemmas.FurtherNotions.LensSkein.TwoTori
import Canon.Lemmas.Skein.LensSpace.Assembly
import Canon.Lemmas.Skein.StackUnion
import Canon.Skein.LensTensor

/-!
# The tensor product formula for the skein module of a union of two solid tori

Let an oriented 3-manifold `M` be the union of two open solid tori glued by an integer matrix
`(a p; b q)` of determinant `-1` (`FurtherNotions.IsTorusGluing`).  The tensor product
`Skein.LensTensor R A a b p q` of the skein modules of the two solid tori over the skein algebra of
the torus is isomorphic to the Kauffman bracket skein module of links in `M`: this is the formula of
Frohman and Gelca for lens spaces.  The isomorphism sends `1 ⊗ y` to the class of `y` in the second
solid torus, and `[L₁] ⊗ [L₂]` to the class of the union of a link `L₁` near the boundary of the
first solid torus and a link `L₂` near the boundary of the second.

## Main results

* `FurtherNotions.exists_lensTensor_equiv_lensSkein`: the tensor product with the relations of all
  skein elements of the torus, and with the relations of the curves `(m, n)_T`.
* `FurtherNotions.IsTorusGluing.existsUnique_tensorEquiv`: the tensor product formula.
* `FurtherNotions.IsTorusGluing.tensorEquiv_union`: unions of links.
* `FurtherNotions.IsTorusGluing.tensorEquiv_tmul_one`: links in the first solid torus.
-/

open Set Function Skein Skein.Lens Skein.QuantumTorus TensorProduct
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

variable (R : Type*) [CommRing R] (A : Rˣ) {a b p q : ℤ}

/-- The gluing map on the skein algebra of the torus, read in the quantum torus. -/
theorem torusIdentification_skeinFlip (h : a * q - b * p = -1)
    (γ : SkeinAlgebra Surface.torusOrientation R A) :
    torusIdentification R A (skeinFlip R A a p b q γ) =
      torusGluing R A a b p q (torusIdentification R A γ) := by
  have key : (torusIdentification R A).toLinearMap ∘ₗ skeinFlip R A a p b q ∘ₗ
      (torusIdentification R A).symm.toLinearMap = torusGluing R A a b p q := by
    refine LinearMap.ext_on (span_threaded_pair R A) ?_
    rintro _ (rfl | ⟨⟨m, n⟩, rfl⟩)
    · simp [map_torusFlip_one R A h, torusGluing_one]
    · have e : (torusIdentification R A).symm (threaded A detForm (m, n)) =
          torusThreaded R A (m, n) := by
        rw [AlgEquiv.symm_apply_eq, torusIdentification_torusThreaded]
      simp [e, map_torusFlip_torusThreaded R A h, torusIdentification_torusThreaded,
        torusGluing_threaded]
  have h1 := LinearMap.congr_fun key (torusIdentification R A γ)
  simpa using h1

/-- The tensor product over the skein algebra of the torus is `Skein.LensSkein`, which is defined by
the relations of the curves `(m, n)_T` alone. -/
theorem exists_lensTensor_equiv_lensSkein (h : a * q - b * p = -1) :
    ∃ e : LensTensor R A a b p q ≃ₗ[R] LensSkein R A a b p q,
      ∀ t, e (LensTensor.mk R A a b p q t) = LensSkein.mk R A a b p q t := by
  have e : !![-q, p; b, -a] * !![a, p; b, q] = (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two,
      show -q * a + p * b = 1 by linear_combination (-1 : ℤ) * h,
      show b * p + -a * q = 1 by linear_combination (-1 : ℤ) * h, show -q * p + p * q = 0 by ring,
      show b * a + -a * b = 0 by ring]
  exact ⟨Submodule.quotEquivOfEq _ _ (span_torusGluing_balanced R A e), fun _ => rfl⟩

namespace IsTorusGluing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {i₁ i₂ : (Circle × ℝ) × ℝ → M} [T2Space M]

/-- **The tensor product formula.**  For a union of two solid tori glued by the matrix `(a p; b q)`
exactly one linear isomorphism of the tensor product of the skein modules of the two solid tori over
the skein algebra of the torus onto the skein module of links sends `1 ⊗ y` to the class of `y` in
the second solid torus. -/
theorem existsUnique_tensorEquiv [SigmaCompactSpace M] (h : IsTorusGluing o i₁ i₂ a b p q)
    (hE : Module.finrank ℝ E = 3) :
    ∃! e : LensTensor R A a b p q ≃ₗ[R] SkeinModule o R A,
      ∀ γ : SkeinAlgebra Surface.torusOrientation R A,
        e (LensTensor.mk R A a b p q
          (SolidTorusSkein.mk R A 1 ⊗ₜ[R] SolidTorusSkein.mk R A (torusIdentification R A γ))) =
        SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A (i₂ ∘ shell) γ := by
  obtain ⟨hsurj, hker⟩ := h.symm.surjective_and_ker_map_shell R A hE
  obtain ⟨e₀, he₀⟩ := exists_lensTensor_equiv_lensSkein R A h.det
  obtain ⟨e, he⟩ := exists_lensSkein_linearEquiv_of_torus R A (torusIdentification R A)
    (torusIdentification_torusThreaded R A) h.det
    (SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A (i₂ ∘ shell)) hsurj
    (SkeinModule.map (thickenedOrientation Surface.torusOrientation)
      (thickenedOrientation annulusOrientation) R A shell)
    (map_shell_eq_zero_iff R A _ (torusIdentification_torusThreaded R A))
    (skeinFlip R A (-q) p b (-a)) (map_torusFlip_one R A (det_inverse h.det))
    (map_torusFlip_torusThreaded R A (det_inverse h.det)) hker
  refine ⟨e₀.trans e, fun γ => (congrArg e (he₀ _)).trans (he γ), fun e' he' =>
    LinearEquiv.ext fun x => ?_⟩
  obtain ⟨k, hk⟩ := lensClass_surjective R A a b p q (e₀ x)
  have hx : x = LensTensor.mk R A a b p q (SolidTorusSkein.mk R A 1 ⊗ₜ[R]
      SolidTorusSkein.mk R A (torusIdentification R A ((torusIdentification R A).symm k))) := by
    rw [AlgEquiv.apply_symm_apply]
    exact e₀.injective (hk.symm.trans (he₀ _).symm)
  rw [hx, he']
  exact ((congrArg e (he₀ _)).trans (he _)).symm

/-- A skein element of the thickened torus, pushed into the first solid torus, is the skein element
carried over by the gluing map, pushed into the second. -/
theorem map_shell (h : IsTorusGluing o i₁ i₂ a b p q)
    (γ : SkeinAlgebra Surface.torusOrientation R A) :
    SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A (i₁ ∘ shell) γ =
      SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A (i₂ ∘ shell)
        (skeinFlip R A a p b q γ) := by
  have h1 := SkeinModule.map_comp (R := R) (A := A) (h.contMDiff₂.comp contMDiff_shell)
    (h.injective₂.comp injective_shell) h.symm.preserves_comp_shell
    (contMDiff_torusFlip a p b q) (injective_torusFlip h.det) (preserves_torusFlip h.det)
  have e : i₁ ∘ shell = (i₂ ∘ shell) ∘ torusFlip a p b q := funext h.glue
  rw [e]
  exact LinearMap.congr_fun h1 γ

/-- A link that lies near the boundaries of the two solid tori is a product of skein elements of the
torus, pushed into the second solid torus. -/
theorem mk_union (h : IsTorusGluing o i₁ i₂ a b p q)
    {L₁ L₂ : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)}
    {L : FramedLink I M} (h₁ : ∀ w ∈ (L₁ : Set ((Circle × Circle) × ℝ)), w.2 < 0)
    (h₂ : ∀ w ∈ (L₂ : Set ((Circle × Circle) × ℝ)), w.2 < 0)
    (hL : (L : Set M) = (i₁ ∘ shell) '' (L₁ : Set ((Circle × Circle) × ℝ)) ∪
      (i₂ ∘ shell) '' (L₂ : Set ((Circle × Circle) × ℝ))) :
    SkeinModule.mk o R A L =
      SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A (i₂ ∘ shell)
        (skeinFlip R A a p b q
            (SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A L₁) *
          SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A L₂) := by
  have hg := contMDiff_torusFlip a p b q
  have hgi := injective_torusFlip h.det
  have hgo := preserves_torusFlip h.det
  have hdis : ∀ x ∈ ((L₁.map (torusFlip a p b q) :
      FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)) :
        Set ((Circle × Circle) × ℝ)), 0 < x.2 := by
    rw [FramedLink.coe_map hg hgi hgo]
    rintro _ ⟨w, hw, rfl⟩
    exact neg_pos.2 (h₁ w hw)
  have hU := FramedLink.coe_union (L := L₁.map (torusFlip a p b q)) (L' := L₂)
    (disjoint_left.2 fun x hx hx' => lt_asymm (hdis x hx) (h₂ x hx'))
  have e : skeinFlip R A a p b q
        (SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A L₁) *
      SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A L₂ =
        SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A
          ((L₁.map (torusFlip a p b q)).union L₂) := by
    have h0 : (Prod.map id fun t : ℝ => t + 0) = (id : (Circle × Circle) × ℝ → _) :=
      funext fun x => Prod.ext rfl (add_zero _)
    refine (congrArg (· * _) (SkeinModule.map_mk hg hgi hgo L₁)).trans
      (SkeinAlgebra.mk_mul_mk_eq_mk_union_add_height _ R A (c := 0)
        (fun x hx y hy _ => by linarith [hdis x hx, h₂ y hy]) ?_)
    rw [hU, h0, image_id]
  rw [e]
  refine (SkeinModule.map_mk_of_coe_eq (h.contMDiff₂.comp contMDiff_shell)
    (h.injective₂.comp injective_shell) h.symm.preserves_comp_shell ?_).symm
  rw [hL, hU, FramedLink.coe_map hg hgi hgo, image_union, image_image]
  exact congrArg (· ∪ _) (image_congr fun w _ => h.glue w)

/-- The tensor product formula sends `[L₁] ⊗ [L₂]` to the class of the union of `L₁` in the first
solid torus and `L₂` in the second, for framed links that lie near the boundaries. -/
theorem tensorEquiv_union (h : IsTorusGluing o i₁ i₂ a b p q)
    {e : LensTensor R A a b p q ≃ₗ[R] SkeinModule o R A}
    (he : ∀ γ : SkeinAlgebra Surface.torusOrientation R A,
      e (LensTensor.mk R A a b p q
        (SolidTorusSkein.mk R A 1 ⊗ₜ[R] SolidTorusSkein.mk R A (torusIdentification R A γ))) =
          SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A (i₂ ∘ shell) γ)
    {L₁ L₂ : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)}
    {L : FramedLink I M} (h₁ : ∀ w ∈ (L₁ : Set ((Circle × Circle) × ℝ)), w.2 < 0)
    (h₂ : ∀ w ∈ (L₂ : Set ((Circle × Circle) × ℝ)), w.2 < 0)
    (hL : (L : Set M) = (i₁ ∘ shell) '' (L₁ : Set ((Circle × Circle) × ℝ)) ∪
      (i₂ ∘ shell) '' (L₂ : Set ((Circle × Circle) × ℝ))) :
    e (LensTensor.mk R A a b p q
      (SolidTorusSkein.mk R A (torusIdentification R A (SkeinModule.mk _ R A L₁)) ⊗ₜ[R]
        SolidTorusSkein.mk R A (torusIdentification R A (SkeinModule.mk _ R A L₂)))) =
          SkeinModule.mk o R A L := by
  obtain ⟨e₀, he₀⟩ := exists_lensTensor_equiv_lensSkein R A h.det
  rw [h.mk_union R A h₁ h₂ hL, ← he, map_mul, torusIdentification_skeinFlip R A h.det]
  exact congrArg e (e₀.injective ((he₀ _).trans ((mk_tmul_eq_lensClass R A a b p q _ _).trans
    (he₀ _).symm)))

/-- The tensor product formula sends `x ⊗ 1` to the class of `x` in the first solid torus. -/
theorem tensorEquiv_tmul_one (h : IsTorusGluing o i₁ i₂ a b p q)
    {e : LensTensor R A a b p q ≃ₗ[R] SkeinModule o R A}
    (he : ∀ γ : SkeinAlgebra Surface.torusOrientation R A,
      e (LensTensor.mk R A a b p q
        (SolidTorusSkein.mk R A 1 ⊗ₜ[R] SolidTorusSkein.mk R A (torusIdentification R A γ))) =
          SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A (i₂ ∘ shell) γ)
    (γ : SkeinAlgebra Surface.torusOrientation R A) :
    e (LensTensor.mk R A a b p q
      (SolidTorusSkein.mk R A (torusIdentification R A γ) ⊗ₜ[R] SolidTorusSkein.mk R A 1)) =
        SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A (i₁ ∘ shell) γ := by
  obtain ⟨e₀, he₀⟩ := exists_lensTensor_equiv_lensSkein R A h.det
  rw [h.map_shell R A, ← he, torusIdentification_skeinFlip R A h.det]
  have h1 := mk_tmul_eq_lensClass R A a b p q (torusIdentification R A γ) 1
  rw [mul_one] at h1
  exact congrArg e (e₀.injective ((he₀ _).trans (h1.trans (he₀ _).symm)))

end IsTorusGluing

end FurtherNotions
