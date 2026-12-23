/-
Coordinates around the core of an annular band in a thickened surface.
-/
import Canon.Published2.DehnTwist.Band
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.ConnectedSum.Interior
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Coordinates around the core of a band

In the product `S × ℝ` of a surface with the line, an annular band of the surface has coordinates
around its core: the angle, the place across the band, counted from the core, and the height.  They
are a local diffeomorphism, so a smooth embedding of `S × ℝ` read in them is smooth with an
injective derivative.
-/

open scoped Manifold ContDiff
open Set Topology Function

noncomputable section

namespace Published2.BandCoordinates

/-- Inside the unit interval the projection of the line onto it is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_projIcc {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ (projIcc (0 : ℝ) 1 zero_le_one) s :=
  ⟨{ toFun := projIcc 0 1 zero_le_one
     invFun := Subtype.val
     source := Ioo 0 1
     target := Subtype.val ⁻¹' Ioo 0 1
     map_source' := fun z hz => by
      simp only [mem_preimage]
      rw [projIcc_of_mem _ (Ioo_subset_Icc_self hz)]
      exact hz
     map_target' := fun z hz => hz
     left_inv' := fun z hz => congrArg Subtype.val (projIcc_of_mem _ (Ioo_subset_Icc_self hz))
     right_inv' := fun z _ => projIcc_val _ z
     open_source := isOpen_Ioo
     open_target := isOpen_Ioo.preimage continuous_subtype_val
     contMDiffOn_toFun := contMDiffOn_projIcc.mono Ioo_subset_Icc_self
     contMDiffOn_invFun := contMDiff_subtypeVal_Icc.contMDiffOn }, hs, fun _ _ => rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- The point of the thickened surface with the coordinates `(t, x, s)`: at the angle `t`, at the
place `x` across the band, counted from the core, and at the height `s`. -/
def coords (b : DehnTwist.AnnularBand I S) (p : ℝ × ℝ × ℝ) : S × ℝ :=
  (b (Circle.exp p.1, projIcc 0 1 zero_le_one (1 / 2 + p.2.1)), p.2.2)

/-- The surface has finite dimension, as it contains a band. -/
theorem finiteDimensional (b : DehnTwist.AnnularBand I S) : FiniteDimensional ℝ E := by
  let p₀ : Circle × Icc (0 : ℝ) 1 := (1, ⊥)
  let A : TangentSpace ((𝓡 1).prod (𝓡∂ 1)) p₀ →ₗ[ℝ] TangentSpace I (b p₀) :=
    (mfderiv ((𝓡 1).prod (𝓡∂ 1)) I b p₀).toLinearMap
  have hA : FiniteDimensional ℝ (TangentSpace ((𝓡 1).prod (𝓡∂ 1)) p₀) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
  exact (LinearEquiv.ofBijective A (b.bijective_mfderiv p₀)).finiteDimensional

/-- The coordinates around the core are a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_coords (b : DehnTwist.AnnularBand I S) {p : ℝ × ℝ × ℝ}
    (hp : p.2.1 ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (coords b) p := by
  have := finiteDimensional b
  let L : (ℝ × ℝ × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ), (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)⟯ ((ℝ × ℝ) × ℝ) :=
    { toFun := fun z => ((z.1, 1 / 2 + z.2.1), z.2.2)
      invFun := fun w => (w.1.1, w.1.2 - 1 / 2, w.2)
      left_inv := fun z => by ext <;> simp
      right_inv := fun z => by ext <;> simp
      contMDiff_toFun := (contDiff_fst.contMDiff.prodMk
        (contDiff_const.add (contDiff_fst.comp contDiff_snd)).contMDiff).prodMk
          (contDiff_snd.comp contDiff_snd).contMDiff
      contMDiff_invFun := (contMDiff_fst.comp contMDiff_fst).prodMk_space
        (((contMDiff_snd.comp contMDiff_fst).sub contMDiff_const).prodMk_space contMDiff_snd) }
  have h1 : 1 / 2 + p.2.1 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have h2 : ((projIcc (0 : ℝ) 1 zero_le_one (1 / 2 + p.2.1) : Icc (0 : ℝ) 1) : ℝ) =
      1 / 2 + p.2.1 := congrArg Subtype.val (projIcc_of_mem _ (Ioo_subset_Icc_self h1))
  have h3 : IsLocalDiffeomorphAt ((𝓡 1).prod (𝓡∂ 1)) I ∞ b
      (Circle.exp p.1, projIcc (0 : ℝ) 1 zero_le_one (1 / 2 + p.2.1)) :=
    Surface.AnnulusExtension.isLocalDiffeomorphAt_of_isInteriorPoint b.contMDiff
      (Surface.AnnulusExtension.isInteriorPoint_annulus (lt_of_lt_of_eq h1.1 h2.symm)
        (lt_of_eq_of_lt h2 h1.2)) (b.bijective_mfderiv _)
  exact (L.isLocalDiffeomorph p).comp _ _
    ((((Manifold.isLocalDiffeomorph_circleExp p.1).prodMap (isLocalDiffeomorphAt_projIcc h1)).comp
      _ _ h3).prodMap ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph p.2.2))

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {c : S × ℝ → F}

/-- A smooth embedding of the thickened surface, read in the coordinates around the core, is
smooth. -/
theorem contDiffOn_comp_coords (b : DehnTwist.AnnularBand I S)
    (hc : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, F) ∞ c) :
    ContDiffOn ℝ ∞ (c ∘ coords b) {p | p.2.1 ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)} := fun _ hp =>
  (hc.contMDiffAt.comp _ (isLocalDiffeomorphAt_coords b hp).contMDiffAt).contDiffAt.contDiffWithinAt

/-- A smooth embedding of the thickened surface, read in the coordinates around the core, has an
injective derivative. -/
theorem injective_fderiv_comp_coords (b : DehnTwist.AnnularBand I S)
    (hc : Manifold.IsImmersion (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, F) ∞ c) {p : ℝ × ℝ × ℝ}
    (hp : p.2.1 ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) : Injective (fderiv ℝ (c ∘ coords b) p) := by
  have h1 := isLocalDiffeomorphAt_coords b hp
  have h2 : Injective (mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, F) c (coords b p)) :=
    (hc.isImmersionAt _).mfderiv_injective (by simp)
  have h3 : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (coords b) p) := by
    rw [← h1.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (h1.mfderivToContinuousLinearEquiv (by simp)).injective
  rw [← mfderiv_eq_fderiv, mfderiv_comp p (hc.contMDiff.mdifferentiableAt (by simp))
    (h1.mdifferentiableAt (by simp))]
  exact h2.comp h3

/-- The velocity of a ray in the coordinates around the core. -/
theorem hasDerivAt_comp_coords (b : DehnTwist.AnnularBand I S)
    (hc : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, F) ∞ c) {γ : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} {u : ℝ}
    (hγ : HasDerivAt γ v u) (hp : (γ u).2.1 ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    HasDerivAt (fun r => c (coords b (γ r))) (fderiv ℝ (c ∘ coords b) (γ u) v) u := by
  have h1 : IsOpen {p : ℝ × ℝ × ℝ | p.2.1 ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)} :=
    isOpen_Ioo.preimage (by fun_prop)
  have h2 := ((contDiffOn_comp_coords b hc).contDiffAt (h1.mem_nhds hp)).differentiableAt
    (by simp)
  exact h2.hasFDerivAt.comp_hasDerivAt u hγ

/-- On the core the coordinates give the core of the band. -/
theorem coords_core (b : DehnTwist.AnnularBand I S) (t s : ℝ) :
    coords b (t, 0, s) = (b.core (Circle.exp t), s) := by
  have h : projIcc (0 : ℝ) 1 zero_le_one (1 / 2 + 0) = ⟨1 / 2, by norm_num, by norm_num⟩ := by
    rw [add_zero]
    exact projIcc_of_mem _ ⟨by norm_num, by norm_num⟩
  simp only [coords, h]
  rfl

end Published2.BandCoordinates
