/-
The standard torus in three-space with a product neighbourhood.
-/
import Canon.Lemmas.FloerApplications.Contact.Diagram.SpaceCoord
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Manifold.BicollarSide
import Canon.Manifold3.WeakReducibility
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# The standard torus in three-space

The map `(z, ζ) ↦ (exp (re ζ) z, im ζ)` embeds `S¹ × ℂ` into `ℂ × ℝ = ℝ³` as the complement of the
vertical axis. The image of `S¹ × S¹` is a torus, and the exponential map of the plane gives it a
product neighbourhood.  The torus bounds a solid torus; an upright disc spans it inside, and a flat
disc outside.

## Main definitions

* `Published2.Heegaard.tube`, `Published2.Heegaard.solidTorus`: the map and the open solid torus.
* `Published2.Heegaard.torusCollar`: the product neighbourhood of the torus, with
  `Published2.Heegaard.isBicollarBounding_torusCollar`.
-/

open Function Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace Published2.Heegaard

/-- The map `(z, t) ↦ eᵗ z` from the cylinder to the plane. -/
def expCircle (p : Circle × ℝ) : ℂ := Real.exp p.2 * p.1

/-- The map `(z, t) ↦ eᵗ z` is a local diffeomorphism. -/
theorem isLocalDiffeomorph_expCircle :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ expCircle := by
  rintro ⟨z, t⟩
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  have h1 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map Circle.exp (id : ℝ → ℝ)) (θ, t) :=
    (Manifold.isLocalDiffeomorph_circleExp θ).prodMap
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph t)
  change IsLocalDiffeomorphAt _ _ _ expCircle (Prod.map Circle.exp id (θ, t))
  refine Manifold.isLocalDiffeomorphAt_of_comp_right h1 ?_
  let L : (ℝ × ℝ) ≃L[ℝ] ℂ :=
    (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans Complex.equivRealProdCLM.symm
  have h2 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Complex.exp (L (θ, t)) :=
    Manifold.isLocalDiffeomorphAt_of_analyticAt (by fun_prop) (by simp)
  have h3 : expCircle ∘ Prod.map Circle.exp id = Complex.exp ∘ L := by
    funext p
    have h : L p = p.2 + p.1 * Complex.I := by
      simp [L, Complex.equivRealProdCLM_symm_apply]
    simp only [comp_apply, h, Complex.exp_add, expCircle, Prod.map_fst, Prod.map_snd, id_eq,
      Circle.coe_exp, Complex.ofReal_exp]
  rw [h3, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact (L.toDiffeomorph.isLocalDiffeomorph (θ, t)).comp _ _ h2

/-- The map `(z, t) ↦ eᵗ z` is injective. -/
theorem injective_expCircle : Injective expCircle := fun p q h => by
  have hn := congrArg norm h
  simp only [expCircle, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp,
    Circle.norm_coe, mul_one, Real.exp_eq_exp] at hn
  refine Prod.ext (Circle.ext ?_) hn
  simpa [expCircle, hn] using h

theorem norm_expCircle (p : Circle × ℝ) : ‖expCircle p‖ = Real.exp p.2 := by
  simp only [expCircle, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp,
    Circle.norm_coe, mul_one]

/-- The open tube `(z, ζ) ↦ (exp (re ζ) z, im ζ)` about the unit circle of the horizontal plane,
which fills the complement of the vertical axis. -/
def tube (p : Circle × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  FarFloer.Contact.spaceCoord.symm (expCircle (p.1, p.2.re), p.2.im)

theorem injective_tube : Injective tube := fun p q h => by
  have h1 := FarFloer.Contact.spaceCoord.symm.injective h
  have h2 := injective_expCircle (congrArg Prod.fst h1)
  exact Prod.ext (Prod.ext_iff.1 h2).1 (Complex.ext (Prod.ext_iff.1 h2).2 (Prod.ext_iff.1 h1).2)

theorem isLocalDiffeomorph_tube :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ tube := by
  have h1 : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) ∞
      (Prod.map id Complex.equivRealProdCLM : Circle × ℂ → Circle × (ℝ × ℝ)) := by
    refine (Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph.prodMap ?_
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact Complex.equivRealProdCLM.toDiffeomorph.isLocalDiffeomorph
  have h2 := (Diffeomorph.prodAssoc (𝓡 1) 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) Circle ℝ ℝ ∞).symm.isLocalDiffeomorph
  have h3 : IsLocalDiffeomorph (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map expCircle (id : ℝ → ℝ)) :=
    isLocalDiffeomorph_expCircle.prodMap (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph
  have h4 : IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ FarFloer.Contact.spaceCoord.symm := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact FarFloer.Contact.spaceCoord.symm.toDiffeomorph.isLocalDiffeomorph
  exact fun p => (((h1 p).comp _ _ (h2 _)).comp _ _ (h3 _)).comp _ _ (h4 _)

theorem isOpenEmbedding_tube : IsOpenEmbedding tube :=
  .of_continuous_injective_isOpenMap isLocalDiffeomorph_tube.contMDiff.continuous injective_tube
    isLocalDiffeomorph_tube.isLocalHomeomorph.isOpenMap

/-- The open solid torus. -/
def solidTorus : Set (EuclideanSpace ℝ (Fin 3)) := tube '' (univ ×ˢ ball 0 1)

/-- The closure of the open solid torus. -/
theorem closure_solidTorus : closure solidTorus = tube '' (univ ×ˢ closedBall 0 1) := by
  have h : IsCompact (tube '' (univ ×ˢ closedBall 0 1)) :=
    (isCompact_univ.prod (isCompact_closedBall _ _)).image isOpenEmbedding_tube.continuous
  refine Subset.antisymm (closure_minimal (image_mono (prod_mono_right ball_subset_closedBall))
    h.isClosed) ?_
  rw [← closure_ball (0 : ℂ) one_ne_zero, ← closure_univ, ← closure_prod_eq]
  exact image_closure_subset_closure_image isOpenEmbedding_tube.continuous

/-- The product neighbourhood of the torus. -/
def torusCollar (q : (Circle × Circle) × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  tube (q.1.1, -expCircle (q.1.2, q.2))

/-- A point of the product neighbourhood lies in the solid torus exactly when its level is
negative. -/
theorem torusCollar_mem_iff (p : Circle × Circle) (t : ℝ) :
    torusCollar (p, t) ∈ solidTorus ↔ t < 0 := by
  rw [torusCollar, solidTorus, injective_tube.mem_set_image]
  simp [norm_expCircle]

/-- The torus `S¹ × S¹` as the level zero of its product neighbourhood. -/
theorem torusCollar_image : torusCollar '' (univ ×ˢ {0}) = tube '' (univ ×ˢ sphere 0 1) := by
  ext x
  constructor
  · rintro ⟨⟨⟨z, w⟩, t⟩, ⟨-, rfl⟩, rfl⟩
    exact ⟨_, ⟨mem_univ _, by simp [norm_expCircle]⟩, rfl⟩
  · rintro ⟨⟨z, ζ⟩, ⟨-, hζ⟩, rfl⟩
    refine ⟨((z, ⟨-ζ, mem_sphere_zero_iff_norm.2 ?_⟩), 0), ⟨mem_univ _, rfl⟩, ?_⟩
    · simpa using hζ
    · simp [torusCollar, expCircle]

theorem isLocalDiffeomorph_torusCollar :
    IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ torusCollar := by
  let A : ((Circle × Circle) × ℝ) ≃ₘ⟮((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ),
      (𝓡 1).prod ((𝓡 1).prod 𝓘(ℝ, ℝ))⟯ Circle × (Circle × ℝ) :=
    { toEquiv := Equiv.prodAssoc Circle Circle ℝ
      contMDiff_toFun := (contMDiff_fst.comp contMDiff_fst).prodMk
        ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)
      contMDiff_invFun := (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
        (contMDiff_snd.comp contMDiff_snd) }
  have hn : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun ζ : ℂ => -ζ :=
    (LinearIsometryEquiv.neg ℝ (E := ℂ)).toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph
  have h2 : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ fun p => -expCircle p := fun p =>
    (isLocalDiffeomorph_expCircle p).comp _ _ (hn _)
  have h3 := (Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph.prodMap h2
  exact fun q => ((A.isLocalDiffeomorph q).comp _ _ (h3 _)).comp _ _ (isLocalDiffeomorph_tube _)

theorem isOpen_solidTorus : IsOpen solidTorus :=
  isOpenEmbedding_tube.isOpenMap _ (isOpen_univ.prod isOpen_ball)

theorem isBicollarBounding_torusCollar :
    Manifold.IsBicollarBounding ((𝓡 1).prod (𝓡 1)) (𝓡 3) torusCollar solidTorus := by
  refine ⟨isLocalDiffeomorph_torusCollar, fun p q h => ?_, isOpen_solidTorus, ?_,
    torusCollar_mem_iff⟩
  · have h1 := injective_tube h
    have h2 := injective_expCircle (neg_injective (Prod.ext_iff.1 h1).2)
    exact Prod.ext (Prod.ext (Prod.ext_iff.1 h1).1 (Prod.ext_iff.1 h2).1) (Prod.ext_iff.1 h2).2
  · rw [isOpen_solidTorus.frontier_eq, closure_solidTorus, torusCollar_image, solidTorus,
      ← image_sdiff injective_tube]
    congr 1
    ext ⟨z, ζ⟩
    simp [le_antisymm_iff]

/-- The upright discs of the solid torus are smooth. -/
theorem isSmoothDisc_upright (z : Circle) :
    Manifold3.IsSmoothDisc ((fun ζ => tube (z, ζ)) '' closedBall 0 1)
      ((fun ζ => tube (z, ζ)) '' sphere 0 1) := by
  have hj : ContMDiff 𝓘(ℝ, ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ fun ζ : ℂ => (z, ζ) :=
    contMDiff_const.prodMk contMDiff_id
  refine ⟨_, ⟨univ, isOpen_univ, subset_univ _,
    (isLocalDiffeomorph_tube.contMDiff.comp hj).contMDiffOn⟩,
    fun _ _ _ _ h => (Prod.ext_iff.1 (injective_tube h)).2, fun ζ _ => ?_, rfl, rfl⟩
  have h := mfderiv_comp ζ (isLocalDiffeomorph_tube.contMDiff.mdifferentiableAt (by simp))
    (hj.mdifferentiableAt (x := ζ) (by simp))
  change Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (tube ∘ fun ζ => (z, ζ)) ζ)
  rw [h, mfderiv_prod_right]
  exact ((isLocalDiffeomorph_tube _).bijective_mfderiv (by simp)).1.comp
    (LinearMap.inr_injective (R := ℝ) (M := EuclideanSpace ℝ (Fin 1)) (M₂ := ℂ))

/-- A flat disc about the vertical axis is smooth. -/
theorem isSmoothDisc_flat {r : ℝ} (hr : 0 < r) :
    Manifold3.IsSmoothDisc
      ((fun ζ : ℂ => FarFloer.Contact.spaceCoord.symm ((r : ℂ) * ζ, 0)) '' closedBall 0 1)
      ((fun ζ : ℂ => FarFloer.Contact.spaceCoord.symm ((r : ℂ) * ζ, 0)) '' sphere 0 1) := by
  let L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    FarFloer.Contact.spaceCoord.symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.inl ℝ ℂ ℝ).comp (r • ContinuousLinearMap.id ℝ ℂ))
  have hL : (fun ζ : ℂ => FarFloer.Contact.spaceCoord.symm ((r : ℂ) * ζ, 0)) = L := by
    funext ζ
    rw [← Complex.real_smul]
    rfl
  have hi : Injective L := fun a b h => by
    have := (Prod.ext_iff.1 (FarFloer.Contact.spaceCoord.symm.injective h)).1
    simpa [hr.ne'] using this
  rw [hL]
  refine ⟨L, ⟨univ, isOpen_univ, subset_univ _, L.contDiff.contMDiff.contMDiffOn⟩, hi.injOn,
    fun ζ _ => ?_, rfl, rfl⟩
  rw [mfderiv_eq_fderiv, L.fderiv]
  exact hi

end Published2.Heegaard
