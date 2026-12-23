/-
The product of the two-sphere and the circle as a union of two solid tori, and its skein module.
-/
import Canon.Lemmas.FurtherTheory.SkeinFloer.SphereCircleSkein.TwoTori
import Canon.Lemmas.Lasagna.SphereSquare.Position.ChartInverse

/-!
# The skein module of the product of the two-sphere and the circle

The sphere less a pole is the plane, by stereographic projection, so the product of the two-sphere
and the circle is the union of two open solid tori.  With the coordinates `z` and `1 / z` their
meridians agree.

## Main results

* `FurtherTheory.SkeinFloer.nonempty_lensSkein_linearEquiv_sphereCircle`
-/

open Function Lasagna.SphereSquare Metric Set Skein Skein.Lens TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

namespace FurtherTheory.SkeinFloer

/-- The complex coordinate across the open solid torus. -/
def planeCoord (x : (Circle × ℝ) × ℝ) : ℂ := ⟨x.1.2, x.2⟩

/-- The chart of the complement of `{(1 : 0)} × S¹`. -/
def northTube (x : (Circle × ℝ) × ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle :=
  (spherePoint (planeCoord x, 1), x.1.1)

/-- The chart of the complement of `{(0 : 1)} × S¹`. -/
def southTube (x : (Circle × ℝ) × ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle :=
  (spherePoint (1, planeCoord x), x.1.1)

/-- The complex coordinate is smooth. -/
theorem contMDiff_planeCoord :
    ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ planeCoord :=
  Complex.equivRealProdCLM.symm.contDiff.contMDiff.comp
    (contMDiff_fst.snd.prodMk_space contMDiff_snd)

/-- The northern chart is smooth. -/
theorem contMDiff_northTube :
    ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod (𝓡 1)) ∞ northTube := fun x =>
  ((contMDiffAt_spherePoint (mk_one_ne_zero _)).comp x
    (contMDiff_planeCoord.prodMk_space contMDiff_const x)).prodMk contMDiff_fst.fst.contMDiffAt

/-- The southern chart is smooth. -/
theorem contMDiff_southTube :
    ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod (𝓡 1)) ∞ southTube := fun x =>
  ((contMDiffAt_spherePoint (one_mk_ne_zero _)).comp x
    (contMDiff_const.prodMk_space contMDiff_planeCoord x)).prodMk contMDiff_fst.fst.contMDiffAt

/-- The plane coordinate of the shell. -/
theorem planeCoord_shell (l m : Circle) (t : ℝ) :
    planeCoord (shell ((l, m), t)) = (Real.exp t : ℂ) * ((m⁻¹ : Circle) : ℂ) := by
  rw [Circle.coe_inv_eq_conj]
  exact shell_plane ((l, m), t)

/-- The gluing map inverts the plane coordinate of the shell. -/
theorem planeCoord_shell_mul (x : (Circle × Circle) × ℝ) :
    planeCoord (shell x) * planeCoord (shell (gluing (-1) 0 0 1 x)) = 1 := by
  obtain ⟨⟨l, m⟩, t⟩ := x
  rw [gluing_apply, planeCoord_shell, planeCoord_shell, mul_mul_mul_comm, ← Complex.ofReal_mul,
    ← Real.exp_add, add_neg_cancel, Real.exp_zero, ← Circle.coe_mul]
  simp

/-- The gluing map keeps the circle coordinate of the shell. -/
theorem shell_gluing_fst (x : (Circle × Circle) × ℝ) :
    (shell (gluing (-1) 0 0 1 x)).1.1 = (shell x).1.1 := by
  obtain ⟨⟨l, m⟩, t⟩ := x
  rw [gluing_apply]
  simp [shell]

/-- Inverse coordinates give one point of the sphere. -/
theorem spherePoint_eq_of_mul_eq_one {z w : ℂ} (h : z * w = 1) :
    spherePoint (1, w) = spherePoint (z, 1) := by
  rw [← spherePoint_mul (left_ne_zero_of_mul_eq_one h) (1, w), mul_one, h]

/-- A smooth map of the open solid torus that keeps the circle coordinate, with a smooth map of
space that returns the plane coordinate, is a local diffeomorphism. -/
theorem isLocalDiffeomorph_of_planeCoord
    {f : (Circle × ℝ) × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
    (hf : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod (𝓡 1)) ∞ f)
    {c : EuclideanSpace ℝ (Fin 3) → ℂ} (hc : ∀ x, ContDiffAt ℝ ∞ c (f x).1)
    (hcf : ∀ x, c (f x).1 = planeCoord x) (hf' : ∀ x, (f x).2 = x.1.1) :
    IsLocalDiffeomorph (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod (𝓡 1)) ∞ f := by
  intro x
  let g : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle → (Circle × ℝ) × ℝ := fun p =>
    ((p.2, (c p.1).re), (c p.1).im)
  have hgf : g ∘ f = id := funext fun y => by
    show (((f y).2, (c (f y).1).re), (c (f y).1).im) = y
    rw [hcf, hf']
    rfl
  have hg : MDifferentiableAt ((𝓡 2).prod (𝓡 1)) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) g (f x) := by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    have h1 : ContMDiffAt ((𝓡 2).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
        (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle => c p.1) (f x) :=
      (hc x).contMDiffAt.comp (f x) (contMDiff_coe_sphere.comp contMDiff_fst).contMDiffAt
    exact ((contMDiffAt_snd.prodMk
      (Complex.reCLM.contDiff.contMDiff.contMDiffAt.comp (f x) h1)).prodMk
      (Complex.imCLM.contDiff.contMDiff.contMDiffAt.comp (f x) h1)).mdifferentiableAt (by simp)
  have hd := mfderiv_comp x hg ((hf x).mdifferentiableAt (by simp))
  rw [hgf, mfderiv_id] at hd
  have hinj : Injective (mfderiv (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod (𝓡 1)) f x) :=
    fun a b h => (DFunLike.congr_fun hd a).trans ((congrArg (mfderiv ((𝓡 2).prod (𝓡 1))
      (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) g (f x)) h).trans (DFunLike.congr_fun hd b).symm)
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun y => hf y) ⟨hinj, ?_⟩
  let L : (EuclideanSpace ℝ (Fin 1) × ℝ) × ℝ →L[ℝ]
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) :=
    mfderiv (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod (𝓡 1)) f x
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap) ?_).1 hinj
  simp

/-- The northern chart is a local diffeomorphism. -/
theorem isLocalDiffeomorph_northTube :
    IsLocalDiffeomorph (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod (𝓡 1)) ∞ northTube := by
  refine isLocalDiffeomorph_of_planeCoord contMDiff_northTube (c := northCoord) (fun x => ?_)
    (fun x => (northCoord_spherePoint one_ne_zero).trans (div_one _)) fun _ => rfl
  refine contDiffAt_northCoord ?_
  rw [northTube, one_sub_height (mk_one_ne_zero _)]
  have := normSq_add_pos (mk_one_ne_zero (planeCoord x))
  simp only [map_one] at this ⊢
  positivity

/-- The southern chart is a local diffeomorphism. -/
theorem isLocalDiffeomorph_southTube :
    IsLocalDiffeomorph (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod (𝓡 1)) ∞ southTube := by
  refine isLocalDiffeomorph_of_planeCoord contMDiff_southTube (c := southCoord) (fun x => ?_)
    (fun x => (southCoord_spherePoint one_ne_zero).trans (div_one _)) fun _ => rfl
  refine contDiffAt_southCoord ?_
  rw [southTube, one_add_height (one_mk_ne_zero _)]
  have := normSq_add_pos (one_mk_ne_zero (planeCoord x))
  simp only [map_one] at this ⊢
  positivity

/-- The northern chart is injective. -/
theorem injective_northTube : Injective northTube := fun x y h => by
  have h1 : planeCoord x = planeCoord y := spherePoint_one_injective (congrArg Prod.fst h)
  exact Prod.ext (Prod.ext (congrArg Prod.snd h) (congrArg Complex.re h1)) (congrArg Complex.im h1)

/-- The southern chart is injective. -/
theorem injective_southTube : Injective southTube := fun x y h => by
  have h1 : planeCoord x = planeCoord y := by
    have := congrArg (fun p => southCoord p.1) h
    simpa [southTube, southCoord_spherePoint] using this
  exact Prod.ext (Prod.ext (congrArg Prod.snd h) (congrArg Complex.re h1)) (congrArg Complex.im h1)

/-- The plane coordinate vanishes on the core only. -/
theorem planeCoord_eq_zero_iff {x : (Circle × ℝ) × ℝ} : planeCoord x = 0 ↔ x.1.2 = 0 ∧ x.2 = 0 :=
  Complex.ext_iff

/-- The northern chart misses the southern core only. -/
theorem range_northTube : range northTube = (southTube '' {x | x.1.2 = 0 ∧ x.2 = 0})ᶜ := by
  refine Subset.antisymm ?_ fun p h => ?_
  · rintro _ ⟨x, rfl⟩ ⟨y, hy, h⟩
    have := cross_eq_of_spherePoint_eq (one_mk_ne_zero _) (mk_one_ne_zero _) (congrArg Prod.fst h)
    simp [planeCoord_eq_zero_iff.2 hy] at this
  · obtain ⟨z, hz⟩ := exists_spherePoint_one_eq (p := p.1) fun hp =>
      h ⟨((p.2, 0), 0), ⟨rfl, rfl⟩, Prod.ext (spherePoint_one_zero.trans hp.symm) rfl⟩
    exact ⟨((p.2, z.re), z.im), Prod.ext hz rfl⟩

/-- The southern chart misses the northern core only. -/
theorem range_southTube : range southTube = (northTube '' {x | x.1.2 = 0 ∧ x.2 = 0})ᶜ := by
  refine Subset.antisymm ?_ fun p h => ?_
  · rintro _ ⟨x, rfl⟩ ⟨y, hy, h⟩
    have := cross_eq_of_spherePoint_eq (mk_one_ne_zero _) (one_mk_ne_zero _) (congrArg Prod.fst h)
    simp [planeCoord_eq_zero_iff.2 hy] at this
  · by_cases hp : p.1 = northPole
    · exact ⟨((p.2, 0), 0), Prod.ext (spherePoint_one_zero.trans hp.symm) rfl⟩
    · obtain ⟨z, hz⟩ := exists_spherePoint_one_eq hp
      have hz0 : z ≠ 0 := fun h0 =>
        h ⟨((p.2, 0), 0), ⟨rfl, rfl⟩, Prod.ext (by rw [← hz, h0]; rfl) rfl⟩
      refine ⟨((p.2, z⁻¹.re), z⁻¹.im), Prod.ext ?_ rfl⟩
      rw [← hz, ← spherePoint_mul (inv_ne_zero hz0) (z, 1), inv_mul_cancel₀ hz0, mul_one]
      rfl

/-- A local diffeomorphism of the open solid torus preserves or reverses orientation. -/
theorem preserves_or_neg_of_isLocalDiffeomorph
    (o : Manifold.Orientation ((𝓡 2).prod (𝓡 1)) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle))
    {f : (Circle × ℝ) × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
    (hf : IsLocalDiffeomorph (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod (𝓡 1)) ∞ f) :
    (thickenedOrientation annulusOrientation).Preserves o f ∨
      (thickenedOrientation annulusOrientation).Preserves (-o) f := by
  have h0 := Manifold.Orientation.preservesAt_or_neg (thickenedOrientation annulusOrientation) o
    ((hf ((1, 0), 0)).mfderivToContinuousLinearEquiv (by simp)).bijective
  exact h0.imp (fun h x => h.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      isPreconnected_univ (fun y _ => hf y) (mem_univ _) (mem_univ x))
    fun h x => h.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      isPreconnected_univ (fun y _ => hf y) (mem_univ _) (mem_univ x)

/-- The two charts agree on the common thickened torus, also after a reflection. -/
theorem southTube_shell_gluing (x : (Circle × Circle) × ℝ) :
    southTube (shell (gluing (-1) 0 0 1 x)) = northTube (shell x) :=
  Prod.ext (spherePoint_eq_of_mul_eq_one (planeCoord_shell_mul x)) (shell_gluing_fst x)

/-- **The skein module of the product of the two-sphere and the circle.** -/
theorem nonempty_lensSkein_linearEquiv_sphereCircle (R : Type*) [CommRing R] (A : Rˣ)
    (o : Manifold.Orientation ((𝓡 2).prod (𝓡 1))
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)) :
    Nonempty (LensSkein R A (-1) 0 0 1 ≃ₗ[R] SkeinModule o R A) := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) = 3 := by simp
  have hdet : (-1 : ℤ) * 1 - 0 * (0 : ℕ) = -1 := by norm_num
  -- both charts preserve the same orientation
  have hsouth : ∀ o', (thickenedOrientation annulusOrientation).Preserves o' northTube →
      (thickenedOrientation annulusOrientation).Preserves o' southTube := fun o' hN =>
    (preserves_or_neg_of_isLocalDiffeomorph o' isLocalDiffeomorph_southTube).resolve_right
      fun hS => by
        let x : (Circle × Circle) × ℝ := ((1, 1), 0)
        have h1 := (hN _).comp (preserves_shell x) (contMDiff_northTube.mdifferentiableAt (by simp))
          (contMDiff_shell.mdifferentiableAt (by simp))
        have h2 := (hS _).comp ((preserves_shell _).comp (preserves_gluing hdet x)
          (contMDiff_shell.mdifferentiableAt (by simp))
          ((contMDiff_gluing _ _ _ _).mdifferentiableAt (by simp)))
          (contMDiff_southTube.mdifferentiableAt (by simp))
          ((contMDiff_shell.comp (contMDiff_gluing _ _ _ _)).mdifferentiableAt (by simp))
        rw [show southTube ∘ shell ∘ gluing (-1) 0 0 1 = northTube ∘ shell from
          funext southTube_shell_gluing] at h2
        exact h1.not_neg h2
  rcases preserves_or_neg_of_isLocalDiffeomorph o isLocalDiffeomorph_northTube with h | h
  · exact nonempty_lensSkein_linearEquiv_of_solidTori R A o hdim contMDiff_northTube
      injective_northTube h contMDiff_southTube injective_southTube (hsouth o h) hdet
      southTube_shell_gluing range_northTube range_southTube
  · let c : (Circle × ℝ) × ℝ → (Circle × ℝ) × ℝ :=
      Prod.map (Prod.map (id : Circle → Circle) (Neg.neg : ℝ → ℝ)) (id : ℝ → ℝ)
    have hc : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
        (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ c :=
      (contMDiff_id.prodMap contDiff_neg.contMDiff).prodMap contMDiff_id
    have hcc : Involutive c := fun x => Prod.ext (Prod.ext rfl (neg_neg _)) rfl
    have hcore : ∀ f : (Circle × ℝ) × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle,
        (f ∘ c) '' {x | x.1.2 = 0 ∧ x.2 = 0} = f '' {x | x.1.2 = 0 ∧ x.2 = 0} := fun f => by
      rw [image_comp, hcc.image_eq_preimage_symm]
      congr 1
      ext x
      exact and_congr_left fun _ => neg_eq_zero
    have hor : ∀ {f : (Circle × ℝ) × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle},
        ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod (𝓡 1)) ∞ f →
        (thickenedOrientation annulusOrientation).Preserves (-o) f →
        (thickenedOrientation annulusOrientation).Preserves o (f ∘ c) := fun hf hfo x => by
      have h1 := (hfo (c x)).neg_neg
      rw [Manifold.Orientation.neg_neg] at h1
      exact h1.comp (UnknotComplement.preservesAt_neg_prodMap_neg x)
        (hf.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))
    have hplane : ∀ y, planeCoord (c y) = -(starRingEnd ℂ) (planeCoord y) := fun y =>
      Complex.ext rfl (neg_neg _).symm
    refine nonempty_lensSkein_linearEquiv_of_solidTori R A o hdim (contMDiff_northTube.comp hc)
      (injective_northTube.comp hcc.injective) (hor contMDiff_northTube h)
      (contMDiff_southTube.comp hc) (injective_southTube.comp hcc.injective)
      (hor contMDiff_southTube (hsouth _ h)) hdet (fun x => ?_) ?_ ?_
    · refine Prod.ext (spherePoint_eq_of_mul_eq_one ?_) (shell_gluing_fst x)
      rw [hplane, hplane, neg_mul_neg, ← map_mul]
      exact (congrArg _ (planeCoord_shell_mul x)).trans (map_one _)
    · rw [hcc.surjective.range_comp, hcore, range_northTube]
    · rw [hcc.surjective.range_comp, hcore, range_southTube]

end FurtherTheory.SkeinFloer

end
