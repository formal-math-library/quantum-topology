/-
A meridian and a longitude of the standard torus in three-space.
-/
import Canon.Lemmas.Links2.Heegaard.CircleEmbeddings
import Canon.Lemmas.Links2.Heegaard.StandardTorus
import Canon.Lemmas.Links2.Manifold.BicollarRegion
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Surface.CircleIntersection
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Manifold.Orientation.Euclidean
import Canon.Published2.BoundingDiscs
import Canon.Published2.Heegaard.DualCurves

/-!
# A meridian and a longitude of the standard torus

On the standard torus in three-space the meridian bounds a disc in the solid torus and the longitude
bounds one outside. The two curves meet once.
-/

open Function Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace Published2.Heegaard

open BoundingDiscs

/-- The meridian of the torus. -/
def torusMeridian (_ : Fin 1) (w : Circle) : Circle × Circle := (1, w)

/-- The longitude of the torus. -/
def torusLongitude (_ : Fin 1) (z : Circle) : Circle × Circle := (z, 1)

/-- The two curves meet once. -/
theorem isGeometricallyDual_torus :
    IsGeometricallyDual ((𝓡 1).prod (𝓡 1)) torusMeridian torusLongitude where
  isSmoothEmbedding_left _ := isSmoothEmbedding_longitude 1
  isSmoothEmbedding_right _ := Torus.isSmoothEmbedding_prodMk_one
  disjoint i j h := absurd (Subsingleton.elim i j) h
  existsUnique_mem _ := ⟨(1, 1), by simp [torusMeridian, torusLongitude], by
    rintro ⟨a, b⟩ ⟨⟨z, hz⟩, w, hw⟩
    simp only [torusMeridian, torusLongitude, Prod.mk.injEq] at hz hw
    rw [← hz.1, ← hw.2]⟩
  transverse _ := (Surface.transverse_horizontal_vertical 1 1).symm

/-- The meridian in space. -/
theorem range_meridian (i : Fin 1) :
    range (fun w => torusCollar (torusMeridian i w, 0)) = (fun ζ => tube (1, ζ)) '' sphere 0 1 := by
  ext x
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨-w, by simpa using w.norm_coe, by simp [torusCollar, torusMeridian, expCircle]⟩
  · rintro ⟨ζ, hζ, rfl⟩
    exact ⟨⟨-ζ, mem_sphere_zero_iff_norm.2 (by simpa using hζ)⟩,
      by simp [torusCollar, torusMeridian, expCircle]⟩

/-- The longitude in space. -/
theorem range_longitude (i : Fin 1) :
    range (fun z => torusCollar (torusLongitude i z, 0)) =
      (fun ζ : ℂ => FarFloer.Contact.spaceCoord.symm ((Real.exp (-1) : ℂ) * ζ, 0)) ''
        sphere 0 1 := by
  ext x
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w, by simpa using w.norm_coe, by simp [torusCollar, torusLongitude, expCircle, tube]⟩
  · rintro ⟨ζ, hζ, rfl⟩
    exact ⟨⟨ζ, hζ⟩, by simp [torusCollar, torusLongitude, expCircle, tube]⟩

/-- The meridian bounds a disc in the solid torus, even in the upright open disc that it spans. -/
theorem boundDisjointDiscsIn_meridian {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hU : tube '' ({1} ×ˢ ball 0 1) ⊆ U) :
    BoundDisjointDiscsIn U fun i => range fun w => torusCollar (torusMeridian i w, 0) := by
  refine ⟨fun _ => (fun ζ => tube (1, ζ)) '' closedBall 0 1, fun i => ?_,
    fun i j h => absurd (Subsingleton.elim i j) h⟩
  simp only [range_meridian]
  refine ⟨isSmoothDisc_upright 1, ?_⟩
  rintro _ ⟨⟨ζ, hζ, rfl⟩, h⟩
  refine hU ⟨(1, ζ), ⟨rfl, ?_⟩, rfl⟩
  rw [← closedBall_sdiff_sphere]
  exact ⟨hζ, fun hs => h ⟨ζ, hs, rfl⟩⟩

/-- The longitude bounds a disc outside the solid torus. -/
theorem boundDisjointDiscsIn_longitude {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : U ⊆ solidTorus) :
    BoundDisjointDiscsIn (closure U)ᶜ
      fun i => range fun z => torusCollar (torusLongitude i z, 0) := by
  refine ⟨fun _ => (fun ζ : ℂ => FarFloer.Contact.spaceCoord.symm ((Real.exp (-1) : ℂ) * ζ, 0)) ''
    closedBall 0 1, fun i => ?_, fun i j h => absurd (Subsingleton.elim i j) h⟩
  simp only [range_longitude]
  refine ⟨isSmoothDisc_flat (Real.exp_pos _), ?_⟩
  rintro _ ⟨⟨ζ, hζ, rfl⟩, h⟩
  intro hm
  have hm' := closure_mono hU hm
  rw [closure_solidTorus] at hm'
  obtain ⟨⟨z, ξ⟩, ⟨-, hξ⟩, hz⟩ := hm'
  have h1 : expCircle (z, ξ.re) = Real.exp (-1) * ζ :=
    (Prod.ext_iff.1 (FarFloer.Contact.spaceCoord.symm.injective hz)).1
  have h2 := congrArg norm h1
  rw [norm_expCircle, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h2
  have h3 : ‖ζ‖ < 1 := (mem_closedBall_zero_iff.1 hζ).lt_of_ne fun hn =>
    h ⟨ζ, mem_sphere_zero_iff_norm.2 hn, rfl⟩
  have h4 : Real.exp ξ.re < Real.exp (-1) :=
    h2.trans_lt (mul_lt_of_lt_one_right (Real.exp_pos _) h3)
  have h5 := (abs_le.1 ((Complex.abs_re_le_norm ξ).trans (mem_closedBall_zero_iff.1 hξ))).1
  exact (Real.exp_lt_exp.1 h4).not_ge h5

/-- The product neighbourhood of the torus preserves orientation, for one of the two orientations
of the torus. -/
theorem exists_preserves_torusCollar :
    ∃ o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle),
      (o.prod Manifold.lineOrientation).Preserves (Manifold.Orientation.euclidean 3)
        torusCollar := by
  have hC := isLocalDiffeomorph_torusCollar
  obtain ⟨O, hO, -⟩ := Manifold.Orientation.existsUnique_preserves
    (Manifold.Orientation.euclidean 3) (hC.contMDiff.of_le (by simp))
    fun q => (hC q).bijective_mfderiv (by simp)
  rcases O.eq_or_eq_neg (Surface.torusOrientation.prod Manifold.lineOrientation) with rfl | rfl
  · exact ⟨_, hO⟩
  · exact ⟨-Surface.torusOrientation, by rwa [Manifold.Orientation.neg_prod]⟩

/-- A small round circle on the torus, which bounds a disc on the torus and meets the meridian
twice. -/
def torusRound (_ : Fin 1) (z : Circle) : Circle × Circle :=
  (Circle.exp (z : ℂ).re, Circle.exp (z : ℂ).im)

/-- The small round circle bounds a disc outside the solid torus: the disc on the torus, pushed
outwards. -/
theorem boundDisjointDiscsIn_round :
    BoundDisjointDiscsIn (closure solidTorus)ᶜ
      fun i => range fun z => torusCollar (torusRound i z, 0) := by
  let k : ℂ → Circle × Circle := fun ζ => (Circle.exp ζ.re, Circle.exp ζ.im)
  let f : ℂ → EuclideanSpace ℝ (Fin 3) := fun ζ => torusCollar (k ζ, 1 - ‖ζ‖ ^ 2)
  have hk : IsLocalDiffeomorph 𝓘(ℝ, ℂ) ((𝓡 1).prod (𝓡 1)) ∞ k := by
    have h1 : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ Complex.equivRealProdCLM := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact Complex.equivRealProdCLM.toDiffeomorph.isLocalDiffeomorph
    exact fun ζ => (h1 ζ).comp _ _ ((Manifold.isLocalDiffeomorph_circleExp.prodMap
      Manifold.isLocalDiffeomorph_circleExp) _)
  have hC := isLocalDiffeomorph_torusCollar
  have hh : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ fun ζ : ℂ => 1 - ‖ζ‖ ^ 2 :=
    (contDiff_const.sub (contDiff_norm_sq ℝ)).contMDiff
  have hj : ContMDiff 𝓘(ℝ, ℂ) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞
      fun ζ => (k ζ, 1 - ‖ζ‖ ^ 2) := hk.contMDiff.prodMk hh
  have hs : f '' sphere 0 1 = range fun z => torusCollar (torusRound 0 z, 0) := by
    ext x
    constructor
    · rintro ⟨ζ, hζ, rfl⟩
      exact ⟨⟨ζ, hζ⟩, by simp [f, k, torusRound, mem_sphere_zero_iff_norm.1 hζ]⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z, mem_sphere_zero_iff_norm.2 z.norm_coe, by simp [f, k, torusRound, z.norm_coe]⟩
  refine ⟨fun _ => f '' closedBall 0 1, fun i => ?_, fun i j h => absurd (Subsingleton.elim i j) h⟩
  obtain rfl : i = 0 := Subsingleton.elim i 0
  simp only [← hs]
  refine ⟨⟨f, ⟨univ, isOpen_univ, subset_univ _, (hC.contMDiff.comp hj).contMDiffOn⟩, ?_,
    fun ζ hζ => ?_, rfl, rfl⟩, ?_⟩
  · intro ζ hζ ξ hξ h
    have h1 : k ζ = k ξ := (Prod.ext_iff.1 (isBicollarBounding_torusCollar.2.1 h)).1
    have key : ∀ {a b : ℝ}, |a| ≤ 1 → |b| ≤ 1 → Circle.exp a = Circle.exp b → a = b := by
      intro a b ha hb hab
      have hπ := Real.pi_gt_three
      rw [abs_le] at ha hb
      rw [← Circle.arg_exp (x := a) (by linarith) (by linarith), hab,
        Circle.arg_exp (by linarith) (by linarith)]
    rw [mem_closedBall_zero_iff] at hζ hξ
    exact Complex.ext
      (key ((Complex.abs_re_le_norm ζ).trans hζ) ((Complex.abs_re_le_norm ξ).trans hξ)
        (Prod.ext_iff.1 h1).1)
      (key ((Complex.abs_im_le_norm ζ).trans hζ) ((Complex.abs_im_le_norm ξ).trans hξ)
        (Prod.ext_iff.1 h1).2)
  · have h1 := mfderiv_comp ζ (hC.contMDiff.mdifferentiableAt (by simp))
      (hj.mdifferentiableAt (x := ζ) (by simp))
    change Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (torusCollar ∘ fun ζ => (k ζ, 1 - ‖ζ‖ ^ 2)) ζ)
    rw [h1, mfderiv_prodMk (hk.contMDiff.mdifferentiableAt (by simp))
      (hh.mdifferentiableAt (by simp))]
    refine ((hC _).bijective_mfderiv (by simp)).1.comp fun v w hvw => ?_
    exact ((hk ζ).bijective_mfderiv (by simp)).1 (Prod.ext_iff.1 hvw).1
  · rintro _ ⟨⟨ζ, hζ, rfl⟩, h⟩ hm
    have h1 := (BicollarRegion.apply_mem_closure_iff isBicollarBounding_torusCollar _ _).1 hm
    have h2 : 1 ≤ ‖ζ‖ := by
      by_contra h3
      have := pow_lt_one₀ (norm_nonneg ζ) (not_le.1 h3) two_ne_zero
      linarith
    exact h ⟨ζ, mem_sphere_zero_iff_norm.2 (h2.antisymm' (mem_closedBall_zero_iff.1 hζ)), rfl⟩

end Published2.Heegaard
