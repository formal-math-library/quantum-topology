/-
Intersection numbers of slices of a product and of closed curves on the torus.
-/
import Canon.Lemmas.FurtherTheory.IntersectionNumber
import Canon.Lemmas.Manifold.TubeIntersection.Cores
import Canon.Lemmas.Manifold.CircleExp
import Canon.Manifold.Orientation.Prod

/-!
# Slices of a product and curves on the torus

The two slices through a point of a product have intersection number `1` for the product
orientation, whether or not the factors have a boundary.  On the torus every curve that is
smoothly homotopic to a vertical circle and transverse to a horizontal one meets the latter with
intersection number `1`; every such curve homotopic to the horizontal circle itself has
intersection number `0` with it.

## Main results

* `FurtherTheory.intersectionNumber_slices`
* `FurtherTheory.intersectionNumber_horizontal_sq_vertical`
* `FurtherTheory.intersectionNumber_of_homotopic_vertical`
* `FurtherTheory.intersectionNumber_of_homotopic_horizontal`
-/

open scoped Manifold ContDiff Topology
open Module Set Function

noncomputable section

namespace FurtherTheory

open Manifold

section Slices

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA 1 A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B]

omit [FiniteDimensional ℝ EA] [IsManifold IA 1 A] [FiniteDimensional ℝ EB] [IsManifold IB 1 B] in
/-- The sum of the differentials of the two slices of a product is the identity. -/
theorem sumDeriv_slices (a₀ a : A) (b₀ b : B) :
    sumDeriv IA IB (IA.prod IB) (fun x : A => (x, b₀)) (fun y : B => (a₀, y)) a b =
      LinearMap.id := by
  apply LinearMap.ext
  rintro ⟨u, v⟩
  rw [sumDeriv_apply, mfderiv_prod_left, mfderiv_prod_right]
  change ((u, (0 : EB)) : EA × EB) + (0, v) = (u, v)
  simp

/-- The two slices through a point of a product are transverse, and the first followed by the
second has intersection number `1` for the product orientation. -/
theorem intersectionNumber_slices (oA : Manifold.Orientation IA A)
    (oB : Manifold.Orientation IB B) (a₀ : A) (b₀ : B) :
    Transverse IA IB (IA.prod IB) (fun x : A => (x, b₀)) (fun y : B => (a₀, y)) ∧
      intersectionNumber oA oB (oA.prod oB) (fun x : A => (x, b₀)) (fun y : B => (a₀, y)) = 1 := by
  classical
  refine ⟨fun a b _ => by rw [sumDeriv_slices]; exact Function.surjective_id, ?_⟩
  rw [intersectionNumber_eq_single oA oB (oA.prod oB) a₀ b₀
    fun a b h => ⟨congrArg Prod.fst h, (congrArg Prod.snd h).symm⟩]
  have hb : Bijective (sumDeriv IA IB (IA.prod IB) (fun x : A => (x, b₀)) (fun y : B => (a₀, y))
      a₀ b₀) := by
    rw [sumDeriv_slices]
    exact Function.bijective_id
  have he : LinearEquiv.ofBijective _ hb = LinearEquiv.refl ℝ (EA × EB) :=
    LinearEquiv.toLinearMap_injective (sumDeriv_slices a₀ a₀ b₀ b₀)
  unfold intersectionSign
  rw [dif_pos ⟨rfl, hb⟩]
  change (if _root_.Orientation.congr (LinearEquiv.ofBijective _ hb)
      (_root_.Orientation.prod
        (show _root_.Orientation ℝ EA (Fin (finrank ℝ EA)) from oA.toFun a₀)
        (show _root_.Orientation ℝ EB (Fin (finrank ℝ EB)) from oB.toFun b₀)) =
      _root_.Orientation.prod
        (show _root_.Orientation ℝ EA (Fin (finrank ℝ EA)) from oA.toFun a₀)
        (show _root_.Orientation ℝ EB (Fin (finrank ℝ EB)) from oB.toFun b₀)
        then (1 : ℤ) else -1) = 1
  rw [he, _root_.Orientation.congr_refl_apply, if_pos rfl]

end Slices

/-- The square of a unit complex number is one only for the two real ones. -/
theorem eq_one_or_eq_exp_pi {a : Circle} (h : a ^ (2 : ℤ) = 1) :
    a = 1 ∨ a = Circle.exp Real.pi := by
  have h1 : (a : ℂ) ^ 2 = 1 := by
    rw [← Circle.coe_one, ← h]
    simp [zpow_ofNat]
  rcases sq_eq_one_iff.1 h1 with h2 | h2
  · exact Or.inl (Circle.ext (by rw [h2, Circle.coe_one]))
  · exact Or.inr (Circle.ext (by rw [h2, Circle.coe_exp, Complex.exp_pi_mul_I]))

/-- The curve that runs twice round a horizontal circle meets a vertical circle in two pairs of
parameters with the same sign: its intersection number with it is `2`, and the two curves have
one common point. -/
theorem intersectionNumber_horizontal_sq_vertical (c : Circle) :
    Transverse (𝓡 1) (𝓡 1) ((𝓡 1).prod (𝓡 1)) (fun z : Circle => (z ^ (2 : ℤ), c))
        (fun w : Circle => ((1 : Circle), w)) ∧
      intersectionNumber Surface.circleOrientation Surface.circleOrientation
        Surface.torusOrientation (fun z : Circle => (z ^ (2 : ℤ), c))
        (fun w : Circle => ((1 : Circle), w)) = 2 := by
  classical
  set φ : Circle → Circle := fun z => z ^ (2 : ℤ) with hφ
  have hp : Surface.circleOrientation.Preserves Surface.circleOrientation φ :=
    Surface.preserves_circleOrientation_zpow two_pos
  have hd : MDifferentiable (𝓡 1) (𝓡 1) φ := by
    have h : ContMDiff (𝓡 1) (𝓡 1) 1 φ := by
      have h' := (contMDiff_id (I := 𝓡 1) (M := Circle) (n := 1)).mul contMDiff_id
      convert h' using 1
      funext z
      exact zpow_two z
    exact h.mdifferentiable one_ne_zero
  have hchain : ∀ a, mfderiv (𝓡 1) ((𝓡 1).prod (𝓡 1)) ((fun z : Circle => (z, c)) ∘ φ) a =
      (mfderiv (𝓡 1) ((𝓡 1).prod (𝓡 1)) (fun z : Circle => (z, c)) (φ a)).comp
        (mfderiv (𝓡 1) (𝓡 1) φ a) := fun a =>
    mfderiv_comp a (mdifferentiableAt_id.prodMk mdifferentiableAt_const) (hd a)
  have hsign : ∀ a, φ a = 1 → intersectionSign Surface.circleOrientation Surface.circleOrientation
      Surface.torusOrientation (fun z : Circle => (φ z, c)) (fun w : Circle => ((1 : Circle), w))
      a c = 1 := fun a ha => by
    rw [← Surface.intersectionSign_horizontal_vertical c 1]
    refine (intersectionSign_comp_left Surface.circleOrientation Surface.circleOrientation
      Surface.circleOrientation Surface.torusOrientation (fun z : Circle => (z, c))
      (fun w : Circle => ((1 : Circle), w)) φ a c (hp a) (hchain a)).trans ?_
    rw [ha]
  refine ⟨fun a b hab => ?_, ?_⟩
  · obtain ⟨D, hD, -⟩ := hp a
    have hs := sumDeriv_comp_left (IA := 𝓡 1) (IB := 𝓡 1) (IN := (𝓡 1).prod (𝓡 1))
      (fun z : Circle => (z, c)) (fun w : Circle => ((1 : Circle), w)) φ a b D hD (hchain a)
    refine Eq.subst (motive := fun L : _ →ₗ[ℝ] _ => Surjective L) hs.symm ?_
    exact (Surface.transverse_horizontal_vertical c 1 (φ a) b hab).comp
      (D.prodCongr (LinearEquiv.refl ℝ _)).surjective
  · have hne : (1 : Circle) ≠ Circle.exp Real.pi := fun h => by
      have := congrArg (fun z : Circle => (z : ℂ).re) h
      simp [Circle.coe_exp, Complex.exp_pi_mul_I] at this
      norm_num at this
    rw [intersectionNumber_eq_sum _ _ _ _ _ {((1 : Circle), c), (Circle.exp Real.pi, c)}
      fun p hp' => intersectionSign_of_ne fun h => hp' ?_]
    · rw [Finset.sum_pair fun h => hne (congrArg Prod.fst h), hsign 1 (one_zpow 2),
        hsign _ (by
          apply Circle.ext
          simp [hφ, zpow_ofNat, Circle.coe_exp, Complex.exp_pi_mul_I])]
      rfl
    · obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ h
      rcases eq_one_or_eq_exp_pi h1 with h3 | h3 <;> simp [Prod.ext_iff, h3, h2]

/-- The map `v ↦ c * exp (i v)` from the line to the circle is a local diffeomorphism. -/
theorem isLocalDiffeomorph_shifted_exp (c : Circle) :
    IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (𝓡 1) ∞
      fun v : EuclideanSpace ℝ (Fin 1) => c * Circle.exp (v 0) := by
  let e : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
  let Φ : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle :=
    { toEquiv := Equiv.mulLeft c
      contMDiff_toFun := contMDiff_mul_left
      contMDiff_invFun := contMDiff_mul_left }
  intro v
  exact IsLocalDiffeomorphAt.comp (𝓡 1) Circle
    (IsLocalDiffeomorphAt.comp (𝓡 1) Circle (e.toDiffeomorph.isLocalDiffeomorph v)
      (isLocalDiffeomorph_circleExp (e v)))
    (Φ.isLocalDiffeomorph _)

/-- The band round a horizontal circle of the torus. -/
theorem isLocalDiffeomorph_horizontalBand (c : Circle) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))) ((𝓡 1).prod (𝓡 1)) ∞
      fun p : Circle × EuclideanSpace ℝ (Fin 1) => (p.1, c * Circle.exp (p.2 0)) :=
  IsLocalDiffeomorph.prodMap (Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph
    (isLocalDiffeomorph_shifted_exp c)

/-- The band round a vertical circle of the torus. -/
theorem isLocalDiffeomorph_verticalBand (d : Circle) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))) ((𝓡 1).prod (𝓡 1)) ∞
      fun p : Circle × EuclideanSpace ℝ (Fin 1) => (d * Circle.exp (p.2 0), p.1) := fun p =>
  IsLocalDiffeomorphAt.comp _ _
    ((Diffeomorph.prodComm (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) Circle
      (EuclideanSpace ℝ (Fin 1)) ∞).isLocalDiffeomorph p)
    (IsLocalDiffeomorph.prodMap (isLocalDiffeomorph_shifted_exp d)
      (Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph _)

instance : Nontrivial (EuclideanSpace ℝ (Fin 1)) :=
  Module.nontrivial_of_finrank_eq_succ (n := 0) finrank_euclideanSpace_fin

/-- A closed curve on the torus that is smoothly homotopic to a vertical circle and transverse to
a horizontal one has intersection number `1` with the horizontal one. -/
theorem intersectionNumber_of_homotopic_vertical (c d : Circle)
    {H : ℝ × Circle → Circle × Circle}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ H) (h₀ : ∀ w, H (0, w) = (d, w))
    (htr : Transverse (𝓡 1) (𝓡 1) ((𝓡 1).prod (𝓡 1)) (fun z : Circle => (z, c))
      fun w => H (1, w)) :
    intersectionNumber Surface.circleOrientation Surface.circleOrientation
      Surface.torusOrientation (fun z : Circle => (z, c)) (fun w => H (1, w)) = 1 := by
  have hHf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞
      fun p : ℝ × Circle => (p.2, c) := contMDiff_snd.prodMk contMDiff_const
  have h := intersectionNumber_eq_of_homotopic_cores_of_compactSpace
    (oA := Surface.circleOrientation) (oB := Surface.circleOrientation)
    (oN := Surface.torusOrientation) (isLocalDiffeomorph_horizontalBand c)
    (isLocalDiffeomorph_verticalBand d) hHf hH (fun a => by simp) (fun b => by simp [h₀])
    (by simpa only [h₀] using Surface.transverse_horizontal_vertical c d) htr
  rw [← h]
  simp only [h₀]
  exact Surface.intersectionNumber_horizontal_vertical c d

/-- A closed curve on the torus that is smoothly homotopic to a horizontal circle and transverse
to that circle has intersection number `0` with it. -/
theorem intersectionNumber_of_homotopic_horizontal (c : Circle)
    {H : ℝ × Circle → Circle × Circle}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ H) (h₀ : ∀ z, H (0, z) = (z, c))
    (htr : Transverse (𝓡 1) (𝓡 1) ((𝓡 1).prod (𝓡 1)) (fun z : Circle => (z, c))
      fun z => H (1, z)) :
    intersectionNumber Surface.circleOrientation Surface.circleOrientation
      Surface.torusOrientation (fun z : Circle => (z, c)) (fun z => H (1, z)) = 0 := by
  -- the homotopy is started from a parallel circle
  set H' : ℝ × Circle → Circle × Circle :=
    fun p => ((H p).1, (H p).2 * Circle.exp ((1 - p.1) * Real.pi)) with hH'
  have hexp : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞
      fun p : ℝ × Circle => Circle.exp ((1 - p.1) * Real.pi) :=
    contMDiff_circleExp.comp
      (((contDiff_const.sub contDiff_id).mul contDiff_const).contMDiff.comp contMDiff_fst)
  have hH'' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ H' :=
    (contMDiff_fst.comp hH).prodMk ((contMDiff_snd.comp hH).mul hexp)
  have hne : c ≠ c * Circle.exp Real.pi := fun h => by
    have h1 : Circle.exp Real.pi = 1 := left_eq_mul.1 h
    have := congrArg (fun z : Circle => (z : ℂ).re) h1
    simp [Circle.coe_exp, Complex.exp_pi_mul_I] at this
    norm_num at this
  have hH'1 : (fun z => H' (1, z)) = fun z => H (1, z) := funext fun z => by simp [hH']
  have hH'0 : (fun z => H' (0, z)) = fun z : Circle => (z, c * Circle.exp Real.pi) :=
    funext fun z => by simp [hH', h₀]
  have hHf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞
      fun p : ℝ × Circle => (p.2, c) := contMDiff_snd.prodMk contMDiff_const
  have h := intersectionNumber_eq_of_homotopic_cores_of_compactSpace
    (oA := Surface.circleOrientation) (oB := Surface.circleOrientation)
    (oN := Surface.torusOrientation) (isLocalDiffeomorph_horizontalBand c)
    (isLocalDiffeomorph_horizontalBand (c * Circle.exp Real.pi)) hHf hH'' (fun a => by simp)
    (fun b => by simp [hH', h₀])
    (by rw [hH'0]; exact fun a b hab => (Surface.horizontal_ne_horizontal hne a b hab).elim)
    (by rw [hH'1]; exact htr)
  rw [hH'1, hH'0] at h
  rw [← h]
  exact intersectionNumber_eq_zero_of_forall_ne _ _ _ (Surface.horizontal_ne_horizontal hne)

end FurtherTheory
