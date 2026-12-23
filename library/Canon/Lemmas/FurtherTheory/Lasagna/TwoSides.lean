/-
Fillings of a manifold in two parts.
-/
import Canon.Lasagna.SkeinModule
import Canon.Lemmas.Lasagna.ConstantTheory
import Canon.Lemmas.Lasagna.EmptyFilling
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# Fillings of a manifold in two parts

The constant lasagna algebra with labels in `R × R` sees in which of two parts of a manifold a ball
lies: taking the first coordinate of the labels in one part and the second coordinate in the other
gives a linear functional on the skein lasagna module, because isotopies do not leave a part.

## Main definitions and results

* `FurtherTheory.pairTheory R`: the lasagna algebra over `R` whose labels are pairs.
* `FurtherTheory.exists_linearMap_sideValue`: the functional.
* `FurtherTheory.exists_isCarriedTo_mk_ne`: in two copies of `ℝ⁴` a labelled ball and its image in
  the other copy can have different classes.
-/

open scoped Manifold ContDiff DirectSum
open Metric Lasagna ConstantTheory

noncomputable section

namespace FurtherTheory

attribute [local instance] sumOrder optionOrder

variable (R : Type) [CommRing R]

/-- The constant lasagna algebra over `R` with labels in `R × R`. -/
def pairTheory : Theory.{0} R 1 where
  space _ p := ModuleCat.of R (Line (R × R) p)
  transport _ _ _ _ _ _ := LinearEquiv.refl R _
  transport_refl' _ _ _ _ _ := rfl
  transport_trans' _ _ _ _ _ _ _ _ _ _ _ _ _ := rfl
  evaluate D d := (show MultilinearMap (R × R) (fun i => Line (R × R) (d i))
    (Line (R × R) (D.surface.degree 1 d)) from (constantTheory (R × R)).evaluate D d).restrictScalars R
  evaluate_isotopic' := (constantTheory (R × R)).evaluate_isotopic'
  evaluate_natural' := (constantTheory (R × R)).evaluate_natural'
  evaluate_radial' := (constantTheory (R × R)).evaluate_radial'
  evaluate_comp' := (constantTheory (R × R)).evaluate_comp'

variable {R} in
/-- The coefficient is linear over the smaller ring. -/
theorem coefficient_smul_add_smul (p : ℤ × ℤ) (a b : R) (x y : Line (R × R) p) :
    coefficient (R × R) p (a • x + b • y) =
      a • coefficient (R × R) p x + b • coefficient (R × R) p y := by
  simp [coefficient, Finset.sum_add_distrib, Finset.smul_sum]

/-- The first coordinate or the second. -/
def sideCoordinate (b : Bool) : R × R →ₐ[R] R := cond b (AlgHom.fst R R R) (AlgHom.snd R R R)

variable {R} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {o : Manifold.Orientation I W} {bd : OrientedFramedLink I W}

omit [T2Space W] in
/-- A ball lies in one part. -/
theorem apply_ball_eq {s : W → Bool} (hs : Continuous s) (φ : Ball o)
    {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ closedBall 0 1) : s (φ.toFun p) = s (φ.toFun 0) := by
  obtain ⟨U, -, hU, hφ, -⟩ := φ.exists_open'
  exact (convex_closedBall 0 1).isPreconnected.constant
    (hs.comp_continuousOn (hφ.continuousOn.mono hU)) hp (mem_closedBall_self zero_le_one)

/-- The product of the labels, in the coordinate of the part in which their ball lies. -/
def sideValue (s : W → Bool) (F : LabelledFilling (pairTheory R) o bd) : R :=
  ∏ i, sideCoordinate R (s ((F.filling.ball i).toFun 0))
    (coefficient (R × R) (F.labelDegree i) (F.label i))

theorem sideValue_ofFilling (s : W → Bool) {ι : Type} [Fintype ι] [LinearOrder ι]
    {L : ι → SphereLink} (F : Filling o bd L) (d : ι → ℤ × ℤ) (v : ∀ i, Line (R × R) (d i)) :
    sideValue s (LabelledFilling.ofFilling (A := pairTheory R) F d v) =
      ∏ i, sideCoordinate R (s ((F.ball i).toFun 0)) (coefficient (R × R) (d i) (v i)) :=
  (monoEquivOfFin ι rfl).toEquiv.prod_comp fun i =>
    sideCoordinate R (s ((F.ball i).toFun 0)) (coefficient (R × R) (d i) (v i))

/-- The product of the labels, in the coordinates of the parts of their balls, is a linear
functional on the skein lasagna module. -/
theorem exists_linearMap_sideValue {s : W → Bool} (hs : Continuous s) :
    ∃ ε : SkeinModule (pairTheory R) o bd →ₗ[R] R,
      ∀ F, ε (SkeinModule.mk F) = sideValue s F := by
  classical
  let φ := Finsupp.linearCombination R (sideValue (R := R) (o := o) (bd := bd) s)
  refine ⟨Submodule.liftQ _ φ (Submodule.span_le.2 ?_), fun F => ?_⟩
  swap
  · exact (Submodule.liftQ_apply _ φ _).trans (by simp [φ])
  rintro r ((⟨n, L, F, d, v, i, a, b, x, y, rfl⟩ | ⟨F, F', ψ, e, g, hψ, h0, -, hG, h, rfl⟩) |
    ⟨n₁, n₂, L₁, L₂, K, D, F₂, F, d₁, d₂, v₁, v₂, hD, rfl⟩)
  · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_add, φ,
      Finsupp.linearCombination_single, sideValue, smul_eq_mul]
    have key : ∀ z, ∏ j, sideCoordinate R (s ((F.ball j).toFun 0))
        (coefficient (R × R) (d j) (Function.update v i z j)) =
        sideCoordinate R (s ((F.ball i).toFun 0)) (coefficient (R × R) (d i) z) *
          ∏ j ∈ Finset.univ.erase i, sideCoordinate R (s ((F.ball j).toFun 0))
            (coefficient (R × R) (d j) (v j)) := fun z => by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
      exact congrArg _ (Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
    rw [key, key, key]
    erw [coefficient_smul_add_smul]
    simp only [map_add, map_smul, smul_eq_mul]
    ring
  · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_zsmul, φ,
      Finsupp.linearCombination_single, one_smul, sideValue, sub_eq_zero]
    have hc : ∀ i, coefficient (R × R) (F'.labelDegree (e i)) (F'.label (e i)) =
        coefficient (R × R) (F.labelDegree i) (F.label i) := fun i => by
      have := congrArg (totalCoefficient (R × R)) (h i)
      erw [totalCoefficient_of, totalCoefficient_of] at this
      exact this
    have hs' : ∀ i, s ((F'.filling.ball (e i)).toFun 0) = s ((F.filling.ball i).toFun 0) :=
      fun i => by
      obtain ⟨p, hp, hpx⟩ : ψ 1 ((F.filling.ball i).toFun 0) ∈ (F'.filling.ball (e i)).image :=
        (hG.2.2.2.1 i).le (Set.mem_image_of_mem _ (Set.mem_image_of_mem _
          (mem_closedBall_self zero_le_one)))
      rw [← apply_ball_eq hs _ hp, hpx]
      have hu : Continuous fun u : ℝ => s (ψ u ((F.filling.ball i).toFun 0)) :=
        hs.comp (hψ.continuous.comp (Continuous.prodMk_left _))
      exact (PreconnectedSpace.constant inferInstance hu (x := 1) (y := 0)).trans
        (congrArg s (h0 _))
    by_cases hd : ∀ i, F.labelDegree i = 0
    swap
    · obtain ⟨i, hi⟩ := not_forall.1 hd
      have h0 := coefficient_of_ne (R × R) hi (F.label i)
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h0, map_zero])]
      refine (smul_eq_zero_of_right _ ?_).symm
      exact Finset.prod_eq_zero (i := e i) (Finset.mem_univ _) (by rw [hc, h0, map_zero])
    rw [koszulSign_eq_one fun i j _ _ => by simp [hd i], Units.val_one, one_smul, ← e.prod_comp]
    exact Finset.prod_congr rfl fun i _ => by rw [hc, hs']
  · simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, φ,
      Finsupp.linearCombination_single, one_smul, sub_eq_zero]
    refine (sideValue_ofFilling s F _ _).trans (Eq.trans ?_ (sideValue_ofFilling s F₂ _ _).symm)
    rw [Fintype.prod_sum_type, Fintype.prod_option]
    simp only [Option.elim_none, Option.elim_some, Sum.elim_inl, Sum.elim_inr]
    refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun j _ => by
      rw [hD.2.1 j 0 (mem_closedBall_self zero_le_one)]; rfl)
    refine Eq.trans ?_ (congrArg (sideCoordinate R (s ((F₂.ball none).toFun 0)))
      (coefficient_scalar_prod (degree_one D.surface d₁) v₁).symm)
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hD.1 j 0 (mem_closedBall_self zero_le_one), apply_ball_eq hs (F₂.ball none)
      (ball_subset_closedBall (D.image_subset' j (Set.mem_image_of_mem _
        (mem_closedBall_self zero_le_one))))]
    rfl

/-- The standard ball in the first copy of `ℝ⁴`, or in the second. -/
def ballIn (b : Bool) :
    Ball ((Manifold.Orientation.euclidean 4).sum (Manifold.Orientation.euclidean 4)) where
  toFun := cond b Sum.inl Sum.inr
  exists_open' := by
    refine ⟨Set.univ, isOpen_univ, Set.subset_univ _, ?_⟩
    cases b
    · exact ⟨ContMDiff.inr.contMDiffOn, Sum.inr_injective.injOn,
        fun p _ => Manifold.Orientation.preserves_inr _ _ p,
        fun _ _ => BoundarylessManifold.isInteriorPoint⟩
    · exact ⟨ContMDiff.inl.contMDiffOn, Sum.inl_injective.injOn,
        fun p _ => Manifold.Orientation.preserves_inl _ _ p,
        fun _ _ => BoundarylessManifold.isInteriorPoint⟩

/-- **Isotopies, not diffeomorphisms.**  Exchanging two copies of `ℝ⁴` carries a labelled ball to
one that has another class, over a suitable lasagna algebra. -/
theorem exists_isCarriedTo_mk_ne :
    ∃ (A : Theory.{0} ℚ 1)
      (bd : OrientedFramedLink (𝓡 4) (EuclideanSpace ℝ (Fin 4) ⊕ EuclideanSpace ℝ (Fin 4)))
      (L : Fin 1 → SphereLink)
      (F F' : Filling ((Manifold.Orientation.euclidean 4).sum (Manifold.Orientation.euclidean 4)) bd L)
      (f : (EuclideanSpace ℝ (Fin 4) ⊕ EuclideanSpace ℝ (Fin 4)) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯
        (EuclideanSpace ℝ (Fin 4) ⊕ EuclideanSpace ℝ (Fin 4)))
      (d : Fin 1 → ℤ × ℤ) (v : ∀ i, A.space (L i) (d i)),
      IsCarriedTo f (Equiv.refl _) (fun _ => Diffeomorph.refl _ _ ∞) F.ball L F.surface
          F'.ball L F'.surface ∧
        (SkeinModule.mk ⟨1, L, F, d, v⟩ : SkeinModule A _ bd) ≠ SkeinModule.mk ⟨1, L, F', d, v⟩ := by
  refine ⟨pairTheory ℚ, _, fun _ => SphereLink.empty,
    Filling.balls (fun _ => ballIn true) fun i j h => absurd (Subsingleton.elim i j) h,
    Filling.balls (fun _ => ballIn false) fun i j h => absurd (Subsingleton.elim i j) h,
    Diffeomorph.sumComm (𝓡 4) _ ∞ _, fun _ => 0, fun _ => scalar (ℚ × ℚ) 0 (1, 0), ?_, fun h => ?_⟩
  · refine ⟨by simp [Filling.balls, Surface.empty], by simp [Filling.balls, Surface.empty],
      by simp [Filling.balls, Surface.empty], fun i => ?_, fun i p => rfl,
      fun i => Manifold.Orientation.Preserves.id _, fun i =>
        ⟨by simp [tangentMap_id], by simp [tangentMap_id]⟩⟩
    exact Set.image_image _ _ _
  obtain ⟨ε, hε⟩ := exists_linearMap_sideValue (R := ℚ)
    (o := (Manifold.Orientation.euclidean 4).sum (Manifold.Orientation.euclidean 4))
    (bd := OrientedFramedLink.empty _ _) (s := Sum.isLeft)
    (continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩)
  have h' := (hε _).symm.trans ((congrArg ε h).trans (hε _))
  have hc : coefficient (ℚ × ℚ) 0 (scalar (ℚ × ℚ) 0 (1, 0)) = (1, 0) := coefficient_scalar _ _
  simp [sideValue, Filling.balls, ballIn, sideCoordinate, show (coefficient (ℚ × ℚ) 0) _ = _ from hc]
    at h'

end FurtherTheory

end
