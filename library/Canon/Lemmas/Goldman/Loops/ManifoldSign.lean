/-
The sign of a crossing in Goldman's bracket as an intersection sign of two maps.
-/
import Canon.Goldman.LoopBracket
import Canon.Lemmas.ComplementaryLemmas.ZPath.Orientation
import Canon.Lemmas.LinearAlgebra.Orientation.ProdBasis
import Canon.Lemmas.Manifold.Intersection
import Canon.Surface.Torus

/-!
# Signs of crossings

Two closed curves on an oriented surface are maps of the circle, which has its counterclockwise
orientation, so each of their crossings has the sign of a crossing of two oriented manifolds.

## Main statements

* `Goldman.intersectionSign_eq_manifold`: it is the sign in Goldman's bracket.
-/

open Module Set Function
open scoped Manifold ContDiff Real

noncomputable section

namespace Goldman

section Linear

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}

open scoped Classical in
/-- A basis is compared with an orientation by the sign of its value. -/
theorem sign_someVector_basis (c : Basis (Fin n) ℝ V) (o : _root_.Orientation ℝ V (Fin n)) :
    (SignType.sign (Module.Ray.someVector o c) : ℤ) = if c.orientation = o then 1 else -1 := by
  rcases c.orientation_eq_or_eq_neg o with rfl | rfl
  · rw [if_pos rfl, Basis.orientation, ComplementaryLemmas.ZPath.sign_someVector, c.det_self, sign_one]
    rfl
  · rw [if_neg (Module.Ray.ne_neg_self _), Basis.orientation, neg_rayOfNeZero,
      ComplementaryLemmas.ZPath.sign_someVector, AlternatingMap.neg_apply, c.det_self, Left.sign_neg,
      sign_one]
    rfl

end Linear

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold J ∞ S]

omit [IsManifold J ∞ S] in
/-- The velocity of a closed curve is the image of the counterclockwise tangent vector. -/
theorem mfderiv_circleTangent (α : C^∞⟮𝓡 1, Circle; J, S⟯) (s : Circle) :
    (mfderiv (𝓡 1) J α s (Surface.circleTangent s) : EuclideanSpace ℝ (Fin 2)) =
      circleVelocity α s := by
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (fun u : ℝ => s * Circle.exp u) 0 :=
    (contMDiff_const.mul contMDiff_circleExp).mdifferentiableAt one_ne_zero
  have h0 : s * Circle.exp 0 = s := by simp
  have hα : MDifferentiableAt (𝓡 1) J α (s * Circle.exp 0) :=
    α.contMDiff.mdifferentiableAt (by simp)
  refine Eq.trans ?_ (congrArg (fun L => (show EuclideanSpace ℝ (Fin 2) from L (1 : ℝ)))
    (mfderiv_comp (0 : ℝ) hα hγ)).symm
  rw [h0]
  rfl

open scoped Classical in
/-- The sign of a pair of lines in a plane, as that of the pair of their positive vectors. -/
theorem ite_orientation_prod_eq {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (hV : finrank ℝ V = 1) {W : Type*} [AddCommGroup W] [Module ℝ W] (hW : finrank ℝ W = 2)
    (a b : Basis (Fin 1) ℝ V) {L : V × V →ₗ[ℝ] W} (hL : Bijective L)
    (o : _root_.Orientation ℝ W (Fin (finrank ℝ W))) :
    (if _root_.Orientation.reindex ℝ W (finCongr (LinearEquiv.ofBijective L hL).finrank_eq)
        (_root_.Orientation.map (Fin (finrank ℝ (V × V))) (LinearEquiv.ofBijective L hL)
          (_root_.Orientation.prod (a.reindex (finCongr hV.symm)).orientation
            (b.reindex (finCongr hV.symm)).orientation)) = o then 1 else -1) =
      (SignType.sign (Module.Ray.someVector o fun i =>
        ![L (a 0, 0), L (0, b 0)] (Fin.cast hW i)) : ℤ) := by
  have h2 : 1 + 1 = finrank ℝ (V × V) := by simp [hV]
  set e := LinearEquiv.ofBijective L hL
  let c := ((((a.prod b).reindex finSumFinEquiv).reindex (finCongr h2)).map e).reindex
    (finCongr e.finrank_eq)
  have hc : ⇑c = fun i => ![L (a 0, 0), L (0, b 0)] (Fin.cast hW i) := funext fun i => by
    obtain ⟨j, rfl⟩ := (finCongr (h2.trans e.finrank_eq)).surjective i
    obtain ⟨k, rfl⟩ := finSumFinEquiv.surjective j
    have : c (finCongr (h2.trans e.finrank_eq) (finSumFinEquiv k)) = L ((a.prod b) k) := by
      simp only [c, Basis.reindex_apply, Basis.map_apply]
      exact congrArg (fun k => L ((a.prod b) k)) (finSumFinEquiv.symm_apply_apply k)
    rw [this]
    rcases k with k | k <;> obtain rfl := Subsingleton.elim k 0 <;> simp <;> rfl
  rw [Orientation.prod_reindex_orientation hV hV a b h2, ← hc, sign_someVector_basis]
  congr 2
  simp only [c, Basis.orientation_reindex, Basis.orientation_map]

/-- If the two lines do not span the plane, the pair of vectors has the sign `0`. -/
theorem sign_someVector_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (hV : finrank ℝ V = 1) {W : Type*} [AddCommGroup W] [Module ℝ W] (hW : finrank ℝ W = 2)
    (a b : Basis (Fin 1) ℝ V) {L : V × V →ₗ[ℝ] W} (hL : ¬ Bijective L)
    (o : _root_.Orientation ℝ W (Fin (finrank ℝ W))) :
    (SignType.sign (Module.Ray.someVector o fun i =>
      ![L (a 0, 0), L (0, b 0)] (Fin.cast hW i)) : ℤ) = 0 := by
  have : FiniteDimensional ℝ W := .of_finrank_pos (by omega)
  rw [AlternatingMap.map_linearDependent _ _ fun hli => hL ?_, sign_zero, SignType.coe_zero]
  have hspan := hli.span_eq_top_of_card_eq_finrank' (by simp)
  have hs : Surjective L := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    dsimp only
    generalize Fin.cast hW i = j
    fin_cases j
    exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hV, hW])).2 hs, hs⟩

/-- **The sign of a crossing** in Goldman's bracket is the intersection sign of the two curves as
maps of the circle, with its counterclockwise orientation, to the oriented surface. -/
theorem intersectionSign_eq_manifold (o : Manifold.Orientation J S)
    (α β : C^∞⟮𝓡 1, Circle; J, S⟯) {s t : Circle} (h : α s = β t) :
    intersectionSign o α β s t = Manifold.intersectionSign Surface.circleOrientation
      Surface.circleOrientation o α β s t := by
  have h₁ : Manifold.sumDeriv (𝓡 1) (𝓡 1) J α β s t (Surface.circleFrame s 0, 0) =
      circleVelocity α s := by
    rw [Surface.circleFrame_apply]
    exact (congrArg₂ (fun x y : EuclideanSpace ℝ (Fin 2) => x + y) (mfderiv_circleTangent α s)
      (map_zero (mfderiv (𝓡 1) J β t))).trans (add_zero _)
  have h₂ : Manifold.sumDeriv (𝓡 1) (𝓡 1) J α β s t (0, Surface.circleFrame t 0) =
      circleVelocity β t := by
    rw [Surface.circleFrame_apply]
    exact (congrArg₂ (fun x y : EuclideanSpace ℝ (Fin 2) => x + y)
      (map_zero (mfderiv (𝓡 1) J α s)) (mfderiv_circleTangent β t)).trans (zero_add _)
  rw [intersectionSign, ← h₁, ← h₂]
  by_cases hL : Bijective (Manifold.sumDeriv (𝓡 1) (𝓡 1) J α β s t)
  · unfold Manifold.intersectionSign
    rw [dif_pos ⟨h, hL⟩]
    exact (ite_orientation_prod_eq finrank_euclideanSpace_fin finrank_euclideanSpace_fin
      (Surface.circleFrame s) (Surface.circleFrame t) hL _).symm
  · rw [Manifold.intersectionSign_of_not_bijective hL]
    exact sign_someVector_eq_zero finrank_euclideanSpace_fin finrank_euclideanSpace_fin
      (Surface.circleFrame s) (Surface.circleFrame t) hL _

end Goldman
