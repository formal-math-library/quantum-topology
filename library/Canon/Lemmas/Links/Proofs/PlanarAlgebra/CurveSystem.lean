import Canon.CyclicExpansion.Proofs.Existence.ColourRule
import Canon.Skein.Planar.Tangle
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Systems of disjoint curves in the plane and the points they cover

The library has two kinds of finite systems of disjoint smooth curves. `PlanarAlgebra.CurveSystem`
is a system of arcs and closed curves in the complex plane, and `Canon.CurveSystem X` is a system of
closed curves on a surface `X`. The two have systems of closed curves in the plane in common: a
system of the first kind without arcs is a system of the second kind on the Euclidean plane. The set
of points that are covered by the curves is the same in both descriptions.

## Main definitions

* `Published.Links.CurveSystem.planeEquiv`: the systems of closed curves in the plane, described in
  two ways.

## Main results

* `Published.Links.CurveSystem.support_planeEquiv`: corresponding systems cover the same points.
-/

open Set
open scoped ContDiff Manifold

noncomputable section

namespace Published.Links.CurveSystem

/-- The complex plane as the Euclidean plane. -/
def toPlane : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr

/-- A map of period `1` that is injective on `[0, 1)` takes a value twice only at parameters that
differ by an integer. -/
theorem exists_int_of_periodic {γ : ℝ → ℂ} (hp : Function.Periodic γ 1) (hi : InjOn γ (Ico 0 1))
    {s t : ℝ} (h : γ s = γ t) : ∃ n : ℤ, t = s + n := by
  have hf : ∀ x : ℝ, γ (Int.fract x) = γ x := fun x => by
    simpa using hp.sub_zsmul_eq ⌊x⌋ (x := x)
  have hm : ∀ x : ℝ, Int.fract x ∈ Ico (0 : ℝ) 1 := fun x =>
    ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  have h' := hi (hm s) (hm t) ((hf s).trans (h.trans (hf t).symm))
  refine ⟨⌊t⌋ - ⌊s⌋, ?_⟩
  push_cast
  linarith [Int.floor_add_fract s, Int.floor_add_fract t]

/-- A linear isometry carries the velocity of a curve to the velocity of its image. -/
theorem deriv_isometry {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E ≃ₗᵢ[ℝ] F) (γ : ℝ → E) (t : ℝ) :
    deriv (fun s => L (γ s)) t = L (deriv γ t) :=
  DFunLike.congr_fun (L.comp_fderiv (f := γ) (x := t)) (1 : ℝ)

/-- The velocity of a curve in the Euclidean plane is its derivative. -/
theorem mfderiv_eq_deriv (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t (1 : ℝ) = deriv γ t := by
  rw [mfderiv_eq_fderiv]
  rfl

/-- A closed curve of a system in the complex plane as a simple closed curve in the Euclidean
plane. -/
def loop (C : PlanarAlgebra.CurveSystem) (c : Fin C.l) :
    Canon.SimpleClosedCurve (𝓡 2) (EuclideanSpace ℝ (Fin 2)) where
  toFun t := toPlane (C.curve (.inr c) t)
  contMDiff_toFun := (toPlane.contDiff.comp (C.smooth (.inr c))).contMDiff
  periodic t := congrArg toPlane (C.periodic c t)
  injective_mod _ _ h := exists_int_of_periodic (C.periodic c) (C.injOn_loop c) (toPlane.injective h)
  immersion t := by
    rw [mfderiv_eq_deriv, deriv_isometry]
    exact (map_ne_zero_iff toPlane toPlane.injective).2 (C.regular (.inr c) t)

/-- The points of `loop`. -/
theorem range_loop (C : PlanarAlgebra.CurveSystem) (c : Fin C.l) :
    (loop C c).range = toPlane '' (C.curve (.inr c) '' Icc 0 1) := by
  have h := (C.periodic c).image_Icc one_pos 0
  rw [zero_add] at h
  rw [h, ← range_comp]
  rfl

/-- The closed curves of a system in the complex plane, as a system in the Euclidean plane. -/
def loops (C : PlanarAlgebra.CurveSystem) : Canon.CurveSystem (EuclideanSpace ℝ (Fin 2)) where
  numCurves := C.l
  curve := loop C
  disjoint i j h := by
    change Disjoint (loop C i).range (loop C j).range
    rw [range_loop, range_loop, disjoint_image_iff toPlane.injective]
    exact C.disjoint (Sum.inr_injective.ne h)

/-- A system of closed curves in the Euclidean plane, as a system without arcs in the complex
plane. -/
def ofLoops (M : Canon.CurveSystem (EuclideanSpace ℝ (Fin 2))) : PlanarAlgebra.CurveSystem where
  m := 0
  l := M.numCurves
  curve := Sum.elim Fin.elim0 fun c t => toPlane.symm (M.curve c t)
  smooth := by
    rintro (a | c)
    · exact a.elim0
    · exact toPlane.symm.contDiff.comp (M.curve c).contMDiff_toFun.contDiff
  regular := by
    rintro (a | c) t
    · exact a.elim0
    · refine (deriv_isometry toPlane.symm (M.curve c) t).trans_ne ?_
      rw [map_ne_zero_iff toPlane.symm toPlane.symm.injective, ← mfderiv_eq_deriv]
      exact (M.curve c).immersion t
  injOn_arc a := a.elim0
  periodic c t := congrArg toPlane.symm ((M.curve c).periodic t)
  injOn_loop c s hs t ht h := by
    obtain ⟨n, rfl⟩ := (M.curve c).injective_mod s t (toPlane.symm.injective h)
    have h1 : n < 1 := by exact_mod_cast (by linarith [hs.1, ht.2] : (n : ℝ) < 1)
    have h2 : -1 < n := by exact_mod_cast (by linarith [hs.2, ht.1] : (-1 : ℝ) < n)
    obtain rfl : n = 0 := by omega
    exact (by rw [Int.cast_zero, add_zero] : s = s + ((0 : ℤ) : ℝ))
  disjoint := by
    rintro (a | c) (b | d) h
    · exact a.elim0
    · exact a.elim0
    · exact b.elim0
    · have h' := M.disjoint (fun hcd => h (congrArg Sum.inr hcd) : c ≠ d)
      refine Disjoint.mono ?_ ?_ ((disjoint_image_iff toPlane.symm.injective).2 h')
      · rintro _ ⟨t, -, rfl⟩
        exact ⟨_, ⟨t, rfl⟩, rfl⟩
      · rintro _ ⟨t, -, rfl⟩
        exact ⟨_, ⟨t, rfl⟩, rfl⟩

/-- A system without arcs in the complex plane comes back from the Euclidean plane. -/
theorem ofLoops_loops (C : PlanarAlgebra.CurveSystem) (h : C.m = 0) : ofLoops (loops C) = C := by
  have key : ∀ D : PlanarAlgebra.CurveSystem, D.m = C.m → D.l = C.l → D.curve ≍ C.curve → D = C := by
    intro D hm hl hc
    cases C
    cases D
    cases hm
    cases hl
    cases hc
    rfl
  refine key _ h.symm rfl ?_
  obtain ⟨m, l, curve, _, _, _, _, _, _⟩ := C
  obtain rfl : m = 0 := h
  refine heq_of_eq (funext fun s => ?_)
  rcases s with a | c
  · exact a.elim0
  · exact funext fun t => toPlane.symm_apply_apply _

/-- A system of closed curves in the Euclidean plane comes back from the complex plane. -/
theorem loops_ofLoops (M : Canon.CurveSystem (EuclideanSpace ℝ (Fin 2))) :
    loops (ofLoops M) = M := by
  have key : ∀ γ δ : Canon.SimpleClosedCurve (𝓡 2) (EuclideanSpace ℝ (Fin 2)),
      γ.toFun = δ.toFun → γ = δ := by
    intro γ δ h
    cases γ
    cases δ
    cases h
    rfl
  have h : loop (ofLoops M) = M.curve :=
    funext fun c => key _ _ (funext fun t => toPlane.apply_symm_apply _)
  have key' : ∀ N : Canon.CurveSystem (EuclideanSpace ℝ (Fin 2)), N.numCurves = M.numCurves →
      N.curve ≍ M.curve → N = M := by
    intro N hn hc
    cases M
    cases N
    cases hn
    cases hc
    rfl
  exact key' _ rfl (heq_of_eq h)

/-- The systems `PlanarAlgebra.CurveSystem` without arcs are the systems `Canon.CurveSystem` on the
Euclidean plane: the two descriptions of finite systems of disjoint simple closed curves in the
plane correspond, curve by curve and parameter by parameter. -/
def planeEquiv : {C : PlanarAlgebra.CurveSystem // C.m = 0} ≃
    Canon.CurveSystem (EuclideanSpace ℝ (Fin 2)) where
  toFun C := loops C.1
  invFun M := ⟨ofLoops M, rfl⟩
  left_inv C := Subtype.ext (ofLoops_loops C.1 C.2)
  right_inv := loops_ofLoops

/-- The points of the curves `PlanarAlgebra.CurveSystem.support` are the points of the curves
`Canon.CurveSystem.support`: for every system of disjoint simple closed curves in the plane, the
isometry of the complex plane with the Euclidean plane carries one set to the other. -/
theorem support_planeEquiv (C : {C : PlanarAlgebra.CurveSystem // C.m = 0}) :
    (planeEquiv C).support = toPlane '' C.1.support := by
  obtain ⟨C, hC⟩ := C
  have : IsEmpty (Fin C.m) := by rw [hC]; infer_instance
  rw [PlanarAlgebra.CurveSystem.support, iUnion_sum, iUnion_of_empty, empty_union, image_iUnion]
  exact iUnion_congr fun c => range_loop C c

end Published.Links.CurveSystem
