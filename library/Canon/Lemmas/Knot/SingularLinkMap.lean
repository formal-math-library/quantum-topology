/-
Images of singular links, of their unfoldings and of their complete resolutions under immersions.
-/
import Canon.Knot.FiniteType
import Canon.Knot.Sphere
import Canon.Lemmas.Knot.SingularLink
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Vassiliev.SingularValue

/-!
# Images of singular links under immersions

A smooth injective immersion of manifolds carries singular links, the families that unfold them
and their complete resolutions to singular links, unfoldings and complete resolutions.  Hence a
Vassiliev invariant of links of the target restricts to a Vassiliev invariant of links of the
source, of the same order; for instance from the 3-sphere to `ℝ³`.

## Main definitions

* `Knot.MarkedSingularLink.map`: the image of a singular link under a smooth injective immersion.

## Main results

* `Knot.MarkedSingularLink.IsUnfolding.map`, `Knot.MarkedSingularLink.IsUnsignedResolution.map`:
  images of unfoldings
  and of complete resolutions.
* `Knot.Link.IsVassilievOfOrderLE.comp_map`: restriction of Vassiliev invariants along a smooth
  injective immersion.
* `Knot.Link.IsVassilievOfOrderLE.comp_toSphere`: a Vassiliev invariant of links of the 3-sphere
  restricts to one of links of `ℝ³`.
-/

open scoped Manifold ContDiff

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {n k : ℕ}

/-- The velocity of the image of a curve under a differentiable map is the image of its velocity
under the differential of the map. -/
theorem velocity_comp_left {f : M → M'} {γ : ℝ → M} {t : ℝ} {x : M} (hx : γ t = x)
    (hf : MDifferentiableAt I I' f x) (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) :
    velocity I' (fun s => f (γ s)) t = mfderiv I I' f x (velocity I γ t : E) := by
  subst hx
  have h : mfderiv 𝓘(ℝ, ℝ) I' (f ∘ γ) t =
      (mfderiv I I' f (γ t)).comp (mfderiv 𝓘(ℝ, ℝ) I γ t) := mfderiv_comp t hf hγ
  show mfderiv 𝓘(ℝ, ℝ) I' (f ∘ γ) t (1 : ℝ) = _
  rw [h]
  rfl

/-- The image of an immersed curve under a smooth map with injective differentials is an
immersed curve. -/
theorem mfderiv_comp_left_ne_zero {f : M → M'} (hf : ContMDiff I I' ∞ f)
    (hd : ∀ x, Function.Injective (mfderiv I I' f x)) {γ : ℝ → M} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) (h0 : mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0) :
    mfderiv 𝓘(ℝ, ℝ) I' (fun s => f (γ s)) t ≠ 0 := by
  intro h1
  have h2 : velocity I' (fun s => f (γ s)) t = 0 := (velocity_eq_zero_iff _ t).2 h1
  rw [velocity_comp_left rfl (hf.mdifferentiable (by simp) _) hγ] at h2
  exact h0 ((velocity_eq_zero_iff γ t).1
    (hd (γ t) (h2.trans (map_zero (mfderiv I I' f (γ t))).symm)))

/-- The images of linearly independent tangent vectors at `x` under an injective differential
are linearly independent. -/
theorem linearIndependent_map_mfderiv {f : M → M'} {x : M}
    (hd : Function.Injective (mfderiv I I' f x)) {ι : Type*} {a : ι → E} {b : ι → E'}
    (h : LinearIndependent ℝ a) (hb : ∀ l, b l = mfderiv I I' f x (a l : E)) :
    LinearIndependent ℝ b := by
  have h1 : LinearIndependent ℝ fun l => mfderiv I I' f x (a l : E) :=
    h.map' (mfderiv I I' f x).toLinearMap (LinearMap.ker_eq_bot.2 hd)
  have h2 : b = fun l => mfderiv I I' f x (a l : E) := funext hb
  rw [h2]
  exact h1

namespace MarkedSingularLink

variable [IsManifold I' ∞ M'] [T2Space M'] [BoundarylessManifold I' M']

/-- The image of a singular link under a smooth injective immersion `f : M → M'` into a Hausdorff
smooth manifold: each component is followed by `f`, and the preimages of the double points are
kept. -/
def map (K : MarkedSingularLink I M n k) (f : M → M') (hf : ContMDiff I I' ∞ f)
    (hinj : Function.Injective f) (hd : ∀ x, Function.Injective (mfderiv I I' f x)) :
    MarkedSingularLink I' M' n k :=
  MarkedSingularLink.mk
    (toFun := fun i t => f (K i t))
    (branch := K.branch)
    (contMDiff := fun i => hf.comp (K.contMDiff i))
    (mfderiv_ne_zero := fun i t => mfderiv_comp_left_ne_zero hf hd
      ((K.contMDiff i).mdifferentiable (by simp) t) (K.mfderiv_ne_zero i t))
    (isInteriorPoint := fun _ _ => BoundarylessManifold.isInteriorPoint)
    (eq_iff := fun p q => hinj.eq_iff.trans (K.eq_iff p q))
    (branch_injective := K.branch_injective)
    (transversal := fun j => linearIndependent_map_mfderiv
      (hd (K (K.branch j true).1 (K.branch j true).2)) (K.transversal j) fun l => by
        fin_cases l
        · exact velocity_comp_left rfl (hf.mdifferentiable (by simp) _)
            ((K.contMDiff _).mdifferentiable (by simp) _)
        · exact velocity_comp_left (K.apply_branch j).symm (hf.mdifferentiable (by simp) _)
            ((K.contMDiff _).mdifferentiable (by simp) _))

@[simp] theorem map_apply (K : MarkedSingularLink I M n k) (f : M → M') (hf : ContMDiff I I' ∞ f)
    (hinj : Function.Injective f) (hd : ∀ x, Function.Injective (mfderiv I I' f x)) (i : Fin n)
    (t : ℝ) : K.map f hf hinj hd i t = f (K i t) := rfl

/-- The image under a smooth injective immersion `f` of a family of curves unfolding the singular
link `K` unfolds the image of `K`. -/
theorem IsUnfolding.map {K : MarkedSingularLink I M n k} {F : (Fin k → ℝ) → Fin n → ℝ → M}
    (hF : K.IsUnfolding F) (f : M → M') (hf : ContMDiff I I' ∞ f) (hinj : Function.Injective f)
    (hd : ∀ x, Function.Injective (mfderiv I I' f x)) :
    (K.map f hf hinj hd).IsUnfolding fun u i t => f (F u i t) := by
  have hfd : ∀ x, MDifferentiableAt I I' f x := fun x => hf.mdifferentiable (by simp) x
  refine ⟨fun i => hf.comp (hF.contMDiff_uncurry i), fun i t => congrArg f (hF.apply_zero i t),
    fun u i t => mfderiv_comp_left_ne_zero hf hd ((hF.contMDiff u i).mdifferentiable (by simp) t)
      (hF.mfderiv_ne_zero u i t),
    fun u p q => hinj.eq_iff.trans (hF.eq_iff u p q), fun u j hu => ?_⟩
  have hFs : ∀ (i : Fin n) (t : ℝ),
      ContMDiff 𝓘(ℝ, ℝ) I ∞ fun s : ℝ => F (Function.update u j s) i t := fun i t =>
    (hF.contMDiff_uncurry i).comp
      ((Vassiliev.contDiff_update u j).contMDiff.prodMk contMDiff_const)
  have hu0 : Function.update u j 0 = u := by rw [← hu, Function.update_eq_self]
  have hx : F u (K.branch j false).1 (K.branch j false).2 =
      F u (K.branch j true).1 (K.branch j true).2 :=
    (hF.eq_iff u _ _).2 (Or.inr ⟨j, false, hu, SameParam.refl _, SameParam.refl _⟩)
  have hx1 : F (Function.update u j 0) (K.branch j true).1 (K.branch j true).2 =
      F u (K.branch j true).1 (K.branch j true).2 := by rw [hu0]
  have hx2 : F (Function.update u j 0) (K.branch j false).1 (K.branch j false).2 =
      F u (K.branch j true).1 (K.branch j true).2 := by rw [hu0, hx]
  refine linearIndependent_map_mfderiv (hd (F u (K.branch j true).1 (K.branch j true).2))
    (hF.linearIndependent u j hu) fun l => ?_
  fin_cases l
  · exact velocity_comp_left rfl (hfd _) ((hF.contMDiff u _).mdifferentiable (by simp) _)
  · exact velocity_comp_left hx (hfd _) ((hF.contMDiff u _).mdifferentiable (by simp) _)
  · have e1 := velocity_comp_left (f := f) (I' := I')
      (γ := fun s => F (Function.update u j s) (K.branch j true).1 (K.branch j true).2) (t := 0)
      hx1 (hfd _) ((hFs _ _).mdifferentiable (by simp) _)
    have e2 := velocity_comp_left (f := f) (I' := I')
      (γ := fun s => F (Function.update u j s) (K.branch j false).1 (K.branch j false).2) (t := 0)
      hx2 (hfd _) ((hFs _ _).mdifferentiable (by simp) _)
    show velocity I' (fun s => f (F (Function.update u j s) (K.branch j true).1
          (K.branch j true).2)) 0 -
        velocity I' (fun s => f (F (Function.update u j s) (K.branch j false).1
          (K.branch j false).2)) 0 = _
    rw [e1, e2]
    exact (map_sub (mfderiv I I' f (F u (K.branch j true).1 (K.branch j true).2)) _ _).symm

/-- The images under a smooth injective immersion of the links of a complete resolution of a
singular link form a complete resolution of its image. -/
theorem IsUnsignedResolution.map {K : MarkedSingularLink I M n k} {T : (Fin k → Bool) → Link I M n}
    (hT : K.IsUnsignedResolution T) (f : M → M') (hf : ContMDiff I I' ∞ f) (hinj : Function.Injective f)
    (hd : ∀ x, Function.Injective (mfderiv I I' f x)) :
    (K.map f hf hinj hd).IsUnsignedResolution fun ε => (T ε).map f hf hinj hd := by
  obtain ⟨F, hF, hTF⟩ := hT
  exact ⟨fun u i t => f (F u i t), hF.map f hf hinj hd, fun ε i t => congrArg f (hTF ε i t)⟩

end MarkedSingularLink

namespace Link

variable {A : Type*} [AddCommGroup A] {d : ℕ}

variable [IsManifold I' ∞ M'] [T2Space M'] [BoundarylessManifold I' M']

/-- **Restriction along an embedding.**  Let `f : M → M'` be a smooth injective immersion.  If
`v` is a Vassiliev invariant of order at most `d` of links in `M'`, then the function
`L ↦ v (f ∘ L)` of links in `M` is a Vassiliev invariant of order at most `d`. -/
theorem IsVassilievOfOrderLE.comp_map {v : Link I' M' n → A} (hv : IsVassilievOfOrderLE d v)
    (f : M → M') (hf : ContMDiff I I' ∞ f) (hinj : Function.Injective f)
    (hd : ∀ x, Function.Injective (mfderiv I I' f x)) :
    IsVassilievOfOrderLE d fun L : Link I M n => v (L.map f hf hinj hd) :=
  ⟨fun _ _ h => hv.1 _ _ (h.map f hf hinj hd), fun k K _ hk hT =>
    hv.2 k (K.map f hf hinj hd) _ hk (hT.map f hf hinj hd)⟩

/-- A Vassiliev invariant of order at most `d` of links in the 3-sphere, the unit sphere of `ℝ⁴`,
restricts to a Vassiliev invariant of order at most `d` of links in `ℝ³`, which are seen in the
sphere through the inverse stereographic projection. -/
theorem IsVassilievOfOrderLE.comp_toSphere
    {v : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n → A}
    (hv : IsVassilievOfOrderLE d v) :
    IsVassilievOfOrderLE d fun L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n => v L.toSphere :=
  hv.comp_map stereoInv contMDiff_stereoInv stereoInv_injective mfderiv_stereoInv_injective

end Link

end Knot
