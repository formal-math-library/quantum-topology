/-
The Maslov index of a class of Whitney disks is that of the loop of totally real subspaces along
the boundary of a representative.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.TorusFraming
import Canon.Lemmas.HeegaardFloer.TotallyRealLoop

/-!
# The boundary loop of a Whitney disk

A trivialisation of the tangent bundle of `Sym^d(S)` along a Whitney disk `u` turns the tangent
spaces of the two tori along the two arcs of the boundary circle into two paths of totally real
subspaces of `ℂ^d`.  Two short paths at the corners close them to a loop.  The Maslov index of this
loop is the Maslov index of the class of `u`.

## Main definitions

* `HeegaardFloer.BoundaryLoop.IsBoundaryLoop Tα Tβ u Ψ Λ`: the loop `Λ t`, `0 ≤ t ≤ 4`.

## Main results

* `HeegaardFloer.BoundaryLoop.exists_isBoundaryLoop`: every Whitney disk has a boundary loop in
  every trivialisation.
* `HeegaardFloer.BoundaryLoop.isMaslovIndex_mk_iff`: the Maslov index of the class of a disk is that
  of each of its boundary loops.
* `HeegaardFloer.isMaslovIndex_iff_exists_boundaryLoop`: the Maslov index of a class is that of the
  boundary loop of a representative.
-/

open Complex Metric Set HeegaardFloer.CurveFamily HeegaardFloer.ClassMaslov
open HeegaardFloer.TotallyRealLoop HeegaardFloer.TrivializationFamily
open FloerAnalysis.Orientation FloerAnalysis.IndexBridge
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace HeegaardFloer

namespace BoundaryLoop

variable {d : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [Nonempty S]

/-- The subspaces `Λ t` of `ℂ^d`, `0 ≤ t ≤ 4`, are a *boundary loop* of the Whitney disk `u` in the
trivialisation `Ψ`.  For `0 ≤ t ≤ 1` they are the tangent spaces of the torus `Tα` along the arc
from `-i` to `i` of non-negative real part, for `2 ≤ t ≤ 3` those of `Tβ` along the arc from `i` to
`-i` of non-positive real part.  At each of the corners `i` and `-i` a short path joins the tangent
space of `Tα` to that of `Tβ`; at `-i` the loop runs through it backwards. -/
structure IsBoundaryLoop (Tα Tβ : Set (SymmetricProductSpace S d))
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
    (Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (Λ : ℝ → Set (Fin d → ℂ)) : Prop where
  first_arc : ∀ t ∈ Icc (-(π / 2)) (π / 2), Λ (t / π + 1 / 2) =
    Ψ (Complex.exp (t * I)) '' tangentVectors Tα (diskExtension u (Complex.exp (t * I)))
  second_arc : ∀ t ∈ Icc (π / 2) (3 * π / 2), Λ (t / π + 3 / 2) =
    Ψ (Complex.exp (t * I)) '' tangentVectors Tβ (diskExtension u (Complex.exp (t * I)))
  target : IsShortPath fun s => Λ (1 + s)
  source : IsShortPath fun s => Λ (4 - s)
  closed : Λ 0 = Λ 4

/-! ### Frames along the arcs -/

/-- The real derivative of a chart is the change of complex tangent coordinates. -/
theorem chartDeriv_apply {x z : SymmetricProductSpace S d}
    (hz : z ∈ dom d x) (v : Fin d → ℂ) :
    chartDeriv x z v = tangentCoordChange 𝓘(ℂ, Fin d → ℂ) z x z v := by
  have hd := ComplexStructurePath.differentiableAt_chartAt_comp_symm (E := Fin d → ℂ) hz
  refine (trivializationAt_snd_eq (z := x) (q := z) (by rwa [extChartAt_source]) v).symm.trans ?_
  rw [TangentBundle.trivializationAt_apply]
  simp only [tangentCoordChange_def, extChartAt, OpenPartialHomeomorph.extend,
    modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
  change fderiv ℝ (chartAt (Fin d → ℂ) x ∘ (chartAt (Fin d → ℂ) z).symm)
    (chartAt (Fin d → ℂ) z z) v = fderiv ℂ (chartAt (Fin d → ℂ) x ∘ (chartAt (Fin d → ℂ) z).symm)
    (chartAt (Fin d → ℂ) z z) v
  rw [hd.fderiv_restrictScalars ℝ, ContinuousLinearMap.coe_restrictScalars']

/-- The frame of a torus is invertible. -/
theorem det_torusFrame_ne_zero {c : Fin d → Circle → S} (hc : IsCurveFamily c)
    (σ : Fin d → Circle) : (torusFrame c σ 1).det ≠ 0 :=
  (LinearEquiv.ofBijective (torusFrame c σ 1).toLinearMap
    (bijective_torusFrame hc σ (by simp))).isUnit_det'.ne_zero

/-- The frame of a torus sends the real vectors onto its tangent space. -/
theorem image_frame {c : Fin d → Circle → S} (hc : IsCurveFamily c)
    (hcs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ))
    {x : SymmetricProductSpace S d} (hx : x ∈ torus fun k => range (c k)) :
    torusFrame c (torusParam c x) 1 '' realVectors d =
      tangentVectors (torus fun k => range (c k)) x :=
  image_torusFrame hc hcs (M := fun _ => 1) (fun _ => by simp) hx

/-- Along an arc of the disk on a torus the tangent spaces, carried by a trivialisation, are a
continuous path. -/
theorem isPath_edge {c : Fin d → Circle → S} (hc : IsCurveFamily c)
    (hcs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ))
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    {Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} (hΨ : IsTrivialization u Ψ) {e : ℝ → ℂ}
    (he : Continuous e) {s : Set ℝ} (hs : MapsTo e s (closedBall 0 1))
    (hmem : ∀ t ∈ s, diskExtension u (e t) ∈ torus fun k => range (c k)) :
    IsPath (fun t => Ψ (e t) '' tangentVectors (torus fun k => range (c k))
      (diskExtension u (e t))) s := by
  have : IsManifold 𝓘(ℂ, Fin d → ℂ) 1 (SymmetricProductSpace S d) :=
    IsManifold.of_le (n := ω) le_top
  set F : SymmetricProductSpace S d → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) := fun x =>
    torusFrame c (torusParam c x) 1 with hF
  refine ⟨fun t => (Ψ (e t)).comp (F (diskExtension u (e t))), ?_, fun t ht => ⟨?_, ?_⟩⟩
  · intro t₀ ht₀
    set x₀ := diskExtension u (e t₀) with hx₀
    have huc : ContinuousWithinAt (fun t => diskExtension u (e t)) s t₀ :=
      (MultiplicityUnique.continuousOn_diskExtension u (e t₀) (hs ht₀)).comp
        he.continuousWithinAt hs
    obtain ⟨O, hO, hx₀O, hOs, f, hf, hfz⟩ := extendsLocallyAlong_torusFrame hc hcs
      (M := fun _ => 1) (fun i j => contDiff_const) _ (hmem t₀ ht₀)
    have hev : ∀ᶠ t in 𝓝[s] t₀, t ∈ s ∧ diskExtension u (e t) ∈ O :=
      eventually_mem_nhdsWithin.and (huc.preimage_mem_nhdsWithin (hO.mem_nhds hx₀O))
    have hOd : O ⊆ dom d x₀ := by rwa [extChartAt_source] at hOs
    have h1 : ContinuousWithinAt (fun t => (Ψ (e t)).comp (change d x₀ (diskExtension u (e t))
        (diskExtension u (e t)))) s t₀ := by
      have h := ContinuousWithinAt.comp (f := e) ((hΨ (e t₀) (hs ht₀)).2) he.continuousWithinAt hs
      refine h.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [hev] with t ht
        exact congrArg _ (mfderiv_chartAt_symm (hOd ht.2)).symm
      · exact congrArg _ (mfderiv_chartAt_symm (hOd hx₀O)).symm
    have h2 : ContinuousWithinAt (fun t => f (chartAt (Fin d → ℂ) x₀ (diskExtension u (e t)))) s
        t₀ := by
      have hopen : IsOpen (chartAt (Fin d → ℂ) x₀ '' O) :=
        (chartAt (Fin d → ℂ) x₀).isOpen_image_of_subset_source hO hOd
      refine ContinuousAt.comp_continuousWithinAt
        (hf.continuousOn.continuousAt (hopen.mem_nhds ⟨x₀, hx₀O, rfl⟩)) ?_
      exact ContinuousAt.comp_continuousWithinAt (g := chartAt (Fin d → ℂ) x₀)
        (f := fun t => diskExtension u (e t))
        ((chartAt (Fin d → ℂ) x₀).continuousAt (mem_chart_source _ x₀)) huc
    rw [continuousWithinAt_clm_apply]
    intro v
    have key : ∀ t ∈ s, diskExtension u (e t) ∈ O →
        (Ψ (e t)).comp (F (diskExtension u (e t))) v =
          (Ψ (e t)).comp (change d x₀ (diskExtension u (e t)) (diskExtension u (e t)))
            (f (chartAt (Fin d → ℂ) x₀ (diskExtension u (e t))) v) := fun t ht htO => by
      have hfv : f (chartAt (Fin d → ℂ) x₀ (diskExtension u (e t))) v =
          change d (diskExtension u (e t)) x₀ (diskExtension u (e t))
            (F (diskExtension u (e t)) v) := by
        rw [← chartDeriv_apply (hOd htO)]
        exact (DFunLike.congr_fun (hfz _ ⟨hmem t ht, htO⟩) v).symm
      rw [hfv]
      refine congrArg (Ψ (e t)) ?_
      exact ((DFunLike.congr_fun (change_comp (mem_chart_source _ _) (hOd htO)
        (mem_chart_source _ _)) _).trans (DFunLike.congr_fun (change_self (mem_chart_source _ _))
          _)).symm
    refine (h1.clm_apply (h2.clm_apply (continuousWithinAt_const (b := v)))).congr_of_eventuallyEq
      (hev.mono fun t ht => key t ht.1 ht.2) (key t₀ ht₀ hx₀O)
  · exact fun h0 => mul_ne_zero (MaslovUnique.det_ne_zero hΨ (hs ht)) (det_torusFrame_ne_zero hc _)
      ((LinearMap.det_comp _ _).symm.trans h0)
  · show _ = Ψ (e t) '' tangentVectors (torus fun k => range (c k)) (diskExtension u (e t))
    rw [← image_frame hc hcs (hmem t ht)]
    exact (image_image (Ψ (e t)) _ _).symm

/-- At a point of the torus of a family, lines tangent to the curves in the factors span the
tangent space. -/
theorem range_eq_tangentVectors {c : Fin d → Circle → S} (hc : IsCurveFamily c)
    (hcs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ)) {p : Fin d → S}
    (hp : SymmetricProductSpace.mk p ∈ torus fun k => range (c k)) {w : Fin d → ℂ}
    (hw : ∀ k, IsTangentVector (⋃ j, range (c j)) (p k) (w k)) (hw0 : ∀ k, w k ≠ 0) :
    (range fun r : Fin d → ℝ => quotientDeriv SymmetricProductSpace.mk p fun k => r k * w k) =
      tangentVectors (torus fun k => range (c k)) (SymmetricProductSpace.mk p) := by
  have : IsManifold 𝓘(ℂ, Fin d → ℂ) 1 (SymmetricProductSpace S d) :=
    IsManifold.of_le (n := ω) le_top
  obtain ⟨σ, hσ⟩ := exists_param_of_mem_torus hp
  obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 hσ
  have hex : ∀ k, ∃ r : ℝ, w k = r * velocity (c (τ k)) (σ (τ k)) := fun k => by
    have h := hw k
    rw [hτ] at h
    exact (isTangentVector_iUnion_iff hc).1 h
  choose ρ hρ using hex
  have hρ0 : ∀ k, ρ k ≠ 0 := fun k h0 => hw0 k (by rw [hρ, h0]; simp)
  have key : ∀ r : Fin d → ℝ, (quotientDeriv SymmetricProductSpace.mk p fun k => r k * w k) =
      torusVector SymmetricProductSpace.mk c σ fun j =>
        ((r (τ.symm j) * ρ (τ.symm j) : ℝ) : ℂ) := by
    intro r
    have h := quotientDeriv_comp_perm (SymmetricProductSpace.contMDiff_mk.mdifferentiable
      one_ne_zero) SymmetricProductSpace.mk_eq_mk_iff (fun k => c k (σ k)) τ fun j =>
        ((r (τ.symm j) * ρ (τ.symm j) : ℝ) : ℂ) * velocity (c j) (σ j)
    rw [torusVector, ← h, ← hτ]
    congr 1
    funext k
    simp [hρ, mul_assoc]
  rw [← hσ]
  refine Eq.trans ?_ (tangentVectors_torus hc hcs σ).symm
  ext v
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨_, (key r).symm⟩
  · rintro ⟨r, rfl⟩
    refine ⟨fun k => r (τ k) / ρ k, (key _).trans ?_⟩
    dsimp only
    congr 1
    funext j
    rw [Equiv.apply_symm_apply, div_mul_cancel₀ _ (hρ0 _)]

/-- The angle of a path of frames of the tangent spaces along an arc measures their rotation. -/
theorem isBoundaryAngle {c : Fin d → Circle → S} (hc : IsCurveFamily c)
    (hcs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ))
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    {Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} (hΨ : IsTrivialization u Ψ) {t₀ t₁ : ℝ} {ϑ : ℝ → ℝ}
    (hϑ : ContinuousOn ϑ (Icc t₀ t₁))
    (hmem : ∀ t ∈ Icc t₀ t₁, diskExtension u (Complex.exp (t * I)) ∈ torus fun k => range (c k))
    {A : ℝ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
    (hA : ∀ t ∈ Icc t₀ t₁, (A t).det ≠ 0 ∧ A t '' realVectors d = Ψ (Complex.exp (t * I)) ''
      tangentVectors (torus fun k => range (c k)) (diskExtension u (Complex.exp (t * I))) ∧
        turn (A t).det = Complex.exp (ϑ t * I)) :
    IsBoundaryAngle SymmetricProductSpace.mk (fun k => range (c k)) u Ψ t₀ t₁ ϑ := by
  set σ : ℝ → Fin d → Circle := fun t =>
    torusParam c (diskExtension u (Complex.exp (t * I))) with hσ
  have hσq : ∀ t ∈ Icc t₀ t₁, SymmetricProductSpace.mk (fun k => c k (σ t k)) =
      diskExtension u (Complex.exp (t * I)) := fun t ht => by
    obtain ⟨τ, hτ⟩ := exists_param_of_mem_torus (hmem t ht)
    simp only [hσ]
    rw [← hτ, torusParam_apply hc]
  refine ⟨hϑ, fun t k => c k (σ t k), fun t k => velocity (c k) (σ t k),
    fun t => frameDet SymmetricProductSpace.mk c (σ t) (Ψ (Complex.exp (t * I))), fun t ht => ?_⟩
  have hz : Complex.exp (t * I) ∈ closedBall (0 : ℂ) 1 :=
    mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I _).le
  obtain ⟨hA0, hAi, hAt⟩ := hA t ht
  have hF : frameDet SymmetricProductSpace.mk c (σ t) (Ψ (Complex.exp (t * I))) =
      ((Ψ (Complex.exp (t * I))).comp (torusFrame c (σ t) 1)).det := by
    rw [frameDet_eq]
    refine Eq.symm ((LinearMap.det_comp _ _).trans (congrArg _ ?_))
    refine (LinearMap.det_comp _ _).trans (congrArg _ ?_)
    rw [LinearMap.coe_toContinuousLinearMap, LinearMap.det_toLin']
    simp
  have h0 : frameDet SymmetricProductSpace.mk c (σ t) (Ψ (Complex.exp (t * I))) ≠ 0 := fun h0 =>
    mul_ne_zero (MaslovUnique.det_ne_zero hΨ hz) (det_torusFrame_ne_zero hc (σ t))
      ((LinearMap.det_comp _ _).symm.trans (hF.symm.trans h0))
  refine ⟨hσq t ht, fun k => ⟨mem_range_self _, ?_⟩, rfl, h0, ?_⟩
  · simpa using isTangentVector_range_real_mul (hc.contMDiff k) (σ t k) 1
  · rw [← hAt, turn_det_eq hA0 (hF ▸ h0) ?_, ← hF]
    · exact sq_eq_norm_mul_turn h0
    · rw [hAi, ← image_frame hc hcs (hmem t ht)]
      exact image_image _ _ _

/-! ### The corners -/

section Corner

variable {a b : Fin d → Circle → S} (ha : IsCurveFamily a) (hb : IsCurveFamily b)
  (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
  (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ))
  (hab : Crosses a b) {x : SymmetricProductSpace S d} (hxa : x ∈ torus fun k => range (a k))
  (hxb : x ∈ torus fun k => range (b k))

include ha hb has hbs hab hxa hxb in
/-- At a common point of the tori of two crossing families there are complex coordinates of the
tangent space in which the tangent space of the first torus is `ℝ^d` and that of the second arises
by turning the coordinate lines clockwise, by the supplements of the angles between the curves. -/
theorem exists_coordinates :
    ∃ (C : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (φ : Fin d → ℝ), C.det ≠ 0 ∧ (∀ k, φ k ∈ Ioo 0 π) ∧
      C '' realVectors d = tangentVectors (torus fun k => range (a k)) x ∧
      (range fun r : Fin d → ℝ => C fun k => Complex.exp (-(φ k) * I) * r k) =
        tangentVectors (torus fun k => range (b k)) x ∧
      IsCornerAngle SymmetricProductSpace.mk (fun k => range (a k)) (fun k => range (b k)) x
        (d * π - ∑ k, φ k) := by
  obtain ⟨σ, rfl⟩ := exists_param_of_mem_torus hxa
  obtain ⟨τ, hτ⟩ := exists_param_of_mem_torus hxb
  obtain ⟨e, he⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 hτ
  have hpt : ∀ k, a k (σ k) = b (e k) (τ (e k)) := fun k => congrFun he k
  set p : Fin d → S := fun k => a k (σ k) with hp
  set v : Fin d → ℂ := fun k => velocity (a k) (σ k) with hv
  set w : Fin d → ℂ := fun k => velocity (b (e k)) (τ (e k)) with hw
  have hv0 : ∀ k, v k ≠ 0 := fun k => ha.velocity_ne_zero k _
  have hw0 : ∀ k, w k ≠ 0 := fun k => hb.velocity_ne_zero (e k) _
  have hva : ∀ k, IsTangentVector (range (a k)) (p k) (v k) := fun k => by
    simpa using isTangentVector_range_real_mul (ha.contMDiff k) (σ k) 1
  have hwb : ∀ k (r : ℝ), IsTangentVector (⋃ j, range (b j)) (p k) (r * w k) := fun k r => by
    rw [show p k = b (e k) (τ (e k)) from hpt k]
    exact MaslovUnique.isTangentVector_of_subset (subset_iUnion (fun k => range (b k)) (e k))
      (isTangentVector_range_real_mul (hb.contMDiff (e k)) (τ (e k)) r)
  have him : ∀ k, (w k / v k).im ≠ 0 := fun k =>
    (tangentLines ha hb hab).2.2 k (p k) (v k) (w k) (hva k) (by simpa using hwb k 1) (hv0 k)
      (hw0 k)
  have hdet : (quotientDeriv SymmetricProductSpace.mk p).det ≠ 0 :=
    (LinearEquiv.ofBijective (quotientDeriv SymmetricProductSpace.mk p).toLinearMap
      (SymmetricProductSpace.bijective_mfderiv_mk fun i j hij => by
        by_contra hne
        exact Set.disjoint_left.1 (ha.disjoint hne) (mem_range_self (σ i))
          ⟨σ j, hij.symm⟩)).isUnit_det'.ne_zero
  have hrange : ∀ z : Fin d → ℂ, (range fun r : Fin d → ℝ =>
      (quotientDeriv SymmetricProductSpace.mk p).comp (diagonal v) fun k => z k * r k) =
        range fun r : Fin d → ℝ => quotientDeriv SymmetricProductSpace.mk p fun k =>
          r k * (z k * v k) := fun z => by
    congr 1
    funext r
    rw [ContinuousLinearMap.comp_apply, diagonal_apply]
    congr 1
    funext k
    ring
  refine ⟨(quotientDeriv SymmetricProductSpace.mk p).comp (diagonal v),
    fun k => π - lineAngle (v k) (w k), ?_, fun k => ?_, ?_, ?_, ⟨p, v, w, rfl, fun k =>
      ⟨mem_range_self _, hva k, hv0 k, by simpa using hwb k 1, hw0 k⟩, ?_⟩⟩
  · rw [det_comp_diagonal]
    exact mul_ne_zero hdet (Finset.prod_ne_zero_iff.2 fun k _ => hv0 k)
  · have := FloerAnalysis.Index.lineAngle_mem_Ioo (him k)
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  · rw [image_comp_diagonal]
    refine Eq.trans ?_ (range_eq_tangentVectors ha has hxa (fun k =>
      MaslovUnique.isTangentVector_of_subset (subset_iUnion (fun k => range (a k)) k) (hva k)) hv0)
    simp only [mul_comm]
  · rw [hrange]
    refine range_eq_tangentVectors hb hbs hxb (fun k => ?_) fun k =>
      mul_ne_zero (Complex.exp_ne_zero _) (hv0 k)
    obtain ⟨r, -, hr⟩ := exists_exp_lineAngle_mul (him k)
    have he : Complex.exp (-((π - lineAngle (v k) (w k) : ℝ) : ℂ) * I) * v k =
        ((-r : ℝ) : ℂ) * w k := by
      rw [show -((π - lineAngle (v k) (w k) : ℝ) : ℂ) * I =
        lineAngle (v k) (w k) * I - π * I by push_cast; ring, Complex.exp_sub, Complex.exp_pi_mul_I,
        div_neg, div_one, neg_mul, hr]
      push_cast
      ring
    rw [he]
    exact hwb k _
  · rw [Finset.sum_sub_distrib]
    simp

include ha hb has hbs hab hxa hxb in
/-- The angles of a short path between the tangent spaces of the two tori determine the corner
angle. -/
theorem isCornerAngle_of_eq {A T : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} {φ : Fin d → ℝ} (hA : A.det ≠ 0)
    (hT : T.det ≠ 0) (hφ : ∀ k, φ k ∈ Ioo 0 π)
    (h₀ : A '' realVectors d = T '' tangentVectors (torus fun k => range (a k)) x)
    (h₁ : (range fun r : Fin d → ℝ => A fun k => Complex.exp (-(φ k) * I) * r k) =
      T '' tangentVectors (torus fun k => range (b k)) x) :
    IsCornerAngle SymmetricProductSpace.mk (fun k => range (a k)) (fun k => range (b k)) x
      (d * π - ∑ k, φ k) := by
  obtain ⟨C, φ', hC, hφ', hCa, hCb, hΘ⟩ := exists_coordinates ha hb has hbs hab hxa hxb
  rwa [sum_eq_of_range_eq (A' := T.comp C) hA
    (fun h => mul_ne_zero hT hC ((LinearMap.det_comp _ _).symm.trans h)) hφ hφ' ?_ ?_]
  · rw [h₀, ← hCa]
    exact image_image T C _
  · rw [h₁, ← hCb, ← range_comp]
    rfl

include ha hb has hbs hab hxa hxb in
/-- A short path joins the tangent spaces of the two tori. -/
theorem exists_isShortPath {T : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} (hT : T.det ≠ 0) :
    ∃ L, IsShortPath L ∧ L 0 = T '' tangentVectors (torus fun k => range (a k)) x ∧
      L 1 = T '' tangentVectors (torus fun k => range (b k)) x := by
  obtain ⟨C, φ, hC, hφ, hCa, hCb, -⟩ := exists_coordinates ha hb has hbs hab hxa hxb
  refine ⟨fun s => range fun r : Fin d → ℝ => T.comp C fun k => Complex.exp (-(s * φ k) * I) * r k,
    ⟨T.comp C, φ, fun h => mul_ne_zero hT hC ((LinearMap.det_comp _ _).symm.trans h), hφ,
      fun s _ => rfl⟩, ?_, ?_⟩
  · rw [← hCa, image_realVectors, ← range_comp]
    simp [Function.comp_def]
  · rw [← hCb, ← range_comp]
    simp [Function.comp_def]

end Corner

/-! ### The loop -/

/-- The points of the boundary circle. -/
theorem exp_mem (t : ℝ) : Complex.exp (t * I) ∈ closedBall (0 : ℂ) 1 :=
  mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I _).le

/-- The first arc ends at `i`. -/
theorem exp_half : Complex.exp ((π / 2 : ℝ) * I) = I := by
  apply Complex.ext <;> simp

/-- The first arc begins at `-i`. -/
theorem exp_neg_half : Complex.exp ((-(π / 2) : ℝ) * I) = -I := by
  apply Complex.ext <;> simp [Complex.exp_re, Complex.exp_im]

/-- The second arc ends at `-i`. -/
theorem exp_three_halves : Complex.exp ((3 * π / 2 : ℝ) * I) = -I := by
  rw [show ((3 * π / 2 : ℝ) : ℂ) * I = ((-(π / 2) : ℝ) : ℂ) * I + 2 * π * I by push_cast; ring,
    Complex.exp_add, exp_neg_half, Complex.exp_two_pi_mul_I, mul_one]

section Corners

variable {Tα Tβ : Set (SymmetricProductSpace S d)} {x y : SymmetricProductSpace S d}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} (hu : IsWhitneyDisk Tα Tβ x y u)

include hu

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The first arc lies on the first torus. -/
theorem mem_first {t : ℝ} (ht : t ∈ Icc (-(π / 2)) (π / 2)) :
    diskExtension u (Complex.exp (t * I)) ∈ Tα := by
  rw [diskExtension, dif_pos (exp_mem t)]
  refine hu.2.2.1 _ (Complex.norm_exp_ofReal_mul_I _) ?_
  rw [Complex.exp_ofReal_mul_I_re]
  exact Real.cos_nonneg_of_mem_Icc ht

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The second arc lies on the second torus. -/
theorem mem_second {t : ℝ} (ht : t ∈ Icc (π / 2) (3 * π / 2)) :
    diskExtension u (Complex.exp (t * I)) ∈ Tβ := by
  rw [diskExtension, dif_pos (exp_mem t)]
  refine hu.2.2.2 _ (Complex.norm_exp_ofReal_mul_I _) ?_
  rw [Complex.exp_ofReal_mul_I_re]
  exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2])

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The disk ends at `y`. -/
theorem diskExtension_I : diskExtension u I = y := by
  rw [diskExtension, dif_pos (by simp)]
  exact hu.2.1 _ rfl

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The disk begins at `x`. -/
theorem diskExtension_neg_I : diskExtension u (-I) = x := by
  rw [diskExtension, dif_pos (by simp)]
  exact hu.1 _ rfl

/-- The subspaces of a boundary loop at the ends of the two arcs. -/
theorem IsBoundaryLoop.corners {Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} {Λ : ℝ → Set (Fin d → ℂ)}
    (h : IsBoundaryLoop Tα Tβ u Ψ Λ) :
    (Λ 0 = Ψ (-I) '' tangentVectors Tα x ∧ Λ 1 = Ψ I '' tangentVectors Tα y) ∧
      Λ 2 = Ψ I '' tangentVectors Tβ y ∧ Λ 3 = Ψ (-I) '' tangentVectors Tβ x := by
  have hπ := Real.pi_pos
  have h0 := h.first_arc (-(π / 2)) ⟨le_rfl, by linarith⟩
  have h1 := h.first_arc (π / 2) ⟨by linarith, le_rfl⟩
  have h2 := h.second_arc (π / 2) ⟨le_rfl, by linarith⟩
  have h3 := h.second_arc (3 * π / 2) ⟨by linarith, le_rfl⟩
  rw [exp_neg_half, diskExtension_neg_I hu, show -(π / 2) / π + 1 / 2 = 0 by field_simp; ring] at h0
  rw [exp_half, diskExtension_I hu, show π / 2 / π + 1 / 2 = 1 by field_simp; ring] at h1
  rw [exp_half, diskExtension_I hu, show π / 2 / π + 3 / 2 = 2 by field_simp; ring] at h2
  rw [exp_three_halves, diskExtension_neg_I hu,
    show 3 * π / 2 / π + 3 / 2 = 3 by field_simp; ring] at h3
  exact ⟨⟨h0, h1⟩, h2, h3⟩

end Corners

section Disk

variable {a b : Fin d → Circle → S} (ha : IsCurveFamily a) (hb : IsCurveFamily b)
  (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
  (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ)) (hab : Crosses a b)
  {x y : SymmetricProductSpace S d} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
  (hu : IsWhitneyDisk (torus fun k => range (a k)) (torus fun k => range (b k)) x y u)
  {Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} (hΨ : IsTrivialization u Ψ)
  {Λ : ℝ → Set (Fin d → ℂ)}

include ha hb has hbs hu hΨ in
/-- A boundary loop is a continuous path. -/
theorem IsBoundaryLoop.isPath
    (h : IsBoundaryLoop (torus fun k => range (a k)) (torus fun k => range (b k)) u Ψ Λ) :
    IsPath Λ (Icc 0 4) := by
  have hπ := Real.pi_pos
  have h1 : IsPath Λ (Icc 0 1) := by
    refine ((isPath_edge ha has hΨ (e := fun t : ℝ => Complex.exp (t * I)) (by fun_prop)
      (fun t _ => exp_mem t) fun t ht => mem_first hu ht).comp (s' := Icc 0 1)
        (f := fun t => π * (t - 1 / 2)) (by fun_prop) fun t ht => ⟨?_, ?_⟩).congr fun t ht => ?_
    · nlinarith [ht.1]
    · nlinarith [ht.2]
    · refine (congrArg Λ ?_).trans
        (h.first_arc (π * (t - 1 / 2)) ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩)
      field_simp
      ring
  have h2 : IsPath Λ (Icc 1 2) := by
    refine (h.target.isPath.comp (s' := Icc 1 2) (f := fun t => t - 1) (by fun_prop)
      fun t ht => ⟨?_, ?_⟩).congr fun t ht => congrArg Λ ?_
    · linarith [ht.1]
    · linarith [ht.2]
    · ring
  have h3 : IsPath Λ (Icc 2 3) := by
    refine ((isPath_edge hb hbs hΨ (e := fun t : ℝ => Complex.exp (t * I)) (by fun_prop)
      (fun t _ => exp_mem t) fun t ht => mem_second hu ht).comp (s' := Icc 2 3)
        (f := fun t => π * (t - 3 / 2)) (by fun_prop) fun t ht => ⟨?_, ?_⟩).congr fun t ht => ?_
    · nlinarith [ht.1]
    · nlinarith [ht.2]
    · refine (congrArg Λ ?_).trans
        (h.second_arc (π * (t - 3 / 2)) ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩)
      field_simp
      ring
  have h4 : IsPath Λ (Icc 3 4) := by
    refine (h.source.isPath.comp (s' := Icc 3 4) (f := fun t => 4 - t) (by fun_prop)
      fun t ht => ⟨?_, ?_⟩).congr fun t ht => congrArg Λ ?_
    · linarith [ht.2]
    · linarith [ht.1]
    · ring
  exact ((h1.union (by norm_num) (by norm_num) h2).union (by norm_num) (by norm_num) h3).union
    (by norm_num) (by norm_num) h4

include ha hb has hbs hab hu hΨ in
/-- The Maslov index of a boundary loop is one of the disk. -/
theorem IsBoundaryLoop.hasMaslovIndex
    (h : IsBoundaryLoop (torus fun k => range (a k)) (torus fun k => range (b k)) u Ψ Λ) {μ : ℤ}
    (hμ : IsLoopIndex Λ 0 4 μ) :
    HasMaslovIndex SymmetricProductSpace.mk (fun k => range (a k)) (fun k => range (b k)) x y u
      μ := by
  have hπ := Real.pi_pos
  obtain ⟨-, A, θ, hAc, hθc, hA, hθ⟩ := hμ
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := h.corners hu
  obtain ⟨By, φy, hBy, hφy, hLy⟩ := h.target
  obtain ⟨Bx, φx, hBx, hφx, hLx⟩ := h.source
  beta_reduce at hLy hLx
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hya := mem_first hu (t := π / 2) ⟨by linarith, le_rfl⟩
  have hyb := mem_second hu (t := π / 2) ⟨le_rfl, by linarith⟩
  have hxa := mem_first hu (t := -(π / 2)) ⟨le_rfl, by linarith⟩
  have hxb := mem_second hu (t := 3 * π / 2) ⟨by linarith, le_rfl⟩
  rw [exp_half, diskExtension_I hu] at hya hyb
  rw [exp_neg_half, diskExtension_neg_I hu] at hxa
  rw [exp_three_halves, diskExtension_neg_I hu] at hxb
  have hΘy := isCornerAngle_of_eq ha hb has hbs hab hya hyb hBy
    (MaslovUnique.det_ne_zero hΨ (z := I) (by simp)) hφy
    (by
      rw [← h1, image_realVectors, ← add_zero (1 : ℝ), hLy 0 m0]
      simp)
    (by
      rw [← h2, ← one_add_one_eq_two, hLy 1 m1]
      simp)
  have hΘx := isCornerAngle_of_eq ha hb has hbs hab hxa hxb hBx
    (MaslovUnique.det_ne_zero hΨ (z := -I) (by simp)) hφx
    (by
      rw [← h0, h.closed, image_realVectors, ← sub_zero (4 : ℝ), hLx 0 m0]
      simp)
    (by
      rw [← h3, show (3 : ℝ) = 4 - 1 by norm_num, hLx 1 m1]
      simp)
  -- the angle of the determinant at the corners
  have my : ∀ s ∈ Icc (0 : ℝ) 1, 1 + s ∈ Icc (0 : ℝ) 4 := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have mx : ∀ s ∈ Icc (0 : ℝ) 1, 4 - s ∈ Icc (0 : ℝ) 4 := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hy := angle_one_eq hBy (B := fun s => A (1 + s)) (θ := fun s => θ (1 + s))
    (hθc.comp (by fun_prop) my) fun s hs => ⟨(hA _ (my s hs)).1,
      (hA _ (my s hs)).2.1.trans (hLy s hs), (hA _ (my s hs)).2.2⟩
  have hx := angle_one_eq hBx (B := fun s => A (4 - s)) (θ := fun s => θ (4 - s))
    (hθc.comp (by fun_prop) mx) fun s hs => ⟨(hA _ (mx s hs)).1,
      (hA _ (mx s hs)).2.1.trans (hLx s hs), (hA _ (mx s hs)).2.2⟩
  have hα : ∀ t ∈ Icc (-(π / 2)) (π / 2), t / π + 1 / 2 ∈ Icc (0 : ℝ) 4 := fun t ht => by
    have h0 : -(1 / 2) ≤ t / π := by rw [le_div_iff₀ hπ]; linarith [ht.1]
    have h1 : t / π ≤ 1 / 2 := by rw [div_le_iff₀ hπ]; linarith [ht.2]
    exact ⟨by linarith, by linarith⟩
  have hβ : ∀ t ∈ Icc (π / 2) (3 * π / 2), t / π + 3 / 2 ∈ Icc (0 : ℝ) 4 := fun t ht => by
    have h0 : 1 / 2 ≤ t / π := by rw [le_div_iff₀ hπ]; linarith [ht.1]
    have h1 : t / π ≤ 3 / 2 := by rw [div_le_iff₀ hπ]; linarith [ht.2]
    exact ⟨by linarith, by linarith⟩
  refine ⟨Ψ, fun t => θ (t / π + 1 / 2), fun t => θ (t / π + 3 / 2), _, _, hΨ,
    isBoundaryAngle ha has hΨ (hθc.comp (by fun_prop) hα) (fun t ht => mem_first hu ht)
      (A := fun t => A (t / π + 1 / 2)) fun t ht => ⟨(hA _ (hα t ht)).1,
        (hA _ (hα t ht)).2.1.trans (h.first_arc t ht), (hA _ (hα t ht)).2.2⟩,
    isBoundaryAngle hb hbs hΨ (hθc.comp (by fun_prop) hβ) (fun t ht => mem_second hu ht)
      (A := fun t => A (t / π + 3 / 2)) fun t ht => ⟨(hA _ (hβ t ht)).1,
        (hA _ (hβ t ht)).2.1.trans (h.second_arc t ht), (hA _ (hβ t ht)).2.2⟩, hΘx, hΘy, ?_⟩
  have e0 : -(π / 2) / π + 1 / 2 = 0 := by field_simp; ring
  have e1 : π / 2 / π + 1 / 2 = 1 := by field_simp; ring
  have e2 : π / 2 / π + 3 / 2 = 2 := by field_simp; ring
  have e3 : 3 * π / 2 / π + 3 / 2 = 3 := by field_simp; ring
  norm_num at hx hy
  simp only [e0, e1, e2, e3]
  rw [hx, hy, ← hθ]
  ring

include ha hb has hbs hab hu hΨ in
/-- Every Whitney disk has a boundary loop in every trivialisation. -/
theorem exists_isBoundaryLoop :
    ∃ Λ, IsBoundaryLoop (torus fun k => range (a k)) (torus fun k => range (b k)) u Ψ Λ := by
  have hπ := Real.pi_pos
  have hya := mem_first hu (t := π / 2) ⟨by linarith, le_rfl⟩
  have hyb := mem_second hu (t := π / 2) ⟨le_rfl, by linarith⟩
  have hxa := mem_first hu (t := -(π / 2)) ⟨le_rfl, by linarith⟩
  have hxb := mem_second hu (t := 3 * π / 2) ⟨by linarith, le_rfl⟩
  rw [exp_half, diskExtension_I hu] at hya hyb
  rw [exp_neg_half, diskExtension_neg_I hu] at hxa
  rw [exp_three_halves, diskExtension_neg_I hu] at hxb
  obtain ⟨Ly, hLy, hy0, hy1⟩ := exists_isShortPath ha hb has hbs hab hya hyb
    (MaslovUnique.det_ne_zero hΨ (z := I) (by simp))
  obtain ⟨Lx, hLx, hx0, hx1⟩ := exists_isShortPath ha hb has hbs hab hxa hxb
    (MaslovUnique.det_ne_zero hΨ (z := -I) (by simp))
  set Eα : ℝ → Set (Fin d → ℂ) := fun t => Ψ (Complex.exp (t * I)) ''
    tangentVectors (torus fun k => range (a k)) (diskExtension u (Complex.exp (t * I))) with hEα
  set Eβ : ℝ → Set (Fin d → ℂ) := fun t => Ψ (Complex.exp (t * I)) ''
    tangentVectors (torus fun k => range (b k)) (diskExtension u (Complex.exp (t * I))) with hEβ
  have hαx : Eα (-(π / 2)) = Lx 0 := by
    rw [hx0, hEα]
    beta_reduce
    rw [exp_neg_half, diskExtension_neg_I hu]
  have hαy : Eα (π / 2) = Ly 0 := by
    rw [hy0, hEα]
    beta_reduce
    rw [exp_half, diskExtension_I hu]
  have hβy : Eβ (π / 2) = Ly 1 := by
    rw [hy1, hEβ]
    beta_reduce
    rw [exp_half, diskExtension_I hu]
  have hβx : Eβ (3 * π / 2) = Lx 1 := by
    rw [hx1, hEβ]
    beta_reduce
    rw [exp_three_halves, diskExtension_neg_I hu]
  refine ⟨fun t => if t ≤ 1 then Eα (π * (t - 1 / 2)) else if t < 2 then Ly (t - 1) else
    if t ≤ 3 then Eβ (π * (t - 3 / 2)) else Lx (4 - t), fun t ht => ?_, fun t ht => ?_,
      hLy.congr fun s hs => ?_, hLx.congr fun s hs => ?_, ?_⟩
  · have h1 : t / π ≤ 1 / 2 := by rw [div_le_iff₀ hπ]; linarith [ht.2]
    rw [if_pos (by linarith)]
    refine congrArg Eα ?_
    field_simp
    ring
  · have h0 : 1 / 2 ≤ t / π := by rw [le_div_iff₀ hπ]; linarith [ht.1]
    have h1 : t / π ≤ 3 / 2 := by rw [div_le_iff₀ hπ]; linarith [ht.2]
    rw [if_neg (by linarith), if_neg (by linarith), if_pos (by linarith)]
    refine congrArg Eβ ?_
    field_simp
    ring
  · rcases hs.1.eq_or_lt with rfl | h0
    · rw [if_pos (by norm_num), ← hαy]
      congr 1
      ring
    · rw [if_neg (by linarith)]
      rcases hs.2.eq_or_lt with rfl | h1
      · rw [if_neg (by norm_num), if_pos (by norm_num), ← hβy]
        congr 1
        ring
      · rw [if_pos (by linarith), add_sub_cancel_left]
  · rw [if_neg (by linarith [hs.2]), if_neg (by linarith [hs.2])]
    rcases hs.2.eq_or_lt with rfl | h1
    · rw [if_pos (by norm_num), ← hβx]
      congr 1
      ring
    · rw [if_neg (by linarith), sub_sub_cancel]
  · norm_num
    rw [← hαx]
    congr 1
    ring

include ha hb has hbs hab hu hΨ in
/-- **The Maslov index of a class of disks** is that of the boundary loop of any disk of the class
in any trivialisation. -/
theorem isMaslovIndex_mk_iff
    (h : IsBoundaryLoop (torus fun k => range (a k)) (torus fun k => range (b k)) u Ψ Λ) {μ : ℤ} :
    IsMaslovIndex (fun k => range (a k)) (fun k => range (b k)) (Quot.mk _ ⟨u, hu⟩) μ ↔
      IsLoopIndex Λ 0 4 μ := by
  have hback : ∀ {μ : ℤ}, IsLoopIndex Λ 0 4 μ →
      IsMaslovIndex (fun k => range (a k)) (fun k => range (b k)) (Quot.mk _ ⟨u, hu⟩) μ :=
    fun hμ => ⟨u, hu, rfl, h.hasMaslovIndex ha hb has hbs hab hu hΨ hμ⟩
  refine ⟨fun hμ => ?_, hback⟩
  obtain ⟨ν, hν⟩ := exists_isLoopIndex (by norm_num) (h.isPath ha hb has hbs hu hΨ) h.closed
  rwa [(DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab _).unique hμ (hback hν)]

end Disk

end BoundaryLoop

/-- **The Maslov index as the index of a loop.**  For two crossing families of smooth closed curves,
the Maslov index of a class of Whitney disks is that of a loop of totally real subspaces of `ℂ^d`:
the tangent spaces of the two tori along the boundary of a disk of the class, in a trivialisation of
the tangent bundle along the disk, joined by short paths at the corners. -/
theorem isMaslovIndex_iff_exists_boundaryLoop {d : ℕ} {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {a b : Fin d → Circle → S}
    (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ)) (hab : Crosses a b)
    {x y : SymmetricProductSpace S d}
    (φ : WhitneyClass (torus fun k => range (a k)) (torus fun k => range (b k)) x y) (μ : ℤ) :
    IsMaslovIndex (fun k => range (a k)) (fun k => range (b k)) φ μ ↔
      ∃ u hu Ψ Λ, Quot.mk _ ⟨u, hu⟩ = φ ∧ IsTrivialization u Ψ ∧ IsLoopIndex Λ 0 4 μ ∧
        BoundaryLoop.IsBoundaryLoop (torus fun k => range (a k)) (torus fun k => range (b k))
          u Ψ Λ := by
  constructor
  · rintro ⟨u, hu, rfl, h⟩
    obtain ⟨Ψ, -, -, -, -, hΨ, -⟩ := id h
    obtain ⟨Λ, hΛ⟩ := BoundaryLoop.exists_isBoundaryLoop ha hb has hbs hab hu hΨ
    exact ⟨u, hu, Ψ, Λ, rfl, hΨ,
      (BoundaryLoop.isMaslovIndex_mk_iff ha hb has hbs hab hu hΨ hΛ).1 ⟨u, hu, rfl, h⟩, hΛ⟩
  · rintro ⟨u, hu, Ψ, Λ, rfl, hΨ, hμ, hΛ⟩
    exact (BoundaryLoop.isMaslovIndex_mk_iff ha hb has hbs hab hu hΨ hΛ).2 hμ

end HeegaardFloer
