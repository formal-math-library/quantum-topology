/-
The surgery triangle with the bundle changed along a parallel of the core.
-/
import Canon.Lemmas.Manifold.ImplantDiffeotopy
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.Manifold.SupportedHomogeneity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Cobordism.Surgery
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.Surgered
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Transfer

/-!
# The bundle of a surgery triangle, changed along a parallel of the core

In a triangle of surgeries the bundle of the second manifold is changed along the core of the new
solid torus.  A diffeomorphism carries the core to a parallel, so that the curve is off the core.

## Main definitions

* `FurtherProofs.InstantonKnot.Marked.push`: the marks carried along by a diffeomorphism.

## Main results

* `FurtherProofs.InstantonKnot.triangleLaw_of_parallel`: the surgery triangle is enough for one
  choice of data and for the parallel.
-/

open scoped Manifold ContDiff
open Set Clasper FurtherTheory.NullMove InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The core of a tube is carried to a parallel. -/
theorem IsTube.exists_diffeomorph {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {τ : Circle × ℂ → Y}
    (hτ : IsTube τ) (o : Manifold.Orientation (𝓡 3) Y) (w : ℂ) :
    ∃ Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y, o.Preserves o Φ ∧ (∀ y ∉ range τ, Φ y = y) ∧
      ∀ a, Φ (τ (a, 0)) = τ (a, w) := by
  obtain ⟨ψ, h1, h2, h3, h4, K, hK, -, h5⟩ := Manifold.exists_supported_isotopy_apply_eq
    (isOpen_univ (X := ℂ)) isPreconnected_univ (mem_univ (0 : ℂ)) (mem_univ w)
  have hc {g : ℝ → ℂ → ℂ}
      (hg : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × ℂ => g p.1 p.2) :
      ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
        fun p : ℝ × (Circle × ℂ) => (p.2.1, g p.1 p.2.2) :=
    (contMDiff_fst.comp contMDiff_snd).prodMk
      (hg.comp (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd)))
  obtain ⟨Ξ, h6, h7, h8, h9⟩ := Manifold.exists_diffeomorph_family_implant (I := 𝓡 3) hτ.injective
    hτ.isLocalDiffeomorph (isCompact_univ.prod hK) (k := fun s q => (q.1, ψ s q.2))
    (l := fun s q => (q.1, (ψ s).symm q.2)) (hc (g := fun s => ψ s) h1)
    (hc (g := fun s => (ψ s).symm) h2) (fun s z => by simp) (fun s z => by simp)
    (fun z => by simp [h3]) (fun s z hz => Prod.ext rfl (h5 s _ fun h => hz ⟨mem_univ _, h⟩))
  exact ⟨Ξ 1, o.preserves_of_diffeomorph_family Ξ h6 (Diffeomorph.ext h7) 1,
    fun y hy => h9 1 y fun h => hy (image_subset_range _ _ h), fun a => by rw [h8, h4]⟩

/-- The marks of a manifold carried along by a diffeomorphism of it. -/
def Marked.push (B : Marked) (Φ : B.Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ B.Y) : Marked where
  Y := B.Y
  orientation := B.orientation
  surface := B.surface ∘ Φ.symm
  contMDiff_surface := B.contMDiff_surface.comp Φ.symm.contMDiff
  norm_surface y := B.norm_surface _
  regular_surface y hy h0 := B.regular_surface _ hy <| by
    ext v
    have h := angularForm_apply_mfderiv (η := B.surface ∘ Φ.symm) (θ := B.surface)
      (Φ.contMDiff.mdifferentiable (by simp) (Φ.symm y))
      ((B.contMDiff_surface.comp Φ.symm.contMDiff).mdifferentiable (by simp) _)
      (.of_forall fun z => congrArg B.surface (Φ.symm_apply_apply z)) (v 0)
    rw [Φ.apply_symm_apply, h0] at h
    rw [show v = fun _ => v 0 from funext fun i => congrArg v (Subsingleton.elim i 0)]
    exact h.symm
  grading := B.grading ∘ Φ.symm
  contMDiff_grading := B.contMDiff_grading.comp Φ.symm.contMDiff
  norm_grading y := B.norm_grading _
  curve := Φ '' B.curve
  isTransverseCurve := isTransverseCurve_image B.isTransverseCurve
    (B.contMDiff_surface.comp Φ.symm.contMDiff) Φ.injective.injOn fun y _ => ⟨Φ.contMDiff y,
      ((Φ.isLocalDiffeomorph y).mfderivToContinuousLinearEquiv (by simp)).injective,
      .of_forall fun z => congrArg B.surface (Φ.symm_apply_apply z)⟩
  odd_ncard := by
    have h : Φ '' B.curve ∩ {y | (B.surface ∘ Φ.symm) y = 1} =
        Φ '' (B.curve ∩ {y | B.surface y = 1}) := by
      ext y
      obtain ⟨y, rfl⟩ := Φ.surjective y
      simp
    exact h ▸ (ncard_image_of_injective _ Φ.injective).symm ▸ B.odd_ncard
  genus := B.genus

/-- **The curve is pushed off the core.** -/
theorem Marked.IsSurgery.exists_push {A B : Marked} {κ : ℝ × ℂ → A.Y} {f : A.Y → B.Y}
    {ν : ℝ × ℂ → B.Y} (h : A.IsSurgery B κ f ν) (w : ℂ) (hw : ‖w‖ < 1) :
    ∃ Φ : B.Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ B.Y, B.orientation.Preserves B.orientation Φ ∧
      (∀ y ∉ solidTorus κ, Φ (f y) = f y) ∧ ∀ s : ℝ, Φ (ν (s, 0)) = ν (s, w) := by
  have h' := h.isFramedSurgery
  have hν : IsTube (unroll ν) := isTube_unroll (h'.2.2.2.2.1 ()) (h'.2.2.2.2.2.1 ())
    fun q hq q' hq' => by simpa using h'.2.2.2.2.2.2.1 () () q hq q' hq'
  obtain ⟨Φ, h1, h2, h3⟩ := hν.exists_diffeomorph B.orientation (disc.symm w)
  have h4 (s : ℝ) (v : ℂ) : unroll ν (Circle.exp s, v) = ν (s, disc v) :=
    (h'.2.2.2.2.2.2.1 () () _ ⟨trivial, disc_mem v⟩ _ ⟨trivial, disc_mem v⟩).2 ⟨rfl, rfl,
      (exp_arg_circle _).trans (Circle.coe_exp s)⟩
  refine ⟨Φ, h1, fun y hy => h2 _ ?_, fun s => ?_⟩
  · rintro ⟨q, hq⟩
    have hy' : y ∉ GraphClasper.tubeCores fun _ : Unit => κ := fun hy' => hy (by
      obtain ⟨_, t, rfl⟩ := mem_iUnion.1 hy'
      exact ⟨(t, 0), by simp, rfl⟩)
    rcases eq_or_ne (disc q.2) 0 with h0 | h0
    · exact h'.2.2.2.2.2.2.2.1 () _ ⟨y, hy', hq.symm.trans (by rw [unroll, h0])⟩
    · obtain ⟨h5, h6, h7⟩ := apply_tube_of_isFramedSurgery h' () (Complex.arg q.1) h0
        (mem_ball_zero_iff.1 (disc_mem q.2))
      refine hy ⟨_, ⟨mem_univ _, ?_⟩, h'.2.2.1 h6 hy' (h7.trans hq)⟩
      rw [mem_closedBall_zero_iff, h5]
      exact (mem_ball_zero_iff.1 (disc_mem q.2)).le
  · have h5 := h3 (Circle.exp s)
    rw [h4, h4, disc_apply, smul_zero] at h5
    exact h5.trans (congrArg (fun v => ν (s, v)) (disc.right_inv (mem_ball_zero_iff.2 hw)))

/-- **It is enough to have the surgery triangle for one choice of data**, with the bundle changed
along a parallel of the core. -/
theorem triangleLaw_of_parallel (L : BasicLaws) (G : GradingLaws)
    (H : ∀ {A B C : Marked} {κ : ℝ × ℂ → A.Y} {f : A.Y → B.Y} {ν : ℝ × ℂ → B.Y} {f' : A.Y → C.Y}
      {ν' : ℝ × ℂ → C.Y}, A.IsSurgery B κ f ν → A.IsSurgery C (turnedTube κ 1) f' ν' →
      B.curve = f '' A.curve ∪ range (fun s : ℝ => ν (s, 1 / 2)) → C.curve = f' '' A.curve →
      ∃ (a : FloerData A.orientation A.curve) (b : FloerData B.orientation B.curve)
        (c : FloerData C.orientation C.curve) (d : OrientationData a) (d' : OrientationData b)
        (d'' : OrientationData c), Nonempty (ExactTriangle κ f f' d d' d'')) : TriangleLaw := by
  intro A B C κ f ν f' ν' h h' hB hC a d b d' c d''
  obtain ⟨Φ, h1, h2, h3⟩ := h.exists_push (1 / 2) (by norm_num)
  have h4 (θ : B.Y → ℂ) (y) (hy : y ∈ (solidTorus κ)ᶜ) : (θ ∘ f) y = ((θ ∘ Φ.symm) ∘ f) y := by
    rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, ← h2 y hy,
      Φ.symm_apply_apply, h2 y hy]
  have h5 : (B.push Φ).curve = f '' A.curve ∪ range fun s : ℝ => ν (s, 1 / 2) := by
    show Φ '' B.curve = _
    rw [hB, image_union, image_image, ← range_comp]
    refine congrArg₂ _ (image_congr fun y hy => h2 y (h.disjoint.notMem_of_mem_left hy)) ?_
    exact congrArg range (funext h3)
  obtain ⟨a₁, b₁, c₁, d₁, d₁', d₁'', ⟨T⟩⟩ := H (B := B.push Φ) ⟨h.exists_tube, h.isFramedSurgery,
    h.surface.congr (fun _ _ => rfl) (h4 _), h.grading.congr (fun _ _ => rfl) (h4 _), h.disjoint⟩
    h' h5 hC
  have h6 : BoundsModTwo (symmDiff (Φ '' B.curve) (Φ '' B.curve)) := by
    simpa using boundsModTwo_empty
  exact T.of_diffeomorph (B₁ := B.push Φ) L G Φ h1 h6 (fun y hy => (h2 y hy).symm) d d' d''

end FurtherProofs.InstantonKnot
