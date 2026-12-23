/-
Surgery along a framed knot as the next filling of its exterior.
-/
import Canon.Lemmas.Clasper.DualSurgery
import Canon.Lemmas.Manifold.PartialDiffeomorphInjOn
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Moves
import Canon.Lemmas.FurtherProofs.InstantonKnot.Cobordism.Refilling

/-!
# Surgeries as refillings

A surgery along a framed knot cuts out a solid torus and glues it back with the two angles
exchanged.  After a turn of the parallels of the new solid torus this is a refilling.

## Main definitions

* `FurtherProofs.InstantonKnot.unroll`: a solid torus with an angle along its core as an open
  solid torus.

## Main results

* `FurtherProofs.InstantonKnot.exists_isRefilling`: surgeries are refillings.
* `FurtherProofs.InstantonKnot.unroll_turnedTube`: turned parallels.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Topology Manifold Clasper

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {Y Y' : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]
  [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']

/-- The plane as a disc of radius one. -/
def disc : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞ where
  toPartialEquiv := OpenPartialHomeomorph.univUnitBall.toPartialEquiv
  open_source := OpenPartialHomeomorph.univUnitBall.open_source
  open_target := OpenPartialHomeomorph.univUnitBall.open_target
  contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univUnitBall.contMDiff.contMDiffOn
  contMDiffOn_invFun := OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contMDiffOn

theorem disc_apply (w : ℂ) : disc w = (√(1 + ‖w‖ ^ 2))⁻¹ • w := rfl

theorem disc_mem (w : ℂ) : disc w ∈ Metric.ball (0 : ℂ) 1 := disc.map_source (mem_univ w)

theorem injective_disc : Function.Injective disc := fun _ _ h =>
  disc.injOn (mem_univ _) (mem_univ _) h

/-- A solid torus with an angle along its core as an open solid torus. -/
def unroll (μ : ℝ × ℂ → Y) (q : Circle × ℂ) : Y := μ (Complex.arg q.1, disc q.2)

theorem exp_arg_circle (a : Circle) : Complex.exp ((Complex.arg a : ℂ) * Complex.I) = a := by
  have h := Complex.norm_mul_exp_arg_mul_I a
  rwa [Circle.norm_coe, Complex.ofReal_one, one_mul] at h

theorem isTube_unroll {o : Manifold.Orientation (𝓡 3) Y} {μ : ℝ × ℂ → Y}
    (hs : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ μ (univ ×ˢ Metric.ball 0 1))
    (ho : ∀ q ∈ univ ×ˢ Metric.ball 0 1, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt o μ q)
    (hi : ∀ q ∈ univ ×ˢ Metric.ball 0 1, ∀ q' ∈ univ ×ˢ Metric.ball 0 1, μ q = μ q' ↔
      q.2 = q'.2 ∧ Complex.exp ((q.1 : ℂ) * Complex.I) = Complex.exp ((q'.1 : ℂ) * Complex.I)) :
    IsTube (unroll μ) where
  injective := by
    rintro ⟨a, w⟩ ⟨b, v⟩ h
    obtain ⟨h1, h2⟩ := (hi _ ⟨trivial, disc_mem w⟩ _ ⟨trivial, disc_mem v⟩).1 h
    refine Prod.ext (Subtype.ext ?_) (injective_disc h1)
    exact (exp_arg_circle a).symm.trans (h2.trans (exp_arg_circle b))
  isLocalDiffeomorph := by
    rintro ⟨a, w⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective a
    have h1 := (isLocalDiffeomorph_circleExp (n := ∞)).prodMap
      (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph (t, w)
    have hb : IsOpen ((univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1) :=
      isOpen_univ.prod Metric.isOpen_ball
    have h2 := (ho (t, disc w) ⟨trivial, disc_mem w⟩).isLocalDiffeomorphAt
      (BoundarylessManifold.isInteriorPoint' _) (by
        filter_upwards [hb.mem_nhds ⟨trivial, disc_mem w⟩] with q hq
        exact hs.contMDiffAt (hb.mem_nhds hq))
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h2
    have h3 := (((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph t).prodMap
      (disc.isLocalDiffeomorphAt _ _ _ (mem_univ w))).comp _ _ h2
    have h4 := isLocalDiffeomorphAt_of_eventually_comp_eq (ψ := unroll μ) h1 h3
      (Eventually.of_forall fun q => ?_)
    · exact h4
    · refine (hi _ ⟨trivial, disc_mem q.2⟩ _ ⟨trivial, disc_mem q.2⟩).2 ⟨rfl, ?_⟩
      exact (exp_arg_circle (Circle.exp q.1)).trans (Circle.coe_exp q.1)

variable {o : Manifold.Orientation (𝓡 3) Y} {o' : Manifold.Orientation (𝓡 3) Y'} {μ : ℝ × ℂ → Y}
  {f : Y → Y'} {ν : ℝ × ℂ → Y'}

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] in
theorem tubeCores_eq_range (hμ : ∀ s t : ℝ, Complex.exp ((s : ℂ) * Complex.I) =
    Complex.exp ((t : ℂ) * Complex.I) → μ (s, 0) = μ (t, 0)) :
    GraphClasper.tubeCores (fun _ : Unit => μ) = range fun a => unroll μ (a, 0) := by
  have h0 : disc 0 = 0 := by rw [disc_apply, smul_zero]
  ext y
  rw [GraphClasper.tubeCores, iUnion_const]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨Circle.exp t, ?_⟩
    show μ (_, disc 0) = μ (t, 0)
    rw [h0]
    exact hμ _ _ ((exp_arg_circle _).trans (Circle.coe_exp t))
  · rintro ⟨a, rfl⟩
    exact ⟨Complex.arg a, congrArg (fun w => μ (Complex.arg a, w)) h0.symm⟩

/-- **A surgery along a framed knot is the next filling of its exterior.** -/
theorem exists_isRefilling [T2Space Y]
    (h : IsFramedSurgery o (fun _ : Unit => μ) o' f fun _ => ν) :
    ∃ ψ, IsRefilling (unroll μ) ψ (unroll ν ∘ spin.symm) ∧ (ψ : Y → Y') = f := by
  have himg := h.image_compl_tubeCores_eq
  have hopen : IsOpen (GraphClasper.tubeCores fun _ : Unit => μ)ᶜ :=
    h.1.isCompact_tubeCores.isClosed.isOpen_compl
  obtain ⟨⟨-, hμs, hμo, hμi⟩, hf, hfi, hfo, hνs, hνo, hνi, -, -, hswap⟩ := h
  have : Nonempty Y := ⟨μ (0, 0)⟩
  obtain ⟨ψ, hψs, hψt, hψ⟩ := exists_partialDiffeomorph_of_injOn (I := 𝓡 3) (J := 𝓡 3) (n := ∞)
    (fun y hy => (hfo y hy).isLocalDiffeomorphAt (BoundarylessManifold.isInteriorPoint' _) (by
      filter_upwards [hopen.mem_nhds hy] with z hz
      exact hf.contMDiffAt (hopen.mem_nhds hz))) hfi hopen
  refine ⟨ψ, ⟨isTube_unroll ((hμs ()).mono (prod_mono_right Metric.ball_subset_closedBall))
    (hμo ()) fun q hq q' hq' => ?_, (isTube_unroll (hνs ()) (hνo ()) fun q hq q' hq' => ?_).comp _,
    ?_, ?_, fun q hq => ?_⟩, hψ⟩
  · simpa using hμi () () q ⟨trivial, Metric.ball_subset_closedBall hq.2⟩ q'
      ⟨trivial, Metric.ball_subset_closedBall hq'.2⟩
  · simpa using hνi () () q hq q' hq'
  · rw [hψs, tubeCores_eq_range fun s t hst => (hμi () () (s, 0) (by simp) (t, 0) (by simp)).2
      ⟨rfl, rfl, hst⟩]
  · have h0 (a : Circle) : spin.symm (a, (0 : ℂ)) = (a, 0) := Prod.ext rfl (mul_zero _)
    simp only [Function.comp_apply, h0]
    rw [hψt, himg, tubeCores_eq_range fun s t hst => (hνi () () (s, 0) (by simp) (t, 0)
      (by simp)).2 ⟨rfl, rfl, hst⟩]
  · rw [hψ, Function.comp_apply, spin_symm_turn]
    have h1 : disc q.2 = (((√(1 + ‖q.2‖ ^ 2))⁻¹ * ‖q.2‖ : ℝ) : ℂ) *
        Complex.exp ((Complex.arg q.2 : ℂ) * Complex.I) := by
      rw [disc_apply, Complex.ofReal_mul, mul_assoc, Complex.norm_mul_exp_arg_mul_I,
        Complex.real_smul]
    have h2 : (√(1 + ‖q.2‖ ^ 2))⁻¹ * ‖q.2‖ ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨mul_pos (by positivity) (norm_pos_iff.2 hq), ?_⟩
      have h := mem_ball_zero_iff.1 (disc_mem q.2)
      rwa [disc_apply, norm_smul, Real.norm_of_nonneg (by positivity)] at h
    have h3 : disc ((‖q.2‖ : ℂ) * q.1) = (((√(1 + ‖q.2‖ ^ 2))⁻¹ * ‖q.2‖ : ℝ) : ℂ) *
        Complex.exp ((Complex.arg q.1 : ℂ) * Complex.I) := by
      rw [disc_apply, exp_arg_circle, Complex.ofReal_mul, mul_assoc, Complex.real_smul, norm_mul,
        Circle.norm_coe, mul_one, Complex.norm_real, norm_norm]
    show f (μ (Complex.arg q.1, disc q.2)) = ν (_, disc ((‖q.2‖ : ℂ) * q.1))
    rw [h1, hswap () _ _ _ h2, h3]
    refine (hνi () () _ ⟨trivial, ?_⟩ _ ⟨trivial, ?_⟩).2 ⟨rfl, rfl, ?_⟩
    · exact h3 ▸ disc_mem _
    · exact h3 ▸ disc_mem _
    · refine Eq.trans ?_ (exp_arg_circle _).symm
      rw [direction, ← Circle.exp_neg, Circle.coe_exp]

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] in
theorem unroll_turnedTube (μ : ℝ × ℂ → Y) : unroll (turnedTube μ 1) = unroll μ ∘ spin := by
  funext q
  refine congrArg (fun w => μ (Complex.arg q.1, w)) ?_
  show disc q.2 * Complex.exp (((1 : ℤ) * Complex.arg q.1 : ℝ) * Complex.I) = disc (q.1 * q.2)
  rw [disc_apply, disc_apply, norm_mul, Circle.norm_coe, one_mul, Int.cast_one, one_mul,
    exp_arg_circle, smul_mul_assoc, mul_comm q.2]

end FurtherProofs.InstantonKnot
