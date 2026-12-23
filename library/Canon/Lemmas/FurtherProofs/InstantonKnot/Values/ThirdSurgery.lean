/-
The third side of a surgery triangle.
-/
import Canon.Lemmas.Clasper.DualSurgery
import Canon.Lemmas.FurtherTheory.NullMove.Comparison
import Canon.Lemmas.Manifold3.OrientedSurgeryTwist
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Moves
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherTheory.NullMove.SurgeryTube

/-!
# The third side of a surgery triangle

Two surgeries on one knot, with framings that differ by one turn, are related by surgeries on the
new core of the second one: one of them undoes the second surgery, and one leads to the first.

## Main results

* `InstantonKnot.exists_isFramedSurgery_third`: the two surgeries on the new core.
-/

open scoped Manifold ContDiff
open Set Clasper FurtherTheory.NullMove Knot.Tube

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Turned parallels are the twist of the solid torus before its parametrisation. -/
theorem turnedTube_eq_comp {Y : Type*} (κ : ℝ × ℂ → Y) (n : ℤ) :
    turnedTube κ n = κ ∘ twistMap n := by
  refine funext fun p => congrArg κ (Prod.ext rfl ?_)
  rw [mul_comm]
  push_cast
  rfl

/-- A twist does not change the radius. -/
theorem norm_twistMap_snd (n : ℤ) (p : ℝ × ℂ) : ‖(twistMap n p).2‖ = ‖p.2‖ := by
  rw [twistMap, norm_mul, show (n : ℂ) * (p.1 : ℂ) = ((n * p.1 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-- A twist keeps points of the solid torus apart. -/
theorem twistMap_snd_eq_iff (n : ℤ) {p q : ℝ × ℂ}
    (h : Complex.exp ((p.1 : ℂ) * Complex.I) = Complex.exp ((q.1 : ℂ) * Complex.I)) :
    (twistMap n p).2 = (twistMap n q).2 ↔ p.2 = q.2 := by
  have h1 : Complex.exp (n * p.1 * Complex.I) = Complex.exp (n * q.1 * Complex.I) := by
    rw [mul_assoc, Complex.exp_int_mul, h, ← Complex.exp_int_mul, mul_assoc]
  simp only [twistMap, h1, mul_right_inj' (Complex.exp_ne_zero _)]

/-- The core does not change when the parallels are turned. -/
theorem tubeCores_turnedTube {Y : Type*} (κ : ℝ × ℂ → Y) (n : ℤ) :
    GraphClasper.tubeCores (fun _ : Unit => turnedTube κ n) =
      GraphClasper.tubeCores fun _ : Unit => κ := by
  simp only [GraphClasper.tubeCores, turnedTube, zero_mul]

/-- The solid tori do not change when the parallels are turned. -/
theorem image_turnedTube {Y : Type*} (κ : ℝ × ℂ → Y) (n : ℤ) (a : ℝ) :
    turnedTube κ n '' (univ ×ˢ Metric.closedBall 0 a) = κ '' (univ ×ˢ Metric.closedBall 0 a) := by
  rw [turnedTube_eq_comp, image_comp]
  congr 1
  refine Subset.antisymm ?_ fun p hp => ⟨twistMap (-n) p, ⟨mem_univ _, ?_⟩, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨mem_univ _, by simpa [norm_twistMap_snd] using hp.2⟩
  · simpa [norm_twistMap_snd] using hp.2
  · simpa using twistMap_neg_twistMap (-n) p

variable {M N P : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [TopologicalSpace P]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P]
  {o : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N}
  {oP : Manifold.Orientation (𝓡 3) P} {κ : ℝ × ℂ → M} {f : M → N} {ν : ℝ × ℂ → N} {f' : M → P}
  {ν' : ℝ × ℂ → P}

/-- A framed solid torus stays one when its parallels are turned. -/
theorem isFramedTubes_turnedTube (h : IsFramedTubes o fun _ : Unit => κ) (n : ℤ) :
    IsFramedTubes o fun _ : Unit => turnedTube κ n := by
  obtain ⟨hfin, h1, h2, h3⟩ := h
  simp only [turnedTube_eq_comp]
  have hm : MapsTo (twistMap n) (univ ×ˢ Metric.ball (0 : ℂ) 1) (univ ×ˢ Metric.ball 0 1) :=
    fun p hp => ⟨mem_univ _, by simpa [norm_twistMap_snd] using hp.2⟩
  have hm' : MapsTo (twistMap n) (univ ×ˢ Metric.closedBall (0 : ℂ) 1)
      (univ ×ˢ Metric.closedBall 0 1) :=
    fun p hp => ⟨mem_univ _, by simpa [norm_twistMap_snd] using hp.2⟩
  refine ⟨hfin, fun x => (h1 x).comp (contDiff_twistMap n).contMDiff.contMDiffOn hm',
    fun x p hp => (h2 x _ (hm hp)).comp (preservesAt_twistMap n p) ?_
      ((contDiff_twistMap n).contMDiff.mdifferentiableAt (by simp)), fun x x' p hp q hq => ?_⟩
  · exact ((h1 x).mono (prod_mono_right Metric.ball_subset_closedBall)).mdifferentiableOn
      (by simp) |>.mdifferentiableAt ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds (hm hp))
  · exact (h3 x x' _ (hm' hp) _ (hm' hq)).trans (and_congr_right fun _ =>
      and_congr_left fun h => twistMap_snd_eq_iff n (p := p) (q := q) h)

/-- **The third side of a surgery triangle.** -/
theorem exists_isFramedSurgery_third [T2Space M]
    (h : IsFramedSurgery o (fun _ : Unit => κ) oN f fun _ => ν)
    (h' : IsFramedSurgery o (fun _ : Unit => turnedTube κ 1) oP f' fun _ => ν') :
    ∃ g : P → M, (∀ p ∉ GraphClasper.tubeCores fun _ : Unit => κ, g (f' p) = p) ∧
      IsFramedSurgery oP (fun _ : Unit => ν' ∘ halfDisc) o g
        (fun _ => turnedTube κ 1 ∘ turnOver ∘ halfDisc) ∧
      IsFramedSurgery oP (fun _ : Unit => turnedTube (ν' ∘ halfDisc) 1) oN (f ∘ g)
        fun _ => turnedTube ν (-1) ∘ halfDisc := by
  obtain ⟨g, hg, hd⟩ := h'.exists_isFramedSurgery_dual
  rw [tubeCores_turnedTube] at hg
  have := h'.t2Space
  have hgc := hd.image_compl_tubeCores_eq
  have hc : (GraphClasper.tubeCores fun _ : Unit => turnedTube κ 1 ∘ turnOver ∘ halfDisc) =
      GraphClasper.tubeCores fun _ : Unit => κ := by
    simp only [GraphClasper.tubeCores, turnedTube, turnOver, halfDisc, Function.comp_apply,
      smul_zero, map_zero, zero_mul]
    exact congrArg (fun s => ⋃ _ : Unit, s) ((Equiv.neg ℝ).surjective.range_comp fun t => κ (t, 0))
  rw [hc] at hgc
  have hgm : MapsTo g (GraphClasper.tubeCores fun _ : Unit => ν' ∘ halfDisc)ᶜ
      (GraphClasper.tubeCores fun _ : Unit => κ)ᶜ := mapsTo_iff_image_subset.2 hgc.subset
  have hclosed : IsClosed (GraphClasper.tubeCores fun _ : Unit => κ) :=
    h.1.isCompact_tubeCores.isClosed
  have hclosed' : IsClosed (GraphClasper.tubeCores fun _ : Unit => ν' ∘ halfDisc) :=
    hd.1.isCompact_tubeCores.isClosed
  refine ⟨g, hg, hd, isFramedTubes_turnedTube hd.1 1, ?_⟩
  obtain ⟨-, hgs, hgi, hgo, -⟩ := hd
  obtain ⟨hκ, hfs, hfi, hfo, hνs, hνo, hνi, hcore, hcover, hswap⟩ := id h
  let ψ : ℝ × ℂ → ℝ × ℂ := twistMap (-1) ∘ halfDisc
  have hψ : ContDiff ℝ ∞ ψ := (contDiff_twistMap (-1)).comp contDiff_halfDisc
  have hψm : MapsTo ψ (univ ×ˢ Metric.ball (0 : ℂ) 1) (univ ×ˢ Metric.ball 0 1) := fun p hp => by
    refine ⟨mem_univ _, mem_ball_zero_iff.2 ?_⟩
    have := mem_ball_zero_iff.1 hp.2
    simp only [ψ, Function.comp_apply, norm_twistMap_snd, norm_halfDisc_snd]
    linarith
  rw [IsTubeRegluing, tubeCores_turnedTube]
  simp only [turnedTube_eq_comp ν]
  refine ⟨hfs.comp hgs hgm, hfi.comp hgi hgm, fun p hp => ?_, fun x => ?_, fun x p hp => ?_,
    fun x x' p hp q hq => ?_, fun x s => ?_, ?_, fun x t φ r hr => ?_⟩
  · exact (hfo _ (hgm hp)).comp (hgo p hp)
      ((hfs.contMDiffAt (hclosed.isOpen_compl.mem_nhds (hgm hp))).mdifferentiableAt (by simp))
      ((hgs.contMDiffAt (hclosed'.isOpen_compl.mem_nhds hp)).mdifferentiableAt (by simp))
  · exact (hνs x).comp hψ.contMDiff.contMDiffOn hψm
  · refine (hνo x _ (hψm hp)).comp ((preservesAt_twistMap (-1) (halfDisc p)).comp
      (preservesAt_halfDisc p) ?_ ?_) ?_ (hψ.contMDiff.mdifferentiableAt (by simp))
    · exact (contDiff_twistMap (-1)).contMDiff.mdifferentiableAt (by simp)
    · exact contDiff_halfDisc.contMDiff.mdifferentiableAt (by simp)
    · exact ((hνs x).contMDiffAt ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds
        (hψm hp))).mdifferentiableAt (by simp)
  · refine (hνi x x' _ (hψm hp) _ (hψm hq)).trans (and_congr (iff_of_true rfl trivial)
      (and_congr_left fun h1 => (twistMap_snd_eq_iff (-1) (p := halfDisc p) (q := halfDisc q)
        h1).trans ?_))
    exact smul_right_inj (by norm_num)
  · rintro ⟨p, hp, hps⟩
    refine hcore x s ⟨g p, hgm hp, hps.trans ?_⟩
    simp [twistMap, halfDisc]
  · rw [image_comp, hgc]
    refine eq_univ_of_forall fun y => ?_
    rcases mem_or_mem_of_isFramedSurgery h y with ⟨p, hp, rfl⟩ | ⟨x, ⟨s, w⟩, hw, rfl⟩
    · exact .inl ⟨p, hp, rfl⟩
    · rcases eq_or_ne w 0 with rfl | hw0
      · exact .inr (mem_iUnion.2 ⟨x, (s, 0), hw, by simp [twistMap, halfDisc]⟩)
      · exact .inl ⟨_, (apply_tube_of_isFramedSurgery h x s hw0 (mem_ball_zero_iff.1 hw.2)).2⟩
  · have hr' : r / 2 ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hr.1 zero_lt_two, by linarith [hr.2]⟩
    have h1 : f' (turnedTube κ 1 (φ + t, ((r / 2 : ℝ) : ℂ) * Complex.exp ((-t : ℝ) * Complex.I))) =
        ν' (- -t, ((r / 2 : ℝ) : ℂ) * Complex.exp ((φ + t : ℝ) * Complex.I)) :=
      h'.2.2.2.2.2.2.2.2.2 x (φ + t) (-t) (r / 2) hr'
    have h2 : f (κ (φ + t, ((r / 2 : ℝ) : ℂ) * Complex.exp (φ * Complex.I))) =
        ν (-φ, ((r / 2 : ℝ) : ℂ) * Complex.exp ((φ + t : ℝ) * Complex.I)) :=
      hswap x (φ + t) φ (r / 2) hr'
    have h3 : turnedTube (ν' ∘ halfDisc) 1 (t, (r : ℂ) * Complex.exp (φ * Complex.I)) =
        ν' (- -t, ((r / 2 : ℝ) : ℂ) * Complex.exp ((φ + t : ℝ) * Complex.I)) := by
      refine congrArg ν' (Prod.ext (neg_neg t).symm ?_)
      simp only [halfDisc, Complex.real_smul]
      push_cast
      rw [add_mul, Complex.exp_add]
      ring_nf
    have h4 : turnedTube κ 1 (φ + t, ((r / 2 : ℝ) : ℂ) * Complex.exp ((-t : ℝ) * Complex.I)) =
        κ (φ + t, ((r / 2 : ℝ) : ℂ) * Complex.exp (φ * Complex.I)) := by
      refine congrArg κ (Prod.ext rfl ?_)
      rw [mul_assoc, ← Complex.exp_add]
      push_cast
      ring_nf
    have h5 : κ (φ + t, ((r / 2 : ℝ) : ℂ) * Complex.exp (φ * Complex.I)) ∉
        GraphClasper.tubeCores fun _ : Unit => κ := by
      refine hκ.notMem_tubeCores x _ (mul_ne_zero (by exact_mod_cast hr'.1.ne')
        (Complex.exp_ne_zero _)) ?_
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, mul_one,
        Real.norm_of_nonneg hr'.1.le]
      exact hr'.2.le
    rw [Function.comp_apply, h3, ← h1, h4, hg _ h5, h2]
    refine congrArg ν (Prod.ext rfl ?_)
    simp only [twistMap, halfDisc, Complex.real_smul]
    push_cast
    rw [add_mul, Complex.exp_add]
    ring_nf

end FurtherProofs.InstantonKnot
