/-
The points of the cuts of a marking may be slid along the cuts.
-/
import Canon.Lemmas.BordismPresentation.Markings.Proofs.Lego.CurveTwist
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Image

/-!
# Sliding the points of the cuts

A turn of an annulus around a curve in the interior of an e-surface, damped to the identity at its
two ends, is isotopic to the identity; it keeps the curve and carries any of its points to any
other one.  So the points of a maximal marking may be chosen at will on its cuts.

## Main results

* `FurtherTheorems.MaximalMarkings.exists_curveSlide`: one point on one curve.
* `FurtherTheorems.MaximalMarkings.exists_points`: the points of a maximal marking.
-/

open scoped Manifold ContDiff
open Metric Set FurtherTheory BordismPresentation BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {M : FurtherTheory.Marking X}

/-- **Sliding a point along a curve.**  For two points of a simple closed curve in the interior
there is an isotopy, supported in a given neighbourhood of the curve, which keeps the curve and
carries the first point to the second. -/
theorem exists_curveSlide (X : ESurface I S) {c W : Set S} (hc : IsSimpleClosedCurve c)
    (hW : IsOpen W) (hcW : c ⊆ W) (hWb : Disjoint W (I.boundary S)) {p q : S} (hp : p ∈ c)
    (hq : q ∈ c) :
    ∃ h : homeoGroup X.orientation (∅ : Set S), IsIsotopy h ∧ (h : S ≃ₜ S) '' c = c ∧
      (h : S ≃ₜ S) p = q ∧ ∀ x ∉ W, (h : S ≃ₜ S) x = x := by
  obtain ⟨γ, hγ, rfl⟩ := hc
  obtain ⟨κ, hκc, hκi, hκo, hκW, hκ0⟩ := exists_interior_collar X hγ hW hcW hWb
  let g : ℂ → Circle × ℝ := fun w => (Jordan.dir w, 10 * (‖w‖ - 1))
  let ψ : ℂ → S := fun w => κ (g w)
  set K := Twist.annulus (0 : ℂ) (9 / 10) (11 / 10)
  have hK0 : K ⊆ {0}ᶜ := fun w hw h => by
    have := hw.1
    rw [mem_singleton_iff.1 h, sub_zero, norm_zero] at this
    norm_num at this
  have hgK : MapsTo g K (univ ×ˢ Icc (-1) 1) := fun w hw => by
    obtain ⟨h₁, h₂⟩ := hw
    rw [sub_zero] at h₁ h₂
    exact ⟨mem_univ _, by constructor <;> linarith⟩
  have hgc : ContinuousOn g K := (Jordan.continuousOn_dir.mono hK0).prodMk (by fun_prop)
  have hgi : InjOn g K := fun v hv w hw h => by
    have h₁ : ‖v‖ = ‖w‖ := by linarith [congrArg Prod.snd h]
    have h₂ : Jordan.dir v = Jordan.dir w := congrArg Prod.fst h
    rw [← Jordan.norm_mul_dir (hK0 hv), ← Jordan.norm_mul_dir (hK0 hw), h₁, h₂]
  have hψc : ContinuousOn ψ K := hκc.comp hgc hgK
  have hψi : InjOn ψ K := hκi.comp hgi hgK
  have hval₀ : ∀ (u : Circle) (t : ℝ), -1 < t / 10 → g ((1 + t / 10 : ℝ) * u) = (u, t) := by
    intro u t ht
    have hpos : 0 < 1 + t / 10 := by linarith
    refine Prod.ext (Jordan.dir_ofReal_mul hpos u) ?_
    simp only [g, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg hpos.le]
    ring
  have hopen : IsOpen (ψ '' {z | 9 / 10 < ‖z - 0‖ ∧ ‖z - 0‖ < 11 / 10}) := by
    convert hκo using 1
    ext x
    constructor
    · rintro ⟨w, ⟨h₁, h₂⟩, rfl⟩
      rw [sub_zero] at h₁ h₂
      exact ⟨g w, ⟨mem_univ _, by constructor <;> linarith⟩, rfl⟩
    · rintro ⟨⟨u, t⟩, ⟨-, ht⟩, rfl⟩
      refine ⟨(1 + t / 10 : ℝ) * u, ?_, congrArg κ (hval₀ u t (by linarith [ht.1]))⟩
      rw [mem_ofPred_eq, sub_zero, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
        Real.norm_of_nonneg (by linarith [ht.1])]
      constructor <;> linarith [ht.1, ht.2]
  have hψγ : ∀ u : Circle, ψ u = γ u := fun u => by
    have := hval₀ u 0 (by norm_num)
    rw [zero_div, add_zero, Complex.ofReal_one, one_mul] at this
    rw [← hκ0, ← this]
  -- the turn which carries the first point to the second
  obtain ⟨u₀, rfl⟩ := hp
  obtain ⟨u₁, rfl⟩ := hq
  set θ := Complex.arg (u₁ / u₀ : Circle) with hθ
  set f : ℝ → ℝ := fun ρ => θ * max 0 (1 - 10 * |ρ - 1|) with hf
  have hfc : Continuous f := by
    rw [hf]
    fun_prop
  have hend : ∀ u : unitInterval, ((u : ℝ) • f) (9 / 10) = 0 ∧ ((u : ℝ) • f) (11 / 10) = 0 :=
    fun u => by norm_num [hf]
  let D : unitInterval → S ≃ₜ S := fun u => Twist.carryHomeo hψc hψi hopen ((u : ℝ) • f)
    (hfc.const_smul (u : ℝ)) (by rw [(hend u).1, Circle.exp_zero])
    (by rw [(hend u).2, Circle.exp_zero])
  have hDc : Continuous fun x : unitInterval × S => D x.1 x.2 :=
    Twist.continuous_carry_family hψc hψi hopen (fun u : unitInterval => (u : ℝ) • f)
      ((continuous_subtype_val.comp continuous_fst).smul (hfc.comp continuous_snd))
      (fun u => by rw [(hend u).1, Circle.exp_zero]) fun u => by rw [(hend u).2, Circle.exp_zero]
  have hD0 : D 0 = 1 := Homeomorph.ext fun x => by
    show Twist.carry ψ 0 (9 / 10) (11 / 10) (((0 : unitInterval) : ℝ) • f) x = x
    rw [show ((0 : unitInterval) : ℝ) = 0 from rfl, zero_smul, Twist.carry_zero hψi]
  have hout : ∀ u, ∀ x ∉ W, D u x = x := fun u x hx => Twist.carry_of_notMem _ fun h => by
    obtain ⟨w, hw, rfl⟩ := h
    exact hx (hκW (mem_image_of_mem κ (hgK hw)))
  have hfix : ∀ u, ∀ x ∈ I.boundary S, D u x = x := fun u x hx =>
    hout u x fun h => disjoint_left.1 hWb h hx
  let h : homeoGroup X.orientation (∅ : Set S) :=
    ⟨D 1, Surface.mem_homeoGroup_of_isotopy hDc hD0 hfix 1⟩
  have hval : ∀ u : Circle, (h : S ≃ₜ S) (γ u) = γ (u * Circle.exp θ) := by
    intro u
    show Twist.carry ψ 0 (9 / 10) (11 / 10) (((1 : unitInterval) : ℝ) • f) (γ u) = _
    rw [show ((1 : unitInterval) : ℝ) = 1 from rfl, one_smul, ← hψγ, ← hψγ,
      Twist.carry_apply hψi _ (show (u : ℂ) ∈ K from ⟨by simp [Circle.norm_coe]; norm_num,
        by simp [Circle.norm_coe]; norm_num⟩)]
    simp [Twist.rotate, hf, Circle.norm_coe]
  refine ⟨h, ?_, ?_, ?_, hout 1⟩
  · refine (Homeomorph.IsotopicThrough.symm ?_)
    exact Homeomorph.isotopicThrough_iff.2 ⟨⟨fun x => D x.1 x.2, hDc⟩,
      fun x => DFunLike.congr_fun hD0 x, fun x => rfl, fun u => ⟨D u, hfix u, fun x => rfl⟩⟩
  · rw [← range_comp, show (h : S ≃ₜ S) ∘ γ = γ ∘ fun u => u * Circle.exp θ from funext hval]
    exact (Equiv.mulRight (Circle.exp θ)).surjective.range_comp γ
  · rw [hval, hθ, Circle.exp_arg, mul_div_cancel]

/-- **The points of the cuts may be slid.**  A maximal marking is joined to one with the same cuts
and given points on them. -/
theorem exists_points (hM : IsMaximal M) {P : Set S} (hP : IsCutSystem I M.curves P) :
    ∃ N : Marking X, IsMaximal N ∧ N.curves = M.curves ∧ N.points = P ∧ IsJoined M N := by
  have hC := isCutSystem M
  -- slide the points one by one
  have key : ∀ D : Set (Set S), D.Finite → D ⊆ M.curves →
      ∃ h : homeoGroup X.orientation (∅ : Set S), IsIsotopy h ∧
        (∀ c ∈ M.curves, (h : S ≃ₜ S) '' c = c) ∧
        (∀ c ∈ D, ∀ p ∈ M.points, p ∈ c → (h : S ≃ₜ S) p ∈ P) ∧
        ∀ c ∈ M.curves \ D, ∀ x ∈ c, (h : S ≃ₜ S) x = x := by
    intro D hD
    induction D, hD using Set.Finite.induction_on with
    | empty =>
      exact fun _ => ⟨1, Homeomorph.IsotopicThrough.refl (one_mem _), fun c _ => image_id c,
        fun c hc => hc.elim, fun c _ x _ => rfl⟩
    | @insert c D hcD hD ih =>
      intro hsub
      obtain ⟨h, hh, hhc, hhp, hhf⟩ := ih ((subset_insert c D).trans hsub)
      have hc := hsub (mem_insert c D)
      obtain ⟨p, ⟨hp, hpc⟩, hpu⟩ := hC.existsUnique_point c hc
      obtain ⟨q, ⟨hq, hqc⟩, -⟩ := hP.existsUnique_point c hc
      have hW : ∀ d ∈ M.curves, d ≠ c → ∀ x ∈ d, x ∉ region I (M.curves \ {c}) :=
        fun d hd hdc x hx hxW => (mem_region.1 hxW).2 d ⟨hd, hdc⟩ hx
      obtain ⟨k, hk, hkc, hkp, hkf⟩ := exists_curveSlide X (hC.isSimpleClosedCurve c hc)
        (hC.isOpen_region (sdiff_subset : M.curves \ {c} ⊆ M.curves))
        (fun x hx => mem_region.2 ⟨disjoint_left.1 (hC.disjoint_boundary c hc) hx, fun d hd hxd =>
          disjoint_left.1 (hC.pairwise_disjoint hd.1 hc hd.2) hxd hx⟩)
        (disjoint_left.2 fun x hx => (mem_region.1 hx).1) hpc hqc
      refine ⟨k * h, by simpa [IsIsotopy] using hk.mul hh, fun d hd => ?_, fun d hd r hr hrd => ?_,
        fun d hd x hx => ?_⟩
      · show ((k : S ≃ₜ S) ∘ (h : S ≃ₜ S)) '' d = d
        rw [image_comp, hhc d hd]
        rcases eq_or_ne d c with rfl | hdc
        · exact hkc
        · exact (image_congr fun x hx => hkf x (hW d hd hdc x hx)).trans (image_id _)
      · show (k : S ≃ₜ S) ((h : S ≃ₜ S) r) ∈ P
        rcases eq_or_ne d c with rfl | hdc
        · rw [hhf d ⟨hc, hcD⟩ r hrd, hpu r ⟨hr, hrd⟩, hkp]
          exact hq
        · have hdD := hd.resolve_left hdc
          have hdM := hsub hd
          rw [hkf _ (hW d hdM hdc _ (hhc d hdM ▸ mem_image_of_mem _ hrd))]
          exact hhp d hdD r hr hrd
      · show (k : S ≃ₜ S) ((h : S ≃ₜ S) x) = x
        rw [hhf d ⟨hd.1, fun h => hd.2 (mem_insert_of_mem _ h)⟩ x hx]
        exact hkf x (hW d hd.1 (fun h => hd.2 (h ▸ mem_insert _ _)) x hx)
  obtain ⟨h, hh, hhc, hhp, -⟩ := key M.curves M.finite_curves Subset.rfl
  refine ⟨image h M, hM.image h, ?_, ?_, hM.isJoined_image hh⟩
  · rw [curves_image]
    exact (image_congr hhc).trans (image_id _)
  · rw [points_image]
    refine Subset.antisymm ?_ fun q hq => ?_
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨c, hc, hpc⟩ := M.points_subset hp
      exact hhp c hc p hp hpc
    · obtain ⟨c, hc, hqc⟩ := hP.points_subset hq
      obtain ⟨p, ⟨hp, hpc⟩, -⟩ := hC.existsUnique_point c hc
      exact ⟨p, hp, (hP.existsUnique_point c hc).unique
        ⟨hhp c hc p hp hpc, hhc c hc ▸ mem_image_of_mem _ hpc⟩ ⟨hq, hqc⟩⟩

end FurtherTheorems.MaximalMarkings
