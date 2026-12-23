/-
Closed curves of frames over contractible closed curves.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Frames.Basic
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.LoopClasses

/-!
# Closed curves of frames

A closed curve of frames over a set whose foot is contractible in the set is contractible among the
frames over the set or homotopic there to a turn in a plane.

## Main results

* `HandleCalculus.Wall.exists_turnClass`: the class of the turns.
* `HandleCalculus.Wall.nullhomotopic_or_isPlaneTurn`: the alternative.
-/

open Set Function Module Canon
open scoped Manifold Topology ContDiff

noncomputable section

namespace HandleCalculus.Wall

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Manifold.Orientation I M} {S : Set M}

/-- **The class of the turns**: it has order two, and the loops of frames over contractible loops
are trivial or in it. -/
theorem exists_turnClass (hE : finrank ℝ E = 4) (p₀ : ↥(framesOn o S)) :
    ∃ s : FundamentalGroup ↥(framesOn o S) p₀, s * s = 1 ∧
      (∃ δ : C(Circle, ↥(framesOn o S)), IsPlaneTurn ((frameIncl o S).comp δ) ∧
        s.RepresentsLoop δ) ∧
      ∀ g, FundamentalGroup.map (footOn o S) p₀ g = 1 → g = 1 ∨ g = s := by
  let em := Manifold.OrientedFrameBundle.otherHomeomorph (o := o) hE
  let e := em.symm p₀.1
  have hfib : ∀ A, Canon.PositiveFrames.foot o.toOther 4
      (em (Manifold.OrientedFrameBundle.frameOfMatrix e A)) ∈ S := fun A => by
    rw [← proj_otherHomeomorph_symm hE]
    show Manifold.OrientedFrameBundle.proj (em.symm (em _)) ∈ S
    rw [em.symm_apply_apply]
    exact p₀.2
  let Φ : C(↥(Matrix.DetPos (Fin (finrank ℝ E))), ↥(framesOn o S)) :=
    ⟨fun A => ⟨em (Manifold.OrientedFrameBundle.frameOfMatrix e A), hfib A⟩,
      (em.continuous.comp (Manifold.OrientedFrameBundle.frameOfMatrix e).continuous).subtype_mk _⟩
  have h1 : Φ 1 = p₀ := Subtype.ext (by
    show em (Manifold.OrientedFrameBundle.frameOfMatrix e 1) = p₀.1
    rw [Manifold.OrientedFrameBundle.frameOfMatrix_one, em.apply_symm_apply])
  let a : Fin (finrank ℝ E) := ⟨0, by omega⟩
  let b : Fin (finrank ℝ E) := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  have hall : ∀ i j (h : i ≠ j), Matrix.rotationClass i j h = Matrix.rotationClass a b hab :=
    fun i j h => by
      obtain ⟨g, hg, hconj⟩ := Matrix.exists_detPos_planeRotation_mul (by omega) h
      exact rotationClass_eq_of_conj h hab hg hconj
  set r := Matrix.rotationClass a b hab
  have hrr : r * r = 1 := mul_eq_one_iff_eq_inv.2
    ((hall b a hab.symm).symm.trans (rotationClass_swap hab))
  refine ⟨FundamentalGroup.mapOfEq Φ h1 r, by rw [← map_mul, hrr, map_one],
    ⟨Φ.comp (Matrix.rotationLoop a b hab), ?_, ?_⟩, fun g hg => ?_⟩
  · refine (Manifold.SpinStructureB.isPlaneTurn_iff hE (by norm_num) _).2
      ⟨e, ContinuousMap.ext fun z => congrArg em ?_⟩
    exact Manifold.OrientedFrameBundle.frameOfMatrix_rotationLoop e a b hab z
  · have h0 : p₀ = (Φ.comp (Matrix.rotationLoop a b hab)) 1 :=
      h1.symm.trans (congrArg Φ (Matrix.rotationLoop_one a b hab).symm)
    convert FundamentalGroup.representsLoop_cast_circleLoop
      (Φ.comp (Matrix.rotationLoop a b hab)) h0 using 1
    rw [FundamentalGroup.mapOfEq_apply]
    change (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk _) Φ).cast _ _ =
      Path.Homotopic.Quotient.mk _
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    rfl
  obtain ⟨ℓ, hℓ, rfl⟩ := FundamentalGroup.exists_path_fiber_of_map_eq_one (footOn o S)
    (exists_transport_framesOn hE) p₀ g hg
  have hem : Continuous fun p : ↥(framesOn o S) => em.symm p.1 :=
    em.symm.continuous.comp continuous_subtype_val
  obtain ⟨μ, hμ⟩ := Manifold.OrientedFrameBundle.exists_path_frameOfMatrix_eq e (ℓ.map hem)
    fun t => congrArg Subtype.val (hℓ t)
  have h3 : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ) =
      FundamentalGroup.mapOfEq Φ h1
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ)) := by
    rw [FundamentalGroup.mapOfEq_apply]
    change Path.Homotopic.Quotient.mk ℓ =
      (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk μ) Φ).cast _ _
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    congr 1
    refine Path.ext (funext fun t => Subtype.ext ?_)
    show (ℓ t).1 = em (Manifold.OrientedFrameBundle.frameOfMatrix e (μ t))
    rw [hμ]
    exact (em.apply_symm_apply _).symm
  suffices hmem : ∀ m, m = 1 ∨ m = r by
    rcases hmem (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ)) with hm | hm
    · exact Or.inl (by rw [h3, hm, map_one])
    · exact Or.inr (by rw [h3, hm])
  intro m
  have hm : m ∈ Subgroup.closure (Set.range
      fun q : {q : Fin (finrank ℝ E) × Fin (finrank ℝ E) // q.1 ≠ q.2} =>
        Matrix.rotationClass q.1.1 q.1.2 q.2) := by
    rw [Matrix.DetPos.closure_rotationClass]
    exact Subgroup.mem_top m
  induction hm using Subgroup.closure_induction with
  | mem x hx => obtain ⟨q, rfl⟩ := hx; exact Or.inr (hall _ _ q.2)
  | one => exact Or.inl rfl
  | mul x y _ _ hx hy =>
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    exacts [Or.inl (one_mul 1), Or.inr (one_mul r), Or.inr (mul_one r), Or.inl hrr]
  | inv x _ hx =>
    rcases hx with rfl | rfl
    exacts [Or.inl inv_one, Or.inr (inv_eq_of_mul_eq_one_right hrr)]

/-- **Closed curves of frames over contractible ones** are contractible among the frames over the
set or homotopic there to a turn. -/
theorem nullhomotopic_or_isPlaneTurn (hE : finrank ℝ E = 4) {γ : C(Circle, ↥(framesOn o S))}
    (h : ((footOn o S).comp γ).Nullhomotopic) :
    γ.Nullhomotopic ∨ ∃ δ : C(Circle, ↥(framesOn o S)),
      IsPlaneTurn ((frameIncl o S).comp δ) ∧ γ.Homotopic δ := by
  obtain ⟨s, -, ⟨δ, hδ, hs⟩, hgen⟩ := exists_turnClass hE (γ 1)
  have hg := FundamentalGroup.representsLoop_cast_circleLoop γ rfl
  rcases hgen _ ((hg.map (footOn o S)).eq_one_iff_nullhomotopic.2 h) with h1 | h1
  · exact .inl (hg.eq_one_iff_nullhomotopic.1 h1)
  · exact .inr ⟨δ, hδ, hg.homotopic (h1 ▸ hs)⟩

end HandleCalculus.Wall

end
