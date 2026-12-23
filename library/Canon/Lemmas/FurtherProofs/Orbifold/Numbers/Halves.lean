/-
The even and odd sections over the quotient of a manifold by an involution.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.SmoothSection
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Local
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Push
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.SmoothSection

/-!
# Even and odd sections

The sections over the quotient of a closed manifold by finitely many moves are the sections over the
manifold which are constant on the fibres. If there is one move besides the identity, a section over
the manifold is the sum of an even and an odd one.

## Main definitions

* `FurtherProofs.Orbifold.SmoothSection.pull`: the section over the manifold.
* `FurtherProofs.Orbifold.SmoothSection.moved`: its composites with moves.

## Main results

* `FurtherProofs.Orbifold.SmoothSection.norm_pull`: its norm.
* `FurtherProofs.Orbifold.SmoothSection.exists_pull_eq`: the sections that are constant on the
  fibres.
* `FurtherProofs.Orbifold.SmoothSection.exists_eq_add`: even and odd sections.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [CompactSpace X] [OrbifoldSpace I X]
  [CompactSpace (Cover I X)] {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {s : Finset (Move I X)}

/-- A smooth section over an orbifold as one over the manifold. -/
def SmoothSection.pull (F : MetricBundle T V) :
    SmoothSection F →ₗ[ℝ] InstantonKnot.SmoothSection F.cover where
  toFun u := .mk F.cover (u ∘ proj) u.isSmooth
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The norm on the manifold. -/
theorem SmoothSection.norm_pull (hs : IsUniformized (univ : Set (Cover I X)) s)
    (u : SmoothSection F) : ‖pull F u‖ ^ 2 = s.card * ‖u‖ ^ 2 := by
  borelize X
  have h1 : proj '' (univ : Set (Cover I X)) = univ :=
    image_univ.trans (Function.Surjective.range_eq fun x => ⟨lift x, proj_lift x⟩)
  have h2 := T.setIntegral_comp_proj hs (g := fun x => ⟪u x, u x⟫)
    (u.isSmooth.contMDiff_inner u.isSmooth).continuous.aestronglyMeasurable
  rw [h1, setIntegral_univ, setIntegral_univ] at h2
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_def,
    InstantonKnot.SmoothSection.inner_def]
  exact h2

/-- **The sections over a quotient** are the sections over the manifold which are constant on the
fibres. -/
theorem SmoothSection.exists_pull_eq (hs : IsUniformized (univ : Set (Cover I X)) s)
    {u : InstantonKnot.SmoothSection F.cover}
    (hu : ∀ m ∈ s, ∀ y ∈ regular, u (move m y) = u y) : ∃ v, pull F v = u := by
  have h {y z : Cover I X} (hyz : proj y = proj z) : u y = u z := by
    refine F.eq_of_proj_eq isOpen_univ (fun w _ => u.isSmooth.isSmoothAt w) (fun w hw z _ hwz => ?_)
      (mem_univ y) (mem_univ z) hyz
    obtain ⟨m, hm, rfl⟩ := hs.surjOn (mem_univ w) ⟨mem_univ z, hwz.symm⟩
    exact (hu m hm w hw.2).symm
  have h1 : (fun x => u (lift x)) ∘ proj = u := funext fun y => h (proj_lift _)
  exact ⟨.mk F (fun x => u (lift x)) (by rw [MetricBundle.IsSmooth, h1]; exact u.isSmooth),
    DFunLike.coe_injective h1⟩

/-- The composite of a section over the manifold with a move that is defined everywhere. -/
def SmoothSection.moved {m : Move I X} (hm : (move m).source = univ)
    (u : InstantonKnot.SmoothSection F.cover) : InstantonKnot.SmoothSection F.cover :=
  .mk F.cover (F.along m u) (InstantonKnot.MetricBundle.isSmooth_iff.2 fun y =>
    F.isSmoothAt_along (u.isSmooth.isSmoothAt _) (hm.symm ▸ mem_univ y))

omit [CompactSpace X] [CompactSpace (Cover I X)] in
theorem SmoothSection.moved_apply {m : Move I X} (hm : (move m).source = univ)
    (u : InstantonKnot.SmoothSection F.cover) {y : Cover I X} (hy : y ∈ regular) :
    moved hm u y = u (move m y) :=
  F.along_eq ⟨hm.symm ▸ mem_univ y, .inl hy⟩

/-- **Even and odd sections** over the quotient by an involution: each section is the sum of an
even one and the image of an even one under a map which changes the parity. -/
theorem SmoothSection.exists_eq_add (hs : IsUniformized (univ : Set (Cover I X)) s) {e m : Move I X}
    (he : ∀ y, move e y = y) (hem : ∀ k ∈ s, k = e ∨ k = m) (hm : (move m).source = univ)
    (hmm : ∀ y, move m (move m y) = y)
    {W : InstantonKnot.SmoothSection F.cover ≃ₗᵢ[ℝ] InstantonKnot.SmoothSection F.cover}
    (hW : ∀ u, (∀ y ∈ regular, W u (move m y) = -W u y) → ∀ y ∈ regular, u (move m y) = u y)
    (u : InstantonKnot.SmoothSection F.cover) : ∃ a b, u = pull F a + W (pull F b) := by
  let u' := moved hm u
  have h1 {y : Cover I X} (hy : y ∈ regular) : u' y = u (move m y) := moved_apply hm u hy
  have h2 {y : Cover I X} (hy : y ∈ regular) : u' (move m y) = u y := by
    rw [h1 ((move_mem_regular_iff m (hm.symm ▸ mem_univ y)).2 hy), hmm]
  have hp {w : InstantonKnot.SmoothSection F.cover} (hw : ∀ y ∈ regular, w (move m y) = w y) :
      ∃ v, pull F v = w := exists_pull_eq hs fun k hk y hy => by
    obtain rfl | rfl := hem k hk
    exacts [congrArg w (he y), hw y hy]
  obtain ⟨a, ha⟩ := hp (w := (2⁻¹ : ℝ) • (u + u')) fun y hy => by
    simp [h1 hy, h2 hy, add_comm]
  obtain ⟨b, hb⟩ := hp (w := W.symm ((2⁻¹ : ℝ) • (u - u'))) <| hW _ fun y hy => by
    simp [h1 hy, h2 hy, ← smul_neg]
  refine ⟨a, b, ?_⟩
  rw [ha, hb, W.apply_symm_apply, ← smul_add, add_add_sub_cancel, ← two_smul ℝ u, smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul]

end FurtherProofs.Orbifold
