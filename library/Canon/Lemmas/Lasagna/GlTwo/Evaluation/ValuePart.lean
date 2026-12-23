/-
The quantum degree of the value of a coned surface between links of the sphere.
-/
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.Degree
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.SphereValue

/-!
# Degrees of values in the sphere

Seeing a section or the top level in the sphere keeps the quantum degree, so the value of a coned
surface between links of the sphere raises the degree by the characteristic of the surface cut
somewhere in its caps.

## Main results

* `CappedSystem.SphereEnds.sectClass_mem_part`, `CappedSystem.SphereEnds.topClass_mem_part`: the
  views keep the degree.
* `ConedSurface.exists_sphereValue_mem_part`: the degree of the value.
-/

open AlgebraicTopology

noncomputable section

namespace Lasagna.GlTwo

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type} [DecidableEq ι]
  {k : Type} [Field k] {A : SpaceTheory k} (B : SphereTheory A) {τ : ℝ} {K : ι → RoundLink}
  {R : RoundLink} {p : P}

namespace CappedSystem.SphereEnds

variable {X : CappedSystem P ι} (E : X.SphereEnds τ K R)

/-- The class at a height of a cap of a class in the sphere has the same quantum degree. -/
theorem sectClass_mem_part {i : ι} {q : P × ℝ} (hq : q ∈ (X.sect i).dom) {n j : ℤ}
    {x : B.space (K i) n} (hx : x ∈ B.part (K i) n j) :
    E.sectClass B hq n x ∈ A.part (X.sectLink hq) n j := by
  rw [← B.transport_part' (E.input i q) (E.input_preserves' i q hq) (X.sectLink hq).round (K i)
    (E.input_image' i q hq _ (X.isLevelLink_sectLink hq)) n j] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  rw [← B.chart_part' (X.sectLink hq) n j]
  exact ⟨y, hy, by simp [sectClass]⟩

/-- The class in the sphere of a class of the top level has the same quantum degree. -/
theorem topClass_mem_part {n j : ℤ} {x : A.space (X.link (E.isLevel' p)) n}
    (hx : x ∈ A.part (X.link (E.isLevel' p)) n j) : E.topClass B p n x ∈ B.part R n j := by
  rw [← B.chart_part'] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  rw [← B.transport_part' (E.output p) (E.output_preserves' p) (X.link (E.isLevel' p)).round R
    (E.output_image' p _ (X.isLevelLink_link (E.isLevel' p))) n j]
  exact ⟨y, hy, by simp [topClass]⟩

end CappedSystem.SphereEnds

/-- **The value raises the degree by the characteristic of the surface cut in the caps.** -/
theorem ConedSurface.exists_sphereValue_mem_part [Fintype ι] [FiniteDimensional ℝ P]
    {X : ConedSurface P ι} (E : X.toCapped.SphereEnds τ K R) (Bp : BallProduct A) (p : P)
    {r : ι → ℕ} (hr : Function.Injective r) {d : ι → ℤ} {m : ℤ} (e : ∑ i, d i = m) :
    ∃ a : ι → ℝ, (∀ i, (X.centre i p).2 < a i) ∧
      ∀ (j : ι → ℤ) (v : ∀ i, B.space (K i) (d i)), (∀ i, v i ∈ B.part (K i) (d i) (j i)) →
        E.sphereValue B Bp p r e v ∈
          B.part R m ((∑ i, j i) + eulerCharacteristic (X.cutSurface p a τ)) := by
  obtain ⟨a, t, l, ha, h⟩ := X.toCapped.exists_run (E.isLevel' p)
  refine ⟨a, fun i => (ha i).1, fun j v hv => ?_⟩
  rw [E.sphereValue_eq B Bp hr e ha v, X.toCapped.value_eq Bp ha (E.isLevel' p) hr e ha h]
  refine E.topClass_mem_part B (Submodule.smul_mem _ _ ?_)
  refine X.fold_one_mem_part Bp ha _ (fun i => ?_) h.1 h.2 h.link_fst_eq_zero _
  rw [E.sectMove_sectClass B]
  exact E.sectClass_mem_part B (ha i) (hv i)

end Lasagna.GlTwo

end
