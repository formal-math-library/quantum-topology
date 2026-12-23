/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Delta.CollarCoord
import Canon.Lemmas.HQFT.StateSum.PatternIdentities
import Canon.Lemmas.StateSum.AssignSum

/-!
# Colourings of triangles

A colouring of a family of triangles has a label on every side, of a given degree, and a state on
every triangle.  There are finitely many.

## Main definitions

* `FurtherTheorems.GraphHQFT.Colouring`: colourings of a family of triangles.
* `FurtherTheorems.GraphHQFT.Colouring.norm`: the factor of a colouring in a gluing.

## Main results

* `FurtherTheorems.GraphHQFT.sum_colouring`: a nested sum over assignments as a sum over colourings.
-/

open Function Set CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum StateSum
  FieldTheoryResults.DeltaSurface

universe w w' v₁ u₁

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {G : Type w'} [Group G] {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {Y I : Type} [TopologicalSpace Y]

/-- **A colouring of triangles** with sides of the degrees `d`: a label on every side, the same on
equal sides, and a state on every triangle. -/
@[ext]
structure Colouring (tri : I → C(stdSimplex ℝ (Fin 3), Y)) (d : I → Fin 3 → G) (R : Reps k γ) where
  /-- The label of the side opposite a vertex. -/
  label : I → Fin 3 → R.Label
  /-- The state of a triangle. -/
  state : I → ℕ
  label_mem : ∀ i m, label i m ∈ R.labelsOfDegree (d i m)
  label_eq : ∀ i m j n, tri i (sideMiddlePoint m) = tri j (sideMiddlePoint n) →
    label i m = label j n
  state_lt : ∀ i, state i < R.rank (label i 0) (label i 1) (label i 2)

namespace Colouring

variable {tri : I → C(stdSimplex ℝ (Fin 3), Y)} {d : I → Fin 3 → G} {R : Reps k γ}

instance [Finite I] : Finite (Colouring tri d R) := by
  refine Finite.of_injective (β := Σ l : ∀ i m, ↥(R.labelsOfDegree (d i m)),
    ∀ i, Fin (R.rank (l i 0) (l i 1) (l i 2)))
    (fun c => ⟨fun i m => ⟨c.label i m, c.label_mem i m⟩, fun i => ⟨c.state i, c.state_lt i⟩⟩)
    fun ⟨l, s, _, _, _⟩ ⟨l', s', _, _, _⟩ h => ?_
  obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl : l = l' := funext₂ fun i m => congrArg Subtype.val (congrFun₂ h₁ i m)
  obtain rfl : s = s' := funext fun i => congrArg Fin.val (congrFun (eq_of_heq h₂) i)
  rfl

instance [Finite I] : Fintype (Colouring tri d R) :=
  .ofFinite _

variable (c : Colouring tri d R)

/-- The middles of the sides. -/
def side (tri : I → C(stdSimplex ℝ (Fin 3), Y)) (p : I × Fin 3) : Y :=
  tri p.1 (sideMiddlePoint p.2)

variable [Fintype I] [Nonempty R.Label]

open scoped Classical in
/-- **The factor of a colouring in a gluing**: the vertices and the labels of the sides of common
triangles are counted once less. -/
def norm : k :=
  PivotalCategoryB.categoryDim k (R.S 1) ^
      (Finset.univ.image fun p : I × Fin 3 => tri p.1 (stdSimplex.vertex p.2)).card *
    (∏ y ∈ Finset.univ.image (side tri), R.weight
      (extend (side tri) (uncurry c.label) (fun _ => Classical.arbitrary R.Label) y))⁻¹

end Colouring

/-- **A nested sum over assignments as a sum over colourings.** -/
theorem sum_colouring [Finite I] {tri : I → C(stdSimplex ℝ (Fin 3), Y)} {d : I → Fin 3 → G}
    {R : Reps k γ} {M Z : Type*} [AddCommMonoid M] {E F : Finset Z} {side : I × Fin 3 → Z}
    {mid : I → Z} (hE : ∀ z, z ∈ E ↔ ∃ p, side p = z) (hF : ∀ z, z ∈ F ↔ ∃ i, mid i = z)
    (hside : ∀ p q, side p = side q ↔ Colouring.side tri p = Colouring.side tri q)
    (hmid : Injective mid) {col : Z → Finset R.Label}
    (hcol : ∀ p, col (side p) = R.labelsOfDegree (d p.1 p.2)) {st : (Z → R.Label) → Z → Finset ℕ}
    (hst : ∀ χ i, st χ (mid i) =
      Finset.range (R.rank (χ (side (i, 0))) (χ (side (i, 1))) (χ (side (i, 2)))))
    (b : Z → R.Label) (b' : Z → ℕ) (H : (Z → R.Label) → (Z → ℕ) → M) :
    (assignSum col E b fun κ => assignSum (st κ) F b' fun τ => H κ τ) =
      ∑ c : Colouring tri d R, H (extend side (uncurry c.label) b) (extend mid c.state b') := by
  classical
  have hfac : ∀ c : Colouring tri d R, (uncurry c.label).FactorsThrough side := fun c p q h =>
    c.label_eq _ _ _ _ ((hside p q).1 h)
  have hval : ∀ (f : ∀ z, z ∈ E → R.Label) {z z'}, z = z' → ∀ hz hz', f z hz = f z' hz' := by
    rintro f z _ rfl _ _
    rfl
  simp only [assignSum]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun p hp => ⟨fun i m => p.1 (side (i, m)) ((hE _).2 ⟨_, rfl⟩),
      fun i => p.2 (mid i) ((hF _).2 ⟨_, rfl⟩), fun i m => ?_, fun i m j n h => ?_, fun i => ?_⟩)
    (fun c _ => ⟨fun z _ => extend side (uncurry c.label) b z, fun z _ => extend mid c.state b' z⟩)
    (fun _ _ => Finset.mem_univ _) (fun c _ => ?_) (fun p hp => ?_) (fun c _ => ?_) fun p hp => ?_
  · exact (hcol (i, m)) ▸ Finset.mem_pi.1 (Finset.mem_sigma.1 hp).1 _ _
  · exact hval p.1 ((hside (i, m) (j, n)).2 h) _ _
  · have h := Finset.mem_pi.1 (Finset.mem_sigma.1 hp).2 (mid i) ((hF _).2 ⟨i, rfl⟩)
    rw [hst, dif_pos ((hE _).2 ⟨_, rfl⟩), dif_pos ((hE _).2 ⟨_, rfl⟩),
      dif_pos ((hE _).2 ⟨_, rfl⟩)] at h
    exact Finset.mem_range.1 h
  · refine Finset.mem_sigma.2 ⟨Finset.mem_pi.2 fun z hz => ?_, Finset.mem_pi.2 fun z hz => ?_⟩
    · obtain ⟨p, rfl⟩ := (hE z).1 hz
      dsimp only
      rw [(hfac c).extend_apply, hcol]
      exact c.label_mem _ _
    · obtain ⟨i, rfl⟩ := (hF z).1 hz
      dsimp only
      rw [hmid.extend_apply, hst, dif_pos ((hE _).2 ⟨_, rfl⟩), dif_pos ((hE _).2 ⟨_, rfl⟩),
        dif_pos ((hE _).2 ⟨_, rfl⟩), (hfac c).extend_apply, (hfac c).extend_apply,
        (hfac c).extend_apply]
      exact Finset.mem_range.2 (c.state_lt i)
  · refine Sigma.ext (funext₂ fun z hz => ?_) (heq_of_eq (funext₂ fun z hz => ?_))
    · obtain ⟨q, rfl⟩ := (hE z).1 hz
      exact (hfac _).extend_apply _ q
    · obtain ⟨i, rfl⟩ := (hF z).1 hz
      exact hmid.extend_apply _ _ i
  · exact Colouring.ext (funext₂ fun i m => (hfac c).extend_apply _ (i, m))
      (funext fun i => hmid.extend_apply _ _ i)
  · refine congrArg₂ H (funext fun z => ?_) (funext fun z => ?_)
    · by_cases hz : ∃ q, side q = z
      · obtain ⟨q, rfl⟩ := hz
        rw [dif_pos ((hE _).2 ⟨_, rfl⟩), (hfac _).extend_apply]
        rfl
      · rw [extend_apply' _ _ _ hz, dif_neg fun h => hz ((hE z).1 h)]
    · by_cases hz : ∃ i, mid i = z
      · obtain ⟨i, rfl⟩ := hz
        rw [dif_pos ((hF _).2 ⟨_, rfl⟩), hmid.extend_apply]
      · rw [extend_apply' _ _ _ hz, dif_neg fun h => hz ((hF z).1 h)]

end FurtherTheorems.GraphHQFT

end
