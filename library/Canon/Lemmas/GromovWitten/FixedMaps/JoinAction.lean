/-
The circle on the obstructions of the fixed maps with boundary.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.BorderedSections
import Canon.Lemmas.GromovWitten.FixedMaps.PolarAction

/-!
# The circle on the obstructions of a map with discs

Let `u : (Σ, ∂Σ) → (X, L)` be a map to the resolved conifold and the brane of a torus knot that
consists of a closed stable map, whose domain is put together along a numbered graph, and of
invariant discs.  The obstructions of `u` are the group `H¹` of a cover of `Σ` by two open sets.
The circle fixes `u` and acts on them.

## Main definition

* `GromovWitten.FixedMaps.joinObstructionGenerator`: the derivative of this action.
-/

open Complex Filter Metric RiemannSurface Set Topology
open Canon.Models.RiemannSphereOnePoint GromovWitten.TorusKnotBrane FurtherNotions.TorusKnotBrane

attribute [local instance] sphereChartedSpace

noncomputable section

namespace GromovWitten.FixedMaps

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}
  {A : AssembledMap Γ m}

/-- The generator of the circle on the sections with poles over the closed part. -/
def polarGenerator (P Q : ℕ) {R : Set A.map.curve.carrier} (hR : R.Finite)
    (hn : Disjoint (branches A.map.curve.node) R) :
    Module.End ℝ (∀ i, polarSections A.map.curve.node A.map.toFun (lineDegree i) R) :=
  LinearMap.pi fun i => (I • polarAction A.map.mdifferentiable hR hn (A.isTorusField (-(P + Q)))
    (braneWeights P Q 1 i) (lineDegree i)).restrictScalars ℝ ∘ₗ LinearMap.proj i

theorem NodeCover.finite_union {F : StableMap g (h + n) d} (C : NodeCover F) :
    (C.fst ∪ C.snd : Set F.curve.carrier).Finite :=
  C.fst.finite_toSet.union C.snd.finite_toSet

theorem NodeCover.disjoint_union {F : StableMap g (h + n) d} (C : NodeCover F) :
    Disjoint (branches F.curve.node) (C.fst ∪ C.snd : Set F.curve.carrier) :=
  disjoint_union_right.2 ⟨C.disjoint_fst, C.disjoint_snd⟩

/-- The generator of the circle on the sections over the intersection of the two open sets. -/
def overlapGenerator (C : NodeCover A.map) (P Q : ℕ) (μ : Fin h → ℕ) :
    Module.End ℝ (OverlapSections C) :=
  LinearMap.prodMap (polarGenerator P Q C.finite_union C.disjoint_union)
    (LinearMap.pi fun j => (μ j : ℝ)⁻¹ • discGenerator P Q (μ j) ∘ₗ LinearMap.proj j)

theorem polarGenerator_apply_of_mem (P Q : ℕ) {R : Set A.map.curve.carrier} (hR : R.Finite)
    (hn : Disjoint (branches A.map.curve.node) R)
    (v : ∀ i, polarSections A.map.curve.node A.map.toFun (lineDegree i) R) (i : Fin 3) (b : Bool)
    {y : A.map.curve.carrier} (hy : y ∈ R) : (polarGenerator P Q hR hn v i).1 b y = 0 :=
  (congrArg (I * ·) (polarAction_apply_of_mem A.map.mdifferentiable hR hn (A.isTorusField _) _ (v i)
    b hy)).trans (mul_zero I)

/-- The generator on the value of a section at a special point of the domain. -/
theorem polarGenerator_special (P Q : ℕ) {R : Set A.map.curve.carrier} (hR : R.Finite)
    (hn : Disjoint (branches A.map.curve.node) R)
    (v : ∀ i, polarSections A.map.curve.node A.map.toFun (lineDegree i) R) (i : Fin 3)
    {y : A.map.curve.carrier} (hy : y ∈ A.map.curve.specialSet) (hyR : y ∉ R) :
    (polarGenerator P Q hR hn v i).1 false y = I * (braneWeights P Q 1 i * (v i).1 false y) := by
  refine congrArg (I * ·) ?_
  by_cases hb : A.map.toFun y = framePole false
  · refine (((Subtype.prop (polarAction A.map.mdifferentiable hR hn (A.isTorusField (-(P + Q)))
      (braneWeights P Q 1 i) (lineDegree i) (v i))).1 false y).2 hb).trans ?_
    rw [((v i).2.1 false y).2 hb, mul_zero]
  · refine (polarAction_apply A.map.mdifferentiable hR hn (A.isTorusField (-(P + Q))) _ (v i) hyR
      hb).trans ?_
    have h : fieldDerivative (A.torusField (-(P + Q))) ((v i).1 false) y = 0 :=
      mul_eq_zero_of_left ((A.isRotation _).mem.2 y hy) _
    exact (congrArg (_ - ·) h).trans (sub_zero _)

variable {P Q : ℕ} {μ : Fin h → ℕ} (hP : 0 < P) (hQ : 0 < Q) (hμ : ∀ j, 0 < μ j) (ε : ℝ)

/-- The values of the generator do not depend on the poles that are allowed. -/
theorem polarGenerator_sub_mem {R T : Set A.map.curve.carrier} (hR : R.Finite)
    (hn : Disjoint (branches A.map.curve.node) R) (hT : T.Finite)
    (hn' : Disjoint (branches A.map.curve.node) T) (hTR : T ⊆ R)
    (v : ∀ i, polarSections A.map.curve.node A.map.toFun (lineDegree i) T) (i : Fin 3) :
    (polarGenerator P Q hR hn (fun i => ⟨v i, polarSections_mono hTR (v i).2⟩) i).1 -
      (polarGenerator P Q hT hn' v i).1 ∈
        polarSections A.map.curve.node A.map.toFun (lineDegree i) (R \ T) := by
  refine mem_polarSections_congr A.map.mdifferentiable.continuous hR.sdiff.isClosed
    (Submodule.sub_mem _ (Subtype.prop _) (polarSections_mono hTR (Subtype.prop _)))
    (Submodule.zero_mem _) fun b y hy hb => ?_
  refine sub_eq_zero.2 ?_
  by_cases hyR : y ∈ R
  · exact (polarGenerator_apply_of_mem P Q hR hn _ i b hyR).trans
      (polarGenerator_apply_of_mem P Q hT hn' v i b (not_not.1 fun h => hy ⟨hyR, h⟩)).symm
  · have hd := A.map.mdifferentiable
    have hξ := A.isTorusField (-(P + Q))
    exact congrArg (I * ·) ((polarAction_apply hd hR hn hξ _ ⟨v i, polarSections_mono hTR (v i).2⟩
      hyR hb).trans (polarAction_apply hd hT hn' hξ _ (v i) (fun h => hyR (hTR h)) hb).symm)

variable (C : NodeCover A.map)

include hμ in
theorem overlapGenerator_mem_of_inner {p : OverlapSections C} (hp : p ∈ innerSections C) :
    overlapGenerator C P Q μ p ∈ innerSections C ⊔ outerSections C P Q ε μ := by
  set v : ∀ i, polarSections A.map.curve.node A.map.toFun (lineDegree i) C.fst :=
    fun i => ⟨(p.1 i).1, hp.1 i⟩
  set w := polarGenerator P Q C.fst.finite_toSet C.disjoint_fst v
  have h1 := polarGenerator_sub_mem (P := P) (Q := Q) C.finite_union C.disjoint_union
    C.fst.finite_toSet C.disjoint_fst subset_union_left v
  refine Submodule.mem_sup.2 ⟨(fun i => ⟨(w i).1, polarSections_mono subset_union_left (w i).2⟩,
    (overlapGenerator C P Q μ p).2), ⟨fun i => (w i).2, fun j => ?_⟩,
      (fun i => ⟨_, polarSections_mono sdiff_subset (h1 i)⟩, 0),
        ⟨fun i => polarSections_mono (fun x hx => hx.1.resolve_left hx.2) (h1 i),
          fun _ => Submodule.zero_mem _⟩, Prod.ext (funext fun i => Subtype.ext ?_) (add_zero _)⟩
  · obtain ⟨G, hG, hs, h2⟩ := hp.2 j
    obtain ⟨G', hG', hs', h3⟩ := exists_discGenerator_eqOn (P := P) (Q := Q) (μ := μ j) hG hs
    refine ⟨(μ j : ℝ)⁻¹ • G', hG'.const_smul _, fun z hz => congrArg ((μ j : ℝ)⁻¹ • ·) (hs' hz),
      fun i => (polarGenerator_special P Q _ _ v i (.inr ⟨_, rfl⟩)
        (Finset.disjoint_right.1 C.disjoint (C.mark_mem j))).trans ?_⟩
    have h4 : (v i).1 false (A.map.curve.mark (j.castAdd n)) = G 0 i.rev := h2 i
    have h5 : (μ j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hμ j).ne'
    rw [h4, Pi.smul_apply, Pi.smul_apply, h3, discWeight_eq, Fin.rev_rev, real_smul, ofReal_inv,
      ofReal_natCast, mul_assoc (μ j : ℂ), mul_assoc (μ j : ℂ), inv_mul_cancel_left₀ h5]
    ring
  · exact add_sub_cancel _ _

include hP hQ hμ in
theorem overlapGenerator_mem_of_outer {p : OverlapSections C} (hp : p ∈ outerSections C P Q ε μ) :
    overlapGenerator C P Q μ p ∈ innerSections C ⊔ outerSections C P Q ε μ := by
  set v : ∀ i, polarSections A.map.curve.node A.map.toFun (lineDegree i) C.snd :=
    fun i => ⟨(p.1 i).1, hp.1 i⟩
  set w := polarGenerator P Q C.snd.finite_toSet C.disjoint_snd v
  have h1 := polarGenerator_sub_mem (P := P) (Q := Q) C.finite_union C.disjoint_union
    C.snd.finite_toSet C.disjoint_snd subset_union_right v
  have h2 (i) := polarSections_mono (fun x hx => hx.1.resolve_right hx.2) (h1 i)
  choose r hr hs using fun j => exists_discGenerator_sub_mem hP hQ (hμ j) (hp.2 j)
  refine Submodule.mem_sup.2
    ⟨(fun i => ⟨_, polarSections_mono sdiff_subset (h1 i)⟩, fun j => (μ j : ℝ)⁻¹ • (r j).1),
      ⟨h2, fun j => ?_⟩, (fun i => ⟨(w i).1, polarSections_mono subset_union_right (w i).2⟩,
        fun j => (μ j : ℝ)⁻¹ • (discGenerator P Q (μ j) (p.2 j) - r j)),
          ⟨fun i => (w i).2, fun j => Submodule.smul_mem _ _ (hs j)⟩,
            Prod.ext (funext fun i => Subtype.ext (sub_add_cancel _ _)) (funext fun j => ?_)⟩
  · obtain ⟨G, hG, hrG⟩ := (r j).2
    refine ⟨(μ j : ℝ)⁻¹ • G, hG.const_smul _, fun z hz => congrArg ((μ j : ℝ)⁻¹ • ·) (hrG hz),
      fun i => ?_⟩
    have h3 : G 0 = 0 := (centreValue_eq hG hrG).symm.trans (hr j)
    rw [Pi.smul_apply, Pi.smul_apply, h3, Pi.zero_apply, smul_zero]
    exact (congrArg₂ (· - ·) (polarGenerator_apply_of_mem P Q _ _ _ i _ (.inr (C.mark_mem j)))
      (polarGenerator_apply_of_mem P Q _ _ v i _ (C.mark_mem j))).trans (sub_zero 0)
  · exact (smul_add _ _ _).symm.trans (congrArg _ (add_sub_cancel _ _))

/-- The derivative of the action of the circle on the **obstructions of a map with discs**. -/
def joinObstructionGenerator : Module.End ℝ (JoinObstructions C P Q ε μ) :=
  Submodule.mapQ _ _ (overlapGenerator C P Q μ) (sup_le
    (fun _ => overlapGenerator_mem_of_inner hμ ε C)
    fun _ => overlapGenerator_mem_of_outer hP hQ hμ ε C)

/-- The derivative of the action of the circle on the obstructions of a disc. -/
def discH1Generator {μ : ℕ} (hμ : 0 < μ) : Module.End ℝ (discH1 P Q ε μ) :=
  Submodule.mapQ _ _ (discGenerator P Q μ) (sup_le (fun _ ⟨_, hG, hs⟩ =>
      have ⟨G, hG, hs, _⟩ := exists_discGenerator_eqOn hG hs
      Submodule.mem_sup_left ⟨G, hG, hs⟩)
    fun _ hs => have ⟨r, _, hr⟩ := exists_discGenerator_sub_mem hP hQ hμ hs
      Submodule.mem_sup.2 ⟨r, r.2, _, hr, add_sub_cancel _ _⟩)

end GromovWitten.FixedMaps
