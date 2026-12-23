/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.RepresentationClass
import Canon.Lemmas.KTheory.FHT.Trivialisation.Cocycle

/-!
# The classes of a representation and the splittings of a twisting

Two splittings of a twisting of a point differ by a character of the group.  So the classes of a
representation are those of its products with the characters, for any one splitting, and every
continuous representation has a class for each splitting.

## Main results

* `FurtherNotions.RepresentationClass.isSplitRepresentationClass_iff`: the classes of a representation.
* `FurtherNotions.RepresentationClass.exists_isClassFor`: the class for a given splitting exists.
-/

noncomputable section

open KTheory CompactOperatorBundle ContinuousLinearMap

namespace FurtherNotions.RepresentationClass

/-- A matrix representation multiplied by a character. -/
def smulRep {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι] (χ : G →* Circle)
    (V : G →* Matrix ι ι ℂ) : G →* Matrix ι ι ℂ where
  toFun g := χ g • V g
  map_one' := by rw [map_one, map_one, one_smul]
  map_mul' g g' := by rw [map_mul, map_mul, smul_mul_smul_comm]

/-- The product with a character is continuous. -/
theorem continuous_smulRep {G ι : Type*} [Group G] [TopologicalSpace G] [Fintype ι] [DecidableEq ι]
    {χ : G →* Circle} {V : G →* Matrix ι ι ℂ} (hχ : Continuous χ) (hV : Continuous V) :
    Continuous (smulRep χ V) :=
  hχ.smul hV

/-- The values of the product with a character under a linear map. -/
theorem map_smulRep {G E ι κ : Type*} [Group G] [Fintype ι] [DecidableEq ι] [AddCommGroup E]
    [Module ℂ E] (χ : G →* Circle) (V : G →* Matrix ι ι ℂ) (T : (ι → ℂ) →ₗ[ℂ] (κ → E)) (g : G)
    (v : ι → ℂ) (i : κ) :
    T ((smulRep χ V g).mulVec v) i = (χ g : ℂ) • T ((V g).mulVec v) i := by
  rw [show smulRep χ V g = (χ g : ℂ) • V g from rfl, Matrix.smul_mulVec, map_smul, Pi.smul_apply]

variable {G Z H Q : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace Z] [MulAction G Z]
  [ContinuousSMul G Z] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace Q] [MulAction G Q] {σ : CompactOperatorBundle G Z H Q} {p : Q}
  {π π' : G →* unitary (H →L[ℂ] H)}

/-- **Two splittings differ by a character**, after a change `w` of the frame. -/
theorem exists_character (hπc : ∀ v : H, Continuous fun g => (π g : H →L[ℂ] H) v)
    (hπ : ∀ g, g • p = σ.act p (π g)) {w : unitary (H →L[ℂ] H)}
    (hπc' : ∀ v : H, Continuous fun g => (π' g : H →L[ℂ] H) v)
    (hπ' : ∀ g, g • σ.act p w = σ.act (σ.act p w) (π' g)) :
    ∃ χ : G →* Circle, Continuous χ ∧ ∀ g v,
      (π g : H →L[ℂ] H) ((w : H →L[ℂ] H) v) = χ g • (w : H →L[ℂ] H) ((π' g : H →L[ℂ] H) v) := by
  obtain ⟨v, hv⟩ := exists_norm_eq H zero_le_one
  have hact : ∀ g, g • p = σ.act p (w * π' g * w⁻¹) := fun g => by
    have h := congrArg (fun q => σ.act q w⁻¹) (hπ' g)
    simp only [σ.smul_act, σ.act_mul, mul_inv_cancel, σ.act_one] at h
    exact h
  have hz : ∀ g, ∃ z : ℂ, ∀ v, (π g : H →L[ℂ] H) ((w : H →L[ℂ] H) v) =
      z • (w : H →L[ℂ] H) ((π' g : H →L[ℂ] H) v) := fun g => by
    obtain ⟨z, hz⟩ := (σ.act_eq_act_iff p _ _).1 ((hπ g).symm.trans (hact g))
    refine ⟨z, fun v => ?_⟩
    rw [hz, smul_apply]
    exact congrArg (fun u => z • (w : H →L[ℂ] H) ((π' g : H →L[ℂ] H) u)) (star_apply_apply w v)
  choose z hz using hz
  have hnorm : ∀ g, ‖(w : H →L[ℂ] H) ((π' g : H →L[ℂ] H) v)‖ = 1 := fun g => by
    rw [Unitary.norm_map, Unitary.norm_map, hv]
  have hz1 : ∀ g, ‖z g‖ = 1 := fun g => by
    have h := congrArg norm (hz g v)
    rwa [norm_smul, hnorm, mul_one, Unitary.norm_map, Unitary.norm_map, hv, eq_comm] at h
  have hzi : ∀ g, z g = inner ℂ ((w : H →L[ℂ] H) ((π' g : H →L[ℂ] H) v))
      ((π g : H →L[ℂ] H) ((w : H →L[ℂ] H) v)) := fun g => by
    rw [hz, inner_smul_right, inner_self_eq_norm_sq_to_K, hnorm]
    simp
  have hv0 : ∀ g, (w : H →L[ℂ] H) ((π' g : H →L[ℂ] H) v) ≠ 0 := fun g =>
    norm_ne_zero_iff.1 ((hnorm g).symm ▸ one_ne_zero)
  refine ⟨⟨⟨fun g => ⟨z g, mem_sphere_zero_iff_norm.2 (hz1 g)⟩, Subtype.ext ?_⟩, fun g g' =>
    Subtype.ext (smul_left_injective ℂ (hv0 (g * g')) ?_)⟩, ?_, hz⟩
  · refine smul_left_injective ℂ (hv0 1) ?_
    show z 1 • _ = (1 : ℂ) • _
    rw [← hz, one_smul, map_one, map_one]
    rfl
  · show z (g * g') • _ = (z g * z g') • _
    rw [← hz, map_mul, map_mul]
    show (π g : H →L[ℂ] H) ((π g' : H →L[ℂ] H) ((w : H →L[ℂ] H) v)) =
      (z g * z g') • (w : H →L[ℂ] H) ((π' g : H →L[ℂ] H) ((π' g' : H →L[ℂ] H) v))
    rw [hz g', map_smul, hz g, smul_smul, mul_comm]
  · exact (((w : H →L[ℂ] H).continuous.comp (hπc' v)).inner (hπc _)).congr (fun g => (hzi g).symm)
      |>.subtype_mk _

/-- The class `c` is that of an idempotent matrix whose image, at the frame `p` and with the action
`ρ ⊗ π`, is isomorphic to `V`. -/
def IsClassFor (σ : CompactOperatorBundle G Z H Q) (p : Q) (π : G →* unitary (H →L[ℂ] H)) {k : ℕ}
    (V : G →* Matrix (Fin k) (Fin k) ℂ) (c : equivariantK0 σ.action) : Prop :=
  ∃ (e : EquivariantIdempotent σ.action) (T : (Fin k → ℂ) →ₗ[ℂ] (Fin e.rank → H)),
    (∀ i j, (e.matrix i j).fst = 0) ∧ c = equivariantK0.of e ∧ Function.Injective T ∧
    Set.range T = Set.range (fun (x : Fin e.rank → H) i => ∑ j, (e.matrix i j).snd.1 p (x j)) ∧
    ∀ g w i, T ((V g).mulVec w) i = ∑ j, e.rep g i j • (π g : H →L[ℂ] H) (T w j)

variable {k : ℕ} {V : G →* Matrix (Fin k) (Fin k) ℂ} {c : equivariantK0 σ.action}

/-- A representation that has a class for a splitting is continuous. -/
theorem IsClassFor.continuous (hπc : ∀ v : H, Continuous fun g => (π g : H →L[ℂ] H) v)
    (h : IsClassFor σ p π V c) : Continuous V := by
  obtain ⟨e, T, -, -, hT, -, hV⟩ := h
  have h : ∀ w, Continuous fun g => (V g).mulVec w := fun w =>
    (LinearMap.isClosedEmbedding_of_injective
      (LinearMap.ker_eq_bot.2 hT)).isEmbedding.continuous_iff.2
      (continuous_pi fun i => (continuous_finsetSum _ fun j _ =>
        (e.continuous_rep.matrix_elem i j).smul (hπc (T w j))).congr fun g => (hV g w i).symm)
  refine continuous_matrix fun i j =>
    ((continuous_apply i).comp (h (Pi.single j 1))).congr fun g => ?_
  simp

/-- A class for a splitting at the frame `p w` is, for a splitting at `p` that differs from it by a
character, a class of the product with this character. -/
theorem IsClassFor.smulRep {w : unitary (H →L[ℂ] H)} {χ : G →* Circle} (hχ : ∀ g v,
      (π g : H →L[ℂ] H) ((w : H →L[ℂ] H) v) = χ g • (w : H →L[ℂ] H) ((π' g : H →L[ℂ] H) v))
    (h : IsClassFor σ (σ.act p w) π' V c) : IsClassFor σ p π (smulRep χ V) c := by
  obtain ⟨e, T, he, rfl, hT, hr, hVT⟩ := h
  have hop : ∀ (x : Fin e.rank → H) i, ∑ j, (e.matrix i j).snd.1 (σ.act p w) (x j) =
      star (w : H →L[ℂ] H) (∑ j, (e.matrix i j).snd.1 p ((w : H →L[ℂ] H) (x j))) :=
    fun x i => by
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [(e.matrix i j).snd.2.2.2.1]; rfl
  refine ⟨e, LinearMap.pi fun i => ((w : H →L[ℂ] H) : H →ₗ[ℂ] H) ∘ₗ
    LinearMap.proj i ∘ₗ T, he, rfl, fun a b hab => hT (funext fun i => ?_), Set.ext fun y =>
    ⟨?_, ?_⟩, fun g v i => ?_⟩
  · exact (star_apply_apply w _).symm.trans
      ((congrArg (fun v => star (w : H →L[ℂ] H) v) (congrFun hab i)).trans (star_apply_apply w _))
  · rintro ⟨v, rfl⟩
    obtain ⟨x, hx⟩ := (Set.ext_iff.1 hr (T v)).1 ⟨v, rfl⟩
    refine ⟨fun j => (w : H →L[ℂ] H) (x j), funext fun i => ?_⟩
    refine Eq.trans ?_ (congrArg (w : H →L[ℂ] H) (congrFun hx i))
    exact ((congrArg (w : H →L[ℂ] H) (hop x i)).trans (apply_star_apply w _)).symm
  · rintro ⟨x, rfl⟩
    obtain ⟨v, hv⟩ := (Set.ext_iff.1 hr _).2 ⟨fun j => star (w : H →L[ℂ] H) (x j), rfl⟩
    refine ⟨v, funext fun i => ?_⟩
    refine (congrArg (w : H →L[ℂ] H) ((congrFun hv i).trans (hop _ i))).trans
      ((apply_star_apply w _).trans (Finset.sum_congr rfl fun j _ => ?_))
    rw [apply_star_apply]
  · show (w : H →L[ℂ] H) (T ((RepresentationClass.smulRep χ V g).mulVec v) i) =
      ∑ j, e.rep g i j • (π g : H →L[ℂ] H) ((w : H →L[ℂ] H) (T v j))
    rw [map_smulRep, hVT, map_smul, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hχ, map_smul, smul_comm]
    rfl

/-- A class of a representation is, for a given splitting, one of its product with a character. -/
theorem exists_isClassFor_smulRep [Subsingleton Z]
    (hπc : ∀ v : H, Continuous fun g => (π g : H →L[ℂ] H) v) (hπ : ∀ g, g • p = σ.act p (π g))
    {q : Q} (hπc' : ∀ v : H, Continuous fun g => (π' g : H →L[ℂ] H) v)
    (hπ' : ∀ g, g • q = σ.act q (π' g)) (h : IsClassFor σ q π' V c) :
    ∃ χ : G →* Circle, Continuous χ ∧ IsClassFor σ p π (smulRep χ V) c := by
  obtain ⟨w, rfl⟩ := σ.exists_act_eq p q (Subsingleton.elim _ _)
  obtain ⟨χ, hχc, hχ⟩ := exists_character hπc hπ hπc' hπ'
  exact ⟨χ, hχc, h.smulRep hχ⟩

/-- **The classes of a representation** of the group at a point with a splitting are the classes,
for this splitting, of its products with the characters of the group. -/
theorem isSplitRepresentationClass_iff [Unique Z]
    (hπc : ∀ v : H, Continuous fun g => (π g : H →L[ℂ] H) v) (hπ : ∀ g, g • p = σ.act p (π g)) :
    σ.IsSplitRepresentationClass V c ↔
      ∃ χ : G →* Circle, Continuous χ ∧ IsClassFor σ p π (smulRep χ V) c := by
  refine ⟨fun ⟨q, π', e, T, hπc', hπ', h⟩ =>
    exists_isClassFor_smulRep hπc hπ hπc' hπ' ⟨e, T, h⟩, ?_⟩
  rintro ⟨χ, hχ, e, T, he, hc, hT, hr, hVT⟩
  let π₂ : G →* unitary (H →L[ℂ] H) :=
    { toFun := fun g => circleSmul (χ g)⁻¹ (π g)
      map_one' := Subtype.ext (by simp)
      map_mul' := fun g g' => Subtype.ext (by
        simp only [coe_circleSmul, map_mul, mul_inv, Submonoid.coe_mul, smul_mul_smul_comm,
          Circle.coe_mul]) }
  refine ⟨p, π₂, e, T, fun v => ?_, fun g => (hπ g).trans
    ((σ.act_eq_act_iff p _ _).2 ⟨(χ g : ℂ), ?_⟩), he, hc, hT, hr, fun g v i => ?_⟩
  · exact hχ.inv.smul (hπc v)
  · show (π g : H →L[ℂ] H) = (χ g : ℂ) • (((χ g)⁻¹ : Circle) : ℂ) • (π g : H →L[ℂ] H)
    rw [smul_smul, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_smul]
  · have h := (map_smulRep χ V T g v i).symm.trans (hVT g v i)
    rw [← (inv_smul_eq_iff₀ (Circle.coe_ne_zero _)).2 h.symm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_comm]
    rfl

/-- **A continuous representation has a class for every splitting** of a twisting of a point. -/
theorem exists_isClassFor [IsTopologicalGroup G] [CompactSpace G] [Unique Z]
    (hπc : ∀ v : H, Continuous fun g => (π g : H →L[ℂ] H) v) (hπ : ∀ g, g • p = σ.act p (π g))
    (hV : Continuous V) : ∃ c, IsClassFor σ p π V c := by
  obtain ⟨e, T, he, hT, hr, hVT, -⟩ := exists_equivariantIdempotent hπc hπ V hV
  exact ⟨_, e, T, he, rfl, hT,
    hr.trans (congrArg Set.range (matrixOperator_idempotent e p he)).symm,
    fun g w i => (congrFun (hVT g w) i).trans (tensorAction_apply e.rep π g (T w) i)⟩

end FurtherNotions.RepresentationClass
