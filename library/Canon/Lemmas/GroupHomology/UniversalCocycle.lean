/-
The universal two-cocycle: chains of degree two modulo boundaries.
-/
import Canon.Lemmas.GroupHomology.CocycleExtension
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# The universal two-cocycle with trivial coefficients

The classes of the pairs `(g, h)` modulo the boundaries of triples are a two-cocycle through which
every other factors.  The cycles among the classes are the second homology with integer
coefficients.  Pairing a cocycle with classes is the evaluation of cohomology on homology.

## Main definitions

* `GroupHomologyTwo.boundaryHom`: the boundary of a chain of pairs.
* `GroupHomologyTwo.boundaries`: the boundaries of triples.
* `GroupHomologyTwo.universal`: the universal cocycle.
* `GroupHomologyTwo.eval`: the homomorphism of a cocycle.

## Main statements

* `GroupHomologyTwo.mk_mem_of_section`: bounding the classes of cycles by a lift of the group.
* `GroupHomologyTwo.exists_primitive_of_eval`: over a perfect group a cocycle that vanishes on
  cycles is a coboundary.
-/

open Finsupp

namespace GroupHomologyTwo

universe u v

variable {G : Type u} [Group G] {A : Type v} [AddCommGroup A]

/-- The boundary of a chain of pairs. -/
noncomputable def boundaryHom : (G × G →₀ ℤ) →+ (G →₀ ℤ) :=
  (linearCombination ℤ fun p : G × G =>
    single p.2 (1 : ℤ) - single (p.1 * p.2) 1 + single p.1 1).toAddMonoidHom

@[simp] theorem boundaryHom_single (g h : G) (n : ℤ) :
    boundaryHom (single (g, h) n) = single h n - single (g * h) n + single g n := by
  simp [boundaryHom, smul_sub]

/-- The boundary of a triple. -/
noncomputable def tripleBoundary (t : G × G × G) : G × G →₀ ℤ :=
  single (t.2.1, t.2.2) 1 - single (t.1 * t.2.1, t.2.2) 1 + single (t.1, t.2.1 * t.2.2) 1 -
    single (t.1, t.2.1) 1

variable (G) in
/-- The boundaries of degree two. -/
noncomputable def boundaries : AddSubgroup (G × G →₀ ℤ) :=
  AddSubgroup.closure (Set.range tripleBoundary)

variable (G) in
/-- The chains of pairs modulo boundaries. -/
abbrev Coeff : Type u := (G × G →₀ ℤ) ⧸ boundaries G

/-- Boundaries have no boundary. -/
theorem boundaries_le_ker : boundaries G ≤ (boundaryHom (G := G)).ker := by
  refine (AddSubgroup.closure_le _).2 ?_
  rintro _ ⟨⟨g, h, j⟩, rfl⟩
  simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, tripleBoundary, map_add, map_sub,
    boundaryHom_single, mul_assoc]
  abel

variable (G) in
/-- The universal two-cocycle. -/
noncomputable def universal : GroupTwoCocycle G (Coeff G) where
  toFun g h := QuotientAddGroup.mk (single (g, h) 1)
  map_assoc g h j := by
    rw [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add, QuotientAddGroup.eq]
    refine AddSubgroup.subset_closure ⟨(g, h, j), ?_⟩
    simp only [tripleBoundary]
    abel

@[simp] theorem universal_apply (g h : G) :
    universal G g h = QuotientAddGroup.mk (single (g, h) 1) := rfl

/-- The homomorphism of a cocycle on chains of pairs. -/
noncomputable def chainEval (c : GroupTwoCocycle G A) : (G × G →₀ ℤ) →+ A :=
  (linearCombination ℤ fun p : G × G => c p.1 p.2).toAddMonoidHom

@[simp] theorem chainEval_single (c : GroupTwoCocycle G A) (g h : G) (n : ℤ) :
    chainEval c (single (g, h) n) = n • c g h := by
  simp [chainEval]

/-- The homomorphism through which a cocycle factors. -/
noncomputable def eval (c : GroupTwoCocycle G A) : Coeff G →+ A :=
  QuotientAddGroup.lift (boundaries G) (chainEval c) <| by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨⟨g, h, j⟩, rfl⟩
    simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, tripleBoundary, map_add, map_sub,
      chainEval_single, one_smul]
    calc c h j - c (g * h) j + c g (h * j) - c g h
        = c h j + c g (h * j) - (c g h + c (g * h) j) := by abel
      _ = 0 := by rw [c.map_assoc, sub_self]

@[simp] theorem eval_mk (c : GroupTwoCocycle G A) (z : G × G →₀ ℤ) :
    eval c (QuotientAddGroup.mk z) = chainEval c z := rfl

/-- Every cocycle is the image of the universal one. -/
theorem universal_comp_eval (c : GroupTwoCocycle G A) : (universal G).comp (eval c) = c := by
  cases c
  simp [GroupTwoCocycle.comp, chainEval]

/-- The boundary on classes. -/
noncomputable def classBoundary : Coeff G →+ (G →₀ ℤ) :=
  QuotientAddGroup.lift (boundaries G) boundaryHom boundaries_le_ker

@[simp] theorem classBoundary_mk (z : G × G →₀ ℤ) :
    classBoundary (QuotientAddGroup.mk z) = boundaryHom z := rfl

/-- The homomorphism from the universal extension to chains of degree one, which is the boundary
on the kernel. -/
noncomputable def toChainsOne :
    GroupTwoCocycle.Ext (universal G) →* Multiplicative (G →₀ ℤ) where
  toFun x := Multiplicative.ofAdd (classBoundary x.val + single x.base 1)
  map_one' := by
    rw [← ofAdd_zero]
    congr 1
    simp
  map_mul' x y := by
    rw [← ofAdd_add]
    congr 1
    simp only [GroupTwoCocycle.Ext.mul_val, GroupTwoCocycle.Ext.mul_base, map_add,
      universal_apply, classBoundary_mk, boundaryHom_single]
    abel

/-- An element over one that the homomorphism to chains of degree one kills is a cycle. -/
theorem classBoundary_fiber {x : GroupTwoCocycle.Ext (universal G)} (hx : x.base = 1)
    (h : toChainsOne x = 1) : classBoundary (GroupTwoCocycle.Ext.fiber x) = 0 := by
  have h' : classBoundary x.val + single x.base 1 = 0 := h
  rw [hx] at h'
  simpa [GroupTwoCocycle.Ext.fiber] using h'

/-- **Bounding homology by a lift of the group.** If a subgroup of the universal extension maps
onto `G` and its fibre values over one lie in `Z`, the classes of cycles lie in `Z`. -/
theorem mk_mem_of_section (S : Subgroup (GroupTwoCocycle.Ext (universal G)))
    (hS : ∀ g, ∃ x ∈ S, x.base = g) (Z : AddSubgroup (Coeff G))
    (hZ : ∀ x ∈ S, x.base = 1 → GroupTwoCocycle.Ext.fiber x ∈ Z)
    {z : Coeff G} (hz : classBoundary z = 0) : z ∈ Z := by
  obtain ⟨b, hb⟩ := (universal G).exists_primitive S hS Z hZ
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective z
  set L : (G →₀ ℤ) →+ Coeff G := (linearCombination ℤ b).toAddMonoidHom with hL
  suffices h : ∀ w : G × G →₀ ℤ, (QuotientAddGroup.mk w : Coeff G) - L (boundaryHom w) ∈ Z by
    have hw := h z
    rw [show boundaryHom z = 0 from hz, map_zero, sub_zero] at hw
    exact hw
  intro w
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw =>
    have := Z.add_mem hv hw
    rw [map_add, map_add, QuotientAddGroup.mk_add]
    convert this using 1
    abel
  | single p n =>
    obtain ⟨g, h⟩ := p
    have e : (QuotientAddGroup.mk (single (g, h) n) : Coeff G) - L (boundaryHom (single (g, h) n)) =
        n • (universal G g h - (b g + b h - b (g * h))) := by
      rw [universal_apply, show single (g, h) n = n • single (g, h) (1 : ℤ) by simp,
        QuotientAddGroup.mk_zsmul, map_zsmul boundaryHom, map_zsmul L, ← zsmul_sub]
      simp only [boundaryHom_single, map_add, map_sub, hL, LinearMap.toAddMonoidHom_coe,
        linearCombination_single, one_smul]
      congr 1
      abel
    rw [e]
    exact Z.zsmul_mem (hb g h) n

/-- The boundary of pairs is onto for a perfect group. -/
theorem boundaryHom_surjective (hG : commutator G = ⊤) :
    Function.Surjective (boundaryHom (G := G)) := by
  rw [← AddMonoidHom.range_eq_top, eq_top_iff]
  let q := QuotientAddGroup.mk' (boundaryHom (G := G)).range
  let f : G →* Multiplicative ((G →₀ ℤ) ⧸ (boundaryHom (G := G)).range) :=
    MonoidHom.mk' (fun g => Multiplicative.ofAdd (q (single g 1))) fun g h => by
      rw [← ofAdd_add, ← map_add]
      refine congrArg Multiplicative.ofAdd ((QuotientAddGroup.eq).2 ⟨single (g, h) 1, ?_⟩)
      rw [boundaryHom_single]
      abel
  have hf : ∀ g, f g = 1 := fun g =>
    Abelianization.commutator_subset_ker f (hG ▸ Subgroup.mem_top g)
  rintro v -
  induction v using Finsupp.induction_linear with
  | zero => exact AddSubgroup.zero_mem _
  | add v w hv hw => exact AddSubgroup.add_mem _ hv hw
  | single g n =>
    rw [show single g n = n • single g (1 : ℤ) by simp]
    exact AddSubgroup.zsmul_mem _ ((QuotientAddGroup.eq_zero_iff _).1 (hf g)) n

/-- Over a perfect group a cocycle that vanishes on cycles is a coboundary. -/
theorem exists_primitive_of_eval (hG : commutator G = ⊤) (c : GroupTwoCocycle G A)
    (h : ∀ z : G × G →₀ ℤ, boundaryHom z = 0 → chainEval c z = 0) :
    ∃ b : G → A, ∀ g h, c g h = b g + b h - b (g * h) := by
  choose s hs using boundaryHom_surjective hG
  refine ⟨fun g => chainEval c (s (single g 1)), fun g k => ?_⟩
  have := h (single (g, k) 1 - (s (single g 1) + s (single k 1) - s (single (g * k) 1))) (by
    simp only [map_add, map_sub, boundaryHom_single, hs]
    abel)
  simp only [map_add, map_sub, chainEval_single, one_smul, sub_eq_zero] at this
  exact this

end GroupHomologyTwo
