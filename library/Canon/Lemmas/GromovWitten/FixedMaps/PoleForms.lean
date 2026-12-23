/-
Differentials of a nodal curve with simple poles at given points.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.FormMap
import Canon.Lemmas.GromovWitten.Hodge.Pullback

/-!
# Differentials with simple poles at given points

The regular differentials of a nodal curve that may also have simple poles at the points of a set
`S`, with any residues.

## Main definitions

* `RiemannSurface.poleForms`: the space of these differentials.
* `RiemannSurface.poleResidues`: the residues at the points of `S`.
* `RiemannSurface.toPoleForms`: the regular differentials among them.

## Main results

* `RiemannSurface.range_toPoleForms`: they are those without residues in `S`.
-/

open Filter Set
open scoped Topology

noncomputable section

namespace RiemannSurface

variable {X κ : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {node : κ → X × X} {S : Set X}

/-- The **regular differentials of a nodal curve with poles in `S`**: differentials on the
normalisation that are holomorphic except for simple poles, at the branches of the nodes with
opposite residues, and at the points of `S` with any residues. -/
def poleForms (node : κ → X × X) (S : Set X) : Submodule ℂ (atlas ℂ X → ℂ → ℂ) where
  carrier := {θ | θ ∈ formsOn (branches node ∪ S)ᶜ ∧
    (∀ k, ∃ r, HasSimpleResidue θ (node k).1 r ∧ HasSimpleResidue θ (node k).2 (-r)) ∧
      ∀ x ∈ S, ∃ r, HasSimpleResidue θ x r}
  zero_mem' := by
    refine ⟨zero_mem _, fun k => ⟨0, ?_⟩, fun x _ => ⟨0, ?_⟩⟩ <;>
      simp only [HasSimpleResidue, Pi.zero_apply, mul_zero, neg_zero, tendsto_const_nhds_iff,
        and_self]
  add_mem' {θ η} hθ hη := by
    refine ⟨add_mem hθ.1 hη.1, fun k => ?_, fun x hx => ?_⟩
    · obtain ⟨⟨r, h₁, h₂⟩, s, h₃, h₄⟩ := And.intro (hθ.2.1 k) (hη.2.1 k)
      refine ⟨r + s, (h₁.add h₃).congr fun z => ?_, ?_⟩
      · simp only [Pi.add_apply, mul_add]
      · rw [neg_add]
        exact (h₂.add h₄).congr fun z => by simp only [Pi.add_apply, mul_add]
    · obtain ⟨⟨r, hr⟩, s, hs⟩ := And.intro (hθ.2.2 x hx) (hη.2.2 x hx)
      exact ⟨r + s, (hr.add hs).congr fun z => by simp only [Pi.add_apply, mul_add]⟩
  smul_mem' c θ hθ := by
    refine ⟨Submodule.smul_mem _ c hθ.1, fun k => ?_, fun x hx => ?_⟩
    · obtain ⟨r, h₁, h₂⟩ := hθ.2.1 k
      refine ⟨c * r, (h₁.const_mul c).congr fun z => ?_, ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm]
      · rw [← mul_neg]
        exact (h₂.const_mul c).congr fun z => by
          simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm]
    · obtain ⟨r, hr⟩ := hθ.2.2 x hx
      exact ⟨c * r, (hr.const_mul c).congr fun z => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm]⟩

variable (node S) in
/-- The **residues** at the points of `S`. -/
def poleResidues : poleForms node S →ₗ[ℂ] S → ℂ where
  toFun θ x := (θ.2.2.2 x x.2).choose
  map_add' θ η := funext fun x => ((θ + η).2.2.2 x x.2).choose_spec.unique
    (((θ.2.2.2 x x.2).choose_spec.add (η.2.2.2 x x.2).choose_spec).congr fun z => by
      simp [mul_add])
  map_smul' c θ := funext fun x => ((c • θ).2.2.2 x x.2).choose_spec.unique
    (((θ.2.2.2 x x.2).choose_spec.const_mul c).congr fun z => by simp [mul_left_comm])

theorem hasSimpleResidue_poleResidues (θ : poleForms node S) (x : S) :
    HasSimpleResidue (θ : atlas ℂ X → ℂ → ℂ) x (poleResidues node S θ x) :=
  (θ.2.2.2 x x.2).choose_spec

variable [RiemannSurface X] [Finite κ]

variable (node) in
/-- **The regular differentials** among those with poles in `S`: they are set to `0` at the points
of `S`. -/
def toPoleForms (hS : S.Finite) : regularOneForms node →ₗ[ℂ] poleForms node S where
  toFun θ := ⟨fun e => (e.1.symm ⁻¹' (branches node ∪ S)ᶜ).indicator (θ.1 e),
    indicator_mem_formsOn θ.2.1 (compl_subset_compl.2 subset_union_left), by
      have hfin : (branches node ∪ S).Finite :=
        ((finite_range _).union (finite_range _)).union hS
      have hr : ∀ {x r}, HasSimpleResidue θ.1 x r → HasSimpleResidue
          (fun e => (e.1.symm ⁻¹' (branches node ∪ S)ᶜ).indicator (θ.1 e)) x r := fun {x r} hr =>
        hasSimpleResidue_congr hfin (fun e z _ hzS => indicator_of_mem (by exact hzS) _) hr
      exact ⟨fun k => (θ.2.2 k).imp fun r h => ⟨hr h.1, hr h.2⟩, fun x _ =>
        (exists_hasSimpleResidue θ.2 x).imp fun r h => hr h⟩⟩
  map_add' θ η := Subtype.ext (funext fun e => indicator_add _ _ _)
  map_smul' c θ := Subtype.ext (funext fun e => indicator_const_smul _ c _)

theorem toPoleForms_apply (hS : S.Finite) (θ : regularOneForms node) {e : atlas ℂ X} {z : ℂ}
    (hz : e.1.symm z ∉ branches node ∪ S) :
    (toPoleForms node hS θ : atlas ℂ X → ℂ → ℂ) e z = (θ : atlas ℂ X → ℂ → ℂ) e z :=
  indicator_of_mem (s := e.1.symm ⁻¹' (branches node ∪ S)ᶜ) hz _

theorem toPoleForms_injective (hS : S.Finite) : Function.Injective (toPoleForms node hS) :=
  fun θ η h => regularOneForms_ext_of_finite
    (((finite_range _).union (finite_range _)).union hS : (branches node ∪ S).Finite) fun x hx => by
      have hx' : (chartAt ℂ x).symm (chartAt ℂ x x) ∉ branches node ∪ S := by
        rwa [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
      rw [coefficient_apply, coefficient_apply,
        ← toPoleForms_apply hS θ (e := ⟨_, chart_mem_atlas ℂ x⟩) hx', h,
        toPoleForms_apply hS η (e := ⟨_, chart_mem_atlas ℂ x⟩) hx']

/-- **The differentials without residues in `S`** are the regular ones. -/
theorem range_toPoleForms (hS : S.Finite) (hd : Disjoint (branches node) S) :
    LinearMap.range (toPoleForms node hS) = LinearMap.ker (poleResidues node S) := by
  have hfin : (branches node).Finite := (finite_range _).union (finite_range _)
  refine le_antisymm ?_ fun θ hθ => ?_
  · rintro _ ⟨θ, rfl⟩
    refine LinearMap.mem_ker.2 (funext fun x => ?_)
    refine (hasSimpleResidue_poleResidues _ x).unique (hasSimpleResidue_congr (hfin.union hS)
      (fun e z _ hz => toPoleForms_apply hS θ hz)
        (hasSimpleResidue_of_notMem θ.2 fun h => disjoint_left.1 hd h x.2))
  · have hU := (hfin.union hS).isClosed.isOpen_compl
    obtain ⟨η, hη, hηθ⟩ := exists_mem_formsOn hU hfin.isClosed.isOpen_compl
      (hS.subset fun x hx => (not_not.1 hx.2).resolve_left hx.1) θ.2.1 fun x hx => by
        have h := hasSimpleResidue_poleResidues θ ⟨x, (not_not.1 hx.2).resolve_left hx.1⟩
        rwa [LinearMap.mem_ker.1 hθ] at h
    have hval : ∀ e : atlas ℂ X, ∀ z ∈ e.1.target, e.1.symm z ∉ branches node ∪ S →
        η e z = (θ : atlas ℂ X → ℂ → ℂ) e z := fun e z hz hzS =>
      hηθ e z hz hzS fun h => hzS (.inl h)
    refine ⟨⟨η, hη, fun k => (θ.2.2.1 k).imp fun r h => ⟨hasSimpleResidue_congr (hfin.union hS) hval
      h.1, hasSimpleResidue_congr (hfin.union hS) hval h.2⟩⟩, Subtype.ext ?_⟩
    funext e z
    by_cases hz : z ∈ e.1.target ∩ e.1.symm ⁻¹' (branches node ∪ S)ᶜ
    · exact (toPoleForms_apply hS _ hz.2).trans (hval e z hz.1 hz.2)
    · rw [(θ.2.1 e e).2.1 hz, ((toPoleForms node hS _).2.1 e e).2.1 hz]

end RiemannSurface
