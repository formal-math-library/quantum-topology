/-
The bundle of a glued bundled cobordism is glued from the bundles of the pieces.
-/
import Canon.AlgebraicTopology.InstantonFloer.Functor
import Canon.Lemmas.Topology.FiberBundle.PrincipalBundle

/-!
# Gluing of bundled cobordisms: the glued bundle

* `InstantonFloer.BundledCobordism.IsGluing.exists_maps`: a gluing of bundled cobordisms gives
  two injective bundle maps of the bundles of the pieces into the bundle of the glued cobordism
  whose images cover it and meet exactly in the image of the bundle of the common end.

The facts behind it:

* `PrincipalBundle.injective_of_proj_comp`: an equivariant map of principal bundles that covers
  an injective map of the bases is injective;
* `PrincipalBundle.mem_range_of_proj_mem_range`: for an equivariant map `J` that covers `j`, a
  point over a point of the range of `j` lies in the range of `J`;
* `InstantonFloer.BundledCobordism.exists_Φ_inr_eq`: a point of the bundle of a bundled
  cobordism over a point of the outgoing end comes from the bundle of that end.
-/

open MulOpposite Set
open scoped Manifold

noncomputable section

namespace PrincipalBundle

variable {G : Type*} [Group G] [TopologicalSpace G] {B B' : Type*} [TopologicalSpace B]
  [TopologicalSpace B']

/-- An equivariant map of principal bundles that covers an injective map of the bases is
injective. -/
theorem injective_of_proj_comp (P : PrincipalBundle G B) (Q : PrincipalBundle G B') {j : B → B'}
    (hj : Function.Injective j) {J : P.E → Q.E} (hproj : ∀ p, Q.proj (J p) = j (P.proj p))
    (hsmul : ∀ (g : G) p, J (op g • p) = op g • J p) : Function.Injective J := by
  intro a a' haa'
  have hbase : P.proj a = P.proj a' := hj (by rw [← hproj, ← hproj, haa'])
  obtain ⟨g, rfl⟩ := P.exists_smul_eq hbase
  rw [hsmul] at haa'
  rw [Q.eq_one_of_smul_eq haa'.symm, op_one, one_smul]

/-- For an equivariant map `J` of principal bundles that covers `j`, every point over a point
of the range of `j` lies in the range of `J`. -/
theorem mem_range_of_proj_mem_range (P : PrincipalBundle G B) (Q : PrincipalBundle G B')
    {j : B → B'} {J : P.E → Q.E} (hproj : ∀ p, Q.proj (J p) = j (P.proj p))
    (hsmul : ∀ (g : G) p, J (op g • p) = op g • J p) {p : Q.E} (hp : Q.proj p ∈ range j) :
    p ∈ range J := by
  obtain ⟨w, hw⟩ := hp
  obtain ⟨a, rfl⟩ := P.surjective_proj w
  obtain ⟨g, rfl⟩ := Q.exists_smul_eq ((hproj a).trans hw)
  exact ⟨op g • a, hsmul g a⟩

end PrincipalBundle

namespace InstantonFloer

variable {X₂ X₁ X₀ : BundledThreeManifold}

/-- A point of the bundle of a bundled cobordism that lies over a point of the outgoing end
is the image under the boundary map `Φ` of a point of the bundle of that end. -/
theorem BundledCobordism.exists_Φ_inr_eq (c : BundledCobordism X₁ X₀) {a : c.P.E} {y : X₀.Y}
    (h : c.P.proj a = c.incl (Sum.inr y)) : ∃ q : X₀.P.E, c.Φ (Sum.inr q) = a := by
  obtain ⟨q, rfl⟩ := X₀.P.surjective_proj y
  obtain ⟨g, rfl⟩ := c.P.exists_smul_eq ((c.proj_Φ (Sum.inr q)).trans h.symm)
  exact ⟨op g • q, c.Φ_smul g (Sum.inr q)⟩

/-- **The bundle of a glued cobordism is glued from the bundles of the pieces.**  If `c` is
glued from `c₁` and `c₂`, there are continuous maps `J₁` and `J₂` of the bundles of `c₁` and
`c₂` into the bundle of `c` that commute with the action of the rotation group, are injective,
cover the bundle of `c` together, and whose images meet exactly in the image of the bundle of
the common end. -/
theorem BundledCobordism.IsGluing.exists_maps {c₁ : BundledCobordism X₂ X₁}
    {c₂ : BundledCobordism X₁ X₀} {c : BundledCobordism X₂ X₀}
    (h : BundledCobordism.IsGluing c₁ c₂ c) :
    ∃ (J₁ : c₁.P.E → c.P.E) (J₂ : c₂.P.E → c.P.E), Continuous J₁ ∧ Continuous J₂ ∧
      Function.Injective J₁ ∧ Function.Injective J₂ ∧
      (∀ (g : SO3) p, J₁ (op g • p) = op g • J₁ p) ∧
      (∀ (g : SO3) p, J₂ (op g • p) = op g • J₂ p) ∧
      range J₁ ∪ range J₂ = univ ∧
      range J₁ ∩ range J₂ = range fun q : X₁.P.E => J₁ (c₁.Φ (Sum.inr q)) := by
  obtain ⟨j₁, j₂, ⟨hj₁, -, -, -, hj₂, -, -, -, hcover, hmeet, -, -, -⟩, J₁, J₂, hJ₁, hJ₂, hp₁,
    hp₂, hs₁, hs₂, -, -, hΦ⟩ := h
  refine ⟨J₁, J₂, hJ₁, hJ₂, c₁.P.injective_of_proj_comp c.P hj₁.injective hp₁ hs₁,
    c₂.P.injective_of_proj_comp c.P hj₂.injective hp₂ hs₂, hs₁, hs₂, ?_, ?_⟩
  · refine eq_univ_of_forall fun p => ?_
    have hp : c.P.proj p ∈ range j₁ ∪ range j₂ := hcover ▸ mem_univ _
    rcases hp with hp | hp
    · exact Or.inl (c₁.P.mem_range_of_proj_mem_range c.P hp₁ hs₁ hp)
    · exact Or.inr (c₂.P.mem_range_of_proj_mem_range c.P hp₂ hs₂ hp)
  · refine Subset.antisymm ?_ ?_
    · rintro p ⟨⟨a, rfl⟩, b, hb⟩
      have hmem : c.P.proj (J₁ a) ∈ range j₁ ∩ range j₂ :=
        ⟨⟨_, (hp₁ a).symm⟩, ⟨_, by rw [← hp₂ b, hb]⟩⟩
      rw [hmeet] at hmem
      obtain ⟨y, hy⟩ := hmem
      obtain ⟨q, rfl⟩ := c₁.exists_Φ_inr_eq (hj₁.injective (hy.trans (hp₁ a))).symm
      exact ⟨q, rfl⟩
    · rintro p ⟨q, rfl⟩
      exact ⟨⟨_, rfl⟩, ⟨_, (hΦ q).symm⟩⟩

end InstantonFloer
