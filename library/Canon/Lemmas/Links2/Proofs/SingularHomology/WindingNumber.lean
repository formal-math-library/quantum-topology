import Canon.Lemmas.Links2.Proofs.SingularHomology.ChainDegree
import Canon.Lemmas.Links2.SingularHomology.WindingNumber
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldDegree.Field

/-!
# Winding numbers of two-cycles and degrees of fields in space

The proofs count how often a two-cycle of space encloses a point, first for the origin and then,
after a translation, for every point.  They take the degree of a field on a two-cycle to be the
number for the origin of the image of the cycle.  These are the official winding numbers and degrees
of maps in dimension three.

A field of the proofs is a function on all of space that need not be continuous, and its degree on a
chain forgets the simplices on which it is not continuous.

## Main results

* `Published2.Links.EuclideanDegree.sphereDegree_eq`: the winding number about the origin.
* `Published2.Links.EuclideanDegree.windingNumber_eq`: the winding number about a point.
* `Published2.Links.EuclideanDegree.fieldDegree_eq`: the degree of a field on the chains of a set on
  which it is continuous.
* `Published2.Links.EuclideanDegree.exists_fieldDegree_eq`: the degree of any field on any chain.
-/

open Published2.SingularHomology Published2.Links.SingularHomology
open Canon.FieldDegree AlgebraicTopology

noncomputable section

namespace Published2.Links.EuclideanDegree

/-- The official boundary of a chain of the proofs. -/
theorem singularChainBoundary_intEquiv {X : Type} [TopologicalSpace X] {n : ℕ}
    (c : Canon.singularChains X (n + 1)) :
    singularChainBoundary X (n + 1) (intEquiv X (n + 1) c) =
      intEquiv X n (Canon.singularBoundary X n c) := by
  rw [intEquiv_boundary, ← d_int]
  rfl

/-- The official winding number is zero unless the chain is a boundary and misses the point. -/
theorem windingNumber_eq_zero_of_not {a : EuclideanSpace ℝ (Fin 3)}
    {z : Canon.singularChains (EuclideanSpace ℝ (Fin 3)) 2}
    (h : ¬((∃ c, Canon.singularBoundary _ 2 c = z) ∧ z ∈ Canon.chainsWithin {a}ᶜ 2)) :
    SingularHomology.windingNumber a (intEquiv _ _ z) = 0 := by
  refine windingNumber_eq_zero fun h1 => h ⟨?_, intEquiv_mem_subspaceChains_iff.1 h1.2⟩
  obtain ⟨c, hc⟩ := h1.1
  obtain ⟨c, rfl⟩ := (intEquiv _ _).surjective c
  exact ⟨c, (intEquiv _ _).injective ((singularChainBoundary_intEquiv c).symm.trans hc)⟩

/-- **The winding number about a point.**  For every two-chain `z` of space and every point `a` the
number of times that `z` encloses `a` in the proofs is the official winding number; both are zero
when `z` meets `a` or is not a boundary. -/
theorem windingNumber_eq (z : Canon.singularChains (EuclideanSpace ℝ (Fin 3)) 2)
    (a : EuclideanSpace ℝ (Fin 3)) :
    Canon.FieldDegree.windingNumber z a = SingularHomology.windingNumber a (intEquiv _ _ z) := by
  by_cases h : (∃ c, Canon.singularBoundary _ 2 c = z) ∧ z ∈ Canon.chainsWithin {a}ᶜ 2
  · obtain ⟨⟨c, hc⟩, hz⟩ := h
    have h1 := isCycleAway_iff.1 (isCycleAway_of_boundary hz hc)
    rw [windingNumber_eq_chainDegree hz hc, (chainDegree_eq a c).1 h1]
    refine (SingularHomology.windingNumber_eq ⟨_, h1⟩ ?_).symm
    rw [singularChainBoundary_intEquiv, hc]
  · rw [windingNumber_eq_zero_of_not h, Canon.FieldDegree.windingNumber, sphereDegree]
    split_ifs with h1
    · have ht : (translation (-a)).comp (translation a) = ContinuousMap.id _ :=
        ContinuousMap.ext fun x => by simp [translation]
      have hz : Canon.pushChain (translation (-a)) 2 (Canon.pushChain (translation a) 2 z) = z := by
        rw [← Canon.pushChain_comp, ht, Canon.pushChain_id]
      refine (chainDegree_eq 0 _).2 fun h2 =>
        h ⟨⟨Canon.pushChain (translation (-a)) 3 h1.choose, ?_⟩, ?_⟩
      · exact (Canon.pushChain_singularBoundary _ _).symm.trans
          ((congrArg _ h1.choose_spec).trans hz)
      · have h3 := Canon.isCycleAway_succ.1 (isCycleAway_iff.2 h2)
        rw [h1.choose_spec] at h3
        rw [← hz]
        refine Canon.pushChain_mem_chainsWithin (translation (-a)) (A := {0}ᶜ) (B := {a}ᶜ)
          (fun x hx h4 => hx ?_) h3
        simpa [translation] using h4
    · rfl

/-- **The winding number about the origin.**  For every two-chain of space the number of the proofs
is the official winding number about the origin; both are zero when the chain meets the origin or is
not a boundary. -/
theorem sphereDegree_eq (z : Canon.singularChains (EuclideanSpace ℝ (Fin 3)) 2) :
    sphereDegree z = SingularHomology.windingNumber 0 (intEquiv _ _ z) := by
  have h : translation 0 = ContinuousMap.id _ := ContinuousMap.ext fun x => sub_zero x
  rw [← windingNumber_eq, Canon.FieldDegree.windingNumber, h, Canon.pushChain_id]

variable {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- **The degree of a field.**  Let the field `g` be continuous on the set `E` of space.  On every
two-chain of `E` its degree is the official degree of the map `g : E → ℝ³`. -/
theorem fieldDegree_eq {E : Set (EuclideanSpace ℝ (Fin 3))} (hg : ContinuousOn g E)
    (z : Canon.singularChains E 2) :
    fieldDegree g (Canon.pushChain (Canon.subtypeInclusion E) 2 z) =
      mapDegree ⟨E.domRestrict g, hg.domRestrict⟩ (intEquiv E 2 z) := by
  rw [fieldDegree, fieldPush_eq_pushChain hg, sphereDegree_eq, intEquiv_pushChain]
  rfl

/-- A field is continuous on a closed set that carries a given chain, if it is continuous on the
simplices of the chain. -/
theorem exists_continuousOn {n : ℕ} {z : Canon.singularChains (EuclideanSpace ℝ (Fin 3)) n}
    (hz : z ∈ Canon.chainsOf fun σ : Canon.SingularSimplex _ n => Continuous (g ∘ σ)) :
    ∃ E, IsClosed E ∧ ContinuousOn g E ∧ z ∈ Canon.chainsWithin E n := by
  refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨σ, hσ, rfl⟩
    refine ⟨Set.range σ, (isCompact_range σ.continuous).isClosed, ?_,
      Canon.toChain_mem_chainsOf subset_rfl⟩
    have h : Continuous (Set.rangeFactorization σ) := σ.continuous.subtype_mk _
    exact continuousOn_iff_continuous_domRestrict.2 ((h.isClosedMap.isQuotientMap h
      Set.rangeFactorization_surjective).continuous_iff.2 hσ)
  · exact ⟨∅, isClosed_empty, continuousOn_empty g, zero_mem _⟩
  · rintro z w - - ⟨E, hE, hgE, hz⟩ ⟨F, hF, hgF, hw⟩
    exact ⟨E ∪ F, hE.union hF, hgE.union_of_isClosed hgF hE hF,
      add_mem (Canon.chainsWithin_mono Set.subset_union_left hz)
        (Canon.chainsWithin_mono Set.subset_union_right hw)⟩
  · rintro z - ⟨E, hE, hgE, hz⟩
    exact ⟨E, hE, hgE, neg_mem hz⟩

/-- **The degree of any field on any chain.**  Let `g` be a field and `z` a two-chain of space.
Leave out of `z` the simplices on which `g` is not continuous.  The rest is a chain of a set on
which `g` is continuous, and its official degree is the degree of `g` on `z`. -/
theorem exists_fieldDegree_eq (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (z : Canon.singularChains (EuclideanSpace ℝ (Fin 3)) 2) :
    ∃ (E : Set (EuclideanSpace ℝ (Fin 3))) (hg : ContinuousOn g E) (c : Canon.singularChains E 2),
      z - Canon.pushChain (Canon.subtypeInclusion E) 2 c ∈
        Canon.chainsOf (fun σ : Canon.SingularSimplex _ 2 => ¬Continuous (g ∘ σ)) ∧
      fieldDegree g z = mapDegree ⟨E.domRestrict g, hg.domRestrict⟩ (intEquiv E 2 c) := by
  have hz : z ∈ Canon.chainsOf (fun σ : Canon.SingularSimplex _ 2 => Continuous (g ∘ σ)) ⊔
      Canon.chainsOf (fun σ : Canon.SingularSimplex _ 2 => ¬Continuous (g ∘ σ)) := by
    have ht : z ∈ Canon.chainsOf (fun _ : Canon.SingularSimplex _ 2 => True) := by
      rw [Canon.chainsOf_true]
      trivial
    refine Canon.chainsOf_le (fun σ _ => ?_) ht
    by_cases h : Continuous (g ∘ σ)
    · exact AddSubgroup.mem_sup_left (Canon.toChain_mem_chainsOf h)
    · exact AddSubgroup.mem_sup_right (Canon.toChain_mem_chainsOf h)
  rw [AddSubgroup.mem_sup] at hz
  obtain ⟨z₁, hz₁, w, hw, h⟩ := hz
  obtain ⟨E, -, hg, hE⟩ := exists_continuousOn hz₁
  obtain ⟨c, hc⟩ := Canon.exists_pushChain_eq hE
  refine ⟨E, hg, c, ?_, ?_⟩
  · rwa [hc, ← h, add_sub_cancel_left]
  · have hw0 : fieldPush g 2 w = 0 := by
      refine Canon.chainsOf_le (H := (fieldPush g 2).ker) (fun σ hσ => ?_) hw
      rw [AddMonoidHom.mem_ker, fieldPush, Canon.evalChain_toChain, dif_neg hσ]
    rw [← fieldDegree_eq hg, hc, fieldDegree, fieldDegree, ← h, map_add, hw0, add_zero]

end Published2.Links.EuclideanDegree
