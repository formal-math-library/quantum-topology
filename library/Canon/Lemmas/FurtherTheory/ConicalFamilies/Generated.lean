/-
Singular manifolds glued from basics are second countable.
-/
import Canon.Lemmas.Topology.Conical.Generation.Cover
import Canon.Lemmas.Topology.Conical.SecondCountable
import Canon.Lemmas.Topology.Conical.OneStratumExamples
import Mathlib.Topology.Compactness.Paracompact

/-!
# Being glued from basics is being second countable

Images of basics are second countable, and gluings along collars and sequential unions are
countable open covers, so whatever they generate is second countable.  A second countable
singular manifold is generated in this way, and an uncountable discrete one is not.

## Main results

* `Topology.ConicallySmoothStratifiedSpace.IsGluedFromBasics.secondCountableTopology`.
* `Topology.ConicallySmoothStratifiedSpace.isGluedFromBasics_univ_iff`.
* `FurtherTheory.exists_singularManifold_not_secondCountable`: an uncountable discrete singular
  manifold.
-/

open Set TopologicalSpace

noncomputable section

namespace Topology.ConicallySmoothStratifiedSpace

variable {X : ConicallySmoothStratifiedSpace}

/-- A set covered by countably many open sets of the space which are second countable is second
countable. -/
theorem secondCountableTopology_of_open_cover {ι : Type} [Countable ι] {U : Set X.carrier}
    {V : ι → Set X.carrier} (hV : ∀ j, IsOpen (V j)) (hcov : U ⊆ ⋃ j, V j)
    (h : ∀ j, SecondCountableTopology (V j)) : SecondCountableTopology U := by
  have : ∀ j, SecondCountableTopology (Subtype.val ⁻¹' V j : Set U) := fun j =>
    (IsEmbedding.subtypeVal.restrict (t := V j) (mapsTo_preimage _ _)).secondCountableTopology
  refine secondCountableTopology_of_countable_cover
    (fun j => (hV j).preimage continuous_subtype_val) (eq_univ_of_forall fun z => ?_)
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov z.2)
  exact mem_iUnion.2 ⟨j, hj⟩

/-- Whatever is glued from basics along collars and by sequential unions is second countable. -/
theorem IsGluedFromBasics.secondCountableTopology {U : Set X.carrier}
    (h : X.IsGluedFromBasics U) : SecondCountableTopology U := by
  induction h with
  | @chart φ hφ =>
    have := X.str.compactSpace_link hφ
    have : SecondCountableTopology φ.link.carrier :=
      secondCountableTopology_of_compact φ.str.2.isCZeroStratified.exists_open_secondCountable
    have : SecondCountableTopology (OpenCone φ.link.carrier) := OpenCone.secondCountableTopology
    exact (X.str.isOpenEmbedding_map hφ).isEmbedding.toHomeomorph.symm.isEmbedding
      |>.secondCountableTopology
  | empty =>
    exact secondCountableTopology_of_open_cover (ι := PEmpty) (V := fun _ => ∅)
      (fun j => j.elim) (empty_subset _) fun j => j.elim
  | @glue U hU f hf hf' X₀ κ hκ hrange hval hm hp hc ihm ihp ihc =>
    refine secondCountableTopology_of_open_cover
      (V := fun b : Bool => cond b (U ∩ f ⁻¹' Ico (-1) 1) (U ∩ f ⁻¹' Ioc (-1) 1))
      (Bool.forall_bool.2 ⟨hp.isOpen, hm.isOpen⟩) (fun x hx => ?_)
      (Bool.forall_bool.2 ⟨ihp, ihm⟩)
    rcases eq_or_lt_of_le (hf' hx).2 with h1 | h1
    · exact mem_iUnion.2 ⟨false, hx, show f x ∈ Ioc (-1 : ℝ) 1 by rw [h1]; norm_num⟩
    · exact mem_iUnion.2 ⟨true, hx, (hf' hx).1, h1⟩
  | sequential U _ hg ih =>
    exact secondCountableTopology_of_open_cover (fun j => (hg j).isOpen) Subset.rfl ih

/-- A singular manifold is glued from basics exactly if it is second countable. -/
theorem isGluedFromBasics_univ_iff :
    X.IsGluedFromBasics univ ↔ SecondCountableTopology X.carrier :=
  ⟨fun h => have := h.secondCountableTopology
    (Homeomorph.Set.univ X.carrier).symm.isEmbedding.secondCountableTopology,
    fun _ => .of_isOpen isOpen_univ⟩

end Topology.ConicallySmoothStratifiedSpace

namespace FurtherTheory

open Topology Topology.ConicalLevel

variable (K : Type) [TopologicalSpace K] [DiscreteTopology K] [ParacompactSpace K]

/-- A discrete set with one stratum has a conically smooth atlas through its points. -/
theorem exists_discreteAtlas :
    Nonempty ((upTo 1).Atlas 1 (StratifiedSpace.oneStratum K)) := by
  let chart : K → BasicChart (upTo 1).Str (StratifiedSpace.oneStratum K) := fun k =>
    ⟨0, StratifiedSpace.empty, Conical.emptyLink₁, fun _ => k⟩
  have he : ∀ k, IsOpenEmbedding (chart k).map := fun k =>
    .of_continuous_injective_isOpenMap continuous_const
      (fun x y _ => Prod.ext (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)
        (Subsingleton.elim (α := OpenCone PEmpty) _ _))
      fun _ _ => isOpen_discrete _
  have hC : IsCZeroStratified (StratifiedSpace.oneStratum K) := by
    refine .of_openCover (ι := K) (fun _ => StratifiedSpace.oneStratum PUnit.{1})
      (fun k => ⟨⟨fun _ => k, continuous_const⟩,
        ⟨fun _ => WithUpper.toUpper PUnit.unit, continuous_const⟩, fun _ => rfl⟩)
      (fun _ => RelEmbedding.refl _) (fun _ => Topology.isCZeroStratified_oneStratum_point)
      (fun k => ?_) (fun _ _ => rfl) fun x => ⟨x, PUnit.unit, rfl⟩
    exact .of_continuous_injective_isOpenMap continuous_const
      (fun _ _ _ => Subsingleton.elim _ _) fun _ _ => isOpen_discrete _
  obtain ⟨A, -⟩ := exists_atlas_superset (A₀ := range chart) (Conical.hasRank_oneStratum _) hC (by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨k, rfl⟩
      exact inferInstanceAs (CompactSpace PEmpty)
    · rintro _ ⟨k, rfl⟩
      exact (zero_lt_one : (0 : ℕ∞) < 1)
    · rintro _ ⟨k, rfl⟩
      exact Conical.isStratifiedOpenEmbedding_of_emptyLink (he k)
        (WithUpper.toUpper PUnit.unit) fun _ => rfl
    · refine isTopologicalBasis_of_isOpen_of_nhds ?_ fun x u hx _ => ?_
      · rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
        exact isOpen_discrete _
      · exact ⟨_, mem_image_of_mem _ ⟨x, rfl⟩, ⟨(0, OpenCone.apex), rfl⟩,
          by rintro _ ⟨y, rfl⟩; exact hx⟩
    · rintro _ ⟨k, rfl⟩ _ ⟨k', rfl⟩ g hg
      refine Conical.isSmoothOpenEmbedding_emptyLink ?_ (fun _ => 0) (fun _ => 0)
        (fun _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _) contDiff_const
        (fun _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _) contDiffOn_const
      refine IsOpenEmbedding.of_comp g (he k') ?_
      rw [hg]
      exact he k)
  exact ⟨A⟩

/-- There is a singular manifold which is not second countable: uncountably many points. -/
theorem exists_singularManifold_not_secondCountable :
    ∃ X : ConicallySmoothStratifiedSpace, ¬ SecondCountableTopology X.carrier := by
  let _ : TopologicalSpace (Set ℕ) := ⊥
  have : DiscreteTopology (Set ℕ) := ⟨rfl⟩
  have : ParacompactSpace (Set ℕ) :=
    ⟨fun α s _ hs => ⟨Set ℕ, fun a => {a}, fun a => isOpen_discrete _,
      eq_univ_of_forall fun a => mem_iUnion.2 ⟨a, rfl⟩,
      fun a => ⟨{a}, (isOpen_discrete _).mem_nhds rfl, (finite_singleton a).subset
        fun b ⟨_, hb, hc⟩ => (Set.mem_singleton_iff.1 hb).symm.trans hc⟩,
      fun a => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 (hs.symm ▸ mem_univ a)
        exact ⟨i, singleton_subset_iff.2 hi⟩⟩⟩
  refine ⟨⟨_, 1, (exists_discreteAtlas (Set ℕ)).some⟩, fun h => ?_⟩
  have : SecondCountableTopology (Set ℕ) := h
  have : Countable (Set ℕ) := countable_of_Lindelof_of_discrete
  exact Function.cantor_injective
      (fun s : Set ℕ => (Countable.exists_injective_nat (Set ℕ)).choose s)
    (Countable.exists_injective_nat (Set ℕ)).choose_spec

end FurtherTheory

end
