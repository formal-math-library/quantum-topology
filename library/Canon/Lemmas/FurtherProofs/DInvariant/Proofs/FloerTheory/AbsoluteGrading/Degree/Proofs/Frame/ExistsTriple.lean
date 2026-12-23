import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Frame.Adapted
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.TriangleData

/-!
# General position of three systems

Three systems of circles pointed at one point that cross in pairs and have no common point are
read in a model whose disc lies in a round one off the standard circles.  The first is carried to
the standard system so that the base points leave the other two; one point of each circle of the
last two and the common points of these are then off the standard stems.  The maps to the second
and to the third system fix the disc, take those points as the images of the base points, and
leave the base points, the chosen points and the common points off the moved stems.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.exists_generalTriple`: general
  position of a triple. -/

open Set Function Metric Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis

open Manifold3 (circleSet)

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

namespace GradingModel

variable {n : ℕ} (M : GradingModel n)

/-- **Three crossing systems in a model**: a diffeomorphism from the model carries the standard
system to the first and, after two diffeomorphisms in general position, to the other two. -/
theorem exists_generalTriple {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {z : S} {a b c : Fin n → Circle → S} (ha : IsPointedSystem z a) (hb : IsPointedSystem z b)
    (hc : IsPointedSystem z c) (hab : Crosses a b) (hbc : Crosses b c)
    (hac : Crosses a c) (htri : circleSet a ∩ circleSet b ∩ circleSet c = ∅)
    (hround : ∃ r R : ℝ, M.IsRound r R) :
    ∃ (e : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S)
      (s u : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface),
      IsOrientationPreservingOn e univ ∧ M.IsGeneralTriple s u ∧ e M.base = z ∧
      (∀ i, range (e ∘ M.circle i) = range (a i)) ∧
      (∀ i, range (e ∘ M.movedCircle s i) = range (b i)) ∧
      ∀ i, range (e ∘ M.movedCircle (u.trans s) i) = range (c i) := by
  obtain ⟨r, R, hR⟩ := hround
  have := hb.isOfType.compactSpace
  set A := ⋃ i, range (a i)
  set B := ⋃ i, range (b i)
  set C := ⋃ i, range (c i)
  have hABC : ∀ p, p ∈ A → p ∈ B → p ∉ C := fun p h₁ h₂ h₃ =>
    notMem_empty p (htri ▸ ⟨⟨h₁, h₂⟩, h₃⟩)
  have fam : ∀ {g : Fin n → Circle → S}, IsPointedSystem z g → IsCurveFamily g := fun hg =>
    Diag.isCurveFamily_of_isSmoothEmbedding hg.isSmoothEmbedding hg.disjoint
  have fAB : (A ∩ B).Finite := finite_curves_inter (fam ha) (fam hb) hab
  have fAC : (A ∩ C).Finite := finite_curves_inter (fam ha) (fam hc) hac
  have fBC : (B ∩ C).Finite := finite_curves_inter (fam hb) (fam hc) hbc
  -- a point of each circle of the last two systems off the other systems
  have hv : ∀ j, ∃ v, b j v ∉ A ∪ C := fun j => exists_notMem_of_finite
    (hb.isSmoothEmbedding j).isEmbedding.injective
    ((fAB.union fBC).subset fun x ⟨hx, hx'⟩ => hx'.imp (fun h => ⟨h, mem_iUnion.2 ⟨j, hx⟩⟩)
      fun h => ⟨mem_iUnion.2 ⟨j, hx⟩, h⟩)
  have hw : ∀ j, ∃ w, c j w ∉ A ∪ B := fun j => exists_notMem_of_finite
    (hc.isSmoothEmbedding j).isEmbedding.injective
    ((fAC.union fBC).subset fun x ⟨hx, hx'⟩ => hx'.imp (fun h => ⟨h, mem_iUnion.2 ⟨j, hx⟩⟩)
      fun h => ⟨h, mem_iUnion.2 ⟨j, hx⟩⟩)
  choose v hv using hv
  choose w hw using hw
  have hvB : ∀ j, b j (v j) ∈ B := fun j => mem_iUnion.2 ⟨j, mem_range_self _⟩
  have hwC : ∀ j, c j (w j) ∈ C := fun j => mem_iUnion.2 ⟨j, mem_range_self _⟩
  obtain ⟨e, he, hez, hea, heP, heD, heQ⟩ := exists_carrier hR ha (B := B ∪ C)
    (hb.isClosed_iUnion.union hc.isClosed_iUnion)
    (fun h => h.elim (fun h => (mem_iUnion.1 h).elim hb.notMem)
      fun h => (mem_iUnion.1 h).elim hc.notMem)
    ((fAB.union fAC).subset (inter_union_distrib_left A B C).subset)
    (Q := range (fun j => b j (v j)) ∪ range (fun j => c j (w j)) ∪ B ∩ C)
    (((finite_range _).union (finite_range _)).union fBC)
    (union_subset (union_subset (range_subset_iff.2 fun j => Or.inl (hvB j))
      (range_subset_iff.2 fun j => Or.inr (hwC j))) fun _ h => Or.inl h.1)
    (disjoint_left.2 fun x hx h => by
      rcases hx with (⟨j, rfl⟩ | ⟨j, rfl⟩) | hx
      exacts [hv j (Or.inl h), hw j (Or.inl h), hABC x h hx.1 hx.2])
  have system : ∀ {g : Fin n → Circle → S}, IsPointedSystem z g →
      IsPointedSystem M.base fun i => e.symm ∘ g i := fun hg => by
    have h := hg.diffeomorph_comp e.symm
    rwa [← hez, e.symm_apply_apply] at h
  have carried : ∀ {g : Fin n → Circle → S} {p}, p ∈ ⋃ i, range (e.symm ∘ g i) →
      e p ∈ ⋃ i, range (g i) := fun hp => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    exact mem_iUnion.2 ⟨i, (mem_range_symm_comp e _).1 hi⟩
  have first : ∀ {i p}, p ∈ range (M.circle i) → e p ∈ A := fun {i p} hp =>
    mem_iUnion.2 ⟨i, hea i ▸ mem_image_of_mem e hp⟩
  -- the map to the second system
  obtain ⟨s, hs, hsc, hsP, hsQ⟩ := exists_mover hR (system hb)
    (fun x hx h => heD x hx (Or.inl (carried h)))
    (y := fun j => e.symm (b j (v j))) (fun j => mem_range_self (v j))
    (Q := range M.basePoint ∪ e.symm '' (range (fun j => c j (w j)) ∪ A ∩ C))
    ((finite_range _).union (((finite_range _).union fAC).image _))
    (disjoint_left.2 fun x hx h => by
      have h := carried h
      rcases hx with ⟨i, rfl⟩ | ⟨q, hq, rfl⟩
      · exact heP i (Or.inl h)
      · rw [e.apply_symm_apply] at h
        rcases hq with ⟨j, rfl⟩ | hq
        exacts [hw j (Or.inr h), hABC q hq.1 h hq.2])
    (disjoint_left.2 fun x hx h => by
      rcases hx with ⟨i, rfl⟩ | ⟨q, hq, rfl⟩
      · exact hR.notMem_circle hR.lt.le h (mem_iUnion.2 ⟨i, mem_range_self _⟩)
      · refine heD _ (roundDisc_mono ((left_lt_add_div_two.2 hR.lt).le) h) (Or.inr ?_)
        rw [e.apply_symm_apply]
        rcases hq with ⟨j, rfl⟩ | hq
        exacts [hwC j, hq.2])
  -- the map to the third system
  obtain ⟨t, ht, htc, htP, htQ⟩ := exists_mover hR (system hc)
    (fun x hx h => heD x hx (Or.inr (carried h)))
    (y := fun j => e.symm (c j (w j))) (fun j => mem_range_self (w j))
    (Q := range M.basePoint ∪ e.symm '' (range (fun j => b j (v j)) ∪ A ∩ B))
    ((finite_range _).union (((finite_range _).union fAB).image _))
    (disjoint_left.2 fun x hx h => by
      have h := carried h
      rcases hx with ⟨i, rfl⟩ | ⟨q, hq, rfl⟩
      · exact heP i (Or.inr h)
      · rw [e.apply_symm_apply] at h
        rcases hq with ⟨j, rfl⟩ | hq
        exacts [hv j (Or.inr h), hABC q hq.1 hq.2 h])
    (disjoint_left.2 fun x hx h => by
      rcases hx with ⟨i, rfl⟩ | ⟨q, hq, rfl⟩
      · exact hR.notMem_circle hR.lt.le h (mem_iUnion.2 ⟨i, mem_range_self _⟩)
      · refine heD _ (roundDisc_mono ((left_lt_add_div_two.2 hR.lt).le) h) (Or.inl ?_)
        rw [e.apply_symm_apply]
        rcases hq with ⟨j, rfl⟩ | hq
        exacts [hvB j, hq.2])
  have moved : ∀ {g : Fin n → Circle → S} {r : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface},
      (∀ i, range (M.movedCircle r i) = range (e.symm ∘ g i)) →
      (∀ i, range (e ∘ M.movedCircle r i) = range (g i)) ∧
        ∀ {i p}, p ∈ range (M.movedCircle r i) → e p ∈ ⋃ i, range (g i) := fun {g r} h =>
    ⟨fun i => by
      rw [range_comp, h, ← range_comp, ← comp_assoc,
        show ⇑e ∘ ⇑e.symm = id from funext e.apply_symm_apply, id_comp],
      fun {i p} hp => carried (mem_iUnion.2 ⟨i, h i ▸ hp⟩)⟩
  obtain ⟨hsb, inB⟩ := moved hsc
  obtain ⟨htc', inC⟩ := moved htc
  have hae : ∀ i, range (e ∘ M.circle i) = range (a i) := fun i => by rw [range_comp, hea]
  have hu : (t.trans s.symm).trans s = t := Diffeomorph.ext fun q => s.apply_symm_apply (t q)
  have firstP : ∀ i, e (M.basePoint i) ∈ A := fun i => first (mem_range_self _)
  refine ⟨e, s, t.trans s.symm, fun x _ => he x, ⟨⟨hs, isTransversePair_of_ranges ha hb hab hae hsb,
    fun i j h => ?_, fun i j h => ?_⟩, ⟨trans_mem_fixedGroup (symm_mem_fixedGroup hs) ht,
    isTransversePair_of_ranges hb hc hbc (e := s.trans e) hsb fun i => ?_,
    fun i j h => ?_, fun i j h => ?_⟩, ?_, fun i j k => ?_, fun i j k => ?_, fun i j k => ?_,
    fun i j k => ?_⟩, hez, hae, hsb, by rwa [hu]⟩
  · rcases h with h | h
    exacts [heP i (Or.inl (inB h)), hsQ _ (Or.inl (mem_range_self i)) j h]
  · rw [hsP] at h
    rcases h with h | h
    · have h := first h
      rw [e.apply_symm_apply] at h
      exact hv i (Or.inl h)
    · exact heQ _ (Or.inl (Or.inl (mem_range_self i))) (mem_iUnion.2 ⟨j, h⟩)
  · rw [← htc' i]
    congr 1
    funext x
    exact congrArg e (s.apply_symm_apply _)
  · rcases h with ⟨x, hx⟩ | ⟨x, hx⟩
    · have h' := inC (i := j) ⟨x, show t _ = s (M.basePoint i) by
        rw [← hx]
        exact (s.apply_symm_apply _).symm⟩
      rw [hsP, e.apply_symm_apply] at h'
      exact hv i (Or.inr h')
    · refine htQ _ (Or.inr (mem_image_of_mem _ (Or.inl (mem_range_self i)))) j ⟨x, ?_⟩
      show t (M.stem j x) = e.symm (b i (v i))
      rw [← hsP i, ← hx]
      exact (s.apply_symm_apply _).symm
  · have key : t (M.basePoint i) = e.symm (c i (w i)) := htP i
    rcases h with ⟨x, hx⟩ | ⟨x, hx⟩
    · have h' := inB (i := j) ⟨x, show s (M.circle j x) = t (M.basePoint i) by
        rw [hx]
        exact s.apply_symm_apply _⟩
      rw [key, e.apply_symm_apply] at h'
      exact hw i (Or.inr h')
    · refine hsQ _ (Or.inr (mem_image_of_mem _ (Or.inl (mem_range_self i)))) j ⟨x, ?_⟩
      show s (M.stem j x) = e.symm (c i (w i))
      rw [← key, hx]
      exact s.apply_symm_apply _
  · rw [hu]
    refine ⟨ht, isTransversePair_of_ranges ha hc hac hae htc', fun i j h => ?_, fun i j h => ?_⟩
    · rcases h with h | h
      exacts [heP i (Or.inr (inC h)), htQ _ (Or.inl (mem_range_self i)) j h]
    · rw [htP] at h
      rcases h with h | h
      · have h := first h
        rw [e.apply_symm_apply] at h
        exact hw i (Or.inl h)
      · exact heQ _ (Or.inl (Or.inr (mem_range_self i))) (mem_iUnion.2 ⟨j, h⟩)
  all_goals simp only [hu]; refine disjoint_left.2 fun p hp hk => ?_
  · exact hABC _ (first hp.1) (inB hp.2) (inC hk)
  · exact htQ p (Or.inr ⟨e p, Or.inr ⟨first hp.1, inB hp.2⟩, e.symm_apply_apply p⟩) k hk
  · exact hsQ p (Or.inr ⟨e p, Or.inr ⟨first hp.1, inC hp.2⟩, e.symm_apply_apply p⟩) k hk
  · refine heQ (e p) (Or.inr ⟨inB hp.1, inC hp.2⟩) (mem_iUnion.2 ⟨k, ?_⟩)
    rwa [e.symm_apply_apply]

end GradingModel

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

end
