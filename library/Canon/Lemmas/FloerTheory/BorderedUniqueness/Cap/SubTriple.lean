/-
Admissibility passes to triples made of some of the circles of a glued triple.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.ThinTriple
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.ExtraCurve
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.LeftBased
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.Multi.CrossingTransfer

/-!
# Triples of some of the circles

A multi-periodic domain of some of the circles of several families, with no point on three of the
families, is a multi-periodic domain of all the circles.  So it vanishes when it is non-negative
and the larger triple is admissible: a triple of a capped piece, left or right, is admissible as
soon as its circles are among those of an admissible triple of the glued diagram.

## Main results

* `FloerTheory.BorderedUniqueness.Cap.eq_zero_of_subfamilies`: the vanishing.
* `FloerTheory.BorderedUniqueness.Cap.isAdmissible_leftTriple`,
  `FloerTheory.BorderedUniqueness.Cap.isAdmissible_cappedTriple`: the admissibility on the pieces.
-/

open Set Function Manifold3 HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing
open FarFloer.Based (BasedDiagram)
open FarFloer.Based.Isotopy (IsDiagramFamily withTriple)
open scoped Manifold Topology

noncomputable section

namespace FloerTheory.BorderedUniqueness.Cap

section Sets

variable {S : Type*} [TopologicalSpace S] {ι : Type*} [Finite ι] {A A' E : ι → Set S} {b : Set S}
  {φ : S → ℤ}

/-- A multi-periodic domain of some of the curves is one of all of them. -/
theorem isPeriodicDomain_of_subfamilies (hA' : ∀ a, IsClosed (A' a)) (hE : ∀ a, IsClosed (E a))
    (hA : ∀ a, A a = A' a ∪ E a) (hd : ∀ a, Disjoint (A' a) (E a))
    (h3 : ∀ a a' a'', a ≠ a' → a' ≠ a'' → a ≠ a'' → A a ∩ A a' ∩ A a'' = ∅)
    (hφ : ∀ a, IsPeriodicDomain univ (A' a) (⋃ j ∈ {j | j ≠ a}, A' j) b φ) (a : ι) :
    IsPeriodicDomain univ (A a) (⋃ j ∈ {j | j ≠ a}, A j) b φ := by
  have hB' : IsClosed (⋃ j ∈ {j | j ≠ a}, A' j) :=
    (Set.toFinite _).isClosed_biUnion fun j _ => hA' j
  have hEB : IsClosed (⋃ j ∈ {j | j ≠ a}, E j) :=
    (Set.toFinite _).isClosed_biUnion fun j _ => hE j
  have h1 : IsPeriodicDomain univ (A a) (⋃ j ∈ {j | j ≠ a}, A' j) b φ := by
    rw [hA a]
    exact isPeriodicDomain_union (hφ a) (hA' a) (hE a) ((hd a).symm.mono_left inter_subset_left)
  have h2 := isPeriodicDomain_union (isPeriodicDomain_swap h1) hB' hEB
    (disjoint_left.2 fun p hp hpB => by
      obtain ⟨j, hj, hpj⟩ := mem_iUnion₂.1 hp.1
      obtain ⟨k, hk, hpk⟩ := mem_iUnion₂.1 hpB
      rcases eq_or_ne j k with rfl | hjk
      · exact disjoint_left.1 (hd j) hpk hpj
      · exact (h3 j k a hjk hk hj).subset
          ⟨⟨(hA j).superset (Or.inr hpj), (hA k).superset (Or.inl hpk)⟩, hp.2⟩)
  have hset : (⋃ j ∈ {j | j ≠ a}, A' j) ∪ (⋃ j ∈ {j | j ≠ a}, E j) =
      ⋃ j ∈ {j | j ≠ a}, A j := by
    simp only [hA, iUnion_union_distrib]
  exact hset ▸ isPeriodicDomain_swap h2

/-- **Vanishing for some of the curves.**  When the non-negative multi-periodic domains of all
the curves vanish off them, so do those of some of the curves. -/
theorem eq_zero_of_subfamilies [Nonempty ι] [LocallyConnectedSpace S]
    (hA' : ∀ a, IsClosed (A' a)) (hE : ∀ a, IsClosed (E a))
    (hA : ∀ a, A a = A' a ∪ E a) (hd : ∀ a, Disjoint (A' a) (E a))
    (h3 : ∀ a a' a'', a ≠ a' → a' ≠ a'' → a ≠ a'' → A a ∩ A a' ∩ A a'' = ∅)
    (hdense : Dense (⋃ a, A a)ᶜ)
    (hzero : ∀ ψ, (∀ a, IsPeriodicDomain univ (A a) (⋃ j ∈ {j | j ≠ a}, A j) b ψ) →
      (∀ p ∉ ⋃ a, A a, 0 ≤ ψ p) → ∀ p ∉ ⋃ a, A a, ψ p = 0)
    (hφ : ∀ a, IsPeriodicDomain univ (A' a) (⋃ j ∈ {j | j ≠ a}, A' j) b φ)
    (hpos : ∀ p ∉ ⋃ a, A' a, 0 ≤ φ p) {p : S} (hp : p ∉ ⋃ a, A' a) : φ p = 0 := by
  obtain ⟨a⟩ := (inferInstance : Nonempty ι)
  have hsub : ∀ q, q ∉ ⋃ c, A c → q ∉ ⋃ c, A' c := fun q hq h => hq
    (iUnion_mono (fun c => (subset_union_left).trans (hA c).superset) h)
  have hz := hzero φ (isPeriodicDomain_of_subfamilies hA' hE hA hd h3 hφ)
    fun q hq => hpos q (hsub q hq)
  have hoff : (univ : Set S) \ (A' a ∪ ⋃ j ∈ {j | j ≠ a}, A' j) = (⋃ c, A' c)ᶜ := by
    rw [← compl_eq_univ_sdiff]
    congr 1
    ext q
    simp only [mem_union, mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · rintro (h | ⟨j, -, h⟩) <;> exact ⟨_, h⟩
    · rintro ⟨j, h⟩
      rcases eq_or_ne j a with rfl | hja
      exacts [Or.inl h, Or.inr ⟨j, hja, h⟩]
  have ho : IsOpen (⋃ c, A' c)ᶜ := (isClosed_iUnion_of_finite hA').isOpen_compl
  obtain ⟨q, hq, hqc⟩ := hdense.inter_open_nonempty _ ho.connectedComponentIn
    ⟨p, mem_connectedComponentIn hp⟩
  rw [← (hφ a).1 p (hoff.superset hp) q (hoff.symm ▸ hq)]
  exact hz q hqc

end Sets

/-- **Admissibility of fewer circles**: a multi-diagram whose circles are among the circles of
larger families, without point on three of them, is admissible when the non-negative
multi-periodic domains of the larger families that vanish at the basepoints vanish. -/
theorem isAdmissible_of_subfamilies {n m : ℕ} (N : FarFloer.Based.MultiDiagram n)
    (C : Fin n → Fin m → Circle → N.Surface) (hC : ∀ r k, IsClosed (range (C r k)))
    (hdisj : ∀ r, Pairwise fun k k' => Disjoint (range (C r k)) (range (C r k')))
    (h3 : ∀ r r' r'', r ≠ r' → r' ≠ r'' → r ≠ r'' →
      circleSet (C r) ∩ circleSet (C r') ∩ circleSet (C r'') = ∅)
    (hdense : Dense (⋃ r, circleSet (C r))ᶜ)
    (hzero : ∀ ψ, (∀ r, IsPeriodicDomain univ (circleSet (C r))
        (⋃ r' ∈ {r' | r' ≠ r}, circleSet (C r')) (range N.w) ψ) →
      (∀ p ∉ ⋃ r, circleSet (C r), 0 ≤ ψ p) → ∀ p ∉ ⋃ r, circleSet (C r), ψ p = 0)
    (hsub : ∀ r k, ∃ k', range (N.curve r k) = range (C r k')) : N.IsAdmissible := by
  classical
  have hn : Nonempty (Fin n) := ⟨⟨0, lt_of_lt_of_le two_pos N.two_le⟩⟩
  have : LocallyConnectedSpace N.Surface := ChartedSpace.locallyConnectedSpace ℂ N.Surface
  -- the further circles
  set E : Fin n → Set N.Surface := fun r =>
    ⋃ k' ∈ {k' | ∀ k, range (N.curve r k) ≠ range (C r k')}, range (C r k')
  have hclN : ∀ r, IsClosed (circleSet (N.curve r)) := fun r =>
    isClosed_iUnion_of_finite fun k =>
      (isCompact_range (N.curve_isSmoothEmbedding r k).isEmbedding.continuous).isClosed
  have hE : ∀ r, IsClosed (E r) := fun r => (Set.toFinite _).isClosed_biUnion fun k' _ => hC r k'
  have hAE : ∀ r, circleSet (C r) = circleSet (N.curve r) ∪ E r := fun r => by
    refine subset_antisymm (iUnion_subset fun k' => ?_) (union_subset
      (iUnion_subset fun k => ?_) (iUnion₂_subset fun k' _ => subset_iUnion_of_subset k' le_rfl))
    · by_cases h : ∃ k, range (N.curve r k) = range (C r k')
      · obtain ⟨k, hk⟩ := h
        exact fun p hp => Or.inl (mem_iUnion.2 ⟨k, hk.symm.subset hp⟩)
      · exact fun p hp => Or.inr (mem_iUnion₂.2 ⟨k', fun k hk => h ⟨k, hk⟩, hp⟩)
    · obtain ⟨k', hk'⟩ := hsub r k
      exact hk'.subset.trans (subset_iUnion_of_subset k' le_rfl)
  have hd : ∀ r, Disjoint (circleSet (N.curve r)) (E r) := fun r => by
    refine disjoint_left.2 fun p hp hpE => ?_
    obtain ⟨k, hk⟩ := mem_iUnion.1 hp
    obtain ⟨k', hk', hpk'⟩ := mem_iUnion₂.1 hpE
    obtain ⟨k₀, hk₀⟩ := hsub r k
    have hne : k₀ ≠ k' := fun e => hk' k (hk₀.trans (by rw [e]))
    exact disjoint_left.1 (hdisj r hne) (hk₀.subset hk) hpk'
  have key : ∀ φ, N.IsMultiPeriodicDomain φ →
      (∀ p ∉ ⋃ r, circleSet (N.curve r), 0 ≤ φ p) →
      ∀ p ∉ ⋃ r, circleSet (N.curve r), φ p = 0 := fun φ hφ hpos p hp =>
    eq_zero_of_subfamilies hclN hE hAE hd h3 hdense hzero hφ hpos hp
  intro φ hφ ⟨p, hp, hne⟩
  constructor
  · by_contra hneg
    push Not at hneg
    exact hne (neg_eq_zero.1 (key _ (fun r => (hφ r).neg)
      (fun x hx => neg_nonneg.2 (hneg x hx)) p hp))
  · by_contra hneg
    push Not at hneg
    exact hne (key _ hφ hneg p hp)

/-- The circles of an admissible triple have the properties that admissibility of fewer of them
asks. -/
theorem circles_of_isAdmissible {n : ℕ} (M : FarFloer.Based.MultiDiagram n)
    (hadm : M.IsAdmissible) :
    (∀ r k, IsClosed (range (M.curve r k))) ∧
    (∀ r r' r'', r ≠ r' → r' ≠ r'' → r ≠ r'' →
      circleSet (M.curve r) ∩ circleSet (M.curve r') ∩ circleSet (M.curve r'') = ∅) ∧
    ∀ ψ, M.IsMultiPeriodicDomain ψ → (∀ p ∉ ⋃ r, circleSet (M.curve r), 0 ≤ ψ p) →
      ∀ p ∉ ⋃ r, circleSet (M.curve r), ψ p = 0 := by
  refine ⟨fun r k => (isCompact_range
    (M.curve_isSmoothEmbedding r k).isEmbedding.continuous).isClosed,
    fun r r' r'' h1 h2 h3 => eq_empty_of_forall_notMem fun p ⟨⟨hr, hr'⟩, hr''⟩ => ?_,
    fun ψ hψ hψpos q hq => ?_⟩
  · obtain ⟨m, hm⟩ := mem_iUnion.1 hr
    obtain ⟨m', hm'⟩ := mem_iUnion.1 hr'
    obtain ⟨m'', hm''⟩ := mem_iUnion.1 hr''
    exact (M.no_triple_point r r' r'' h1 h2 h3 m m' m'').subset ⟨⟨hm, hm'⟩, hm''⟩
  · by_contra hne
    obtain ⟨-, x, hx, hneg⟩ := hadm ψ hψ ⟨q, hq, hne⟩
    exact absurd (hψpos x hx) hneg.not_ge

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W} {i : Fin 2}
  {A B C : Fin (L.genus + H.genus) → Circle → GluedSurface L H}
  {hA : IsDiagramFamily (gluedBased L H) A} {hB : IsDiagramFamily (gluedBased L H) B}
  {hC : IsDiagramFamily (gluedBased L H) C} {hAB : CurveFamily.Crosses A B}
  {hBC : CurveFamily.Crosses B C} {hAC : CurveFamily.Crosses A C}
  {H3 : circleSet A ∩ circleSet B ∩ circleSet C = ∅}

/-- **Admissibility on the left piece**: a triple on the capped left piece whose circles are among
those of an admissible triple of the glued diagram is admissible. -/
theorem isAdmissible_leftTriple {a b c : Fin L.genus → Circle → GluedSurface L H}
    (ha : IsDiagramFamily (leftBased L H i) a) (hb : IsDiagramFamily (leftBased L H i) b)
    (hc : IsDiagramFamily (leftBased L H i) c) (hab : CurveFamily.Crosses a b)
    (hbc : CurveFamily.Crosses b c) (hac : CurveFamily.Crosses a c)
    (h3 : circleSet a ∩ circleSet b ∩ circleSet c = ∅)
    (hadm : (withTriple hA hB hC hAB hBC hAC H3).IsAdmissible)
    (hsa : ∀ k, ∃ k', range (a k) = range (A k'))
    (hsb : ∀ k, ∃ k', range (b k) = range (B k'))
    (hsc : ∀ k, ∃ k', range (c k) = range (C k')) :
    (withTriple ha hb hc hab hbc hac h3).IsAdmissible := by
  obtain ⟨hcl, hT, hz⟩ := circles_of_isAdmissible _ hadm
  exact isAdmissible_of_subfamilies _ (withTriple hA hB hC hAB hBC hAC H3).curve hcl
    (fun r => (withTriple hA hB hC hAB hBC hAC H3).curve_disjoint r) hT
    (withTriple hA hB hC hAB hBC hAC H3).dense_compl_curves hz fun r k => by
      fin_cases r
      exacts [hsa k, hsb k, hsc k]

/-- **Admissibility on a capped piece**: a triple on the capped piece of an arc whose circles are
among those of an admissible triple of the glued diagram is admissible. -/
theorem isAdmissible_cappedTriple {a b c : Fin H.genus → Circle → GluedSurface L H}
    (ha : IsDiagramFamily (cappedBased L H i) a) (hb : IsDiagramFamily (cappedBased L H i) b)
    (hc : IsDiagramFamily (cappedBased L H i) c) (hab : CurveFamily.Crosses a b)
    (hbc : CurveFamily.Crosses b c) (hac : CurveFamily.Crosses a c)
    (h3 : circleSet a ∩ circleSet b ∩ circleSet c = ∅)
    (hadm : (withTriple hA hB hC hAB hBC hAC H3).IsAdmissible)
    (hsa : ∀ k, ∃ k', range (a k) = range (A k'))
    (hsb : ∀ k, ∃ k', range (b k) = range (B k'))
    (hsc : ∀ k, ∃ k', range (c k) = range (C k')) :
    (withTriple ha hb hc hab hbc hac h3).IsAdmissible := by
  obtain ⟨hcl, hT, hz⟩ := circles_of_isAdmissible _ hadm
  exact isAdmissible_of_subfamilies _ (withTriple hA hB hC hAB hBC hAC H3).curve hcl
    (fun r => (withTriple hA hB hC hAB hBC hAC H3).curve_disjoint r) hT
    (withTriple hA hB hC hAB hBC hAC H3).dense_compl_curves hz fun r k => by
      fin_cases r
      exacts [hsa k, hsb k, hsc k]

end FloerTheory.BorderedUniqueness.Cap

end
