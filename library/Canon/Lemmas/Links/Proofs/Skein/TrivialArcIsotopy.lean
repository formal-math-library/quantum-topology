/-
Simple diagrams of a surface and isotopies of arcs into the boundary.
-/
import Canon.Lemmas.Links.Proofs.Skein.SimpleSystem

/-!
# Arcs that move into the boundary

A diagram without double points on a surface is simple when no closed component bounds a disc and no
open component can be isotoped, relatively to its ends, into the boundary.  The arcs with such an
isotopy are those that cut off a half-disc.

## Main results

* `isTrivialArc_range_iff_exists_isotopy`: the arcs that cut off a half-disc.
* `isSimpleDiagram_iff_forall_isotopy`: the simple diagrams.
-/

open Set Function Topology
open Skein Skein.HalfPlaneBoundary Skein.MullerSmoothing
open scoped Manifold ContDiff unitInterval

namespace Published.Links.MullerDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- A half-disc moves its arc into the boundary through embedded arcs with the same ends. -/
theorem IsHalfDisc.exists_isotopy [T2Space F] {ψ : EuclideanHalfSpace 2 → F} (h : IsHalfDisc ψ)
    {γ : C(I, F)} (hγ : Injective γ) (hb : ∀ t, γ t ∈ (𝓡∂ 2).boundary F ↔ t = 0 ∨ t = 1)
    (hψ : ψ '' cornerCurve = range γ) :
    ∃ H : C(I × I, F), (∀ t, H (0, t) = γ t) ∧ (∀ s, Injective fun t => H (s, t)) ∧
      (∀ s, H (s, 0) = γ 0 ∧ H (s, 1) = γ 1) ∧ ∀ t, H (1, t) ∈ (𝓡∂ 2).boundary F := by
  have hcc : IsCompact cornerCurve := isCompact_closedUnderCurve.of_isClosed_subset
    (isClosed_eq (continuous_const.mul (continuous_coord 0))
      (continuous_const.sub ((continuous_coord 1).pow 2))) cornerCurve_subset
  have := isCompact_iff_compactSpace.1 hcc
  have hemb : IsClosedEmbedding (cornerCurve.domRestrict ψ) :=
    (h.continuous.comp continuous_subtype_val).isClosedEmbedding fun x y e =>
      Subtype.ext (h.injOn (closedUnderCurve_subset (cornerCurve_subset x.2))
        (closedUnderCurve_subset (cornerCurve_subset y.2)) e)
  choose p hpC hp using fun t : I => hψ.symm.subset (mem_range_self t)
  have hpc : Continuous p := continuous_subtype_val.comp <|
    (hemb.isEmbedding.isInducing.continuous_iff (f := fun t => (⟨p t, hpC t⟩ : cornerCurve))).2 <|
      γ.continuous.congr fun t => (hp t).symm
  let K : I × I → EuclideanHalfSpace 2 := fun z =>
    ⟨!₂[(1 - (z.1 : ℝ)) * (p z.2).1 0, (p z.2).1 1],
      mul_nonneg (sub_nonneg.2 z.1.2.2) (p z.2).2⟩
  have hK : Continuous K := by
    have hv : ∀ k : Fin 2, Continuous fun z : I × I => (p z.2).1 k := fun k =>
      (continuous_coord k).comp (hpc.comp continuous_snd)
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)) _
    fin_cases k
    exacts [(continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul (hv 0), hv 1]
  have hKu : ∀ z, K z ∈ closedUnderCurve := fun z => by
    have h1 : 4 * (p z.2).1 0 = 1 - (p z.2).1 1 ^ 2 := hpC z.2
    have h2 := mul_nonneg z.1.2.1 (p z.2).2
    show 4 * ((1 - (z.1 : ℝ)) * (p z.2).1 0) ≤ 1 - (p z.2).1 1 ^ 2
    linarith
  have hfix : ∀ s t, (p t).1 0 = 0 → K (s, t) = p t := fun s t h0 => by
    refine Subtype.ext (PiLp.ext fun k => ?_)
    fin_cases k <;> simp [K, h0]
  have hend : ∀ t, t = 0 ∨ t = 1 → (p t).1 0 = 0 := fun t ht =>
    (h.mem_boundary_iff _).1 (hp t ▸ (hb t).2 ht)
  refine ⟨⟨fun z => ψ (K z), h.continuous.comp hK⟩, fun t => ?_, fun s t t' e => hγ ?_, fun s =>
    ⟨(congrArg ψ (hfix s 0 (hend 0 (.inl rfl)))).trans (hp 0),
      (congrArg ψ (hfix s 1 (hend 1 (.inr rfl)))).trans (hp 1)⟩,
    fun t => (h.mem_boundary_iff _).2 (by simp [K])⟩
  · refine (congrArg ψ (Subtype.ext (PiLp.ext fun k => ?_))).trans (hp t)
    fin_cases k <;> simp [K]
  · have e' := h.injOn (closedUnderCurve_subset (hKu _)) (closedUnderCurve_subset (hKu _)) e
    have e1 : (p t).1 1 = (p t').1 1 := by
      simpa [K] using congrArg (fun x : EuclideanHalfSpace 2 => x.1 1) e'
    have h1 : 4 * (p t).1 0 = 1 - (p t).1 1 ^ 2 := hpC t
    have h2 : 4 * (p t').1 0 = 1 - (p t').1 1 ^ 2 := hpC t'
    rw [← hp, ← hp]
    refine congrArg ψ (Subtype.ext (PiLp.ext fun k => ?_))
    fin_cases k
    · rw [e1] at h1
      show (p t).1 0 = (p t').1 0
      linarith
    · exact e1

variable [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] [SecondCountableTopology F]

/-- **Trivial arcs.**  An embedded arc that meets the boundary in its ends cuts off a half-disc if
and only if it can be isotoped, relatively to its ends, into the boundary. -/
theorem isTrivialArc_range_iff_exists_isotopy (o : Manifold.Orientation (𝓡∂ 2) F)
    (hnc : ∀ x ∈ (𝓡∂ 2).boundary F, ¬ IsCompact (connectedComponentIn ((𝓡∂ 2).boundary F) x))
    {γ : C(I, F)} (hγ : Injective γ) (hb : ∀ t, γ t ∈ (𝓡∂ 2).boundary F ↔ t = 0 ∨ t = 1) :
    IsTrivialArc (𝓡∂ 2) (range γ) ↔ ∃ H : C(I × I, F), (∀ t, H (0, t) = γ t) ∧
      (∀ s, Injective fun t => H (s, t)) ∧ (∀ s, H (s, 0) = γ 0 ∧ H (s, 1) = γ 1) ∧
        ∀ t, H (1, t) ∈ (𝓡∂ 2).boundary F := by
  rw [isTrivialArc_iff]
  refine ⟨fun ⟨ψ, h, hψ⟩ => h.exists_isotopy hγ hb hψ, fun ⟨H, h0, _, hs, h1⟩ => ?_⟩
  have hg : IsProperArc fun t : ℝ => γ (projIcc 0 1 zero_le_one t) :=
    ⟨(γ.continuous.comp continuous_projIcc).continuousOn, fun t ht t' ht' e => by
      simpa [projIcc_of_mem _ ht, projIcc_of_mem _ ht'] using hγ e, fun t ht => by
      rw [projIcc_of_mem _ ht, hb, Subtype.ext_iff, Subtype.ext_iff]
      rfl⟩
  have hr : (fun t : ℝ => γ (projIcc 0 1 zero_le_one t)) '' Icc 0 1 = range γ := by
    ext y
    exact ⟨fun ⟨t, _, e⟩ => ⟨_, e⟩, fun ⟨t, e⟩ => ⟨t, t.2, (congrArg γ (projIcc_val _ t)).trans e⟩⟩
  rw [← isTrivialArc_iff, ← hr]
  refine hg.isTrivialArc o hnc (k := fun t => H (1, projIcc 0 1 zero_le_one t))
    ⟨fun z => H (projIcc 0 1 zero_le_one z.1, projIcc 0 1 zero_le_one z.2),
      Continuous.continuousOn (by fun_prop), fun t _ => by simp [h0], fun t _ => by simp,
      fun s => by simpa using hs _⟩ fun t _ => h1 _

/-- **Simple diagrams.**  A subset of the surface is a simple diagram if and only if it is a diagram
without double points in which no closed component bounds an embedded disc and no open component can
be isotoped, relatively to its ends, into the boundary. -/
theorem isSimpleDiagram_iff_forall_isotopy (o : Manifold.Orientation (𝓡∂ 2) F)
    (hnc : ∀ x ∈ (𝓡∂ 2).boundary F, ¬ IsCompact (connectedComponentIn ((𝓡∂ 2).boundary F) x))
    {D : Set F} : IsSimpleDiagram (𝓡∂ 2) D ↔
      ∃ (n m : ℕ) (c : Fin n → Set F) (γ : Fin m → C(I, F)),
        (∀ i, Surface.IsSimpleClosedCurve (c i) ∧ Disjoint (c i) ((𝓡∂ 2).boundary F)) ∧
        (∀ j, Injective (γ j) ∧ ∀ t, γ j t ∈ (𝓡∂ 2).boundary F ↔ t = 0 ∨ t = 1) ∧
        Pairwise (Disjoint on Sum.elim c fun j => range (γ j)) ∧
        D = ⋃ q, Sum.elim c (fun j => range (γ j)) q ∧ (∀ i, ¬ Surface.BoundsDisk (c i)) ∧
        ∀ j, ¬ ∃ H : C(I × I, F), (∀ t, H (0, t) = γ j t) ∧ (∀ s, Injective fun t => H (s, t)) ∧
          (∀ s, H (s, 0) = γ j 0 ∧ H (s, 1) = γ j 1) ∧ ∀ t, H (1, t) ∈ (𝓡∂ 2).boundary F := by
  have hK : ∀ {n m : ℕ} {c : Fin n → Set F} {γ : Fin m → I → F},
      (∀ i, Surface.IsSimpleClosedCurve (c i)) → (∀ j, Continuous (γ j)) →
      Pairwise (Disjoint on Sum.elim c fun j => range (γ j)) → ∀ q,
        ∀ x ∈ Sum.elim c (fun j => range (γ j)) q,
          connectedComponentIn (⋃ q, Sum.elim c (fun j => range (γ j)) q) x =
            Sum.elim c (fun j => range (γ j)) q := fun {n m c γ} hc hγ hd q x hx => by
    have hq : ∀ q, IsCompact (Sum.elim c (fun j => range (γ j)) q) ∧
        IsPreconnected (Sum.elim c (fun j => range (γ j)) q) := by
      rintro (i | j)
      · obtain ⟨g, hg, hgr⟩ := hc i
        rw [Sum.elim_inl, ← hgr]
        exact ⟨isCompact_range hg.continuous, isPreconnected_range hg.continuous⟩
      · exact ⟨isCompact_range (hγ j), isPreconnected_range (hγ j)⟩
    exact connectedComponentIn_iUnion_eq_of_isPreconnected (fun q => (hq q).1.isClosed) hd
      (fun q => (hq q).2) hx
  constructor
  · rintro ⟨⟨n, m, c, γ, hc, hγ, hcd, hγd, hcγ, hD, -⟩, hn⟩
    have hd : Pairwise (Disjoint on Sum.elim c fun j => range (γ j)) := by
      rintro (i | k) (i' | k') hne
      exacts [hcd fun e => hne (congrArg _ e), hcγ i k', (hcγ i' k).symm,
        hγd fun e => hne (congrArg _ e)]
    have hD' : D = ⋃ q, Sum.elim c (fun j => range (γ j)) q := by
      rw [hD, iUnion_sum]
      rfl
    refine ⟨n, m, c, fun j => ⟨γ j, (hγ j).1.continuous⟩, fun i => ⟨(hc i).1, (hc i).2.2⟩,
      fun j => ⟨(hγ j).1.injective, (hγ j).2⟩, hd, hD', fun i => (hc i).2.1, fun j hj => ?_⟩
    have h := (isTrivialArc_range_iff_exists_isotopy o hnc (γ := ⟨γ j, (hγ j).1.continuous⟩)
      (hγ j).1.injective (hγ j).2).2 hj
    refine hn (γ j 0) ?_
    rw [hD', hK (fun i => (hc i).1) (fun j => (hγ j).1.continuous) hd (.inr j) _ (mem_range_self 0)]
    exact h
  · rintro ⟨n, m, c, γ, hc, hγ, hd, rfl, hcD, hγD⟩
    refine ⟨⟨n, m, c, fun j => γ j, fun i => ⟨(hc i).1, hcD i, (hc i).2⟩, fun j =>
      ⟨((γ j).continuous.isClosedEmbedding (hγ j).1).isEmbedding, (hγ j).2⟩,
      fun i i' h => hd (i := .inl i) (j := .inl i') fun e => h (Sum.inl.inj e),
      fun k k' h => hd (i := .inr k) (j := .inr k') fun e => h (Sum.inr.inj e),
      fun i k => hd (i := .inl i) (j := .inr k) Sum.inl_ne_inr, ?_, ?_⟩, fun x hx => ?_⟩
    · rw [iUnion_sum]
      rfl
    · ext z
      constructor
      · rintro ⟨hz, hzb⟩
        obtain ⟨i | k, hz⟩ := mem_iUnion.1 hz
        · exact absurd hzb (disjoint_left.1 (hc i).2 hz)
        · obtain ⟨t, rfl⟩ := hz
          rcases ((hγ k).2 t).1 hzb with rfl | rfl
          exacts [⟨k, .inl rfl⟩, ⟨k, .inr rfl⟩]
      · rintro ⟨k, rfl | rfl⟩
        exacts [⟨mem_iUnion.2 ⟨.inr k, 0, rfl⟩, ((hγ k).2 0).2 (.inl rfl)⟩,
          ⟨mem_iUnion.2 ⟨.inr k, 1, rfl⟩, ((hγ k).2 1).2 (.inr rfl)⟩]
    · have hb : ∃ z ∈ connectedComponentIn (⋃ q, Sum.elim c (fun j => range (γ j)) q) x,
          z ∈ (𝓡∂ 2).boundary F := by
        obtain ⟨ψ, -, -, hψb, hψ⟩ := hx
        exact ⟨ψ (bpt 1), hψ.subset (mem_image_of_mem ψ (x := bpt 1) (by
          show 4 * (bpt 1).1 0 = 1 - (bpt 1).1 1 ^ 2
          simp [bpt_val_zero, bpt_val_one])), (hψb _).2 (bpt_val_zero 1)⟩
      obtain ⟨z, hz, hzb⟩ := hb
      have hxD := connectedComponentIn_nonempty_iff.1 ⟨z, hz⟩
      obtain ⟨q, hq⟩ := mem_iUnion.1 hxD
      rw [hK (fun i => (hc i).1) (fun j => (γ j).continuous) hd q x hq] at hx hz
      rcases q with i | k
      · exact disjoint_left.1 (hc i).2 hz hzb
      · exact hγD k ((isTrivialArc_range_iff_exists_isotopy o hnc (hγ k).1 (hγ k).2).1 hx)

end Published.Links.MullerDiagram
