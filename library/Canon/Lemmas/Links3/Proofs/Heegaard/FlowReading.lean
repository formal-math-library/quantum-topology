/-
Pointed diagrams read on the middle surface of a flow, as the Heegaard diagrams of the flow.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Closing.Orbits
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.NodeFunction
import Canon.Lemmas.Links2.Morse.MorseChart
import Canon.Lemmas.Links2.Proofs.Morse.HeegaardFlow
import Canon.Lemmas.Links3.Proofs.Dynamics.StableSet
import Canon.Published3.HeegaardDiagram.KnotFlowDiagram

/-!
# Readings of a flow that carries a knot

The proof reads a doubly pointed diagram on the middle surface of a flow with one source and one
sink: its circles are the feet of the trajectories from the zeros of index one and to those of index
two, and its base points are the feet of the two arcs of the knot.  The flow raises a self-indexing
Morse function whose level `3 / 2` is this surface, so the diagram is the official one of the
function.  A reading also says which base point is on which arc, and that the diagram is oriented as
the surface.

## Main results

* `Published3.Links.FlowReading.exists_isHeegaardFlow`: the function.
* `Published3.Links.FlowReading.exists_reading_iff`: the diagrams.

This file contains lemmas and a helper definition only.
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Published3.Links.FlowReading

open Canon Canon.Sutured Dynamics

section Middle

variable {M : ClosedOrientedManifold 3} {H : HeegaardFlow M} (m : H.MiddleSurface)

/-- The middle surface in the manifold. -/
def level (y : m.surface.carrier) : M.carrier := m.collar (y, 0)

/-- The middle surface is embedded. -/
theorem level_injective : Injective (level m) := fun _ _ h => (Prod.ext_iff.1 (m.injective h)).1

omit m in
/-- The unstable set consists of the points that come from `p` under the flow. -/
theorem mem_unstableSet_iff {x p : M.carrier} :
    x ∈ unstableSet (I := 𝓡 3) H.field univ p ↔ Tendsto (fun t => H.flow t x) atBot (𝓝 p) := by
  have e := Links.StableSet.unstableIn_eq (fun _ : M.carrier => 1) H.field p
  simp only [zero_lt_one, ofPred_true] at e
  rw [← e, Sutured.mem_unstableIn_iff H.contMDiff_field H.isFlow]
  simp

omit m in
/-- The stable set consists of the points that go to `p` under the flow. -/
theorem mem_stableSet_iff {x p : M.carrier} :
    x ∈ stableSet (I := 𝓡 3) H.field univ p ↔ Tendsto (fun t => H.flow t x) atTop (𝓝 p) := by
  have e := Links.StableSet.stableIn_eq (fun _ : M.carrier => 1) H.field p
  simp only [zero_lt_one, ofPred_true] at e
  rw [← e, Sutured.mem_stableIn_iff H.contMDiff_field H.isFlow]
  simp

/-- The trajectories from `p` meet the middle surface at the points that come from `p`. -/
theorem range_level_inter_unstableSet (p : M.carrier) :
    range (level m) ∩ unstableSet (I := 𝓡 3) H.field univ p = level m '' m.comingFrom p := by
  ext x
  constructor
  · rintro ⟨⟨y, rfl⟩, h⟩
    exact ⟨y, (mem_unstableSet_iff.1 h).congr fun t => (m.collar_eq_flow y t).symm, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, rfl⟩, mem_unstableSet_iff.2 (Tendsto.congr (m.collar_eq_flow y) hy)⟩

/-- The trajectories to `p` meet the middle surface at the points that go to `p`. -/
theorem range_level_inter_stableSet (p : M.carrier) :
    range (level m) ∩ stableSet (I := 𝓡 3) H.field univ p =
      level m '' m.reverse.comingFrom p := by
  ext x
  constructor
  · rintro ⟨⟨y, rfl⟩, h⟩
    exact ⟨y, m.mem_reverse_comingFrom_iff.2 (mem_stableSet_iff.1 h), rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, rfl⟩, mem_stableSet_iff.2 (m.mem_reverse_comingFrom_iff.1 hy)⟩

/-- The flow raises a self-indexing Morse function whose level `3 / 2` is the middle surface. -/
theorem exists_isHeegaardFlow : ∃ f : M.carrier → ℝ,
    Published2.Morse.IsHeegaardFlow f H.field ∧ {x | f x = 3 / 2} = range (level m) := by
  obtain ⟨f, hf, hpos, h0, hlow, hhigh, hz⟩ :=
    FloerAnalysis.SpinClass.exists_function_cut_isMorseChart m
  have hcrit : ∀ p, _root_.Manifold.IsCriticalPoint (𝓡 3) f p → ∃ i, p ∈ H.zeros i := fun p hp =>
    H.exists_mem_zeros p (by_contra fun h => by
      have h1 := hpos p h
      rw [differential, hp.2] at h1
      exact lt_irrefl _ h1)
  have hchart : ∀ {i p}, p ∈ H.zeros i → ∃ φ : OpenPartialHomeomorph M.carrier _,
      Published2.Morse.IsMorseChart (𝓡 3) f p i φ := fun {i p} hp => by
    obtain ⟨-, φ, -, h⟩ := hz i p hp
    exact ⟨φ, min_eq_left (H.isLinearZero i p hp).1 ▸ Published2.Links.Morse.isMorseChart_iff.1 h⟩
  refine ⟨f, Published2.Links.Morse.isHeegaardFlow_of_isGradientLike H
    ⟨hf, fun p hp => ?_, fun p hp => ?_⟩ (Published2.Links.Morse.isGradientLike_iff.2
      ⟨hf, H.contMDiff_field, fun x hx => hpos x fun h => hx ?_, fun p hp => ?_⟩), ?_⟩
  · obtain ⟨i, hi⟩ := hcrit p hp
    obtain ⟨φ, h⟩ := hchart hi
    exact h.isNondegenerateCriticalPointB
  · obtain ⟨i, hi⟩ := hcrit p hp
    obtain ⟨φ, h⟩ := hchart hi
    rw [(hz i p hi).1, h.morseIndexB_eq]
  · obtain ⟨i, hi⟩ := H.exists_mem_zeros x h
    obtain ⟨φ, h⟩ := hchart hi
    exact h.isNondegenerateCriticalPointB.2.1
  · obtain ⟨i, hi⟩ := hcrit p hp
    obtain ⟨-, φ, h1, h2⟩ := hz i p hi
    exact ⟨i, φ, h2, h1.differential_apply⟩
  · refine Subset.antisymm (fun x hx => ?_) (range_subset_iff.2 h0)
    have hl : x ∉ H.lowGraph := fun h => (hlow x (.inl h)).ne hx
    have hh : x ∉ H.highGraph := fun h => (hhigh x (.inl h)).ne' hx
    obtain ⟨p, t, rfl⟩ := m.exists_collar_eq hl hh
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · exact absurd hx (hlow _ (.inr ⟨(p, t), ⟨trivial, ht⟩, rfl⟩)).ne
    · exact mem_range_self p
    · exact absurd hx (hhigh _ (.inr ⟨(p, t), ⟨trivial, ht⟩, rfl⟩)).ne'

variable {K : Circle → M.carrier} (hK : H.toLinearZeroFlow.CarriesKnot K)
include hK

/-- The knot meets the middle surface at its two feet. -/
theorem range_inter_range_level :
    range K ∩ range (level m) = {level m (m.upperFoot K), level m (m.lowerFoot K)} := by
  ext x
  constructor
  · rintro ⟨hx, y, rfl⟩
    exact ((m.collar_mem_range_iff hK y 0).1 hx).imp (congrArg _) (congrArg _)
  · rintro (rfl | rfl)
    · exact ⟨(m.collar_mem_range_iff hK _ 0).2 (.inl rfl), _, rfl⟩
    · exact ⟨(m.collar_mem_range_iff hK _ 0).2 (.inr rfl), _, rfl⟩

include m in
/-- The knot consists of its source, its sink and two trajectories between them. -/
theorem exists_eq_union : ∃ X, range K = {K 1, K (-1)} ∪ X ∧
    IsMultiTrajectory (I := 𝓡 3) H.field univ (fun _ : Fin 2 => K 1) (fun _ : Fin 2 => K (-1))
      X := by
  let y : Fin 2 → m.surface.carrier := ![m.upperFoot K, m.lowerFoot K]
  have hy (i : Fin 2) (t : ℝ) : m.collar (y i, t) ∈ range K :=
    (m.collar_mem_range_iff hK _ t).2 (by fin_cases i; exacts [.inl rfl, .inr rfl])
  have hne (i : Fin 2) : ∃ z : Circle, z ≠ 1 ∧ z ≠ -1 ∧ K z = m.collar (y i, 0) := by
    obtain ⟨z, hz⟩ := hy i 0
    obtain ⟨h1, h2⟩ := m.mem_range_iff.1 (mem_range_self (y i, 0))
    refine ⟨z, ?_, ?_, hz⟩
    · rintro rfl
      exact h1 (hz ▸ .inl hK.source_mem)
    · rintro rfl
      exact h2 (hz ▸ .inl hK.sink_mem)
  refine ⟨⋃ i, range fun t => H.flow t (m.collar (y i, 0)), ?_, Equiv.refl _,
    fun i t => H.flow t (m.collar (y i, 0)), rfl, fun i => ⟨H.isFlow.isIntegralCurve _,
      fun _ => mem_univ _, ?_, ?_⟩⟩
  · simp only [← m.collar_eq_flow]
    refine Subset.antisymm ?_ (union_subset ?_ (iUnion_subset fun i => range_subset_iff.2 (hy i)))
    · rintro _ ⟨z, rfl⟩
      by_cases h1 : z = 1
      · exact .inl (.inl (by rw [h1]))
      by_cases h2 : z = -1
      · exact .inl (.inr (by rw [h2]; rfl))
      obtain ⟨⟨p, t⟩, hp⟩ := m.mem_range_collar hK h1 h2
      refine .inr (mem_iUnion.2 ?_)
      rcases (m.collar_mem_range_iff hK p t).1 (hp ▸ mem_range_self z) with e | e
      · exact ⟨0, t, by rw [← hp, e]; rfl⟩
      · exact ⟨1, t, by rw [← hp, e]; rfl⟩
    · rintro x (rfl | rfl)
      exacts [mem_range_self _, mem_range_self _]
  · obtain ⟨z, h1, h2, hz⟩ := hne i
    exact (hK.tendsto_atBot z h2).congr fun t => congrArg (H.flow t) hz
  · obtain ⟨z, h1, h2, hz⟩ := hne i
    exact (hK.tendsto_atTop z h1).congr fun t => congrArg (H.flow t) hz

end Middle

variable {M : ClosedOrientedManifold 3} {K : Knot.Link (𝓡 3) M.carrier 1} {h s : M.carrier → ℝ}
  {F : SideFlow (Manifold.Orientation.ofOther M.orientation) h s} {G : FilledFlow K F}
  {D : FloerAnalysis.PointedDiagram} {z : Fin D.k → D.Surface}

/-- The zeros of a given index, listed without repetition, are the critical points of this index. -/
theorem exists_equiv {f : M.carrier → ℝ} (hf : Published2.Morse.IsHeegaardFlow f G.flow.field)
    {n k : ℕ} {p : Fin n → M.carrier} (hp : Injective p)
    (hr : (G.flow.zeros k : Set M.carrier) = range p) :
    ∃ e : Fin n ≃ {x // _root_.Manifold.IsCriticalPoint (𝓡 3) f x ∧
      _root_.Manifold.morseIndexB (𝓡 3) f x = k}, ∀ i, (e i : M.carrier) = p i := by
  have h : range p = {x | _root_.Manifold.IsCriticalPoint (𝓡 3) f x ∧
      _root_.Manifold.morseIndexB (𝓡 3) f x = k} := by
    rw [← hr]
    ext x
    exact (Published2.Links.Morse.mem_zeros_iff _).trans
      (Published2.Links.Morse.isLinearZero_iff.symm.trans
        (Published2.Links.Morse.isLinearZero_iff_isCriticalPoint hf.isGradientLike))
  exact ⟨(Equiv.ofInjective p hp).trans (Equiv.setCongr h), fun i => rfl⟩

/-- **A reading of a diagram on the middle surface is an official diagram** of the flow, of every
function that the flow raises and whose level `3 / 2` is this surface, and of the knot it carries,
with a choice of the point on the upper arc and with the right orientation. -/
theorem exists_reading_iff {f : M.carrier → ℝ}
    (hf : Published2.Morse.IsHeegaardFlow f G.flow.field)
    (hl : {x | f x = 3 / 2} = range (level G.middle)) (hk : D.k = 1) (m : Fin D.k)
    (foot : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ G.middle.surface.carrier)
    (hfoot : ∀ p, ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
      (TangentSpace (𝓡 3) (G.middle.collar (foot p, 0))),
      (∀ k, b k =
        ![mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun q => G.middle.collar (foot q, 0)) p (1 : ℂ),
          mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun q => G.middle.collar (foot q, 0)) p Complex.I,
          G.flow.field (G.middle.collar (foot p, 0))] (Fin.cast finrank_euclideanSpace_fin k)) ∧
        b.orientation =
          (Manifold.Orientation.ofOther M.orientation).toFun (G.middle.collar (foot p, 0))) :
    (∃ R : G.Reading D z, R.foot = foot) ↔
      IsKnotFlowDiagram f G.flow.field (range (K.toCircle 0))
        (fun i x => level G.middle (foot (D.lower i x)))
        (fun j x => level G.middle (foot (D.upper j x)))
        (level G.middle (foot (D.w m))) (level G.middle (foot (z m))) ∧
      foot (D.w m) = G.middle.upperFoot (K.toCircle 0) := by
  have hinj := level_injective G.middle
  have hm (m' : Fin D.k) : m' = m := by
    have := Fin.subsingleton_iff_le_one.2 hk.le
    exact Subsingleton.elim _ _
  have hr (c : Circle → D.Surface) : range (fun x => level G.middle (foot (c x))) =
      level G.middle '' (foot '' range c) := by
    rw [← range_comp, ← range_comp]
    rfl
  obtain ⟨e, he⟩ := exists_equiv hf (F.injective.comp Sum.inl_injective) G.zeros_one
  obtain ⟨e', he'⟩ := exists_equiv hf (F.injective.comp Sum.inr_injective) G.zeros_two
  have hlow (i : Fin D.d) (p : M.carrier) : range (fun x => level G.middle (foot (D.lower i x))) =
      {x | f x = 3 / 2} ∩ unstableSet (I := 𝓡 3) G.flow.field univ p ↔
      foot '' range (D.lower i) = G.middle.comingFrom p := by
    rw [hl, hr, range_level_inter_unstableSet, hinj.image_injective.eq_iff]
  have hupp (j : Fin D.d) (p : M.carrier) : range (fun x => level G.middle (foot (D.upper j x))) =
      {x | f x = 3 / 2} ∩ stableSet (I := 𝓡 3) G.flow.field univ p ↔
      foot '' range (D.upper j) = G.middle.reverse.comingFrom p := by
    rw [hl, hr, range_level_inter_stableSet]
    exact hinj.image_injective.eq_iff
  have hK := range_inter_range_level G.middle G.carries
  have hz {k : ℕ} {p : M.carrier} (hp : p ∈ G.flow.zeros k) :
      _root_.Manifold.IsCriticalPoint (𝓡 3) f p ∧ _root_.Manifold.morseIndexB (𝓡 3) f p = k :=
    (Published2.Links.Morse.isLinearZero_iff_isCriticalPoint hf.isGradientLike).1
      (G.flow.isLinearZero k p hp)
  constructor
  · rintro ⟨R, rfl⟩
    obtain ⟨X, hX, hX'⟩ := exists_eq_union G.middle G.carries
    refine ⟨⟨hf, ⟨R.lowIndex.trans e, R.highIndex.trans e', fun i => ⟨(hlow i _).2 ?_,
      (hupp i _).2 ?_⟩⟩, ⟨_, _, X, hz G.carries.source_mem, hz G.carries.sink_mem, hX, hX'⟩, ?_⟩,
      R.w_eq m⟩
    · rw [R.lower_eq, Equiv.trans_apply, he]
      rfl
    · rw [R.upper_eq, Equiv.trans_apply, he']
      rfl
    · rw [R.w_eq, R.z_eq, hl]
      exact ⟨hinj.ne (G.middle.upperFoot_ne_lowerFoot G.carries), hK⟩
  · rintro ⟨h, hw⟩
    obtain ⟨a, b, hab⟩ := h.circles
    refine ⟨⟨foot, a.trans e.symm, b.trans e'.symm, hk, fun i => ?_, fun j => ?_, fun m' => ?_,
      fun m' => ?_, hfoot⟩, rfl⟩
    · rw [(hlow i _).1 (hab i).1, ← e.apply_symm_apply (a i), he]
      rfl
    · rw [(hupp j _).1 (hab j).2, ← e'.apply_symm_apply (b j), he']
      rfl
    · rw [hm m', hw]
    · rw [hm m']
      have h1 := h.inter_eq
      rw [hl, hK, hw] at h1
      have h2 := h1.2.symm.subset (mem_insert_of_mem _ rfl)
      exact hinj (h2.resolve_left h1.1.symm)

end Published3.Links.FlowReading
