/-
Corners of the regions into which a new pair of circles cuts an old region.
-/
import Canon.Lemmas.FloerAnalysis.BP.CrossingSigns
import Canon.Lemmas.FloerAnalysis.Stab.CrossingCharts
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.INV.NiceStabilisation
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Corners after adding a pair of circles

An old crossing lies on neither new circle, so near it a quarter of the old diagram is a quarter
of the new one.  When a region of the old diagram is cut by the new circles into two regions and
pieces away from the old crossings, its corners are shared between the two; so the corners of one
of the two regions follow from those of the old region, those of the other and the corners on the
new circles.

## Main results

* `FloerAnalysis.BP.PairData.isPolygonRegion_of_split`: the count of corners.
* `FloerAnalysis.BP.encard_quarters_eq_one`: one quarter in a region read by two signs.
-/

open Set Function Filter Topology Manifold3 HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.BP

open _root_.FloerAnalysis _root_.FloerAnalysis.BP
open FurtherProofs.RationalSurgery

/-- If near a crossing a region is where two functions that describe the circles are positive,
exactly one quarter of any crossing chart lies in it. -/
theorem encard_quarters_eq_one (D : PointedDiagram) {p : D.Surface}
    (hp : p ∈ circleSet D.lower ∩ circleSet D.upper)
    {c : OpenPartialHomeomorph (univ : Set D.Surface) ℂ}
    (hc : IsCrossingChart univ (circleSet D.lower) (circleSet D.upper) p c)
    {U : Set D.Surface} (hU : U ∈ 𝓝 p) {sa sb : D.Surface → ℝ} (hca : ContinuousOn sa U)
    (hcb : ContinuousOn sb U) (hza : ∀ x ∈ U, x ∈ circleSet D.lower ↔ sa x = 0)
    (hzb : ∀ x ∈ U, x ∈ circleSet D.upper ↔ sb x = 0)
    (hnear : ∀ j : ZMod 4, ∃ᶠ x in 𝓝 p,
      0 < (-1 : ℝ) ^ ((j.val + 1) / 2) * sb x ∧ 0 < (-1 : ℝ) ^ (j.val / 2) * sa x)
    {T : Set D.Surface}
    (hT : ∃ y, T = connectedComponentIn (univ \ (circleSet D.lower ∪ circleSet D.upper)) y)
    (hsign : ∀ x ∈ U, x ∈ T ↔ 0 < sb x ∧ 0 < sa x) :
    {j : ZMod 4 | cornerSet c j ⊆ T}.encard = 1 := by
  obtain ⟨c', hc', hsub⟩ := exists_chart_of_signs D hp hU hca hcb hza hzb hnear
  obtain ⟨y, rfl⟩ := hT
  have hset : {j : ZMod 4 | cornerSet c' j ⊆
      connectedComponentIn (univ \ (circleSet D.lower ∪ circleSet D.upper)) y} = {0} := by
    ext j
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · intro hj
      obtain ⟨x, hx⟩ := cornerSet_nonempty c' j
      obtain ⟨hxU, h1, h2⟩ := hsub j hx
      obtain ⟨hb, ha⟩ := (hsign x hxU).1 (hj hx)
      have e1 := pos_of_mul_pos_left h1 hb.le
      have e2 := pos_of_mul_pos_left h2 ha.le
      clear * - e1 e2
      revert e1 e2
      fin_cases j <;> simp [ZMod.val]; rfl
    · rintro rfl x hx
      obtain ⟨hxU, h1, h2⟩ := hsub 0 hx
      simp only [ZMod.val_zero, zero_add, pow_zero, one_mul, show 1 / 2 = 0 from rfl] at h1 h2
      exact (hsign x hxU).2 ⟨h1, h2⟩
  obtain ⟨σ, hσ⟩ := hc.exists_perm hc'
  rw [show {j : ZMod 4 | cornerSet c j ⊆
      connectedComponentIn (univ \ (circleSet D.lower ∪ circleSet D.upper)) y} =
      σ ⁻¹' {0} from hset ▸ ext fun j => hσ j y, ← Equiv.image_symm_eq_preimage,
    image_singleton, encard_singleton]

namespace PairData

variable {D : PointedDiagram} (P : PairData D)

/-- The corners of a set at the crossings on the new circles. -/
def newCorners (c : (circleSet P.addPair.lower ∩ circleSet P.addPair.upper : Set D.Surface) →
    OpenPartialHomeomorph (univ : Set D.Surface) ℂ) (T : Set D.Surface) :
    Set ((circleSet P.addPair.lower ∩ circleSet P.addPair.upper : Set D.Surface) × ZMod 4) :=
  {d | (d.1 : D.Surface) ∈ range P.a ∪ range P.b ∧ cornerSet (c d.1) d.2 ⊆ T}

/-- An old crossing lies on neither new circle. -/
theorem notMem_new {p : D.Surface} (hp : p ∈ circleSet D.lower ∩ circleSet D.upper) :
    p ∉ range P.a ∪ range P.b := by
  rintro (h | h)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hp.1
    exact disjoint_left.1 (P.a_disjoint i) h hi
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hp.2
    exact disjoint_left.1 (P.b_disjoint i) h hi

/-- **Sharing the corners.**  The new circles cut the polygon `R` of the old diagram into the
region `T`, a set `O` that is empty or a region, and a set `Z` away from the old crossings.  With
`T` an open disc, its corners are those of `R` and those of `T` and `O` on the new circles, less
those of `O`. -/
theorem isPolygonRegion_of_split {R T O Z : Set D.Surface} {n m a b t : ℕ}
    (hR : IsPolygonRegion univ (circleSet D.lower) (circleSet D.upper) n R)
    (hT : ∃ y ∈ univ \ (circleSet P.addPair.lower ∪ circleSet P.addPair.upper),
      T = connectedComponentIn
        (univ \ (circleSet P.addPair.lower ∪ circleSet P.addPair.upper)) y)
    (hTdisc : Nonempty (T ≃ₜ Metric.ball (0 : ℂ) 1))
    (hO : O = ∅ ∨ ∃ y, O = connectedComponentIn
      (univ \ (circleSet P.addPair.lower ∪ circleSet P.addPair.upper)) y)
    (hTR : T ⊆ R) (hOR : O ⊆ R) (hdis : Disjoint T O)
    (hcov : R \ (range P.a ∪ range P.b) ⊆ T ∪ O ∪ Z)
    (hZ : Disjoint (closure Z) (circleSet D.lower ∩ circleSet D.upper))
    (hcount : ∀ c : (circleSet P.addPair.lower ∩ circleSet P.addPair.upper : Set D.Surface) →
        OpenPartialHomeomorph (univ : Set D.Surface) ℂ,
      (∀ p : (circleSet P.addPair.lower ∩ circleSet P.addPair.upper : Set D.Surface),
        IsCrossingChart univ (circleSet P.addPair.lower) (circleSet P.addPair.upper) p.1 (c p)) →
      {d : (circleSet P.addPair.lower ∩ circleSet P.addPair.upper : Set D.Surface) × ZMod 4 |
        cornerSet (c d.1) d.2 ⊆ O}.encard = m ∧
      (P.newCorners c O).encard = a ∧ (P.newCorners c T).encard = b)
    (ht : t + m = n + a + b) :
    IsPolygonRegion univ (circleSet P.addPair.lower) (circleSet P.addPair.upper) t T := by
  classical
  obtain ⟨⟨y₀, -, hRy⟩, -, -, hall⟩ := isPolygonRegion_iff_forall.1 hR
  set X := circleSet P.addPair.lower ∩ circleSet P.addPair.upper
  set X₀ := circleSet D.lower ∩ circleSet D.upper
  have hX₀ : X₀ ⊆ X := fun p hp => by
    show p ∈ circleSet P.addPair.lower ∩ circleSet P.addPair.upper
    rw [P.circleSet_lower, P.circleSet_upper]
    exact ⟨Or.inr hp.1, Or.inr hp.2⟩
  -- at the old crossings one chart serves both diagrams
  have hsel : ∀ p : X, ∃ c, IsCrossingChart univ (circleSet P.addPair.lower)
      (circleSet P.addPair.upper) p.1 c ∧
      ((p : D.Surface) ∈ X₀ →
        IsCrossingChart univ (circleSet D.lower) (circleSet D.upper) p.1 c) := by
    intro p
    by_cases hp : (p : D.Surface) ∈ X₀
    · obtain ⟨e, ht', hps, he0, hsub, hax⟩ := exists_crossing_chart D hp
        ((P.isClosed_range.1.union P.isClosed_range.2).isOpen_compl.mem_nhds (P.notMem_new hp))
      refine ⟨CornerChart.onUniv e, CornerChart.isCrossingChart_onUniv ht' hps he0 fun x hx => ?_,
        fun _ => CornerChart.isCrossingChart_onUniv ht' hps he0 hax⟩
      rw [P.circleSet_lower, P.circleSet_upper]
      have hn := hsub hx
      simp only [mem_compl_iff, mem_union, not_or] at hn
      simpa [hn.1, hn.2] using hax x hx
    · obtain ⟨c, hc⟩ := P.addPair.exists_isCrossingChart p.2
      exact ⟨c, hc, fun h => absurd h hp⟩
  choose c hc hc₀ using hsel
  obtain ⟨hm, ha, hb⟩ := hcount c hc
  set ι : X₀ × ZMod 4 → X × ZMod 4 := fun d => (⟨d.1, hX₀ d.1.2⟩, d.2)
  have hι : Injective ι := fun u v he => Prod.ext
    (Subtype.ext (congrArg (fun d : X × ZMod 4 => (d.1 : D.Surface)) he))
    (congrArg Prod.snd he :)
  set old : Set D.Surface → Set (X × ZMod 4) := fun A =>
    {d | (d.1 : D.Surface) ∈ X₀ ∧ cornerSet (c d.1) d.2 ⊆ A}
  have hnew : ∀ p : X, (p : D.Surface) ∈ X₀ ↔ (p : D.Surface) ∉ range P.a ∪ range P.b := by
    refine fun p => ⟨P.notMem_new, fun hn => ?_⟩
    have hp : (p : D.Surface) ∈ circleSet P.addPair.lower ∩ circleSet P.addPair.upper := p.2
    rw [P.circleSet_lower, P.circleSet_upper] at hp
    exact ⟨hp.1.resolve_left fun h => hn (Or.inl h), hp.2.resolve_left fun h => hn (Or.inr h)⟩
  have hsplit : ∀ A, {d : X × ZMod 4 | cornerSet (c d.1) d.2 ⊆ A}.encard =
      (old A).encard + (P.newCorners c A).encard := fun A => by
    rw [← encard_union_eq (disjoint_left.2 fun d hd hd' => P.notMem_new hd.1 hd'.1)]
    refine congrArg Set.encard (ext fun d => ⟨fun hd => ?_, fun hd => hd.elim And.right And.right⟩)
    by_cases h : (d.1 : D.Surface) ∈ X₀
    · exact Or.inl ⟨h, hd⟩
    · exact Or.inr ⟨not_not.1 fun h' => h ((hnew d.1).2 h'), hd⟩
  have hOcc : ∀ p j, (cornerSet (c p) j ∩ O).Nonempty → cornerSet (c p) j ⊆ O := fun p j hm' => by
    rcases hO with rfl | ⟨y, rfl⟩
    · simp at hm'
    · exact ((hc p).cornerSet_subset_iff j y).2 hm'
  have hTcc : ∀ p j, (cornerSet (c p) j ∩ T).Nonempty → cornerSet (c p) j ⊆ T := fun p j hm' => by
    obtain ⟨y, -, rfl⟩ := hT
    exact ((hc p).cornerSet_subset_iff j y).2 hm'
  have hold : old T ∪ old O = ι '' {d : X₀ × ZMod 4 | cornerSet (c (ι d).1) d.2 ⊆ R} := by
    ext ⟨p, j⟩
    constructor
    · intro hd
      have hp : (p : D.Surface) ∈ X₀ ∧ cornerSet (c p) j ⊆ R :=
        hd.elim (fun h => ⟨h.1, h.2.trans hTR⟩) fun h => ⟨h.1, h.2.trans hOR⟩
      exact ⟨(⟨p, hp.1⟩, j), hp.2, rfl⟩
    · rintro ⟨⟨q, j'⟩, hq, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
      have hq' : (q : D.Surface) ∉ closure Z := fun h => disjoint_left.1 hZ h q.2
      set p : X := (ι (q, j')).1
      obtain ⟨x, hx, hxZ⟩ : ∃ x ∈ cornerSet (c p) j', x ∉ closure Z := by
        by_contra hcon
        push Not at hcon
        refine hq' ?_
        have := INV.mem_closure_of_cornerSet_subset (R := closure Z) (hc p) (j := j') hcon
        rwa [closure_closure] at this
      have hxoff := ((hc p).cornerSet_subset j' hx).2
      rw [P.circleSet_lower, P.circleSet_upper] at hxoff
      have hmem := hcov ⟨hq hx, fun h => hxoff (h.imp (fun h => Or.inl h) fun h => Or.inl h)⟩
      rcases hmem with (hxT | hxO) | hxZ'
      · exact Or.inl ⟨q.2, hTcc _ _ ⟨x, hx, hxT⟩⟩
      · exact Or.inr ⟨q.2, hOcc _ _ ⟨x, hx, hxO⟩⟩
      · exact absurd (subset_closure hxZ') hxZ
  have holdn : (old T).encard + (old O).encard = n := by
    rw [← encard_union_eq, hold, hι.injOn.encard_image]
    · exact hall (fun q => c (ι (q, 0)).1) fun q => hc₀ _ q.2
    · refine disjoint_left.2 fun d hd hd' => ?_
      obtain ⟨x, hx⟩ := cornerSet_nonempty (c d.1) d.2
      exact disjoint_left.1 hdis (hd.2 hx) (hd'.2 hx)
  refine ⟨hT, hTdisc, c, hc, ?_⟩
  rw [hsplit O, ha] at hm
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (old T).encard = k :=
    ENat.ne_top_iff_exists.1 (fun h => by simp [h] at holdn) |>.imp fun _ => Eq.symm
  obtain ⟨l, hl⟩ : ∃ l : ℕ, (old O).encard = l :=
    ENat.ne_top_iff_exists.1 (fun h => by simp [h] at holdn) |>.imp fun _ => Eq.symm
  rw [hk, hl] at holdn
  rw [hl] at hm
  rw [hsplit T, hk, hb]
  norm_cast at holdn hm ⊢
  omega

end PairData

end FurtherProofs.RationalSurgery.FloerAnalysis.BP

end
