/-
A given skein and flat links with the colours of a theory beside it.
-/
import Canon.Lemmas.FurtherNotions.ColouredCylinder.Proofs.FlatSpan
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.FlatColours

/-!
# A given skein and flat links with the colours of a theory

Modulo the radical the skeins of a thickened punctured surface are spanned by a given skein near the
height zero with framed links beside it, which pass there close to the marked points as flat strips.
The numbers of strips may be restricted to the colours of the theory.

## Main results

* `FurtherNotions.ColouredCylinder.radical_sup_span_colours_eq_top`
-/

open scoped Manifold ContDiff
open BordismB Metric Set Skein WRT
open FurtherNotions.FlatCrossing FurtherNotions.MarkedPoints FurtherNotions.PointAction

noncomputable section

namespace FurtherNotions.ColouredCylinder

variable {S : ClosedOrientedManifold 2} [ConnectedSpace S.carrier] {κ : Type*} [Finite κ]
  [Nonempty κ] {c : κ → S.carrier} {E : κ → ℂ → S.carrier}
  (hEl : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (E i)) (hE0 : ∀ i, E i 0 = c i)
  {e : κ → ℂ × ℝ → QuantumRep.punctured (range c) × ℝ}
  (heT : IsTubes ((𝓡 2).prod 𝓘(ℝ, ℝ)) (annulus ×ˢ univ) e)
  (he : ∀ i, ∀ v ∈ annulus, ∀ z, Prod.map Subtype.val id (e i (v, z)) = (E i v, z))
include hEl hE0 heT he

omit [ConnectedSpace S.carrier] [Nonempty κ] hEl hE0 in
/-- A framed link that lies in the tubes at the heights between `-a` and `a` lies in an open set
which consists of the tubes at these heights and is closed in the tubes a little above them. -/
theorem exists_openTubes {a : ℝ}
    {J : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (QuantumRep.punctured (range c) × ℝ)}
    (hJ : ∀ y ∈ J, |y.2| ≤ a → ∃ i, ∃ v ∈ annulus, e i (v, y.2) = y) :
    ∃ B > a, ∃ V : Set (QuantumRep.punctured (range c) × ℝ), IsOpen V ∧ (J : Set _) ⊆ V ∧
      IsTubes ((𝓡 2).prod 𝓘(ℝ, ℝ)) (annulus ×ˢ Ioo (-B) B) e ∧
      (∀ i, ∀ q ∈ annulus ×ˢ Ioo (-B) B, e i q ∈ V) ∧
      (∀ K ⊆ V, IsCompact K → ∃ Q ⊆ annulus, IsCompact Q ∧
        ∀ i, ∀ v ∈ annulus, ∀ z ∈ Ioo (-B) B, e i (v, z) ∈ K → v ∈ Q) ∧
      ∀ y ∈ V, |y.2| ≤ a → ∃ i, ∃ v ∈ annulus, e i (v, y.2) = y := by
  have hez : ∀ i, ∀ v ∈ annulus, ∀ z, (e i (v, z)).2 = z := fun i v hv z =>
    congrArg Prod.snd (he i v hv z)
  have hO : IsOpen (annulus ×ˢ univ : Set (ℂ × ℝ)) := isOpen_annulus.prod isOpen_univ
  have hT : IsOpen (⋃ i, e i '' (annulus ×ˢ univ)) := isOpen_iUnion fun i =>
    Manifold.isOpen_image_of_isLocalDiffeomorphAt hO (heT.isLocalDiffeomorphAt i)
  -- the link lies in the tubes also at heights a little above `a`
  obtain ⟨B, haB, hB⟩ : ∃ B > a, ∀ y ∈ J, |y.2| ≤ B → y ∈ ⋃ i, e i '' (annulus ×ˢ univ) := by
    have hJT : ∀ y ∈ (J : Set _) \ ⋃ i, e i '' (annulus ×ˢ univ), a < |y.2| := fun y hy => by
      by_contra h
      obtain ⟨i, v, hv, hvy⟩ := hJ y hy.1 (not_lt.1 h)
      exact hy.2 (mem_iUnion.2 ⟨i, _, ⟨hv, trivial⟩, hvy⟩)
    have hc := ((J.isCompact_coe.diff hT).image (f := fun y => |y.2|) (by fun_prop)).isClosed
    obtain ⟨B, haB, hB⟩ := (mem_nhdsGE_iff_exists_Icc_subset (a := a)).1 (mem_nhdsWithin_of_mem_nhds
      (hc.isOpen_compl.mem_nhds fun ⟨y, hy, h⟩ => (hJT y hy).ne' h))
    exact ⟨B, haB, fun y hy hyB => by_contra fun h =>
      hB ⟨(hJT y ⟨hy, h⟩).le, hyB⟩ ⟨y, ⟨hy, h⟩, rfl⟩⟩
  refine ⟨B, haB, {y | B < |y.2|} ∪ ⋃ i, e i '' (annulus ×ˢ univ),
    (isOpen_lt continuous_const (by fun_prop)).union hT,
    fun y hy => or_iff_not_imp_left.2 fun h => hB y hy (not_lt.1 h),
    ⟨fun i y hy => heT.isLocalDiffeomorphAt i y ⟨hy.1, trivial⟩,
      fun i j y hy y' hy' => heT.eq_of_eq i j y ⟨hy.1, trivial⟩ y' ⟨hy'.1, trivial⟩⟩,
    fun i q hq => Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ ⟨hq.1, trivial⟩⟩),
    fun K hKV hK => ?_, fun y hy hya => ?_⟩
  · have hKB : IsCompact (K ∩ {y | |y.2| ≤ B}) :=
      hK.inter_right (isClosed_le (by fun_prop) continuous_const)
    have hc := heT.isCompact_preimage hO hKB fun y hy =>
      (hKV hy.1).resolve_left fun h => (lt_of_lt_of_le (a := B) (b := |y.2|) h hy.2).false
    refine ⟨⋃ i, Prod.fst '' {q ∈ annulus ×ˢ univ | e i q ∈ K ∩ {y | |y.2| ≤ B}},
      iUnion_subset fun i => ?_, isCompact_iUnion fun i => (hc i).image continuous_fst,
      fun i v hv z hz h => mem_iUnion.2 ⟨i, _, ⟨⟨hv, trivial⟩, h, ?_⟩, rfl⟩⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact hq.1.1
    · rw [mem_ofPred_eq, hez i v hv]
      exact abs_le.2 ⟨hz.1.le, hz.2.le⟩
  · rcases hy with h | h
    · exact absurd (haB.trans h) (not_lt.2 hya)
    · obtain ⟨i, ⟨v, z⟩, hv, rfl⟩ := mem_iUnion.1 h
      exact ⟨i, v, hv.1, by rw [hez i v hv.1]⟩

/-- **A given skein and flat links with the colours of a theory beside it.**  Let a combination of
framed links at heights between `-a` and `a`, away from the marked points, not lie in the radical.
Modulo the radical every skein of the thickened punctured surface is a combination of this one with
framed links beside it, which at these heights consist of flat strips close to the marked points;
the numbers of these strips are colours of the theory. -/
theorem radical_sup_span_colours_eq_top {p : ℕ} (hp : 3 ≤ p) {A : ℂˣ} (hA : orderOf A = 2 * p)
    {a m r : ℝ} (ha : 0 < a) (hr : 0 < r) (hm : 0 < m - r) (hm1 : m + r < 1) {σ : Type*}
    {s : Finset σ} (w : σ → ℂ)
    {L : σ → FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (QuantumRep.punctured (range c) × ℝ)}
    (hLa : ∀ k ∈ s, ∀ y ∈ L k, |y.2| ≤ a ∧ ∀ i, (y.1 : S.carrier) ∉ E i '' ball 0 1)
    (hL : ∑ k ∈ s, w k • SkeinModule.mk (puncturedOrientation S (range c)) ℂ A (L k) ∉
      QuantumRep.radical (puncturedOrientation S (range c)) A) :
    QuantumRep.radical (puncturedOrientation S (range c)) A ⊔ Submodule.span ℂ
      {x | ∃ (J : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (QuantumRep.punctured (range c) × ℝ))
          (N : κ → ℕ), (∀ i, N i ∈ theoryColours p) ∧ IsFlat annulus e a m r N J ∧
        (∀ y ∈ J, |y.2| ≤ a → ∃ i, ∃ v ∈ annulus, e i (v, y.2) = y) ∧
        ∑ k ∈ s, w k • SkeinModule.mk (puncturedOrientation S (range c)) ℂ A ((L k).union J) =
          x} = ⊤ := by
  refine eq_top_iff.2 ((radical_sup_span_flat_eq_top hEl hE0 heT he hp hA ha hr hm hm1 w hLa
    hL).ge.trans (sup_le le_sup_left (Submodule.span_le.2 ?_)))
  rintro _ ⟨J, N, hJ, hJe, rfl⟩
  obtain ⟨B, haB, V, hV, hJV, heT', heV, hVQ, hVe⟩ := exists_openTubes heT he hJe
  have : SecondCountableTopology S.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) S.carrier
  refine SetLike.le_def.1 (sup_le_sup_left (Submodule.span_mono ?_) _)
    (sum_mk_union_mem_radical_sup_span_colours (o := puncturedOrientation S (range c)) (by simp) hp
      hA ha haB heT' hr hm hm1 hV heV hVQ hJ hJV w (s := s) (L := L) fun k hk =>
        disjoint_left.2 fun y hy hyV => ?_)
  · rintro _ ⟨J', ⟨hJ'V, N', hJ', hN'⟩, rfl⟩
    exact ⟨J', N', hN', hJ', fun y hy => hVe y (hJ'V hy), rfl⟩
  · obtain ⟨h1, h2⟩ := hLa k hk y hy
    obtain ⟨i, v, hv, h⟩ := hVe y hyV h1
    exact h2 i ⟨v, mem_ball_zero_iff.2 hv.2,
      (congrArg Prod.fst ((he i v hv y.2).symm.trans (congrArg _ h)))⟩

end FurtherNotions.ColouredCylinder
