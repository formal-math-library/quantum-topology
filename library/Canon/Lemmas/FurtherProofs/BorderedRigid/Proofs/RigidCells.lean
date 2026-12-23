/-
Rigid domains of nice bordered diagrams are cells.
-/
import Canon.Lemmas.FurtherProofs.BorderedRigid.Proofs.CapClosing
import Canon.Lemmas.FurtherProofs.BorderedRigid.CircleSum
import Canon.Lemmas.FurtherProofs.BorderedRigid.Proofs.ClosingCells

/-!
# Rigid domains are cells

A domain of index one of a nice bordered diagram, without chords or with one chord, is an embedded
bigon, square or half strip.  For the proof the diagram is capped: two generators and a chord
determine which arcs are free, and the circles of the cap are chosen to cross these.

## Main results

* `FurtherProofs.BorderedRigid.nonempty_cell`: rigid domains without chords are cells.
* `FurtherProofs.BorderedRigid.nonempty_cell_singleton`: so are those with one chord.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric Filter HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Cells
open BorderedFloer BorderedFloer.Gluing FurtherProofs.BorderedNice SymmetricProductSpace
open FloerTheory.BorderedPairing

noncomputable section

namespace FurtherProofs.BorderedRigid

variable {k : ℕ} {Z : PointedMatchedCircle k} (C : AnalyticBorderedDiagram Z.reverse)
  {H : AnalyticBorderedDiagram Z}

/-- A matched set is the points of a tuple. -/
theorem exists_points_eq {Y : Type*} [TopologicalSpace Y] {d : ℕ} {a b : Fin d → Set Y}
    (ha : Pairwise fun i i' => Disjoint (a i) (a i'))
    (hb : Pairwise fun i i' => Disjoint (b i) (b i')) {S : Set Y} (hS : IsMatched a b S) :
    ∃ z ∈ torus a ∩ torus b, ∀ q, q ∈ points z ↔ q ∈ S := by
  obtain ⟨e, he⟩ := nonempty_torus_equiv ha hb
  set z := e.symm ⟨S, hS⟩
  obtain ⟨t, -, ht⟩ := z.2.1
  refine ⟨z.1, z.2, fun q => ?_⟩
  have h := he z t ht
  rw [Equiv.apply_symm_apply] at h
  rw [← ht, show S = range t from h]
  exact mem_points_mk

/-- The union of the first family of a pair. -/
theorem union_false_eq {G : AnalyticBorderedDiagram Z} {P : CurvePair (Capped C G) (curveCount C G)}
    (hP : ∀ i, P.curve false i = lowerFamily C G i) :
    P.union false = circleSet (lowerCircle C G) := by
  rw [CurvePair.union, show P.curve false = lowerFamily C G from funext hP]
  exact (lowerIndex C G).surjective.iUnion_comp fun i => range (lowerCircle C G i)

/-- The union of the second family of a pair. -/
theorem union_true_eq {G : AnalyticBorderedDiagram Z} {γ : Fin C.genus → Circle → Capped C G}
    {b : Fin G.genus → Circle → Capped C G} {P : CurvePair (Capped C G) (curveCount C G)}
    (hP : ∀ i, P.curve true i = upperFamily γ b i) :
    P.union true = (⋃ l, range (γ l)) ∪ ⋃ j, range (b j) := by
  rw [CurvePair.union, show P.curve true = upperFamily γ b from funext hP]
  exact betaUnion_stageSystem (n := 0) Fin.elim0

variable {C} in
/-- **The tuple of a generator**: its points, the end of an arc on the collar and a crossing on
every other circle of the cap. -/
theorem exists_completion {G : AnalyticBorderedDiagram Z} {F : Finset (Fin (2 * k))}
    {γ : Fin C.genus → Circle → Capped C G} {l₀ : Fin C.genus}
    {ι : {l // l ≠ l₀} ≃ Fin C.alphaCount ⊕ F} (hγ : IsCapSystem C G γ)
    (h₀ : γ l₀ = collar C G) (hι : ∀ (l : {l // l ≠ l₀}) i,
      (∃ t, γ l t ∈ range (lowerCircle C G i)) ↔ i = capIndex C G (ι l))
    {p : {l // l ≠ l₀} → Capped C G} (hp : ∀ l : {l // l ≠ l₀}, p l ∈ range (γ l))
    (hpL : ∀ l, p l ∈ circleSet (lowerCircle C G))
    {P : CurvePair (Capped C G) (curveCount C G)}
    (hP : ∀ i, P.curve false i = lowerFamily C G i)
    (hP' : ∀ i, P.curve true i = upperFamily γ (betaFamily C G) i) (x : G.Generator)
    {q : Fin (4 * k)} (hq : Z.matching q ∉ G.occupied x)
    (hF : ∀ m, m ∈ F ↔ m ∉ G.occupied x ∧ m ≠ Z.matching q) :
    ∃ z ∈ torus (P.circles false) ∩ torus (P.circles true),
      (∀ a ∈ G.alphaSet ∩ G.betaSet, (right C G a ∈ points z ↔ a ∈ x.1)) ∧
        (∀ q', collarEnd C G q' ∈ points z ↔ q' = q) ∧
          ∀ r ∉ closure (outer C G), (r ∈ points z ↔ r ∈ range p) := by
  have hS := isMatched_completion hγ h₀ hι hp hpL x hq hF
  rw [← isMatched_comp _ _ (lowerIndex C G) (upperIndex C G)] at hS
  have hc : P.circles false = (fun i => range (lowerCircle C G i)) ∘ lowerIndex C G :=
    funext fun i => congrArg range (hP i)
  have hc' : P.circles true = (fun j => range (Sum.elim γ (betaFamily C G) j :
      Circle → GluedSurface C G)) ∘ upperIndex C G := funext fun i => congrArg range (hP' i)
  rw [← hc, ← hc'] at hS
  obtain ⟨z, hz, hzS⟩ := exists_points_eq (NICE.pairwise_disjoint_circles P false)
    (NICE.pairwise_disjoint_circles P true) hS
  have hout : ∀ {a}, a ∈ G.betaSet → a ∈ (right C G).source ∧ right C G a ∈ outer C G := by
    intro a ha
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 ha
    exact ⟨outside_subset_source C G (beta_mem_compl j t), _, beta_mem_compl j t, rfl⟩
  have hxβ : ∀ {a}, a ∈ x.1 → a ∈ G.betaSet := fun ha => (x.2.1 ha).2
  refine ⟨z, hz, fun a ha => ?_, fun q' => ?_, fun r hr => ?_⟩ <;> rw [hzS]
  · refine ⟨?_, fun h => .inr (.inl ⟨a, h, rfl⟩)⟩
    rintro (h | ⟨a', ha', h⟩ | ⟨l, h⟩)
    · exact absurd (h ▸ (hout ha.2).2) (collar_notMem_outer C G _)
    · exact (right C G).injOn (hout (hxβ ha')).1 (hout ha.2).1 h ▸ ha'
    · obtain ⟨t, ht⟩ := hp l
      exact absurd ((ht.trans h) ▸ (hout ha.2).2) (hγ.notMem_outer l t)
  · refine ⟨?_, fun h => .inl (by rw [h])⟩
    rintro (h | ⟨a, ha, h⟩ | ⟨l, h⟩)
    · exact collarEnd_injective h
    · exact absurd (h ▸ (hout (hxβ ha)).2) (collar_notMem_outer C G _)
    · exact absurd (h ▸ hp l) (disjoint_left.1 (hγ.disjoint l.2.symm) (h₀ ▸ mem_range_self _))
  · refine ⟨?_, fun h => .inr (.inr h)⟩
    rintro (rfl | ⟨a, ha, rfl⟩ | h)
    · exact absurd (collar_mem_closure_outer C G _) hr
    · exact absurd (subset_closure (hout (hxβ ha)).2) hr
    · exact h

/-- **Completed generators.**  If a generator and an arc that it does not occupy cover the same arcs
as another one and another arc, then they are completed in a closing by the ends of these arcs. -/
theorem exists_isClosedPair {x y : H.Generator}
    {i j : Fin (4 * k)} (hi : Z.matching i ∉ H.occupied x) (hj : Z.matching j ∉ H.occupied y)
    (hij : insert (Z.matching i) (H.occupied x) = insert (Z.matching j) (H.occupied y)) :
    ∃ (P : CurvePair (Capped C (halved H)) (curveCount C (halved H)))
      (s e : OpenPartialHomeomorph H.Surface (Capped C (halved H)))
      (c : Fin (4 * k) → Capped C (halved H)) (z w : SymmetricProductSpace _ _),
      IsClosing H s e P c ∧ IsClosedPair s e P c x y i j z w := by
  classical
  set F : Finset (Fin (2 * k)) := (insert (Z.matching i) (H.occupied x))ᶜ with hF
  have hcard : F.card + 1 = k := by
    have h4 := i.2
    rw [hF, Finset.card_compl, Finset.card_insert_of_notMem hi, CurveArcs.card_occupied,
      Fintype.card_fin]
    omega
  have hFx : ∀ m, m ∈ F ↔ m ∉ H.occupied x ∧ m ≠ Z.matching i := fun m => by
    simp [hF, and_comm]
  have hFy : ∀ m, m ∈ F ↔ m ∉ H.occupied y ∧ m ≠ Z.matching j := fun m => by
    simp [hF, hij, and_comm]
  obtain ⟨γ, l₀, ι, hγ, h₀, hι⟩ := exists_isCapSystem_of_card C (halved H) hcard
  obtain ⟨P, hP, hP', -⟩ := (isFreeSystem_betaFamily hγ).exists_curvePair
  have hρ : (3 / 4 : ℝ) ∈ Ioo (1 / 2 : ℝ) 1 := by norm_num
  have hcl := isClosing hγ (union_false_eq C hP) (union_true_eq C hP') hρ
  choose t ht using fun l => (hι l (capIndex C (halved H) (ι l))).2 rfl
  obtain ⟨z, hz, hzx, hze, hzc⟩ := exists_completion hγ h₀ hι (p := fun l => γ l (t l))
    (fun l => mem_range_self _) (fun l => mem_iUnion.2 ⟨_, ht l⟩) hP hP' x hi hFx
  obtain ⟨w, hw, hwy, hwe, hwc⟩ := exists_completion hγ h₀ hι (p := fun l => γ l (t l))
    (fun l => mem_range_self _) (fun l => mem_iUnion.2 ⟨_, ht l⟩) hP hP' y hj hFy
  exact ⟨P, _, _, _, z, w, hcl, hz, hw, hzx, hwy, hze, hwe,
    fun p _ hp => (hzc p hp).trans (hwc p hp).symm⟩

include C in
/-- **The sectors at the ends of an arc** determine which generator has a point on it. -/
theorem occupied_sub (hk : 0 < k) {n : H.Surface → ℤ} {x y : H.Generator}
    (hn : Boundedness.IsPositiveDomain H x y n) (h0 : ∀ a ∈ H.alphaSet ∪ H.betaSet, n a = 0)
    (m : Fin (2 * k)) :
    ((if m ∈ H.occupied y then 1 else 0) - if m ∈ H.occupied x then 1 else 0 : ℤ) =
      ∑ q with Z.matching q = m, (n (H.sectorPoint q.castSucc) - n (H.sectorPoint q.succ)) := by
  obtain ⟨γ, hγ⟩ := exists_isCapSystem C (halved H) hk
  obtain ⟨P, hP, hP', -⟩ := (isFreeSystem_betaFamily hγ).exists_curvePair
  have hρ : (3 / 4 : ℝ) ∈ Ioo (1 / 2 : ℝ) 1 := by norm_num
  have hcirc : P.circles false ((lowerIndex C (halved H)).symm (.inr m)) =
      gluedArc C (halved H) m := by
    rw [← range_gluedArcCircle]
    refine (congrArg range (hP _)).trans ?_
    rw [lowerFamily, Equiv.apply_symm_apply]
    rfl
  refine (isClosing hγ (union_false_eq C hP) (union_true_eq C hP') hρ).occupied_sub hn h0
    (i := (lowerIndex C (halved H)).symm (.inr m)) (fun a ha => ?_) fun q => ?_
  · rw [hcirc]
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 ha.2
    have hd := notMem_disc (halved H) (beta_notMem (halved H) j t)
      (ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1))
    exact ⟨mem_arc_of_right C (halved H) hd,
      fun h => (mem_gluedArc_iff C (halved H) m _).2 (.inr (.inl ⟨_, ⟨h, hd⟩, rfl⟩))⟩
  · rw [hcirc]
    exact collar_mem_gluedArc_iff C (halved H) q m

include C in
/-- **Rigid domains without chords are cells.** -/
theorem nonempty_cell_nil (hk : 0 < k) (hnice : IsNiceBordered H) {n : H.Surface → ℤ}
    {x y : H.Generator} (hn : n ∈ rigidDomains H x y []) :
    Nonempty (FloerTheory.BorderedNice.Cell H x y [] n) := by
  have hocc : H.occupied x = H.occupied y := by
    ext m
    have h := occupied_sub C hk hn.2.1 hn.1 m
    simp only [hn.2.2.1, sectorProfile_nil, Nat.cast_zero, sub_self, Finset.sum_const_zero] at h
    by_cases hx : m ∈ H.occupied x <;> by_cases hy : m ∈ H.occupied y <;> simp_all
  obtain ⟨m, hm⟩ : ∃ m, m ∉ H.occupied x := by
    by_contra h
    push Not at h
    have := CurveArcs.card_occupied x
    rw [Finset.eq_univ_iff_forall.2 h, Finset.card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨i, rfl⟩ : ∃ i, Z.matching i = m := by
    obtain ⟨i, hi⟩ := Finset.card_pos.1 (Z.card_fiber m ▸ (by norm_num : 0 < 2))
    exact ⟨i, (Finset.mem_filter.1 hi).2⟩
  obtain ⟨P, s, e, c, z, w, h, hp⟩ := exists_isClosedPair C hm (hocc ▸ hm) (by rw [hocc])
  exact h.nonempty_cell_nil hnice hn hp

include C in
/-- **Rigid domains with one chord are cells.** -/
theorem nonempty_cell_singleton (hk : 0 < k) (hnice : IsNiceBordered H) {n : H.Surface → ℤ}
    {x y : H.Generator} {c : Fin (4 * k) × Fin (4 * k)} (hc : c.1 < c.2)
    (hm : Z.matching c.1 ≠ Z.matching c.2) (hn : n ∈ rigidDomains H x y [{c}]) :
    Nonempty (FloerTheory.BorderedNice.Cell H x y [{c}] n) := by
  have hocc : ∀ m, ((if m ∈ H.occupied y then 1 else 0) - if m ∈ H.occupied x then 1 else 0 : ℤ) =
      (if Z.matching c.2 = m then 1 else 0) - if Z.matching c.1 = m then 1 else 0 := fun m => by
    have hjump : ∀ q : Fin (4 * k), n (H.sectorPoint q.castSucc) - n (H.sectorPoint q.succ) =
        (if q = c.2 then 1 else 0) - if q = c.1 then 1 else 0 := fun q => by
      have hlt : (c.1 : ℕ) < c.2 := hc
      rw [hn.2.2.1, hn.2.2.1, sectorProfile_singleton, sectorProfile_singleton, Fin.val_succ,
        Fin.val_castSucc]
      simp only [Fin.ext_iff]
      split_ifs <;> omega
    rw [occupied_sub C hk hn.2.1 hn.1 m, Finset.sum_congr rfl fun q _ => hjump q,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp
  have hx : Z.matching c.2 ∉ H.occupied x := fun h => by
    have := hocc (Z.matching c.2)
    rw [if_pos h, if_pos rfl, if_neg hm] at this
    split_ifs at this <;> omega
  have hy : Z.matching c.1 ∉ H.occupied y := fun h => by
    have := hocc (Z.matching c.1)
    rw [if_pos h, if_pos rfl, if_neg hm.symm] at this
    split_ifs at this <;> omega
  obtain ⟨P, s, e, c', z, w, h, hp⟩ := exists_isClosedPair C hx hy <| by
    ext m
    have := hocc m
    rw [Finset.mem_insert, Finset.mem_insert, eq_comm, eq_comm (a := m)]
    by_cases h1 : m ∈ H.occupied x <;> by_cases h2 : m ∈ H.occupied y <;>
      by_cases h3 : Z.matching c.2 = m <;> by_cases h4 : Z.matching c.1 = m <;> simp_all
  exact h.nonempty_cell_chord hnice hc hn hp

end FurtherProofs.BorderedRigid

end
