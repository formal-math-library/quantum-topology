/-
Gauss diagrams read from the places of the crossings of a plane diagram.
-/
import Canon.Bridge.Proofs.Virtual.GaussMovesBack
import Canon.Lemmas.GaussDiagram.PlaneDiagram
import Canon.Other.Proofs.Lemmas.Knot.Virtual.GaussPlaces
import Canon.Virtual.GaussDiagramOf

/-!
# Gauss diagrams read from placed crossings

`Canon.GaussDiagram.IsReadFrom` reads a Gauss diagram from places on circles of length one, two for
each crossing, and from the signs of the crossings.  Here the crossings are those of a plane
diagram, and the result is compared with the official Gauss diagrams of the plane diagram.

## Main definitions and results

* `Published3.Links.PlacedCrossings.IsListing`: places and signs list the crossings of a diagram.
* `Published3.Links.PlacedCrossings.exists_isListing`: every plane diagram has such a list.
* `Published3.Links.PlacedCrossings.isReadFrom_iff`: what is read from it are the Gauss diagrams.
-/

noncomputable section

open Real Function Canon GaussDiagramB

namespace Published3.Links.PlacedCrossings

variable {n : ℕ}

/-- The ends of the arrows of a Gauss diagram whose circles list them in the order of their
parameters, as places on circles of length one. -/
private theorem exists_followsParameters {G : GaussDiagramB n}
    {ends : Fin n → List (Fin G.arrows × Bool)} {θ : Fin G.arrows × Bool → ℝ}
    (hends : ∀ i, G.circle i = (ends i : Cycle (Fin G.arrows × Bool)))
    (hinc : ∀ i, (ends i).Pairwise fun e e' => θ e < θ e')
    (hθ : ∀ e, 0 ≤ θ e ∧ θ e < 2 * π) :
    ∃ v : Fin G.arrows × Bool → Fin n × ℝ,
      (∀ e, (∀ i, e ∈ ends i ↔ (v e).1 = i) ∧ θ e = 2 * π * (v e).2) ∧
        G.toSuccessor.FollowsParameters (v ∘ endFlip G.arrows) := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  choose circ hcirc using G.mem_iff
  have hmem (x) : x ∈ ends (circ x) := by
    rw [← Cycle.mem_coe_iff, ← hends]
    exact (hcirc x _).2 rfl
  have huniq {x i} (hx : x ∈ ends i) : circ x = i := by
    refine ((hcirc x i).1 ?_).symm
    rw [hends, Cycle.mem_coe_iff]
    exact hx
  let v (x : Fin G.arrows × Bool) : Fin n × ℝ := (circ x, θ x / (2 * π))
  have hmul (x) : 2 * π * (v x).2 = θ x := mul_div_cancel₀ _ h2π.ne'
  have hI (x) : 0 ≤ (v x).2 ∧ (v x).2 < 1 :=
    ⟨div_nonneg (hθ x).1 h2π.le, (div_lt_one h2π).2 (hθ x).2⟩
  have hfl (x) : endFlip G.arrows (endFlip G.arrows x) = x := by simp
  have hnext (w) : G.next w = (ends (circ w)).next w (hmem w) := G.next_eq_list_next hends (hmem w)
  refine ⟨v, fun e => ⟨fun i => ⟨huniq, fun h => h ▸ hmem e⟩, (hmul e).symm⟩,
    fun x y h => (endFlip G.arrows).injective ?_, fun x => ?_, fun x z hz => ?_, ?_⟩
  · obtain ⟨h1, k, hk⟩ := h
    simp only [comp_apply] at h1 hk
    have hx := hI (endFlip _ x)
    have hy := hI (endFlip _ y)
    have hk1 : |(k : ℝ)| < 1 := abs_lt.2 ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩
    have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hk1)
    rw [hk0, Int.cast_zero, add_zero] at hk
    have hθxy : θ (endFlip _ x) = θ (endFlip _ y) := by rw [← hmul, ← hmul, hk]
    by_contra hne
    have hpw : (ends (circ (endFlip _ x))).Pairwise fun a b => θ a ≠ θ b := (hinc _).imp ne_of_lt
    have : Std.Symm fun a b : Fin G.arrows × Bool => θ a ≠ θ b := ⟨fun _ _ h => h.symm⟩
    exact hpw.forall (hmem _) ((show circ _ = circ _ from h1) ▸ hmem _) hne hθxy
  · obtain ⟨w, rfl⟩ := (endFlip G.arrows).surjective x
    rw [comp_apply, comp_apply, G.toSuccessor_next, hfl, hfl]
    exact huniq (by rw [hnext]; exact List.next_mem _ _ _)
  · obtain ⟨w, rfl⟩ := (endFlip G.arrows).surjective x
    obtain ⟨z, rfl⟩ := (endFlip G.arrows).surjective z
    rw [comp_apply, comp_apply, hfl, hfl] at hz
    rw [comp_apply, comp_apply, comp_apply, G.toSuccessor_next, hfl, hfl, hfl]
    obtain ⟨k, hk1, hk2, hk3⟩ := exists_next_window (hinc (circ w)) (fun e _ => hθ e) (hmem w)
    rw [← hnext] at hk1 hk2 hk3
    have hgap : circleGap (v w).2 (v (G.next w)).2 = (v (G.next w)).2 + k - (v w).2 :=
      circleGap_eq (by rw [← hmul, ← hmul (G.next w)] at hk1; nlinarith)
        (by rw [← hmul, ← hmul w] at hk2; nlinarith) ⟨k, by ring⟩
    by_contra! hlt
    obtain ⟨m, hm⟩ := exists_add_circleGap (v w).2 (v z).2
    have hpos := circleGap_pos (v w).2 (v z).2
    refine hk3 z ((show circ z = circ w from hz) ▸ hmem z) m ⟨?_, ?_⟩
    · rw [← hmul, ← hmul z]
      nlinarith
    · rw [← hmul z, ← hmul (G.next w)]
      nlinarith
  · show (Finset.univ.filter fun i => (G.circle i).length = 0).card = _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_)
    rw [hends, Cycle.length_coe, List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
    constructor
    · intro h x hx
      exact h _ ((show circ _ = i from hx) ▸ hmem _)
    · intro h x hx
      exact h (endFlip _ x) (by rw [comp_apply, hfl]; exact huniq hx)

/-- The places `P`, on circles of length one, and the signs `s` list the crossings of a plane
diagram: the crossing `c` has its upper branch at `P (c, true)` and its lower branch at
`P (c, false)`, it is positive when `s c` is true, and no crossing is listed twice. -/
structure IsListing (D : Diagram.PlaneDiagram n) {C : Type*} (P : C × Bool → Fin n × ℝ)
    (s : C → Bool) : Prop where
  eq_of_sameParam : ∀ x y, SameParam (P x) (P y) → x = y
  cross_iff : ∀ p q : Fin n × ℝ, (D p.1 (2 * π * p.2) = D q.1 (2 * π * q.2) ∧
    D.IsOver p.1 (2 * π * p.2) ∧ ¬ D.IsOver q.1 (2 * π * q.2)) ↔
      ∃ c, SameParam (P (c, true)) p ∧ SameParam (P (c, false)) q
  sign_iff : ∀ c, s c = true ↔
    D.localWrithe (D (P (c, true)).1 (2 * π * (P (c, true)).2)) = 1

/-- Equal places on circles of length one are equal places on circles of length `2π`. -/
private theorem sameParam_two_pi {p q : Fin n × ℝ} (h : SameParam p q) :
    Diagram.SameParam p.1 q.1 (2 * π * p.2) (2 * π * q.2) := by
  obtain ⟨h1, k, hk⟩ := h
  exact ⟨h1, -k, by rw [hk]; push_cast; ring⟩

variable {D : Diagram.PlaneDiagram n}

private theorem apply_eq {p q : Fin n × ℝ} (h : SameParam p q) :
    D p.1 (2 * π * p.2) = D q.1 (2 * π * q.2) := by
  obtain ⟨h1, k, hk⟩ := h
  have hp := (D.periodic q.1).int_mul k (2 * π * p.2)
  rw [h1, ← hp, hk]
  congr 1
  ring

private theorem sameParam_fract (p : Fin n × ℝ) : SameParam (p.1, Int.fract p.2) p :=
  ⟨rfl, ⌊p.2⌋, (Int.fract_add_floor p.2).symm⟩

private theorem cross_congr {p p' q q' : Fin n × ℝ} (hp : SameParam p p') (hq : SameParam q q') :
    (D p.1 (2 * π * p.2) = D q.1 (2 * π * q.2) ∧ D.IsOver p.1 (2 * π * p.2) ∧
        ¬ D.IsOver q.1 (2 * π * q.2)) ↔
      (D p'.1 (2 * π * p'.2) = D q'.1 (2 * π * q'.2) ∧ D.IsOver p'.1 (2 * π * p'.2) ∧
        ¬ D.IsOver q'.1 (2 * π * q'.2)) := by
  rw [apply_eq hp, apply_eq hq, D.over_iff_of_sameParam (sameParam_two_pi hp),
    D.over_iff_of_sameParam (sameParam_two_pi hq)]

/-- The arrows of a Gauss diagram of a plane diagram list the crossings. -/
private theorem exists_isListing_of_hasGaussDiagram {G : GaussDiagramB n}
    (hG : D.HasGaussDiagram G) : ∃ v : Fin G.arrows × Bool → Fin n × ℝ,
      G.toSuccessor.FollowsParameters v ∧ IsListing D v G.toSuccessor.isPositive := by
  obtain ⟨ends, θ, hends, hinc, hθ, harr, hall⟩ := hG
  obtain ⟨v, hv, hF⟩ := exists_followsParameters hends hinc hθ
  have hA (a : Fin G.arrows) :=
    harr a _ _ (((hv (a, false)).1 _).2 rfl) (((hv (a, true)).1 _).2 rfl)
  simp only [(hv _).2] at hA
  have h2π : (0 : ℝ) < 2 * π := by positivity
  refine ⟨_, hF, hF.eq_of_sameParam, fun p q => ⟨fun h => ?_, fun ⟨a, hp, hq⟩ => ?_⟩, fun a => ?_⟩
  · rw [← cross_congr (sameParam_fract p) (sameParam_fract q)] at h
    have hI (r : Fin n × ℝ) : 0 ≤ 2 * π * Int.fract r.2 ∧ 2 * π * Int.fract r.2 < 2 * π :=
      ⟨mul_nonneg h2π.le (Int.fract_nonneg _), mul_lt_of_lt_one_right h2π (Int.fract_lt_one _)⟩
    obtain ⟨a, h1, h2, h3, h4⟩ := hall _ _ _ _ (hI p).1 (hI p).2 (hI q).1 (hI q).2 h
    have key {x : Fin G.arrows × Bool} {r : Fin n × ℝ} (hx : x ∈ ends r.1)
        (hr : θ x = 2 * π * Int.fract r.2) : SameParam (v x) r := by
      rw [(hv x).2] at hr
      rw [show v x = (r.1, Int.fract r.2) from
        Prod.ext (((hv x).1 _).1 hx) (mul_left_cancel₀ h2π.ne' hr)]
      exact sameParam_fract r
    exact ⟨a, key h1 h3, key h2 h4⟩
  · exact (cross_congr hp hq).1 (hA a).1
  · rw [toSuccessor_isPositive]
    exact (hA a).2

/-- Each crossing of a list is in every other list. -/
private theorem exists_sameParam {C C' : Type*} {P : C × Bool → Fin n × ℝ} {s : C → Bool}
    {P' : C' × Bool → Fin n × ℝ} {s' : C' → Bool} (h : IsListing D P s) (h' : IsListing D P' s')
    (c : C) : ∃ c', ∀ b, SameParam (P' (c', b)) (P (c, b)) := by
  have hrefl (p : Fin n × ℝ) : SameParam p p := ⟨rfl, 0, by simp⟩
  obtain ⟨c', h1, h2⟩ := (h'.cross_iff _ _).1 ((h.cross_iff _ _).2 ⟨c, hrefl _, hrefl _⟩)
  refine ⟨c', fun b => ?_⟩
  cases b
  exacts [h2, h1]

/-- Two lists of the crossings of a plane diagram differ by a renumbering. -/
private theorem exists_equiv_of_isListing {C C' : Type*} {P : C × Bool → Fin n × ℝ} {s : C → Bool}
    {P' : C' × Bool → Fin n × ℝ} {s' : C' → Bool} (h : IsListing D P s) (h' : IsListing D P' s') :
    ∃ e : C ≃ C', (∀ c b, SameParam (P' (e c, b)) (P (c, b))) ∧ ∀ c, s' (e c) = s c := by
  choose e he using exists_sameParam h h'
  choose f hf using exists_sameParam h' h
  refine ⟨⟨e, f, fun c => congrArg Prod.fst (h.eq_of_sameParam (_, true) (_, true)
    ((hf _ true).trans (he c true))), fun c => congrArg Prod.fst (h'.eq_of_sameParam (_, true)
      (_, true) ((he _ true).trans (hf c true)))⟩, he, fun c => Bool.eq_iff_iff.2 ?_⟩
  exact (h'.sign_iff _).trans ((iff_of_eq (congrArg (fun p => D.localWrithe p = 1)
    (apply_eq (he c true)))).trans (h.sign_iff c).symm)

/-- Every plane diagram has a list of its crossings. -/
theorem exists_isListing (D : Diagram.PlaneDiagram n) :
    ∃ (m : ℕ) (P : Fin m × Bool → Fin n × ℝ) (s : Fin m → Bool), IsListing D P s := by
  obtain ⟨G, ends, θ, h⟩ := D.exists_gaussDiagram fun i s _ _ => D.localWrithe (D i s) = 1
  obtain ⟨v, -, hv⟩ := exists_isListing_of_hasGaussDiagram (G := G) ⟨ends, θ, h⟩
  exact ⟨_, v, _, hv⟩

/-- **Gauss diagrams read from placed crossings.**  The Gauss diagrams that are read from a list of
the crossings of a plane diagram are its official Gauss diagrams, up to the numbering of the circles
and the arrows. -/
theorem isReadFrom_iff {C : Type*} {P : C × Bool → Fin n × ℝ} {s : C → Bool}
    (h : IsListing D P s) (G : GaussDiagramB n) :
    G.toSuccessor.IsReadFrom P s ↔ ∃ G', D.HasGaussDiagram G' ∧ G'.Iso G := by
  have key (G' : GaussDiagramB n) (hG' : D.HasGaussDiagram G') : G'.toSuccessor.IsReadFrom P s := by
    obtain ⟨v, hF, hv⟩ := exists_isListing_of_hasGaussDiagram hG'
    obtain ⟨e, he, hs⟩ := exists_equiv_of_isListing hv h
    have h1 : G'.toSuccessor.IsReadFrom v G'.toSuccessor.isPositive :=
      ⟨Equiv.refl _, fun _ => rfl, hF⟩
    refine (h1.reindex e (P' := fun x => v (e.symm x.1, x.2)) (fun c b => ?_) hs).congr fun x => ?_
    · simp
    · have := he (e.symm x.1) x.2
      rw [e.apply_symm_apply] at this
      exact this.symm
  constructor
  · intro hG
    obtain ⟨G', ends, θ, hG'⟩ := D.exists_gaussDiagram fun i s _ _ => D.localWrithe (D i s) = 1
    have hG' : D.HasGaussDiagram G' := ⟨ends, θ, hG'⟩
    exact ⟨G', hG', iso_of_isIso_toSuccessor
      ((key G' hG').isIso_of_floor hG (fun _ => rfl) fun _ _ _ _ => rfl)⟩
  · rintro ⟨G', hG', hi⟩
    obtain ⟨ε, hs, hv⟩ := key G' hG'
    obtain ⟨h0, e, hp, hn⟩ := isIso_toSuccessor hi
    refine ⟨e.symm.trans ε, fun a => ?_, ?_⟩
    · obtain ⟨a, rfl⟩ := e.surjective a
      rw [hp, hs, Equiv.trans_apply, e.symm_apply_apply]
    · refine hv.conj (e.symm.prodCongr (Equiv.refl _)) (fun x => ?_) h0.symm
      obtain ⟨x, rfl⟩ := (e.prodCongr (Equiv.refl Bool)).surjective x
      have h1 (y : Fin G'.arrows × Bool) : e.symm.prodCongr (Equiv.refl Bool) (Prod.map e id y) =
        y := Prod.ext (e.symm_apply_apply y.1) rfl
      exact (congrArg _ (h1 x)).trans ((h1 _).symm.trans (congrArg _ (hn x).symm))

end Published3.Links.PlacedCrossings

end
