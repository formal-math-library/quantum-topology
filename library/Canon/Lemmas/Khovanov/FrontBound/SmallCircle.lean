/-
A crossing of a face of a cube of circles that splits off a small circle: the hypotheses of the
cancellation.
-/
import Canon.Lemmas.Khovanov.FrontBound.Acyclic
import Canon.Lemmas.Khovanov.CurlCube
import Canon.Lemmas.Khovanov.CubeDegree
import Canon.Lemmas.Khovanov.CubeRelabel

/-!
# A small circle split off in a face of a cube of circles

Let `F` be a set of states of a cube of circles that does not look at the crossing `κ`, and let
`W` be a set of points that is a circle of every state of `F` with `κ` resolved by `1`, through
one of the two marked points at `κ` and through no marked point of a crossing that changes inside
`F`.  Then the generators over these states are two copies of the generators over the states with
`κ` resolved by `0`, the copy with `W` labelled `true` is matched with them by the edges at `κ`,
and the degree "circles labelled `1` minus circles labelled `x`" drops by one on the way.

## Main result

* `KhovanovB.FrontBound.exists_isSplitOff`: the hypotheses of
  `KhovanovB.FrontBound.Cone.acyclicAt_of_split`.
-/

namespace KhovanovB

namespace FrontBound

open Function ReidemeisterII CubeCommutes

variable {n : ℕ} {X : Type*} [Fintype X] {Circ : (Fin n → Bool) → Type*}
  [∀ s, DecidableEq (Circ s)] [∀ s, Fintype (Circ s)]

/-- The weight of a label: `1` for the unit and `-1` for `x`. -/
def labelWeight (b : Bool) : ℤ := if b then -1 else 1

omit [Fintype X] in
/-- Changing the label of one circle from the unit to `x` lowers the label sum by two. -/
theorem labelSum_eq_of_flip {s : Fin n → Bool} (l l' : Circ s → Bool) (C : Circ s)
    (h : l C = false) (h' : l' C = true) (hoff : ∀ C', C' ≠ C → l C' = l' C') :
    CubeDegree.labelSum labelWeight (⟨s, l⟩ : Gen Circ) =
      CubeDegree.labelSum labelWeight (⟨s, l'⟩ : Gen Circ) + 2 := by
  unfold CubeDegree.labelSum
  dsimp only
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ C), ← Finset.add_sum_erase _ _ (Finset.mem_univ C),
    h, h', Finset.sum_congr rfl (g := fun C' => labelWeight (l' C')) fun C' hC' => by
      rw [hoff C' (Finset.ne_of_mem_erase hC')]]
  simp only [labelWeight, Bool.false_eq_true, if_false, if_true]
  ring

variable {circ : ∀ s, X → Circ s} {p q : Fin n → X} {κ : Fin n} {W : Set X} {Z : X}
  {F : (Fin n → Bool) → Prop}

omit [Fintype X] [∀ s, Fintype (Circ s)] in
/-- Two edges between generators over the same states, with the same labels outside a set `W`
that holds no marked point of the crossing and whose labels each edge keeps, have the same
incidence number. -/
theorem inc_eq_of_relabel {inc : Gen Circ → Gen Circ → ℤ}
    (hI : IsCubeIncidence circ p q mulCoeff comulCoeff edgeSign inc) {x y x' y' : Gen Circ}
    {c : Fin n} (hc : x.1 c = false) (hy : y.1 = update x.1 c true) (hx' : x.1 = x'.1)
    (hy' : y.1 = y'.1) (hp : p c ∉ W) (hq : q c ∉ W)
    (hx : ∀ z, z ∉ W → x.2 (circ x.1 z) = x'.2 (circ x'.1 z))
    (hyl : ∀ z, z ∉ W → y.2 (circ y.1 z) = y'.2 (circ y'.1 z))
    (hW : ∀ z ∈ W, y.2 (circ y.1 z) = x.2 (circ x.1 z) ∧ y'.2 (circ y'.1 z) = x'.2 (circ x'.1 z)) :
    inc x y = inc x' y' := by
  obtain ⟨s, l⟩ := x
  obtain ⟨t, m⟩ := y
  obtain ⟨s', l'⟩ := x'
  obtain ⟨t', m'⟩ := y'
  dsimp only at hc hy hx' hy' hx hyl hW
  subst hx' hy'
  have hag : Agree circ p q ⟨s, l⟩ ⟨t, m⟩ c ↔ Agree circ p q ⟨s, l'⟩ ⟨t, m'⟩ c := by
    refine forall_congr' fun z => imp_congr_right fun _ => imp_congr_right fun _ => ?_
    by_cases hz : z ∈ W
    · exact iff_of_true (hW z hz).1 (hW z hz).2
    · exact iff_of_eq (congrArg₂ (· = ·) (hyl z hz) (hx z hz))
  by_cases ha : Agree circ p q (⟨s, l⟩ : Gen Circ) ⟨t, m⟩ c
  · by_cases hs : circ s (p c) = circ s (q c)
    · rw [hI.split _ _ c hc hy ha hs, hI.split _ _ c hc hy (hag.1 ha) hs]
      dsimp only
      rw [hx _ hp, hyl _ hp, hyl _ hq]
    · rw [hI.merge _ _ c hc hy ha hs, hI.merge _ _ c hc hy (hag.1 ha) hs]
      dsimp only
      rw [hx _ hp, hx _ hq, hyl _ hp]
  · rw [hI.of_not_agree _ _ c hc hy ha, hI.of_not_agree _ _ c hc hy (mt hag.2 ha)]

/-- `g'` is `g` with the small circle split off at `κ` and labelled `ℓ`. -/
def SmallLift (circ : ∀ s, X → Circ s) (κ : Fin n) (W : Set X) (ℓ : Bool) (g g' : Gen Circ) :
    Prop :=
  g'.1 = update g.1 κ true ∧ (∀ z ∈ W, g'.2 (circ g'.1 z) = ℓ) ∧
    ∀ z, z ∉ W → g'.2 (circ g'.1 z) = g.2 (circ g.1 z)

/-- **A small circle split off.**  The generators over the states of `F` with `κ` resolved by `1`
are two copies of those over the states with `κ` resolved by `0`, and the incidence numbers have
the properties that the cancellation needs. -/
theorem exists_isSplitOff {Λ : Type*} [CommRing Λ] (hsurj : ∀ s, Surjective (circ s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = update s c true →
      MergeOrSplit (circ s) (circ s') (p c) (q c))
    (hF : ∀ s b, F (update s κ b) ↔ F s)
    (hsmall : ∀ s, F s → s κ = true → ∀ w ∈ W, ∀ y, circ s w = circ s y ↔ y ∈ W) (hZ : Z ∉ W)
    (hpq : (p κ ∈ W ∧ q κ = Z) ∨ (q κ ∈ W ∧ p κ = Z))
    (hother : ∀ s c, c ≠ κ → F s → s c = false → F (update s c true) → p c ∉ W ∧ q c ∉ W) :
    ∃ lift : Bool → Gen Circ → Gen Circ,
      IsSplitOff (fun x y : Gen Circ => (cubeIncidence circ p q mulCoeff comulCoeff x y : Λ))
        (fun x => CubeDegree.labelSum labelWeight x) (fun g => F g.1 ∧ g.1 κ = false)
        (fun g => F g.1 ∧ g.1 κ = true) lift (fun g => (edgeSign g.1 κ : Λ)) := by
  classical
  have hI := CubeFace.isCubeIncidence_cubeIncidence circ p q mulCoeff comulCoeff
  have hne : ∀ s, F s → s κ = true → circ s (p κ) ≠ circ s (q κ) := by
    intro s hs hκ
    rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · intro h
      exact hZ (h2 ▸ (hsmall s hs hκ _ h1 _).1 h)
    · intro h
      exact hZ (h2 ▸ (hsmall s hs hκ _ h1 _).1 h.symm)
  have hup : ∀ s, F s → F (update s κ true) ∧ update s κ true κ = true := fun s hs =>
    ⟨(hF s true).2 hs, update_self κ true s⟩
  have habs : ∀ s, F s → s κ = false →
      (∀ x, x ∉ W → ∀ y, y ∉ W →
        (circ s x = circ s y ↔ circ (update s κ true) x = circ (update s κ true) y)) ∧
      ∀ w ∈ W, circ s w = circ s Z := by
    intro s hs hκ
    have hne' := hne _ (hup s hs).1 (hup s hs).2
    exact absorb_of_refines ((hMS s _ κ hκ rfl).resolve_left fun h => hne' h.2.1)
      (hsmall _ (hup s hs).1 (hup s hs).2) hpq
  -- every generator has a lift with either label
  have hex : ∀ (ℓ : Bool) (g : Gen Circ), F g.1 ∧ g.1 κ = false →
      ∃ g', SmallLift circ κ W ℓ g g' := by
    intro ℓ g hg
    obtain ⟨l, hl⟩ := exists_label hsurj (update g.1 κ true)
      (fun z => if z ∈ W then ℓ else g.2 (circ g.1 z)) fun x y hxy => by
        obtain ⟨h1, h2⟩ := hup g.1 hg.1
        by_cases hx : x ∈ W
        · rw [if_pos hx, if_pos ((hsmall _ h1 h2 x hx y).1 hxy)]
        · have hy : y ∉ W := fun hy => hx ((hsmall _ h1 h2 y hy x).1 hxy.symm)
          rw [if_neg hx, if_neg hy, ((habs g.1 hg.1 hg.2).1 x hx y hy).2 hxy]
    exact ⟨⟨update g.1 κ true, l⟩, rfl, fun z hz => (hl z).trans (if_pos hz),
      fun z hz => (hl z).trans (if_neg hz)⟩
  choose! L hL using hex
  have hLS : ∀ ℓ g, F g.1 ∧ g.1 κ = false → F (L ℓ g).1 ∧ (L ℓ g).1 κ = true := fun ℓ g hg => by
    rw [(hL ℓ g hg).1]
    exact hup g.1 hg.1
  obtain ⟨w₀, hw₀⟩ : W.Nonempty := by
    rcases hpq with ⟨h, -⟩ | ⟨h, -⟩ <;> exact ⟨_, h⟩
  -- a generator is determined by a lift
  have hinj : ∀ ℓ ℓ' g g', F g.1 ∧ g.1 κ = false → F g'.1 ∧ g'.1 κ = false →
      L ℓ g = L ℓ' g' → ℓ = ℓ' ∧ g = g' := by
    intro ℓ ℓ' g g' hg hg' h
    refine ⟨by rw [← (hL ℓ g hg).2.1 w₀ hw₀, ← (hL ℓ' g' hg').2.1 w₀ hw₀, h], ?_⟩
    have hs : g.1 = g'.1 := by
      refine eq_of_update_eq (b := κ) (v := true) ?_ (hg.2.trans hg'.2.symm)
      rw [← (hL ℓ g hg).1, ← (hL ℓ' g' hg').1, h]
    refine gen_ext hsurj hs fun z => ?_
    by_cases hz : z ∈ W
    · rw [(habs g.1 hg.1 hg.2).2 z hz, (habs g'.1 hg'.1 hg'.2).2 z hz,
        ← (hL ℓ g hg).2.2 Z hZ, ← (hL ℓ' g' hg').2.2 Z hZ, h]
    · rw [← (hL ℓ g hg).2.2 z hz, ← (hL ℓ' g' hg').2.2 z hz, h]
  have hsplit : ∀ g h, F g.1 ∧ g.1 κ = false → F h.1 ∧ h.1 κ = false →
      cubeIncidence circ p q mulCoeff comulCoeff g (L true h) =
        if g = h then edgeSign g.1 κ else 0 := by
    intro g h hg hh
    by_cases hst : g.1 = h.1
    · have hy : (L true h).1 = update g.1 κ true := by rw [(hL true h hh).1, hst]
      have h1 := hup g.1 hg.1
      have key := CubeFace.inc_split_small hI isUnital_mulCoeff_comulCoeff hg.2
        (hMS _ _ κ hg.2 rfl) hZ (hsmall _ h1.1 h1.2) hpq rfl hy
        fun w hw => (hL true h hh).2.1 w hw
      by_cases hgh : g = h
      · rw [if_pos hgh, key.1 fun z hz => by rw [(hL true h hh).2.2 z hz, hgh]]
      · rw [if_neg hgh, key.2 fun hall => hgh ?_]
        refine gen_ext hsurj hst fun z => ?_
        by_cases hz : z ∈ W
        · rw [(habs g.1 hg.1 hg.2).2 z hz, (habs h.1 hh.1 hh.2).2 z hz, ← hall Z hZ,
            (hL true h hh).2.2 Z hZ]
        · rw [← hall z hz, (hL true h hh).2.2 z hz]
    · rw [if_neg fun e => hst (congrArg Sigma.fst e)]
      by_contra h0
      obtain ⟨c, hc, hy⟩ := hI.support _ _ h0
      rw [(hL true h hh).1] at hy
      have hcκ : c = κ := by
        by_contra hne'
        have := congrFun hy κ
        rw [update_self, update_of_ne (Ne.symm hne'), hg.2] at this
        exact Bool.noConfusion this
      subst hcκ
      exact hst (eq_of_update_eq hy.symm (hg.2.trans hh.2.symm))
  have hdeg_true : ∀ g : Gen Circ, F g.1 ∧ g.1 κ = false →
      CubeDegree.labelSum labelWeight (L true g) = CubeDegree.labelSum labelWeight g - 1 := by
    intro g hg
    have h0 : cubeIncidence circ p q mulCoeff comulCoeff g (L true g) ≠ 0 := by
      rw [hsplit g g hg hg, if_pos rfl]
      intro h
      have := CubeRelabel.edgeSign_mul_self g.1 κ
      rw [h, mul_zero] at this
      exact zero_ne_one this
    obtain ⟨h1, h2⟩ := CubeDegree.qDegree_of_cubeIncidence_mulCoeff_ne_zero circ p q hsurj hMS h0
    unfold CubeDegree.qDegree at h2
    show CubeDegree.labelSum (fun b => if b then -1 else 1) (L true g) =
      CubeDegree.labelSum (fun b => if b then -1 else 1) g - 1
    omega
  -- an edge between two lifts changes a crossing away from the small circle
  have hedge : ∀ ℓ ℓ' g h (c : Fin n), F g.1 ∧ g.1 κ = false → F h.1 ∧ h.1 κ = false →
      (L ℓ g).1 c = false → (L ℓ' h).1 = update (L ℓ g).1 c true →
      p c ∉ W ∧ q c ∉ W ∧
        ∀ w ∈ W, circ (L ℓ g).1 w ≠ circ (L ℓ g).1 (p c) ∧
          circ (L ℓ g).1 w ≠ circ (L ℓ g).1 (q c) := by
    intro ℓ ℓ' g h c hg hh hc hy
    have hcκ : c ≠ κ := fun e => by
      rw [e, (hLS ℓ g hg).2] at hc
      exact Bool.noConfusion hc
    obtain ⟨hp, hq⟩ := hother _ c hcκ (hLS ℓ g hg).1 hc (hy ▸ (hLS ℓ' h hh).1)
    exact ⟨hp, hq, fun w hw =>
      ⟨fun e => hp ((hsmall _ (hLS ℓ g hg).1 (hLS ℓ g hg).2 w hw _).1 e),
        fun e => hq ((hsmall _ (hLS ℓ g hg).1 (hLS ℓ g hg).2 w hw _).1 e)⟩⟩
  refine ⟨L, ?_⟩
  constructor
  · exact hLS
  · intro y hy
    have hκ' : update y.1 κ false κ = false := update_self κ false y.1
    have hF' : F (update y.1 κ false) := (hF y.1 false).2 hy.1
    have hyup : update (update y.1 κ false) κ true = y.1 := by
      rw [update_idem, ← hy.2, update_eq_self]
    obtain ⟨l, hl⟩ := exists_label hsurj (update y.1 κ false)
      (fun z => y.2 (circ y.1 (if z ∈ W then Z else z))) fun a b hab => by
        have key : ∀ a, ∃ a', a' ∉ W ∧ (if a ∈ W then Z else a) = a' ∧
            circ (update y.1 κ false) a = circ (update y.1 κ false) a' := fun a => by
          by_cases ha : a ∈ W
          · exact ⟨Z, hZ, if_pos ha, (habs _ hF' hκ').2 a ha⟩
          · exact ⟨a, ha, if_neg ha, rfl⟩
        obtain ⟨a', ha', ea, ea'⟩ := key a
        obtain ⟨b', hb', eb, eb'⟩ := key b
        rw [ea, eb]
        have h' := ((habs _ hF' hκ').1 a' ha' b' hb').1 (ea'.symm.trans (hab.trans eb'))
        rw [hyup] at h'
        rw [h']
    let g : Gen Circ := ⟨update y.1 κ false, l⟩
    have hg : F g.1 ∧ g.1 κ = false := ⟨hF', hκ'⟩
    refine ⟨y.2 (circ y.1 w₀), g, hg, gen_ext hsurj ((hL _ g hg).1.trans hyup) fun z => ?_⟩
    by_cases hz : z ∈ W
    · rw [(hL _ g hg).2.1 z hz, (hsmall _ hy.1 hy.2 w₀ hw₀ z).2 hz]
    · rw [(hL _ g hg).2.2 z hz]
      show l (circ (update y.1 κ false) z) = _
      rw [hl z, if_neg hz]
  · exact hinj
  · exact hdeg_true
  · intro g hg
    have ht := hdeg_true g hg
    obtain ⟨l, e⟩ := exists_eq_mk (L false g) (hL false g hg).1
    obtain ⟨l', e'⟩ := exists_eq_mk (L true g) (hL true g hg).1
    have hW : ∀ ℓ (l : Circ (update g.1 κ true) → Bool), L ℓ g = ⟨update g.1 κ true, l⟩ →
        l (circ _ w₀) = ℓ ∧ ∀ z, z ∉ W → l (circ _ z) = g.2 (circ g.1 z) := by
      intro ℓ l e
      have := hL ℓ g hg
      rw [e] at this
      exact ⟨this.2.1 w₀ hw₀, this.2.2⟩
    have h1 := hup g.1 hg.1
    show CubeDegree.labelSum labelWeight (L false g) = _
    rw [e, labelSum_eq_of_flip l l' (circ _ w₀) (hW _ _ e).1 (hW _ _ e').1 fun C hC => by
      obtain ⟨z, rfl⟩ := hsurj _ C
      have hz : z ∉ W := fun hz => hC ((hsmall _ h1.1 h1.2 w₀ hw₀ z).2 hz).symm
      rw [(hW _ _ e).2 z hz, (hW _ _ e').2 z hz], ← e', ht]
    ring
  · intro ℓ g h hg hh
    show ((cubeIncidence circ p q mulCoeff comulCoeff _ _ : ℤ) : Λ) = 0
    suffices h0 : cubeIncidence circ p q mulCoeff comulCoeff (L (!ℓ) g) (L ℓ h) = 0 by
      rw [h0, Int.cast_zero]
    by_contra h0
    obtain ⟨c, hc, hy⟩ := hI.support _ _ h0
    obtain ⟨-, -, hw⟩ := hedge _ _ g h c hg hh hc hy
    have hag : Agree circ p q (L (!ℓ) g) (L ℓ h) c := by
      by_contra hna
      exact h0 (hI.of_not_agree _ _ c hc hy hna)
    have := hag w₀ (hw w₀ hw₀).1 (hw w₀ hw₀).2
    rw [(hL ℓ h hh).2.1 w₀ hw₀, (hL (!ℓ) g hg).2.1 w₀ hw₀] at this
    cases ℓ <;> exact Bool.noConfusion this
  · intro g h hg hh
    show ((cubeIncidence circ p q mulCoeff comulCoeff _ _ : ℤ) : Λ) =
      ((cubeIncidence circ p q mulCoeff comulCoeff _ _ : ℤ) : Λ)
    congr 1
    by_cases hex' : ∃ c, (L false g).1 c = false ∧ (L false h).1 = update (L false g).1 c true
    · obtain ⟨c, hc, hy⟩ := hex'
      have esg : (L true g).1 = (L false g).1 := (hL true g hg).1.trans (hL false g hg).1.symm
      have esh : (L true h).1 = (L false h).1 := (hL true h hh).1.trans (hL false h hh).1.symm
      obtain ⟨hp, hq, -⟩ := hedge false false g h c hg hh hc hy
      exact inc_eq_of_relabel hI hc hy esg.symm esh.symm hp hq
        (fun z hz => by rw [(hL false g hg).2.2 z hz, (hL true g hg).2.2 z hz])
        (fun z hz => by rw [(hL false h hh).2.2 z hz, (hL true h hh).2.2 z hz])
        fun z hz => ⟨by rw [(hL false h hh).2.1 z hz, (hL false g hg).2.1 z hz],
          by rw [(hL true h hh).2.1 z hz, (hL true g hg).2.1 z hz]⟩
    · have h0 : ∀ ℓ, cubeIncidence circ p q mulCoeff comulCoeff (L ℓ g) (L ℓ h) = 0 := by
        intro ℓ
        by_contra h'
        obtain ⟨c, hc, hy⟩ := hI.support _ _ h'
        rw [(hL ℓ g hg).1] at hc hy
        rw [(hL ℓ h hh).1] at hy
        exact hex' ⟨c, by rw [(hL false g hg).1]; exact hc,
          by rw [(hL false g hg).1, (hL false h hh).1]; exact hy⟩
      rw [h0, h0]
  · intro g hg
    show ((cubeIncidence circ p q mulCoeff comulCoeff _ _ : ℤ) : Λ) = _
    rw [hsplit g g hg hg, if_pos rfl]
  · intro g h hg hh hne'
    show ((cubeIncidence circ p q mulCoeff comulCoeff _ _ : ℤ) : Λ) = 0
    rw [hsplit g h hg hh, if_neg hne', Int.cast_zero]
  · intro g _
    rw [← Int.cast_mul, CubeRelabel.edgeSign_mul_self, Int.cast_one]

end FrontBound

end KhovanovB
