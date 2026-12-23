import Canon.Lemmas.Jacobi.Forest.VertexCycle
import Canon.Lemmas.Kontsevich.StringLinkTerms
import Canon.Lemmas.Jacobi.OfChordSpace

/-!
# The hump factors are trivial modulo diagrams with a cycle

The normalisation of the Kontsevich integral of a string link divides every strand by a power of
the framed integral of the hump. Modulo the diagrams with a cycle this changes nothing
(`Kontsevich.stringLinkIntegral.normalize_sub_mem_cyclePart`): every term of positive degree of a
power of the inverse of the integral of the hump is a combination of diagrams with a cycle
(`Kontsevich.stringLinkIntegral.humpPower_mem_cyclePart`).

The reason is that on a circle the class of a diagram with a trivalent vertex is a combination
of diagrams with a cycle, so that, modulo these, two chord diagrams with the same number of
chords are equal (`Jacobi.TangleSpace.of_chordTangle_sub_mem_cyclePart`), by the STU relation. The
deframing of a chord diagram with `d ≥ 1` chords is the alternating sum, over the `2 ^ d` sets
of chords, of chord diagrams with `d` chords, hence it vanishes modulo diagrams with a cycle
(`Jacobi.ofChordSpace_unframedSection_mem_cyclePart`). The series of chord diagrams all of whose
terms of positive degree vanish in this sense are closed under products and inverses
(`Jacobi.IsCycleSeries`), and the framed integral of a knot with the zero framing is one of them.
-/

noncomputable section

namespace Jacobi

namespace Diagram

variable {V L W M : Type*}

/-- An injective map of the half-edges of a graph to those of another one that commutes with the
pairings and sends half-edges at one vertex to half-edges at one vertex carries a cycle to a
cycle. -/
theorem HasCycle.of_injective {D : Diagram V L} {E : Diagram W M}
    (e : HalfEdge V L → HalfEdge W M) (he : Function.Injective e)
    (hpair : ∀ x, E.pair (e x) = e (D.pair x))
    (hv : ∀ x y, vertexOf x = vertexOf y → vertexOf (e x) = vertexOf (e y)) (h : D.HasCycle) :
    E.HasCycle := by
  obtain ⟨x, hx⟩ := h
  refine ⟨e x, Relation.TransGen.lift e (fun a b hab => ⟨?_, ?_⟩) x x hx⟩
  · rw [hpair]
    exact hv _ _ hab.1
  · rw [hpair]
    exact fun h => hab.2 (he h)

end Diagram

namespace TangleSpace

open TangleDiagram ChordDiagram

section ConnSum

variable {k : Type*} [CommRing k] [Invertible (2 : k)] {S : Type} [DecidableEq S]
  {κ : S → SiteKind} {s : S}

/-- The connected sum of a diagram that has a cycle with any diagram has a cycle. -/
theorem hasCycle_unionAt_left (s : S) {D : TangleDiagram Unit} (E : TangleDiagram S)
    (h : D.graph.HasCycle) : (unionAt s D E).graph.HasCycle :=
  Diagram.HasCycle.of_injective (fun x => Diagram.sumEquiv D.V E.V D.L E.L (Sum.inl x))
    (fun x y hxy => Sum.inl_injective ((Diagram.sumEquiv _ _ _ _).injective hxy))
    (fun x => unionAt_pair_inl s D E x)
    (by
      rintro (⟨v, i⟩ | l) (⟨w, j⟩ | m) h <;>
        simp_all [Diagram.vertexOf, Diagram.sumEquiv]) h

/-- The connected sum, along a component of the skeleton, of a combination of closed diagrams
with a cycle with any element is a combination of diagrams with a cycle. -/
theorem connSum_mem_cyclePart (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle)
    {x : ClosedSpace k} (hx : x ∈ cyclePart k (fun _ : Unit => SiteKind.circle))
    (y : TangleSpace k κ) : connSum k κ s hs x y ∈ cyclePart k κ := by
  induction y using induction_on with
  | h0 =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | hof E =>
    refine Submodule.span_induction
      (p := fun x _ => connSum k κ s hs x (of k κ E) ∈ cyclePart k κ) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨D, hD, rfl⟩
      rw [connSum_of_of]
      exact Submodule.subset_span ⟨_, hasCycle_unionAt_left s E hD, rfl⟩
    · rw [map_zero, LinearMap.zero_apply]
      exact Submodule.zero_mem _
    · intro a b _ _ ha hb
      rw [map_add, LinearMap.add_apply]
      exact Submodule.add_mem _ ha hb
    · intro r a _ ha
      rw [map_smul, LinearMap.smul_apply]
      exact Submodule.smul_mem _ r ha
  | hadd a b ha hb =>
    rw [map_add]
    exact Submodule.add_mem _ ha hb
  | hsmul r a ha =>
    rw [map_smul]
    exact Submodule.smul_mem _ r ha

end ConnSum

section Chords

variable {k : Type*} [Field k] [CharZero k]

/-- On a circle, two orderings of the legs of a diagram of a pairing give classes that differ by
a combination of diagrams with a cycle. -/
theorem of_pairingTangle_sub_mem_cyclePart {L : Type} [Fintype L] [DecidableEq L] {τ : L → L}
    (hτ : Function.Involutive τ) (hτ' : ∀ x, τ x ≠ x) {l l' : List L} (h : l.Perm l') :
    ∀ (a ls ls' : List L), ls = a ++ l → ls' = a ++ l' → ∀ (hnd : ls.Nodup)
      (hmem : ∀ x, x ∈ ls) (hnd' : ls'.Nodup) (hmem' : ∀ x, x ∈ ls'),
      of k (fun _ : Unit => SiteKind.circle) (pairingTangle τ hτ hτ' ls hnd hmem)
        - of k _ (pairingTangle τ hτ hτ' ls' hnd' hmem')
          ∈ cyclePart k (fun _ : Unit => SiteKind.circle) := by
  induction h with
  | nil =>
    intro a ls ls' h1 h2 hnd hmem hnd' hmem'
    subst h1 h2
    rw [sub_self]
    exact Submodule.zero_mem _
  | cons x _ ih =>
    intro a ls ls' h1 h2 hnd hmem hnd' hmem'
    exact ih (a ++ [x]) ls ls' (by simp [h1]) (by simp [h2]) hnd hmem hnd' hmem'
  | swap x y m =>
    intro a ls ls' h1 h2 hnd hmem hnd' hmem'
    have hyx : y ≠ x := by
      subst h1
      have h3 := (List.nodup_append.mp hnd).2.1
      rw [List.nodup_cons] at h3
      exact fun e => h3.1 (e ▸ List.mem_cons_self)
    rw [of_pairingTangle_sub hτ hτ' k a m y x hyx h1 h2 hnd hmem hnd' hmem']
    exact of_mem_cyclePart_of_nonempty (Or.inr rfl) _ ⟨none⟩
  | @trans l₁ l₂ l₃ h₁ h₂ ih₁ ih₂ =>
    intro a ls ls' h1 h2 hnd hmem hnd' hmem'
    have hp : (a ++ l₂).Perm ls := by
      rw [h1]
      exact h₁.symm.append_left a
    have := Submodule.add_mem _
      (ih₁ a ls (a ++ l₂) h1 rfl hnd hmem (hp.nodup_iff.mpr hnd)
        (fun x => hp.mem_iff.mpr (hmem x)))
      (ih₂ a (a ++ l₂) ls' rfl h2 (hp.nodup_iff.mpr hnd) (fun x => hp.mem_iff.mpr (hmem x))
        hnd' hmem')
    rwa [sub_add_sub_cancel] at this

/-- On a circle, the closed diagrams of two words with the same letters, each of them twice,
have classes that differ by a combination of diagrams with a cycle: two chord diagrams with the
same number of chords are equal modulo diagrams with a cycle. -/
theorem of_chordTangle_sub_mem_cyclePart {u v : List ℕ} (h : u.Perm v)
    (hu : ∀ a ∈ u, u.count a = 2) (hv : ∀ a ∈ v, v.count a = 2) :
    of k (fun _ : Unit => SiteKind.circle) (chordTangle u hu) - of k _ (chordTangle v hv)
      ∈ cyclePart k (fun _ : Unit => SiteKind.circle) := by
  obtain ⟨ls', hv', hp⟩ : ∃ ls' : List (Fin u.length),
      v = ls'.map u.get ∧ ls'.Perm (List.finRange u.length) := by
    have h1 : v.Perm ((List.finRange u.length).map u.get) := by
      rw [List.map_get_finRange]
      exact h.symm
    have h2 := congrFun (congrFun (List.eq_map_comp_perm u.get) v) (List.finRange u.length)
    exact h2.mpr h1
  subst hv'
  have hnd' : ls'.Nodup := hp.nodup_iff.mpr (List.nodup_finRange _)
  have hmem' : ∀ x, x ∈ ls' := fun x => hp.mem_iff.mpr (List.mem_finRange x)
  have hc : ∀ x, u.get (chordPartner u x) = u.get x := fun x =>
    ((chordPartner_spec hu x _).mp rfl).2
  rw [← of_iso (chordTangle_iso_pairingTangle hu),
    of_iso (pairingTangle_iso_chordTangle (chordPartner_involutive hu) (chordPartner_ne hu) ls'
      hnd' hmem' u.get hc hv)]
  exact of_pairingTangle_sub_mem_cyclePart _ _ hp.symm [] _ _ rfl rfl _ _ _ _

end Chords

end TangleSpace

open ChordDiagram TangleSpace

section Deframing

variable {k : Type*} [Field k] [CharZero k]

/-- Making chords of a chord diagram on a circle isolated changes the class of its closed
diagram by a combination of diagrams with a cycle. -/
theorem ofChordSpace_ofWords_isolate_sub_mem_cyclePart {w : Fin 1 → List ℕ} (hw : IsCode w)
    {S : Finset ℕ} (hS : S ⊆ selfLetters w) :
    ofChordSpace k (Space.ofWords k (isolate w S))
        - ofChordSpace k (ChordDiagram.Space.of k (OnCircles.mk w hw))
      ∈ cyclePart k (fun _ : Unit => SiteKind.circle) := by
  have hw' : IsCode (isolate w S) := hw.isolate hS
  rw [Space.ofWords_of_isCode k hw', ofChordSpace_of_mk, ofChordSpace_of_mk]
  refine of_chordTangle_sub_mem_cyclePart ?_ _ _
  exact List.perm_iff_count.mpr fun a => count_isolate (fun x hx c hc =>
    count_eq_two_of_mem_selfLetters (hw.count_flat_le x) (hS hx) hc) 0 a

/-- The deframing of a chord diagram on a circle with at least one chord is sent by the map `λ`
to a combination of closed diagrams with a cycle: it is an alternating sum of chord diagrams with
the same number of chords. -/
theorem ofChordSpace_isolateSum_mem_cyclePart {D : OnCircles 1} (hD : D.order ≠ 0) :
    ofChordSpace k (OnCircles.isolateSum (-1 : k) D)
      ∈ cyclePart k (fun _ : Unit => SiteKind.circle) := by
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  have hne : (selfLetters w).Nonempty := by
    rw [selfLetters_one hw]
    rw [OnCircles.order_mk, Fin.sum_univ_one] at hD
    rcases hl : w 0 with _ | ⟨a, l⟩
    · rw [hl] at hD
      simp at hD
    · exact ⟨a, by simp⟩
  have hsum : ∑ S ∈ (selfLetters w).powerset,
      ((-1 : k) ^ S.card) • ofChordSpace k (ChordDiagram.Space.of k (OnCircles.mk w hw)) = 0 := by
    rw [← Finset.sum_smul]
    have h : ∑ S ∈ (selfLetters w).powerset, (-1 : k) ^ S.card = 0 := by
      have h1 := congrArg (Int.cast : ℤ → k)
        (Finset.sum_powerset_neg_one_pow_card_of_nonempty hne)
      simpa using h1
    rw [h, zero_smul]
  have key : ofChordSpace k (OnCircles.isolateSum (-1 : k) (OnCircles.mk w hw))
      = ∑ S ∈ (selfLetters w).powerset, (-1 : k) ^ S.card •
          (ofChordSpace k (Space.ofWords k (isolate w S))
            - ofChordSpace k (ChordDiagram.Space.of k (OnCircles.mk w hw))) := by
    rw [OnCircles.isolateSum_mk, map_sum]
    conv_lhs => rw [← sub_zero (∑ S ∈ (selfLetters w).powerset, _), ← hsum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [map_smul, smul_sub]
  rw [key]
  exact Submodule.sum_mem _ fun S hS => Submodule.smul_mem _ _
    (ofChordSpace_ofWords_isolate_sub_mem_cyclePart hw (Finset.mem_powerset.mp hS))

/-- The section of the projection onto unframed chord diagrams that the deframing induces takes
every element of positive degree to an element that the map `λ` sends to a combination of closed
diagrams with a cycle. -/
theorem ofChordSpace_unframedSection_mem_cyclePart {d : ℕ} (hd : d ≠ 0) {y : ReducedSpace k 1}
    (hy : y ∈ ReducedSpace.degree k 1 d) :
    ofChordSpace k (unframedSection k 1 y) ∈ cyclePart k (fun _ : Unit => SiteKind.circle) := by
  unfold ReducedSpace.degree at hy
  refine Submodule.span_induction (p := fun y _ => ofChordSpace k (unframedSection k 1 y)
    ∈ cyclePart k (fun _ : Unit => SiteKind.circle)) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨D, hD, rfl⟩
    rw [unframedSection_of]
    exact ofChordSpace_isolateSum_mem_cyclePart (by rw [hD]; exact hd)
  · rw [map_zero, map_zero]
    exact Submodule.zero_mem _
  · intro a b _ _ ha hb
    rw [map_add, map_add]
    exact Submodule.add_mem _ ha hb
  · intro r a _ ha
    rw [map_smul, map_smul]
    exact Submodule.smul_mem _ r ha

end Deframing

section Series

variable {k : Type*} [Field k] [CharZero k] [Invertible (2 : k)]

/-- A series of chord diagrams on a circle all of whose terms of positive degree are sent by the
map `λ` to combinations of closed diagrams with a cycle. -/
def IsCycleSeries (x : Space.Completed k 1) : Prop :=
  ∀ d, d ≠ 0 →
    ofChordSpace k (x d : ChordDiagram.Space k 1) ∈ cyclePart k (fun _ : Unit => SiteKind.circle)

omit [CharZero k] in
/-- The elements that the map `λ` sends to combinations of closed diagrams with a cycle form an
ideal of the algebra of chord diagrams. -/
theorem ofChordSpace_mul_mem_cyclePart {a : ChordDiagram.Space k 1}
    (ha : ofChordSpace k a ∈ cyclePart k (fun _ : Unit => SiteKind.circle))
    (b : ChordDiagram.Space k 1) :
    ofChordSpace k (a * b) ∈ cyclePart k (fun _ : Unit => SiteKind.circle) := by
  rw [ChordDiagram.Space.mul_eq_connectedSum, ofChordSpace_connectedSum]
  exact connSum_mem_cyclePart (Or.inr rfl) ha _

omit [CharZero k] in
/-- The product of two series whose terms of positive degree vanish modulo diagrams with a cycle
has the same property. -/
theorem IsCycleSeries.mul {x y : Space.Completed k 1} (hx : IsCycleSeries x)
    (hy : IsCycleSeries y) : IsCycleSeries (x * y) := by
  intro d hd
  rw [Space.Completed.mul_apply, map_sum]
  refine Submodule.sum_mem _ fun p hp => ?_
  by_cases h1 : p.1 = 0
  · have h2 : p.2 ≠ 0 := by
      have := Finset.mem_antidiagonal.mp hp
      omega
    rw [mul_comm]
    exact ofChordSpace_mul_mem_cyclePart (hy _ h2) _
  · exact ofChordSpace_mul_mem_cyclePart (hx _ h1) _

omit [CharZero k] in
/-- The unit series has no term of positive degree. -/
theorem isCycleSeries_one : IsCycleSeries (1 : Space.Completed k 1) := by
  intro d hd
  rw [Space.Completed.one_apply, if_neg hd, map_zero]
  exact Submodule.zero_mem _

omit [CharZero k] in
/-- The powers of a series whose terms of positive degree vanish modulo diagrams with a cycle have
the same property. -/
theorem IsCycleSeries.pow {x : Space.Completed k 1} (hx : IsCycleSeries x) (n : ℕ) :
    IsCycleSeries (x ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact isCycleSeries_one
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul hx

omit [CharZero k] in
/-- The inverse of a series that begins with the unit and whose terms of positive degree vanish
modulo diagrams with a cycle has the same property. -/
theorem IsCycleSeries.ringInverse {x : Space.Completed k 1}
    (h0 : (x 0 : ChordDiagram.Space k 1) = 1) (hx : IsCycleSeries x) :
    IsCycleSeries (Ring.inverse x) := by
  intro d hd
  have hu : IsUnit x := Space.Completed.isUnit_of_apply_zero x h0
  have h1 : Ring.inverse x * x = 1 := Ring.inverse_mul_cancel x hu
  have h2 : ((Ring.inverse x * x) d : ChordDiagram.Space k 1) = 0 := by
    rw [h1, Space.Completed.one_apply, if_neg hd]
  rw [Space.Completed.mul_apply,
    ← Finset.add_sum_erase _ _ (Finset.mem_antidiagonal.mpr (add_zero d) :
      (d, 0) ∈ Finset.antidiagonal d), h0, mul_one] at h2
  rw [eq_neg_of_add_eq_zero_left h2, map_neg, map_sum]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun p hp => ?_)
  have hp2 : p.2 ≠ 0 := by
    intro h
    apply (Finset.mem_erase.mp hp).1
    have := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hp).2
    ext <;> simp_all
  rw [mul_comm]
  exact ofChordSpace_mul_mem_cyclePart (hx _ hp2) _

end Series

end Jacobi

namespace Kontsevich

open Jacobi ChordDiagram TangleSpace

open scoped Manifold

/-- The framed Kontsevich integral of a knot with the zero framing: every term of positive
degree is a combination of closed diagrams with a cycle. -/
theorem isCycleSeries_framedIntegral
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    IsCycleSeries (framedIntegral K 0) := by
  rw [framedIntegral_eq_mul]
  refine IsCycleSeries.mul (fun d hd => ?_) (fun d hd => ?_)
  · exact ofChordSpace_unframedSection_mem_cyclePart hd (integral K d).2
  · change ofChordSpace ℂ
      (((((0 : ℤ) : ℂ) / 2) ^ d / (d.factorial : ℂ)) •
        ChordDiagram.Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) ^ d) ∈ _
    rw [Int.cast_zero, zero_div, zero_pow hd, zero_div, zero_smul, map_zero]
    exact Submodule.zero_mem _

namespace stringLinkIntegral

variable {m : ℕ}

/-- Every term of positive degree of a power of the inverse of the framed integral of the hump is
a combination of closed diagrams with a cycle. -/
theorem humpPower_mem_cyclePart (n : ℕ) {e : ℕ} (he : e ≠ 0) :
    humpPower n e ∈ cyclePart ℂ (fun _ : Unit => SiteKind.circle) := by
  rw [humpPower, ← framedIntegral_knot_zero]
  exact (((isCycleSeries_framedIntegral hump).ringInverse (framedIntegral_apply_zero hump 0)).pow n)
    e he

/-- Dividing a strand by a power of the integral of the hump changes every term by a combination
of diagrams with a cycle. -/
theorem normalize_sub_mem_cyclePart (i : Fin m) (n : ℕ)
    (y : ℕ → TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) (d : ℕ) :
    normalize i n y d - y d ∈ cyclePart ℂ (fun _ : Fin m => SiteKind.interval) := by
  unfold normalize
  rw [← Finset.add_sum_erase _ _ (Finset.mem_antidiagonal.mpr (zero_add d) :
    (0, d) ∈ Finset.antidiagonal d)]
  have h0 : TangleSpace.connSum ℂ (fun _ : Fin m => SiteKind.interval) i (Or.inl rfl)
      (humpPower n 0) (y d) = y d := by
    rw [humpPower_apply_zero]
    exact TangleSpace.connSum_empty_left ℂ _ i _ _
  rw [h0, add_sub_cancel_left]
  refine Submodule.sum_mem _ fun p hp => ?_
  have hp1 : p.1 ≠ 0 := by
    intro h
    apply (Finset.mem_erase.mp hp).1
    have := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hp).2
    ext <;> simp_all
  exact connSum_mem_cyclePart (Or.inl rfl) (humpPower_mem_cyclePart n hp1) _

/-- The terms of the Kontsevich integral of a tangle with the zero framing differ from the terms
of the integral without framing and without normalisation by combinations of diagrams with a
cycle. -/
theorem term_zero_sub_unframedTerm_mem_cyclePart (T : TangleB m 0) (d : ℕ) :
    term T 0 d - unframedTerm T d ∈ cyclePart ℂ (fun _ : Fin m => SiteKind.interval) := by
  unfold term
  rw [framedTerm_zero_framing]
  have key : ∀ (l : List (Fin m)) (d : ℕ),
      l.foldr (fun i y => normalize i (numMaxima T i) y) (unframedTerm T) d - unframedTerm T d
        ∈ cyclePart ℂ (fun _ : Fin m => SiteKind.interval) := by
    intro l
    induction l with
    | nil =>
      intro d
      rw [List.foldr_nil, sub_self]
      exact Submodule.zero_mem _
    | cons i l ih =>
      intro d
      rw [List.foldr_cons]
      have := Submodule.add_mem _ (normalize_sub_mem_cyclePart i (numMaxima T i)
        (l.foldr (fun i y => normalize i (numMaxima T i) y) (unframedTerm T)) d) (ih d)
      rwa [sub_add_sub_cancel] at this
  exact key _ d

end stringLinkIntegral

end Kontsevich
