/-
Small steps near nondegenerate data.
-/
import Canon.Lemmas.NgDGA.IntegerTame
import Canon.Lemmas.FurtherProofs.KnotContact.Cord.Isomorphic
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.StepTriples
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.StepsExist

/-!
# Small steps near nondegenerate data

If the chords of a knot and a point are nondegenerate, then there is a small step between any two
near data.  So the Legendrian algebras there are stable tame isomorphic, and the enhanced triples
are isomorphic.

## Main results

* `KnotContact.HasMorseLinkChords.exists_isSmallStep`: small steps.
* `KnotContact.HasMorseChords.exists_isStableTameIsomorphic`: the algebras of near data.
* `KnotContact.HasMorseLinkChords.exists_isomorphicFixingTorus`: the triples of near data.
-/

open Set Filter Topology

noncomputable section

namespace KnotContact

variable {K K' : ℕ → SpaceKnot} {K₀ : SpaceKnot} {p p' : ℕ → Space} {p₀ : Space} {R : ℝ}
  {J J' : ℕ → Phase → Phase →L[ℝ] Phase} {J₀ : Phase → Phase →L[ℝ] Phase}

/-- Names of the chords of near data, by those of the limit. -/
private theorem chordsTendsto_of_forall {e : ∀ n, LinkChord K₀ p₀ ≃ LinkChord (K n) (p n)}
    (he : ∀ (n : ℕ) c, ‖(e n c).start - c.start‖ < 1 / (n + 1) ∧
      |(e n c).length - c.length| < 1 / (n + 1) ∧ (e n c).degree = c.degree ∧
        ((e n c).IsPure ↔ c.IsPure) ∧ ((e n c).IsToKnot ↔ c.IsToKnot) ∧
          ((e n c).IsFromKnot ↔ c.IsFromKnot)) :
    ChordsTendsto (Equiv.sumEmpty (LinkChord K₀ p₀) (Empty ⊕ Empty)) fun n =>
      (Equiv.sumEmpty _ _).trans (e n) where
  start _ := tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
    (fun n => (he n _).1.le) tendsto_one_div_add_atTop_nhds_zero_nat)
  length _ := tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
    (fun n => (he n _).2.1.le) tendsto_one_div_add_atTop_nhds_zero_nat)
  degree_eq n _ _ := (he n _).2.2.1
  isPure_iff n _ := (he n _).2.2.2.1
  isToKnot_iff n _ := (he n _).2.2.2.2.1
  isFromKnot_iff n _ := (he n _).2.2.2.2.2

/-- **Small steps near nondegenerate data**, up and down.  Their ranks follow the lengths. -/
theorem HasMorseLinkChords.exists_isSmallStep (h : HasMorseLinkChords K₀ p₀)
    (hK : KnotTendsto K K₀) (hK' : KnotTendsto K' K₀) (hp : Tendsto p atTop (𝓝 p₀))
    (hp' : Tendsto p' atTop (𝓝 p₀)) (hJ₀ : IsAdmissible J₀) (hJ : StructureTendsto R J J₀)
    (hJ' : StructureTendsto R J' J₀) (hadm : ∀ n, IsAdmissible (J n))
    (hadm' : ∀ n, IsAdmissible (J' n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, HasMorseLinkChords (K n) (p n) ∧ HasMorseLinkChords (K' n) (p' n) ∧
      ∃ (e : LinkChord K₀ p₀ ⊕ (Empty ⊕ Empty) ≃ LinkChord (K n) (p n))
        (e' : LinkChord K₀ p₀ ⊕ (Empty ⊕ Empty) ≃ LinkChord (K' n) (p' n))
        (w w' : LinkChord K₀ p₀ ⊕ Empty → ℕ),
        HasLengthRanks (fun x => w (pairName e x)) (fun x => w' (pairName e' x)) ε ∧
          (∃ C : Cobordism (K n) (p n) (J n) (K' n) (p' n) (J' n), C.IsSmallStep e e' w w') ∧
            ∃ C : Cobordism (K' n) (p' n) (J' n) (K n) (p n) (J n), C.IsSmallStep e' e w' w := by
  have := h.finite_linkChord
  obtain ⟨φ, hφ, h1⟩ := extraction_forall_of_eventually fun m : ℕ =>
    (h.eventually_exists_equiv hK hp (ε := 1 / (m + 1)) Nat.one_div_pos_of_nat).and
      (h.eventually_exists_equiv hK' hp' (ε := 1 / (m + 1)) Nat.one_div_pos_of_nat)
  choose e he using fun m => (h1 m).1.2
  choose e' he' using fun m => (h1 m).2.2
  have hc (c : LinkChord K₀ p₀) := (hasMorseLinkChords_iff_forall.1 h).2 c
  have hinj : Function.Injective (Sum.elim
      (fun i : LinkChord K₀ p₀ => Equiv.sumEmpty (LinkChord K₀ p₀) (Empty ⊕ Empty) (.inl i))
      fun q : Empty => Equiv.sumEmpty (LinkChord K₀ p₀) (Empty ⊕ Empty) (.inr (.inl q))) :=
    Function.injective_id.sumElim (fun q => q.elim) fun _ q => q.elim
  have hcomp {K : ℕ → SpaceKnot} (hK : KnotTendsto K K₀) : KnotTendsto (fun m => K (φ m)) K₀ :=
    fun m u hu => hφ.tendsto_atTop.eventually (hK m u hu)
  have hstep := KnotContact.exists_isSmallStep (hcomp hK) (hcomp hK')
    (hp.comp hφ.tendsto_atTop) (hp'.comp hφ.tendsto_atTop)
    h.notMem this hJ₀ (hJ.comp hφ.tendsto_atTop) (hJ'.comp hφ.tendsto_atTop) (fun m => hadm (φ m))
    (fun m => hadm' (φ m)) (fun m => (h1 m).1.1) (fun m => (h1 m).2.1) (chordsTendsto_of_forall he)
    (chordsTendsto_of_forall he') (fun i => ⟨rfl, hc i⟩) (fun q => q.elim) (fun q => q.elim) hinj
    hinj (fun q => q.elim) (fun m => ⟨fun q => q.elim, fun q => q.elim, fun q => q.elim,
      fun q => q.elim⟩) fun m =>
        ⟨fun q => q.elim, fun q => q.elim, fun q => q.elim, fun q => q.elim⟩
  obtain ⟨m, hm, hm'⟩ := (hstep.and
    ((chordsTendsto_of_forall he).eventually_hasLengthRanks this (chordsTendsto_of_forall he')
      (fun q => q.elim) (fun q => q.elim) hε)).exists
  exact ⟨φ m, (h1 m).1.1, (h1 m).2.1, _, _, _, _, hm', hm⟩

section Relations

/-- **The algebras of near data** are stable tame isomorphic. -/
theorem HasMorseChords.exists_isStableTameIsomorphic (h : HasMorseChords K₀)
    (hJ₀ : IsAdmissible J₀) {d : ∀ n, ReebChord (K n) → FreeAlgebra Coefficient (ReebChord (K n))}
    {d' : ∀ n, ReebChord (K' n) → FreeAlgebra Coefficient (ReebChord (K' n))}
    (hK : KnotTendsto K K₀) (hK' : KnotTendsto K' K₀) (hJ : StructureTendsto R J J₀)
    (hJ' : StructureTendsto R J' J₀) (hd : ∀ n, IsFramedDifferential (K n) (J n) (d n))
    (hd' : ∀ n, IsFramedDifferential (K' n) (J' n) (d' n)) :
    ∃ n, IsStableTameIsomorphic ReebChord.degree (d n) ReebChord.degree (d' n) := by
  obtain ⟨p, hp⟩ := h.exists_hasMorseLinkChords
  have := hp.finite_linkChord
  obtain ⟨n, hn, hn', e, e', w, w', -, ⟨C, hC⟩, -⟩ := hp.exists_isSmallStep hK hK'
    tendsto_const_nhds tendsto_const_nhds hJ₀ hJ hJ' (fun n => (hd n).1.admissible)
    (fun n => (hd' n).1.admissible) one_pos
  exact ⟨n, NgDGA.isStableTameIsomorphic_symm
    (hC.isStableTameIsomorphic hn hn' (hd n) (hd' n))⟩

/-- **The triples of near data** are isomorphic. -/
theorem HasMorseLinkChords.exists_isomorphicFixingTorus
    (h : HasMorseLinkChords K₀ p₀) (hJ₀ : IsAdmissible J₀)
    {D : ∀ n, LinkChoices (K n)} {D' : ∀ n, LinkChoices (K' n)} (hK : KnotTendsto K K₀)
    (hK' : KnotTendsto K' K₀) (hp : Tendsto (fun n => (D n).point) atTop (𝓝 p₀))
    (hp' : Tendsto (fun n => (D' n).point) atTop (𝓝 p₀))
    (hJ : StructureTendsto R (fun n => (D n).acs) J₀)
    (hJ' : StructureTendsto R (fun n => (D' n).acs) J₀) :
    ∃ n, (D n).IsomorphicFixingTorus (D' n) := by
  have := h.finite_linkChord
  obtain ⟨n, -, -, e, e', w, w', -, ⟨C, hC⟩, -⟩ := h.exists_isSmallStep hK hK' hp hp' hJ₀ hJ hJ'
    (fun n => ⟨(D n).isRegular.cylindrical, (D n).isRegular.standard_at_infinity⟩)
    (fun n => ⟨(D' n).isRegular.cylindrical, (D' n).isRegular.standard_at_infinity⟩) one_pos
  exact ⟨n, hC.isomorphicFixingTorus.symm⟩

end Relations

end KnotContact

end
