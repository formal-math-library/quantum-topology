/-
Near data give equal coefficients of direct words.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.CobordismRelations
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.DifferentialWords
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.LeadingArcs
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.LeadingSigns
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.NearNames
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.StepAlgebras
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.StepsExist

/-!
# Coefficients of direct words

Two sequences of data that converge to one with nondegenerate chords are joined by cobordisms near
the trivial one.  Their chain maps send each chord to a unit times its counterpart, and to words of
buildings of the limit.  So the coefficients of a word to which buildings lead directly are the same
in the two differentials, up to units.  For one knot with the same operators at its chords they are
equal.

## Main results

* `KnotContact.eventually_associated_wordCoeff`: coefficients up to units, for knots that converge.
* `KnotContact.eventually_wordCoeff_eq`: equal coefficients, for one knot.
-/

open ComplementaryLemmas (lineWord)
open Filter NgDGA Set Topology
open scoped ContDiff LaurentPolynomial Manifold

noncomputable section

namespace KnotContact

section Relation

variable {K K' K₀ : SpaceKnot} {p p' : Space} {J J' J₀ : Phase → Phase →L[ℝ] Phase}
  {r : ReebChord K₀ ≃ ReebChord K} {r' : ReebChord K₀ ≃ ReebChord K'}

/-- **The coefficients of a direct word** in two differentials with a chain map between them. -/
private theorem wordCoeff_mul_eq_of_isDirect {C : Cobordism K p J K' p' J'} {W : C.ArcRule}
    {cap' : ∀ c : ReebChord K', FramedCapping J' c} {cap : ∀ c : ReebChord K, FramedCapping J c}
    (F : (C.knotKind W cap' cap).Count)
    {d : ReebChord K → FreeAlgebra Coefficient (ReebChord K)}
    {d' : ReebChord K' → FreeAlgebra Coefficient (ReebChord K')}
    (hd : IsFramedDifferential K J d) (hd' : IsFramedDifferential K' J' d')
    (hF : ∀ c, Cobordism.chainMap F (d' c) = signedDer ReebChord.degree d
      (Cobordism.chainMap F (FreeAlgebra.ι Coefficient c)))
    (h : ∀ (D : ConeDisc K J) (c : ReebChord K₀) (b : Fin D.arity → ReebChord K₀),
      D.positive = r c → (∀ i, D.negative i = r (b i)) → HasBuilding J₀ c (List.ofFn b))
    (h' : ∀ (D : ConeDisc K' J') (c : ReebChord K₀) (b : Fin D.arity → ReebChord K₀),
      D.positive = r' c → (∀ i, D.negative i = r' (b i)) → HasBuilding J₀ c (List.ofFn b))
    (hC : ∀ (D : C.Disc) (c : ReebChord K₀) (b : Fin D.arity → ReebChord K₀),
      D.top = (r' c).toLinkChord p' → (∀ i, D.chord i = .inl ((r (b i)).toLinkChord p)) →
        HasBuilding J₀ c (List.ofFn b))
    {lead : ReebChord K₀ → Coefficient} (hlead : ∀ y, wordCoeff [r y]
      (Cobordism.chainMap F (FreeAlgebra.ι Coefficient (r' y))) = lead y)
    {x : ReebChord K₀} {w : List (ReebChord K₀)} (hw : w.length ≤ 1) (hdir : IsDirect J₀ x w) :
    wordCoeff (w.map r') (d' (r' x)) * (w.map lead).prod =
      lead x * wordCoeff (w.map r) (d (r x)) := by
  have h1 := wordCoeff_mul_eq_of_direct (H := HasBuilding J₀) (fun z => .letter z)
    (f := r'.symm) (g := r.symm) (deg := ReebChord.degree) (F := Cobordism.chainMap F)
    r'.symm.injective r.symm.injective (d := d') (d' := d)
    (fun a v hv => ⟨(hd'.hasBuilding h' hv).1, fun h1 => by
      have h2 := (hd'.hasBuilding h' hv).2
      simp [h1] at h2⟩)
    (fun b v hv => (hd.hasBuilding h hv).imp_right fun h1 => by omega) (fun a v hv => by
      obtain ⟨D, b, ha, hb, rfl⟩ : ∃ (D : C.Disc) (b : Fin D.arity → ReebChord K),
          D.top = a.toLinkChord p' ∧ (∀ i, D.chord i = .inl ((b i).toLinkChord p)) ∧
            List.ofFn b = v := by
        rw [Cobordism.chainMap, FreeAlgebra.lift_ι_apply] at hv
        obtain ⟨i, hi⟩ := F.exists_of_wordCoeff_ne_zero hv
        exact ⟨(F.disc i).1, _, (F.disc i).2.2.1.trans (congrArg _ (F.top_eq i)),
          (F.disc i).2.2.2, hi⟩
      rw [List.map_ofFn]
      exact hC D _ _ (by simpa using ha) fun i => by simpa using hb i)
    (a := r' x) (b := r x) (by simp) (hF _) (w := w.map r') (w' := w.map r)
    (by simp [List.map_map]) (by simpa [List.map_map, IsDirect] using hdir)
  rw [← hlead x, ← h1]
  congr 1
  obtain _ | ⟨y, _ | _⟩ := w
  · have h2 := wordCoeff_prod ([] : List (ReebChord K)) []
    simpa using h2.symm
  · simp [hlead]
  · simp at hw

end Relation

/-- The leading coefficient of the value of a count is that of its leading disc. -/
private theorem DiscKind.Count.HasLeadingDisc.exists_wordCoeff_eq {X Y : Type} {𝒟 : DiscKind X Y}
    {C : 𝒟.Count} {w : Y → ℕ} {a : X} {y : Y} (h : C.HasLeadingDisc w a y) :
    ∃ i : C.index a, 𝒟.arity (C.disc i) = 1 ∧ (∀ j, 𝒟.chord (C.disc i) j = y) ∧
      wordCoeff [y] (wordFree fibreScalar torusScalar (C.toDiscCount.value a)) =
        fibreScalar ((C.sign i : ℤ) • LaurentPolynomial.T (C.fibre i)) *
          ∏ j, torusScalar (C.arc i j) := by
  classical
  obtain ⟨i, ⟨h1, h2⟩, h3⟩ := h
  refine ⟨i, h1, h2, ?_⟩
  rw [C.wordCoeff_value]
  refine (Finset.sum_eq_single (M := Coefficient) (ι := C.toDiscCount.disc a) i (fun i' _ hi' =>
    if_neg fun h4 => ?_) (fun h => absurd (Finset.mem_univ _) h)).trans (if_pos ?_)
  · have h5 : 𝒟.arity (C.disc i') = 1 := by simpa using congrArg List.length h4
    have h6 : 𝒟.chord (C.disc i') ⟨0, by omega⟩ ∈ [y] := h4 ▸ List.mem_ofFn.2 ⟨_, rfl⟩
    have h7 := h3 i' hi' ⟨0, by omega⟩
    rw [List.mem_singleton.1 h6] at h7
    exact lt_irrefl _ h7
  · refine List.ext_getElem (by simp [h1]) fun k hk hk' => ?_
    simp [h2]

section Limits

variable {K K' : ℕ → SpaceKnot} {K₀ : SpaceKnot} {p₀ : Space}
  {J J' : ℕ → Phase → Phase →L[ℝ] Phase} {J₀ : Phase → Phase →L[ℝ] Phase} {R : ℝ}
  {e : ∀ n, LinkChord K₀ p₀ ≃ LinkChord (K n) p₀}
  {e' : ∀ n, LinkChord K₀ p₀ ≃ LinkChord (K' n) p₀}

/-- Small steps between tori that converge to one with nondegenerate chords. -/
private theorem exists_isSmallStep_of_nondegenerate (hnd : HasMorseLinkChords K₀ p₀)
    (hK : KnotTendsto K K₀) (hK' : KnotTendsto K' K₀) (hJ : StructureTendsto R J J₀)
    (hJ' : StructureTendsto R J' J₀) (hJ₀ : IsAdmissible J₀) (hadm : ∀ n, IsAdmissible (J n))
    (hadm' : ∀ n, IsAdmissible (J' n)) (hn : ∀ n, HasMorseLinkChords (K n) p₀)
    (hn' : ∀ n, HasMorseLinkChords (K' n) p₀) (he : ChordsTendsto id e)
    (he' : ChordsTendsto id e') :
    ∃ (w w' : LinkChord K₀ p₀ ⊕ Empty → ℕ) (R' : ℝ) (ψ : ℕ → ℕ)
      (C : ∀ n, Cobordism (K (ψ n)) p₀ (J (ψ n)) (K' (ψ n)) p₀ (J' (ψ n))), map ψ atTop = atTop ∧
        IsNearTrivial C R' J₀ ∧ ∀ᶠ n in atTop, (C n).IsSmallStep
          ((Equiv.sumEmpty _ _).trans (e (ψ n))) ((Equiv.sumEmpty _ _).trans (e' (ψ n))) w w' := by
  have hfin := hnd.finite_linkChord
  have hc := (hasMorseLinkChords_iff_forall.1 hnd).2
  let unpaired : LinkChord K₀ p₀ ⊕ (Empty ⊕ Empty) ≃ LinkChord K₀ p₀ := Equiv.sumEmpty _ _
  have key {K : ℕ → SpaceKnot} {e : ∀ n, LinkChord K₀ p₀ ≃ LinkChord (K n) p₀}
      (he : ChordsTendsto id e) :
      ChordsTendsto unpaired fun n => unpaired.trans (e n) :=
    ⟨fun a => he.start _, fun a => he.length _, fun n a => he.degree_eq n _, fun n a =>
      he.isPure_iff n _, fun n a => he.isToKnot_iff n _, fun n a => he.isFromKnot_iff n _⟩
  have hinj : Function.Injective (limitChord unpaired) := by
    rintro (a | ⟨⟨⟩⟩) (b | ⟨⟨⟩⟩) h
    exact congrArg Sum.inl h
  exact ⟨_, _, exists_isNearTrivial_isSmallStep hK hK' tendsto_const_nhds tendsto_const_nhds
    hnd.notMem hfin hJ₀ hJ hJ' hadm hadm' hn hn' (key he) (key he') (fun i => ⟨rfl, hc _⟩) nofun
    nofun hinj hinj nofun (fun n => ⟨nofun, nofun, nofun, nofun⟩) fun n => ⟨nofun, nofun, nofun,
      nofun⟩⟩

/-- The pure chords have names, too. -/
private theorem exists_equiv_reebChord {K K₀ : SpaceKnot} {p p₀ : Space}
    (e : LinkChord K₀ p₀ ≃ LinkChord K p) (he : ∀ c, (e c).IsPure ↔ c.IsPure) :
    ∃ r : ReebChord K₀ ≃ ReebChord K, ∀ c, (r c).toLinkChord p = e (c.toLinkChord p₀) :=
  ⟨(ReebChord.equivPure K₀ p₀).trans ((e.subtypeEquiv fun c => (he c).symm).trans
    (ReebChord.equivPure K p).symm), fun _ => rfl⟩

/-- Not all chords of a knot and a point are pure. -/
private theorem range_toLinkChord_ne {K : SpaceKnot} {p : Space} (hp : ∀ s, K 0 s ≠ p) :
    range (ReebChord.toLinkChord (K := K) p) ≠ univ := fun h => by
  obtain ⟨c, hc⟩ := LinkChord.exists_not_isPure hp
  exact hc (ReebChord.range_toLinkChord.subset (h ▸ mem_univ c))

/-- The count of a generic cobordism between two tori is a chain map. -/
private theorem chainMap_eq {K K' : SpaceKnot} {p p' : Space} {J J' : Phase → Phase →L[ℝ] Phase}
    {C : Cobordism K p J K' p' J'} {S₁ : LinkCoordinates K' p'} {S₀ : LinkCoordinates K p}
    {path₁ : ∀ c, FramedPath K' S₁.normal c} {path₀ : ∀ c, FramedPath K S₀.normal c}
    {cap₁ : ∀ c : ReebChord K', FramedCapping J' c}
    {cap₀ : ∀ c : ReebChord K, FramedCapping J c} {τ : S₁.FramedChord → S₀.FramedChord}
    (h : C.IsGeneric (torusData S₁ path₁ cap₁) (torusData S₀ path₀ cap₀) τ)
    (F : (C.countKind (torusData S₁ path₁ cap₁) (torusData S₀ path₀ cap₀) τ).Count)
    (C₁ : (knotKind S₁.isSeifertNormal cap₁ path₁).Count)
    (C₀ : (knotKind S₀.isSeifertNormal cap₀ path₀).Count) (c : ReebChord K') :
    Cobordism.chainMap (cap₁ := cap₁) (cap₀ := cap₀) F (conormalValue C₁ c) =
      signedDer ReebChord.degree (conormalValue C₀)
        (Cobordism.chainMap (cap₁ := cap₁) (cap₀ := cap₀) F (FreeAlgebra.ι Coefficient c)) := by
  refine Cobordism.chainMap_conormalValue F C₁ C₀ c ?_
  have h1 := h.wordHom_value_eq (C₁ := linkCount C₁) (F := F) (C₀ := linkCount C₀) c
  rwa [show (torusData S₀ path₀ cap₀).degree = ReebChord.degree from
    funext fun c => c.degree_toLinkChord (p := p)] at h1

/-- The coefficients of direct words are associated for tori whose chords have names. -/
private theorem eventually_associated (hnd : HasMorseLinkChords K₀ p₀)
    (hK : KnotTendsto K K₀) (hK' : KnotTendsto K' K₀) (hJ : StructureTendsto R J J₀)
    (hJ' : StructureTendsto R J' J₀) (hJ₀ : IsAdmissible J₀)
    (hn : ∀ n, HasMorseLinkChords (K n) p₀)
    (hn' : ∀ n, HasMorseLinkChords (K' n) p₀) (he : ChordsTendsto id e)
    (he' : ChordsTendsto id e')
    {d : ∀ n, ReebChord (K n) → FreeAlgebra Coefficient (ReebChord (K n))}
    {d' : ∀ n, ReebChord (K' n) → FreeAlgebra Coefficient (ReebChord (K' n))}
    (hd : ∀ n, IsFramedDifferential (K n) (J n) (d n))
    (hd' : ∀ n, IsFramedDifferential (K' n) (J' n) (d' n)) :
    ∀ᶠ n in atTop, ∀ (r : ReebChord K₀ ≃ ReebChord (K n)) (r' : ReebChord K₀ ≃ ReebChord (K' n)),
      (∀ c, (r c).toLinkChord p₀ = e n (c.toLinkChord p₀)) →
      (∀ c, (r' c).toLinkChord p₀ = e' n (c.toLinkChord p₀)) →
      ∀ (x : ReebChord K₀) (w : List (ReebChord K₀)), w.length ≤ 1 → IsDirect J₀ x w →
        Associated (wordCoeff (w.map r) (d n (r x))) (wordCoeff (w.map r') (d' n (r' x))) := by
  have hadm n := (hd n).1.admissible
  have hadm' n := (hd' n).1.admissible
  obtain ⟨w, w', R', ψ, C, hψ, hC, hstep⟩ := exists_isSmallStep_of_nondegenerate hnd hK hK' hJ hJ'
    hJ₀ hadm hadm' hn hn' he he'
  have hψ' : Tendsto ψ atTop atTop := hψ.le
  have hcomp {K : ℕ → SpaceKnot} {e : ∀ n, LinkChord K₀ p₀ ≃ LinkChord (K n) p₀}
      (he : ChordsTendsto id e) : ChordsTendsto id fun n => e (ψ n) :=
    ⟨fun a => (he.start a).comp hψ', fun a => (he.length a).comp hψ', fun _ => he.degree_eq _,
      fun _ => he.isPure_iff _, fun _ => he.isToKnot_iff _, fun _ => he.isFromKnot_iff _⟩
  rw [← hψ, eventually_map]
  filter_upwards [hstep, hψ'.eventually (hJ.eventually_hasBuilding hK tendsto_const_nhds
    (fun n => (hadm n).1) hJ₀ hnd he), hψ'.eventually (hJ'.eventually_hasBuilding hK'
    tendsto_const_nhds (fun n => (hadm' n).1) hJ₀ hnd he'), hC.eventually_hasBuilding
    (fun m V hV => hψ'.eventually (hK m V hV)) (fun m V hV => hψ'.eventually (hK' m V hV))
    tendsto_const_nhds tendsto_const_nhds (fun n => (hadm _).1) (fun n => (hadm' _).1) hJ₀.1 hnd
    (hcomp he) (hcomp he')] with n h h1 h1' h2 r r' hr hr' x v hv hdir
  obtain ⟨N₀, hN₀, cap₀, path₀, C₀, h₀⟩ := (hd (ψ n)).exists_count
  obtain ⟨N₁, hN₁, cap₁, path₁, C₁, h₁⟩ := (hd' (ψ n)).exists_count
  obtain ⟨R₀, hR₀⟩ := hN₀.exists_isTorusFrame
  obtain ⟨R₁, hR₁⟩ := hN₁.exists_isTorusFrame
  let S₀ : LinkCoordinates (K (ψ n)) p₀ := ⟨N₀, hN₀, R₀, hR₀, (hn _).notMem⟩
  let S₁ : LinkCoordinates (K' (ψ n)) p₀ := ⟨N₁, hN₁, R₁, hR₁, (hn' _).notMem⟩
  obtain ⟨τ, hτ₁, hτ₂, hτ₃⟩ :=
    LinkCoordinates.exists_pullBack S₀ S₁ (C n).map_knot (C n).map_point h.norm_fderiv_sub_le
  have hgen : (C n).IsGeneric (torusData S₁ path₁ cap₁) (torusData S₀ path₀ cap₀) τ := h.isGeneric
    (isGeneric_torusData (hd' _).1 (hn' _)) (isGeneric_torusData (hd _).1 (hn _)) rfl
    (iff_of_false (range_toLinkChord_ne (hn' _).notMem) (range_toLinkChord_ne (hn _).notMem))
    ⟨hτ₁, hτ₂, hτ₃⟩ fun E ⟨c, hc⟩ hE => by
      obtain ⟨s, hs, -⟩ := c.start_mem
      exact absurd (hs.trans ((congrArg (fun c => c.start.1) hc).trans hE.1.1.1)) ((hn' _).notMem s)
  obtain ⟨F⟩ := hgen.nonempty_count
  have hlead (y : ReebChord K₀) := (h.hasLeadingDisc ReebChord.toLinkChord_injective F (a := r' y)
    (b := r y) (hr' y) (hr y)).exists_wordCoeff_eq
  let lead (y : ReebChord K₀) : Coefficient := wordCoeff [r y] (Cobordism.chainMap (cap₁ := cap₁)
    (cap₀ := cap₀) F (FreeAlgebra.ι Coefficient (r' y)))
  have hunit (y : ReebChord K₀) : IsUnit (lead y) := by
    obtain ⟨i, -, -, hi⟩ := hlead y
    have h3 : lead y = wordCoeff [r y] (wordFree fibreScalar torusScalar
        (F.toDiscCount.value (r' y))) :=
      congrArg (wordCoeff [r y]) (FreeAlgebra.lift_ι_apply _ _)
    exact (h3.trans hi) ▸ F.isUnit_scalar i
  have h3 := wordCoeff_mul_eq_of_isDirect (J₀ := J₀) (r := r) (r' := r') (cap' := cap₁)
    (cap := cap₀) F (hd _) (hd' _) (fun c => by rw [h₁, h₀]; exact chainMap_eq hgen F C₁ C₀ c)
    (fun D c b hc hb => h1 D c b (by rw [hc, hr]) fun i => by rw [hb, hr])
    (fun D c b hc hb => h1' D c b (by rw [hc, hr']) fun i => by rw [hb, hr'])
    (fun D c b hc hb => h2 D c b (hc.trans (hr' c)) fun i => (hb i).trans (congrArg _ (hr _)))
    (fun y => rfl) hv hdir (lead := lead)
  have h4 : IsUnit (v.map lead).prod := by
    obtain _ | ⟨y, _ | _⟩ := v
    · simp
    · simpa using hunit y
    · simp at hv
  exact (associated_unit_mul_left _ _ (hunit x)).symm.trans
    (h3 ▸ associated_mul_unit_left _ _ h4)

/-- Along a subsequence the chords of knots that converge have names. -/
private theorem exists_chordsTendsto {φ : ℕ → ℕ} (h : ∀ k, ∃ e : LinkChord K₀ p₀ ≃
    LinkChord (K (φ k)) p₀, ∀ c, ‖(e c).start - c.start‖ < 1 / (k + 1) ∧
      |(e c).length - c.length| < 1 / (k + 1) ∧ (e c).degree = c.degree ∧
        ((e c).IsPure ↔ c.IsPure) ∧ ((e c).IsToKnot ↔ c.IsToKnot) ∧
          ((e c).IsFromKnot ↔ c.IsFromKnot)) :
    ∃ e : ∀ k, LinkChord K₀ p₀ ≃ LinkChord (K (φ k)) p₀, ChordsTendsto id e := by
  choose e he using h
  have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  exact ⟨e, fun c => tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
    (fun k => (he k c).1.le) h0), fun c => tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero
      (fun _ => norm_nonneg _) (fun k => (he k c).2.1.le) h0), fun k c _ => (he k c).2.2.1,
        fun k c => (he k c).2.2.2.1, fun k c => (he k c).2.2.2.2.1, fun k c => (he k c).2.2.2.2.2⟩

/-- **Near data give equal coefficients of direct words**, up to units. -/
theorem eventually_associated_wordCoeff (hK₀ : HasMorseChords K₀) (hK : KnotTendsto K K₀)
    (hK' : KnotTendsto K' K₀) (hJ : StructureTendsto R J J₀) (hJ' : StructureTendsto R J' J₀)
    (hJ₀ : IsAdmissible J₀) {d : ∀ n, ReebChord (K n) → FreeAlgebra Coefficient (ReebChord (K n))}
    {d' : ∀ n, ReebChord (K' n) → FreeAlgebra Coefficient (ReebChord (K' n))}
    (hd : ∀ n, IsFramedDifferential (K n) (J n) (d n))
    (hd' : ∀ n, IsFramedDifferential (K' n) (J' n) (d' n)) {X : Type*} {N₀ : X → ReebChord K₀}
    {N : ∀ n, X → ReebChord (K n)} {N' : ∀ n, X → ReebChord (K' n)}
    (hN : ∀ x, Tendsto (fun n => ((N n x).start, (N n x).length)) atTop
      (𝓝 ((N₀ x).start, (N₀ x).length)))
    (hN' : ∀ x, Tendsto (fun n => ((N' n x).start, (N' n x).length)) atTop
      (𝓝 ((N₀ x).start, (N₀ x).length))) {x : X} {w : List X} (hw : w.length ≤ 1)
    (h : IsDirect J₀ (N₀ x) (w.map N₀)) :
    ∀ᶠ n in atTop, Associated (wordCoeff (w.map (N n)) (d n (N n x)))
      (wordCoeff (w.map (N' n)) (d' n (N' n x))) := by
  obtain ⟨p, hp⟩ := hK₀.exists_hasMorseLinkChords
  by_contra hcon
  obtain ⟨φ, hφ, h1⟩ := extraction_forall_of_frequently fun k : ℕ =>
    ((not_eventually.1 hcon).and_eventually ((hp.eventually_exists_equiv hK tendsto_const_nhds
      (Nat.one_div_pos_of_nat (n := k))).and (hp.eventually_exists_equiv hK' tendsto_const_nhds
        (Nat.one_div_pos_of_nat (n := k)))))
  obtain ⟨e, he⟩ := exists_chordsTendsto fun k => (h1 k).2.1.2
  obtain ⟨e', he'⟩ := exists_chordsTendsto fun k => (h1 k).2.2.2
  have hφ' := hφ.tendsto_atTop
  choose r hr using fun k => exists_equiv_reebChord (e k) (he.isPure_iff k)
  choose r' hr' using fun k => exists_equiv_reebChord (e' k) (he'.isPure_iff k)
  have h2 := eventually_associated hp (fun m V hV => hφ'.eventually (hK m V hV))
    (fun m V hV => hφ'.eventually (hK' m V hV)) (hJ.comp hφ') (hJ'.comp hφ') hJ₀
    (fun k => (h1 k).2.1.1) (fun k => (h1 k).2.2.1) he he' (fun k => hd _) fun k => hd' _
  have hlim {K : ℕ → SpaceKnot} {e : ∀ k, LinkChord K₀ p ≃ LinkChord (K k) p}
      (he : ChordsTendsto id e) {r : ∀ k, ReebChord K₀ ≃ ReebChord (K k)}
      (hr : ∀ k c, (r k c).toLinkChord p = e k (c.toLinkChord p)) (c : ReebChord K₀) :
      Tendsto (fun k => ((r k c).start, (r k c).length)) atTop (𝓝 (c.start, c.length)) :=
    ((he.start (c.toLinkChord p)).prodMk_nhds (he.length (c.toLinkChord p))).congr fun k => by
      rw [← hr]
      rfl
  have hname (y : X) : ∀ᶠ k in atTop, N (φ k) y = r k (N₀ y) ∧ N' (φ k) y = r' k (N₀ y) :=
    (hK₀.eventually_eq (fun m V hV => hφ'.eventually (hK m V hV)) ((hN y).comp hφ')
      (hlim he hr _)).and (hK₀.eventually_eq (fun m V hV => hφ'.eventually (hK' m V hV))
        ((hN' y).comp hφ') (hlim he' hr' _))
  obtain ⟨k, h3, h4, h5⟩ := (h2.and ((hname x).and
    ((eventually_all_finite w.finite_toSet).2 fun y _ => hname y))).exists
  refine (h1 k).1 ?_
  have h6 := h3 (r k) (r' k) (hr k) (hr' k) (N₀ x) (w.map N₀) (by simpa using hw) h
  rw [List.map_map, List.map_map] at h6
  rw [h4.1, h4.2, List.map_congr_left fun y hy => (h5 y hy).1,
    List.map_congr_left fun y hy => (h5 y hy).2]
  exact h6

end Limits

section Fixed

variable {K : SpaceKnot} {N : ℝ → Space} {J J' : ℕ → Phase → Phase →L[ℝ] Phase}
  {J₀ : Phase → Phase →L[ℝ] Phase} {R : ℝ}

/-- Framed chords are carried by the identity. -/
private theorem isPullBack_refl {p : Space} {S : LinkCoordinates K p} :
    LinkCoordinates.IsPullBack (S₀ := S) (S₁ := S) (Diffeomorph.refl 𝓘(ℝ, Space) Space ∞) id := by
  have h (x : Phase) : cotangentLift (Diffeomorph.refl 𝓘(ℝ, Space) Space ∞).symm x = x :=
    congrFun cotangentLift_id x
  refine ⟨fun e _ U hU => ?_, fun _ _ => rfl, fun _ _ _ hA => ?_⟩ <;> simp only [h] <;> assumption

/-- Small steps between structures that converge do not move the knot. -/
private theorem exists_isSmallStep_of_fixed {p : Space} (hp : HasMorseLinkChords K p)
    (hJ : StructureTendsto R J J₀) (hJ' : StructureTendsto R J' J₀) (hJ₀ : IsAdmissible J₀)
    (hadm : ∀ n, IsAdmissible (J n)) (hadm' : ∀ n, IsAdmissible (J' n)) :
    ∃ (w w' : LinkChord K p ⊕ Empty → ℕ) (R' : ℝ) (C : ∀ n, Cobordism K p (J n) K p (J' n)),
      IsNearTrivial C R' J₀ ∧ (∀ n, (C n).map = Diffeomorph.refl 𝓘(ℝ, Space) Space ∞) ∧
        ∀ᶠ n in atTop, (C n).IsSmallStep (Equiv.sumEmpty _ _) (Equiv.sumEmpty _ _) w w' := by
  have hd (q : Space) : ‖fderiv ℝ (Diffeomorph.refl 𝓘(ℝ, Space) Space ∞) q -
      ContinuousLinearMap.id ℝ Space‖ ≤ 1 / 4 := by
    rw [show ⇑(Diffeomorph.refl 𝓘(ℝ, Space) Space ∞) = id from rfl, fderiv_id, sub_self, norm_zero]
    norm_num
  obtain ⟨R₁, C, hC, hmap⟩ := exists_isNearTrivial_of_map (K := fun _ => K) (K' := fun _ => K)
    (p := fun _ => p) (p' := fun _ => p) (φ := fun _ => Diffeomorph.refl 𝓘(ℝ, Space) Space ∞)
    (R₁ := 0) (fun _ _ _ => rfl) (IsSmoothLimit.const isOpen_univ contDiff_id.contDiffOn).tendsto
    (fun _ _ => rfl) (fun _ => rfl) (fun _ => hd) hadm hadm' hJ₀ hJ hJ'
  obtain ⟨R₂, hR₂⟩ := ((K.periodic 0).compact_of_continuous (by positivity)
    (K.contDiff 0).continuous).isBounded.exists_norm_le
  obtain ⟨C', hC', hmap', hreg⟩ := hC.exists_isRegular (fun _ => (hadm _).1) (fun _ => (hadm' _).1)
    (fun _ => hp) (fun _ => hp) (le_max_left R₁ (max (R₂ + 1) (‖p‖ + 1))) fun n =>
      ⟨fun s => ((hR₂ _ (mem_range_self s)).trans_lt (lt_add_one _)).trans_le
        ((le_max_left _ _).trans (le_max_right _ _)),
        (lt_add_one _).trans_le ((le_max_right _ _).trans (le_max_right _ _)), hmap n ▸ hd⟩
  have hfin := hp.finite_linkChord
  have hc := (hasMorseLinkChords_iff_forall.1 hp).2
  let unpaired : LinkChord K p ⊕ (Empty ⊕ Empty) ≃ LinkChord K p := Equiv.sumEmpty _ _
  have he : ChordsTendsto unpaired fun _ : ℕ => unpaired :=
    ⟨fun _ => tendsto_const_nhds, fun _ => tendsto_const_nhds, fun _ _ _ => rfl, fun _ _ => .rfl,
      fun _ _ => .rfl, fun _ _ => .rfl⟩
  have hinj : Function.Injective (limitChord unpaired) := by
    rintro (a | ⟨⟨⟩⟩) (b | ⟨⟨⟩⟩) h
    exact congrArg Sum.inl h
  have hKK : KnotTendsto (fun _ => K) K := fun m V hV =>
    .of_forall fun _ _ => refl_mem_uniformity hV
  exact ⟨_, _, _, C', hC', fun n => (hmap' n).trans (hmap n), hC'.eventually_isSmallStep hKK hKK
    tendsto_const_nhds tendsto_const_nhds hp.notMem hfin hJ₀ hJ hJ' (fun _ => (hadm _).1)
    (fun _ => (hadm' _).1) he he (fun i => ⟨rfl, hc _⟩) nofun nofun hinj hinj nofun
    (fun n => ⟨nofun, nofun, nofun, nofun⟩) (fun n => ⟨nofun, nofun, nofun, nofun⟩) hreg⟩

/-- **Near structures give equal coefficients of direct words**, if the operators at the chords are
the same. -/
theorem eventually_wordCoeff_eq (hK : HasMorseChords K) (hJ : StructureTendsto R J J₀)
    (hJ' : StructureTendsto R J' J₀) (hJ₀ : IsAdmissible J₀)
    (hreg : ∀ n, IsStandardRegular K (J n)) (hreg' : ∀ n, IsStandardRegular K (J' n))
    (hN : IsSeifertNormal K N) (path : ∀ c, FramedPath K N c) {E : ReebChord K → EndOperator}
    {cap : ∀ n (c : ReebChord K), FramedCapping (J n) c}
    {cap' : ∀ n (c : ReebChord K), FramedCapping (J' n) c}
    (hcap : ∀ n c, (cap n c).toEndOperator = E c) (hcap' : ∀ n c, (cap' n c).toEndOperator = E c)
    {d d' : ℕ → ReebChord K → FreeAlgebra Coefficient (ReebChord K)}
    (hd : ∀ n c, IsSumOverClasses (fun D : ConeDisc K (J n) => D.positive = c ∧ D.IsRigid)
      ConeDisc.IsSame (fun D σ m => D.HasFramedSign (cap n) σ ∧ D.HasFramedWeight hN path m)
        lineWord (d n c))
    (hd' : ∀ n c, IsSumOverClasses (fun D : ConeDisc K (J' n) => D.positive = c ∧ D.IsRigid)
      ConeDisc.IsSame (fun D σ m => D.HasFramedSign (cap' n) σ ∧ D.HasFramedWeight hN path m)
        lineWord (d' n c)) {x : ReebChord K} {w : List (ReebChord K)} (hw : w.length ≤ 1)
    (h : IsDirect J₀ x w) : ∀ᶠ n in atTop, wordCoeff w (d n x) = wordCoeff w (d' n x) := by
  obtain ⟨p, hp⟩ := hK.exists_hasMorseLinkChords
  obtain ⟨Q, hQ⟩ := hN.exists_isTorusFrame
  let S : LinkCoordinates K p := ⟨N, hN, Q, hQ, hp.notMem⟩
  have hadm n := (hreg n).admissible
  have hadm' n := (hreg' n).admissible
  obtain ⟨v, v', R', C, hC, hmap, hstep⟩ := exists_isSmallStep_of_fixed hp hJ hJ' hJ₀ hadm hadm'
  let M (e : ReebChord K → EndOperator) : CountData K p (ReebChord K) :=
    { torusData S path (cap 0) with cap := e }
  have hgen {n : ℕ} (hn : (C n).IsSmallStep (Equiv.sumEmpty _ _) (Equiv.sumEmpty _ _) v v') :
      (C n).IsGeneric (M fun c => (cap' n c).toEndOperator) (M fun c => (cap n c).toEndOperator)
        id :=
    hn.isGeneric (isGeneric_torusData (S := S) (path := path) (cap := cap' n) (hreg' n) hp)
      (isGeneric_torusData (S := S) (path := path) (cap := cap n) (hreg n) hp) rfl .rfl
        (hmap n ▸ isPullBack_refl) fun E ⟨c, hc⟩ hE => by
          obtain ⟨s, hs, -⟩ := c.start_mem
          exact absurd (hs.trans ((congrArg (fun c => c.start.1) hc).trans hE.1.1.1)) (hp.notMem s)
  obtain ⟨k, hk⟩ := eventually_atTop.1 hstep
  have hsign : ∀ᶠ n in atTop, ∀ (D : (C n).Disc) (x : ReebChord K),
      D.IsStrip (x.toLinkChord p) (x.toLinkChord p) → ∀ σ : ℤˣ,
        D.HasSign (E x) (fun _ => E x) σ → σ = 1 := by
    rw [← map_add_atTop_eq_nat k, eventually_map]
    exact (hC.comp_add k).eventually_sign_eq_one (M := M E) (fun _ => hmap _) hJ₀.1
      (hJ.comp (tendsto_add_atTop_nat k)) fun n => (congrArg₂ (fun e₁ e₀ =>
        (C (n + k)).IsGeneric (M e₁) (M e₀) id) (funext (hcap' _)) (funext (hcap _))).mp
          (hgen (hk _ (Nat.le_add_left k n)))
  have hKK : KnotTendsto (fun _ => K) K := fun m V hV =>
    .of_forall fun _ _ => refl_mem_uniformity hV
  have he : ChordsTendsto id fun _ : ℕ => Equiv.refl (LinkChord K p) :=
    ⟨fun _ => tendsto_const_nhds, fun _ => tendsto_const_nhds, fun _ _ _ => rfl, fun _ _ => .rfl,
      fun _ _ => .rfl, fun _ _ => .rfl⟩
  filter_upwards [hstep, hsign,
    hC.eventually_classes_eq_zero hmap (fun n => (hadm n).1) (fun n => (hadm' n).1) hJ₀.1
      hp.finite_linkChord fun c => ((hgen (hk k le_rfl)).lower.framing c).2,
    hJ.eventually_hasBuilding hKK tendsto_const_nhds (fun n => (hadm n).1) hJ₀ hp he,
    hJ'.eventually_hasBuilding hKK tendsto_const_nhds (fun n => (hadm' n).1) hJ₀ hp he,
    hC.eventually_hasBuilding hKK hKK tendsto_const_nhds tendsto_const_nhds (fun n => (hadm n).1)
      (fun n => (hadm' n).1) hJ₀.1 hp he he] with n hn hsign harcs h1 h1' h2
  obtain ⟨F⟩ := (hgen hn).nonempty_count
  obtain ⟨C₀, h₀⟩ := exists_count_of_isSumOverClasses hN (cap n) path (hd n)
  obtain ⟨C₁, h₁⟩ := exists_count_of_isSumOverClasses hN (cap' n) path (hd' n)
  have h3 := wordCoeff_mul_eq_of_isDirect (J₀ := J₀) (r := Equiv.refl _) (r' := Equiv.refl _)
    (cap' := cap' n) (cap := cap n) F ⟨hreg _, N, hN, _, path, hd _⟩
    ⟨hreg' _, N, hN, _, path, hd' _⟩
    (fun c => by
      rw [h₁, h₀]
      exact chainMap_eq (S₁ := S) (S₀ := S) (path₁ := path) (path₀ := path) (hgen hn) F C₁ C₀ c)
    (fun D c b hc hb => h1 D c b (congrArg _ hc) fun i => congrArg _ (hb i))
    (fun D c b hc hb => h1' D c b (congrArg _ hc) fun i => congrArg _ (hb i))
    (fun D c b hc hb => h2 D c b hc hb) (lead := fun _ => 1) (fun y => ?_) hw h
  · simpa using h3.symm
  · obtain ⟨i, hi, hi', h4⟩ := (hn.hasLeadingDisc ReebChord.toLinkChord_injective F (a := y)
      (b := y) rfl rfl).exists_wordCoeff_eq
    refine (congrArg (wordCoeff [y]) (FreeAlgebra.lift_ι_apply _ _)).trans (h4.trans ?_)
    have h5 : (F.disc i).1.IsStrip (y.toLinkChord p) (y.toLinkChord p) :=
      ⟨(F.disc i).2.2.1.trans (congrArg _ (F.top_eq i)), hi, fun j =>
        ((F.disc i).2.2.2 j).trans (congrArg (fun c => Sum.inl (c.toLinkChord p)) (hi' j))⟩
    have h6 : F.sign i = 1 := hsign (F.disc i).1 y h5 _ <|
      (congrArg₂ (fun a b => (F.disc i).1.HasSign a b (F.sign i))
        ((hcap' _ _).trans (congrArg E (F.top_eq i)))
          (funext fun j => (hcap _ _).trans (congrArg E (hi' j)))).mp (F.hasSign i)
    obtain ⟨A, hA, hβ, hm⟩ := F.hasArcs i
    obtain ⟨h7, h8⟩ := harcs _ y.isPure_toLinkChord _ h5 A
      ((congrArg (fun c => S.HasClasses _ _ _ ((M E).framing c) A) h5.1).mp hA)
    have h9 j : Multiplicative.ofAdd (A j 0, A j 1) = 1 := by
      rw [(h7 j).1, (h7 j).2]
      rfl
    refine (congrArg₂ (· * ·) ?_ (Finset.prod_eq_one fun j _ => ?_)).trans (one_mul 1)
    · rw [h6, hm, h8, map_zero, Units.val_one, one_smul, LaurentPolynomial.T_zero, map_one]
    · exact (congrArg torusScalar ((congrFun hβ j).trans (h9 j))).trans (map_one _)

end Fixed

end KnotContact

end
