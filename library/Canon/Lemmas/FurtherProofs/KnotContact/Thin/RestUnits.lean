/-
Short chords between resting strands bound one strip on each side.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.DirectStrips
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.RestNumbers
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.RestStrips
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.ThinAlgebra

/-!
# Signs of the strips at rest

Near the model, the strips of short chords between resting strands have the same numbers for all
knots and steps. One of the knots is the unknot, whose homology shows that they are units.

## Main results

* `KnotContact.Thin.KnotFamily.eventually_exists_strip_rest`: the numbers are the same units for all
  structures near the model, and also units for all other differentials.
-/

open Filter Set Topology

noncomputable section

namespace KnotContact.Thin

open NgDGA

namespace KnotFamily

variable {n M q : ℕ} {T : KnotFamily n M q} {δ b ε : ℝ}

/-- The flat part of a short chord is the sum of all its discs. -/
private theorem IsPart.isChordSum {cap : ∀ β, ReebChord (T.knot β) → EndOperator}
    {J : Phase → Phase →L[ℝ] Phase} {β : Blocks n} {x : SlicedChord n (M * q)}
    {a : FreeAlgebra Coefficient (SlicedChord n (M * q))}
    (h : T.IsPart cap J β (fun D => D.RotatesBy 0) x a) (hx : ¬ x.IsLong)
    (hN : Function.Surjective (T.name β))
    (hlist : ∀ (D : ConeDisc (T.knot β) J) (x : SlicedChord n (M * q))
      (y : Fin D.arity → SlicedChord n (M * q)), D.positive = T.name β x →
      (∀ i, D.negative i = T.name β (y i)) → T.IsListed β D x y) :
    IsChordSum (cap β) J (T.name β x) (rename Coefficient (T.name β) a) := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨_, (T.coordinates β).isSeifertNormal, T.path β, C, hC, ?_⟩
  convert h using 2 with D
  refine (and_iff_left_of_imp fun hD => ?_).symm
  choose y hy using fun i => hN (D.negative i)
  obtain ⟨h1, -⟩ | ⟨-, -, -, -, -, -, h1, -⟩ := hlist D x y hD.1 fun i => (hy i).symm
  · exact h1
  · exact absurd h1 hx

/-- **The numbers of strips at rest** are the same for all knots and steps, near the model. -/
private theorem eventually_exists_strips (n : ℕ) {M : ℕ} (hM : 0 < M)
    (hδ : δ ∈ Icc (1 / 2) (3 / 2)) (b : ℝ) :
    ∀ᶠ q : ℕ in atTop, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ T : KnotFamily n M q, T.IsThin δ b ε →
      T.IsGeneral → ∀ cap : ∀ K : SpaceKnot, ReebChord K → EndOperator,
      IsUniformCapping cap modelStructure → ∃ k : OffDiag (Fin n) → Bool → ℤ,
        (∀ p, (k p false).natAbs = (k p true).natAbs) ∧ ∀ β, β.IsClosed M → ∀ s p v,
          β.letter q s = none → T.HasStrips cap β s p v (k p v) ∧
          ∀ (J : ℕ → Phase → Phase →L[ℝ] Phase)
            (d : ℕ → ReebChord (T.knot β) → FreeAlgebra Coefficient (ReebChord (T.knot β))),
            StructureTendsto 3 J modelStructure →
            (∀ j, IsFramedDifferential (T.knot β) (J j) (d j)) → ∀ᶠ j in atTop, Associated
              (wordTotal [T.name β (β.short q s (p, v))] (d j (T.name β (.b s p)))) (k p v) := by
  filter_upwards [eventually_isDirect n hM hδ b, eventually_ge_atTop 24] with q h1 hq
  have hm : 0 < M * q := Nat.mul_pos hM (by omega)
  filter_upwards [h1, eventually_staysNear hm δ b, self_mem_nhdsWithin]
    with ε h1 h2 (hε : 0 < ε) T hT hl cap hcap
  by_cases h0 : ∃ β₀ : Blocks n, β₀.IsClosed M
  swap
  · exact ⟨0, fun _ => rfl, fun β hβ => absurd ⟨β, hβ⟩ h0⟩
  obtain ⟨β₀, hβ₀⟩ := h0
  have hR {β : Blocks n} (hβ : β.IsClosed M) : (∀ s, ‖T.knot β 0 s‖ < 3) ∧ ‖T.base β‖ < 3 :=
    ⟨fun s => ((hl β hβ).2.2 s).trans (by norm_num), (hT.norm_base_le β hβ).trans_lt (by norm_num)⟩
  have hmodel {β : Blocks n} (hβ : β.IsClosed M) (c : ReebChord (T.knot β)) :=
    hcap.exists_eq (nonempty_framedCapping isCylindrical_modelStructure (hl β hβ).1 c)
  have hk {β : Blocks n} (hβ : β.IsClosed M) (s p v) : ∃ k, T.HasStrips cap β s p v k :=
    exists_hasLimitTotal (hl β hβ).1 (hl β hβ).2.1 (hR hβ) (hmodel hβ) le_rfl
      ((h1 T hT β hβ s).1 p v)
  choose k hk₀ using hk hβ₀ (-1)
  refine ⟨k, fun p => (hk₀ p false).natAbs_eq (hk₀ p true) hT hcap hl hδ hM hq hε hβ₀
    (h2 T hT β₀ hβ₀) ((h1 T hT β₀ hβ₀ _).1 p true), fun β hβ s p v hs => ?_⟩
  obtain ⟨k', hk'⟩ := hk hβ s p v
  obtain rfl := hk'.eq_of_rest (hk₀ p v) hT hcap hl hδ hM hq hε hβ hβ₀ (h2 T hT β hβ)
    (h2 T hT β₀ hβ₀) hs (letter_neg_one hM hβ₀ (by omega))
  exact ⟨hk', fun J d hJ hd => hk'.eventually_associated (hl β hβ).1 (hl β hβ).2.1 (hR hβ)
    (hmodel hβ) le_rfl ((h1 T hT β hβ s).1 p v) hJ hd⟩

/-- **The strips at rest are units** with the same signs for all knots and steps, near the model, if
those of long chords are units and the half turns without letters over the resting half are counted
alike. -/
theorem eventually_exists_strip_rest (n : ℕ) {M : ℕ} (hM : n < M) (hδ : δ ∈ Icc (1 / 2) (3 / 2))
    (b : ℝ) : ∀ᶠ q : ℕ in atTop, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ T : KnotFamily n M q, T.IsThin δ b ε →
      T.IsGeneral → ∀ cap : ∀ K : SpaceKnot, ReebChord K → EndOperator,
      IsUniformCapping cap modelStructure →
      (∃ J flat half, T.IsApproximation (fun β => cap (T.knot β)) J flat half ∧ ∃ᶠ j in atTop,
        ∀ β, β.IsClosed M → (∀ s i k, IsUnit (wordCount [β.long q s i k false]
            (β.flatClass (.e s i k) [β.long q s i k false]) (flat j β (.e s i k)))) ∧
          ∀ σ i, wordCount [] (turnClass σ 1) (half j β σ (.c (restSlice (M * q) σ) i i)) =
            wordCount [] (turnClass σ (-1)) (half j β σ (.c (restSlice (M * q) σ) i i))) →
      ∃ e : OffDiag (Fin n) → Bool → ℤˣ,
        (∀ J flat half, T.IsApproximation (fun β => cap (T.knot β)) J flat half → ∀ᶠ j in atTop,
          ∀ β, β.IsClosed M → ∀ s p v, β.letter q s = none → wordCount [β.short q s (p, v)]
            (β.flatClass (.b s p) [β.short q s (p, v)]) (flat j β (.b s p)) = e p v) ∧
        ∀ β, β.IsClosed M → ∀ (J : ℕ → Phase → Phase →L[ℝ] Phase)
          (d : ℕ → ReebChord (T.knot β) → FreeAlgebra Coefficient (ReebChord (T.knot β))),
          StructureTendsto 3 J modelStructure →
          (∀ j, IsFramedDifferential (T.knot β) (J j) (d j)) → ∀ᶠ j in atTop,
            ∀ s p v, β.letter q s = none →
              IsUnit (wordTotal [T.name β (β.short q s (p, v))] (d j (T.name β (.b s p)))) := by
  have hM0 : 0 < M := by omega
  have hfin : {β : Blocks n | β.length = M}.Finite := List.finite_length_eq _ M
  rcases n.eq_zero_or_pos with rfl | hn
  · exact .of_forall fun _ => .of_forall fun _ _ hT => absurd hT.pos (lt_irrefl 0)
  obtain ⟨β₀, hβ₀, _, _, _, hd₀, hdeg, h3⟩ := exists_unknotted hn hM hδ b
  filter_upwards [eventually_exists_strips n hM0 hδ b, eventually_hasFamilyWords n hM0 hδ b, h3,
    eventually_ge_atTop 4] with q h1 h2 h3 hq
  have : NeZero (2 * (M * q)) := ⟨by positivity⟩
  filter_upwards [h1, h2, h3] with ε h1 h2 hun T hT hl cap hcap h4
  obtain ⟨k, hk, h1⟩ := h1 T hT hl cap hcap
  -- the numbers in the flat parts
  have h3 {J flat half} (hJ : T.IsApproximation (fun β => cap (T.knot β)) J flat half) :
      ∀ᶠ j in atTop, ((∀ β, β.IsClosed M → ∀ (D : ConeDisc (T.knot β) (J j))
        (x : SlicedChord n (M * q)) (y : Fin D.arity → SlicedChord n (M * q)),
        D.positive = T.name β x → (∀ i, D.negative i = T.name β (y i)) → T.IsListed β D x y) ∧
        HasFamilyWords (flat j) (half j)) ∧
        ∀ β, β.IsClosed M → ∀ s p v, β.letter q s = none → wordCount [β.short q s (p, v)]
          (β.flatClass (.b s p) [β.short q s (p, v)]) (flat j β (.b s p)) = k p v := by
    filter_upwards [h2 T hT (fun β hβ s => ((hl β hβ).2.2 s).le.trans (by norm_num)) hJ,
      (eventually_all_finite hfin).2 fun β _ => eventually_imp_distrib_left.2
        fun hβ : β.IsClosed M => eventually_all.2 fun s => eventually_all.2 fun p =>
          eventually_all.2 fun v => eventually_imp_distrib_left.2 fun hs =>
            (h1 β hβ s p v hs).1 J hJ.tendsto fun j => (hJ.isDifferential j).isRegular β hβ]
      with j h5 hj
    refine ⟨h5, fun β hβ s p v hs => ?_⟩
    have hN := (hT.isNaming β hβ).bijective
    obtain ⟨length, h6⟩ := h5.2.flat_word β hβ
    rw [← wordTotal_eq_wordCount fun a ha => (h6 _ _ a ha).2.1, wordTotal_eq_total,
      ← wordCoeff_rename hN.injective, ← wordTotal_eq_total]
    exact hj β hβ.length_eq hβ s p v hs _
      (((hJ.isDifferential j).flat β hβ _).isChordSum id hN.surjective (h5.1 β hβ))
  -- the unknot shows that they are units
  obtain ⟨J, flat, half, hJ, h4⟩ := h4
  obtain ⟨j, h4, h5, h6⟩ := (h4.and_eventually (h3 hJ)).exists
  have hd := hJ.isDifferential j
  have hlist (D : ConeDisc (T.knot β₀) (J j)) (x) (y) (hx : D.positive = T.name β₀ x)
    (hy : ∀ i, D.negative i = T.name β₀ (y i)) (_ : D.IsRigid) := h5.1 β₀ hβ₀ D x y hx hy
  have hun (p v) : IsUnit (k p v) := by
    have h7 : IsUnit (k p false) := h5.2.isUnit_of_dvd hβ₀ (by nlinarith)
      (hd.isSemifree hT hβ₀ hlist) (h4 β₀ hβ₀).1 (h4 β₀ hβ₀).2 hd₀ hdeg (hun T hT hd hlist) (p := p)
      fun s v hs => by
        rw [h6 β₀ hβ₀ s p v hs]
        cases v
        · exact dvd_rfl
        · exact Int.natAbs_dvd_natAbs.1 (hk p).dvd
    cases v
    · exact h7
    · exact Int.isUnit_iff_natAbs_eq.2 ((hk p).symm.trans (Int.isUnit_iff_natAbs_eq.1 h7))
  choose e he using hun
  refine ⟨e, fun J flat half hJ => (h3 hJ).mono fun j hj β hβ s p v hs =>
    (hj.2 β hβ s p v hs).trans (he p v).symm, fun β hβ J d hJ hd => ?_⟩
  filter_upwards [eventually_all.2 fun s => eventually_all.2 fun p => eventually_all.2 fun v =>
    eventually_imp_distrib_left.2 fun hs => (h1 β hβ s p v hs).2 J d hJ hd] with j hj s p v hs
  exact (hj s p v hs).isUnit_iff.2 ⟨e p v, he p v⟩

end KnotFamily

end KnotContact.Thin

end
