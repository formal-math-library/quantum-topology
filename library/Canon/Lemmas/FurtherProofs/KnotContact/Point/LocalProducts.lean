/-
The products of thin knots at the beginnings of their blocks.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.ProductCounts
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.ProductDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Point.ArcAngles
import Canon.Lemmas.FurtherProofs.KnotContact.Point.StartParts

/-!
# Products of thin knots at the beginnings of their blocks

Thin knots round the origin agree where their blocks begin.  The discs between a chord from the
origin and one to it at such a slice have their boundary there.  So the products of these chords are
the same for all words.

## Main results

* `KnotContact.Thin.AxisKnot.eventually_local_products`
-/

open Filter Set Topology Braid

noncomputable section

namespace KnotContact

variable {U : Set Space} {K K' : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}

namespace Thin

open Classical in
/-- The operators of one link, for the chords over the common part those of the other link. -/
private def LinkCaps.carry (h : AgreesOver U K K') (hp : ∀ s, K' 0 s ≠ p) (C : LinkCaps K p J)
    (C' : LinkCaps K' p J) : LinkCaps K p J where
  cap c := if hc : c.IsOver U then C'.cap (c.carry h hc) else C.cap c
  isCapping c := by
    split_ifs with hc
    exacts [(c.isCapping_carry h hp hc _).1 (C'.isCapping _), C.isCapping c]
  cocap c := if hc : c.1.IsOver U then
    C'.cocap ⟨c.1.carry h hc, (c.1.isFromKnot_carry h hp hc).2 c.2⟩ else C.cocap c
  isCocapping c := by
    split_ifs with hc
    · exact ((C'.isCocapping ⟨_, (c.1.isFromKnot_carry h hp hc).2 c.2⟩).imp
        (c.1.isCocapping_carry h hp hc _).1 (c.1.areCoherent_carry h hp hc _ _).1)
    · exact C.isCocapping c

private theorem LinkCaps.carry_apply (h : AgreesOver U K K') (hp : ∀ s, K' 0 s ≠ p)
    (C : LinkCaps K p J) (C' : LinkCaps K' p J) (c : LinkChord K p) (hc : c.IsOver U) :
    C'.cap (c.carry h hc) = (LinkCaps.carry h hp C C').cap c ∧
      insertedCocap C'.cap C'.cocap (c.carry h hc) =
        insertedCocap (LinkCaps.carry h hp C C').cap (LinkCaps.carry h hp C C').cocap c := by
  by_cases h2 : c.IsFromKnot
  · simp [insertedCocap, LinkCaps.carry, hc, h2, (c.isFromKnot_carry h hp hc).2 h2]
  · simp [insertedCocap, LinkCaps.carry, hc, h2, (c.isFromKnot_carry h hp hc).not.2 h2]

namespace AxisKnot

variable {n M : ℕ} {δ : ℝ}

open Classical in
/-- **The products at the beginnings of the blocks** are the same for all words, if the operators of
the common chords agree. -/
theorem eventually_local_products (hM : 0 < M) (hδ : δ ∈ Icc (1 / 2 : ℝ) (3 / 2)) (b c : ℝ) :
    ∀ᶠ q : ℕ in atTop, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ β β' : Blocks n, β.IsClosed M → β'.IsClosed M →
      ∀ (A A' : AxisKnot n (M * q)) (hA : A.IsThin β q δ b c ε) (hA' : A'.IsThin β' q δ b c ε),
      ∀ J : ℕ → Phase → Phase →L[ℝ] Phase, StructureTendsto 3 J modelStructure →
      ∀ (hJ : ∀ j, IsRegularLinkStructure A.knot 0 (J j))
        (hJ' : ∀ j, IsRegularLinkStructure A'.knot 0 (J j)), ∀ᶠ j in atTop,
      ∀ (_ : LinkCaps A.knot 0 (J j)) (C' : LinkCaps A'.knot 0 (J j)),
      ∃ C : LinkCaps A.knot 0 (J j),
      ∀ (hD : (hA.data (hJ j) C).HasFiniteCounts) (hD' : (hA'.data (hJ' j) C').HasFiniteCounts),
      ∃ f : PureChord A.knot 0 0 → PureChord A'.knot 0 0,
        (∀ s p, q ∣ s.val → f (hA.names.short (s, p)) = hA'.names.short (s, p)) ∧
        ∀ s i j, q ∣ s.val →
          (LinkChoices.tripleValues hD').product (hA'.names.toNarrow (s, i))
              (hA'.names.fromNarrow (s, j)) =
            wordHom (fun y => wordElement (chordLetter (f y)))
              ((LinkChoices.tripleValues hD).product (hA.names.toNarrow (s, i))
                (hA.names.fromNarrow (s, j))) := by
  filter_upwards [eventually_ge_atTop 30] with q hq
  have hm₀ : 1 < M * q := lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left q hM)
  have hfin : {β : Blocks n | β.length = M}.Finite := List.finite_length_eq _ M
  have hover : ∀ β ∈ {β : Blocks n | β.length = M}, ∀ᶠ ε : ℝ in 𝓝[>] 0, β.IsClosed M →
      ∀ A : AxisKnot n (M * q), A.IsThin β q δ b c ε →
      ∀ J : ℕ → Phase → Phase →L[ℝ] Phase, StructureTendsto 3 J modelStructure →
      (∀ l, IsCylindrical (J l)) → ∀ᶠ l in atTop, ∀ (s : ZMod (2 * (M * q))) (i j : Fin n),
        q ∣ s.val → ∀ D : LinkDisc A.knot 0 (J l), IsProductDisc (A.axisName (.toNarrow s i))
          (A.axisName (.fromNarrow s j)) D → D.IsOver (startPart M q δ b c ε β) := by
    rintro β rfl
    by_cases hβ : (β.IsClosed β.length ∧
      IsSliced (β.length * q) (β.slot β.length) (ripple (β.length * q) b (b ^ 2) (β.radius δ))
        (ripple (β.length * q) b 0 fun i θ => β.height δ i θ + c)) ∧
      (∀ i, IsWave (β.length * q) (ripple (β.length * q) b (b ^ 2) (β.radius δ) i)) ∧
      ∀ i j θ, Real.sin (2 * (β.length * q : ℕ) * θ) = 0 →
        ripple (β.length * q) b 0 (fun i θ => β.height δ i θ + c) i θ +
          ripple (β.length * q) b 0 (fun i θ => β.height δ i θ + c) j (θ + Real.pi) ≠ 0
    swap
    · exact .of_forall fun ε hβ' A hA =>
        absurd ⟨⟨hβ', hA.isSliced⟩, hA.isWave, hA.height_add_ne_zero⟩ hβ
    filter_upwards [hβ.1.2.eventually_isOver_product (by omega) hβ.1.1.sameCycle hβ.2.1 hβ.2.2]
      with ε h1 _ A hA J hJ hcyl
    filter_upwards [h1 A.knot ⟨_, hA.knot_eq⟩ J hJ hcyl] with l h2 s i j hs D hD
    have h3 := h2 _ _ D hD (β.strandAt q s i) (β.strandAt q s j) (narrowAngle s)
      (hA.isAxisNaming.isToKnot (.toNarrow s i) trivial).2.symm
      (hA.isAxisNaming.isFromKnot (.fromNarrow s j) id).2.symm (by
        rw [(sin_narrowAngle (by omega) s).2.1]
        norm_num)
    have h4 : _ ⊆ startPart β.length q δ b c ε β :=
      union_subset_union_right {0} fun x hx => ⟨s, hs, hx⟩
    exact ⟨⟨h4 h3.top.1, h4 h3.top.2⟩, fun i => ⟨h4 (h3.chord i).1, h4 (h3.chord i).2⟩,
      fun t ht => h4 (h3.boundary t ht)⟩
  filter_upwards [self_mem_nhdsWithin, (eventually_all_finite hfin).2 hover]
    with ε (hε : 0 < ε) hover β β' hβ hβ' A A' hA hA' J hJ hreg hreg'
  have h := hA.agreesOver_startPart hδ hM hq hA' hβ hβ' hε
  have h' := hA'.agreesOver_startPart hδ hM hq hA hβ' hβ hε
  rw [startPart_eq hδ hM hq hβ'.length_eq hβ.length_eq] at h'
  have hp := A'.coordinates.ne
  filter_upwards [hover β hβ.length_eq hβ A hA J hJ fun l => (hreg l).cylindrical,
    hover β' hβ'.length_eq hβ' A' hA' J hJ fun l => (hreg l).cylindrical] with l h1 h2 C C'
  refine ⟨LinkCaps.carry h hp C C', fun hD hD' => ⟨fun y =>
    if hy : y.1.IsOver (startPart M q δ b c ε β) then ⟨y.1.carry h hy,
      (y.1.isPure_carry h hp hy).2 y.2.1, (y.1.degree_carry h hp hy).trans y.2.2⟩
    else hA'.names.short (hA.names.short.symm y), fun s p hs => ?_, fun s i j hs => ?_⟩⟩
  · obtain ⟨hc, e⟩ := hA.carry_name hδ hM hq hA' hβ hβ' h hs p
    exact (dif_pos hc).trans (Subtype.ext e)
  obtain ⟨hv, ev⟩ := hA.carry_toNarrow hδ hM hq hA' hβ hβ' h hs i
  obtain ⟨hu, eu⟩ := hA.carry_fromNarrow hδ hM hq hA' hβ hβ' h hs j
  have hx := (hD.count_product ⟨_, (hA.names.toNarrow (s, i)).2.1⟩
    ⟨_, (hA.names.fromNarrow (s, j)).2.1⟩).exists.choose_spec
  have hx' := hD'.count_product ⟨_, (hA'.names.toNarrow (s, i)).2.1⟩
    ⟨_, (hA'.names.fromNarrow (s, j)).2.1⟩
  refine IsSignedCount.toDegreeZero_carry (N' := A'.coordinates.normal) (coord' := A'.coord) h h' hp
    (LinkCaps.carry_apply h hp C C') hv hu ?_ (fun D hD => h1 s i j hs D hD) (fun D hvu => ?_)
    (fun D hDU hvu k γ hγ => ?_) (fun y hy => ?_) hx fun y hy => ?_
  · rw [hA.isAxisNaming.degree, hA.isAxisNaming.degree]
    rfl
  · rw [ev, eu] at hvu
    rw [startPart_eq hδ hM hq hβ.length_eq hβ'.length_eq]
    exact h2 s i j hs D hvu
  · obtain ⟨_, _, _, _, _, -, -, h3, -⟩ := hx'.exists
    have hE := (isProductDisc_carry h hp hv hu D hDU).2 hvu
    rw [ev, eu] at hE
    obtain ⟨_, -, -, m, hm, γ', _, ⟨_, -, h4⟩, -⟩ := h3 _ hE
    have h5 : (D.carry h hDU).HasArcClass A'.coordinates.normal A'.coord k.castSucc
        (γ' ⟨k, k.2.trans_eq hm.symm⟩) := by
      have h5 := h4 ⟨k, k.2.trans_eq hm.symm⟩
      simp only [zero_add] at h5
      exact h5
    rwa [hA.eq_of_hasArcClass hε hA' hε h hDU (hvu.endAt_mem k).1 (hvu.endAt_mem k).2
      (η := Real.pi / (8 * (M * q : ℕ))) (by positivity) (fun t ht p T hp' e => ?_) hγ h5] at h5
    exact le_abs_sub_of_mem_startPart hA.isSliced.toIsConfLoop hε hm₀ (by omega) hp'
      (e ▸ hDU.boundary t (D.ne_puncture_of_mem_arc ht))
  · exact congrArg Subtype.val (dif_pos hy)
  · rw [ev, eu] at hy
    exact hx'.unique hy hx'.exists.choose_spec

end AxisKnot

end Thin

end KnotContact

end
