/-
The algebras of the conormal tori of thin knots are those of their braid words.
-/
import Canon.Lemmas.Braid.ClosedBraid.WellDefined
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.RegularDifferential
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.Invariant
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Approximations
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.ExistsFamily
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.FamilyCounts
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.FamilyDifferentials
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.FamilyLocal
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.FamilySigns
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.ListedWords
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.OddTurns
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.OtherLongChords
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.StripSigns
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.TriangularFamily
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.UnknotWord
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.WordAlgebra
import Canon.Lemmas.FurtherProofs.KnotContact.Top.CoefficientUnits

/-!
# Conormal tori along braid words

A braid word on an even number of strands closes to a thin knot.  The thin knots of all words with a
given number of letters have one structure, and the integers of their differentials are those of Ng
after a change of signs, because the algebra of the unknot has no generators of degree zero.

## Main results

* `KnotContact.Thin.exists_isFramedDifferential_differentialGen`
-/

open Filter Set Topology

noncomputable section

namespace KnotContact.Thin

open NgDGA Braid

/-- The closures of a braid that are knots are isotopic. -/
theorem isotopicB_of_isClosure {n : ℕ} {β : BraidGroup n} {K K' : SpaceKnot}
    (h : IsClosure β K) (h' : IsClosure β K') : K.IsotopicB K' :=
  Knot.Link.equivalent_iff_isotopic.1 (h.equivalent h')

/-- An unknot whose algebra has no generators of degree zero. -/
theorem exists_unknot : ∃ (K : SpaceKnot) (J : Phase → Phase →L[ℝ] Phase)
    (d : ReebChord K → FreeAlgebra Coefficient (ReebChord K)),
    K.IsotopicB Knot.unknot ∧ IsFramedDifferential K J d ∧ ∀ c : ReebChord K, c.degree ≠ 0 := by
  have h0 : Blocks.IsClosed 1 ([none] : Blocks 1) :=
    ⟨rfl, rfl, rfl, fun i j => Subsingleton.elim i j ▸ .rfl⟩
  obtain ⟨δ, hδ, hg⟩ := Blocks.exists_isGeneralAt 1
  obtain ⟨b, hb⟩ := KnotFamily.exists_isThin one_pos one_pos ⟨_, h0⟩ hδ hg
  obtain ⟨q, hq⟩ := (hb b le_rfl).exists
  obtain ⟨ε, T, hT, h⟩ := hq.exists
  obtain ⟨hcl, hnd, hl, hK⟩ := h _ h0
  obtain ⟨J, -, hJ⟩ := isAdmissible_modelStructure.exists_isRegularStructure (ι := Unit) (R := 3)
    (fun _ => hnd) (fun _ => hl) fun _ => ⟨fun s => (hK s).trans (by norm_num),
      (hT.norm_base_le _ h0).trans_lt (by norm_num)⟩
  obtain ⟨d, hd⟩ := (hJ 0 ()).1.exists_isFramedDifferential
  refine ⟨_, _, d, isotopicB_of_isClosure hcl ClosedBraid.isClosure_one_unknot, hd, fun c => ?_⟩
  obtain ⟨x, rfl⟩ := (hT.isNaming _ h0).bijective.surjective c
  rw [(hT.isNaming _ h0).degree]
  rcases x with ⟨s, p⟩ | ⟨s, p⟩ | ⟨s, i, j⟩ | ⟨s, i, j⟩
  · exact absurd (Subsingleton.elim _ _) p.2
  · exact absurd (Subsingleton.elim _ _) p.2
  all_goals simp [SlicedChord.degree]

/-- **One of the words closes up to an unknot**, so the parts of its differential make up an algebra
that is stable tame isomorphic to one without generators of degree zero. -/
theorem KnotFamily.exists_unknotted {n M : ℕ} (hn : 0 < n) (hM : n < M) {δ : ℝ}
    (hδ : δ ∈ Icc (1 / 2) (3 / 2)) (b : ℝ) : ∃ β : Blocks n, β.IsClosed M ∧
      ∃ (Z : Type) (deg : Z → ℕ) (d₀ : Z → FreeAlgebra Coefficient Z),
      Windows.IsSemifree deg d₀ ∧ (∀ z, deg z ≠ 0) ∧ ∀ᶠ q : ℕ in atTop, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ T : KnotFamily n M q, T.IsThin δ b ε →
      ∀ {cap : ∀ β, ReebChord (T.knot β) → EndOperator} {J : Phase → Phase →L[ℝ] Phase}
        {flat : Blocks n → SlicedChord n (M * q) → FreeAlgebra Coefficient (SlicedChord n (M * q))}
        {half : Blocks n → ℤˣ → SlicedChord n (M * q) →
          FreeAlgebra Coefficient (SlicedChord n (M * q))}, T.IsDifferential cap J flat half →
      (∀ (D : ConeDisc (T.knot β) J) (x : SlicedChord n (M * q))
        (y : Fin D.arity → SlicedChord n (M * q)), D.positive = T.name β x →
        (∀ i, D.negative i = T.name β (y i)) → D.IsRigid → T.IsListed β D x y) →
      IsStableTameIsomorphic SlicedChord.degree (fun x => flat β x + half β 1 x + half β (-1) x)
        deg d₀ := by
  obtain ⟨β, hβ, hw⟩ : ∃ β : Blocks n, β.IsClosed M ∧ β.reduceOption = unknotWord n :=
    ⟨Blocks.ofWord 1 M (unknotWord n), ⟨Blocks.length_ofWord (by simp; omega),
      Blocks.getD_ofWord (.inl one_pos), Blocks.getD_ofWord (by simp; omega), by
        rw [Blocks.slot_ofWord (by simp; omega)]
        exact sameCycle_unknotWord n⟩, Blocks.reduceOption_ofWord⟩
  obtain rfl : β.length = M := hβ.length_eq
  obtain ⟨K, J', d', hK, hd', hdeg⟩ := exists_unknot
  refine ⟨β, hβ, _, _, d', hd'.isSemifree, hdeg, ?_⟩
  filter_upwards [(tendsto_id.const_mul_atTop' (by omega : 0 < β.length)).eventually
    (confHomotopic_ripple (β.isConfLoop hδ) b (b ^ 2))] with q h1
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) T hT cap J flat half h hlist
  have h2 := β.isClosure_of_isKnot hδ hβ.sameCycle h1 hε ⟨_, hT.knot_eq β hβ⟩
  rw [hw] at h2
  obtain ⟨d, hd, hiso⟩ := h.exists_isFramedDifferential hT hβ hlist
  exact isStableTameIsomorphic_trans (isStableTameIsomorphic_symm hiso)
    (isStableTameIsomorphic_of_relations
      ((isotopicB_of_isClosure h2 (isClosure_unknotWord hn)).trans hK.symm) hd hd')

/-- **The differentials of a family of thin knots** for a structure near the model, if its shortest
words have the expected integers. -/
private theorem eventually_exists_isThinFamily {n M : ℕ}
    (hM : 0 < M) {δ : ℝ} (hδ : δ ∈ Icc (1 / 2) (3 / 2)) (b : ℝ) :
    ∀ᶠ q : ℕ in atTop, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ T : KnotFamily n M q, T.IsThin δ b ε →
      (∀ β : Blocks n, β.IsClosed M → ∀ s, ‖T.knot β 0 s‖ < 2) → T.HasLocalStrips →
      ∃ (J : Phase → Phase →L[ℝ] Phase)
        (flat : Blocks n → SlicedChord n (M * q) → FreeAlgebra Coefficient (SlicedChord n (M * q)))
        (half : Blocks n → ℤˣ → SlicedChord n (M * q) →
          FreeAlgebra Coefficient (SlicedChord n (M * q)))
        (s : Option (OffDiag (Fin n)) → Bool → ℤˣ), IsThinFamily flat half s ∧
          ∀ β : Blocks n, β.IsClosed M → ∃ d, IsFramedDifferential (T.knot β) J d ∧
            IsStableTameIsomorphic ReebChord.degree d SlicedChord.degree fun x =>
              flat β x + half β 1 x + half β (-1) x := by
  filter_upwards [KnotFamily.eventually_hasFamilyWords n hM hδ b, eventually_ge_atTop 24]
    with q h1 hq
  filter_upwards [h1, KnotFamily.eventually_isFamilyLocal (n := n) hM hδ b hq]
    with ε h1 h2 T hT h hs
  obtain ⟨cap, J, flat, half, hcap, hJ, hs⟩ := hs
  have h3 := h1 T hT (fun β hβ s => (h β hβ s).le.trans (by norm_num)) hJ
  obtain ⟨j, ⟨S, s, hS, hs⟩, ⟨hl, hw⟩, h4⟩ := (hs.and_eventually (h3.and (h2 T hT hJ
    (fun j => (hJ.isDifferential j).isCapping hcap hT)
      (h3.mono fun j hj β hβ D x y hx hy _ => hj.1 β hβ D x y hx hy)))).exists
  have h5 := hJ.isDifferential j
  have h6 {β : Blocks n} (hβ : β.IsClosed M) (D : ConeDisc (T.knot β) (J j))
      (x : SlicedChord n (M * q)) (y : Fin D.arity → SlicedChord n (M * q))
      (hx : D.positive = T.name β x) (hy : ∀ i, D.negative i = T.name β (y i)) (_ : D.IsRigid) :=
    hl β hβ D x y hx hy
  have h7 (β : Blocks n) (hβ : β.IsClosed M) := h5.isSemifree hT hβ (h6 hβ)
  have : NeZero (M * q) := ⟨(Nat.mul_pos hM (by omega)).ne'⟩
  refine ⟨J j, _, _, s, isThinFamily_changeSigns hw h4 h7 hS hs, fun β hβ => ?_⟩
  obtain ⟨d, hd, h8⟩ := h5.exists_isFramedDifferential hT hβ (h6 hβ)
  exact ⟨d, hd, isStableTameIsomorphic_trans h8
    (isStableTameIsomorphic_changeSigns (h7 β hβ) (S β))⟩

/-- **The algebras of thin knots are those of braid words.**  If the shortest words of all families
of thin knots have the expected integers, then a braid word on an even number of strands closes to a
knot with the algebra of the word, read backwards. -/
theorem exists_isFramedDifferential_differentialGen
    (hstrip : ∀ (n M : ℕ), 2 ≤ n → n < M → ∀ δ ∈ Icc (1 / 2 : ℝ) (3 / 2), ∃ b₀ : ℝ, ∀ b ≥ b₀,
      ∀ᶠ q : ℕ in atTop, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ T : KnotFamily n M q, T.IsThin δ b ε →
      (∀ β : Blocks n, β.IsClosed M → HasMorseLinkChords (T.knot β) (T.base β) ∧
        HasSimpleLines (unitConormal (T.knot β) ∪ unitFibre (T.base β)) ∧
        ∀ s, ‖T.knot β 0 s‖ < 2) → T.HasLocalStrips)
    {n : ℕ} (hn : Even n) (hn4 : 4 ≤ n) {w : List (Fin (n - 1) × Bool)} (hw : IsKnotWord n w) :
    ∃ (K : SpaceKnot) (J : Phase → Phase →L[ℝ] Phase)
      (d : ReebChord K → FreeAlgebra Coefficient (ReebChord K)),
      IsClosure (BraidGroup.mk n (FreeGroup.mk w)) K ∧ IsFramedDifferential K J d ∧
      IsStableTameIsomorphic ReebChord.degree d Generator.degree
        (differentialGen n (-coefficientUnit 0) (-coefficientUnit 1) (coefficientUnit 2) 1
          w.reverse) := by
  obtain ⟨K₀, hK₀, htri⟩ := exists_isTriangular hn4
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * (w.length + 2 * n + K₀) := ⟨_, rfl⟩
  -- the words in blocks
  have hclosed {v : List (Fin (n - 1) × Bool)} (hv : v.length + n + 2 * K₀ ≤ M)
      (hv' : ∀ i j, (strandPerm v).SameCycle i j) : (Blocks.ofWord (K₀ + n) M v).IsClosed M :=
    ⟨Blocks.length_ofWord (by omega), Blocks.getD_ofWord (by omega), Blocks.getD_ofWord (by omega),
      by rwa [Blocks.slot_ofWord (by omega)]⟩
  have hwc := hclosed (v := w) (by omega) fun i j => by
    rw [strandPerm_eq_toPerm_inv, Equiv.Perm.sameCycle_inv]
    exact hw.2 i j
  have huc := hclosed (v := unknotWord n) (by simp; omega) (sameCycle_unknotWord n)
  -- a family of thin knots
  obtain ⟨δ, hδ, hg⟩ := Blocks.exists_isGeneralAt n
  obtain ⟨b₀, hb₀⟩ := KnotFamily.exists_isThin (M := M) (by omega) (by omega) ⟨_, hwc⟩ hδ hg
  obtain ⟨b₁, hb₁⟩ := hstrip n M (by omega) (by omega) δ hδ
  obtain ⟨q, ⟨hq, hq'⟩, hq'', hq3⟩ := (((hb₀ _ (le_max_left b₀ b₁)).and
    (hb₁ _ (le_max_right b₀ b₁))).and ((eventually_exists_isThinFamily (n := n) (M := M)
      (by omega) hδ (max b₀ b₁)).and (eventually_ge_atTop 3))).exists
  obtain ⟨ε, ⟨T, hT, hcl⟩, hε, hε'⟩ := (hq.and (hq'.and hq'')).exists
  obtain ⟨J, flat, half, s, hthin, h4⟩ := hε' T hT (fun β hβ => (hcl β hβ).2.2.2)
    (hε T hT fun β hβ => (hcl β hβ).2)
  choose d hd hp using h4
  have hm0 : M * q ≠ 0 := (Nat.mul_pos (by omega) (by omega)).ne'
  have : NeZero (M * q) := ⟨hm0⟩
  obtain ⟨S, hS⟩ := hthin.exists_changeSigns ((hM ▸ even_two_mul _ : Even M).mul_right q) hm0
  have hpS {β : Blocks n} (hβ : β.IsClosed M) : IsStableTameIsomorphic ReebChord.degree (d β hβ)
      SlicedChord.degree fun x => changeSigns S (flat β) x + changeSigns S (half β 1) x +
        changeSigns S (half β (-1)) x :=
    isStableTameIsomorphic_trans (hp β hβ)
      (isStableTameIsomorphic_changeSigns (hthin.isSemifree β hβ) S)
  -- the integers of the family
  obtain ⟨D, N, hD, hDβ⟩ := hS.exists_isThin (by omega) (by omega) hq3
  replace hDβ (β : Blocks n) (hβ : β.IsClosed M) := hβ.prod_coefficientUnit (by omega) ▸ hDβ β hβ
  obtain ⟨K₁, J₁, d₁, hK₁, hd₁, hdeg₁⟩ := exists_unknot
  have hun := isStableTameIsomorphic_trans (isStableTameIsomorphic_symm (hpS huc))
    (isStableTameIsomorphic_of_relations ((isotopicB_of_isClosure (hcl _ huc).1 (by
      rw [Blocks.reduceOption_ofWord]
      exact isClosure_unknotWord (by omega))).trans hK₁.symm) (hd _ huc) hd₁)
  have hR (R : Type) [CommRing R] (a b c : Rˣ) : ∃ f : Coefficient →+* R,
      f (coefficientUnit 0) = a ∧ f (coefficientUnit 1) = b ∧ f (coefficientUnit 2) = c := by
    obtain ⟨f, hf⟩ := exists_ringHom_coefficientUnit ![a, b, c]
    exact ⟨f, hf 0, hf 1, hf 2⟩
  have hN : Odd N := by
    obtain ⟨X, Y, ξ, η, h5⟩ := hDβ _ huc
    refine h5.odd hD (by omega) (by rw [huc.length_eq]) (Nat.pos_of_ne_zero hm0)
      (by rw [huc.length_eq]; exact huc.sameCycle) (fun R _ a => ?_) hd₁.isSemifree hdeg₁ hun
    rw [Blocks.reduceOption_ofWord]
    obtain ⟨f, hf0, hf1, hf2⟩ := hR R (a ^ Multiplicative.toAdd (BraidGroup.exponentSum n
      (BraidGroup.mk n (FreeGroup.mk (unknotWord n)))))⁻¹ a 1
    refine ⟨f, hf2, hf1, ?_⟩
    replace hf0 : Units.map (f : Coefficient →* R) (coefficientUnit 0) = _ := Units.ext hf0
    replace hf1 : Units.map (f : Coefficient →* R) (coefficientUnit 1) = _ := Units.ext hf1
    replace hf2 : Units.map (f : Coefficient →* R) (coefficientUnit 2) = _ := Units.ext hf2
    refine congrArg Units.val (?_ : Units.map (f : Coefficient →* R) _ = 1)
    simp [longitudeUnit, hf0, hf1, hf2]
  obtain ⟨D', d', hD', hd'⟩ := htri hD (by rintro rfl; simp at hN) (by omega)
    (fun a b c => hR ℤ a b c) hDβ
  obtain ⟨f, -⟩ := hR ℤ 1 1 1
  have : CharZero Coefficient := f.charZero
  have hd'' {v : List (Fin (n - 1) × Bool)} (hv : v.length + 2 * n + 2 * K₀ ≤ M)
      (hvc : (Blocks.ofWord (K₀ + n) M v).IsClosed M) :=
    (hd' _ hvc.length_eq (fun k hk => Blocks.getD_ofWord (by omega)) hvc.sameCycle).2
      |>.stableEquiv.isStableTameIsomorphic
  refine ⟨_, J, d _ hwc, ?_, hd _ hwc, isStableTameIsomorphic_trans (hpS hwc)
    (isStableTameIsomorphic_trans (hd'' (by omega) hwc)
      (isStableTameIsomorphic_differentialGen f hR hn (by omega) (by omega) hK₀ (by omega) hD'
        (fun β h1 h2 h3 => (hd' β h1 h2 h3).1) hd₁.isSemifree hdeg₁
        (isStableTameIsomorphic_trans (isStableTameIsomorphic_symm (hd'' (by simp; omega) huc)) hun)
        (by omega) hw))⟩
  have h5 := (hcl _ hwc).1
  rwa [Blocks.reduceOption_ofWord] at h5

end KnotContact.Thin

end
