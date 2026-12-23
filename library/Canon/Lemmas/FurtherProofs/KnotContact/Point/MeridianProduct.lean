/-
A product of two mixed chords that is the sum of two classes of the torus.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.SameSigns
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.SameWords
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Density
import Canon.Lemmas.FurtherProofs.KnotContact.Point.HalfTurnCensus
import Canon.Lemmas.FurtherProofs.KnotContact.Point.ProductLimits
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.CoherentExists
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.Census

/-!
# A product that is the sum of two classes

For a point near a straight piece of a knot and a structure near the standard one, the discs with
two positive ends at the shortest chords to the knot and back are two, near the two half turns.
Their classes differ by a meridian.  So the product of these chords is not divisible by a prime.

## Main results

* `KnotContact.exists_isSignedCount_meridian`: a product of the form `± γ ± γ m`.
-/

open Filter Set Topology
open scoped RealInnerProductSpace

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase} {a b : LinkChord K p}

open Compactness
open StructureModels (standard)

namespace LinkDisc

/-- If pure chords are longer than `a` and `b` together, the discs that the product of `a` and `b`
counts have no other ends. -/
theorem hasTwoTops_of_isProductDisc (hnd : HasMorseLinkChords K p) (hJ : IsAdmissible J)
    (hpure : ∀ d : LinkChord K p, d.IsPure → a.length + b.length < d.length) {D : LinkDisc K p J}
    (hD : IsProductDisc a b D) : D.HasTwoTops a b := by
  obtain ⟨⟨-, h0, h1, -, h2⟩, htop, hlast, hneg, -⟩ := hD
  obtain ⟨R, hR⟩ := hnd.exists_isDisc_iff hJ
  obtain ⟨hS, hR⟩ := hR R le_rfl
  have h3 := ((hR _ _ _ _ _ D.puncture_strictMono).1 D.isDisc).sum_action_le hS
    ⟨eqOn_refl _ _, eqOn_refl _ _⟩
  let l : Fin D.arity := ⟨D.arity - 1, by omega⟩
  have hl : D.chord l = b := hlast l (Nat.sub_add_cancel h0)
  have h4 : D.arity = 1 := by
    by_contra h4
    let i₀ : Fin D.arity := ⟨0, h0⟩
    have hi : i₀ ≠ l := fun h => by
      have := congrArg Fin.val h
      simp only [i₀, l] at this
      omega
    have h5 (i : Fin D.arity) (hi : i ≠ l) : D.isPositive i = false :=
      h2 i (by have := Fin.val_ne_of_ne hi; simp only [l] at this; omega)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)] at h3
    have h6 := Finset.single_le_sum (f := fun i => (chordCylinders (conormalCone K ∪
      fibreCone p)).action (.ofLinkChord (D.chord i), D.isPositive i)) (fun i hi => by
        rw [h5 i (Finset.ne_of_mem_erase hi)]
        exact (D.chord i).length_pos.le) (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i₀⟩)
    have h7 := hpure (D.chord i₀) (hneg i₀ (by simp only [i₀]; omega))
    simp only [h5 i₀ hi] at h6
    rw [hl, show D.isPositive l = true from h1, htop] at h3
    change (D.chord i₀).length ≤ _ at h6
    change -b.length + _ ≤ a.length at h3
    linarith
  have hi (i : Fin D.arity) : i = l := Fin.ext (by simp only [l]; omega)
  exact ⟨htop, h4, fun i => hi i ▸ ⟨hl, h1⟩⟩

/-- The product counts the discs with two positive ends. -/
theorem HasTwoTops.isProductDisc {D : LinkDisc K p J} (hD : D.HasTwoTops a b) (ha : a.IsToKnot)
    (hb : b.IsFromKnot) (hdim : D.dimension = 1) : IsProductDisc a b D := by
  have h0 := hD.2.1
  exact ⟨⟨hD.1 ▸ ha, by omega, (hD.2.2 _).2, (hD.2.2 _).1 ▸ hb, fun i hi => by omega⟩, hD.1,
    fun i _ => (hD.2.2 i).1, fun i hi => by omega, hdim⟩

/-- The word of a disc with two positive ends. -/
theorem HasTwoTops.hasKnotWord {D : LinkDisc K p J} (hD : D.HasTwoTops a b) (hp : ∀ s, K 0 s ≠ p)
    (hb : b.IsFromKnot) {S : LinkCoordinates K p} {coord : LinkChord K p → Bool → ℝ × ℝ}
    {F : LinkChord K p → S.FramedChord} (hc : IsEndCoordinates K S.normal p coord)
    (hF : S.IsChordFraming coord F) {A : Fin (D.arity + 1) → Fin 3 → ℤ}
    (hA : S.HasClasses D.toFun D.puncture (D.framedEnd F) (F D.top) A) :
    D.HasKnotWord S.normal coord 0 (m := 0) (fun _ => .ofAdd (A 0 0, A 0 1)) Fin.elim0 := by
  refine ⟨Nat.zero_le _, fun i => i.elim0, Fin.forall_fin_one.2 ?_⟩
  refine D.hasArcClass_of_hasClasses hc hF hA 0 fun t ht h => ?_
  have i : Fin D.arity := ⟨0, hD.2.1 ▸ one_pos⟩
  obtain ⟨-, s, hs, -⟩ := (hD.boundary_mem hp hb i t).2 ((ht i).2 (Nat.zero_le _))
  exact hp s (hs.trans h)

end LinkDisc

/-- **A product that is the sum of two classes**, up to signs, which differ by a meridian: every
knot is isotopic to one with such data. -/
theorem exists_isSignedCount_meridian (K : SpaceKnot) : ∃ (K' : SpaceKnot) (D : LinkChoices K')
    (a : ToKnotChord K' D.point 0) (b : FromKnotChord K' D.point 1) (x y : ℤˣ)
    (γ : Multiplicative (ℤ × ℤ)), K'.IsotopicB K ∧
      IsSignedCount D.cap (insertedCocap D.cap D.cocap) (IsProductDisc (J := D.acs) a.1 b.1)
        (HasProductWord D.normal D.coord) wordElement
          ((x : ℤ) • wordElement (Monoid.Coprod.inl γ) +
            (y : ℤ) • wordElement (Monoid.Coprod.inl (γ * .ofAdd (0, 1)))) := by
  obtain ⟨K', p, a, b, D, hi, hnd, hl, ⟨ha, ha0⟩, ⟨hb, hb1⟩, hmin, hpure, hD, hall, hword⟩ :=
    exists_halfTurns K
  -- coordinates of the torus
  obtain ⟨N, hN⟩ := exists_isSeifertNormal K'
  obtain ⟨coord, hcoord⟩ := exists_isEndCoordinates hN p
  obtain ⟨Q, hQ⟩ := hN.exists_isTorusFrame
  let S : LinkCoordinates K' p := ⟨N, hN, Q, hQ, hnd.notMem⟩
  obtain ⟨F, hF⟩ := S.exists_isChordFraming hcoord
  obtain ⟨γ, hγ, hDγ⟩ := hword N coord hN hcoord
  -- regular structures near the standard one
  have hstd : IsAdmissible standard :=
    ⟨StructureModels.isCylindrical_standard, 0, fun x _ _ v => StructureModels.standard_apply x v⟩
  obtain ⟨R, hR⟩ := (((K'.periodic 0).compact_of_continuous (by positivity)
    (K'.contDiff 0).continuous).isBounded).exists_norm_le
  obtain ⟨J, hJ, hreg⟩ := hstd.exists_isRegularStructure (ι := Unit) (K := fun _ => K')
    (p := fun _ => p) (fun _ => hnd) (fun _ => hl) (R := max R ‖p‖ + 1) (fun _ =>
      ⟨fun s => (hR _ (mem_range_self s)).trans_lt (by linarith [le_max_left R ‖p‖]),
        by linarith [le_max_right R ‖p‖]⟩)
  have hadm (n : ℕ) : IsAdmissible (J n) := (hreg n ()).1.admissible
  have hdim {J : Phase → Phase →L[ℝ] Phase} {D : LinkDisc K' p J} (hD : D.HasTwoTops a b) :
      D.dimension = 1 := by
    rw [hD.dimension_eq, ha0, hb1]
    rfl
  have hinj (i j) (hij : (D i).IsSame (D j)) : i = j := by
    have h1 := congrFun ((hij.hasKnotWord (hDγ i)).eq (hDγ j)).1 0
    by_contra hne
    have h2 : γ 0 = γ 1 := by
      fin_cases i <;> fin_cases j
      exacts [absurd rfl hne, h1, h1.symm, absurd rfl hne]
    rw [h2, or_self, left_eq_mul] at hγ
    simp [← ofAdd_zero] at hγ
  obtain ⟨n₀, E, hE, hE'⟩ := LinkDisc.exists_census hnd hadm hstd hJ (fun i => (hD i).2)
    (a := a) (k := 1) (c := fun _ => b) (s := fun _ => true) (fun i => hdim (hD i).1)
    (fun i => ⟨(hD i).1.1, (hD i).1.2.1, (hD i).1.2.2⟩)
    (.inr fun i => ((hD i).1.isProductDisc ha hb (hdim (hD i).1)).1) hinj
    fun φ hφ E hE => by
      obtain ⟨D', ψ, hD', hψ, h⟩ := LinkDisc.exists_tendsto_of_hasTwoTops hnd (fun n => hadm (φ n))
        hstd (hJ.comp hφ.tendsto_atTop) hb hmin hpure (E := E)
          fun n => ⟨(hE n).1, (hE n).2.choose, (hE n).2.choose_spec⟩
      obtain ⟨i, hi⟩ := hall D' hD'
      obtain ⟨E', hE', hlim⟩ := h _ hi
      exact ⟨i, ψ, E', hψ, hE', hlim⟩
  have htops {J : Phase → Phase →L[ℝ] Phase} {D : LinkDisc K' p J} : D.HasTwoTops a b ↔
      D.HasEnds a (fun _ : Fin 1 => b) fun _ => true :=
    ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩
  have hE'' (n i) : (E n i).HasTwoTops a b := htops.2 ((hE' n).1 i)
  -- their words
  have hword' (i) : ∀ᶠ n in atTop,
      (E n i).HasKnotWord N coord 0 (m := 0) (fun _ => γ i) Fin.elim0 := by
    obtain ⟨A, hA⟩ := ((D i).isFramedDisc hF).exists_hasClasses (D i).puncture_strictMono
    have h1 := congrFun (((hD i).1.hasKnotWord hnd.notMem hb hcoord hF hA).eq (hDγ i)).1 0
    filter_upwards [LinkDisc.eventually_hasClasses hnd (fun n => hadm (n + n₀)) hstd
      (hJ.comp (tendsto_add_atTop_nat n₀)) (fun c => ⟨(hF c).1, (hF c).2.1⟩) hA
        (E := fun n => E n i) (fun n => ⟨(hE'' n i).1.trans (hD i).1.1.symm,
          (hE'' n i).2.1.trans (hD i).1.2.1.symm, fun j =>
            ⟨((hE'' n i).2.2 j).1.trans ((hD i).1.2.2 _).1.symm,
              ((hE'' n i).2.2 j).2.trans ((hD i).1.2.2 _).2.symm⟩⟩) (hE i)] with n ⟨h2, h3⟩
    have h4 := (hE'' n i).hasKnotWord hnd.notMem hb hcoord hF h3
    rw [← h1]
    exact h4
  obtain ⟨n, hn⟩ := (eventually_all.2 hword').exists
  obtain ⟨-, hinj', hall'⟩ := hE' n
  -- the data
  choose cap cocap hcap using fun c : LinkChord K' p =>
    c.exists_areCoherent (hadm (n + n₀)).1 hnd
  let D' : LinkChoices K' := ⟨p, J (n + n₀), (hreg _ ()).2.1, N, coord, hcoord, cap,
    fun c => (hcap c).1, fun c => cocap c.1, fun c => (hcap c.1).2⟩
  have hprod (i) := (hE'' n i).isProductDisc ha hb (hdim (hE'' n i))
  choose σ hσ using fun i => D'.exists_hasSign_iff (E n i) (.inr (hprod i).1) (hprod i).2.2.2.2
  have key : IsSignedCount D'.cap (insertedCocap D'.cap D'.cocap) (IsProductDisc (J := D'.acs) a b)
      (HasProductWord D'.normal D'.coord) wordElement
        (∑ i, (σ i : ℤ) • wordElement (Monoid.Coprod.inl (γ i))) := by
    have hw {E : LinkDisc K' p (J (n + n₀))} (hE : E.HasTwoTops a b) {γ : Multiplicative (ℤ × ℤ)}
        (h : E.HasKnotWord N coord 0 (m := 0) (fun _ => γ) Fin.elim0) :
        HasProductWord N coord E (.inl γ) :=
      ⟨0, hE.2.1.symm, _, _, h, by simp [alternatingWord]⟩
    refine ⟨2, E n, σ, fun i => .inl (γ i), fun i => ⟨hprod i, ?_, hw (hE'' n i) (hn i)⟩, hinj',
      fun E' hE' => ?_, rfl⟩
    · exact (hσ i _ ⟨1, one_pos, 0, 1, one_pos, rfl, rfl, fun i => ⟨rfl, rfl, by simp⟩,
        fun z _ => by simp⟩ _).2 rfl
    · have h1 := LinkDisc.hasTwoTops_of_isProductDisc hnd (hadm _) hpure hE'
      obtain ⟨i, h2⟩ := hall' E' (htops.1 h1)
      exact ⟨i, h2, (hσ i _ h2 _).2 rfl, hw h1 (h2.hasKnotWord (hn i))⟩
  rw [Fin.sum_univ_two] at key
  rcases hγ with hγ | hγ
  · rw [hγ] at key
    exact ⟨K', D', ⟨a, ha, ha0⟩, ⟨b, hb, hb1⟩, σ 0, σ 1, γ 0, hi, key⟩
  · rw [hγ, add_comm] at key
    exact ⟨K', D', ⟨a, ha, ha0⟩, ⟨b, hb, hb1⟩, σ 1, σ 0, γ 1, hi, key⟩

end KnotContact

end
