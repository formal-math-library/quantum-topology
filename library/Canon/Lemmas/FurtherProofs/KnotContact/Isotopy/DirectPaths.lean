/-
Coefficients of direct words along families of knots.
-/
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.RegularDifferential
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Density
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.GenericIsotopy
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.DirectCounts
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.Invariance

/-!
# Direct words along families of knots

In a smooth family of knots with nondegenerate chords, let the buildings of discs for one structure
lead directly from a chord to a word at all times.  Then for structures near this one the
coefficient of the word is the same at both ends of the family, up to a unit.

## Main results

* `KnotContact.HasMorseChords.exists_isFramedDifferential`: differentials near given data.
* `KnotContact.eventually_associated_wordCoeff_of_family`
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- Near a knot with nondegenerate chords there are generic ones. -/
private theorem exists_generic {K₀ : SpaceKnot} (h : HasMorseChords K₀) {R : ℝ}
    (hR : ∀ s, ‖K₀ 0 s‖ < R) : ∃ (K : ℕ → SpaceKnot) (p : ℕ → Space), KnotTendsto K K₀ ∧
      ∀ n, HasMorseLinkChords (K n) (p n) ∧
        HasSimpleLines (unitConormal (K n) ∪ unitFibre (p n)) ∧ (∀ s, ‖K n 0 s‖ < R) ∧
          ‖p n‖ < R := by
  obtain ⟨p, hp, hpR⟩ := (MeasureTheory.Measure.dense_of_ae ((ae_forall_ne
    (K₀.contDiff 0)).and (ae_footHessian_ne_zero K₀))).exists_mem_open isOpen_ball
      ⟨0, mem_ball_self ((norm_nonneg _).trans_lt (hR 0))⟩
  have hp0 : HasMorseLinkChords K₀ p := ⟨hp.1, h, hp.2⟩
  obtain ⟨F, P, hF, hP, rfl, -, rfl, -, -, -, hline, hbad⟩ :=
    exists_generic_isotopy (Knot.Link.IsotopicB.refl K₀) hp0 hp0
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ s ∈ Icc 0 (2 * Real.pi), ‖F t 0 s‖ < R :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun s _ =>
      (hF.continuous.norm.tendsto (0, s)).eventually_lt_const (hR s)
  have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), ‖P t‖ < R :=
    (hP.continuous.norm.tendsto 0).eventually_lt_const (mem_ball_zero_iff.1 hpR)
  have h3 := hbad.isClosed.isOpen_compl.eventually_mem fun h => h.2 hp0
  obtain ⟨u, hu, h4⟩ := exists_seq_forall_of_frequently (((h1.and (h2.and h3)).filter_mono
    nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT one_pos)).frequently
  refine ⟨fun n => F (u n), fun n => P (u n),
    knotTendsto_of_family hF (hu.mono_right nhdsWithin_le_nhds), fun n => ?_⟩
  obtain ⟨⟨h5, h6, h7⟩, h8⟩ := h4 n
  refine ⟨by_contra fun h => h7 ⟨Ioo_subset_Icc_self h8, h⟩, (hline _ h8).2, fun s => ?_, h6⟩
  obtain ⟨s', hs', hs⟩ := ((F (u n)).periodic 0).exists_mem_Ico₀ Real.two_pi_pos s
  exact hs ▸ h5 s' (Ico_subset_Icc_self hs')

/-- Fields that come close to a given one converge to it. -/
private theorem structureTendsto_of_isStructureClose {R : ℝ} {J : ℕ → Phase → Phase →L[ℝ] Phase}
    {J₀ : Phase → Phase →L[ℝ] Phase} (hJ : ∀ n, IsStructureClose R n J₀ (J n)) :
    StructureTendsto R J J₀ :=
  StructureTendsto.of_isStructureClose (S := fun _ => J₀) ⟨fun _ _ _ _ _ hU =>
    Eventually.of_forall fun _ _ _ => refl_mem_uniformity hU, fun _ _ _ _ => rfl⟩ hJ

/-- **Differentials near given data.** -/
theorem HasMorseChords.exists_isFramedDifferential {K₀ : SpaceKnot}
    (h : HasMorseChords K₀) {J₀ : Phase → Phase →L[ℝ] Phase} (hJ₀ : IsAdmissible J₀) {R : ℝ}
    (hR : ∀ s, ‖K₀ 0 s‖ < R) : ∃ (K : ℕ → SpaceKnot) (J : ℕ → Phase → Phase →L[ℝ] Phase)
      (d : ∀ n, ReebChord (K n) → FreeAlgebra Coefficient (ReebChord (K n))),
      KnotTendsto K K₀ ∧ StructureTendsto R J J₀ ∧
        ∀ n, IsFramedDifferential (K n) (J n) (d n) := by
  obtain ⟨K, p, hK, hp⟩ := exists_generic h hR
  have h1 (n : ℕ) : ∃ J, IsStructureClose R n J₀ J ∧ ∃ d, IsFramedDifferential (K n) J d := by
    obtain ⟨J, hJ, hreg⟩ := hJ₀.exists_isRegularStructure (ι := Unit) (fun _ => (hp n).1)
      (fun _ => (hp n).2.1) fun _ => (hp n).2.2
    obtain ⟨k, hk⟩ := (hJ.eventually_isStructureClose n).exists
    exact ⟨J k, hk, (hreg k ()).1.exists_isFramedDifferential⟩
  choose J hJ d hd using h1
  exact ⟨K, J, d, hK, structureTendsto_of_isStructureClose hJ, hd⟩

/-- The knot `K` is close to `K₀`, with `n` derivatives. -/
private def IsKnotClose (n : ℕ) (K₀ K : SpaceKnot) : Prop :=
  ∀ m ≤ n, ∀ s, dist (iteratedDeriv m (K₀ 0) s) (iteratedDeriv m (K 0) s) < 1 / (n + 1)

/-- Knots close to those of a convergent sequence converge. -/
private theorem KnotTendsto.of_isKnotClose {S K : ℕ → SpaceKnot} {K₀ : SpaceKnot}
    (h : KnotTendsto S K₀) (hK : ∀ n, IsKnotClose n (S n) (K n)) : KnotTendsto K K₀ := fun m => by
  have h1 := h m
  rw [Metric.tendstoUniformly_iff] at h1 ⊢
  intro ε hε
  filter_upwards [h1 _ (half_pos hε), eventually_ge_atTop m,
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (half_pos hε)] with n h2 h3 h4 s
  linarith [dist_triangle (iteratedDeriv m (K₀ 0) s) (iteratedDeriv m (S n 0) s)
    (iteratedDeriv m (K n 0) s), h2 s, hK n m h3 s]

/-- A convergent sequence comes close to its limit. -/
private theorem KnotTendsto.eventually_isKnotClose {K : ℕ → SpaceKnot} {K₀ : SpaceKnot}
    (h : KnotTendsto K K₀) (n : ℕ) : ∀ᶠ k in atTop, IsKnotClose n K₀ (K k) := by
  have h1 : ∀ᶠ k in atTop, ∀ m ∈ Finset.range (n + 1), ∀ s,
      dist (iteratedDeriv m (K₀ 0) s) (iteratedDeriv m (K k 0) s) < 1 / (n + 1) :=
    (Filter.eventually_all_finset _).2 fun m _ =>
      Metric.tendstoUniformly_iff.1 (h m) _ (by positivity)
  filter_upwards [h1] with k hk m hm
  exact hk m (Finset.mem_range.2 (Nat.lt_succ_of_le hm))

/-- **Coefficients of direct words along families of knots.** -/
theorem eventually_associated_wordCoeff_of_family {F : ℝ → SpaceKnot}
    (hF : ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 0 x.2)
    (hnd : ∀ t ∈ Icc (0 : ℝ) 1, HasMorseChords (F t)) {J₀ : Phase → Phase →L[ℝ] Phase}
    (hJ₀ : IsAdmissible J₀) {X : Type*} {N : ∀ t, X → ReebChord (F t)}
    (hN : ∀ x, ContinuousOn (fun t => ((N t x).start, (N t x).length)) (Icc 0 1)) {x : X}
    {w : List X} (hw : w.length ≤ 1) (h : ∀ t ∈ Icc (0 : ℝ) 1, IsDirect J₀ (N t x) (w.map (N t)))
    {R : ℝ} {J J' : ℕ → Phase → Phase →L[ℝ] Phase} (hJ : StructureTendsto R J J₀)
    (hJ' : StructureTendsto R J' J₀)
    {d : ℕ → ReebChord (F 0) → FreeAlgebra Coefficient (ReebChord (F 0))}
    {d' : ℕ → ReebChord (F 1) → FreeAlgebra Coefficient (ReebChord (F 1))}
    (hd : ∀ n, IsFramedDifferential (F 0) (J n) (d n))
    (hd' : ∀ n, IsFramedDifferential (F 1) (J' n) (d' n)) :
    ∀ᶠ n in atTop, Associated (wordCoeff (w.map (N 0)) (d n (N 0 x)))
      (wordCoeff (w.map (N 1)) (d' n (N 1 x))) := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))).exists_bound_of_continuousOn
    hF.continuous.continuousOn
  have hC' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, ‖F t 0 s‖ < max R (C + 1) := fun t ht s => by
    obtain ⟨s', hs', hs⟩ := ((F t).periodic 0).exists_mem_Ico₀ Real.two_pi_pos s
    rw [hs]
    exact (hC (t, s') ⟨ht, Ico_subset_Icc_self hs'⟩).trans_lt
      ((lt_add_one C).trans_le (le_max_right _ _))
  have hfar {J : ℕ → Phase → Phase →L[ℝ] Phase} (hJ : StructureTendsto R J J₀) :
      StructureTendsto (max R (C + 1)) J J₀ :=
    ⟨hJ.tendsto, fun n x hx hR => hJ.far n x hx ((le_max_left _ _).trans hR)⟩
  let D := Σ K : SpaceKnot,
    (ReebChord K → FreeAlgebra Coefficient (ReebChord K)) × (X → ReebChord K)
  let coeff (y : D) : Coefficient := wordCoeff (w.map y.2.2) (y.2.1 (y.2.2 x))
  let A (t : ℝ) (n : ℕ) : Set D := {y | IsKnotClose n (F t) y.1 ∧
    (∃ J, IsStructureClose (max R (C + 1)) n J₀ J ∧ IsFramedDifferential y.1 J y.2.1) ∧
      ∀ x, dist ((y.2.2 x).start, (y.2.2 x).length) ((N t x).start, (N t x).length) < 1 / (n + 1)}
  have hlim {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) {t : ℕ → ℝ} {y : ℕ → D}
      (ht : Tendsto t atTop (𝓝 t₀)) (hy : ∀ n, t n ∈ Icc (0 : ℝ) 1 ∧ y n ∈ A (t n) n) :
      KnotTendsto (fun n => (y n).1) (F t₀) ∧
        (∃ J, StructureTendsto (max R (C + 1)) J J₀ ∧
          ∀ n, IsFramedDifferential (y n).1 (J n) (y n).2.1) ∧
        ∀ x, Tendsto (fun n => (((y n).2.2 x).start, ((y n).2.2 x).length)) atTop
          (𝓝 ((N t₀ x).start, (N t₀ x).length)) := by
    choose J h1 h2 using fun n => (hy n).2.2.1
    refine ⟨(knotTendsto_of_family hF ht).of_isKnotClose fun n => (hy n).2.1,
      ⟨J, structureTendsto_of_isStructureClose h1, h2⟩, fun x => ?_⟩
    refine ((hN x t₀ ht₀).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨ht, Eventually.of_forall fun n => (hy n).1⟩)).congr_dist ?_
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_comm _ _).trans_le
      ((hy n).2.2.2 x).le) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n, hn⟩ : ∃ n, ∀ y ∈ A 0 n, ∀ y' ∈ A 1 n, Associated (coeff y) (coeff y') := by
    refine rel_of_small_steps (rel := fun y y' => Associated (coeff y) (coeff y')) (A := A)
      Associated.symm Associated.trans (fun t n m hnm y hy => ?_)
      (fun t₀ ht₀ ε hε => ⟨t₀, ht₀, by simpa using hε, fun n => ?_⟩)
      fun t₀ ht₀ t t' y y' ht ht' hy hy' => ?_
    · have h1 : (1 : ℝ) / (m + 1) ≤ 1 / (n + 1) := by gcongr
      exact ⟨fun k hk s => (hy.1 k (hk.trans hnm) s).trans_le h1,
        hy.2.1.imp fun J hJ => ⟨hJ.1.mono hnm, hJ.2⟩, fun x => (hy.2.2 x).trans_le h1⟩
    · obtain ⟨K, J, d, hK, hJ, hd⟩ := (hnd t₀ ht₀).exists_isFramedDifferential hJ₀ (hC' t₀ ht₀)
      obtain ⟨k, h1, h2, -, e, he⟩ := ((hK.eventually_isKnotClose n).and
        ((hJ.eventually_isStructureClose n).and ((hnd t₀ ht₀).eventually_exists_equiv hK
          (Nat.one_div_pos_of_nat (n := n))))).exists
      exact ⟨⟨K k, d k, fun x => e (N t₀ x)⟩, h1, ⟨J k, h2, hd k⟩, fun x => (he _).1⟩
    · obtain ⟨hK, ⟨J, hJ, hd⟩, hN⟩ := hlim ht₀ ht hy
      obtain ⟨hK', ⟨J', hJ', hd'⟩, hN'⟩ := hlim ht₀ ht' hy'
      exact (eventually_associated_wordCoeff (hnd t₀ ht₀) hK hK' hJ hJ' hJ₀ hd hd' hN hN' hw
        (h t₀ ht₀)).exists
  filter_upwards [(hfar hJ).eventually_isStructureClose n, (hfar hJ').eventually_isStructureClose n]
    with k h1 h2
  have h0 (K : SpaceKnot) : IsKnotClose n K K := fun m _ s => by
    rw [dist_self]
    positivity
  exact hn ⟨F 0, d k, N 0⟩ ⟨h0 _, ⟨J k, h1, hd k⟩, fun x => by rw [dist_self]; positivity⟩
    ⟨F 1, d' k, N 1⟩ ⟨h0 _, ⟨J' k, h2, hd' k⟩, fun x => by rw [dist_self]; positivity⟩

end KnotContact

end
