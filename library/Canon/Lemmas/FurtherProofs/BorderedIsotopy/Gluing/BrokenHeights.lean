/-
The ramification and the heights of late twisted curves near two levels.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.BrokenHeights
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Gluing.StorySequences
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Source.LevelHeights
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Source.RamificationBound

/-!
# Ramification and heights shared by two levels

Late twisted curves near two levels whose centres drift apart have near each level the ramification
of that level.  If their Euler characteristic leaves room for no more, then in a bounded window
about each centre they are unbranched away from the branch values; and their punctures at east
infinity are one on each sheet through a puncture of either level, at heights converging to those of
the levels.

## Main results

* `BorderedFloer.Isotopy.eventually_unbranched_pair`: unbranched about each centre.
* `BorderedFloer.Isotopy.exists_pairHeights`: the heights.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric AlgebraicTopology

noncomputable section

namespace BorderedFloer.Isotopy

open BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k}
  {X X' : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 2) X']
  {v : X → ℂ} {v' : X' → ℂ} {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)] {Pmn Ppn En : ∀ n, Set (Xn n)}
  {vn : ∀ n, Xn n → ℂ} {c c' : ℕ → ℝ}

/-- **Unbranched about each centre.** -/
theorem eventually_unbranched_pair {H : TwistedSequence Z} {Jn : ℕ → H.StructureFamily}
    {x₁ y₁ : H.Generator} {ρs₀ : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    {un : ∀ n, Xn n → H.Surface} {ι ι' κ κ' : Type*} [Fintype ι] [Fintype ι']
    (hc : ∀ n, IsSimpleCurve (H.late n) (Jn n) x₁ y₁ ρs₀ (Pmn n) (Ppn n) (En n) (un n)
      fun q => vn n q - c n * Complex.I)
    (D : DeformationData v ι κ) (D' : DeformationData v' ι' κ')
    (hapart : Tendsto (fun n => |c' n - c n|) atTop atTop)
    (hχ : ∀ᶠ n in atTop, (H.genus : ℤ) ≤ eulerCharacteristic (Xn n) +
      (∑ i, (D.order i - 1) + ∑ i, (D'.order i - 1) : ℕ))
    (hT : ∀ σ > 0, ∀ᶠ n in atTop, ∃ T : Finset ℂ,
      (∀ e ∈ T, e.re ∈ Ioo (0 : ℝ) 1 ∧ ∃ i, ‖e - D.value i‖ < σ) ∧
      ∑ i, (D.order i - 1) ≤ ∑ e ∈ T,
        (H.genus - {q | q ∉ Pmn n ∪ Ppn n ∧ vn n q - c n * Complex.I = e}.ncard))
    (hT' : ∀ σ > 0, ∀ᶠ n in atTop, ∃ T : Finset ℂ,
      (∀ e ∈ T, e.re ∈ Ioo (0 : ℝ) 1 ∧ ∃ i, ‖e - D'.value i‖ < σ) ∧
      ∑ i, (D'.order i - 1) ≤ ∑ e ∈ T,
        (H.genus - {q | q ∉ Pmn n ∪ Ppn n ∧ vn n q - c' n * Complex.I = e}.ncard)) :
    ∀ σ > 0, ∀ C : ℝ, ∀ᶠ n in atTop, ∀ e : ℂ, e.re ∈ Icc (0 : ℝ) 1 → |e.im| ≤ C →
      (∀ i, σ ≤ ‖e - D.value i‖) →
        {q | q ∉ Pmn n ∪ Ppn n ∧ vn n q - c n * Complex.I = e}.ncard = H.genus := by
  classical
  intro σ hσ C
  set M := ∑ i, |(D.value i).im| + σ + |C|
  set M' := ∑ i, |(D'.value i).im| + σ
  filter_upwards [hχ, hT σ hσ, hT' σ hσ, hapart.eventually (eventually_gt_atTop (M + M'))]
    with n hn ⟨T, hT₁, hTs⟩ ⟨T', hT₁', hTs'⟩ hd e he heC hfar
  have hnear : ∀ a ∈ T, |a.im| ≤ M := fun a ha => by
    obtain ⟨i, hi⟩ := (hT₁ a ha).2
    have h1 := (Complex.abs_im_le_norm (a - D.value i)).trans hi.le
    rw [Complex.sub_im] at h1
    have h2 := Finset.single_le_sum (f := fun i => |(D.value i).im|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ i)
    have h3 := abs_sub_abs_le_abs_sub a.im (D.value i).im
    linarith [abs_nonneg C]
  have hnear' : ∀ a ∈ T', |a.im| ≤ M' := fun a ha => by
    obtain ⟨i, hi⟩ := (hT₁' a ha).2
    have h1 := (Complex.abs_im_le_norm (a - D'.value i)).trans hi.le
    rw [Complex.sub_im] at h1
    have h2 := Finset.single_le_sum (f := fun i => |(D'.value i).im|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ i)
    have h3 := abs_sub_abs_le_abs_sub a.im (D'.value i).im
    linarith
  set d := c' n - c n
  set f : ℂ → ℂ := fun a => a + (d : ℂ) * Complex.I
  have hfinj : Function.Injective f := fun a b hab => add_right_cancel hab
  have haway : ∀ a : ℂ, |a.im| ≤ M → ∀ b ∈ T', f b ≠ a := fun a ha b hb hab => by
    have h1 : b.im + d = a.im := by simpa [f] using congrArg Complex.im hab
    have h2 := abs_sub a.im b.im
    rw [show a.im - b.im = d by linarith] at h2
    linarith [hnear' b hb]
  have hdisj : Disjoint T (T'.image f) := Finset.disjoint_left.2 fun a ha hb => by
    obtain ⟨b, hb, hab⟩ := Finset.mem_image.1 hb
    exact haway a (hnear a ha) b hb hab
  refine (hc n).ncard_eq_of_ramification_le (T := T ∪ T'.image f) (fun a ha => ?_) ?_ he ?_
  · rcases Finset.mem_union.1 ha with ha | ha
    · exact (hT₁ a ha).1
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
      simpa [f] using (hT₁' b hb).1
  · have h1 : eulerCharacteristic (Xn n) = (H.genus : ℤ) -
        ramification H.1.1 (Pmn n) (Ppn n) (fun q => vn n q - c n * Complex.I)
          {w | w.re ∈ Ioo (0 : ℝ) 1} := (hc n).eulerCharacteristic_eq
    rw [Finset.sum_union hdisj, Finset.sum_image fun a _ b _ hab => hfinj hab]
    simp only [f, d, setOf_sub_eq_add]
    omega
  · intro he'
    rcases Finset.mem_union.1 he' with ha | ha
    · obtain ⟨i, hi⟩ := (hT₁ e ha).2
      exact (hfar i).not_gt hi
    · obtain ⟨b, hb, hbe⟩ := Finset.mem_image.1 ha
      refine haway e ?_ b hb hbe
      have h0 : 0 ≤ ∑ i, |(D.value i).im| := Finset.sum_nonneg fun i _ => abs_nonneg _
      linarith [le_abs_self C]

variable {S₀ : TwoStories Z} {s : ℕ → ℝ} {hs : Tendsto s atTop atTop} {J J' : S₀.StructureFamily}
  {Jn : ℕ → S₀.StructureFamily} {x y z x₀ y₀ : S₀.Generator}
  {ρs ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {Pm' Pp' E' : Set X'}
  {u : X → S₀.Surface} {u' : X' → S₀.Surface} {un : ∀ n, Xn n → S₀.Surface}
  {W W' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S₀.Surface S₀.genus)} {O O' : Set ℂ}

/-- **The heights.** -/
theorem exists_pairHeights
    (hA : IsApproximationOn (S₀.firstSequence hs) O J Jn x z ρs x₀ y₀ (ρs ++ ρs') Pm Pp E u v W Pmn
      Ppn En un
      fun n q => vn n q - c n * Complex.I)
    (hA' : IsApproximationOn (S₀.secondSequence hs) O' J' Jn z y ρs' x₀ y₀ (ρs ++ ρs') Pm' Pp' E' u'
      v' W' Pmn Ppn En un
      fun n q => vn n q - c' n * Complex.I)
    (hapart : Tendsto (fun n => |c' n - c n|) atTop atTop) {V : Set S₀.Surface}
    (hV : V ∈ 𝓝 S₀.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) S₀.Surface) ∈ S₀.structuresSplitOver V)
    (hJ' : (J' : EndomorphismPath 𝓘(ℝ, ℂ) S₀.Surface) ∈ S₀.structuresSplitOver V)
    (hne : ∀ ρ ∈ ρs, ρ.Nonempty) (hne' : ∀ ρ ∈ ρs', ρ.Nonempty)
    {t : Fin ρs.length → ℝ} (ht : StrictMono t) {t' : Fin ρs'.length → ℝ} (ht' : StrictMono t')
    {R R' : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) (hR' : 0 < R') (hR1' : R' ≤ 1)
    {S : Fin ρs.length → Fin S₀.genus → ℂ → X} (hS : ∀ l i, East.IsSheet Pm Pp v (t l) R (S l i))
    (hSE : ∀ q ∈ E, ∃ l i, S l i 0 = q)
    {S' : Fin ρs'.length → Fin S₀.genus → ℂ → X'}
    (hS' : ∀ l i, East.IsSheet Pm' Pp' v' (t' l) R' (S' l i))
    (hSE' : ∀ q ∈ E', ∃ l i, S' l i 0 = q)
    {Sn : ∀ n, Fin ρs.length → Fin S₀.genus → ℂ → Xn n}
    {Sn' : ∀ n, Fin ρs'.length → Fin S₀.genus → ℂ → Xn n}
    (hSn : ∀ᶠ n in atTop, ∀ l,
      (∀ i, East.IsSheet (Pmn n) (Ppn n) (fun q => vn n q - c n * Complex.I) (t l) R (Sn n l i)) ∧
      ∀ ζ ∈ ball (0 : ℂ) R ∩ {z : ℂ | 0 ≤ z.im}, Function.Injective fun i => Sn n l i ζ)
    (hSn' : ∀ᶠ n in atTop, ∀ l,
      (∀ i, East.IsSheet (Pmn n) (Ppn n) (fun q => vn n q - c' n * Complex.I) (t' l) R'
        (Sn' n l i)) ∧
      ∀ ζ ∈ ball (0 : ℂ) R' ∩ {z : ℂ | 0 ≤ z.im}, Function.Injective fun i => Sn' n l i ζ)
    (hlim : ∀ l i, ∀ ζ ∈ ball (0 : ℂ) R ∩ {z : ℂ | 0 ≤ z.im},
      Tendsto (fun a : ℕ × ℂ => un a.1 (Sn a.1 l i a.2))
        (atTop ×ˢ 𝓝[ball (0 : ℂ) R ∩ {z : ℂ | 0 ≤ z.im}] ζ) (𝓝 (u (S l i ζ))))
    (hlim' : ∀ l i, ∀ ζ ∈ ball (0 : ℂ) R' ∩ {z : ℂ | 0 ≤ z.im},
      Tendsto (fun a : ℕ × ℂ => un a.1 (Sn' a.1 l i a.2))
        (atTop ×ˢ 𝓝[ball (0 : ℂ) R' ∩ {z : ℂ | 0 ≤ z.im}] ζ) (𝓝 (u' (S' l i ζ)))) :
    ∃ (δ : ℕ → Fin ρs.length → ℝ) (δ' : ℕ → Fin ρs'.length → ℝ),
      Tendsto δ atTop (𝓝 0) ∧ Tendsto δ' atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ q, q ∈ En n ↔
        (∃ l i, S l i 0 ∈ E ∧ Sn n l i (δ n l) = q) ∨
          ∃ l i, S' l i 0 ∈ E' ∧ Sn' n l i (δ' n l) = q := by
  classical
  obtain ⟨τ, lab, -, -, hlabv⟩ := hA.curve.chords
  obtain ⟨τ', lab', -, -, hlabv'⟩ := hA'.curve.chords
  have hv : ∀ l i, v (S l i 0) = 1 + t l * Complex.I := fun l i => by
    rw [((hS l i).lifts 0 ⟨mem_ball_self hR, show (0 : ℝ) ≤ (0 : ℂ).im by simp⟩).2, East.eastPoint,
      mul_zero, add_zero]
  have hv' : ∀ l i, v' (S' l i 0) = 1 + t' l * Complex.I := fun l i => by
    rw [((hS' l i).lifts 0 ⟨mem_ball_self hR', show (0 : ℝ) ≤ (0 : ℂ).im by simp⟩).2,
      East.eastPoint, mul_zero, add_zero]
  have hlevel := hA.curve.exists_puncture_on_level hne hv hSE
  have hlevel' := hA'.curve.exists_puncture_on_level hne' hv' hSE'
  set α := {p : Fin ρs.length × Fin S₀.genus // S p.1 p.2 0 ∈ E}
  set α' := {p : Fin ρs'.length × Fin S₀.genus // S' p.1 p.2 0 ∈ E'}
  -- the margin
  obtain ⟨a₀, ha₀, haR, haR', hgap, hgap'⟩ : ∃ a₀ > 0, a₀ < R ∧ a₀ < R' ∧
      (∀ l l', l ≠ l' → 2 * a₀ < |t l - t l'|) ∧ ∀ l l', l ≠ l' → 2 * a₀ < |t' l - t' l'| := by
    have hsmall : ∀ {m : ℕ} {f : Fin m → ℝ}, Function.Injective f →
        ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ l l', l ≠ l' → 2 * a < |f l - f l'| := fun {m f} hf => by
      refine eventually_all.2 fun l => eventually_all.2 fun l' => ?_
      by_cases hll : l = l'
      · exact Eventually.of_forall fun a h => absurd hll h
      · exact ((show ∀ᶠ a in 𝓝 (0 : ℝ), a < |f l - f l'| / 2 from gt_mem_nhds (half_pos
          (abs_pos.2 (sub_ne_zero.2 fun h => hll (hf h))))).filter_mono
            nhdsWithin_le_nhds).mono fun a ha _ => by linarith
    obtain ⟨a, ha, h⟩ := (eventually_mem_nhdsWithin.and
      ((((gt_mem_nhds hR).filter_mono nhdsWithin_le_nhds : ∀ᶠ a in 𝓝[>] (0 : ℝ), a < R)).and
        ((((gt_mem_nhds hR').filter_mono nhdsWithin_le_nhds : ∀ᶠ a in 𝓝[>] (0 : ℝ), a < R')).and
          ((hsmall ht.injective).and (hsmall ht'.injective))))).exists
    exact ⟨a, ha, h⟩
  have hlev : Function.Surjective
      (Sum.map (fun p : α => p.1.1) (fun p : α' => p.1.1)) :=
    Sum.map_surjective.2 ⟨fun l => (hlevel l).elim fun i hi => ⟨⟨(l, i), hi⟩, rfl⟩,
      fun l => (hlevel' l).elim fun i hi => ⟨⟨(l, i), hi⟩, rfl⟩⟩
  have hmemR : ∀ {r : ℝ}, a₀ < r → ∀ d : ℝ, |d| ≤ a₀ →
      (d : ℂ) ∈ ball (0 : ℂ) r ∩ {z : ℂ | 0 ≤ z.im} := fun hr d hd =>
    ofReal_mem_halfDisc (hd.trans_lt hr)
  have hEfin : E.Finite := hA.curve.punctures.1.subset subset_union_right
  have hEfin' : E'.Finite := hA'.curve.punctures.1.subset subset_union_right
  set σ : ∀ n, α ⊕ α' → ℝ → Xn n := fun n p s =>
    Sum.elim (fun p : α => Sn n p.1.1 p.1.2 s) (fun p : α' => Sn' n p.1.1 p.1.2 s) p
  refine (exists_shifts_of_sheets hA.curves (L := Fin ρs.length ⊕ Fin ρs'.length) (α := α ⊕ α')
    (by simp) ?_ hlev (τ := fun n => Sum.elim t fun l => t' l + (c' n - c n)) ha₀ ?_ (σ := σ) ?_
    fun a ha haa => eventually_all.2 fun p => ?_).elim fun δ h =>
      ⟨fun n l => δ n (.inl l), fun n l => δ n (.inr l),
        tendsto_pi_nhds.2 fun l => tendsto_pi_nhds.1 h.1 (.inl l),
        tendsto_pi_nhds.2 fun l => tendsto_pi_nhds.1 h.1 (.inr l), ?_⟩
  · rw [List.map_append, List.sum_append, ← hA.curve.ncard_punctures, ← hA'.curve.ncard_punctures,
      Nat.card_sum, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    have : Finite E := hEfin.to_subtype
    have : Finite E' := hEfin'.to_subtype
    exact add_le_add
      (Nat.card_le_card_of_surjective (fun p : α => (⟨_, p.2⟩ : E)) fun q => by
        obtain ⟨l, i, hi⟩ := hSE q q.2
        exact ⟨⟨(l, i), hi ▸ q.2⟩, Subtype.ext hi⟩)
      (Nat.card_le_card_of_surjective (fun p : α' => (⟨_, p.2⟩ : E')) fun q => by
        obtain ⟨l, i, hi⟩ := hSE' q q.2
        exact ⟨⟨(l, i), hi ▸ q.2⟩, Subtype.ext hi⟩)
  · filter_upwards [hapart.eventually (eventually_gt_atTop
      ((∑ l, |t l|) + (∑ l, |t' l|) + 2 * a₀))] with n hn
    have hcross : ∀ l l', 2 * a₀ < |t' l' + (c' n - c n) - t l| := fun l l' => by
      have h1 := abs_sub (t' l' + (c' n - c n) - t l) (t' l' - t l)
      rw [show t' l' + (c' n - c n) - t l - (t' l' - t l) = c' n - c n by ring] at h1
      have h2 := Finset.single_le_sum (f := fun l => |t l|) (fun i _ => abs_nonneg _)
        (Finset.mem_univ l)
      have h3 := Finset.single_le_sum (f := fun l => |t' l|) (fun i _ => abs_nonneg _)
        (Finset.mem_univ l')
      linarith [abs_sub (t' l') (t l)]
    rintro (l | l) (l' | l') hne <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · exact hgap l l' fun e => hne (congrArg _ e)
    · rw [abs_sub_comm]; exact hcross l l'
    · exact hcross l' l
    · rw [add_sub_add_right_eq_sub]; exact hgap' l l' fun e => hne (congrArg _ e)
  · filter_upwards [hSn, hSn'] with n hn hn'
    rintro (p | p) d hd <;> refine ⟨?_, ?_⟩
    · have := (((hn p.1.1).1 p.1.2).lifts _ (hmemR haR d hd)).2
      rw [East.eastPoint] at this
      simp only [σ, Sum.elim_inl, Sum.map_inl, this]
      push_cast
      ring
    · rintro (p' | p') hl heq
      · obtain ⟨⟨l, i⟩, hp⟩ := p
        obtain ⟨⟨l', i'⟩, hp'⟩ := p'
        obtain rfl : l = l' := Sum.inl_injective hl
        obtain rfl : i = i' := (hn l).2 _ (hmemR haR d hd) heq
        rfl
      · simp at hl
    · have := (((hn' p.1.1).1 p.1.2).lifts _ (hmemR haR' d hd)).2
      rw [East.eastPoint] at this
      simp only [σ, Sum.elim_inr, Sum.map_inr]
      push_cast
      linear_combination this
    · rintro (p' | p') hl heq
      · simp at hl
      · obtain ⟨⟨l, i⟩, hp⟩ := p
        obtain ⟨⟨l', i'⟩, hp'⟩ := p'
        obtain rfl : l = l' := Sum.inr_injective hl
        obtain rfl : i = i' := (hn' l).2 _ (hmemR haR' d hd) heq
        rfl
  · rcases p with p | p
    · exact (hA.eventually_exists_puncture hV hJ hR hR1 (hS _ _) p.2 (hlabv ⟨_, p.2⟩).2
        (hSn.mono fun n hn => (hn p.1.1).1 p.1.2) (hlim _ _) ha).mono
          fun n ⟨d, hd, _, hdE⟩ => ⟨d, hd, hdE⟩
    · exact (hA'.eventually_exists_puncture hV hJ' hR' hR1' (hS' _ _) p.2 (hlabv' ⟨_, p.2⟩).2
        (hSn'.mono fun n hn => (hn p.1.1).1 p.1.2) (hlim' _ _) ha).mono
          fun n ⟨d, hd, _, hdE⟩ => ⟨d, hd, hdE⟩
  · refine h.2.mono fun n hn q => (hn q).trans ⟨?_, ?_⟩
    · rintro ⟨p | p, hp⟩
      · exact .inl ⟨_, _, p.2, hp⟩
      · exact .inr ⟨_, _, p.2, hp⟩
    · rintro (⟨l, i, hi, hq⟩ | ⟨l, i, hi, hq⟩)
      · exact ⟨.inl ⟨(l, i), hi⟩, hq⟩
      · exact ⟨.inr ⟨(l, i), hi⟩, hq⟩

end BorderedFloer.Isotopy
