/-
The sources of the twisted curves near a collision of levels.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.EndModelsSource
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.EndModelsRegular
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.SheetLog
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Generic.Constancy
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Generic.EulerConstancy
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Source.LevelHeights
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Source.Universality

/-!
# The sources of the twisted curves near a collision

Let twisted curves with a sequence of sets of chords tend to a curve with one level fewer, of
embedded index one less, the lower of two neighbouring levels tending to the height of a split
level.  Then for the late curves the upper one tends to that height too, every sheet of the level
carries at the two heights the chords of the split, the other levels tend to their heights with
the punctures on their sheets, and the sources are the deformed source of the limit with the
punctures of the split.

## Main results

* `BorderedFloer.Isotopy.isEmbeddedApproximationOn_of_tendsto`: late curves approximate the limit.
* `BorderedFloer.Isotopy.eventually_ncard_fibre`: late curves branch only in the branch discs.
* `BorderedFloer.Isotopy.East.LevelSplit.exists_deformedSource`: the sources.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric HeegaardFloer StripCover FloerAnalysis AlgebraicTopology SectorPuncture

noncomputable section

namespace BorderedFloer.Isotopy

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {V : Set H.Surface} {Js : H.StructureFamily} {x y : H.Generator} {dom : H.Surface → ℤ}
  {L ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)] {Pmn Ppn En : ∀ n, Set (Xn n)}
  {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}

/-- Curves for one structure whose tautological maps tend to that of a curve approximate it. -/
theorem isEmbeddedApproximationOn_of_tendsto (hc : H.IsCurve Js x y L Pm Pp E u v)
    (hw : IsTautological H.1 Pm Pp u v w)
    (hcn : ∀ n, H.IsCurve Js x y ρs (Pmn n) (Ppn n) (En n) (un n) (vn n))
    {wn : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hwn : ∀ n, IsTautological H.1 (Pmn n) (Ppn n) (un n) (vn n) (wn n))
    (hlim : Tendsto wn atTop (𝓝 w)) :
    IsEmbeddedApproximationOn H.const (closedBall 0 1) Js (fun _ => Js) x y L x y ρs Pm Pp E u v w
      Pmn Ppn En un vn where
  curve := isSimpleCurve_of_isCurve hc
  tautological := hw
  curves n := isSimpleCurve_of_isCurve (hcn n)
  converges := ⟨wn, hwn, fun _ hζ => tendsto_fibreValues (hlim.comp tendsto_fst)
    (tendsto_snd.mono_right nhdsWithin_le_nhds) (mem_closedBall_zero_iff.1 hζ)
    ((tendsto_snd.eventually eventually_mem_nhdsWithin).mono fun _ ha =>
      mem_closedBall_zero_iff.1 ha)⟩
  embedded := hc
  embeddeds := hcn
  structures := tendsto_const_nhds

/-- **Late curves branch only in the branch discs.**  Curves with one level more and the index
one more that tend to a curve have full fibres away from its branch values. -/
theorem eventually_ncard_fibre {ι κ : Type*} [Fintype ι] [Fintype κ] (D : DeformationData v ι κ)
    {W : H.Surface → ℂ} (hW : IsAngularField H W) (hV : V ∈ 𝓝 H.puncture)
    (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hc : H.IsCurve Js x y L Pm Pp E u v) (hw : IsTautological H.1 Pm Pp u v w)
    (hdom : H.IsDomain Pm Pp u v dom) (hlen : L.length + 1 = ρs.length)
    (hindex : H.embeddedIndex x y dom ρs = H.embeddedIndex x y dom L + 1)
    (hord : ∀ i, 2 ≤ D.order i)
    (hcn : ∀ n, H.IsCurve Js x y ρs (Pmn n) (Ppn n) (En n) (un n) (vn n))
    {wn : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hwn : ∀ n, IsTautological H.1 (Pmn n) (Ppn n) (un n) (vn n) (wn n))
    (hlim : Tendsto wn atTop (𝓝 w)) {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ n in atTop, ∀ c : ℂ, c.re ∈ Icc (0 : ℝ) 1 → (∀ i, σ ≤ ‖c - D.value i‖) →
      {q | q ∉ Pmn n ∪ Ppn n ∧ vn n q = c}.ncard = H.genus := by
  have hre := fun (c : ℂ) (hc : c.re ∈ Icc (0 : ℝ) 1) =>
    mem_closedBall_zero_iff.2 (norm_toDisc_le hc)
  have hA := isEmbeddedApproximationOn_of_tendsto hc hw hcn hwn hlim
  have hsc : IsSimpleCurve H Js x y L Pm Pp E u v := isSimpleCurve_of_isCurve hc
  have hscn : ∀ n, IsSimpleCurve H Js x y ρs (Pmn n) (Ppn n) (En n) (un n) (vn n) := fun n =>
    isSimpleCurve_of_isCurve (hcn n)
  have := hsc.source.1
  have := hsc.source.2
  have hι : twiceIotaSequence ρs = twiceIotaSequence L := by
    have hlen' : (L.length : ℚ) + 1 = ρs.length := by exact_mod_cast hlen
    simp only [AnalyticBorderedDiagram.embeddedIndex] at hindex
    exact_mod_cast (show (twiceIotaSequence ρs : ℚ) = twiceIotaSequence L by linarith)
  have hχ : ∀ᶠ n in atTop, eulerCharacteristic (Xn n) = eulerCharacteristic X :=
    (hlim.eventually (hsc.eventually_isDomain hw hdom)).mono fun n hn =>
      eulerCharacteristic_eq_of_twiceIota hι hV hW hW hJ hJ hc (hcn n) hdom
        (hn (Xn n) H.twist H.connected_support H.free_below Js x y ρs (Pmn n) (Ppn n) (En n) (un n)
          (vn n) (hscn n) (hwn n))
  obtain ⟨r, bb, Ψb, hr, hbb, hΨb, hlimb⟩ := hA.exists_branchLifts (D := D)
    (fun c hc => hre c (Ioo_subset_Icc_self hc)) hJ (fun _ => hJ) hord
  filter_upwards [hχ, hA.eventually_exists_ramified D (fun i => (hr i).1) hbb hΨb hlimb hσ]
    with n hn ⟨T, hT, hsum⟩ c hc hcσ
  refine (hscn n).ncard_eq_of_ramification_le (fun c hc => (hT c hc).1) (le_trans ?_ hsum) hc
    fun hcT => ?_
  · have h1 := (hscn n).eulerCharacteristic_eq
    rw [hn, hsc.eulerCharacteristic_eq] at h1
    have h2 := hsc.ramification_le D
    omega
  · obtain ⟨i, hi⟩ := (hT c hcT).2
    exact (hcσ i).not_gt hi

namespace East

open Strips.East

/-- A monotone map onto an interval of indices moves no faster than its argument. -/
private theorem val_le_of_monotone {N m : ℕ} {f : Fin N → Fin m} (hf : Monotone f)
    (hs : Function.Surjective f) {a b : Fin N} (hab : a ≤ b) :
    (f b : ℕ) ≤ f a + ((b : ℕ) - a) := by
  classical
  have hsub : Finset.Icc (f a) (f b) ⊆ (Finset.Icc a b).image f := fun j hj => by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
    obtain ⟨x, rfl⟩ := hs j
    refine Finset.mem_image.2 ?_
    rcases lt_or_ge x a with hxa | hax
    · exact ⟨a, Finset.mem_Icc.2 ⟨le_rfl, hab⟩, le_antisymm h1 (hf hxa.le)⟩
    rcases lt_or_ge b x with hbx | hxb
    · exact ⟨b, Finset.mem_Icc.2 ⟨hab, le_rfl⟩, le_antisymm (hf hbx.le) h2⟩
    · exact ⟨x, Finset.mem_Icc.2 ⟨hax, hxb⟩, rfl⟩
  have h := (Finset.card_le_card hsub).trans Finset.card_image_le
  simp only [Fin.card_Icc] at h
  omega

namespace LevelSplit

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P} {ι : Type} [Fintype ι]
  {pt md tp : X → Fin (4 * k)}

/-- **The sources near a collision.**  Late curves with the sequence of chords are, for small
parameters, maps of the deformed source of the merged curve with the punctures of the split at
offsets zero and a small positive one.  At the height to which the level is moved they have only
chords of the lower set. -/
theorem exists_deformedSource
    {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι (Fin L.length)} {t : Fin L.length → ℝ} {l : ℕ}
    {hlL : l < L.length} {S : LevelSplit M (t ⟨l, hlL⟩)} {hl : l + 1 < ρs.length}
    (hS : S.IsSplitAlong ρs[l] ρs[l + 1] pt md tp)
    {W : H.Surface → ℂ} (hW : IsAngularField H W) (hV : V ∈ 𝓝 H.puncture)
    (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hc : H.IsCurve Js x y L Pm Pp E u v) (hw : IsTautological H.1 Pm Pp u v w)
    (hdom : H.IsDomain Pm Pp u v dom) (hlen : L.length + 1 = ρs.length)
    (hindex : H.embeddedIndex x y dom ρs = H.embeddedIndex x y dom L + 1)
    (hord : ∀ i, 2 ≤ M.data.order i) (ht : StrictMono t)
    (hcentre : ∀ j, M.data.centre j = 1 + t j * Complex.I)
    (hsep : Pairwise fun j j' => Disjoint (closedBall (M.data.centre j) (M.data.bump j).rOut)
      (closedBall (M.data.centre j') (M.data.bump j').rOut))
    (hE : ∀ q ∈ E, ∃ j, v q = M.data.centre j)
    (hcn : ∀ n, H.IsCurve Js x y ρs (Pmn n) (Ppn n) (En n) (un n) (vn n))
    {wn : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hwn : ∀ n, IsTautological H.1 (Pmn n) (Ppn n) (un n) (vn n) (wn n))
    (hlim : Tendsto wn atTop (𝓝 w))
    {tn : ℕ → Fin ρs.length → ℝ} (htn : ∀ n, StrictMono (tn n))
    (hcov : ∀ n, ∀ q ∈ En n, ∃ i, vn n q = 1 + tn n i * Complex.I)
    (hiff : ∀ n (i : Fin ρs.length) c, c ∈ ρs[(i : ℕ)] ↔
      ∃ q ∈ En n, vn n q = 1 + tn n i * Complex.I ∧ H.HasChord (un n) q c)
    (hlevel : Tendsto (fun n => tn n ⟨l, l.lt_succ_self.trans hl⟩) atTop (𝓝 (t ⟨l, hlL⟩))) :
    ∃ (b : ℕ → M.data.Parameter) (d : ℕ → ℝ) (Φ : ∀ n, X → Xn n),
      Tendsto b atTop (𝓝 0) ∧ Tendsto d atTop (𝓝 0) ∧
      (∀ n, ∀ q ∈ En n, vn n q = 1 + (t ⟨l, hlL⟩ + (b n).2 ⟨l, hlL⟩ : ℝ) * Complex.I →
        ∀ c, H.HasChord (un n) q c → c ∈ ρs[l]) ∧
      (∀ᶠ n in atTop, 0 < d n ∧ IsHomeomorph (Φ n) ∧
        Φ n '' Pm = Pmn n ∧ Φ n '' Pp = Ppn n ∧ Φ n '' S.splitEast ![0, d n] = En n ∧
        (∀ r, Φ n r ∈ (𝓡∂ 2).boundary (Xn n) ↔ r ∈ (𝓡∂ 2).boundary X) ∧
        ∀ r ∉ Pm ∪ Pp, vn n (Φ n r) = M.data.deform (b n) r) ∧
      ∀ r, Tendsto (fun a : ℕ × X => un a.1 (Φ a.1 a.2)) (atTop ×ˢ 𝓝 r) (𝓝 (u r)) := by
  classical
  let i₀ : Fin L.length := ⟨l, hlL⟩
  let l₀ : Fin ρs.length := ⟨l, by omega⟩
  let l₁ : Fin ρs.length := ⟨l + 1, hl⟩
  have hre := fun (c : ℂ) (hc : c.re ∈ Icc (0 : ℝ) 1) =>
    mem_closedBall_zero_iff.2 (norm_toDisc_le hc)
  have hA := isEmbeddedApproximationOn_of_tendsto hc hw hcn hwn hlim
  have hsc : IsSimpleCurve H Js x y L Pm Pp E u v := isSimpleCurve_of_isCurve hc
  have hscn : ∀ n, IsSimpleCurve H Js x y ρs (Pmn n) (Ppn n) (En n) (un n) (vn n) := fun n =>
    isSimpleCurve_of_isCurve (hcn n)
  have := hsc.source.1
  have := hsc.source.2
  have hex : ∀ n (q : En n), ∃ c : Fin ρs.length × (Fin (4 * k) × Fin (4 * k)),
      (vn n q = 1 + tn n c.1 * Complex.I ∧ H.HasChord (un n) q c.2) ∧ c.2 ∈ ρs[(c.1 : ℕ)] :=
    fun n q => by
    obtain ⟨i, hi⟩ := hcov n q q.2
    obtain ⟨_, lab, -, -, hlab⟩ := (hscn n).chords
    exact ⟨(i, (lab q).2), ⟨hi, (hlab q).2⟩, (hiff n i _).2 ⟨q, q.2, hi, (hlab q).2⟩⟩
  choose lab hlabv hlab using hex
  -- late curves branch only in the branch discs
  obtain ⟨r, bb, Ψb, hr, hbb, hΨb, hlimb⟩ := hA.exists_branchLifts (D := M.data)
    (fun c hc => hre c (Ioo_subset_Icc_self hc)) hJ (fun _ => hJ) hord
  have hfulln := fun (σ : ℝ) (hσ : 0 < σ) =>
    eventually_ncard_fibre M.data hW hV hJ hc hw hdom hlen hindex hord hcn hwn hlim hσ
  -- the sheets at the levels
  obtain ⟨R, Sh, Shn, ⟨hR, hR1, hR1', hRbump⟩, hSh, hShi, hEsheet, hShn, hlimS⟩ :=
    hA.toIsApproximationOn.exists_levelSheets hre ht hcentre hE one_pos
      (fun j q hq _ p hf hu => (eq_of_completion_eq hc hu.symm hf.symm fun h => hq (.inr h)).symm)
      fun σ hσ _ => (hfulln σ hσ).mono fun n hn c hc _ => hn c hc
  set Dsc : Set ℂ := ball (0 : ℂ) R ∩ {ζ | 0 ≤ ζ.im}
  have hreal : ∀ s : ℝ, |s| < R → (s : ℂ) ∈ Dsc := fun s hs => ofReal_mem_halfDisc hs
  have h0D : (0 : ℂ) ∈ Dsc := ⟨mem_ball_self hR, le_refl (0 : ℝ)⟩
  have heast : ∀ t' s : ℝ, eastPoint t' (s : ℂ) = 1 + ((t' + s : ℝ) : ℂ) * Complex.I :=
    fun t' s => by simp [eastPoint]; ring
  have hv0 : ∀ j i, v (Sh j i 0) = 1 + t j * Complex.I := fun j i => by
    rw [((hSh j i).lifts 0 h0D).2, eastPoint, mul_zero, add_zero]
  have hjeq : ∀ {j j'}, (1 : ℂ) + t j * Complex.I = 1 + t j' * Complex.I → j = j' := fun h =>
    ht.injective (by simpa using congrArg Complex.im h)
  have hlev : ∀ i, Sh i₀ i 0 ∈ E → Sh i₀ i 0 ∈ S.level := fun i h => ⟨h, hv0 i₀ i⟩
  have hlev' : ∀ q ∈ S.level, ∃ i, Sh i₀ i 0 = q ∧ Sh i₀ i 0 ∈ E := fun q hq => by
    obtain ⟨j, i, rfl⟩ := hEsheet q hq.1
    obtain rfl : j = i₀ := hjeq ((hv0 j i).symm.trans hq.2)
    exact ⟨i, rfl, hq.1⟩
  -- every level has a sheet with a puncture
  obtain ⟨τ, labL, hτ, hlabL, hlabLv⟩ := hc.chords
  have hsheetE : ∀ j, ∃ i, Sh j i 0 ∈ E := by
    have hpick : ∀ j', ∃ j i, Sh j i 0 ∈ E ∧ t j = τ j' := fun j' => by
      obtain ⟨c, hcl⟩ := hc.nonempty_chords _ (List.getElem_mem (l := L) j'.2)
      obtain ⟨q, -, hq⟩ := hlabL.surjOn (show (j', c) ∈ {e | e.2 ∈ L[(e.1 : ℕ)]} from hcl)
      obtain ⟨j, i, hji⟩ := hEsheet q q.2
      refine ⟨j, i, hji ▸ q.2, ?_⟩
      have := congrArg Complex.im ((hv0 j i).symm.trans ((congrArg v hji).trans (hlabLv q).1))
      simpa [hq] using this
    choose φ i hi hφ using hpick
    have hinj : Function.Injective φ := fun a b hab =>
      hτ.injective (by rw [← hφ a, ← hφ b, hab])
    intro j
    obtain ⟨j', rfl⟩ := (Finite.injective_iff_surjective.1 hinj) j
    exact ⟨i j', hi j'⟩
  -- the limit near the puncture
  obtain ⟨w', hw', hpts, hbot, htop⟩ :
      ∃ w', IsTautological H.1 Pm Pp u v w' ∧
        (∀ s : ℝ, H.puncture ∈ SymmetricProductSpace.points (stripForm w' (1, s)) →
          ∃ j, t j = s) ∧
        H.puncture ∉ SymmetricProductSpace.points (diskExtension w' (-Complex.I)) ∧
        H.puncture ∉ SymmetricProductSpace.points (diskExtension w' Complex.I) := by
    obtain ⟨w', hw', hp, -, ⟨-, hb⟩, -, ht'⟩ := hsc.toIsCurveData.exists_isTautological
    refine ⟨w', hw', fun s hs => ?_, fun h => (x.2.1 ((hb _).1 h)).1.2 rfl,
      fun h => (y.2.1 ((ht' _).1 h)).1.2 rfl⟩
    obtain ⟨q, -, hqv, hqu⟩ := (hp (1, s) (by simp) _).1 hs
    obtain ⟨j, hj⟩ := hE q ((hsc.eq_puncture_iff q).1 hqu)
    exact ⟨j, by simpa [hcentre] using congrArg Complex.im (hj.symm.trans hqv)⟩
  obtain rfl : w' = w := hw'.unique hw
  have hheight : ∀ n, ∀ q ∈ En n, ∀ s : ℝ, vn n q = 1 + s * Complex.I →
      H.puncture ∈ SymmetricProductSpace.points (stripForm (wn n) (1, s)) := fun n q hq s hs => by
    obtain ⟨w', hw', hp, -⟩ := (hscn n).toIsCurveData.exists_isTautological
    rw [(hwn n).unique hw']
    exact (hp (1, s) (by simp) _).2 ⟨q, fun h => disjoint_left.1 (hscn n).punctures.2.2.2 h hq,
      by simpa using hs, ((hscn n).eq_puncture_iff q).2 hq⟩
  -- radii
  have hnearS : ∀ j i, ∃ r > 0, r ≤ R ∧ (Sh j i 0 ∈ E → ∀ ζ ∈ ball (0 : ℂ) r ∩
      {ζ : ℂ | 0 ≤ ζ.im}, u (Sh j i ζ) ∈ H.endChart.source) ∧ ∀ᶠ n in atTop,
      ∀ ζ ∈ ball (0 : ℂ) r ∩ {ζ : ℂ | 0 ≤ ζ.im},
        (Sh j i 0 ∈ E → un n (Shn n j i ζ) ∈ V ∩ H.endChart.source) ∧
        (Sh j i 0 ∉ E → un n (Shn n j i ζ) ≠ H.puncture) := by
    intro j i
    by_cases hji : Sh j i 0 ∈ E
    · have hp : u (Sh j i 0) = H.puncture := (hsc.eq_puncture_iff _).2 hji
      have hmem : V ∩ H.endChart.source ∈ 𝓝 (u (Sh j i 0)) := by
        rw [hp]; exact inter_mem hV (H.endChart.open_source.mem_nhds H.endChart_spec.1)
      obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 ((hlimS j i 0 h0D).eventually hmem)
      obtain ⟨r₀, hr₀, hr₀s⟩ := Metric.mem_nhdsWithin_iff.1 (hpb.and
        (((hsc.continuous.1.comp_continuousOn (hSh j i).continuousOn) 0 h0D).eventually hmem))
      refine ⟨min r₀ R, lt_min hr₀ hR, min_le_right _ _, fun _ ζ hζ => ?_,
        hpa.mono fun n hn ζ hζ => ⟨fun _ => hab hn ?_, fun h => absurd hji h⟩⟩
      · exact (hr₀s ⟨ball_subset_ball (min_le_left _ _) hζ.1,
          ball_subset_ball (min_le_right _ _) hζ.1, hζ.2⟩).2.2
      · exact (hr₀s ⟨ball_subset_ball (min_le_left _ _) hζ.1,
          ball_subset_ball (min_le_right _ _) hζ.1, hζ.2⟩).1
    · obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 ((hlimS j i 0 h0D).eventually
        (isClosed_singleton.isOpen_compl.mem_nhds fun h : u (Sh j i 0) = H.puncture =>
          hji ((hsc.eq_puncture_iff _).1 h)))
      obtain ⟨r₀, hr₀, hr₀s⟩ := Metric.mem_nhdsWithin_iff.1 hpb
      exact ⟨min r₀ R, lt_min hr₀ hR, min_le_right _ _, fun h => absurd h hji,
        hpa.mono fun n hn ζ hζ => ⟨fun h => absurd h hji, fun _ => hab hn
          (hr₀s ⟨ball_subset_ball (min_le_left _ _) hζ.1,
            ball_subset_ball (min_le_right _ _) hζ.1, hζ.2⟩)⟩⟩
  choose rad hrad hradR hradu hradn using hnearS
  have hedge : ∀ i, ∃ r > 0, Sh i₀ i 0 ∈ E → ∀ s : ℝ, |s| < r → |s| < S.radius ∧
      chartPoint (M.cover.chart (S.chart (Sh i₀ i 0))) (1, t i₀ + s) = Sh i₀ i s := by
    intro i
    by_cases hi : Sh i₀ i 0 ∈ E
    swap
    · exact ⟨1, one_pos, fun h => absurd h hi⟩
    have hq := hlev i hi
    have hd := S.isMergeDisc hq
    have hpos : |(0 : ℝ)| < S.radius := by simpa using hd.radius.1
    have hz0 : chartPoint (M.cover.chart (S.chart (Sh i₀ i 0))) (1, t i₀ + 0) = Sh i₀ i 0 :=
      (hd.east _ ⟨le_rfl, by
        rw [edgeCoord_one, add_sub_cancel_left, Complex.norm_real]; exact hpos⟩).2
        (by rw [edgeCoord_one, add_sub_cancel_left, Complex.ofReal_zero])
    obtain ⟨r₀, hr₀, hr₀s⟩ := Metric.eventually_nhds_iff.1
      (((Strips.East.LevelSplit.continuousAt_edgePoint hq hpos).tendsto.eventually
        (hz0.symm ▸ (hSh i₀ i).isolated 0 h0D)).and
        ((continuous_abs.tendsto (0 : ℝ)).eventually
          ((gt_mem_nhds (show |(0 : ℝ)| < S.radius from hpos)).and
            (gt_mem_nhds (show |(0 : ℝ)| < R by simpa using hR)))))
    refine ⟨r₀, hr₀, fun _ s hs => ?_⟩
    obtain ⟨hiso, hsS, hsR⟩ := hr₀s (y := s) (by simpa [Real.dist_eq] using hs)
    exact ⟨hsS, (hiso s (hreal s hsR) ((Strips.East.LevelSplit.edgePoint_spec hq hsS).2.2.2.trans
      (heast _ _).symm)).symm⟩
  choose redge hredge hedgeS using hedge
  obtain ⟨a₀, ha₀, hgap, haR, harad, haedge⟩ : ∃ a₀ > 0,
      (∀ j j', j ≠ j' → 4 * a₀ < |t j - t j'|) ∧ 4 * a₀ < R ∧ (∀ j i, 4 * a₀ < rad j i) ∧
      ∀ i, 4 * a₀ < redge i := by
    have hsmall : ∀ {c : ℝ}, 0 < c → ∀ᶠ a in 𝓝[>] (0 : ℝ), 4 * a < c := fun hc =>
      ((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (by simp)).eventually
        (gt_mem_nhds hc) |>.filter_mono nhdsWithin_le_nhds
    have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ), (∀ j j', j ≠ j' → 4 * a < |t j - t j'|) ∧ 4 * a < R ∧
        (∀ j i, 4 * a < rad j i) ∧ ∀ i, 4 * a < redge i := by
      refine (eventually_all.2 fun j => eventually_all.2 fun j' => ?_).and ((hsmall hR).and
        ((eventually_all.2 fun j => eventually_all.2 fun i => hsmall (hrad j i)).and
          (eventually_all.2 fun i => hsmall (hredge i))))
      by_cases hjj : j = j'
      · exact .of_forall fun a h => absurd hjj h
      · exact (hsmall (abs_pos.2 (sub_ne_zero.2 fun h => hjj (ht.injective h)))).mono
          fun a ha _ => ha
    obtain ⟨a, ha, h⟩ := (eventually_mem_nhdsWithin.and hev).exists
    exact ⟨a, ha, h⟩
  -- the heights of the levels
  set up : Fin L.length → Fin ρs.length := fun j =>
    ⟨if (j : ℕ) ≤ l then j else j + 1, by have := j.2; split_ifs <;> omega⟩ with hup
  set δ : ℕ → Fin L.length → ℝ := fun n j => tn n (up j) - t j
  set d : ℕ → ℝ := fun n => tn n l₁ - tn n l₀
  have hd0 : ∀ n, 0 < d n := fun n => sub_pos.2 (htn n (show l₀ < l₁ from Nat.lt_succ_self l))
  have hδl : ∀ n, δ n i₀ = tn n l₀ - t i₀ := fun n => by
    simp only [δ]
    rw [show up i₀ = l₀ from Fin.ext (by simp [hup, i₀, l₀])]
  have hkey : ∀ a, 0 < a → a ≤ a₀ → ∀ᶠ n in atTop, (∀ j, |δ n j| < a) ∧ d n < 2 * a ∧
      ∀ q', q' ∈ En n ↔ (∃ j i, j ≠ i₀ ∧ Sh j i 0 ∈ E ∧ Shn n j i (δ n j) = q') ∨
        ∃ i, Sh i₀ i 0 ∈ E ∧ ∃ e : Fin 2, S.exps (Sh i₀ i 0) e ≠ 0 ∧
          Shn n i₀ i (((![0, d n] : Fin 2 → ℝ) e + δ n i₀ : ℝ) : ℂ) = q' := by
    intro a ha haa
    have hdir : ∀ i (s : ℝ), Sh i₀ i 0 ∈ E → |s| = a → ∀ᶠ n in atTop,
        endDirection H.1 (un n (Shn n i₀ i s)) =
          Complex.exp ((H.angle (if s < 0 then pt (Sh i₀ i 0) else tp (Sh i₀ i 0)) : ℂ) *
            Complex.I) := by
      intro i s hi hsa
      have hs0 : s ≠ 0 := fun h => ha.ne' (by simpa [h] using hsa.symm)
      obtain ⟨hsS, hedgeq⟩ := hedgeS i hi s (by linarith [haedge i])
      obtain ⟨-, hne, hval⟩ := hS.endDirection_edge (hlev i hi) hsS hs0
      rw [hedgeq] at hne hval
      have hsR : |s| < R := by linarith
      have hsD : (s : ℂ) ∈ ball (0 : ℂ) (rad i₀ i) ∩ {ζ : ℂ | 0 ≤ ζ.im} :=
        ofReal_mem_halfDisc (by linarith [harad i₀ i])
      have hpt : Tendsto (fun n => un n (Shn n i₀ i s)) atTop (𝓝 (u (Sh i₀ i s))) :=
        (hlimS i₀ i _ (hreal s hsR)).comp (tendsto_id.prodMk
          (tendsto_const_pure.mono_right (pure_le_nhdsWithin (hreal s hsR))))
      have hsrc := hradu i₀ i hi _ hsD
      have hlimd := ((continuousAt_endDirection hsrc hne).tendsto).comp hpt
      rw [hval] at hlimd
      have hfin := ((finite_range fun p => Complex.exp ((H.angle p : ℂ) * Complex.I)).sdiff
        (t := {Complex.exp ((H.angle (if s < 0 then pt (Sh i₀ i 0) else tp (Sh i₀ i 0)) : ℂ) *
          Complex.I)})).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
      filter_upwards [hlimd.eventually hfin, hradn i₀ i, hShn,
        hpt.eventually (isClosed_singleton.isOpen_compl.mem_nhds hne)] with n h1 h2 h3 h4
      by_contra hne'
      exact h1 ⟨endDirection_mem_range ((h2 _ hsD).1 hi).2 h4
        (mem_alphaSet_of_isSheet (hscn n) hR1 ((h3 i₀).1 i) hsR), hne'⟩
    have hex : ∀ j i, ∀ᶠ n in atTop, Sh j i 0 ∈ E →
        ∃ s : ℝ, |s| ≤ a / 2 ∧ Shn n j i s ∈ En n := fun j i => by
      by_cases hji : Sh j i 0 ∈ E
      · exact (hA.toIsApproximationOn.eventually_exists_puncture hV hJ hR hR1 (hSh j i) hji
          (hlabLv ⟨_, hji⟩).2 (hShn.mono fun n hn => (hn j).1 i) (hlimS j i) (half_pos ha)).mono
            fun n ⟨s, h1, _, h2⟩ _ => ⟨s, h1, h2⟩
      · exact .of_forall fun n h => absurd h hji
    have hdirs : ∀ i, ∀ᶠ n in atTop, Sh i₀ i 0 ∈ E →
        endDirection H.1 (un n (Shn n i₀ i ((-a : ℝ) : ℂ))) =
          Complex.exp ((H.angle (pt (Sh i₀ i 0)) : ℂ) * Complex.I) ∧
        endDirection H.1 (un n (Shn n i₀ i (a : ℂ))) =
          Complex.exp ((H.angle (tp (Sh i₀ i 0)) : ℂ) * Complex.I) := fun i => by
      by_cases hi : Sh i₀ i 0 ∈ E
      · filter_upwards [hdir i (-a) hi (by rw [abs_neg, abs_of_pos ha]),
          hdir i a hi (abs_of_pos ha)] with n h1 h2 _
        exact ⟨by simpa [ha] using h1, by simpa [ha.not_gt] using h2⟩
      · exact .of_forall fun n h => absurd h hi
    filter_upwards [hShn, eventually_height_near hlim hpts htop hbot ha,
      Metric.tendsto_nhds.1 hlevel a ha,
      eventually_all.2 fun j => eventually_all.2 fun i => hradn j i,
      eventually_all.2 fun j => eventually_all.2 fun i => hex j i, eventually_all.2 hdirs]
      with n hsh hnear hl₀a hrn hexn hdn
    replace hl₀a : |tn n l₀ - t i₀| < a := by simpa only [Real.dist_eq] using hl₀a
    -- the levels of the late curve lie near those of the limit
    have hclose : ∀ i', ∃ j, |tn n i' - t j| < a := fun i' => by
      obtain ⟨c, hcl⟩ := (hcn n).nonempty_chords _ (List.getElem_mem (l := ρs) i'.2)
      obtain ⟨q, hq, hqv, -⟩ := (hiff n i' c).1 hcl
      exact hnear _ (hheight n q hq _ hqv)
    choose f hf using hclose
    have huniq : ∀ i' j, |tn n i' - t j| < 3 * a → f i' = j := fun i' j h => by
      by_contra hne
      have h1 := hgap _ _ hne
      have h2 := abs_sub_le (t (f i')) (tn n i') (t j)
      rw [abs_sub_comm (t (f i')) (tn n i')] at h2
      linarith [hf i']
    have hfm : Monotone f := fun i' i'' hii => by
      by_contra hlt
      rw [not_le] at hlt
      have h1 := (abs_lt.1 (hf i')).1
      have h2 := (abs_lt.1 (hf i'')).2
      have h3 := (htn n).monotone hii
      have h4 := hgap _ _ hlt.ne
      rw [abs_sub_comm, abs_of_pos (sub_pos.2 (ht hlt))] at h4
      linarith
    have hat : ∀ j i, ∀ s : ℝ, |s| < R → Shn n j i s ∈ En n → ∀ hq' : Shn n j i s ∈ En n,
        tn n (lab n ⟨_, hq'⟩).1 = t j + s := fun j i s hs _ hq' => by
      have h := ((hlabv n ⟨_, hq'⟩).1).symm.trans
        ((((hsh j).1 i).lifts _ (hreal s hs)).2.trans (heast _ _))
      simpa using congrArg Complex.im h
    have hfs : Function.Surjective f := fun j => by
      obtain ⟨i, hi⟩ := hsheetE j
      obtain ⟨s, hs, hse⟩ := hexn j i hi
      refine ⟨(lab n ⟨_, hse⟩).1, huniq _ _ ?_⟩
      rw [hat j i s (by linarith) hse hse, add_sub_cancel_left]
      linarith
    have hfl : f l₀ = i₀ := huniq _ _ (by linarith)
    have hfl' : (f l₀ : ℕ) = l := by rw [hfl]
    have hlen' : ∀ i' : Fin ρs.length, (f i' : ℕ) ≤ i' ∧ (i' : ℕ) ≤ f i' + 1 := fun i' => by
      have hpos : 0 < ρs.length := by omega
      have hbot : (f ⟨0, hpos⟩ : ℕ) = 0 := by
        obtain ⟨a', ha'⟩ := hfs ⟨0, by omega⟩
        have : (f ⟨0, hpos⟩ : ℕ) ≤ f a' := hfm (Nat.zero_le _)
        rw [ha'] at this
        exact Nat.le_zero.1 this
      have htop : (f ⟨ρs.length - 1, by omega⟩ : ℕ) = L.length - 1 := by
        obtain ⟨a', ha'⟩ := hfs ⟨L.length - 1, by omega⟩
        have h1 : (f a' : ℕ) ≤ f ⟨ρs.length - 1, by omega⟩ :=
          hfm (Nat.le_sub_one_of_lt a'.2)
        rw [ha'] at h1
        have h2 := (f ⟨ρs.length - 1, by omega⟩).2
        simp only at h1
        omega
      have h1 := val_le_of_monotone hfm hfs
        (show (⟨0, hpos⟩ : Fin ρs.length) ≤ i' from Nat.zero_le _)
      have h2 := val_le_of_monotone hfm hfs
        (show i' ≤ ⟨ρs.length - 1, by omega⟩ from Nat.le_sub_one_of_lt i'.2)
      simp only at h1 h2
      have := i'.2
      omega
    -- the sheets of the level
    set s₀ := tn n l₀ - t i₀
    set s₁ := tn n l₁ - t i₀
    have hs₀₁ : s₀ < s₁ := sub_lt_sub_right (htn n (show l₀ < l₁ from Nat.lt_succ_self l)) _
    have hlv : ∀ i, Sh i₀ i 0 ∈ E →
        (Shn n i₀ i (s₀ : ℂ) ∈ En n ↔ pt (Sh i₀ i 0) ≠ md (Sh i₀ i 0)) ∧
        (md (Sh i₀ i 0) ≠ tp (Sh i₀ i 0) → |s₁| < a) ∧
        (|s₁| < a → (Shn n i₀ i (s₁ : ℂ) ∈ En n ↔ md (Sh i₀ i 0) ≠ tp (Sh i₀ i 0))) := by
      intro i hi
      set q := Sh i₀ i 0
      have hq : q ∈ S.level := hlev i hi
      have h2a : 2 * a < R := by linarith
      have hsheet := ((hsh i₀).1 i).mono h2a.le
      have hsub : ball (0 : ℂ) (2 * a) ⊆ ball 0 (rad i₀ i) :=
        ball_subset_ball (by linarith [harad i₀ i])
      let cn : ℝ → Fin (4 * k) × Fin (4 * k) := fun s =>
        if h : Shn n i₀ i s ∈ En n then (lab n ⟨_, h⟩).2 else (pt q, tp q)
      obtain ⟨Q, θ, g, hQ, hlog⟩ := IsSheet.exists_log hsheet (hscn n).toIsCurveData (by linarith)
        (fun s hs b hb e => (hJ.2 s hs).2 b hb e)
        (fun ζ hζ => (hrn i₀ i ζ ⟨hsub hζ.1, hζ.2⟩).1 hi) (c := cn)
        fun s _ hse => by simp only [cn, dif_pos hse]; exact (hlabv n ⟨_, hse⟩).2
      have hQ' : ∀ s ∈ Q, |s| < a ∧
          ((s = s₀ ∧ cn s ∈ ρs[l]) ∨ (s = s₁ ∧ cn s ∈ ρs[l + 1])) := by
        intro s hs
        obtain ⟨hs2, hse⟩ := (hQ s).1 hs
        have hts := hat i₀ i s (hs2.trans h2a) hse hse
        have hmem := hlab n ⟨_, hse⟩
        simp only [cn, dif_pos hse]
        generalize lab n ⟨_, hse⟩ = e at hts hmem ⊢
        have hfe : f e.1 = i₀ := huniq _ _ (by rw [hts, add_sub_cancel_left]; linarith)
        refine ⟨by have := hf e.1; rwa [hfe, hts, add_sub_cancel_left] at this, ?_⟩
        obtain ⟨h1, h2⟩ := hlen' e.1
        rw [hfe] at h1 h2
        simp only [i₀] at h1 h2
        by_cases he : (e.1 : ℕ) = l
        · refine .inl ⟨?_, by simpa [he] using hmem⟩
          rw [show e.1 = l₀ from Fin.ext he] at hts
          simp only [s₀]; linarith
        · have he' : (e.1 : ℕ) = l + 1 := by omega
          refine .inr ⟨?_, by simpa [he'] using hmem⟩
          rw [show e.1 = l₁ from Fin.ext he'] at hts
          simp only [s₁]; linarith
      have hQ0 : Shn n i₀ i (s₀ : ℂ) ∈ En n ↔ s₀ ∈ Q := by
        rw [hQ]; exact (and_iff_right (by linarith)).symm
      obtain ⟨q₀, hq₀, q₁, hq₁, hord', hfirst, hlast⟩ := hlog.exists_extreme_chords (b := a)
        (by rw [abs_of_pos ha]; linarith) (fun s hs => (hQ' s hs).1)
        (hS.endDirection_edge hq (show |S.radius / 2| < S.radius by
          rw [abs_of_pos (half_pos (S.isMergeDisc hq).radius.1)]
          exact half_lt_self (S.isMergeDisc hq).radius.1)
          (half_pos (S.isMergeDisc hq).radius.1).ne').1
        (hdn i hi).1 (hdn i hi).2
      have hlo : ∀ s ∈ Q, s = s₀ → (cn s).1 = pt q → pt q ≠ md q ∧ (cn s).2 = md q :=
        fun s hs h0 h1 => by
          obtain ⟨hsa, ⟨-, he⟩ | ⟨e, -⟩⟩ := hQ' s hs
          · obtain ⟨q', hq', hne, heq⟩ := (hS.lower _).1 he
            obtain rfl : q' = q := hS.apart.1 hq' hq
              (congrArg Z.matching ((congrArg Prod.fst heq).trans h1))
            exact ⟨hne, (congrArg Prod.snd heq).symm⟩
          · linarith
      have hhi : ∀ s ∈ Q, s = s₁ → (cn s).2 = tp q → md q ≠ tp q ∧ (cn s).1 = md q :=
        fun s hs h0 h1 => by
          obtain ⟨hsa, ⟨e, -⟩ | ⟨-, he⟩⟩ := hQ' s hs
          · linarith
          · obtain ⟨q', hq', hne, heq⟩ := (hS.upper _).1 he
            obtain rfl : q' = q := hS.apart.2.2 hq' hq
              (congrArg Z.matching ((congrArg Prod.snd heq).trans h1))
            exact ⟨hne, (congrArg Prod.fst heq).symm⟩
      have hkind : ∀ s ∈ Q, s = s₀ ∨ s = s₁ := fun s hs =>
        (hQ' s hs).2.imp And.left And.left
      have hlower : s₀ ∈ Q ↔ pt q ≠ md q := by
        refine ⟨fun h0 => ?_, fun hne => by_contra fun h0 => ?_⟩
        · have e₀ : q₀ = s₀ := (hkind q₀ hq₀).resolve_right fun e => by
            linarith [(hord' _ h0).1]
          exact (hlo q₀ hq₀ e₀ hfirst).1
        · have hall : ∀ s ∈ Q, s = s₁ := fun s hs =>
            (hkind s hs).resolve_left fun e => h0 (e ▸ hs)
          have he := (hhi q₁ hq₁ (hall q₁ hq₁) hlast).2
          rw [hall q₁ hq₁, ← hall q₀ hq₀, hfirst] at he
          exact hne he
      have hupper : s₁ ∈ Q ↔ md q ≠ tp q := by
        refine ⟨fun h1 => ?_, fun hne => by_contra fun h1 => ?_⟩
        · have e₁ : q₁ = s₁ := (hkind q₁ hq₁).resolve_left fun e => by
            linarith [(hord' _ h1).2]
          exact (hhi q₁ hq₁ e₁ hlast).1
        · have hall : ∀ s ∈ Q, s = s₀ := fun s hs =>
            (hkind s hs).resolve_right fun e => h1 (e ▸ hs)
          have he := (hlo q₀ hq₀ (hall q₀ hq₀) hfirst).2
          rw [hall q₀ hq₀, ← hall q₁ hq₁, hlast] at he
          exact hne he.symm
      refine ⟨hQ0.trans hlower, fun hne => (hQ' _ (hupper.2 hne)).1, fun hda => ?_⟩
      rw [← hupper, hQ]
      exact (and_iff_right (by linarith)).symm
    -- the upper level joins
    have hl₁a : |s₁| < a := by
      obtain ⟨e, he⟩ := (hcn n).nonempty_chords _ (List.getElem_mem (l := ρs) hl)
      obtain ⟨q, hq, hne, -⟩ := (hS.upper e).1 he
      obtain ⟨i, rfl, hi⟩ := hlev' q hq
      exact (hlv i hi).2.1 hne
    have hfl₁ : (f l₁ : ℕ) = l := by
      rw [huniq l₁ i₀ (by linarith)]
    have hfold : ∀ i' : Fin ρs.length, (f i' : ℕ) = if (i' : ℕ) ≤ l then (i' : ℕ) else i' - 1 :=
      fun i' => by
      obtain ⟨h1, h2⟩ := hlen' i'
      split_ifs with hi'
      · have := val_le_of_monotone hfm hfs (show i' ≤ l₀ from hi')
        simp only [hfl', l₀] at this
        omega
      · have := val_le_of_monotone hfm hfs (show l₁ ≤ i' from Nat.succ_le_of_lt (not_le.1 hi'))
        simp only [hfl₁, l₁] at this
        omega
    have hfup : ∀ j, f (up j) = j := fun j => Fin.ext (by
      rw [hfold]; simp only [hup]; split_ifs <;> omega)
    have hupf : ∀ i', f i' ≠ i₀ → i' = up (f i') := fun i' hne => by
      have hne' : (f i' : ℕ) ≠ l := fun h => hne (Fin.ext h)
      refine Fin.ext ?_
      simp only [hup]
      have h := hfold i'
      split_ifs at h ⊢ <;> omega
    have hδa : ∀ j, |δ n j| < a := fun j => by
      have := hf (up j)
      rwa [hfup j] at this
    have he₀ : (![0, d n] : Fin 2 → ℝ) 0 + δ n i₀ = s₀ := (zero_add _).trans (hδl n)
    have he₁ : (![0, d n] : Fin 2 → ℝ) 1 + δ n i₀ = s₁ := by
      show d n + δ n i₀ = s₁
      rw [hδl]
      exact sub_add_sub_cancel _ _ _
    refine ⟨hδa, ?_, fun q' => ⟨fun hq' => ?_, ?_⟩⟩
    · simp only [d]
      linarith [(abs_lt.1 hl₀a).1, (abs_lt.1 hl₁a).2]
    · -- a late puncture
      set i' := (lab n ⟨q', hq'⟩).1
      have hs : |tn n i' - t (f i')| < R := by linarith [hf i']
      have hp : vn n q' = eastPoint (t (f i')) ((tn n i' - t (f i') : ℝ) : ℂ) := by
        rw [heast, add_sub_cancel, (hlabv n ⟨q', hq'⟩).1]
      obtain ⟨i, hi⟩ : ∃ i, Shn n (f i') i ((tn n i' - t (f i') : ℝ) : ℂ) = q' := by
        obtain ⟨hfib, hline, -⟩ := (hscn n).fibre_bounds
        set c := eastPoint (t (f i')) ((tn n i' - t (f i') : ℝ) : ℂ)
        have hc1 : c.re = 1 := by simp [c]
        have heq : range (fun i => Shn n (f i') i ((tn n i' - t (f i') : ℝ) : ℂ)) =
            {p | p ∉ Pmn n ∪ Ppn n ∧ vn n p = c} := by
          refine eq_of_subset_of_ncard_le (range_subset_iff.2 fun i =>
            ((hsh (f i')).1 i).lifts _ (hreal _ hs)) (le_of_eq ?_) (hfib c (by simp [hc1])).1
          rw [hline c (.inr hc1), ← image_univ,
            ncard_image_of_injective _ ((hsh (f i')).2 _ (hreal _ hs)), ncard_univ, Nat.card_fin]
        exact heq.ge ⟨fun h => disjoint_left.1 (hscn n).punctures.2.2.2 h hq', hp⟩
      have hsmall : ((tn n i' - t (f i') : ℝ) : ℂ) ∈
          ball (0 : ℂ) (rad (f i') i) ∩ {ζ : ℂ | 0 ≤ ζ.im} :=
        ofReal_mem_halfDisc (by linarith [hf i', harad (f i') i])
      have hiE : Sh (f i') i 0 ∈ E := by_contra fun h => (hrn _ i _ hsmall).2 h
        (((hscn n).eq_puncture_iff _).2 (hi ▸ hq'))
      by_cases hj : f i' = i₀
      · rw [hj] at hi hiE hs
        refine .inr ⟨i, hiE, ?_⟩
        obtain ⟨hl0, -, hl1⟩ := hlv i hiE
        obtain ⟨hx0, hx1⟩ := hS.exps_ne_zero_iff (hlev i hiE)
        have hval : (f i' : ℕ) = l := by rw [hj]
        have h := hfold i'
        by_cases he : (i' : ℕ) = l
        · rw [show i' = l₀ from Fin.ext he] at hi
          exact ⟨0, hx0.2 (hl0.1 (hi ▸ hq')), by rw [he₀]; exact hi⟩
        · have he' : i' = l₁ := Fin.ext (by simp only [l₁]; split_ifs at h <;> omega)
          rw [he'] at hi
          exact ⟨1, hx1.2 ((hl1 hl₁a).1 (hi ▸ hq')), by rw [he₁]; exact hi⟩
      · refine .inl ⟨f i', i, hj, hiE, ?_⟩
        simpa only [δ, ← hupf i' hj] using hi
    · rintro (⟨j, i, hj, hi, rfl⟩ | ⟨i, hi, e, he, rfl⟩)
      · obtain ⟨s, hs, hse⟩ := hexn j i hi
        have hts := hat j i s (by linarith) hse hse
        generalize lab n ⟨_, hse⟩ = e at hts
        have hfe : f e.1 = j := huniq _ _ (by rw [hts, add_sub_cancel_left]; linarith)
        have hup' := hupf e.1 (by rwa [hfe])
        rw [hfe] at hup'
        rw [show δ n j = s by simp only [δ, ← hup', hts]; ring]
        exact hse
      · obtain ⟨hl0, -, hl1⟩ := hlv i hi
        obtain ⟨hx0, hx1⟩ := hS.exps_ne_zero_iff (hlev i hi)
        obtain rfl | rfl : e = 0 ∨ e = 1 := (by decide : ∀ e : Fin 2, e = 0 ∨ e = 1) e
        · rw [he₀]; exact hl0.2 (hx0.1 he)
        · rw [he₁]; exact (hl1 hl₁a).2 (hx1.1 he)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_pi_nhds.2 fun j => Metric.tendsto_nhds.2 fun ε hε =>
    (hkey (min ε a₀) (lt_min hε ha₀) (min_le_right _ _)).mono fun n hn => by
      simpa [Real.dist_eq] using (hn.1 j).trans_le (min_le_left _ _)
  have hdlim : Tendsto d atTop (𝓝 0) := Metric.tendsto_nhds.2 fun ε hε =>
    (hkey (min (ε / 2) a₀) (lt_min (half_pos hε) ha₀) (min_le_right _ _)).mono fun n hn => by
      rw [Real.dist_eq, sub_zero, abs_of_pos (hd0 n)]
      linarith [hn.2.1, min_le_left (ε / 2) a₀]
  -- the lifts on the pieces
  obtain ⟨K', Ψ', hK'c, hK's, hK'p, hΨ', hval⟩ := hA.toIsApproximationOn.exists_pieces_of_selected
    hcentre hsep hR hR1' hRbump hSh hShi (sel := univ)
    (hShn.mono fun n hn j => ⟨fun i _ => (hn j).1 i, fun ζ hζ => ((hn j).2 ζ hζ).injOn⟩)
    (fun j i _ => hlimS j i) hδ hbb
  obtain ⟨K, Ψ, hK, hK'K, hKc, hΨ, heq⟩ :=
    hA.exists_lifts_of_pieces hr hbb hδ hΨb hlimb hK'c (fun p hp => (hK'p p hp).2.1) hΨ'
  have hmemK : ∀ j i, ∀ s : ℝ, |s| ≤ R / 2 → Sh j i s ∈ K' ∧
      ∀ n, Ψ n (Sh j i s) = Shn n j i ((s + δ n j : ℝ) : ℂ) := fun j i s hs => by
    have hmem : (s : ℂ) ∈ closedBall (0 : ℂ) (R / 2) ∩ {ζ : ℂ | 0 ≤ ζ.im} :=
      ⟨by simpa using hs, show (0 : ℝ) ≤ (s : ℂ).im by simp⟩
    have hin : Sh j i s ∈ K' := (hK's j i (mem_univ _)).2 ⟨_, hmem, rfl⟩
    refine ⟨hin, fun n => ?_⟩
    rw [heq n hin, hval n j i (mem_univ _) _ hmem, Complex.ofReal_add]
  have hKE : ∀ q ∈ E, K ∈ 𝓝 q := fun q hq => by
    obtain ⟨j, i, rfl⟩ := hEsheet q hq
    exact mem_of_superset (hK's j i (mem_univ _)).1 hK'K
  have hpoint : ∀ n, d n < 2 * a₀ → ∀ i, Sh i₀ i 0 ∈ E → ∀ e : Fin 2,
      chartPoint (M.cover.chart (S.chart (Sh i₀ i 0))) (1, t i₀ + (![0, d n] : Fin 2 → ℝ) e) ∈ K ∧
        Ψ n (chartPoint (M.cover.chart (S.chart (Sh i₀ i 0)))
          (1, t i₀ + (![0, d n] : Fin 2 → ℝ) e)) =
            Shn n i₀ i (((![0, d n] : Fin 2 → ℝ) e + δ n i₀ : ℝ) : ℂ) := by
    intro n hn i hi e
    have hsmall : |(![0, d n] : Fin 2 → ℝ) e| < 2 * a₀ := by
      obtain rfl | rfl : e = 0 ∨ e = 1 := (by decide : ∀ e : Fin 2, e = 0 ∨ e = 1) e
      · simpa using ha₀
      · simpa [abs_of_pos (hd0 n)] using hn
    obtain ⟨h1, h2⟩ := hmemK i₀ i _ (show |(![0, d n] : Fin 2 → ℝ) e| ≤ R / 2 by linarith)
    simp only [(hedgeS i hi _ (show |(![0, d n] : Fin 2 → ℝ) e| < redge i by
      linarith [haedge i])).2]
    exact ⟨hK'K h1, h2 n⟩
  have hΨE : ∀ᶠ n in atTop, S.splitEast ![0, d n] ⊆ K ∧ Ψ n '' S.splitEast ![0, d n] = En n := by
    filter_upwards [hkey a₀ ha₀ le_rfl] with n ⟨_, hda, hEn⟩
    have hold : ∀ j i, Ψ n (Sh j i 0) = Shn n j i (δ n j) := fun j i => by
      simpa using (hmemK j i 0 (by rw [abs_zero]; linarith)).2 n
    refine ⟨?_, ?_⟩
    · rintro z (⟨hz, -⟩ | ⟨q, hq, e, -, rfl⟩)
      · exact mem_of_mem_nhds (hKE z hz)
      · obtain ⟨i, rfl, hi⟩ := hlev' q hq
        exact (hpoint n hda i hi e).1
    ext q'
    constructor
    · rintro ⟨z, ⟨hz, hzl⟩ | ⟨q, hq, e, he, rfl⟩, rfl⟩
      · obtain ⟨j, i, rfl⟩ := hEsheet z hz
        exact (hEn _).2 (.inl ⟨j, i, fun h => hzl (by rw [h]; exact hlev i (h ▸ hz)), hz,
          (hold j i).symm⟩)
      · obtain ⟨i, rfl, hi⟩ := hlev' q hq
        exact (hEn _).2 (.inr ⟨i, hi, e, he, (hpoint n hda i hi e).2.symm⟩)
    · intro hq'
      rcases (hEn q').1 hq' with ⟨j, i, hj, hi, rfl⟩ | ⟨i, hi, e, he, rfl⟩
      · exact ⟨_, .inl ⟨hi, fun h => hj (hjeq ((hv0 j i).symm.trans h.2))⟩, hold j i⟩
      · exact ⟨_, .inr ⟨_, hlev i hi, e, he, rfl⟩, (hpoint n hda i hi e).2⟩
  obtain ⟨Φ, hΦ, hlimΦ⟩ := hA.toIsApproximationOn.exists_homeomorphs (hbb.prodMk_nhds hδ) hK
    (S := E ∪ range fun i => (M.data.disc i).symm 0)
    (fun q hq => hq.elim (hKE q) fun ⟨i, hi⟩ => hi ▸ hKc i) (fun i => .inr (mem_range_self i))
    (fun q hq p hf hu => (eq_of_completion_eq hc hu.symm hf.symm fun h => hq (.inl h)).symm) hΨ
    (F := fun n => S.splitEast ![0, d n]) hΨE
  refine ⟨_, d, Φ, hbb.prodMk_nhds hδ, hdlim, fun n q hq hv c hch => (hiff n l₀ c).2
    ⟨q, hq, hv.trans ?_, hch⟩, hΦ.mono fun n hn => ⟨hd0 n, hn⟩, hlimΦ⟩
  rw [show t i₀ + δ n i₀ = tn n l₀ by rw [hδl]; ring]

end LevelSplit

end East

end BorderedFloer.Isotopy
