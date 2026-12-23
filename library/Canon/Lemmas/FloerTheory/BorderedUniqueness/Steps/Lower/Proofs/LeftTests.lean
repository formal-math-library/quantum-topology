/-
Lemmas only: test points of the regions of a left generator in a slide.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Exclusion.Proofs.FarPoints
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.GeneratorSplit
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.LeftDifference
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.LeftSlide
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.LeftTestPoints
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.LeftWaveDiscs
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.MiddleAdmissible
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.UnitsPair

/-!
# Test points of the regions of a left generator

In each half of a slide the left triangle classes of index at most zero through the zeros at the
top agree with the class of the small regions at their second vertex: they have no jumps across
the other arc, as they vanish outside the two places, so in the bands of the left circles they
differ by periodic classes, which fixed points of these bands exclude, and by a disc of the first
family and the upper circles, which is trivial as the left piece is nice.  These points with
representatives of the regions in the left place detect the classes and the discs of the pairs.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.eventually_exists_leftTests`: the test points.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open BorderedFloer BorderedFloer.Gluing
open Manifold3 (circleSet)
open FloerAnalysis.Isotopy (IsBand IsBandFamily bandCurve wave abs_wave_le topAngle waveArg)
open FarFloer.Based hiding MultiDiagram
open FarFloer.Based.Isotopy (IsDiagramFamily isDiagramFamily_upper)
open FloerTheory.BorderedUniqueness.Cap
open FloerTheory.BorderedUniqueness.Glue (fixedSide)
open FloerTheory.BorderedMoves (AlphaCurves BetaCurves)
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- A zero on a core is one of the two. -/
theorem eq_zero_or_pi_of_sin_eq_zero {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {G : ℝ × ℝ → S} (hG : IsBand G) {u : ℝ} (hu : Real.sin u = 0) :
    G (u, 0) = G (0, 0) ∨ G (u, 0) = G (π, 0) := by
  have hper : Periodic (fun t => G (t, (0 : ℝ))) (2 * π) := fun t => hG.periodic t 0
  obtain ⟨n, rfl⟩ := Real.sin_eq_zero_iff.1 hu
  obtain ⟨m, rfl⟩ | ⟨m, rfl⟩ := Int.even_or_odd n
  · refine Or.inl ?_
    have h := hper.int_mul m 0
    rw [zero_add] at h
    rw [show ((m + m : ℤ) : ℝ) * π = (m : ℝ) * (2 * π) by push_cast; ring]
    exact h
  · refine Or.inr ?_
    rw [show ((2 * m + 1 : ℤ) : ℝ) * π = π + (m : ℝ) * (2 * π) by push_cast; ring]
    exact hper.int_mul m π

variable {Q : Set (GluedSurface L H)} {G : Fin (L.genus + H.genus) → ℝ × ℝ → GluedSurface L H}
  {s j : Fin (L.genus + H.genus)} {ψ : ℝ × ℝ → GluedSurface L H} {u₀ w₀ δ : ℝ}

/-- **Test points of the regions of a left generator**: left classes of index at most zero from
their first two vertices are those of the regions, and left discs zero there are constant. -/
theorem eventually_exists_leftTests (hS : IsSlideSetting L H Q G s j ψ u₀ w₀ δ)
    (hN : IsNiceBordered L) (i : Fin 2) {ρ κ : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ)
    {U V : Set (GluedSurface L H)} (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (hLU : leftBandCore L H G i ρ κ ⊆ U) (hRV : rightBandCore L H G i ρ κ ⊆ V)
    (hbase : gluedBasepoint L H ∉ U ∪ V) :
    EventuallyHalved L H Q G s j ψ u₀ w₀ fun A hx τ =>
    ∀ (b b' : Fin (L.genus + H.genus) → Circle → GluedSurface L H) (z₀ : ℝ),
      (b = bandCurve G (τ, 0) ∧ b' = slidLower A hx ∧ z₀ = π ∨
        b = (gluedBased L H).lower ∧ b' = bandCurve G (τ, 0) ∧ z₀ = 0) →
    ∀ (_ : IsLowerTriple b b') (σ : Equiv.Perm (Fin L.genus))
      (S E : Fin L.genus → Set (GluedSurface L H)) (Φ : Fin L.genus → GluedSurface L H → ℂ)
      (Ψ : Fin L.genus → ℂ → GluedSurface L H)
      (φ : Fin L.genus → OpenPartialHomeomorph (GluedSurface L H) ℂ),
      (∀ l, HS.IsTranslateRegion (circleSet (leftUpper L H)) (leftUpper L H (σ l))
        (leftSelect b i l) (leftSelect b' i l) (S l) (E l) (Φ l) (Ψ l) (φ l)) →
      Pairwise (onFun Disjoint S) → (∀ l, S l ⊆ leftBandCore L H G i ρ κ) →
      (∀ l, ∀ p ∈ S l, p ∈ circleSet (leftSelect b i) ∪ circleSet (leftSelect b' i) →
        p ∈ range (leftSelect b i l) ∪ range (leftSelect b' i l)) →
      (∀ l, Ψ l (-1) = G (pieceLower L H i (.inl l)) (z₀, 0)) →
    ∀ {X : Set (GluedSurface L H)}, interior X = ∅ →
    ∃ O : Set (GluedSurface L H), O.Finite ∧ O ⊆ U ∧ (∀ l, Disjoint (S l) O) ∧
      Disjoint O (X ∪ (circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper)) ∧
      (∀ (vL : SymmetricProductSpace (GluedSurface L H) L.genus)
        (χ : TriangleClass (torus (range ∘ leftSelect b i)) (torus (range ∘ leftSelect b' i))
          (torus (range ∘ leftUpper L H)) (SymmetricProductSpace.mk fun l => Ψ l (-1))
          (SymmetricProductSpace.mk fun l => Ψ l Complex.I) vL) (ν : ℤ),
        IsTriangleIndex (range ∘ leftSelect b i) (range ∘ leftSelect b' i)
          (range ∘ leftUpper L H) χ ν → ν ≤ 0 →
        (∀ q ∈ O, ∀ n, IsTriangleMultiplicity q χ n → 0 ≤ n) →
        (∀ q : GluedSurface L H, q ∉ U ∪ V →
          q ∉ circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper →
          IsTriangleMultiplicity q χ 0) →
        vL = SymmetricProductSpace.mk (fun l => Ψ l (-Complex.I)) ∧
          ∀ q ∈ U, (∀ l, q ∉ S l) →
            q ∉ circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper →
            IsTriangleMultiplicity q χ 0) ∧
      ∀ (k : Fin 3) (P P' : Fin L.genus → Circle → GluedSurface L H),
        (P, P') = (![(leftSelect b i, leftSelect b' i), (leftSelect b' i, leftUpper L H),
          (leftSelect b i, leftUpper L H)] k :
          (Fin L.genus → Circle → GluedSurface L H) × _) →
        ∀ g g', g ∈ torus (range ∘ P) ∩ torus (range ∘ P') →
          g' ∈ torus (range ∘ P) ∩ torus (range ∘ P') →
        ∀ φ' : WhitneyClass (torus (range ∘ P)) (torus (range ∘ P')) g g',
          (∀ q : GluedSurface L H, q ∈ O ∨ q ∉ U ∪ V →
            q ∉ circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper →
            HasClassMultiplicity SymmetricProductSpace.mk (range ∘ P) (range ∘ P') q φ' 0) →
          ∀ u ∈ moduliSpace 𝓘(ℝ, Fin L.genus → ℂ)
            (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface L.genus))
            (torus (range ∘ P)) (torus (range ∘ P')) g g' φ', ∀ z z', u z = u z' := by
  classical
  have hT := isOfType_gluedSurface L H
  have := hT.compactSpace
  have := hT.connectedSpace
  have hG := hS.bands.bands
  set k : Fin L.genus → Fin (L.genus + H.genus) := fun l => pieceLower L H i (.inl l) with hk
  have hkinj : Injective k := fun l m h => Sum.inl_injective ((pieceLower L H i).injective h)
  set aR := arcPlace L H (Fin.rev i) with haR
  set alph : Fin L.genus → Prop := fun l => ∃ a, lowerIndex L H (k l) = Sum.inl (Sum.inl a)
    with halph
  have hkind : ∀ l, k l = aR ∨ alph l := fun l => pieceLower_inl i l
  have hlow : ∀ q, range ((gluedBased L H).lower q) = range fun t => G q (t, 0) :=
    fun q => (hS.bands.core q).symm
  have hleftlow : leftSelect (gluedBased L H).lower i = leftLower L H i :=
    funext fun l => congrArg (lowerCircle L H) ((lowerIndex L H).apply_symm_apply _)
  have hlcore : leftCore L H ⊆ U := fun p hp => hLU (Or.inl hp)
  have hupl : ∀ m, range (leftUpper L H m) ⊆ leftCore L H :=
    fun m p hp => (upper_subset_cores L H i).2 m hp
  have hUfix : ∀ p ∈ U, p ∈ fixedSide L H := fun p hp =>
    mem_fixedSide_of_notMem_interior fun h =>
      disjoint_left.1 hUV hp (hRV (Or.inl (interior_subset h)))
  have hfix : ∀ p ∈ leftCore L H, p ∈ fixedSide L H := fun p hp => hUfix p (hlcore hp)
  obtain ⟨r₀, hr₀, hstrip⟩ := hS.bands.exists_leftStrip (L := L) (H := H)
  have harcU : ∀ u ∈ ({0, π} : Set ℝ), G aR (u, 0) ∈ U := fun u hu =>
    hLU (Or.inr ⟨(u, 0), ⟨by rcases hu with rfl | rfl <;> constructor <;> linarith [Real.pi_pos],
      by constructor <;> linarith⟩, rfl⟩)
  have hzeroU : ∀ l u, Real.sin u = 0 → G (k l) (u, 0) ∈ U := fun l u hu => by
    rcases hkind l with he | ⟨a, ha⟩
    · rw [he]
      rcases eq_zero_or_pi_of_sin_eq_zero (hG.isBand aR) hu with h | h <;> rw [h]
      exacts [harcU 0 (Or.inl rfl), harcU π (Or.inr rfl)]
    · exact hlcore (interior_subset (hstrip _ a ha u 0 (by simpa using hr₀.le)))
  have hUne : U.Nonempty := ⟨_, harcU 0 (Or.inl rfl)⟩
  have hzeroUp : ∀ q u, Real.sin u = 0 → G q (u, 0) ∉ circleSet (gluedBased L H).upper :=
    fun q u hu => by
      rcases eq_zero_or_pi_of_sin_eq_zero (hG.isBand q) hu with h | h <;> rw [h]
      exacts [(hS.zeros q).1, (hS.zeros q).2]
  have hupf := (leftBased L H i).isCurveFamily_upper
  have hclosed : ∀ {m : ℕ} {c : Fin m → Circle → GluedSurface L H}, IsCurveFamily c →
      IsClosed (circleSet c) := fun hc => isClosed_iUnion_of_finite hc.isClosed_range
  have hdense : ∀ {m : ℕ} {c : Fin m → Circle → GluedSurface L H}, IsCurveFamily c →
      interior (circleSet c) = ∅ := fun hc =>
    interior_eq_empty_iff_dense_compl.2 (dense_compl_iUnion_range hc)
  have hlu : interior (circleSet (gluedBased L H).lower ∪ circleSet (gluedBased L H).upper) = ∅ :=
    (interior_union_isClosed_of_interior_empty (hclosed (gluedBased L H).isCurveFamily_lower)
      (hdense (gluedBased L H).isCurveFamily_upper)).trans
      (hdense (gluedBased L H).isCurveFamily_lower)
  -- one point in each region of the left circles
  obtain ⟨F, hF, hFU, -, hFreps⟩ := exists_pair_reps (U := U)
    (Z := circleSet (gluedBased L H).lower ∪ circleSet (gluedBased L H).upper)
    (leftBased L H i).isCurveFamily_lower hupf (leftBased L H i).crosses hU hUne
    (fun p hp => by
      obtain ⟨m, hm⟩ := mem_iUnion.1 hp.2
      exact hlcore (hupl m hm))
    (fun l => ⟨G (k l) (0, 0), by
      show _ ∈ range (leftLower L H i l)
      rw [← hleftlow]
      exact (hlow (k l)).symm.subset ⟨0, rfl⟩, hzeroU l 0 Real.sin_zero⟩)
    (fun m => ⟨leftUpper L H m 1, ⟨1, rfl⟩, hlcore (hupl m ⟨1, rfl⟩)⟩) hlu
  -- thin bands of the left circles
  obtain ⟨r, ⟨hrF, hr0'⟩, hr⟩ := (((hF.eventually_all.2 fun q hq => eventually_forall_strip_ne hG
    (q := q) fun h => (hFU hq).2 (Or.inl (by
      obtain ⟨m, hm⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨m, ((hG.range_bandCurve_zero m).trans (hlow m).symm).subset hm⟩))).and
    ((eventually_le_nhds hr₀).filter_mono nhdsWithin_le_nhds)).and
    (Ioc_mem_nhdsGT one_pos)).exists
  have hscl : ∀ {y : ℝ}, |y| < 1 → |r * y| < r := fun hy => by
    rw [abs_mul, abs_of_pos hr.1]
    exact mul_lt_of_lt_one_right hr.1 hy
  set G₁ : Fin L.genus → ℝ × ℝ → GluedSurface L H := fun l q => G (k l) (q.1, r * q.2) with hG₁
  have hG₁f : IsBandFamily {gluedBasepoint L H} G₁ :=
    { isBand := fun l => Surgery.isBand_scale (hG.isBand (k l)) hr.1 hr.2
      eq_of_apply_eq := fun l m p q hp hq he => hkinj (hG.eq_of_apply_eq _ _ _ _
        ((hscl hp).trans_le hr.2) ((hscl hq).trans_le hr.2) he)
      notMem := fun l p hp he => hG.notMem (k l) (p.1, r * p.2) ((hscl hp).trans_le hr.2)
        (Or.inl he) }
  have hG₁b : ∀ t : ℝ, bandCurve G₁ (t / r, 0) = fun l => bandCurve G (t, 0) (k l) := fun t => by
    have h := bandCurve_scale (fun l => G (k l)) hr.1.ne' (t, 0)
    simp only [zero_div] at h
    exact h
  have hG₁0 : bandCurve G₁ 0 = fun l => bandCurve G 0 (k l) := by
    have h := hG₁b 0
    rwa [zero_div] at h
  have hr₁ : ∀ l, range (bandCurve G₁ 0 l) = range (leftLower L H i l) := fun l => by
    rw [hG₁0, ← hleftlow]
    exact (hG.range_bandCurve_zero (k l)).trans (hlow (k l)).symm
  have hoff₁ : ∀ l u, Real.sin u = 0 → G₁ l (u, 0) ∉ circleSet (leftUpper L H) :=
    fun l u hu h => hzeroUp (k l) u hu (circleSet_leftUpper_subset (by simpa [hG₁] using h))
  have hG₁pos : ∀ l, FloerAnalysis.Isotopy.IsPositiveAt (G₁ l) 0 := fun l =>
    isPositiveAt_straighten (hG.isBand (k l)) (hS.path.positive _) hr.1 (σ := Prod.fst)
      contDiff_fst (fun _ => rfl) fun _ _ => rfl
  obtain ⟨τj, hτj, hband⟩ := exists_band_jump_zero hG₁f hupf hoff₁
  obtain ⟨τw, hτw, hwd⟩ := exists_leftWave_discs hN hG₁f (mem_singleton _) hr₁ hoff₁ hFreps
    fun q hq l p hp => hrF q hq (k l) _ (hscl hp)
  -- the segment of the other arc
  obtain ⟨θa, θb, r₂, hθa, hθab, hθb, hr₂, hends, hseg⟩ :=
    exists_arcSegment hS i hρ hκ hV hUV hLU hRV
  have hlt : θa < θb := lt_of_le_of_ne hθab fun e => disjoint_left.1 hUV
    (hends 0 (by simpa using hr₂.1)).1 (e ▸ (hends 0 (by simpa using hr₂.1)).2)
  set θm := (θa + θb) / 2 with hθm
  obtain ⟨ν₀, N, hν₀, hregs⟩ := exists_leftRegions hS i
    (r₀ := min (θa - π) (2 * π - θb)) (lt_min (by linarith) (by linarith))
  unfold EventuallyHalved
  filter_upwards [hregs, Ioo_mem_nhdsGT hS.path.pos] with ε hεN hε
  filter_upwards [hεN, Ioo_mem_nhdsGT hS.path.pos] with η hηN hη
  intro A hx hc _
  have hslid : ∀ {q}, q ∈ fixedSide L H → ∀ m,
      q ∈ range (slidLower A hx m) ↔ q ∈ range fun u => G m (u, 0) :=
    fun hq m => mem_range_slid_iff hS hε.2 hη.2 hc hq m
  have hsleft : leftSelect (L := L) (H := H) (slidLower A hx) i =
      leftLower L (Glue.alphaDiagram A hx) i :=
    funext fun l => congrArg (lowerCircle L (Glue.alphaDiagram A hx))
      ((lowerIndex L H).apply_symm_apply _)
  have hsfam : IsCurveFamily (leftSelect (L := L) (H := H) (slidLower A hx) i) := by
    rw [hsleft]
    exact (leftBased L (Glue.alphaDiagram A hx) i).isCurveFamily_lower
  have hscr : Crosses (leftSelect (L := L) (H := H) (slidLower A hx) i) (leftUpper L H) := by
    rw [hsleft]
    exact (leftBased L (Glue.alphaDiagram A hx) i).crosses
  have hzS : ∀ l, G (k l) (0, 0) ∈ range (slidLower A hx (k l)) := fun l => by
    refine (hslid ?_ (k l)).2 ⟨0, rfl⟩
    rcases hkind l with he | ⟨a, ha⟩
    · rw [he]
      exact mem_fixedSide_of_notMem_interior fun h =>
        hS.bands.notMem_rightCore ⟨le_rfl, Real.pi_pos.le⟩ (Fin.rev i) (interior_subset h)
    · exact hfix _ (interior_subset (hstrip _ a ha 0 0 (by simpa using hr₀.le)))
  have hsc : IsClosed (circleSet (slidLower A hx)) :=
    isClosed_iUnion_of_finite fun q => (isCompact_range
      (hc.isSmoothEmbedding q).isEmbedding.continuous).isClosed
  have hsi : interior (circleSet (slidLower A hx)) = ∅ :=
    hdense (Diag.isCurveFamily_of_isSmoothEmbedding hc.isSmoothEmbedding hc.disjointCircles)
  obtain ⟨Fs, hFs, hFsU, -, hFsreps⟩ := exists_pair_reps (U := U)
    (Z := circleSet (slidLower A hx) ∪
      (circleSet (gluedBased L H).lower ∪ circleSet (gluedBased L H).upper))
    hsfam hupf hscr hU hUne
    (fun p hp => by
      obtain ⟨m, hm⟩ := mem_iUnion.1 hp.2
      exact hlcore (hupl m hm))
    (fun l => ⟨_, hzS l, hzeroU l 0 Real.sin_zero⟩)
    (fun m => ⟨leftUpper L H m 1, ⟨1, rfl⟩, hlcore (hupl m ⟨1, rfl⟩)⟩)
    ((interior_union_isClosed_of_interior_empty hsc hlu).trans hsi)
  have hF2 : ∀ q ∈ F ∪ Fs, q ∈ U ∧ q ∉ circleSet (gluedBased L H).lower ∧
      q ∉ circleSet (gluedBased L H).upper := fun q hq => hq.elim
    (fun h => ⟨(hFU h).1, fun h' => (hFU h).2 (Or.inl h'), fun h' => (hFU h).2 (Or.inr h')⟩)
    fun h => ⟨(hFsU h).1, fun h' => (hFsU h).2 (Or.inr (Or.inl h')),
      fun h' => (hFsU h).2 (Or.inr (Or.inr h'))⟩
  obtain ⟨ρf, hρff, hρf⟩ := (((hF.union hFs).eventually_all.2 fun q hq =>
    eventually_forall_strip_ne hG (q := q) fun h => (hF2 q hq).2.1 (by
      obtain ⟨m, hm⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨m, ((hG.range_bandCurve_zero m).trans (hlow m).symm).subset hm⟩)).and
    (Ioo_mem_nhdsGT one_pos)).exists
  filter_upwards [hηN _ hc, Ioo_mem_nhdsGT (show (0 : ℝ) <
      min (min η r₂) (min (min (ρf / 4) (r / 4))
      (min (r * (τj / 2)) (r * τw))) from lt_min (lt_min hη.1 hr₂.1) (lt_min
      (lt_min (div_pos hρf.1 (by norm_num)) (div_pos hr.1 (by norm_num)))
      (lt_min (mul_pos hr.1 (half_pos hτj.1)) (mul_pos hr.1 hτw))))] with τ hτN hτI
  obtain ⟨hτ0, hτ'⟩ := hτI
  simp only [lt_min_iff] at hτ'
  obtain ⟨⟨hτη, hτr₂⟩, ⟨hτρf, hτr⟩, hτj', hτw'⟩ := hτ'
  have hτ1 : τ < 1 := by linarith [hr.2]
  have h3τ1 : 3 * τ < 1 := by linarith [hr.2]
  have hsin : ∀ θ : ℝ, |τ * Real.sin θ| ≤ τ := fun θ => by
    rw [abs_mul, abs_of_pos hτ0]
    exact mul_le_of_le_one_right hτ0.le (Real.abs_sin_le_one θ)
  have hwr : ∀ q, range (bandCurve G (τ, 0) q) = range fun θ => G q (θ, τ * Real.sin θ) :=
    fun q => by simp [hG.range_bandCurve, wave]
  set t := τ / r with htdef
  have ht0 : 0 < t := div_pos hτ0 hr.1
  have htj : t < τj / 2 := by rw [htdef, div_lt_iff₀ hr.1]; linarith
  have htw : t < τw := by rw [htdef, div_lt_iff₀ hr.1]; linarith
  have hwsel : bandCurve G₁ (t, 0) = leftSelect (bandCurve G (τ, 0)) i := hG₁b τ
  intro b b' z₀ hcase h σ S E Φ Ψ φ hreg hdisj hSB hother hstart X hX
  have hfa : IsCurveFamily (leftSelect b i) :=
    Diag.isCurveFamily_of_isSmoothEmbedding (h.left_fst i).isSmoothEmbedding (h.left_fst i).disjoint
  have hfb : IsCurveFamily (leftSelect b' i) :=
    Diag.isCurveFamily_of_isSmoothEmbedding (h.left_snd i).isSmoothEmbedding (h.left_snd i).disjoint
  have hΨI : ∀ l, Ψ l Complex.I ∈ range (leftUpper L H (σ l)) ∩ range (leftSelect b' i l) :=
    fun l => by
      obtain ⟨_, _, _, _, _, _, hσa, hσc, -, -⟩ := (hreg l).directions
      have he : Complex.exp ((π / 2 : ℝ) * Complex.I) = Complex.I := by
        rw [Complex.ofReal_div, Complex.ofReal_ofNat]
        exact Complex.exp_pi_div_two_mul_I
      rw [← he]
      exact ⟨⟨_, hσa (π / 2) ⟨by linarith [Real.pi_pos], le_rfl⟩⟩,
        ⟨_, hσc (π / 2) ⟨le_rfl, by linarith [Real.pi_pos]⟩⟩⟩
  -- on the segment the circles are on the two levels
  have hsegslid : ∀ θ ∈ Icc θa θb, ∀ y : ℝ, |y| < r₂ → ∀ m,
      G aR (θ, y) ∈ range (slidLower A hx m) ↔ G aR (θ, y) ∈ range fun u => G m (u, 0) :=
    fun θ hθ y hy m => by
      obtain ⟨-, h₁, h₂, h₃⟩ := hseg θ hθ y hy
      exact mem_range_bandSum_iff hG hS.path hc hε.2 hη.2 h₁ h₂ h₃ m
  -- in the left core a circle of the families is in its band
  have hband_of : ∀ c ∈ ({b, b'} : Set (Fin (L.genus + H.genus) → Circle → GluedSurface L H)),
      ∀ m, ∀ q ∈ leftCore L H, q ∈ range (c m) → ∃ θ y : ℝ, |y| < 1 ∧ G m (θ, y) = q := by
    intro c hc' m q hq hqc
    have hW : q ∈ range (bandCurve G (τ, 0) m) → ∃ θ y : ℝ, |y| < 1 ∧ G m (θ, y) = q := fun h => by
      obtain ⟨θ, rfl⟩ := (hwr m).subset h
      exact ⟨θ, _, (hsin θ).trans_lt hτ1, rfl⟩
    have hC : q ∈ range (fun u => G m (u, 0)) → ∃ θ y : ℝ, |y| < 1 ∧ G m (θ, y) = q := by
      rintro ⟨θ, rfl⟩
      exact ⟨θ, 0, by simp, rfl⟩
    rcases hcase with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> rcases hc' with rfl | rfl
    exacts [hW hqc, hC ((hslid (hfix q hq) m).1 hqc), hC ((hlow m).subset hqc), hW hqc]
  obtain ⟨v, v', hor, htop, hvA, hvB, hdiscA, hrig, hreach, hlevB, hlevels, hpick⟩ :
      ∃ v v' : ℝ × ℝ, (v = 0 ∧ v' = (t, 0) ∨ v = (t, 0) ∧ v' = 0) ∧
      (∀ l, topAngle G₁ v v' l = z₀) ∧
      (∀ l, alph l → range (bandCurve G₁ v l) = range (leftSelect b i l)) ∧
      (∀ l, alph l → range (bandCurve G₁ v' l) = range (leftSelect b' i l)) ∧
      (∀ (g g' : SymmetricProductSpace (GluedSurface L H) L.genus)
        (φ' : WhitneyClass (torus (range ∘ leftSelect b i)) (torus (range ∘ leftUpper L H)) g g')
        (f : GluedSurface L H → ℤ) (μ : ℤ),
        g ∈ torus (range ∘ leftSelect b i) ∩ torus (range ∘ leftUpper L H) →
        g' ∈ torus (range ∘ leftSelect b i) ∩ torus (range ∘ leftUpper L H) →
        IsDomain (range ∘ leftSelect b i) (range ∘ leftUpper L H) φ' f →
        IsMaslovIndex (range ∘ leftSelect b i) (range ∘ leftUpper L H) φ' μ →
        (∀ q ∈ F, 0 ≤ f q) → f (gluedBasepoint L H) = 0 → μ ≤ 0 →
        g = g' ∧ ∀ q ∈ offCurves (range ∘ leftSelect b i) (range ∘ leftUpper L H), f q = 0) ∧
      (∀ c ∈ ({b, b'} : Set (Fin (L.genus + H.genus) → Circle → GluedSurface L H)),
        ∀ (g g' : SymmetricProductSpace (GluedSurface L H) L.genus)
        (φ' : WhitneyClass (torus (range ∘ leftSelect c i)) (torus (range ∘ leftUpper L H)) g g')
        (f : GluedSurface L H → ℤ) (μ : ℤ),
        g ∈ torus (range ∘ leftSelect c i) ∩ torus (range ∘ leftUpper L H) →
        g' ∈ torus (range ∘ leftSelect c i) ∩ torus (range ∘ leftUpper L H) →
        IsDomain (range ∘ leftSelect c i) (range ∘ leftUpper L H) φ' f →
        IsMaslovIndex (range ∘ leftSelect c i) (range ∘ leftUpper L H) φ' μ →
        (∀ q ∈ F ∪ Fs, f q = 0) →
        ∀ q ∈ offCurves (range ∘ leftSelect c i) (range ∘ leftUpper L H), f q = 0) ∧
      (∀ p ∈ offCurves (range ∘ leftSelect b i) (range ∘ leftSelect b' i),
        (connectedComponentIn (offCurves (range ∘ leftSelect b i) (range ∘ leftSelect b' i)) p ∩
          U).Nonempty) ∧
      (∀ l, k l = aR → ∃ y : ℝ, |y| < r₂ ∧ G aR (θm, y) ∈ range (leftSelect b' i l) ∧
        ∀ m, G aR (θm, y) ∉ range (leftSelect b i m)) ∧
      (∀ l, k l = aR → ∀ θ ∈ Icc θa θb,
        G aR (θ, τ * Real.sin θ) ∈ range (leftSelect b i l) ∪ range (leftSelect b' i l) ∧
        G aR (θ, 0) ∈ range (leftSelect b i l) ∪ range (leftSelect b' i l)) ∧
      ∀ l, ∃ K E' Φ' Ψ' φ', HS.IsTranslateRegion (circleSet (leftUpper L H))
          (leftUpper L H (σ l)) (leftSelect b i l) (leftSelect b' i l) K E' Φ' Ψ' φ' ∧
        K ⊆ G (k l) '' ({θ | ν₀ - 1 < Real.cos (θ - z₀) ∧ (k l = aR →
          θ ∈ Icc (-min (θa - π) (2 * π - θb)) (π + min (θa - π) (2 * π - θb)))} ×ˢ
            Icc (-(3 * τ)) (3 * τ)) ∧
        (∀ p ∈ K, p ∈ circleSet (leftSelect b i) ∪ circleSet (leftSelect b' i) →
          p ∈ range (leftSelect b i l) ∪ range (leftSelect b' i l)) ∧
        Ψ' Complex.I = Ψ l Complex.I ∧ Ψ' (-1) = Ψ l (-1) := by
    have hwave : ∀ (g g' : SymmetricProductSpace (GluedSurface L H) L.genus)
        (φ' : WhitneyClass (torus (range ∘ leftSelect (bandCurve G (τ, 0)) i))
          (torus (range ∘ leftUpper L H)) g g')
        (f : GluedSurface L H → ℤ) (μ : ℤ),
        g ∈ torus (range ∘ leftSelect (bandCurve G (τ, 0)) i) ∩ torus (range ∘ leftUpper L H) →
        g' ∈ torus (range ∘ leftSelect (bandCurve G (τ, 0)) i) ∩ torus (range ∘ leftUpper L H) →
        IsDomain (range ∘ leftSelect (bandCurve G (τ, 0)) i) (range ∘ leftUpper L H) φ' f →
        IsMaslovIndex (range ∘ leftSelect (bandCurve G (τ, 0)) i) (range ∘ leftUpper L H) φ' μ →
        ((∀ q ∈ F, 0 ≤ f q) → f (gluedBasepoint L H) = 0 → μ ≤ 0 → g = g' ∧
          ∀ q ∈ offCurves (range ∘ leftSelect (bandCurve G (τ, 0)) i) (range ∘ leftUpper L H),
            f q = 0) ∧
        ((∀ q ∈ F, f q = 0) →
          ∀ q ∈ offCurves (range ∘ leftSelect (bandCurve G (τ, 0)) i) (range ∘ leftUpper L H),
            f q = 0) := by
      rw [← hwsel]
      exact fun g g' φ' f μ => hwd t ht0.ne' (by rwa [abs_of_pos ht0]) g g' φ' f μ
    have hreps : ∀ {c : Fin L.genus → Circle → GluedSurface L H} {Fc : Set (GluedSurface L H)},
        IsCurveFamily c → (∀ p ∈ offCurves (range ∘ c) (range ∘ leftUpper L H),
          ∃ q ∈ Fc, q ∈ connectedComponentIn (offCurves (range ∘ c) (range ∘ leftUpper L H)) p) →
        ∀ {g g' : SymmetricProductSpace (GluedSurface L H) L.genus}
          {φ' : WhitneyClass (torus (range ∘ c)) (torus (range ∘ leftUpper L H)) g g'}
          {f : GluedSurface L H → ℤ}, IsDomain (range ∘ c) (range ∘ leftUpper L H) φ' f →
        ∀ p ∈ offCurves (range ∘ c) (range ∘ leftUpper L H), ∃ q ∈ Fc, f p = f q :=
      by
        intro c Fc hc' hre g g' φ' f hf p hp
        obtain ⟨q, hq, hqc⟩ := hre p hp
        exact ⟨q, hq, (hf.eq_of_mem_connectedComponentIn hc'.isClosed_range hupf.isClosed_range
          hp hqc).symm⟩
    have hother' : ∀ c ∈ ({b, b'} : Set (Fin (L.genus + H.genus) → Circle → GluedSurface L H)),
        (∀ m, range (c m) = range (fun θ => G m (θ, τ * Real.sin θ)) ∨
          range (c m) = range fun θ => G m (θ, 0)) →
        ∀ l {K : Set (GluedSurface L H)} {D : Set ℝ},
          K ⊆ G (k l) '' (D ×ˢ Icc (-(3 * τ)) (3 * τ)) →
          ∀ p ∈ K, ∀ m, p ∈ range (leftSelect c i m) → m = l := by
      intro c _ hcr l K D hK p hp m hm
      obtain ⟨⟨θ, y⟩, ⟨-, hy⟩, rfl⟩ := hK hp
      have hy1 : |y| < 1 := (abs_le.2 hy).trans_lt h3τ1
      rcases hcr (k m) with e | e <;> obtain ⟨θ', he⟩ := e.subset hm
      · exact hkinj (hG.eq_of_apply_eq _ _ _ _ ((hsin θ').trans_lt hτ1) hy1 he)
      · exact hkinj (hG.eq_of_apply_eq _ _ _ _ (by simp) hy1 he)
    have hwlev : ∀ θ : ℝ, G aR (θ, τ * Real.sin θ) ∈ range (bandCurve G (τ, 0) aR) :=
      fun θ => (hwr aR).symm.subset ⟨θ, rfl⟩
    have hθmI : θm ∈ Icc θa θb := ⟨by linarith, by linarith⟩
    have hsinm : Real.sin θm < 0 := by
      rw [← neg_pos, ← Real.sin_sub_pi]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hcoreW : ∀ m, G aR (θm, 0) ∉ range (bandCurve G (τ, 0) m) := fun m hm => by
      obtain ⟨θ, he⟩ := (hwr m).subset hm
      obtain rfl := hG.eq_of_apply_eq _ _ _ _ ((hsin θ).trans_lt hτ1) (by simp) he
      obtain ⟨h2, n, hn⟩ := (hG.isBand aR).injective (θ, τ * Real.sin θ) (θm, 0)
        ((hsin θ).trans_lt hτ1) (by simp) he
      rw [show θ = θm + n * (2 * π) by linarith [show θ - θm = _ from hn],
        Real.sin_add_int_mul_two_pi] at h2
      exact hsinm.ne ((mul_eq_zero.1 h2).resolve_left hτ0.ne')
    have hcross : ∀ {c c' : Fin (L.genus + H.genus) → Circle → GluedSurface L H},
        IsCurveFamily (leftSelect c i) → IsCurveFamily (leftSelect c' i) →
        (∀ l m x, x ∈ range (c (k l)) → x ∈ range (c' (k m)) → x ∈ U) →
        (∀ l, G (k l) (0, 0) ∈ range (c (k l))) → (∀ l, G (k l) (0, 0) ∈ range (c' (k l))) →
        ∀ p ∈ offCurves (range ∘ leftSelect c i) (range ∘ leftSelect c' i),
          (connectedComponentIn (offCurves (range ∘ leftSelect c i) (range ∘ leftSelect c' i)) p ∩
            U).Nonempty :=
      fun hc₁ hc₂ hin h₁ h₂ p hp => exists_mem_component_inter hc₁ hc₂ hU hUne (fun x hx => by
          obtain ⟨l, hl⟩ := mem_iUnion.1 hx.1
          obtain ⟨m, hm⟩ := mem_iUnion.1 hx.2
          exact hin l m x hl hm)
        (fun l => ⟨_, h₁ l, hzeroU l 0 Real.sin_zero⟩)
        (fun l => ⟨_, h₂ l, hzeroU l 0 Real.sin_zero⟩) hp
    have hzw : ∀ l, G (k l) (0, 0) ∈ range (bandCurve G (τ, 0) (k l)) :=
      fun l => (hwr _).symm.subset ⟨0, by simp⟩
    have harc : ∀ l m u, k l = aR → u ∈ Ioo 0 (2 * π) →
        G (k l) (u, 0) ∈ range (leftUpper L H m) → u < π := fun l m u he hu hm =>
      (hS.bands.mem_Ioo_of_crossing i hu (fun e => hzeroUp (k l) u (e ▸ Real.sin_pi)
        (circleSet_leftUpper_subset (mem_iUnion.2 ⟨m, hm⟩))) (he ▸ hm)).2
    rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · refine ⟨(t, 0), 0, Or.inr ⟨rfl, rfl⟩, fun l => ?_, fun l _ => by rw [hwsel],
        fun l hl => ?_, fun g g' φ' f μ h₁ h₂ h₃ h₄ => (hwave g g' φ' f μ h₁ h₂ h₃ h₄).1,
        ?_, ?_, ?_, ?_, fun l => ?_⟩
      · simp only [topAngle, if_pos (hG₁pos l), add_zero, waveArg]
        rw [Complex.arg_eq_pi_iff]
        simp [ht0]
      · obtain ⟨a, ha⟩ := hl
        rw [hG₁0]
        exact (hG.range_bandCurve_zero (k l)).trans
          (hc.range_other (k l) fun e => hS.source a (e ▸ ha)).symm
      · rintro c (rfl | rfl) g g' φ' f μ h₁ h₂ h₃ h₄ h0
        · exact (hwave g g' φ' f μ h₁ h₂ h₃ h₄).2 fun q hq => h0 q (Or.inl hq)
        · intro q hq
          obtain ⟨q', hq', he⟩ := hreps hsfam hFsreps h₃ q hq
          exact he.trans (h0 q' (Or.inr hq'))
      · refine hcross hfa hfb (fun l m x hxw hxs => ?_) hzw hzS
        obtain ⟨-, he | he⟩ := eq_zeros_of_mem_middle (D := gluedBased L H)
          ⟨hG.isBand, hG.eq_of_apply_eq, fun q p hp hm => hG.notMem q p hp (by
            obtain ⟨_, he⟩ := hm
            exact he ▸ mem_insert _ _)⟩ hS.path hc hε.2 hη.2 hτ0 hτη h.snd hxw hxs
        · exact he ▸ hzeroU l 0 Real.sin_zero
        · exact he ▸ hzeroU l π Real.sin_pi
      · intro l hl
        refine ⟨0, by simpa using hr₂.1, ?_, fun m => hcoreW (k m)⟩
        show _ ∈ range (slidLower A hx (k l))
        rw [hl]
        exact (hsegslid θm hθmI 0 (by simpa using hr₂.1) aR).2 ⟨θm, rfl⟩
      · intro l hl θ hθ
        refine ⟨Or.inl ?_, Or.inr ?_⟩
        · show _ ∈ range (bandCurve G (τ, 0) (k l))
          rw [hl]
          exact hwlev θ
        · show _ ∈ range (slidLower A hx (k l))
          rw [hl]
          exact (hsegslid θ hθ 0 (by simpa using hr₂.1) aR).2 ⟨θ, rfl⟩
      · obtain ⟨hqu, hqc⟩ := hΨI l
        obtain ⟨u', hu'⟩ := (hslid (hfix _ (hupl (σ l) hqu)) (k l)).1 hqc
        set u := toIcoMod Real.two_pi_pos 0 u' with hudef
        have hmem := toIcoMod_mem_Ico Real.two_pi_pos 0 u'
        have he : G (k l) (u, 0) = Ψ l Complex.I := by
          rw [hudef, toIcoMod, zsmul_eq_mul, ← hu']
          exact (show Periodic (fun x => G (k l) (x, (0 : ℝ))) (2 * π) from
            fun x => (hG.isBand (k l)).periodic x _).sub_int_mul_eq _
        have hu0 : u ≠ 0 := fun h0 => hzeroUp (k l) u (by rw [h0, Real.sin_zero])
          (circleSet_leftUpper_subset (mem_iUnion.2 ⟨σ l, he ▸ hqu⟩))
        have huI : u ∈ Ioo 0 (2 * π) :=
          ⟨lt_of_le_of_ne hmem.1 (Ne.symm hu0), by linarith [hmem.2]⟩
        obtain ⟨y, -, ⟨K, E', Φ', Ψ', φ', hR, hK, hK', hy, hI, h1⟩, -⟩ :=
          hτN.2 l (σ l) u huI (he ▸ hqu)
        refine ⟨K, E', Φ', Ψ', φ', hR, hK.trans (image_mono (prod_mono (fun θ hθ =>
          ⟨hθ.1, fun hl => hθ.2 (harc l (σ l) u hl huI (he ▸ hqu))⟩) subset_rfl)),
          fun p hp hp' => ?_, hI.trans he, h1.trans (hstart l).symm⟩
        rcases hp' with hp' | hp' <;> obtain ⟨m, hm⟩ := mem_iUnion.1 hp'
        · obtain rfl := hother' _ (Or.inl rfl) (fun m => Or.inl (hwr m)) l hK p hp m hm
          exact Or.inl hm
        · obtain rfl := hkinj (hK' (k m) ⟨p, hp, hm⟩)
          exact Or.inr hm
    · refine ⟨0, (t, 0), Or.inl ⟨rfl, rfl⟩, fun l => ?_, fun l _ => ?_,
        fun l _ => by rw [hwsel], ?_, ?_, ?_, ?_, ?_, fun l => ?_⟩
      · simp only [topAngle, if_pos (hG₁pos l), add_zero, waveArg]
        rw [Complex.arg_eq_zero_iff]
        simp [ht0.le]
      · rw [hG₁0]
        exact (hG.range_bandCurve_zero (k l)).trans (hlow (k l)).symm
      · rw [hleftlow]
        intro g g' φ' f μ hg hg' hf hμ hnn hw hμ0
        obtain ⟨he, -, hz⟩ := trivial_disc_of_leftBased hN (Equiv.refl _) (fun _ => rfl) g g' φ' f μ
          hg hg' hf hμ (fun p hp => by
            obtain ⟨q, hq, he⟩ := hreps (leftBased L H i).isCurveFamily_lower hFreps hf p hp
            exact he ▸ hnn q hq) hw hμ0
        exact ⟨he, hz⟩
      · rintro c (rfl | rfl)
        · rw [hleftlow]
          intro g g' φ' f μ _ _ h₃ _ h0 q hq
          obtain ⟨q', hq', he⟩ := hreps (leftBased L H i).isCurveFamily_lower hFreps h₃ q hq
          exact he.trans (h0 q' (Or.inl hq'))
        · exact fun g g' φ' f μ h₁ h₂ h₃ h₄ h0 =>
            (hwave g g' φ' f μ h₁ h₂ h₃ h₄).2 fun q hq => h0 q (Or.inl hq)
      · refine hcross hfa hfb (fun l m x hxl hxw => ?_)
          (fun l => (hlow (k l)).symm.subset ⟨0, rfl⟩) hzw
        obtain ⟨θ, rfl⟩ := (hlow (k l)).subset hxl
        obtain ⟨θ', he⟩ := (hwr (k m)).subset hxw
        obtain h' := (hG.eq_of_apply_eq _ _ _ _ ((hsin θ').trans_lt hτ1) (by simp) he)
        obtain rfl := hkinj h'
        obtain ⟨h2, -⟩ := (hG.isBand (k m)).injective (θ', τ * Real.sin θ') (θ, 0)
          ((hsin θ').trans_lt hτ1) (by simp) he
        have h2' : Real.sin θ' = 0 := (mul_eq_zero.1 h2).resolve_left hτ0.ne'
        simp only [h2', mul_zero] at he ⊢
        rw [← he]
        exact hzeroU m θ' h2'
      · intro l hl
        refine ⟨τ * Real.sin θm, (hsin θm).trans_lt hτr₂, ?_, fun m hm => ?_⟩
        · show _ ∈ range (bandCurve G (τ, 0) (k l))
          rw [hl]
          exact hwlev θm
        · obtain ⟨θ, he⟩ := (hlow (k m)).subset hm
          simp only at he
          have hkm := hG.eq_of_apply_eq (k m) aR (θ, 0) (θm, τ * Real.sin θm) (by simp)
            ((hsin θm).trans_lt hτ1) he
          rw [hkm] at he
          obtain ⟨h2, -⟩ := (hG.isBand aR).injective (θm, τ * Real.sin θm) (θ, 0)
            ((hsin θm).trans_lt hτ1) (by simp) he.symm
          exact hsinm.ne ((mul_eq_zero.1 h2).resolve_left hτ0.ne')
      · intro l hl θ _
        refine ⟨Or.inr ?_, Or.inl ?_⟩
        · show _ ∈ range (bandCurve G (τ, 0) (k l))
          rw [hl]
          exact hwlev θ
        · show _ ∈ range ((gluedBased L H).lower (k l))
          rw [hl]
          exact (hlow aR).symm.subset ⟨θ, rfl⟩
      · obtain ⟨hqu, hqc⟩ := hΨI l
        obtain ⟨u, huI, hum, hqN⟩ := hτN.1 l (σ l) _ ⟨hqc, hqu⟩
        obtain ⟨y, hy, -, K, E', Φ', Ψ', φ', hR, hK, -, hI, h1⟩ := hτN.2 l (σ l) u huI hum
        have hqy : Ψ l Complex.I = y := hy.subset ⟨⟨hqc, hqu⟩, hqN⟩
        refine ⟨K, E', Φ', Ψ', φ', hR, hK.trans (image_mono (prod_mono (fun θ hθ =>
          ⟨by rw [sub_zero]; exact hθ.1, fun hl => hθ.2 (harc l (σ l) u hl huI hum)⟩) subset_rfl)),
          fun p hp hp' => ?_, hI.trans hqy.symm, h1.trans (hstart l).symm⟩
        rcases hp' with hp' | hp' <;> obtain ⟨m, hm⟩ := mem_iUnion.1 hp'
        · obtain rfl := hother' _ (Or.inl rfl) (fun m => Or.inr (hlow m)) l hK p hp m hm
          exact Or.inl hm
        · obtain rfl := hother' _ (Or.inr rfl) (fun m => Or.inl (hwr m)) l hK p hp m hm
          exact Or.inr hm
  choose Kr Er Φr Ψr φr hrreg hrK hrother hrI hr1 using hpick
  have hKwin : ∀ l, ∀ p ∈ Kr l, ∃ θ y : ℝ, ν₀ - 1 < Real.cos (θ - z₀) ∧ (k l = aR →
      θ ∈ Icc (-min (θa - π) (2 * π - θb)) (π + min (θa - π) (2 * π - θb))) ∧
      |y| ≤ 3 * τ ∧ G (k l) (θ, y) = p := fun l p hp => by
    obtain ⟨⟨θ, y⟩, ⟨hθ, hy⟩, rfl⟩ := hrK l hp
    exact ⟨θ, y, hθ.1, hθ.2, abs_le.2 hy, rfl⟩
  have hrdisj : Pairwise (onFun Disjoint Kr) := fun l m hlm => disjoint_left.2 fun p hp hp' => by
    obtain ⟨θ, y, -, -, hy, rfl⟩ := hKwin l p hp
    obtain ⟨θ', y', -, -, hy', he⟩ := hKwin m _ hp'
    exact hlm (hkinj (hG.eq_of_apply_eq _ _ _ _ (hy.trans_lt h3τ1) (hy'.trans_lt h3τ1) he.symm))
  have href := exists_leftRegionsClass h i hrreg hrdisj hrother
  rw [funext hr1, funext hrI] at href
  obtain ⟨⟨hxT, hyT, hz₀T⟩, ψ₀, f₀, hμ₀, hf₀, hf₀zero⟩ := href
  -- the families of waves in the bands of the left circles
  obtain ⟨hab, hac, hbc, -⟩ := h.left_crosses i
  have hv2 : |v.1| + |v.2| ≤ t ∧ |v'.1| + |v'.2| ≤ t := by
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [abs_of_pos ht0, ht0.le]
  have ht1 : t < 1 := by linarith [hτj.2]
  have hv₁ : |v.1| + |v.2| < 1 := hv2.1.trans_lt ht1
  have hv'₁ : |v'.1| + |v'.2| < 1 := hv2.2.trans_lt ht1
  set a' : Fin L.genus → Circle → GluedSurface L H :=
    fun l => if alph l then bandCurve G₁ v l else leftSelect b i l with ha'
  set b'' : Fin L.genus → Circle → GluedSurface L H :=
    fun l => if alph l then bandCurve G₁ v' l else leftSelect b' i l with hb''
  have hra : ∀ l, range (a' l) = range (leftSelect b i l) := fun l => by
    simp only [ha']; split_ifs with hl
    exacts [hvA l hl, rfl]
  have hrb : ∀ l, range (b'' l) = range (leftSelect b' i l) := fun l => by
    simp only [hb'']; split_ifs with hl
    exacts [hvB l hl, rfl]
  have hda : IsDiagramFamily (leftBased L H i) a' := (h.left_fst i).of_range_eq (fun l => by
    simp only [ha']; split_ifs
    exacts [(hG₁f.isCircleSystem_waveGraph hv₁).isSmoothEmbedding_circleDescent l,
      (h.left_fst i).isSmoothEmbedding l]) hra
  have hdb : IsDiagramFamily (leftBased L H i) b'' := (h.left_snd i).of_range_eq (fun l => by
    simp only [hb'']; split_ifs
    exacts [(hG₁f.isCircleSystem_waveGraph hv'₁).isSmoothEmbedding_circleDescent l,
      (h.left_snd i).isSmoothEmbedding l]) hrb
  have hfa' : IsCurveFamily a' :=
    Diag.isCurveFamily_of_isSmoothEmbedding hda.isSmoothEmbedding hda.disjoint
  have hfb' : IsCurveFamily b'' :=
    Diag.isCurveFamily_of_isSmoothEmbedding hdb.isSmoothEmbedding hdb.disjoint
  have hra' : range ∘ a' = range ∘ leftSelect b i := funext hra
  have hrb' : range ∘ b'' = range ∘ leftSelect b' i := funext hrb
  have hca : circleSet a' = circleSet (leftSelect b i) := iUnion_congr hra
  have hcb : circleSet b'' = circleSet (leftSelect b' i) := iUnion_congr hrb
  have hab' : Crosses a' b'' := Isotopy.crosses_swap
    (FarFloer.Signs.crosses_of_range_eq hdb.isSmoothEmbedding hdb.disjoint
      (h.left_fst i).isSmoothEmbedding (h.left_fst i).disjoint hda.isSmoothEmbedding hda.disjoint
      (Isotopy.crosses_swap (FarFloer.Signs.crosses_of_range_eq (h.left_fst i).isSmoothEmbedding
        (h.left_fst i).disjoint (h.left_snd i).isSmoothEmbedding (h.left_snd i).disjoint
        hdb.isSmoothEmbedding hdb.disjoint hab (congrArg range hrb')))
      (congrArg range hra'))
  have hac' : Crosses a' (leftUpper L H) := Isotopy.crosses_swap
    (FarFloer.Signs.crosses_of_range_eq (leftBased L H i).upper_isSmoothEmbedding
      (leftBased L H i).upper_disjoint (h.left_fst i).isSmoothEmbedding (h.left_fst i).disjoint
      hda.isSmoothEmbedding hda.disjoint (Isotopy.crosses_swap hac) (congrArg range hra'))
  have hbc' : Crosses b'' (leftUpper L H) := Isotopy.crosses_swap
    (FarFloer.Signs.crosses_of_range_eq (leftBased L H i).upper_isSmoothEmbedding
      (leftBased L H i).upper_disjoint (h.left_snd i).isSmoothEmbedding (h.left_snd i).disjoint
      hdb.isSmoothEmbedding hdb.disjoint (Isotopy.crosses_swap hbc) (congrArg range hrb'))
  -- the fixed points
  obtain ⟨M, hM, hMp, hkillM⟩ := hband hν₀ ht0.ne' (by rw [abs_of_pos ht0]; linarith) hor
  set Ms : Set (GluedSurface L H) :=
    {u ∈ M | ∃ l, alph l ∧ ∃ q : ℝ × ℝ, |q.2| < 1 ∧ G₁ l q = u} with hMs
  have hstrip₁ : ∀ l, alph l → ∀ q : ℝ × ℝ, |q.2| < 1 → G₁ l q ∈ leftCore L H :=
    fun l ⟨a, ha⟩ q hq =>
      interior_subset (hstrip _ a ha q.1 (r * q.2) ((hscl hq).le.trans hr0'))
  have hsep : ∀ c ∈ ({b, b'} : Set (Fin (L.genus + H.genus) → Circle → GluedSurface L H)),
      ∀ l, alph l → ∀ q : ℝ × ℝ, |q.2| < 1 → ∀ m, G₁ l q ∈ range (c m) → m = k l := by
    intro c hc' l hl q hq m hm
    obtain ⟨θ, y, hy, he⟩ := hband_of c hc' m _ (hstrip₁ l hl q hq) hm
    exact hG.eq_of_apply_eq _ _ _ _ hy ((hscl hq).trans_le hr.2) he
  set C := circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper with hC
  set T : Set (GluedSurface L H) := F ∪ Fs ∪ Ms with hT'
  have hfarF : ∀ q ∈ F ∪ Fs, ∀ m (p : ℝ × ℝ), |p.2| ≤ 3 * τ → G m p ≠ q := fun q hq m p hp =>
    hρff q hq m p (by linarith)
  have hTC : ∀ q ∈ T, q ∉ C := by
    rintro q (hq | hq)
    · obtain ⟨-, hl, hu⟩ := hF2 q hq
      have hW : q ∉ circleSet (bandCurve G (τ, 0)) := fun h => by
        obtain ⟨m, hm⟩ := mem_iUnion.1 h
        obtain ⟨θ, he⟩ := (hwr m).subset hm
        exact hfarF q hq m _ ((hsin θ).trans (by linarith)) he
      have hslidq : q ∉ circleSet (slidLower A hx) := fun h => by
        rcases hq with hq | hq
        · obtain ⟨m, hm⟩ := mem_iUnion.1 h
          by_cases hqf : q ∈ fixedSide L H
          · exact hl (mem_iUnion.2 ⟨m, (hlow m).symm.subset ((hslid hqf m).1 hm)⟩)
          · exact hqf (hUfix q (hFU hq).1)
        · exact (hFsU hq).2 (Or.inl h)
      rcases hcase with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
      · rintro ((h' | h') | h')
        exacts [hW h', hslidq h', hu h']
      · rintro ((h' | h') | h')
        exacts [hl h', hW h', hu h']
    · obtain ⟨hqM, l, hl, q', hq', rfl⟩ := hq
      obtain ⟨hMA, hMv, hMv', -, -⟩ := hMp _ hqM
      rintro ((h' | h') | h')
      · obtain ⟨m, hm⟩ := mem_iUnion.1 h'
        obtain rfl := hsep b (Or.inl rfl) l hl q' hq' m hm
        exact hMv (mem_iUnion.2 ⟨l, (hvA l hl).symm.subset hm⟩)
      · obtain ⟨m, hm⟩ := mem_iUnion.1 h'
        obtain rfl := hsep b' (Or.inr rfl) l hl q' hq' m hm
        exact hMv' (mem_iUnion.2 ⟨l, (hvB l hl).symm.subset hm⟩)
      · obtain ⟨m, hm⟩ := mem_iUnion.1 h'
        obtain ⟨m', rfl⟩ := (pieceUpper L H).surjective m
        rw [upper_pieceUpper] at hm
        rcases m' with m' | m'
        · exact hMA (mem_iUnion.2 ⟨m', hm⟩)
        · exact disjoint_left.1 disjoint_cores (hstrip₁ l hl q' hq')
            (interior_subset ((isSplitPiece_cappedBased L H i).upper_subset m' hm))
  have hTU : T ⊆ U := by
    rintro q (hq | ⟨-, l, hl, q', hq', rfl⟩)
    exacts [(hF2 q hq).1, hlcore (hstrip₁ l hl q' hq')]
  have hsubA : circleSet (leftSelect b i) ⊆ C := fun p hp =>
    Or.inl (Or.inl (circleSet_leftSelect_subset b i hp))
  have hsubB : circleSet (leftSelect b' i) ⊆ C := fun p hp =>
    Or.inl (Or.inr (circleSet_leftSelect_subset b' i hp))
  have hsubU : circleSet (leftUpper L H) ⊆ C := fun p hp =>
    Or.inr (circleSet_leftUpper_subset hp)
  have hf₀T : ∀ q ∈ T, f₀ q = 0 := fun q hq => by
    refine (hf₀zero q (fun h' => hTC q hq (hsubA h')) (fun h' => hTC q hq (hsubB h'))
      fun h' => hTC q hq (hsubU h')).2.2 fun l hl => ?_
    obtain ⟨θ, y, hθ, -, hy, rfl⟩ := hKwin l q hl
    rcases hq with hq | hq
    · exact hfarF _ hq (k l) (θ, y) hy rfl
    · refine (hMp _ hq.1).2.2.2.1 l (θ, y / r) ?_ (by rw [htop]; exact hθ) ?_
      · show |y / r| < 1
        rw [abs_div, abs_of_pos hr.1, div_lt_one hr.1]
        linarith
      · show G (k l) (θ, r * (y / r)) = _
        rw [mul_div_cancel₀ _ hr.1.ne']
  refine exists_testPoints (zr := SymmetricProductSpace.mk fun l => Ψr l (-Complex.I))
    h i hU hreg hdisj (fun l => (hSB l).trans hLU) hother hTU hTC hf₀T
    ?_ hreach (fun c hc' g g' φ' f μ h₁ h₂ h₃ h₄ h0 => hrig c hc' g g' φ' f μ h₁ h₂ h₃ h₄
      fun q hq => h0 q (Or.inl hq)) hX
  intro vL χ μ f hμ hμ0 hf hconst hnn hout
  have hvT : vL ∈ torus (range ∘ leftSelect b i) ∩ torus (range ∘ leftUpper L H) := by
    obtain ⟨u, hu, -⟩ := hμ
    rw [← hu.2.2.1 ⟨Complex.I, by simp⟩ rfl]
    exact ⟨hu.2.2.2.1 _ (by simp) (by simp), hu.2.2.2.2.2 _ (by simp) (by simp) (by simp)⟩
  obtain ⟨ψ₀', hμ₀', hf₀'⟩ := exists_class_of_range_eq hra' hrb' hμ₀ hf₀
  obtain ⟨χ', hμ', hf'⟩ := exists_class_of_range_eq hra' hrb' hμ hf
  have hτ2 : (0 : ℝ) < τj / 2 := half_pos hτj.1
  set G₂ : {l // alph l} → ℝ × ℝ → GluedSurface L H := fun l q => G₁ l.1 (q.1, τj / 2 * q.2)
    with hG₂
  have hsc₂ : ∀ {y : ℝ}, |y| < 1 → |τj / 2 * y| < τj / 2 := fun hy => by
    rw [abs_mul, abs_of_pos hτ2]
    exact mul_lt_of_lt_one_right hτ2 hy
  have hτ21 : τj / 2 ≤ 1 := by linarith [hτj.2, hτj.1]
  have hG₂f : IsBandFamily {gluedBasepoint L H} G₂ :=
    { isBand := fun l => Surgery.isBand_scale (hG₁f.isBand l.1) hτ2 hτ21
      eq_of_apply_eq := fun l m p q hp hq he => Subtype.ext (hG₁f.eq_of_apply_eq _ _ _ _
        ((hsc₂ hp).trans_le hτ21) ((hsc₂ hq).trans_le hτ21) he)
      notMem := fun l p hp => hG₁f.notMem _ _ ((hsc₂ hp).trans_le hτ21) }
  have hv₂ : ∀ w : ℝ × ℝ, |w.1| + |w.2| ≤ t → |w.1 / (τj / 2)| + |w.2 / (τj / 2)| < 1 := by
    intro w hw
    rw [abs_div w.1, abs_div w.2, abs_of_pos hτ2, ← add_div, div_lt_one hτ2]
    linarith
  have hsel : ∀ l, ¬ alph l → k l = aR := fun l hl => (hkind l).resolve_right hl
  have hoffs : ∀ m, ¬ alph m → ∀ l, alph l → ∀ q : ℝ × ℝ, |q.2| < 1 →
      G₁ l q ∉ range (a' m) ∪ range (b'' m) := by
    rintro m hm l hl q hq h'
    rw [hra, hrb] at h'
    exact hm ((hkinj (h'.elim (hsep b (Or.inl rfl) l hl q hq (k m))
      (hsep b' (Or.inr rfl) l hl q hq (k m)))) ▸ hl)
  have hrange : ∀ m, m ∉ range (Subtype.val : {l // alph l} → Fin L.genus) → ¬ alph m :=
    fun m hm hl => hm ⟨⟨m, hl⟩, rfl⟩
  have hout₀ : ∀ {q}, q ∉ C → q ∉ U ∪ V → f q = 0 := fun h₁ h₂ => hout _ h₂ h₁
  have hwC : gluedBasepoint L H ∉ C := by
    have hw₁ : gluedBasepoint L H ∉ circleSet (gluedBased L H).lower := fun h' =>
      (gluedBased L H).w_notMem ⟨0, Nat.one_pos⟩ (Or.inl h')
    have hw₂ : gluedBasepoint L H ∉ circleSet (bandCurve G (τ, 0)) := fun h' => by
      obtain ⟨m, hm⟩ := mem_iUnion.1 h'
      obtain ⟨θ, he⟩ := (hwr m).subset hm
      exact hG.notMem m _ ((hsin θ).trans_lt hτ1) (Or.inl he)
    have hw₃ : gluedBasepoint L H ∉ circleSet (slidLower A hx) := fun h' => by
      obtain ⟨m, hm⟩ := mem_iUnion.1 h'
      exact (gluedBased L (Glue.alphaDiagram A hx)).w_notMem ⟨0, Nat.one_pos⟩
        (Or.inl (mem_iUnion.2 ⟨m, hm⟩))
    have hw₄ : gluedBasepoint L H ∉ circleSet (gluedBased L H).upper := fun h' =>
      (gluedBased L H).w_notMem ⟨0, Nat.one_pos⟩ (Or.inr h')
    rcases hcase with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> rintro ((h' | h') | h')
    exacts [hw₂ h', hw₃ h', hw₄ h', hw₁ h', hw₂ h', hw₄ h']
  have hf₀w : f₀ (gluedBasepoint L H) = 0 := by
    refine (hf₀zero _ (fun h' => hwC (hsubA h')) (fun h' => hwC (hsubB h'))
      fun h' => hwC (hsubU h')).2.2 fun l hl => ?_
    obtain ⟨θ, y, -, -, hy, he⟩ := hKwin l _ hl
    exact hG.notMem (k l) _ (hy.trans_lt h3τ1) (Or.inl he)
  refine (eq_thin_of_index_nonpos (v := (v.1 / (τj / 2), v.2 / (τj / 2)))
    (v' := (v'.1 / (τj / 2), v'.2 / (τj / 2))) hG₂f (hv₂ v hv2.1) (hv₂ v' hv2.2) hfa' hfb' hupf
    hab' hbc' hac' Subtype.val_injective (fun l => ?_) (fun l => ?_)
    (fun m hm l q hq => hoffs m (hrange m hm) l.1 l.2 _ ((hsc₂ hq).trans_le hτ21))
    (hra'.symm ▸ hrb'.symm ▸ hxT) (hrb'.symm ▸ hyT) (hra'.symm ▸ hz₀T) (hra'.symm ▸ hvT)
    hμ₀' hμ' hμ0 hf₀' hf' ?_ (F := F) (M := Ms) (w₀ := gluedBasepoint L H) ?_ ?_ ?_
    (hout₀ hwC hbase) ?_ ?_ ?_).imp id fun hp p h₁ h₂ h₃ =>
      hp p (by rwa [hca]) (by rwa [hcb]) h₃
  · simp only [ha', if_pos l.2]
    exact (congrFun (bandCurve_scale (fun l : {l // alph l} => G₁ l.1) hτ2.ne' v) l).symm
  · simp only [hb'', if_pos l.2]
    exact (congrFun (bandCurve_scale (fun l : {l // alph l} => G₁ l.1) hτ2.ne' v') l).symm
  · -- no jumps across the other arc
    intro m hm
    have hmR := hsel m (hrange m hm)
    obtain ⟨y₀, hy₀, hq₀, hq₀a⟩ := hlevB m hmR
    obtain ⟨z, hz⟩ := (hrb m).symm.subset hq₀
    obtain ⟨θ₀, rfl⟩ := Circle.exp_surjective z
    have hq₀a' : ∀ l, b'' m (Circle.exp θ₀) ∉ range (a' l) := fun l hl => by
      rw [hz, hra] at hl
      exact hq₀a l hl
    have hq₀c : ∀ l, b'' m (Circle.exp θ₀) ∉ range (leftUpper L H l) := fun l hl => by
      rw [hz] at hl
      exact (hseg θm ⟨by linarith, by linarith⟩ y₀ hy₀).1
        (circleSet_leftUpper_subset (mem_iUnion.2 ⟨l, hl⟩))
    set box := Ioo θa θb ×ˢ Ioo (-r₂) r₂ with hbox
    have hO : G aR '' box ∈ 𝓝 (b'' m (Circle.exp θ₀)) := by
      rw [hz]
      refine ((hG.isBand aR).isOpen_image (isOpen_Ioo.prod isOpen_Ioo) fun p hp => ?_).mem_nhds
        ⟨(θm, y₀), ⟨⟨by linarith, by linarith⟩, abs_lt.1 hy₀⟩, rfl⟩
      exact (abs_lt.2 hp.2).trans_le hr₂.2
    have hlev : ∀ θ ∈ Icc θa θb, ∀ y : ℝ, |y| < r₂ → G aR (θ, y) ∈ C →
        y = τ * Real.sin θ ∨ y = 0 := by
      intro θ hθ y hy hyC
      have hy1 : |y| < 1 := hy.trans_le hr₂.2
      have hcz : ∀ m, G aR (θ, y) ∈ range (fun u => G m (u, 0)) → y = 0 := by
        rintro m ⟨u, he⟩
        simp only at he
        have hm' := hG.eq_of_apply_eq m aR (u, 0) (θ, y) (by simp) hy1 he
        rw [hm'] at he
        exact (((hG.isBand aR).injective (u, 0) (θ, y) (by simp) hy1 he).1).symm
      have hW : G aR (θ, y) ∈ circleSet (bandCurve G (τ, 0)) → y = τ * Real.sin θ := fun h' =>
        (mem_wave_iff hG hτ0 hτ1 hy1).1 h'
      have hupper := (hseg θ hθ y hy).1
      rcases hcase with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> rcases hyC with (h' | h') | h'
      · exact Or.inl (hW h')
      · obtain ⟨m, hm⟩ := mem_iUnion.1 h'
        exact Or.inr (hcz m ((hsegslid θ hθ y hy m).1 hm))
      · exact absurd h' hupper
      · obtain ⟨m, hm⟩ := mem_iUnion.1 h'
        exact Or.inr (hcz m ((hlow m).subset hm))
      · exact Or.inl (hW h')
      · exact absurd h' hupper
    refine ⟨θ₀, hq₀a', hq₀c, hasJump_zero_of_eventually hfa' hfb' hupf hq₀a' hq₀c ?_,
      hasJump_zero_of_eventually hfa' hfb' hupf hq₀a' hq₀c ?_⟩
    · filter_upwards [hO] with p hp hpa hpb hpc
      obtain ⟨⟨θ, y⟩, ⟨hθ, hy⟩, rfl⟩ := hp
      have hθ' : θ ∈ Icc θa θb := Ioo_subset_Icc_self hθ
      have hne : y ≠ τ * Real.sin θ ∧ y ≠ 0 := by
        rw [hca] at hpa
        rw [hcb] at hpb
        obtain ⟨h₁, h₂⟩ := hlevels m hmR θ hθ'
        constructor <;> rintro rfl
        exacts [h₁.elim (fun h' => hpa (mem_iUnion.2 ⟨m, h'⟩))
            (fun h' => hpb (mem_iUnion.2 ⟨m, h'⟩)),
          h₂.elim (fun h' => hpa (mem_iUnion.2 ⟨m, h'⟩)) (fun h' => hpb (mem_iUnion.2 ⟨m, h'⟩))]
      refine eq_zero_between_levels (hG.isBand aR).contMDiff.continuous hU hV hUV hθab
        (lo := fun θ => τ * Real.sin θ) (hi := fun _ => (0 : ℝ)) (by fun_prop) continuous_const
        (fun θ' hθ'' => ⟨?_, ?_, hr₂.1⟩) (fun s' hs' => (hends s' hs').1)
        (fun s' hs' => (hends s' hs').2) hlev (C := C) (fun u hu w hw => ?_) hout hθ'
        (abs_lt.2 hy) hne.1 hne.2
      · linarith [(abs_le.1 (hsin θ')).1]
      · have hs : Real.sin θ' < 0 := by
          rw [← neg_pos, ← Real.sin_sub_pi]
          exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ''.1]) (by linarith [hθ''.2])
        exact mul_neg_of_pos_of_neg hτ0 hs
      · have hsub₃ : Cᶜ ⊆ (circleSet (leftSelect b i) ∪ circleSet (leftSelect b' i) ∪
            circleSet (leftUpper L H))ᶜ :=
          compl_subset_compl.2 (union_subset (union_subset hsubA hsubB) hsubU)
        exact hconst u (hsub₃ hu) w (connectedComponentIn_mono u hsub₃ hw)
    · filter_upwards [hO] with p hp hpa hpb hpc
      refine (hf₀zero p (hca ▸ hpa) (hcb ▸ hpb) hpc).2.2 fun l hl => ?_
      obtain ⟨⟨θ, y⟩, ⟨hθ, hy⟩, rfl⟩ := hp
      obtain ⟨θ', y', -, hwin, hy', he⟩ := hKwin l _ hl
      have hy1 : |y| < 1 := (abs_lt.2 hy).trans_le hr₂.2
      have hkl := hG.eq_of_apply_eq _ _ _ _ (hy'.trans_lt h3τ1) hy1 he
      rw [hkl] at he
      obtain ⟨-, n, hn⟩ := (hG.isBand aR).injective (θ', y') (θ, y) (hy'.trans_lt h3τ1) hy1 he
      obtain ⟨hlo, hhi⟩ := hwin hkl
      have h₁ := min_le_left (θa - π) (2 * π - θb)
      have h₂ := min_le_right (θa - π) (2 * π - θb)
      have hn' : θ' - θ = n * (2 * π) := hn
      rcases le_or_gt 0 n with h0 | h0
      · have : (0 : ℝ) ≤ n * (2 * π) := mul_nonneg (by exact_mod_cast h0) (by positivity)
        linarith [hθ.1]
      · have : (n : ℝ) * (2 * π) ≤ -1 * (2 * π) := mul_le_mul_of_nonneg_right
          (by exact_mod_cast Int.le_sub_one_of_lt h0) (by positivity)
        linarith [hθ.2]
  · rintro q (hq | rfl)
    · have hqC := hTC q (hq.elim (fun h' => Or.inl (Or.inl h')) Or.inr)
      exact ⟨hca ▸ fun h' => hqC (hsubA h'), hcb ▸ fun h' => hqC (hsubB h'),
        fun h' => hqC (hsubU h')⟩
    · exact ⟨hca ▸ fun h' => hwC (hsubA h'), hcb ▸ fun h' => hwC (hsubB h'),
        fun h' => hwC (hsubU h')⟩
  · rintro q (hq | rfl) l p hp
    · exact hrF q hq (k l.1) _ (hscl ((hsc₂ hp).trans_le hτ21))
    · exact hG₂f.notMem l p hp
  · exact fun q hq => hnn q (hq.elim (fun h' => Or.inl (Or.inl h')) Or.inr)
  · rintro q (hq | rfl)
    exacts [hf₀T q (hq.elim (fun h' => Or.inl (Or.inl h')) Or.inr), hf₀w]
  · rw [hra']
    exact fun φ' g ν h₁ h₂ h₃ h₄ h₅ => hdiscA _ _ φ' g ν hz₀T hvT h₁ h₂ h₃ h₄ h₅
  · intro P n hP hnnP hzero hn0 hjmp
    refine hkillM a' b'' {l | alph l} hfa' hfb' (fun l hl => ?_)
      (fun m hm l hl q hq => hoffs m hm l hl q hq) P n hP
      (fun u hu he => hnnP u ⟨hu, he⟩) (fun p hp hpfar => hzero p hp fun l q hq =>
        hpfar l.1 l.2 (q.1, τj / 2 * q.2) (hsc₂ hq))
      (fun m hm => hn0 m fun ⟨⟨m', hm'⟩, he⟩ => hm (he ▸ hm')) hjmp
    simp only [ha', hb'', if_pos (show alph l from hl), and_self]

end FloerTheory.BorderedUniqueness.Lower

end
