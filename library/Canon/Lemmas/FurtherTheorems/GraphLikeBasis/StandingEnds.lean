/-
Families of relative framed links which stand still near the ends of their rectangles.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Moves
import Canon.Lemmas.Skein.Relative.AmbientThin
import Canon.Lemmas.Skein.Relative.EndCollar

/-!
# Families with standing ends

A smooth family of relative framed links of a three-manifold whose rectangles do not move near their
ends is followed by a diffeomorphism of the manifold which is the identity near the boundary.

The bands are first made narrower, except near the ends of the rectangles.  The narrow bands do not
reach the edges of the moving bands, so they have flat charts that move with the family, and the
isotopy extends by `Skein.isotopyCarriesFixing_of_charts`.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_flatChart_inside`: flat charts inside a band.
* `FurtherTheorems.GraphLikeBasis.isotopyCarriesFixing_narrow_family`: the narrow bands are carried
  along by an ambient isotopy.
* `FurtherTheorems.GraphLikeBasis.isMoved_of_isRelFamily`: the links at the two ends of the family are
  moved to each other.
-/

open scoped Manifold ContDiff Topology
open Set Function Skein Skein.BallStandard

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {k n m : ℕ} {ξ : Fin k → ℝ → W}

section Chart

variable {N : Set W} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-- **Flat charts inside a band.**  A point of a relative framed link which lies on no edge of a
band has a chart as in `Skein.IsRelLinkParam.exists_flatChart` whose whole plane is filled by the
inside of the band. -/
theorem exists_flatChart_inside (hE : Module.finrank ℝ E = 3) (h : IsRelLinkParam I N ξ b a)
    {Z : Set W} (hZ : IsClosed Z) (c₀ : Fin n ⊕ Fin m) {q₀ : ℝ × ℝ} (hq₀ : q₀.1 ∈ Icc (0 : ℝ) 1)
    (hq₀' : |q₀.2| < 1) (hc₀ : ∀ j, c₀ = Sum.inr j → q₀.1 ∈ Ioo (0 : ℝ) 1)
    (hZ₀ : Sum.elim b a c₀ q₀ ∉ Z) :
    ∃ (χ : E3 → W) (κ : ℝ × ℝ → ℝ × ℝ), Injective χ ∧ IsLocalDiffeomorph 𝓘(ℝ, E3) I ∞ χ ∧
      Disjoint (range χ) Z ∧ ContDiff ℝ ∞ κ ∧ χ 0 = Sum.elim b a c₀ q₀ ∧
      (∀ p, |(κ p).2| < 1 ∧ ∀ j, c₀ = Sum.inr j → (κ p).1 ∈ Ioo (0 : ℝ) 1) ∧
      (∀ p, χ (planeIncl p) = Sum.elim b a c₀ (κ p)) ∧
      ∀ (c : Fin n ⊕ Fin m) (q : ℝ × ℝ), q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 →
        Sum.elim b a c q ∈ range χ → c = c₀ ∧ ∃ (p : ℝ × ℝ) (z : ℤ),
          Sum.elim b a c q = χ (planeIncl p) ∧ κ p = (q.1 + z, q.2) ∧
            ((∃ j, c₀ = Sum.inr j) → z = 0) := by
  have hq₀R : q₀ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨hq₀, abs_le.1 hq₀'.le⟩
  -- the edges of the bands
  let D : Set ((Fin n ⊕ Fin m) × ℝ × ℝ) := univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∩
    {x | |x.2.2| = 1 ∨ (x.1.isRight = true ∧ (x.2.1 = 0 ∨ x.2.1 = 1))}
  have hD : IsCompact D := by
    refine (isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)).inter_right ?_
    refine (isClosed_eq (continuous_abs.comp continuous_snd.snd) continuous_const).union ?_
    exact ((isClosed_discrete {c : Fin n ⊕ Fin m | c.isRight = true}).preimage continuous_fst).inter
      ((isClosed_eq continuous_snd.fst continuous_const).union
        (isClosed_eq continuous_snd.fst continuous_const))
  have hbandc := continuousOn_sumElim (fun i => (h.1.1 i).continuous)
    fun j => (h.2.2.1 j).continuousOn
  have hDc : IsClosed ((fun x : (Fin n ⊕ Fin m) × ℝ × ℝ => Sum.elim b a x.1 x.2) '' D) :=
    (hD.image_of_continuousOn (hbandc.mono inter_subset_left)).isClosed
  obtain ⟨χ, κ, β, δ, -, hχi, hχl, hχZ, hκ, -, hχ0, hχβ, hκδ, hβ, hsep⟩ :=
    h.exists_flatChart hE (hZ.union hDc) c₀ hq₀R hc₀ (by
      rintro (hmem | ⟨⟨c, q⟩, ⟨⟨-, hq⟩, hqe⟩, he⟩)
      · exact hZ₀ hmem
      · obtain ⟨rfl, z, hz, hz0⟩ := h.eq_of_sumElim_eq hq₀R hq he.symm
        rcases hqe with h1 | ⟨h1, h2⟩
        · rw [hz] at h1
          exact absurd h1 hq₀'.ne
        · obtain ⟨j, rfl⟩ := Sum.isRight_iff.1 h1
          have h3 := hc₀ j rfl
          rw [hz, hz0 ⟨j, rfl⟩, Int.cast_zero, add_zero] at h2
          rcases h2 with h2 | h2
          · exact absurd h2 h3.1.ne'
          · exact absurd h2 h3.2.ne)
  -- the chart does not leave the inside of the band
  let Ω : Set (ℝ × ℝ) := {q | |q.2| < 1 ∧ ∀ j, c₀ = Sum.inr j → q.1 ∈ Ioo (0 : ℝ) 1}
  let Ω' : Set (ℝ × ℝ) := {q | |q.2| ≤ 1 ∧ ∀ j, c₀ = Sum.inr j → q.1 ∈ Icc (0 : ℝ) 1}
  have hΩ : IsOpen Ω := by
    refine (isOpen_lt continuous_snd.abs continuous_const).inter
      (t := {q : ℝ × ℝ | ∀ j, c₀ = Sum.inr j → q.1 ∈ Ioo (0 : ℝ) 1}) ?_
    rcases c₀ with i | j
    · simp
    · simp only [Sum.inr.injEq, forall_eq']
      exact isOpen_Ioo.preimage continuous_fst
  have hΩ' : IsClosed Ω' := by
    refine (isClosed_le continuous_snd.abs continuous_const).inter
      (s₂ := {q : ℝ × ℝ | ∀ j, c₀ = Sum.inr j → q.1 ∈ Icc (0 : ℝ) 1}) ?_
    rcases c₀ with i | j
    · simp
    · simp only [Sum.inr.injEq, forall_eq']
      exact isClosed_Icc.preimage continuous_fst
  have heq : κ ⁻¹' Ω = κ ⁻¹' Ω' := by
    refine Subset.antisymm (fun p hp => ⟨hp.1.le, fun j hj => Ioo_subset_Icc_self (hp.2 j hj)⟩)
      fun p hp => ?_
    have h2 : Sum.elim b a c₀ (κ p) ∉
        (fun x : (Fin n ⊕ Fin m) × ℝ × ℝ => Sum.elim b a x.1 x.2) '' D := fun hmem =>
      disjoint_left.1 hχZ ⟨planeIncl p, by rw [hχβ, hβ _ (hκδ p) hp.1]⟩ (Or.inr hmem)
    refine ⟨lt_of_le_of_ne hp.1 fun h3 => h2 ?_, fun j hj => ?_⟩
    · rcases c₀ with i | j
      · refine ⟨(Sum.inl i, (Int.fract (κ p).1, (κ p).2)), ⟨⟨mem_univ _, ⟨Int.fract_nonneg _,
          (Int.fract_lt_one _).le⟩, abs_le.1 hp.1⟩, Or.inl h3⟩, ?_⟩
        have h4 := apply_add_int_of_periodic (h.1.2.1 i) ⌊(κ p).1⌋ (Int.fract (κ p).1) (κ p).2
        rw [Int.fract_add_floor] at h4
        exact h4.symm
      · exact ⟨(Sum.inr j, κ p), ⟨⟨mem_univ _, hp.2 j rfl, abs_le.1 hp.1⟩, Or.inl h3⟩, rfl⟩
    · subst hj
      have h4 := hp.2 j rfl
      refine ⟨lt_of_le_of_ne h4.1 fun h5 => h2 ?_, lt_of_le_of_ne h4.2 fun h5 => h2 ?_⟩
      · exact ⟨(Sum.inr j, κ p), ⟨⟨mem_univ _, h4, abs_le.1 hp.1⟩,
          Or.inr ⟨rfl, Or.inl h5.symm⟩⟩, rfl⟩
      · exact ⟨(Sum.inr j, κ p), ⟨⟨mem_univ _, h4, abs_le.1 hp.1⟩, Or.inr ⟨rfl, Or.inr h5⟩⟩, rfl⟩
  obtain ⟨-, p₀, z, -, hp₀, hz⟩ := hsep c₀ q₀ hq₀R ⟨0, hχ0⟩
  have hp₀' : κ p₀ ∈ Ω := by
    rw [hp₀]
    refine ⟨hq₀', fun j hj => ?_⟩
    rw [hz ⟨j, hj⟩, Int.cast_zero, add_zero]
    exact hc₀ j hj
  have hin : ∀ p, κ p ∈ Ω := fun p => (IsClopen.eq_univ (s := κ ⁻¹' Ω)
    ⟨heq ▸ hΩ'.preimage hκ.continuous, hΩ.preimage hκ.continuous⟩ ⟨p₀, hp₀'⟩).ge (mem_univ p)
  exact ⟨χ, κ, hχi, hχl, hχZ.mono_right subset_union_left, hκ, hχ0, hin,
    fun p => by rw [hχβ, hβ _ (hκδ p) (hin p).1.le], hsep⟩

end Chart

variable {N : Set W} {b : ℝ → Fin n → ℝ × ℝ → W} {a : ℝ → Fin m → ℝ × ℝ → W}

/-- The bands of a smooth family of relative framed links are continuous in the band, the time and
the parameters together. -/
theorem continuousOn_family (h : IsRelFamily I N ξ b a) :
    ContinuousOn (fun x : (Fin n ⊕ Fin m) × ℝ × ℝ × ℝ => Sum.elim (b x.2.1) (a x.2.1) x.1 x.2.2)
      (univ ×ˢ (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))) := by
  rw [continuousOn_prod_of_discrete_left]
  rintro (i | j)
  · exact (h.1 i).continuous.continuousOn
  · exact (h.2.1 j).continuousOn.mono fun q hq => hq.2

/-- **The narrow bands of a family are carried along.**  Let the bands `c` of a smooth family of
relative framed links of a three-manifold stand still at the parameters `s ∈ [0, 1]` off closed sets
`S c`, which do not hold the ends of the rectangles, and let `wd c s` be widths, less than `1` for
`s ∈ S c`.  Then the bands of these widths are carried along by an ambient isotopy, which fixes
every closed set `Z` that the moving part does not meet. -/
theorem isotopyCarriesFixing_narrow_family (hE : Module.finrank ℝ E = 3)
    (h : IsRelFamily I N ξ b a) {Z : Set W} (hZ : IsClosed Z) {wd : Fin n ⊕ Fin m → ℝ → ℝ}
    (hwd : ∀ c, Continuous (wd c)) (hwd0 : ∀ c s, 0 ≤ wd c s) (hwd1 : ∀ c s, wd c s ≤ 1)
    {S : Fin n ⊕ Fin m → Set ℝ} (hS : ∀ c, IsClosed (S c)) (hwdS : ∀ c, ∀ s ∈ S c, wd c s < 1)
    (hSr : ∀ j, S (Sum.inr j) ⊆ Ioo 0 1)
    (hst : ∀ c, ∀ s ∈ Icc (0 : ℝ) 1, s ∉ S c → ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
      Sum.elim (b u) (a u) c (s, t) = Sum.elim (b 0) (a 0) c (s, t))
    (hSZ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ c, ∀ s ∈ S c, s ∈ Icc (0 : ℝ) 1 → ∀ t ∈ Icc (-1 : ℝ) 1,
      Sum.elim (b u) (a u) c (s, t) ∉ Z) :
    IsotopyCarriesFixing I Z
      ((univ : Set (Fin n ⊕ Fin m)) ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
      (fun x => Sum.elim (b 0) (a 0) x.1 (x.2.1, wd x.1 x.2.1 * x.2.2))
      (fun x => Sum.elim (b 1) (a 1) x.1 (x.2.1, wd x.1 x.2.1 * x.2.2)) := by
  have habs : ∀ c s, ∀ t ∈ Icc (-1 : ℝ) 1, |wd c s * t| ≤ wd c s := fun c s t ht => by
    rw [abs_mul, abs_of_nonneg (hwd0 c s)]
    exact mul_le_of_le_one_right (hwd0 c s) (abs_le.2 ht)
  have hwt : ∀ c s, ∀ t ∈ Icc (-1 : ℝ) 1, wd c s * t ∈ Icc (-1 : ℝ) 1 := fun c s t ht =>
    abs_le.1 ((habs c s t ht).trans (hwd1 c s))
  let A : Set ((Fin n ⊕ Fin m) × ℝ × ℝ) := univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
  let A₁ : Set ((Fin n ⊕ Fin m) × ℝ × ℝ) :=
    ⋃ c, {c} ×ˢ ((S c ∩ Icc (0 : ℝ) 1) ×ˢ Icc (-1 : ℝ) 1)
  have hA₁ : IsCompact A₁ := isCompact_iUnion fun c =>
    isCompact_singleton.prod ((isCompact_Icc.inter_left (hS c)).prod isCompact_Icc)
  have hmem : ∀ x, x ∈ A₁ ↔ x ∈ A ∧ x.2.1 ∈ S x.1 := fun x => by
    simp only [A₁, A, mem_iUnion, mem_prod, mem_singleton_iff, mem_inter_iff, mem_univ, true_and]
    exact ⟨fun ⟨c, hc, h1, h2⟩ => ⟨⟨h1.2, h2⟩, hc ▸ h1.1⟩,
      fun h1 => ⟨_, rfl, ⟨h1.2, h1.1.1⟩, h1.1.2⟩⟩
  -- the moving narrow bands
  let G : ℝ → (Fin n ⊕ Fin m) × ℝ × ℝ → W := fun u x =>
    Sum.elim (b u) (a u) x.1 (x.2.1, wd x.1 x.2.1 * x.2.2)
  have hwdc : Continuous fun x : (Fin n ⊕ Fin m) × ℝ => wd x.1 x.2 :=
    continuous_prod_of_discrete_left.2 hwd
  have hGc : ContinuousOn (fun z : ℝ × (Fin n ⊕ Fin m) × ℝ × ℝ => G z.1 z.2) (univ ×ˢ A) := by
    have hmap : Continuous fun z : ℝ × (Fin n ⊕ Fin m) × ℝ × ℝ =>
        ((z.2.1, z.1, (z.2.2.1, wd z.2.1 z.2.2.1 * z.2.2.2)) : (Fin n ⊕ Fin m) × ℝ × ℝ × ℝ) :=
      continuous_snd.fst.prodMk (continuous_fst.prodMk (continuous_snd.snd.fst.prodMk
        ((hwdc.comp (continuous_snd.fst.prodMk continuous_snd.snd.fst)).mul
          continuous_snd.snd.snd)))
    exact (continuousOn_family h).comp hmap.continuousOn fun z hz =>
      ⟨mem_univ _, mem_univ _, hz.2.2.1, hwt _ _ _ hz.2.2.2⟩
  refine isotopyCarriesFixing_of_charts (G := G) (isCompact_univ.prod
    (isCompact_Icc.prod isCompact_Icc)) hA₁ (fun x hx => ((hmem x).1 hx).1) hGc
    (fun x hx hx₁ u hu => hst x.1 x.2.1 hx.2.1 (fun hs => hx₁ ((hmem x).2 ⟨hx, hs⟩)) u hu _
      (hwt _ _ _ hx.2.2)) ?_
  rintro u₀ hu₀ ⟨c₀, s₀, t₀⟩ hx₀
  obtain ⟨⟨-, hs₀, ht₀⟩, hS₀⟩ := (hmem _).1 hx₀
  obtain ⟨χ, κ, hχi, hχl, hχZ, hκ, hχ0, hin, hχκ, hsep⟩ := exists_flatChart_inside hE
    (h.2.2 u₀ hu₀) hZ c₀ (q₀ := (s₀, wd c₀ s₀ * t₀)) hs₀
    ((habs c₀ s₀ t₀ ht₀).trans_lt (hwdS c₀ s₀ hS₀)) (fun j hj => hSr j (hj ▸ hS₀))
    (hSZ u₀ hu₀ c₀ s₀ hS₀ hs₀ _ (hwt _ _ _ ht₀))
  refine ⟨χ, fun z => Sum.elim (b (u₀ + z.1)) (a (u₀ + z.1)) c₀ (κ z.2), hχi, hχl, hχZ, ?_,
    fun p => by simp only [hχκ, add_zero], ?_, hχ0⟩
  · have hmap : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
        fun z : ℝ × ℝ × ℝ => ((u₀ + z.1, κ z.2) : ℝ × ℝ × ℝ) :=
      ((contDiff_const.add contDiff_fst).prodMk (hκ.comp contDiff_snd)).contMDiff
    rcases c₀ with i | j
    · exact (h.1 i).comp hmap
    · intro z
      have hz : (univ : Set ℝ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∈ 𝓝 (u₀ + z.1, κ z.2) :=
        prod_mem_nhds Filter.univ_mem (prod_mem_nhds (Icc_mem_nhds ((hin z.2).2 j rfl).1
          ((hin z.2).2 j rfl).2) (Icc_mem_nhds (abs_lt.1 (hin z.2).1).1 (abs_lt.1 (hin z.2).1).2))
      exact ((h.2.1 j).contMDiffAt hz).comp z (hmap z)
  · rintro ⟨c, s, t⟩ ⟨-, hs, ht⟩ hr
    obtain ⟨rfl, p, z, hp, hκp, hz⟩ := hsep c (s, wd c s * t) ⟨hs, hwt _ _ _ ht⟩ hr
    refine ⟨p, hp, fun u hu => ?_⟩
    have e : u₀ + (u - u₀) = u := by ring
    simp only [hκp, e]
    rcases c with i | j
    · exact (apply_add_int_of_periodic ((h.2.2 u hu).1.2.1 i) z s _).symm
    · simp [G, hz ⟨j, rfl⟩]

omit [TopologicalSpace W] [T2Space W] in
/-- A relative framed link is the image of the rectangles of the parameters of its bands. -/
theorem image_sumElim {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    (hb : ∀ i s t, b i (s + 1, t) = b i (s, t)) :
    (fun x : (Fin n ⊕ Fin m) × ℝ × ℝ => Sum.elim b a x.1 x.2) ''
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) = bandSet b ∪ arcSet a := by
  ext y
  constructor
  · rintro ⟨⟨i | j, s, t⟩, ⟨-, hs, ht⟩, rfl⟩
    · exact Or.inl ⟨i, s, t, abs_le.2 ht, rfl⟩
    · exact Or.inr ⟨j, s, t, hs.1, hs.2, abs_le.2 ht, rfl⟩
  · rintro (⟨i, s, t, ht, rfl⟩ | ⟨j, s, t, hs0, hs1, ht, rfl⟩)
    · refine ⟨(Sum.inl i, (Int.fract s, t)),
        ⟨mem_univ _, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, abs_le.1 ht⟩, ?_⟩
      have h1 := apply_add_int_of_periodic (hb i) ⌊s⌋ (Int.fract s) t
      rw [Int.fract_add_floor] at h1
      exact h1.symm
    · exact ⟨(Sum.inr j, (s, t)), ⟨mem_univ _, ⟨hs0, hs1⟩, abs_le.1 ht⟩, rfl⟩

/-- **Families with standing ends.**  If the rectangles of a smooth family of relative framed links
of a three-manifold do not move near their ends, then a diffeomorphism with compact support in the
inside of the manifold carries the first link to the last one. -/
theorem isMoved_of_isRelFamily (hE : Module.finrank ℝ E = 3) (o : Manifold.Orientation I W)
    (h : IsRelFamily I univ ξ b a) {ε : ℝ} (hε : 0 < ε)
    (hst : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, s ≤ ε ∨ 1 - ε ≤ s →
      ∀ t ∈ Icc (-1 : ℝ) 1, a u j (s, t) = a 0 j (s, t)) :
    IsMoved o {x | I.IsInteriorPoint x} (bandSet (b 0) ∪ arcSet (a 0))
      (bandSet (b 1) ∪ arcSet (a 1)) := by
  have hfin : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hE]; norm_num)
  have hW : LocallyCompactSpace W := Manifold.locallyCompact_of_finiteDimensional I
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨e, he, heε, he1⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ ε ∧ e ≤ 1 / 2 :=
    ⟨min ε (1 / 2), lt_min hε (by norm_num), min_le_left _ _, min_le_right _ _⟩
  -- the widths
  let ψ : ℝ → ℝ := fun s =>
    Real.smoothTransition (4 / e * s - 1) * Real.smoothTransition (4 / e * (1 - s) - 1)
  have hψ : ContDiff ℝ ∞ ψ := (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hψ01 : ∀ s, 0 ≤ ψ s ∧ ψ s ≤ 1 := fun s =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  have hψ1 : ∀ s ∈ Icc (e / 2) (1 - e / 2), ψ s = 1 := by
    intro s hs
    have h2 : 1 ≤ 4 / e * s - 1 := by
      rw [div_mul_eq_mul_div, le_sub_iff_add_le, le_div_iff₀ he]
      linarith [hs.1]
    have h3 : 1 ≤ 4 / e * (1 - s) - 1 := by
      rw [div_mul_eq_mul_div, le_sub_iff_add_le, le_div_iff₀ he]
      linarith [hs.2]
    simp only [ψ, Real.smoothTransition.one_of_one_le h2, Real.smoothTransition.one_of_one_le h3,
      mul_one]
  have hψ0 : ∀ s, s ∉ Icc (e / 4) (1 - e / 4) → ψ s = 0 := by
    intro s hs
    rw [mem_Icc, not_and_or, not_le, not_le] at hs
    rcases hs with hs | hs
    · have h2 : 4 / e * s - 1 ≤ 0 := by
        rw [div_mul_eq_mul_div, sub_nonpos, div_le_iff₀ he]
        linarith
      simp only [ψ, Real.smoothTransition.zero_of_nonpos h2, zero_mul]
    · have h2 : 4 / e * (1 - s) - 1 ≤ 0 := by
        rw [div_mul_eq_mul_div, sub_nonpos, div_le_iff₀ he]
        linarith
      simp only [ψ, Real.smoothTransition.zero_of_nonpos h2, mul_zero]
  let wd : Fin n ⊕ Fin m → ℝ → ℝ := Sum.elim (fun _ _ => 1 / 2) fun _ s => 1 - ψ s / 2
  have hwd : ∀ c, ContDiff ℝ ∞ (wd c) := by
    rintro (i | j)
    · exact contDiff_const
    · exact contDiff_const.sub (hψ.div_const 2)
  have hwd01 : ∀ c s, 0 < wd c s ∧ wd c s ≤ 1 := by
    rintro (i | j) s
    · exact ⟨by norm_num [wd], by norm_num [wd]⟩
    · simp only [wd, Sum.elim_inr]
      exact ⟨by linarith [(hψ01 s).2], by linarith [(hψ01 s).1]⟩
  let S : ℝ → Fin n ⊕ Fin m → Set ℝ := fun r => Sum.elim (fun _ => univ) fun _ => Icc r (1 - r)
  have hS : ∀ r c, IsClosed (S r c) := by
    rintro r (i | j)
    · exact isClosed_univ
    · exact isClosed_Icc
  have hSr : ∀ r, 0 < r → ∀ j, S r (Sum.inr j) ⊆ Ioo 0 1 := fun r hr j s hs =>
    ⟨hr.trans_le hs.1, hs.2.trans_lt (by linarith)⟩
  -- a compact part of the inside which holds the moving parts of the bands
  let D : Set (ℝ × (Fin n ⊕ Fin m) × ℝ × ℝ) :=
    Icc 0 1 ×ˢ ⋃ c, {c} ×ˢ ((S (e / 4) c ∩ Icc (0 : ℝ) 1) ×ˢ Icc (-1 : ℝ) 1)
  have hD : IsCompact D := isCompact_Icc.prod (isCompact_iUnion fun c =>
    isCompact_singleton.prod ((isCompact_Icc.inter_left (hS _ c)).prod isCompact_Icc))
  have hDmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ c, ∀ s ∈ S (e / 4) c, s ∈ Icc (0 : ℝ) 1 →
      ∀ t ∈ Icc (-1 : ℝ) 1, ((u, c, s, t) : ℝ × (Fin n ⊕ Fin m) × ℝ × ℝ) ∈ D :=
    fun u hu c s hs hs1 t ht => ⟨hu, mem_iUnion.2 ⟨c, rfl, ⟨hs, hs1⟩, ht⟩⟩
  let F : ℝ × (Fin n ⊕ Fin m) × ℝ × ℝ → W := fun x => Sum.elim (b x.1) (a x.1) x.2.1 x.2.2
  have hF : ContinuousOn F D := by
    have hmap : Continuous fun x : ℝ × (Fin n ⊕ Fin m) × ℝ × ℝ =>
        ((x.2.1, x.1, x.2.2) : (Fin n ⊕ Fin m) × ℝ × ℝ × ℝ) := by fun_prop
    refine (continuousOn_family h).comp hmap.continuousOn fun x hx => ?_
    obtain ⟨c, -, hs, ht⟩ := mem_iUnion.1 hx.2
    exact ⟨mem_univ _, mem_univ _, hs.2, ht⟩
  have hFi : F '' D ⊆ {x | I.IsInteriorPoint x} := by
    rintro _ ⟨⟨u, c', s, t⟩, ⟨hu, hx⟩, rfl⟩
    obtain ⟨c, hc, hs, ht⟩ := mem_iUnion.1 hx
    obtain rfl : c' = c := hc
    rcases c' with i | j
    · exact (h.2.2 u hu).1.2.2.2.2 i s t (abs_le.2 ht)
    · have hs4 := hSr (e / 4) (by linarith) j hs.1
      refine (I.isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb => ?_
      rcases ((h.2.2 u hu).2.2.2.2.2.2.1 j (s, t) ⟨hs.2, ht⟩).2.1 (Or.inr ⟨mem_univ _, hb⟩)
        with h2 | h2
      · exact hs4.1.ne' h2
      · exact hs4.2.ne h2
  have hO : IsOpen {x : W | I.IsInteriorPoint x} :=
    ModelWithCorners.isOpen_interior (n := ∞) (by simp)
  obtain ⟨K, hK, hFK, hKO⟩ := exists_compact_between (hD.image_of_continuousOn hF) hO hFi
  have hZ : IsClosed (interior K)ᶜ := isOpen_interior.isClosed_compl
  have hnot : ∀ u ∈ Icc (0 : ℝ) 1, ∀ c, ∀ s ∈ S (e / 4) c, s ∈ Icc (0 : ℝ) 1 →
      ∀ t ∈ Icc (-1 : ℝ) 1, Sum.elim (b u) (a u) c (s, t) ∉ (interior K)ᶜ :=
    fun u hu c s hs hs1 t ht hn => hn (hFK ⟨_, hDmem u hu c s hs hs1 t ht, rfl⟩)
  -- the bands are made narrow, carried along, and made wide again
  have hnar : ∀ u ∈ Icc (0 : ℝ) 1, IsotopyCarriesFixing I (interior K)ᶜ
      ((univ : Set (Fin n ⊕ Fin m)) ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
      (fun x => Sum.elim (b u) (a u) x.1 x.2)
      (fun x => Sum.elim (b u) (a u) x.1 (x.2.1, wd x.1 x.2.1 * x.2.2)) := by
    intro u hu
    refine (h.2.2 u hu).isotopyCarriesFixing_narrow hE hZ hwd (fun c s => (hwd01 c s).1)
      (fun c s => (hwd01 c s).2) (fun _ _ => rfl) (hS (e / 4)) ?_ (hSr (e / 4) (by linarith))
      (hnot u hu)
    rintro (i | j) s - hs
    · exact absurd (mem_univ s) hs
    · simp only [wd, Sum.elim_inr, hψ0 s hs, zero_div, sub_zero]
  have hmove := isotopyCarriesFixing_narrow_family hE h hZ (wd := wd) (S := S (e / 2))
    (fun c => (hwd c).continuous) (fun c s => (hwd01 c s).1.le) (fun c s => (hwd01 c s).2)
    (hS (e / 2)) (by
      rintro (i | j) s hs
      · norm_num [wd]
      · simp only [wd, Sum.elim_inr, hψ1 s hs]
        norm_num) (hSr (e / 2) (by linarith)) (by
      rintro (i | j) s hs hsS u hu t ht
      · exact absurd (mem_univ s) hsS
      · refine hst u hu j s hs ?_ t ht
        have h2 : s ∉ Icc (e / 2) (1 - e / 2) := hsS
        rw [mem_Icc, not_and_or, not_le, not_le] at h2
        exact h2.imp (fun h3 => by linarith) fun h3 => by linarith)
    fun u hu c s hs hs1 t ht => hnot u hu c s (by
      rcases c with i | j
      · exact mem_univ s
      · exact ⟨by linarith [hs.1], by linarith [hs.2]⟩) hs1 t ht
  obtain ⟨Φ, g1, g0, gK, gZ, gA⟩ := ((hnar 0 h0).trans hmove).trans (hnar 1 h1).symm
  have := isMoved_of_isotopyCarriesFixing o hK hKO
    ⟨Φ, g1, g0, gK, fun t x hx => gZ t x fun hi => hx (interior_subset hi), gA⟩
  rwa [image_sumElim (h.2.2 0 h0).1.2.1, image_sumElim (h.2.2 1 h1).1.2.1] at this

end FurtherTheorems.GraphLikeBasis
