/-
A height whose middle level is the surface of a bordered diagram.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.MiddleLevel
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.SuperlevelHeight
import Canon.Lemmas.FloerAnalysis.ISO.Fingers
import Canon.Lemmas.Manifold.ChartLinearChange
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.BorderedSides.ClosedNode

/-!
# The height of the manifold of a bordered diagram

The self-indexing function of the node of a diagram, lowered a little near the saddles of index one
whose circles are not circles of the diagram, is positive at the others.  On its superlevel it is a
height with one maximum, and the surface of the diagram is the middle level, in which the circles
of the diagram are what comes from the lower saddles and what runs into the upper ones.

## Main results

* `FloerTheory.BorderedSides.IsNodeLevel.exists_isSplitHeight`: the function.
* `FloerTheory.BorderedSides.exists_nodeHeight`: the height.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module Canon BorderedFloer
open FloerTheory.BorderedSides

noncomputable section

namespace FurtherProofs.ImmersedCurves

namespace FloerTheory.BorderedSides

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {M : Canon.ClosedOrientedManifold 3} {G : HeegaardFlow M} {f : M.carrier → ℝ}
  {A : Finset M.carrier} {ι : H.Surface → M.carrier}

/-- At a zero of index `i` the function and the field are in normal form of index `i`. -/
theorem IsNodeLevel.exists_chart (h : IsNodeLevel H G f A ι) {i : ℕ} {p : M.carrier}
    (hp : p ∈ G.zeros i) :
    ∃ χ, IsMorseChart f p i χ ∧ ∀ y ∈ χ.source, ∀ l,
      differential (𝓡 3) (𝓡 3) χ y (G.field y) l = morseSign i l * χ y l := by
  obtain ⟨hc, hv⟩ := h.zeros_spec i p hp
  obtain ⟨j, χ, ⟨hat, hps, h0, hχ⟩, hlin⟩ := h.isGradientLike.2.2 p hc
  obtain ⟨m, hm, hvm⟩ := h.isSelfIndexing.2 p hc
  have hji : HasMorseIndex 3 f p (min j 3) := ⟨min_le_right _ _, χ, hat, hps, h0, fun y hy => by
    simp only [morseSign_min]
    exact hχ y hy⟩
  have hij : i = min j 3 :=
    (Nat.cast_injective (R := ℝ) (hv.symm.trans hvm)).trans (hm.unique hji)
  subst hij
  refine ⟨χ, ⟨hat, hps, h0, fun y hy => ?_⟩, fun y hy l => ?_⟩
  · simp only [morseSign_min]
    exact hχ y hy
  · rw [morseSign_min]
    exact hlin y hy l

/-- A function which is a quarter of `f` and a constant near the centre of a Morse chart of `f`
has a Morse chart there, in which a field linear in the first is linear. -/
private theorem exists_chart_quarter {g : M.carrier → ℝ} {X : M.carrier → E3} {p : M.carrier}
    {i : ℕ} {b : ℝ} {χ : OpenPartialHomeomorph M.carrier E3} (hχ : IsMorseChart f p i χ)
    (hX : ∀ y ∈ χ.source, ∀ l,
      differential (𝓡 3) (𝓡 3) χ y (X y) l = morseSign i l * χ y l)
    (hg : ∀ᶠ y in 𝓝 p, g y = (f y - b) / 4) :
    ∃ φ, IsMorseChart g p i φ ∧ ∀ y ∈ φ.source, ∀ l,
      differential (𝓡 3) (𝓡 3) φ y (X y) l = morseSign i l * φ y l := by
  obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1 hg
  let R : E3 ≃L[ℝ] E3 :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 (1 / 2 : ℝ) (by norm_num))
  have hR : ∀ z l, R z l = 1 / 2 * z l := fun z l => rfl
  have hat := Manifold.trans_continuousLinearEquiv_mem_maximalAtlas hχ.1 R
  set φ := χ.trans R.toHomeomorph.toOpenPartialHomeomorph
  have hs : φ.source = χ.source := by simp [φ]
  have hφ : ∀ y, φ y = R (χ y) := fun y => rfl
  have hsU : (φ.restr U).source = χ.source ∩ U := by
    rw [φ.restr_source' U hUo, hs]
  have hrestr : (φ.restr U) ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier :=
    restr_mem_maximalAtlas (contDiffGroupoid ∞ (𝓡 3)) hat hUo
  have hps : p ∈ (φ.restr U).source := hsU.symm ▸ ⟨hχ.2.1, hpU⟩
  refine ⟨φ.restr U, ⟨hrestr, hps, ?_, fun y hy => ?_⟩, fun y hy l => ?_⟩
  · show φ p = 0
    rw [hφ, hχ.2.2.1, map_zero]
  · show g y = g p + ∑ l, morseSign i l * φ y l ^ 2
    rw [hsU] at hy
    rw [hU y hy.2, hU p hpU, hχ.2.2.2 y hy.1]
    simp only [hφ, hR, Fin.sum_univ_three]
    ring
  · have hyχ : y ∈ χ.source := (hsU ▸ hy).1
    rw [show differential (𝓡 3) (𝓡 3) (φ.restr U) y =
        (R : E3 →L[ℝ] E3).comp (differential (𝓡 3) (𝓡 3) χ y) from by
      show mfderiv (𝓡 3) (𝓡 3) (R ∘ χ) y = _
      rw [mfderiv_comp y R.differentiableAt.mdifferentiableAt
        ((contMDiffAt_of_mem_maximalAtlas hχ.1 hyχ).mdifferentiableAt (by simp)),
        mfderiv_eq_fderiv, R.fderiv]
      rfl]
    show R (differential (𝓡 3) (𝓡 3) χ y (X y)) l = morseSign i l * R (χ y) l
    rw [hR, hR, hX y hyχ l]
    ring

/-- **The function.**  The function of a node, lowered near the saddles of index one outside the
marked ones and normalised, has in its superlevel the marked saddles at the lower value and those
of index two at the upper one, and keeps the surface as a level between the two. -/
theorem IsNodeLevel.exists_isSplitHeight (h : IsNodeLevel H G f A ι) :
    ∃ (g : M.carrier → ℝ) (low high c : ℝ) (top : M.carrier),
      IsSplitHeight g G.field low high top ∧ c ∈ Ioo low high ∧ range ι = g ⁻¹' {c} ∧
      (∀ q, IsCriticalPoint (𝓡 3) g q ∧ g q = low ↔ q ∈ A) ∧
      ∀ q, IsCriticalPoint (𝓡 3) g q ∧ g q = high ↔ q ∈ G.zeros 2 := by
  classical
  have hfs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f := h.isSelfIndexing.1.1
  have hval : ∀ {i : ℕ} {p}, p ∈ G.zeros i → f p = i := fun hp => (h.zeros_spec _ _ hp).2
  have hindex : ∀ {i m : ℕ} {p}, p ∈ G.zeros i → p ∈ G.zeros m → i = m := fun hp hp' =>
    Nat.cast_injective (R := ℝ) ((hval hp).symm.trans (hval hp'))
  have hle : ∀ {i : ℕ} {p}, p ∈ G.zeros i → i ≤ 3 := fun hp => G.le_three_of_mem_zeros hp
  obtain ⟨top, htop⟩ := Finset.card_eq_one.1 G.card_zeros_three
  have htop3 : top ∈ G.zeros 3 := htop ▸ Finset.mem_singleton_self _
  -- the bump at the saddles to be lowered
  set B : Finset M.carrier := G.zeros 1 \ A
  set Z₀ : Finset M.carrier := G.zeros 0 ∪ A ∪ G.zeros 2 ∪ G.zeros 3
  have hZ₀ : ∀ {p}, p ∈ (Z₀ : Set M.carrier) ∪ {x | 3 / 2 ≤ f x} → p ∉ B := fun {p} hp hB => by
    obtain ⟨hB1, hBA⟩ := Finset.mem_sdiff.1 hB
    rcases hp with hp | hp
    · simp only [Z₀, Finset.coe_union, mem_union, Finset.mem_coe] at hp
      rcases hp with ((hp | hp) | hp) | hp
      · exact absurd (hindex hp hB1) (by norm_num)
      · exact hBA hp
      · exact absurd (hindex hp hB1) (by norm_num)
      · exact absurd (hindex hp hB1) (by norm_num)
    · have h32 : 3 / 2 ≤ f p := hp
      rw [hval hB1] at h32
      norm_num at h32
  obtain ⟨ρ, hρ0, hρ1, hρmem⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3)
    (n := (⊤ : ℕ∞)) (Z₀.finite_toSet.isClosed.union (isClosed_le continuous_const hfs.continuous))
    B.finite_toSet.isClosed (disjoint_left.2 fun p hp => hZ₀ hp)
  rw [eventually_nhdsSet_iff_forall] at hρ0 hρ1
  have hρs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ρ := ρ.contMDiff
  set O : Set M.carrier := interior {x | ρ x = 0} ∪ interior {x | ρ x = 1}
  have hO : ∀ x ∈ O, differential (𝓡 3) 𝓘(ℝ, ℝ) ρ x = 0 := fun x hx => by
    obtain ⟨r, hr⟩ : ∃ r : ℝ, ρ =ᶠ[𝓝 x] fun _ => r := hx.elim
      (fun h => ⟨0, mem_interior_iff_mem_nhds.1 h⟩)
      fun h => ⟨1, mem_interior_iff_mem_nhds.1 h⟩
    show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) ρ x = 0
    rw [hr.mfderiv_eq]
    exact mfderiv_const
  have hzeros : ∀ {i : ℕ} {p}, p ∈ G.zeros i → p ∈ O := fun {i p} hp => by
    by_cases hB : p ∈ B
    · exact .inr (mem_interior_iff_mem_nhds.2 (hρ1 p hB))
    · refine .inl (mem_interior_iff_mem_nhds.2 (hρ0 p (.inl ?_)))
      simp only [Z₀, Finset.coe_union, mem_union, Finset.mem_coe]
      have := hle hp
      interval_cases i
      · exact .inl (.inl (.inl hp))
      · exact .inl (.inl (.inr (not_not.1 fun hA => hB (Finset.mem_sdiff.2 ⟨hp, hA⟩))))
      · exact .inl (.inr hp)
      · exact .inr hp
  -- the size of the change
  obtain ⟨ε, hε, hε1, hpos⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ x, (∀ i, x ∉ G.zeros i) → 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f x (G.field x) -
        ε * differential (𝓡 3) 𝓘(ℝ, ℝ) ρ x (G.field x) := by
    have hnc : ∀ x, (∀ i, x ∉ G.zeros i) →
        0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f x (G.field x) := fun x hx =>
      h.isGradientLike.2.1 x fun hc => (h.critical x hc).elim fun i hi => hx i hi
    have hK : IsCompact Oᶜ := (isOpen_interior.union isOpen_interior).isClosed_compl.isCompact
    obtain ⟨R, hR⟩ := (hK.bddAbove_image
      (continuous_differential_apply G.contMDiff_field hρs).continuousOn)
    obtain ⟨m, hm, hmK⟩ : ∃ m, 0 < m ∧
        ∀ x ∈ Oᶜ, m ≤ differential (𝓡 3) 𝓘(ℝ, ℝ) f x (G.field x) := by
      rcases (Oᶜ : Set M.carrier).eq_empty_or_nonempty with he | hne
      · exact ⟨1, one_pos, fun x hx => absurd hx (he ▸ notMem_empty x)⟩
      obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn hne
        (continuous_differential_apply G.contMDiff_field hfs).continuousOn
      exact ⟨_, hnc y fun i hi => hy (hzeros hi), fun x hx => hmin hx⟩
    refine ⟨min 1 (m / (2 * (|R| + 1))), by positivity, min_le_left _ _, fun x hx => ?_⟩
    by_cases hxO : x ∈ O
    · rw [hO x hxO]
      simpa using hnc x hx
    · have h1 : differential (𝓡 3) 𝓘(ℝ, ℝ) ρ x (G.field x) ≤ |R| + 1 :=
        (hR ⟨x, hxO, rfl⟩).trans (by linarith [le_abs_self R])
      have h2 := mul_le_mul (min_le_right 1 (m / (2 * (|R| + 1))))
        le_rfl (by positivity : (0 : ℝ) ≤ |R| + 1) (by positivity)
      have h3 := mul_le_mul_of_nonneg_left h1
        (by positivity : (0 : ℝ) ≤ min 1 (m / (2 * (|R| + 1))))
      have h4 : m / (2 * (|R| + 1)) * (|R| + 1) = m / 2 := by field_simp
      linarith [hmK x hxO]
  set g : M.carrier → ℝ := fun x => (f x - ε * ρ x - (1 - ε / 2)) / 4
  have hgs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g :=
    ((hfs.sub (contMDiff_const.mul hρs)).sub contMDiff_const).div_const 4
  have hgX : ∀ x, (∀ i, x ∉ G.zeros i) →
      0 < differential (𝓡 3) 𝓘(ℝ, ℝ) g x (G.field x) := fun x hx => by
    have d : ∀ {u : M.carrier → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u →
        HasDerivAt (fun t => u (G.flow t x))
          (differential (𝓡 3) 𝓘(ℝ, ℝ) u x (G.field x)) 0 := fun hu => by
      have h1 := G.isFlow.hasDerivAt_comp (hu.mdifferentiable (by simp)) x 0
      rwa [G.isFlow.map_zero] at h1
    rw [(d hgs).unique ((((d hfs).sub ((d hρs).const_mul ε)).sub_const (1 - ε / 2)).div_const 4)]
    linarith [hpos x hx]
  -- the values at the zeros
  have hnear : ∀ {i : ℕ} {p}, p ∈ G.zeros i →
      ∀ᶠ y in 𝓝 p, g y = (f y - (ε * ρ p + (1 - ε / 2))) / 4 := fun {i p} hp => by
    have hev : ρ =ᶠ[𝓝 p] fun _ => ρ p := (hzeros hp).elim
      (fun h => by
        have h0 : _ ∈ {x | ρ x = 0} := interior_subset h
        filter_upwards [mem_interior_iff_mem_nhds.1 h] with y hy
        rw [mem_ofPred_eq] at h0
        exact hy.trans h0.symm)
      (fun h => by
        have h0 : _ ∈ {x | ρ x = 1} := interior_subset h
        filter_upwards [mem_interior_iff_mem_nhds.1 h] with y hy
        rw [mem_ofPred_eq] at h0
        exact hy.trans h0.symm)
    filter_upwards [hev] with y hy
    simp only [g, hy]
    ring
  have hchart : ∀ {i : ℕ} {p}, p ∈ G.zeros i → ∃ φ, IsMorseChart g p i φ ∧
      ∀ y ∈ φ.source, ∀ l,
        differential (𝓡 3) (𝓡 3) φ y (G.field y) l = morseSign i l * φ y l := fun hp => by
    obtain ⟨χ, hχ, hX⟩ := h.exists_chart hp
    exact exists_chart_quarter hχ hX (hnear hp)
  have hcrit : ∀ x, IsCriticalPoint (𝓡 3) g x ↔ ∃ i, x ∈ G.zeros i := fun x => by
    constructor
    · intro hc
      by_contra hx
      have h1 := hgX x fun i hi => hx ⟨i, hi⟩
      rw [show differential (𝓡 3) 𝓘(ℝ, ℝ) g x = 0 from hc.2] at h1
      exact lt_irrefl (0 : ℝ) h1
    · rintro ⟨i, hi⟩
      have hf' := (h.zeros_spec i x hi).1
      refine ⟨hgs.mdifferentiableAt (by simp), ?_⟩
      set T : ℝ → ℝ := fun t => (t - (ε * ρ x + (1 - ε / 2))) / 4
      have hT : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) T (f x) :=
        (show DifferentiableAt ℝ T (f x) by fun_prop).mdifferentiableAt
      rw [(show g =ᶠ[𝓝 x] T ∘ f from hnear hi).mfderiv_eq, mfderiv_comp x hT hf'.1,
        show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x = 0 from hf'.2]
      exact ContinuousLinearMap.comp_zero _
  have hgv : ∀ {i : ℕ} {p}, p ∈ G.zeros i →
      g p = ((i : ℝ) - ε * ρ p - (1 - ε / 2)) / 4 := fun hp => by simp only [g, hval hp]
  have hρA : ∀ {p}, p ∈ A → ρ p = 0 := fun hp =>
    (hρ0 _ (.inl (by simp [Z₀, hp]))).self_of_nhds
  have hρ2 : ∀ {p}, p ∈ G.zeros 2 → ρ p = 0 := fun hp =>
    (hρ0 _ (.inl (by simp [Z₀, hp]))).self_of_nhds
  have hρ3 : ∀ {p}, p ∈ G.zeros 3 → ρ p = 0 := fun hp =>
    (hρ0 _ (.inl (by simp [Z₀, hp]))).self_of_nhds
  have hlow : ∀ {p}, p ∈ A → g p = ε / 8 := fun hp => by
    rw [hgv (h.subset_zeros hp), hρA hp]
    ring
  have hhigh : ∀ {p}, p ∈ G.zeros 2 → g p = (1 + ε / 2) / 4 := fun hp => by
    rw [hgv hp, hρ2 hp]
    push_cast
    ring
  have htopv : g top = (2 + ε / 2) / 4 := by
    rw [hgv htop3, hρ3 htop3]
    push_cast
    ring
  have hneg : ∀ {i : ℕ} {p}, p ∈ G.zeros i → i ≤ 1 → p ∉ A → g p < 0 := fun {i p} hp hi hA => by
    rw [hgv hp]
    interval_cases i
    · have := (hρmem p).1
      push_cast
      nlinarith
    · rw [(hρ1 p (Finset.mem_sdiff.2 ⟨hp, hA⟩)).self_of_nhds]
      push_cast
      linarith
  have hclass : ∀ x, IsCriticalPoint (𝓡 3) g x →
      x ∈ A ∨ x ∈ G.zeros 2 ∨ x = top ∨ g x < 0 := fun x hx => by
    obtain ⟨i, hi⟩ := (hcrit x).1 hx
    by_cases hxA : x ∈ A
    · exact .inl hxA
    have := hle hi
    interval_cases i
    · exact .inr (.inr (.inr (hneg hi (by norm_num) hxA)))
    · exact .inr (.inr (.inr (hneg hi le_rfl hxA)))
    · exact .inr (.inl hi)
    · exact .inr (.inr (.inl (Finset.mem_singleton.1 (htop ▸ hi))))
  refine ⟨g, ε / 8, (1 + ε / 2) / 4, (1 / 2 + ε / 2) / 4, top, ?_, ⟨by linarith, by linarith⟩,
    ?_, fun q => ⟨?_, fun hq => ⟨(hcrit q).2 ⟨1, h.subset_zeros hq⟩, hlow hq⟩⟩,
    fun q => ⟨?_, fun hq => ⟨(hcrit q).2 ⟨2, hq⟩, hhigh hq⟩⟩⟩
  · refine ⟨hgs, G.contMDiff_field, by linarith, by linarith, ?_, ?_,
      (hcrit top).2 ⟨3, htop3⟩, fun x hx => hgX x fun i hi => hx ((hcrit x).2 ⟨i, hi⟩),
      fun x hx hx0 => ?_⟩
    · rw [htopv]
      linarith
    · rw [htopv]
      linarith
    rcases hclass x hx with hA | h2 | rfl | hn
    · exact ⟨1, .inr (.inl ⟨rfl, hlow hA⟩), hchart (h.subset_zeros hA)⟩
    · refine ⟨2, .inr (.inr ⟨rfl, hhigh h2, fun e => ?_⟩), hchart h2⟩
      exact absurd (hindex (e ▸ h2) htop3) (by norm_num)
    · exact ⟨3, .inl ⟨rfl, rfl⟩, hchart htop3⟩
    · linarith
  · rw [h.range_eq]
    ext x
    simp only [mem_preimage, mem_singleton_iff, g]
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · rw [(hρ0 x (.inr hx.ge)).self_of_nhds, hx]
      ring
    · rcases lt_or_ge (f x) (3 / 2) with hlt | hge
      · nlinarith [(hρmem x).1]
      · rw [(hρ0 x (.inr hge)).self_of_nhds] at hx
        linarith
  · rintro ⟨hc, hv⟩
    rcases hclass q hc with hA | h2 | rfl | hn
    · exact hA
    · linarith [hhigh h2]
    · linarith [htopv]
    · linarith
  · rintro ⟨hc, hv⟩
    rcases hclass q hc with hA | h2 | rfl | hn
    · linarith [hlow hA]
    · exact h2
    · linarith [htopv]
    · linarith

/-- A positive frame is a basis of that orientation. -/
private theorem exists_basis_of_isPositiveFrame {o : Orientation ℝ E3 (Fin (finrank ℝ E3))}
    {v : Fin (finrank ℝ E3) → E3} (h : Canon.IsPositiveFrame o v) :
    ∃ b : Basis (Fin (finrank ℝ E3)) ℝ E3, (∀ i, b i = v i) ∧ b.orientation = o := by
  have hli : LinearIndependent ℝ v := by
    obtain ⟨w, -, -, hw⟩ := h
    by_contra hd
    rw [w.map_linearDependent v hd] at hw
    exact lt_irrefl (0 : ℝ) hw
  have : Nonempty (Fin (finrank ℝ E3)) := ⟨Fin.cast finrank_euclideanSpace_fin.symm 0⟩
  set b := basisOfLinearIndependentOfCardEqFinrank hli (Fintype.card_fin _)
  have hb : ⇑b = v := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  refine ⟨b, congrFun hb, ?_⟩
  rcases b.orientation_eq_or_eq_neg o with ho | ho
  · exact ho.symm
  · exfalso
    have h1 := isPositiveFrame_orientation_self b
    rw [hb] at h1
    exact h1.not_neg (ho ▸ h)

/-- **The height of a diagram.**  Every analytic bordered diagram is the middle level of a height
with one maximum on a connected manifold with connected boundary, with the circles from the lower
saddles and into the upper ones. -/
theorem exists_nodeHeight (H : AnalyticBorderedDiagram Z) :
    ∃ (M N : BordismB.ClosedOrientedManifold 2) (W : BordismB M N) (_ : IsEmpty N.carrier)
      (f : W.carrier → ℝ) (v v' : ∀ q : W.carrier, TangentSpace (𝓡∂ 3) q)
      (δ low high c : ℝ) (top : W.carrier) (Θ : ℝ → W.carrier → W.carrier)
      (e : H.Surface → W.carrier),
      ConnectedSpace W.carrier ∧ ConnectedSpace M.carrier ∧
      IsMiddleFlow W f v δ low high top c v' Θ ∧
      Topology.IsEmbedding e ∧ ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ e ∧
      (∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) e x)) ∧
      range e = {q | f q = c} ∧
      (∀ x, Sutured.IsPositiveFrame W.orientation (e x)
        ![v (e x), mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) e x (1 : ℂ),
          mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) e x Complex.I]) ∧
      (e '' ⋃ i, range (H.alpha i)) = {q | f q = c ∧ ∃ p, Canon.IsCriticalPoint (𝓡∂ 3) f p ∧
        f p = low ∧ Tendsto (fun t => Θ t q) atBot (𝓝 p)} ∧
      (e '' ⋃ j, range (H.beta j)) = {q | f q = c ∧ ∃ p, Canon.IsCriticalPoint (𝓡∂ 3) f p ∧
        f p = high ∧ Tendsto (fun t => Θ t q) atTop (𝓝 p)} := by
  obtain ⟨K, G, φ, A, ι, hι⟩ := exists_isNodeLevel H
  obtain ⟨g, low, high, c, top₀, hg, hc, hrange, hA, h2⟩ := hι.exists_isSplitHeight
  obtain ⟨L, N, W, hN, j, η, hW⟩ := exists_isSuperlevel hg.contMDiff
    fun x hx => hg.not_isCriticalPoint hx
  obtain ⟨v, δ, a, top, -, hδa, hal, hT, hv⟩ := hg.exists_isTopHeight hW
  obtain ⟨v', Θ, F⟩ := hT.exists_isMiddleFlow hc
  have hc0 : 0 < c := hg.low_pos.trans hc.1
  have hιc : ∀ x, g (ι x) = c := fun x => hrange.le (mem_range_self x)
  choose e he using fun x => (hW.range_eq.ge (show (0 : ℝ) ≤ g (ι x) by rw [hιc]; exact hc0.le) :
    ι x ∈ range j)
  have hje : j ∘ e = ι := funext he
  have hgje : ∀ x, g (j (e x)) = c := fun x => by rw [he, hιc]
  have hl := fun x => hW.isLocalDiffeomorphAt (e x) ((hgje x).symm ▸ hc0)
  have hje' : Topology.IsEmbedding j :=
    (hW.contMDiff.continuous.isClosedEmbedding hW.injective).isEmbedding
  have hecont : Continuous e := hje'.continuous_iff.2 (hje ▸ hι.contMDiff.continuous)
  have hes : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ e := fun x => by
    have h1 : ContMDiffAt (𝓡 3) (𝓡∂ 3) ∞ (hl x).localInverse (ι x) :=
      he x ▸ (hl x).localInverse_contMDiffAt
    refine (h1.comp x (hι.contMDiff x)).congr_of_eventuallyEq ?_
    filter_upwards [(hι.contMDiff x).continuousAt.preimage_mem_nhds
      (he x ▸ (hl x).localInverse.open_source.mem_nhds (hl x).localInverse_mem_source)] with y hy
    exact hW.injective ((he y).trans ((hl x).localInverse_right_inv hy).symm)
  have hde : ∀ x w, differential (𝓡∂ 3) (𝓡 3) j (e x) (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) e x w) =
      differential 𝓘(ℝ, ℂ) (𝓡 3) ι x w := fun x w => by
    have h1 : mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (j ∘ e) x =
        (differential (𝓡∂ 3) (𝓡 3) j (e x)).comp (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) e x) :=
      mfderiv_comp x (hW.contMDiff.mdifferentiableAt (by simp))
        (hes.mdifferentiableAt (by simp))
    rw [hje] at h1
    exact (DFunLike.congr_fun h1 w).symm
  have hframe : ∀ x, Sutured.IsPositiveFrame W.orientation (e x)
      ![v (e x), mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) e x (1 : ℂ),
        mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) e x Complex.I] := fun x => by
    obtain ⟨hd, hiff⟩ := hW.preservesOrientation (e x) ((hgje x).symm ▸ hc0)
    set u : Fin 3 → E3 := ![v (e x), mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) e x (1 : ℂ),
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) e x Complex.I]
    refine exists_basis_of_isPositiveFrame
      (v := u ∘ Fin.cast finrank_euclideanSpace_fin) ((hiff _).2 ?_)
    convert (he x).symm ▸ hι.positive x using 1
    funext i
    obtain ⟨l, rfl⟩ : ∃ l : Fin 3, Fin.cast finrank_euclideanSpace_fin.symm l = i :=
      ⟨Fin.cast finrank_euclideanSpace_fin i, rfl⟩
    fin_cases l
    · exact hv (e x) ((hgje x).symm ▸ (hal.trans hc.1).le)
    · exact hde x (1 : ℂ)
    · exact hde x Complex.I
  have hinj : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) e x) := fun x => by
    obtain ⟨b, hb, -⟩ := hframe x
    refine (injective_iff_map_eq_zero _).2 fun (z : ℂ) hz => ?_
    set i₁ := Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm 1
    set i₂ := Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm 2
    have hne : i₁ ≠ i₂ := (Fin.cast_injective _).ne (by decide)
    have hsum : z.re • b i₁ + z.im • b i₂ = 0 := by
      let D : ℂ →L[ℝ] E3 := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) e x
      have hD : D z = z.re • D 1 + z.im • D Complex.I := by
        conv_lhs => rw [show z = z.re • (1 : ℂ) + z.im • Complex.I by simp]
        rw [map_add, map_smul, map_smul]
      rw [hb, hb]
      exact hD.symm.trans hz
    have h1 := congrArg (fun w => b.repr w i₁) hsum
    have h2 := congrArg (fun w => b.repr w i₂) hsum
    simp [hne, hne.symm] at h1 h2
    exact Complex.ext h1 h2
  have hrange' : range e = {q | g (j q) = c} := by
    ext q
    refine ⟨fun ⟨x, hx⟩ => hx ▸ hgje x, fun hq => ?_⟩
    obtain ⟨x, hx⟩ := hrange.ge (hq : g (j q) = c)
    exact ⟨x, hW.injective ((he x).trans hx)⟩
  have hflow : IsFlowOf G.flow G.field := G.isFlow
  have halpha : (e '' ⋃ i, range (H.alpha i)) = {q | g (j q) = c ∧ ∃ p,
      Canon.IsCriticalPoint (𝓡∂ 3) (g ∘ j) p ∧ g (j p) = low ∧
        Tendsto (fun t => Θ t q) atBot (𝓝 p)} := by
    have key : ∀ q, g (j q) = c → ((∃ p, Canon.IsCriticalPoint (𝓡∂ 3) (g ∘ j) p ∧
        g (j p) = low ∧ Tendsto (fun t => Θ t q) atBot (𝓝 p)) ↔
        j q ∈ ι '' ⋃ i, range (H.alpha i)) := fun q hq => by
      rw [exists_isCriticalPoint_tendsto_atBot_iff hg hW F hδa hal hv hflow hq, hι.image_alpha,
        mem_ofPred_eq]
      have hmem : j q ∈ φ ⁻¹' {3 / 2} := hι.range_eq ▸ hrange.symm ▸ hq
      refine ⟨fun ⟨p, hp, hpl, hpt⟩ => ⟨hmem, p, (hA p).1 ⟨hp, hpl⟩, hpt⟩,
        fun ⟨_, p, hp, hpt⟩ => ⟨p, ((hA p).2 hp).1, ((hA p).2 hp).2, hpt⟩⟩
    ext q
    refine ⟨fun ⟨x, hx, hq⟩ => hq ▸ ⟨hgje x, (key _ (hgje x)).2 ⟨x, hx, (he x).symm⟩⟩,
      fun ⟨hq, hp⟩ => ?_⟩
    obtain ⟨x, hx, hxq⟩ := (key q hq).1 hp
    exact ⟨x, hx, hW.injective ((he x).trans hxq)⟩
  refine ⟨L, N, W, hN, g ∘ j, v, v', δ, low, high, c, top, Θ, e, hg.connectedSpace hW, ?_, F,
    Topology.IsEmbedding.of_comp hecont hW.contMDiff.continuous (hje.symm ▸ hι.isEmbedding),
    hes, hinj, hrange', hframe, halpha, ?_⟩
  · -- the boundary is connected
    have hfeet := F.finite_columnFeet
    set col := (columnFeet W (g ∘ j) δ low Θ)ᶜ.domRestrict (column W (g ∘ j) δ c Θ c)
    have himg : range col = e '' (⋃ i, range (H.alpha i))ᶜ := by
      ext q
      constructor
      · rintro ⟨⟨y, hy⟩, rfl⟩
        obtain ⟨x, hx⟩ := hrange'.ge (F.f_column_middle hy)
        refine ⟨x, fun hxα => ?_, hx⟩
        obtain ⟨-, p, -, hpl, hpt⟩ := halpha.le ⟨x, hxα, hx⟩
        exact F.not_tendsto_column hy ⟨F.middle_pos, le_rfl⟩ hpl hpt
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨y, hy, hyx⟩ := F.exists_column_eq (q := e x) (hgje x) fun p hp hpl hpt => by
          obtain ⟨x', hx', he'⟩ := halpha.ge ⟨hgje x, p, hp, hpl, hpt⟩
          exact hx (hι.isEmbedding.injective
            ((he x').symm.trans ((congrArg j he').trans (he x))) ▸ hx')
        exact ⟨⟨y, hy⟩, hyx⟩
    have hα : IsConnected (⋃ i, range (H.alpha i))ᶜ := by
      refine ⟨H.connected.1.nonempty.mono
        (compl_subset_compl.2 (subset_union_of_subset_left subset_union_right _)),
        H.connected.1.isPreconnected.subset_closure
          (compl_subset_compl.2 (subset_union_of_subset_left subset_union_right _))
          fun x _ => ?_⟩
      exact closure_mono (compl_subset_compl.2 (subset_union_left (t := H.betaSet)))
        (interior_eq_empty_iff_dense_compl.1 (Strips.interior_curves_eq_empty H) x)
    have hpre : IsPreconnected (columnFeet W (g ∘ j) δ low Θ)ᶜ := by
      rw [isPreconnected_iff_preconnectedSpace]
      refine ⟨F.isEmbedding_column.isInducing.isPreconnected_image.1 ?_⟩
      rw [image_univ, himg]
      exact hα.isPreconnected.image _ hecont.continuousOn
    obtain ⟨x, hx⟩ := hα.nonempty
    obtain ⟨⟨y, hy⟩, -⟩ := himg.ge (mem_image_of_mem e hx)
    have : Nonempty L.carrier := ⟨y⟩
    have : PreconnectedSpace L.carrier := ⟨hpre.subset_closure (subset_univ _)
      (FloerAnalysis.Isotopy.dense_compl_of_finite (𝓡 2) hfeet).closure_eq.ge⟩
    exact ⟨inferInstance⟩
  · have key : ∀ q, g (j q) = c → ((∃ p, Canon.IsCriticalPoint (𝓡∂ 3) (g ∘ j) p ∧
        g (j p) = high ∧ Tendsto (fun t => Θ t q) atTop (𝓝 p)) ↔
        j q ∈ ι '' ⋃ i, range (H.beta i)) := fun q hq => by
      rw [exists_isCriticalPoint_tendsto_atTop_iff hg hW F hδa hal hv hflow hq, hι.image_beta,
        mem_ofPred_eq]
      have hmem : j q ∈ φ ⁻¹' {3 / 2} := hι.range_eq ▸ hrange.symm ▸ hq
      refine ⟨fun ⟨p, hp, hph, hpt⟩ => ⟨hmem, p, (h2 p).1 ⟨hp, hph⟩, hpt⟩,
        fun ⟨_, p, hp, hpt⟩ => ⟨p, ((h2 p).2 hp).1, ((h2 p).2 hp).2, hpt⟩⟩
    ext q
    refine ⟨fun ⟨x, hx, hq⟩ => hq ▸ ⟨hgje x, (key _ (hgje x)).2 ⟨x, hx, (he x).symm⟩⟩,
      fun ⟨hq, hp⟩ => ?_⟩
    obtain ⟨x, hx, hxq⟩ := (key q hq).1 hp
    exact ⟨x, hx, hW.injective ((he x).trans hxq)⟩

end FloerTheory.BorderedSides

end FurtherProofs.ImmersedCurves
