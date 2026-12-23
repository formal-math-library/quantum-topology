/-
Connected complements of the curves read on a bordered code.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.LoopCode
import Canon.Lemmas.FloerAnalysis.HAT.CodeGrading
import Canon.Lemmas.FloerTheory.BorderedUniqueness.CodeSquare.RegionValues

/-!
# Connected complements on the code

A function of the faces gives a value on every region: the corners in a region form one face and
the marked ones carry zero.  Across an arc of a family without jumps the two values agree, so a
connected complement of the other family makes the function zero.

## Main statements

* `FloerTheory.BorderedUniqueness.CodeSquare.alpha_complement_of_isPreconnected`,
  `FloerTheory.BorderedUniqueness.CodeSquare.beta_complement_of_isPreconnected`: the two families.
-/

noncomputable section

open Set Filter Topology Function Metric HeegaardFloer BorderedFloer BorderedFloer.CodeGluing

namespace FloerTheory.BorderedUniqueness.CodeSquare

variable {m g : ℕ} {M : Type*} [TopologicalSpace M] {S : Set M}
  {a : Fin g → Circle → M} {b : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M} {p₀ : Fin m}
  {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin g ⊕ Fin 2}
  {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)} {pt : Fin m → M}
  {c : Fin m → OpenPartialHomeomorph S ℂ} {w : M}

/-- The α-curves of the two sides. -/
abbrev alphaCurves (a : Fin g → Circle → M) (l : Fin 2 → Circle → M) : Set M :=
  (⋃ i, range (a i)) ∪ ⋃ s, range (l s)

/-- The β-curves. -/
abbrev betaCurves (b : Fin (g + 1) → Circle → M) : Set M :=
  ⋃ j, range (b j)

/-- What the surface of a code must provide: it is compact with closed curves, straight at every
point off the crossings, and its regions away from the base point are discs whose corners form one
face. -/
structure IsCellular (S : Set M) (a : Fin g → Circle → M) (b : Fin (g + 1) → Circle → M)
    (l : Fin 2 → Circle → M) (edge : Fin m × ZMod 4 → Fin m × ZMod 4)
    (P : Finset (Fin m × ZMod 4)) (pt : Fin m → M) (c : Fin m → OpenPartialHomeomorph S ℂ)
    (w : M) : Prop where
  /-- The surface is compact. -/
  isCompact : IsCompact S
  /-- It is locally connected. -/
  locallyConnected : LocallyConnectedSpace S
  /-- The α-curves are closed. -/
  isClosed_alpha : IsClosed (alphaCurves a l)
  /-- The β-curves are closed. -/
  isClosed_beta : IsClosed (betaCurves b)
  /-- A curve is straight in a chart off the crossings. -/
  flat : ∀ x : S, (x : M) ∈ alphaCurves a l ∪ betaCurves b → (x : M) ∉ range pt →
    ∃ e : OpenPartialHomeomorph S ℂ, x ∈ e.source ∧ e.target = ball 0 1 ∧
      ∀ y ∈ e.source, (y : M) ∈ alphaCurves a l ∪ betaCurves b ↔ (e y).im = 0
  /-- A region away from the base point is a disc with a corner. -/
  disc : ∀ y ∈ S \ (alphaCurves a l ∪ betaCurves b),
    w ∉ region S (alphaCurves a l ∪ betaCurves b) y →
      Nonempty (region S (alphaCurves a l ∪ betaCurves b) y ≃ₜ ball (0 : ℂ) 1) ∧
        ∃ d : Fin m × ZMod 4, cornerSet (c d.1) d.2 ⊆ region S (alphaCurves a l ∪ betaCurves b) y
  /-- The corners in such a region form one face. -/
  face : ∀ d d' : Fin m × ZMod 4, d ∉ P → ∀ y,
    cornerSet (c d.1) d.2 ⊆ region S (alphaCurves a l ∪ betaCurves b) y →
      cornerSet (c d'.1) d'.2 ⊆ region S (alphaCurves a l ∪ betaCurves b) y →
        d' ∈ faceOf edge d

/-- The corners seen near a point of the real axis. -/
theorem sector_of_re {z : ℂ} {j : ZMod 4} (hz : z ∈ sector j) :
    (0 < z.re → j = 0 ∨ j = 3) ∧ (z.re < 0 → j = 1 ∨ j = 2) ∧
      (0 < z.im → j = 0 ∨ j = 1) ∧ (z.im < 0 → j = 2 ∨ j = 3) := by
  obtain ⟨-, hre, him⟩ := (Manifold3.mem_sector_iff j z).1 hz
  have h1 : (1 : ZMod 4).val = 1 := rfl
  have h2 : (2 : ZMod 4).val = 2 := rfl
  have h3 : (3 : ZMod 4).val = 3 := rfl
  rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl <;>
    simp [h1, h2, h3, pow_two] at hre him <;>
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    first
      | exact Or.inl rfl
      | exact Or.inr rfl
      | (exfalso; linarith)

variable (h : IsBorderedCodeAt S a b l p₀ edge low up P pt c w)

include h in
/-- A crossing is near each of its corners. -/
theorem mem_closure_cornerSet (d : Fin m × ZMod 4) :
    ∃ y : S, (y : M) = pt d.1 ∧ y ∈ closure (Subtype.val ⁻¹' cornerSet (c d.1) d.2) := by
  obtain ⟨ht, hc, -⟩ := h.2.2.1 d.1
  refine ⟨(c d.1).symm 0, hc, ?_⟩
  obtain ⟨z, hz⟩ : ∃ z, z ∈ sector d.2 := by
    have h1 : (1 : ZMod 4).val = 1 := rfl
    have h2 : (2 : ZMod 4).val = 2 := rfl
    have h3 : (3 : ZMod 4).val = 3 := rfl
    refine ⟨(1 / 4 + Complex.I / 4) * Complex.I ^ d.2.val, (Manifold3.mem_sector_iff _ _).2 ?_⟩
    have hn : ‖(1 / 4 + Complex.I / 4 : ℂ)‖ < 1 :=
      (norm_add_le _ _).trans_lt (by simp; norm_num)
    refine ⟨by simpa using hn, ?_⟩
    rcases Manifold3.quarter_cases d.2 with e | e | e | e <;> simp [e, h1, h2, h3, pow_succ]
  have h0 : (0 : ℂ) ∈ (c d.1).target := by rw [ht]; exact mem_ball_self one_pos
  have hlim : Tendsto (fun s : ℝ => (c d.1).symm ((s : ℂ) * z)) (𝓝[>] 0) (𝓝 ((c d.1).symm 0)) :=
    ((c d.1).continuousAt_symm h0).tendsto.comp
      ((Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds)
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
  exact ⟨(s : ℂ) * z, Manifold3.smul_mem_sector hz hs.1 hs.2.le, rfl⟩

include h in
/-- A face function has one value on the corners in one region. -/
theorem eq_of_cornerSet_subset (hI : IsCellular S a b l edge P pt c w)
    {f : Fin m × ZMod 4 → ℤ} (hf : ∀ d, f (faceNext edge d) = f d) (hP : ∀ d ∈ P, f d = 0)
    {d d' : Fin m × ZMod 4} {y : M}
    (hd : cornerSet (c d.1) d.2 ⊆ region S (alphaCurves a l ∪ betaCurves b) y)
    (hd' : cornerSet (c d'.1) d'.2 ⊆ region S (alphaCurves a l ∪ betaCurves b) y) :
    f d' = f d := by
  have hmem : ∀ {e e' : Fin m × ZMod 4},
      cornerSet (c e.1) e.2 ⊆ region S (alphaCurves a l ∪ betaCurves b) y →
      cornerSet (c e'.1) e'.2 ⊆ region S (alphaCurves a l ∪ betaCurves b) y → e ∈ P → e' ∈ P := by
    intro e e' he he' heP
    obtain ⟨u, -, hu⟩ := mem_closure_cornerSet h e
    obtain ⟨x, hx⟩ : (Subtype.val ⁻¹' cornerSet (c e.1) e.2).Nonempty :=
      closure_nonempty_iff.1 ⟨_, hu⟩
    obtain ⟨v, -, hv⟩ := mem_closure_cornerSet h e'
    obtain ⟨x', hx'⟩ : (Subtype.val ⁻¹' cornerSet (c e'.1) e'.2).Nonempty :=
      closure_nonempty_iff.1 ⟨_, hv⟩
    refine (mem_iff_of_mem_cornerSet h e' hx').2 ?_
    have hw := (mem_iff_of_mem_cornerSet h e hx).1 heP
    rw [region, connectedComponentIn_eq hw, ← connectedComponentIn_eq (he hx)]
    exact he' hx'
  by_cases hdP : d ∈ P
  · rw [hP d hdP, hP d' (hmem hd hd' hdP)]
  obtain ⟨n, rfl⟩ := (mem_faceOf_iff fun e => (h.2.2.2.2.2.1 e).1).1 (hI.face d d' hdP y hd hd')
  clear hd'
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', hf, ih]

include h in
/-- **A face function that agrees on the two sides near the crossings is zero.** -/
theorem eq_zero_of_isPreconnected [T2Space M] (hI : IsCellular S a b l edge P pt c w) {O : Set M}
    (hO : IsClosed O) (hOT : O ⊆ alphaCurves a l ∪ betaCurves b)
    (hX : IsPreconnected (S \ O)) (hmeet : ∀ x ∈ S, x ∈ O →
      x ∈ closure ((alphaCurves a l ∪ betaCurves b) \ O) → x ∈ range pt)
    {f : Fin m × ZMod 4 → ℤ} (hf : ∀ d, f (faceNext edge d) = f d) (hP : ∀ d ∈ P, f d = 0)
    (hval : ∀ p, ∀ z ∈ ball (0 : ℂ) 1,
      (((c p).symm z : S) : M) ∈ (alphaCurves a l ∪ betaCurves b) \ O →
        ∃ v, ∀ᶠ z' in 𝓝 z, ∀ j, z' ∈ sector j → f (p, j) = v) : f = 0 := by
  classical
  set T := alphaCurves a l ∪ betaCurves b with hT'
  have : LocallyConnectedSpace S := hI.locallyConnected
  have : CompactSpace S := isCompact_iff_compactSpace.1 hI.isCompact
  set T₀ : Set S := Subtype.val ⁻¹' T
  have hcomp : ∀ y : S, y ∉ T₀ →
      Subtype.val '' connectedComponentIn T₀ᶜ y = region S T (y : M) := fun y _ => by
    rw [Topology.IsEmbedding.subtypeVal.image_connectedComponentIn_eq, region]
    congr 1
    ext x
    exact ⟨fun ⟨u, hu, e⟩ => e ▸ ⟨u.2, hu⟩, fun hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩⟩
  let F : S → ℤ := fun y =>
    if hy : ∃ d : Fin m × ZMod 4, cornerSet (c d.1) d.2 ⊆ region S T (y : M) then f hy.choose
    else 0
  have hFd : ∀ (y : S) (d : Fin m × ZMod 4), cornerSet (c d.1) d.2 ⊆ region S T (y : M) →
      F y = f d := fun y d hd => by
    refine (dif_pos (⟨d, hd⟩ : ∃ d : Fin m × ZMod 4,
      cornerSet (c d.1) d.2 ⊆ region S T (y : M))).trans ?_
    exact eq_of_cornerSet_subset h hI hf hP hd (Exists.choose_spec (⟨d, hd⟩ : ∃ d : Fin m × ZMod 4,
      cornerSet (c d.1) d.2 ⊆ region S T (y : M)))
  have hFc : ∀ (d : Fin m × ZMod 4) (y : S), (y : M) ∈ cornerSet (c d.1) d.2 → F y = f d :=
    fun d y hy => hFd y d ((isPreconnected_cornerSet h d).subset_connectedComponentIn hy
      (cornerSet_subset_diff h d))
  have hFeq : ∀ y z : S, z ∈ connectedComponentIn T₀ᶜ y → F z = F y := by
    intro y z hz
    have hy : y ∉ T₀ := fun hyT => by
      rw [connectedComponentIn_eq_empty (F := T₀ᶜ) (fun w => w hyT)] at hz
      exact hz
    have hzr : (z : M) ∈ region S T (y : M) := hcomp y hy ▸ mem_image_of_mem _ hz
    have : region S T (z : M) = region S T (y : M) := (connectedComponentIn_eq hzr).symm
    simp only [F, this]
  have hwS : w ∈ S \ T := by
    obtain ⟨u, -, hu⟩ := mem_closure_cornerSet h (p₀, 0)
    obtain ⟨x, hx⟩ : (Subtype.val ⁻¹' cornerSet (c p₀) 0).Nonempty :=
      closure_nonempty_iff.1 ⟨_, hu⟩
    exact connectedComponentIn_nonempty_iff.1 ⟨_, h.2.2.2.2.2.2.1 hx⟩
  have hFw : ∀ y : S, w ∈ region S T (y : M) → F y = 0 := fun y hy => by
    have hd : cornerSet (c p₀) 0 ⊆ region S T (y : M) := by
      rw [region, connectedComponentIn_eq hy]
      exact h.2.2.2.2.2.2.1
    rw [hFd y (p₀, 0) hd, hP _ ((h.2.2.2.2.2.2.2 (p₀, 0)).2 h.2.2.2.2.2.2.1)]
  have hzero : ∀ y : S, y ∉ T₀ → F y = 0 := by
    intro y hy
    refine eq_zero_of_hasOneValue (X := Subtype.val ⁻¹' Oᶜ) (Q := Subtype.val ⁻¹' range pt)
      ((hI.isClosed_alpha.union hI.isClosed_beta).preimage continuous_subtype_val) ?_
      (hO.isOpen_compl.preimage continuous_subtype_val) (fun x hx hxO => hx (hOT hxO)) ?_
      ((Set.finite_range pt).isClosed.preimage continuous_subtype_val) (w := ⟨w, hwS.1⟩) hwS.2
      (hFw _ (mem_connectedComponentIn hwS)) ?_ hFeq ?_ ?_ ?_ hy
    · rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe]
      exact hX
    · intro x hx
      show (x : M) ∈ T
      rcases (h.1.2.2.2 _).1 hx with e | e
      · refine Or.inl (Or.inr (mem_iUnion.2 ⟨0, ⟨1, ?_⟩⟩))
        exact e.symm
      · exact Or.inl e.1
    · intro x hx
      by_cases hxO : (x : M) ∈ O
      · refine Or.inr (hmeet x x.2 hxO ?_)
        exact closure_mono (image_subset_iff.2 fun u hu => hu)
          (image_closure_subset_closure_image continuous_subtype_val ⟨x, hx, rfl⟩)
      · exact Or.inl hxO
    · intro x hxT hxQ
      obtain ⟨e, he, ht, haxis⟩ := hI.flat x hxT hxQ
      exact ⟨e, he, ht, haxis⟩
    · rintro q ⟨p, hp⟩
      obtain ⟨ht, hc, hax⟩ := h.2.2.1 p
      have hq : q = (c p).symm 0 := Subtype.ext (hp.symm.trans hc.symm)
      have h0 : (0 : ℂ) ∈ (c p).target := by rw [ht]; exact mem_ball_self one_pos
      filter_upwards [(c p).open_source.mem_nhds (hq ▸ (c p).map_target h0)] with x hxs hx
      have hz : c p x ∈ ball (0 : ℂ) 1 := ht ▸ (c p).map_source hxs
      obtain ⟨v, hv⟩ := hval p _ hz (by rw [(c p).left_inv hxs]; exact hx)
      -- points of the chart off both axes are in corners
      have hoff : ∀ u ∈ (c p).source, u ∉ T₀ → ∀ z, c p u = z → z.re ≠ 0 ∧ z.im ≠ 0 := by
        rintro u hu huT _ rfl
        obtain ⟨hA, hB, -, -⟩ := hax _ (ht ▸ (c p).map_source hu : c p u ∈ ball (0 : ℂ) 1)
        rw [(c p).left_inv hu] at hA hB
        refine ⟨fun hre => huT (?_ : (u : M) ∈ T), fun him => huT (?_ : (u : M) ∈ T)⟩
        · by_cases hpp : p = p₀
          · rw [if_pos hpp] at hB
            exact Or.inl (Or.inr (mem_iUnion.2 ⟨1, hB.2 hre⟩))
          · rw [if_neg hpp] at hB
            exact Or.inr (hB.2 hre)
        · by_cases hpp : p = p₀
          · rw [if_pos hpp] at hA
            exact Or.inl (Or.inr (mem_iUnion.2 ⟨0, hA.2 him⟩))
          · rw [if_neg hpp] at hA
            exact Or.inl (hA.2 him)
      refine ⟨?_, v, ?_⟩
      · -- both axes have dense complement in the disc
        have hlim : Tendsto (fun s : ℝ => (c p).symm (c p x + (s : ℂ) * (1 + Complex.I))) (𝓝[>] 0)
            (𝓝 x) := by
          have := ((c p).continuousAt_symm ((c p).map_source hxs)).tendsto.comp
            ((Continuous.tendsto' (by fun_prop : Continuous fun s : ℝ =>
              c p x + (s : ℂ) * (1 + Complex.I)) 0 (c p x) (by simp)).mono_left
                (nhdsWithin_le_nhds (s := Ioi 0)))
          rwa [(c p).left_inv hxs] at this
        refine mem_closure_of_tendsto hlim ?_
        have hsmall : ∀ᶠ s : ℝ in 𝓝[>] 0, c p x + (s : ℂ) * (1 + Complex.I) ∈ ball (0 : ℂ) 1 :=
          ((Continuous.tendsto' (by fun_prop : Continuous fun s : ℝ =>
              c p x + (s : ℂ) * (1 + Complex.I)) 0 (c p x) (by simp)).mono_left
                nhdsWithin_le_nhds).eventually (isOpen_ball.mem_nhds hz)
        have hgen : ∀ᶠ s : ℝ in 𝓝[>] 0,
            (c p x).re + s ≠ 0 ∧ (c p x).im + s ≠ 0 := by
          have hne : ∀ r : ℝ, ∀ᶠ s : ℝ in 𝓝[>] 0, r + s ≠ 0 := fun r => by
            rcases eq_or_ne r 0 with rfl | hr
            · filter_upwards [self_mem_nhdsWithin] with s (hs : (0 : ℝ) < s) using by simp [hs.ne']
            · exact ((Continuous.tendsto' (by fun_prop : Continuous fun s : ℝ => r + s) 0 r
                (by simp)).mono_left nhdsWithin_le_nhds).eventually (isOpen_ne.mem_nhds hr)
          exact (hne _).and (hne _)
        filter_upwards [hsmall, hgen] with s hs ⟨hre, him⟩ hsT
        obtain ⟨hA, hB, hA₀, hB₀⟩ := hax _ hs
        rcases hsT with w' | w'
        · by_cases hpp : p = p₀
          · rcases hA₀ hpp w' with e | e <;> simp at e
            exacts [him e, hre e]
          · rw [if_neg hpp] at hA
            have e := hA.1 w'
            simp at e
            exact him e
        · by_cases hpp : p = p₀
          · exact hB₀ hpp w'
          · rw [if_neg hpp] at hB
            have e := hB.1 w'
            simp at e
            exact hre e
      · filter_upwards [(c p).open_source.mem_nhds hxs,
          ((c p).continuousAt hxs).eventually hv] with u hu hu' huT
        obtain ⟨hre, him⟩ := hoff u hu huT _ rfl
        obtain ⟨j, hj⟩ := Manifold3.exists_mem_sector
          (mem_ball_zero_iff.1 (ht ▸ (c p).map_source hu : c p u ∈ ball (0 : ℂ) 1)) hre him
        refine (hFc (p, j) u ⟨c p u, hj, ?_⟩).trans (hu' j hj)
        simp only [(c p).left_inv hu]
    · intro y hy hne
      have hwy : w ∉ region S T (y : M) := fun hw => hne (hFw y hw)
      obtain ⟨⟨φ⟩, d, hd⟩ := hI.disc y ⟨y.2, hy⟩ hwy
      refine ⟨⟨((Topology.IsEmbedding.subtypeVal.homeomorphImage _).trans
        (Homeomorph.setCongr (hcomp y hy))).trans φ⟩, ?_⟩
      obtain ⟨q, hq, hqc⟩ := mem_closure_cornerSet h d
      refine ⟨q, closure_mono (fun x hx => ?_) hqc, ⟨d.1, hq.symm⟩⟩
      obtain ⟨x', hx', e⟩ := (hcomp y hy).symm.subset (hd hx)
      exact Subtype.ext e ▸ hx'
  funext d
  obtain ⟨u, -, hu⟩ := mem_closure_cornerSet h d
  obtain ⟨x, hx⟩ : (Subtype.val ⁻¹' cornerSet (c d.1) d.2).Nonempty :=
    closure_nonempty_iff.1 ⟨_, hu⟩
  rw [Pi.zero_apply, ← hFc d x hx]
  exact hzero x (cornerSet_subset_diff h d hx).2

include h in
/-- **A connected complement of the α-curves.** -/
theorem alpha_complement_of_isPreconnected [T2Space M] (hI : IsCellular S a b l edge P pt c w)
    (hα : IsPreconnected (S \ alphaCurves a l)) {f : Fin m × ZMod 4 → ℤ}
    (hf : ∀ d, f (faceNext edge d) = f d) (hP : ∀ d ∈ P, f d = 0)
    (he : ∀ d, ¬IsAlphaEnd p₀ d → f (edge d) = f d) : f = 0 := by
  refine eq_zero_of_isPreconnected h hI hI.isClosed_alpha subset_union_left hα
    (fun x _ hxA hx => ?_) hf hP fun p z hz hzT => ?_
  · have hxB : x ∈ betaCurves b :=
      closure_minimal (fun u hu => hu.1.resolve_left hu.2) hI.isClosed_beta hx
    exact (h.1.2.2.2 x).2 (Or.inr ⟨hxA, hxB⟩)
  · obtain ⟨hA, hB, -, hB₀⟩ := (h.2.2.1 p).2.2 z hz
    have hp : p ≠ p₀ := fun e => hB₀ e (hzT.1.resolve_left hzT.2)
    rw [if_neg hp] at hA hB
    have him : z.im ≠ 0 := fun e => hzT.2 (hA.2 e)
    have hstep : ∀ k : ZMod 4, k = 1 ∨ k = 3 → f (p, k - 1) = f (p, k) := fun k hk => by
      have hkα : ¬IsAlphaEnd p₀ (p, k) := by
        rintro (e | e | e)
        · exact hp e
        all_goals
          exact (by decide : ∀ k : ZMod 4, k = 1 ∨ k = 3 → k ≠ 0 ∧ k ≠ 2) k hk |>.elim
            fun h0 h2 => (by first | exact h0 e | exact h2 e)
      refine Eq.trans ?_ (he (p, k) hkα)
      exact (FloerAnalysis.CodeDarts.apply_edge (fun d => (h.2.2.2.2.2.1 d).1) hf (p, k)).symm
    rcases lt_or_gt_of_ne him with him | him
    · refine ⟨f (p, 2), ?_⟩
      filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds him] with z' hz' j hj
      rcases ((sector_of_re hj).2.2.2 hz') with rfl | rfl
      · rfl
      · exact ((hstep 3 (Or.inr rfl)).symm.trans (by rfl))
    · refine ⟨f (p, 1), ?_⟩
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds him] with z' hz' j hj
      rcases ((sector_of_re hj).2.2.1 hz') with rfl | rfl
      · exact (by rfl : f (p, 0) = f (p, 1 - 1)).trans (hstep 1 (Or.inl rfl))
      · rfl

include h in
/-- **A connected complement of the β-circles.** -/
theorem beta_complement_of_isPreconnected [T2Space M] (hI : IsCellular S a b l edge P pt c w)
    (hβ : IsPreconnected (S \ betaCurves b)) {f : Fin m × ZMod 4 → ℤ}
    (hf : ∀ d, f (faceNext edge d) = f d) (hP : ∀ d ∈ P, f d = 0)
    (he : ∀ d, IsAlphaEnd p₀ d → f (edge d) = f d) : f = 0 := by
  refine eq_zero_of_isPreconnected h hI hI.isClosed_beta subset_union_right hβ
    (fun x _ hxB hx => ?_) hf hP fun p z hz hzT => ?_
  · have hxA : x ∈ alphaCurves a l :=
      closure_minimal (fun u hu => hu.1.resolve_right hu.2) hI.isClosed_alpha hx
    exact (h.1.2.2.2 x).2 (Or.inr ⟨hxA, hxB⟩)
  · have hstep : ∀ k : ZMod 4, IsAlphaEnd p₀ (p, k) → f (p, k - 1) = f (p, k) := fun k hk =>
      ((FloerAnalysis.CodeDarts.apply_edge (fun d => (h.2.2.2.2.2.1 d).1) hf (p, k)).symm).trans
        (he (p, k) hk)
    obtain ⟨hA, hB, -, -⟩ := (h.2.2.1 p).2.2 z hz
    by_cases hp : p = p₀
    · have h4 : ∀ k : ZMod 4, f (p, k - 1) = f (p, k) := fun k => hstep k (Or.inl hp)
      have e1 : f (p, 0) = f (p, 1) := (by rfl : f (p, 0) = f (p, 1 - 1)).trans (h4 1)
      have e2 : f (p, 1) = f (p, 2) := (by rfl : f (p, 1) = f (p, 2 - 1)).trans (h4 2)
      have e3 : f (p, 2) = f (p, 3) := (by rfl : f (p, 2) = f (p, 3 - 1)).trans (h4 3)
      refine ⟨f (p, 0), Eventually.of_forall fun z' j _ => ?_⟩
      rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl
      exacts [rfl, e1.symm, (e1.trans e2).symm, ((e1.trans e2).trans e3).symm]
    rw [if_neg hp] at hA hB
    have hre : z.re ≠ 0 := fun e => hzT.2 (hB.2 e)
    rcases lt_or_gt_of_ne hre with hre | hre
    · refine ⟨f (p, 2), ?_⟩
      filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds hre] with z' hz' j hj
      rcases ((sector_of_re hj).2.1 hz') with rfl | rfl
      · exact (by rfl : f (p, 1) = f (p, 2 - 1)).trans (hstep 2 (Or.inr (Or.inr rfl)))
      · rfl
    · refine ⟨f (p, 0), ?_⟩
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre] with z' hz' j hj
      rcases ((sector_of_re hj).1 hz') with rfl | rfl
      · rfl
      · exact (by rfl : f (p, 3) = f (p, 0 - 1)).trans (hstep 0 (Or.inr (Or.inl rfl)))

end FloerTheory.BorderedUniqueness.CodeSquare
