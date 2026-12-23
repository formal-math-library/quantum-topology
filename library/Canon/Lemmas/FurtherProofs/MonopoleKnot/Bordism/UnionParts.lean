/-
Isomorphisms of spin-c structures on unions of two four-manifolds.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.LongComposite

/-!
# Isomorphisms of unions

Spin-c structures on a union of two four-manifolds along necks are given by structures on the parts
which are equal on the necks.  An isomorphism between two of them restricts to the parts.  There it
may be changed on the ends, so that it does not depend on the time.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.exists_isIso_map_eq`: isomorphisms which do not
  depend on the time on the ends.
* `FurtherProofs.MonopoleKnot.HasNecks.exists_isIso_parts`: the isomorphisms of the parts.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T T' : MetricFrame I M 4} {S : SpincBundle T}
  {S' : SpincBundle T'} {κ : Type*} {N : κ → SliceDatum} {ε : κ → ℝ}

/-- **Isomorphisms become constant in time** on the ends, with the values at the times `c k`. -/
theorem SpincBundle.Ends.exists_isIso_map_eq (W : S.Ends N ε) (W' : S'.Ends N ε)
    (hW : ∀ k p, 0 < ε k * p.1 → W'.map k p = W.map k p) (hT : T.IsIdentification T' (.refl M))
    {V : Set M} {hV : IsOpen V} {g : M → ℂ} (h : S.IsIso S' (.ofSet V hV) g) {c : κ → ℝ}
    (hc : ∀ k, 0 < c k) (hV1 : ∀ x, W.time x < 1 → x ∈ V)
    (hVc : ∀ k t y, 0 < ε k * t → ε k * t ≤ c k → W.map k (t, y) ∈ V) :
    ∃ f, S.IsIso S' (.refl M) f ∧
      ∀ k t y, 1 ≤ ε k * t → f (W.map k (t, y)) = g (W.map k (ε k * c k, y)) := by
  have hε (k : κ) (t : ℝ) : ε k * (ε k * t) = t := by rw [← mul_assoc, W.sign_mul_self, one_mul]
  let χ (s : ℝ) : ℝ := Real.smoothTransition (4 * s - 3)
  let θ (k : κ) (s : ℝ) : ℝ := (1 - χ s) * s + χ s * c k
  let v' (k : κ) (p : ℝ × (N k).Slice) : ℂ := g (W.map k (ε k * θ k (ε k * p.1), p.2))
  obtain ⟨v, hv⟩ := W.isEndSystem.exists_map_eq_apply v'
  have hv' {k : κ} {p : ℝ × (N k).Slice} (hp : 0 < ε k * p.1) : v (W.map k p) = v' k p :=
    hv k p ((W.mem_source_map k p).2 hp)
  have hτ {k : κ} {p : ℝ × (N k).Slice} (hp : 0 < ε k * p.1) : W.time (W.map k p) = ε k * p.1 :=
    W.isEndSystem.apply_map k p ((W.mem_source_map k p).2 hp)
  have hθ {k : κ} {s : ℝ} (hs : 0 < s) (y : (N k).Slice) :
      0 < ε k * (ε k * θ k s) ∧ W.map k (ε k * θ k s, y) ∈ V := by
    have hχ := Real.smoothTransition.nonneg (4 * s - 3)
    have hχ1 := sub_nonneg.2 (Real.smoothTransition.le_one (4 * s - 3))
    have h0 : 0 < ε k * (ε k * θ k s) :=
      ((convex_Ioi (0 : ℝ)) hs (hc k) hχ1 hχ (sub_add_cancel _ _)).trans_eq (hε k _).symm
    refine ⟨h0, ?_⟩
    rcases le_or_gt (θ k s) (c k) with h1 | h1
    · exact hVc k _ y h0 ((hε k _).trans_le h1)
    · refine hV1 _ ((hτ h0).trans_lt ((hε k _).trans_lt (lt_of_not_ge fun h2 => h1.not_ge ?_)))
      rcases le_or_gt 1 s with h3 | h3
      · simp only [θ, show χ s = 1 from Real.smoothTransition.one_of_one_le (by linarith)]
        linarith
      · have h4 : θ k s ≤ max s (c k) := (convex_Iic (max s (c k))) (mem_Iic.2 (le_max_left _ _))
          (mem_Iic.2 (le_max_right _ _)) hχ1 hχ (sub_add_cancel _ _)
        exact (le_max_iff.1 h4).resolve_left fun h5 => by linarith
  -- the isomorphism is smooth on the ends
  let i (k : κ) : OpenPartialHomeomorph M M := (W.map k).symm.trans (W'.map k)
  have hi (k : κ) : S.IsIso S' (i k) 1 := .of_isIdentification
    ((W.isIdentification_plus k).symm.trans (W'.isIdentification_plus k))
  have hi' {k : κ} {p : ℝ × (N k).Slice} (hp : 0 < ε k * p.1) :
      W.map k p ∈ (i k).source ∧ i k (W.map k p) = W.map k p := by
    have h1 := (W.map k).left_inv ((W.mem_source_map k p).2 hp)
    refine ⟨⟨(W.map k).map_source ((W.mem_source_map k p).2 hp), ?_⟩, ?_⟩
    · exact (congrArg (· ∈ (W'.map k).source) h1).mpr ((W'.mem_source_map k p).2 hp)
    · exact (congrArg (W'.map k) h1).trans (hW k p hp)
  have hi'' {k : κ} {x : M} (hx : x ∈ (i k).source) : i k x = x := by
    have h1 := (W.map k).map_target hx.1
    rw [← (W.map k).right_inv hx.1]
    exact (hi' ((W.mem_source_map k _).1 h1)).2
  have h1 {k : κ} {p : ℝ × (N k).Slice} (hp : 0 < ε k * p.1) (hpV : W.map k p ∈ V) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ (fun q => g (W.map k q)) p := by
    have h2 := (h.restrOpen (i k).open_source).contMDiffAt_div ((hi k).mono (fun _ hx => hx.2)
      fun x hx => (hi'' hx.2).symm) ⟨hpV, (hi' hp).1⟩
    simp only [Pi.one_apply, div_one] at h2
    exact h2.comp p
      ((W.isIdentification k).trivial (V := ℝ) |>.contMDiffAt ((W.mem_source_map k p).2 hp))
  have hv1 {k : κ} {p : ℝ × (N k).Slice} (hp : 0 < ε k * p.1) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ (v' k) p := by
    have h2 : ContDiff ℝ ∞ fun t => ε k * θ k (ε k * t) := by
      have h3 : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (by fun_prop)
      fun_prop
    obtain ⟨h3, h4⟩ := hθ hp p.2
    exact ContMDiffAt.comp p (f := fun q : ℝ × (N k).Slice => (ε k * θ k (ε k * q.1), q.2))
      (h1 h3 h4) (((h2.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd) p)
  refine ⟨fun x => if W.time x < 1 / 2 then g x else v x, isIso_of_nhds hT fun x _ => ?_,
    fun k t y ht => ?_⟩
  · rcases lt_or_ge (W.time x) (3 / 4) with hx | hx
    · refine ⟨_, g, hV1 x (by linarith), h, ?_⟩
      filter_upwards [(isOpen_lt W.isEndSystem.contMDiff.continuous continuous_const).mem_nhds hx]
        with y (hy : W.time y < 3 / 4)
      refine ⟨rfl, ?_⟩
      split_ifs with h2
      · rfl
      · obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq (x := y) (by linarith)
        have hp' := (W.mem_source_map k p).1 hp
        have h3 : χ (ε k * p.1) = 0 := Real.smoothTransition.zero_of_nonpos (by
          have := (hτ hp').symm.trans_lt hy
          linarith)
        refine (hv' hp').trans ?_
        simp only [v', θ, h3, sub_zero, one_mul, zero_mul, add_zero, hε]
    · obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq (x := x) (by linarith)
      have hp' := (W.mem_source_map k p).1 hp
      refine ⟨i k, _, (hi' hp').1, (hi k).mul (g' := fun x => v' k ((W.map k).symm x))
        (fun x hx => ?_) fun x hx => ?_, ?_⟩
      · have hq := (W.map k).map_target hx.1
        have h2 := ((W.isIdentification k).trivial (V := ℝ)).contMDiffAt_symm hq
        rw [(W.map k).right_inv hx.1] at h2
        exact (hv1 ((W.mem_source_map k _).1 hq)).comp x h2
      · exact h.norm_eq_one _ (hθ ((W.mem_source_map k _).1 ((W.map k).map_target hx.1)) _).2
      · filter_upwards [(i k).open_source.mem_nhds (hi' hp').1, (isOpen_lt continuous_const
          W.isEndSystem.contMDiff.continuous).mem_nhds (show 1 / 2 < W.time _ by linarith)]
          with y hy (hy1 : 1 / 2 < W.time y)
        refine ⟨hi'' hy, ?_⟩
        rw [if_neg hy1.not_gt]
        have hq := (W.map k).map_target hy.1
        have h2 := hv' ((W.mem_source_map k _).1 hq)
        rw [(W.map k).right_inv hy.1] at h2
        exact h2.trans (mul_one _).symm
  · have h0 := one_pos.trans_le ht
    have h2 : χ (ε k * t) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    dsimp only
    rw [hτ h0, if_neg (by linarith), hv' h0]
    simp only [v', θ, h2, sub_self, zero_mul, zero_add, one_mul]

section Necks

variable {L R M : Type*} [TopologicalSpace L] [TopologicalSpace R] [TopologicalSpace M]
  [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) L]
  [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) R]
  [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M]
  [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ L] [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ R]
  [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ M] {T₁ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) L 4}
  {T₂ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) R 4} {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {K : Type*} {Z : K → FramedSlice} {ε ε' : K → ℝ} {e : ∀ k, (Z k).EndOf T₁ (ε k)}
  {e' : ∀ k, (Z k).EndOf T₂ (ε' k)} {j : OpenPartialHomeomorph L M} {j' : OpenPartialHomeomorph R M}
  {r : ℝ} {N : ∀ k, (Z k).Datum} {κ κ' : Type*} {N₁ : κ → SliceDatum} {N₂ : κ' → SliceDatum}
  {ε₁ : κ → ℝ} {ε₂ : κ' → ℝ}

/-- An isomorphism on a part without the later part of the necks. -/
private theorem HasNecks.exists_isIso_map_eq (h : HasNecks e e' T j j' r)
    {U U' : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) L 4} {S : SpincBundle U} {S' : SpincBundle U'}
    {W : S.Ends (Sum.elim (fun k => (N k).toSliceDatum) N₁) (Sum.elim ε ε₁)}
    {W' : S'.Ends (Sum.elim (fun k => (N k).toSliceDatum) N₁) (Sum.elim ε ε₁)}
    (hW : ∀ k p, 0 < ε k * p.1 → W.map (.inl k) p = (e k).map (p.1 + ε k, p.2))
    (hW' : ∀ k p, 0 < Sum.elim ε ε₁ k * p.1 → W'.map k p = W.map k p)
    (hU : U.IsIdentification U' (.refl L)) {g : L → ℂ}
    (hg : S.IsIso S' (.ofSet j.source j.open_source) g) :
    ∃ f, S.IsIso S' (.refl L) f ∧
      (∀ k t y, 1 ≤ ε k * t → f (W.map (.inl k) (t, y)) = g ((e k).map (ε k * ((r + 3) / 2), y))) ∧
      ∀ k t y, 1 ≤ ε₁ k * t →
        f (W.map (.inr k) (t, y)) = g (W.map (.inr k) (ε₁ k * (1 / 2), y)) := by
  have hr := h.three_lt
  have hε (k : K) (t : ℝ) : ε k * (ε k * t) = t := by rw [← mul_assoc, h.sign_mul_self, one_mul]
  -- the times on the necks
  have h0 {k : K} {t : ℝ} (ht : 0 < t) (y : (Z k).Slice) :
      W.map (.inl k) (ε k * t, y) = (e k).map (ε k * (t + 1), y) := by
    rw [hW k (ε k * t, y) (ht.trans_eq (hε k t).symm), mul_add_one]
  have hτ (k : K ⊕ κ) {t : ℝ} (ht : 0 < Sum.elim ε ε₁ k * t)
      (y : (Sum.elim (fun k => (N k).toSliceDatum) N₁ k).Slice) :
      W.time (W.map k (t, y)) = Sum.elim ε ε₁ k * t :=
    W.isEndSystem.apply_map k (t, y) ((W.mem_source_map k _).2 ht)
  have hV (x : L) (hx : W.time x < 1) : x ∈ j.source := by
    rw [h.source_left]
    rintro ⟨k, t, y, ht, rfl⟩
    have h1 := hτ (.inl k) (t := ε k * (t - 1)) (by simp [hε]; linarith) y
    rw [h0 (by linarith), sub_add_cancel] at h1
    simp [hε] at h1
    linarith
  obtain ⟨f, hf, h1⟩ := W.exists_isIso_map_eq W' hW' hU hg
    (c := Sum.elim (fun _ => (r + 1) / 2) fun _ => 1 / 2)
    (by rintro (k | k) <;> simp; linarith) hV (by
      rintro (k | k) t y h1 (h2 : _ ≤ _)
      · obtain ⟨s, rfl⟩ : ∃ s, ε k * s = t := ⟨_, hε k t⟩
        simp only [Sum.elim_inl, hε] at h1 h2
        exact (congrArg (· ∈ j.source) (h0 h1 y)).mpr
          (h.mem_source_trans (by linarith) (by linarith)).2
      · exact hV _ ((hτ (.inr k) h1 y).trans_lt (h2.trans_lt (by norm_num))))
  refine ⟨f, hf, fun k t y ht => ?_, fun k t y ht => h1 (.inr k) t y ht⟩
  refine (h1 (.inl k) t y ht).trans (congrArg g ((h0 (t := (r + 1) / 2) (by linarith) y).trans ?_))
  rw [show (r + 1) / 2 + 1 = (r + 3) / 2 by ring]

/-- Isomorphisms of structures which restrict to given ones on a part. -/
private theorem isIso_ofSet {L M : Type*} [TopologicalSpace L] [TopologicalSpace M]
    [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) L]
    [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M]
    [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ L] [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ M]
    {U U' : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) L 4} {S₁ : SpincBundle U} {S₁' : SpincBundle U'}
    {V V' : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {S : SpincBundle V} {S' : SpincBundle V'}
    {j : OpenPartialHomeomorph L M} {γ γ' g : M → ℂ} (h : S₁.IsIso S j fun x => γ (j x))
    (h' : S₁'.IsIso S' j fun x => γ' (j x)) (hg : S.IsIso S' (.refl M) g) :
    S₁.IsIso S₁' (.ofSet j.source j.open_source) fun x => γ (j x) * g (j x) * (γ' (j x))⁻¹ := by
  have h1 := (h.trans hg).trans h'.symm
  have h2 {x : L} (hx : x ∈ j.source) : j.symm (j x) = x := j.left_inv hx
  have h3 : j.source ⊆ ((j.trans (.refl M)).trans j.symm).source := fun x hx =>
    ⟨⟨hx, trivial⟩, j.map_source hx⟩
  refine SpincBundle.isIso_of_nhds (h1.mono (i := .ofSet j.source j.open_source) h3 fun x hx =>
    (h2 hx).symm).toIsIdentification fun x hx => ⟨_, _, h3 hx, h1, ?_⟩
  filter_upwards [j.open_source.mem_nhds hx] with y hy
  refine ⟨h2 hy, ?_⟩
  show _ = γ (j y) * g (j y) * (γ' (j (j.symm (j y))))⁻¹
  rw [h2 hy]

/-- **Isomorphisms of unions** are isomorphisms of the parts which agree far out on the necks. -/
theorem HasNecks.exists_isIso_parts (h : HasNecks e e' T j j' r)
    {U₁ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) L 4} {U₂ U₂' : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) R 4}
    {S₁ : SpincBundle U₁} {S₂ : SpincBundle U₂} {S₂' : SpincBundle U₂'}
    {W₁ : S₁.Ends (Sum.elim (fun k => (N k).toSliceDatum) N₁) (Sum.elim ε ε₁)}
    {W₂ : S₂.Ends (Sum.elim (fun k => (N k).toSliceDatum) N₂) (Sum.elim ε' ε₂)}
    {W₂' : S₂'.Ends (Sum.elim (fun k => (N k).toSliceDatum) N₂) (Sum.elim ε' ε₂)}
    (hW₁ : ∀ k p, 0 < ε k * p.1 → W₁.map (.inl k) p = (e k).map (p.1 + ε k, p.2))
    (hW₂ : ∀ k p, 0 < ε' k * p.1 → W₂.map (.inl k) p = (e' k).map (p.1 + ε' k, p.2))
    (hW₂' : ∀ k p, 0 < Sum.elim ε' ε₂ k * p.1 → W₂'.map k p = W₂.map k p)
    (hU : U₂.IsIdentification U₂' (.refl R)) {V V' : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
    {S : SpincBundle V} {S' : SpincBundle V'} (hS : S.IsUnionOf S₁ S₂ j j')
    (hS' : S'.IsUnionOf S₁ S₂' j j') {g : M → ℂ} (hg : S.IsIso S' (.refl M) g) :
    ∃ (u : L → ℂ) (w : R → ℂ) (q : ∀ k, (Z k).Slice → ℂ) (q₁ : ∀ k, (N₁ k).Slice → ℂ)
      (q₂ : ∀ k, (N₂ k).Slice → ℂ), S₁.IsIso S₁ (.refl L) u ∧ S₂.IsIso S₂' (.refl R) w ∧
      (∀ k t y, 1 ≤ ε k * t → u (W₁.map (.inl k) (t, y)) = q k y) ∧
      (∀ k t y, 1 ≤ ε' k * t → w (W₂.map (.inl k) (t, y)) = q k y) ∧
      (∀ k t y, 1 ≤ ε₁ k * t → u (W₁.map (.inr k) (t, y)) = q₁ k y) ∧
      ∀ k t y, 1 ≤ ε₂ k * t → w (W₂.map (.inr k) (t, y)) = q₂ k y := by
  obtain ⟨γ, h1, h2⟩ := hS
  obtain ⟨γ', h1', h2'⟩ := hS'
  obtain ⟨u, hu, hu1, hu2⟩ := h.exists_isIso_map_eq (W := W₁) (W' := W₁) hW₁ (fun _ _ _ => rfl)
    (MetricFrame.isIdentification_refl_iff.2 rfl) (isIso_ofSet h1 h1' hg)
  obtain ⟨w, hw, hw1, hw2⟩ := h.symm.exists_isIso_map_eq (W := W₂) (W' := W₂') hW₂ hW₂' hU
    (isIso_ofSet h2 h2' hg)
  refine ⟨u, w, _, _, _, hu, hw, hu1, fun k t y ht => (hw1 k t y ht).trans ?_, hu2, hw2⟩
  have hr := h.three_lt
  exact congrArg (fun p => γ p * g p * (γ' p)⁻¹)
    (h.apply_eq k ((r + 3) / 2) ((r + 3) / 2) y (by linarith) (by linarith) (by ring)).symm

end Necks

end FurtherProofs.MonopoleKnot
