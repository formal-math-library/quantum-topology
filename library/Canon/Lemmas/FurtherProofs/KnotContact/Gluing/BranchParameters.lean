/-
The motions that match the ends of discs near a building with a middle disc with those of its discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.BranchScales
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.CurveEnds

/-!
# Parameters near a branch

Let discs converge to a branch.  There are small motions of its discs that carry their punctures to
those of the converging discs, with dilations for which the discs come near each other at the ends
with a rate.

## Main definitions

* `KnotContact.Gluing.IsMatchedBranch`: the parameters of these motions.

## Main results

* `KnotContact.Gluing.MarkedDisc.IsSpread.exists_isMatched`: the motions of one disc.
* `KnotContact.Gluing.IsBranch.exists_parameters`: the motions of all discs of a branch.
-/

open Set Filter Topology Metric Bornology Asymptotics

noncomputable section

namespace KnotContact.Gluing

open Compactness (Cylinders IsEndDisc IsSetting Target TendstoDisc)

/-- The motion of the disc `D` with the parameters `θ` carries its punctures to the points `a`.  At
the punctures other than the points `p i` the map `u` comes near `D` after the motion. -/
structure MarkedDisc.IsMatched {ι : Type*} {k n : ℕ} (D : MarkedDisc k n) (p : ι → Fin k) (δ : ℝ)
    (a : Fin k → ℝ) (u : ℂ → Phase) (θ : Fin k × Fin 2 → ℝ) : Prop where
  shift : ∀ j, D.radius * θ (j, 0) = a j - D.point j
  pos : ∀ j ∉ range p, 0 < 1 + θ (j, 1)
  rate : ∀ j ∉ range p, (fun z : ℂ => jetDist ‖z - D.point j‖ D.map
    (fun y => u (a j + (1 + θ (j, 1) : ℝ) * (y - D.point j))) z)
      =O[𝓝[upperHalf \ {(D.point j : ℂ)}] (D.point j : ℂ)] fun z => ‖z - D.point j‖ ^ δ

section

variable {𝒯 : Set Target} {L : Set Phase} {R δ : ℝ} {ι ν : Type*} {V : Cylinders ν}

/-- **The motions of one disc** for discs `u m` that converge to it, with given dilations at the
punctures `p i`. -/
theorem MarkedDisc.IsSpread.exists_isMatched {k n : ℕ} {D : MarkedDisc k n} (hD : D.IsSpread)
    (hV : IsSetting 𝒯 L R V) (hr : HasRate 𝒯 L R V δ) {S : ℕ → Set ℂ} {a : ℕ → Fin k → ℝ}
    {u : ℕ → ℂ → Phase} (h : TendstoDisc S a u D.point D.map) {p : ι → Fin k} (hp : p.Injective)
    {d : ℕ → ι → ℝ} (hd : ∀ i, Tendsto (fun m => d m i) atTop (𝓝 1)) {e : Fin k → ν}
    (hS : ∀ j ∉ range p, ∀ᶠ m in atTop, ∀ᶠ z in 𝓝[upperHalf \ {(a m j : ℂ)}] (a m j : ℂ), z ∈ S m)
    (hu : ∀ j ∉ range p, ∀ m, HasCylinderAt 𝒯 L R V (e j) (a m j) (u m))
    (hw : ∀ j, HasCylinderAt 𝒯 L R V (e j) (D.point j) D.map) :
    ∃ θ : ℕ → Fin k × Fin 2 → ℝ, Tendsto θ atTop (𝓝 0) ∧ (∀ m i, 1 + θ m (p i, 1) = d m i) ∧
      ∀ m, D.IsMatched p δ (a m) (u m) (θ m) := by
  have h1 (j : Fin k) : ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 1) ∧ (∀ i, p i = j → ∀ m, f m = d m i) ∧
      (j ∉ range p → ∀ m, 0 < f m ∧ (fun z : ℂ => jetDist ‖z - D.point j‖ D.map
        (fun y => u m (a m j + f m * (y - D.point j))) z)
          =O[𝓝[upperHalf \ {(D.point j : ℂ)}] (D.point j : ℂ)] fun z => ‖z - D.point j‖ ^ δ) := by
    by_cases hj : j ∈ range p
    · obtain ⟨i, rfl⟩ := hj
      exact ⟨_, hd i, fun i' hi' m => by rw [hp hi'], fun hi => absurd ⟨i, rfl⟩ hi⟩
    · obtain ⟨f, hf, hf'⟩ := h.exists_rate hV hr j (hS j hj) (hu j hj) (hw j)
      exact ⟨f, hf, fun i hi => absurd ⟨i, hi⟩ hj, fun _ => hf'⟩
  choose f hf hfp hfr using h1
  refine ⟨fun m x => if x.2 = 0 then (a m x.1 - D.point x.1) / D.radius else f x.1 m - 1, ?_,
    fun m i => ?_, fun m => ⟨fun j => ?_, fun j hj => ?_, fun j hj => ?_⟩⟩
  · refine tendsto_pi_nhds.2 fun ⟨j, l⟩ => ?_
    by_cases hl : l = 0
    · simpa [hl] using ((h.tendsto_point j).sub_const (D.point j)).div_const D.radius
    · simpa [hl] using (hf j).sub_const 1
  · simpa using hfp (p i) i rfl m
  · simp [mul_div_cancel₀ _ hD.radius_pos.ne']
  · simpa using (hfr j hj m).1
  · simpa using (hfr j hj m).2

end

variable {ι ν : Type} {k₀ k₁ n₀ n₁ : ℕ} {k' n' : ι → ℕ}

/-- The motions of the discs of a branch with the parameters `θ₀`, `θ₁` and `θ' i` match these discs
with the disc `u`, which sees them as in `KnotContact.Gluing.TendstoLevels`.  It is compared with
maps in which they have the scales `l` and `lam i`. -/
structure IsMatchedBranch (D₀ : MarkedDisc k₀ n₀) (D₁ : MarkedDisc k₁ n₁)
    (E : ∀ i, MarkedDisc (k' i) (n' i)) (p₀ : Fin k₀) (p : ι → Fin k₁) (δ c l : ℝ) (lam : ι → ℝ)
    (u : ℂ → Phase) (x t : ℝ) (x' t' : ι → ℝ) (q₀ : Fin k₀ → ℝ) (q₁ : Fin k₁ → ℝ)
    (q' : ∀ i, Fin (k' i) → ℝ) (θ₀ : Fin k₀ × Fin 2 ⊕ Unit → ℝ) (θ₁ : Fin k₁ × Fin 2 → ℝ)
    (θ' : ∀ i, Fin (k' i) × Fin 2 → ℝ) : Prop where
  dilation : 1 + θ₀ (.inl (p₀, 1)) = t / l ∧ ∀ i, 1 + θ₁ (p i, 1) = t' i / t / lam i
  first : D₀.IsMatched (fun _ : Unit => p₀) δ q₀ u fun j => θ₀ (.inl j)
  middle : D₁.IsMatched p δ q₁ (fun z => scaleFibre c (u (x + t * z))) θ₁
  last : ∀ i, (E i).IsMatched Empty.elim δ (q' i) (fun z => u (x' i + t' i * z)) (θ' i)
  top : (fun z : ℂ => jetDist ‖z‖ D₀.map (fun y => u ((1 + θ₀ (.inr ()) : ℝ) * y)) z)
    =O[cobounded ℂ ⊓ 𝓟 upperHalf] fun z => ‖z‖ ^ (-δ)

variable [Fintype ι] [DecidableEq ι] {𝒯 : Set Target} {L : Set Phase} {R δ δ₀ : ℝ} {V : Cylinders ν}
  {N : Phase → Phase} {D₀ : MarkedDisc k₀ n₀} {D₁ : MarkedDisc k₁ n₁}
  {E : ∀ i, MarkedDisc (k' i) (n' i)} {p₀ : Fin k₀} {p : ι → Fin k₁} {c : ν} {e₀ : Fin k₀ → ν}
  {e₁ : Fin k₁ → ν} {e' : ∀ i, Fin (k' i) → ν} {σ : ℝ} {T : Target} {s : ℕ → ℝ}
  {y : ℕ → BranchIndex p₀ p k' → ℝ} {u : ℕ → ℂ → Phase} {x t : ℕ → ℝ} {x' t' : ℕ → ι → ℝ}
  {q₀ : ℕ → Fin k₀ → ℝ} {q₁ : ℕ → Fin k₁ → ℝ} {q' : ∀ i, ℕ → Fin (k' i) → ℝ}

omit [DecidableEq ι] in
/-- The ends of the converging discs, in the coordinates of the discs of the branch. -/
theorem TendstoLevels.hasCylinderAt (hl : TendstoLevels D₀ D₁ E p₀ p σ s y u x t x' t' q₀ q₁ q')
    (hV : IsSetting 𝒯 L R V) (hT : T ∈ 𝒯) {m : ℕ}
    (hu : IsEndDisc T L R V (y m) c (branchEnds p₀ p e₀ e₁ e') (u m)) :
    (∀ j ≠ p₀, HasCylinderAt 𝒯 L R V (e₀ j) (q₀ m j) (u m)) ∧
    (∀ j ∉ range p, HasCylinderAt 𝒯 L R V (e₁ j) (q₁ m j) fun z =>
      scaleFibre (Real.exp (σ * s m)) (u m (x m + t m * z))) ∧
    ∀ i j, HasCylinderAt 𝒯 L R V (e' i j) (q' i m j) fun z => u m (x' m i + t' m i * z) := by
  have haff (a b d : ℝ) (z : ℂ) : ((a + b * d : ℝ) : ℂ) + b * (z - d) = a + b * z := by
    push_cast
    ring
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun i j => ?_⟩
  · rw [(hl.point m).1 ⟨j, hj⟩]
    exact hu.hasCylinderAt hT (.inl ⟨j, hj⟩)
  · have h1 := (hu.hasCylinderAt hT (.inr (.inl ⟨j, hj⟩))).comp_affine hV
      (Real.exp_pos (σ * s m)) (hl.pos m).1 (q₁ m j)
    rw [← (hl.point m).2.1 ⟨j, hj⟩] at h1
    simp only [haff] at h1
    exact h1
  · have h1 := (hu.hasCylinderAt hT (.inr (.inr ⟨i, j⟩))).comp_affine hV one_pos
      ((hl.pos m).2 i) (q' i m j)
    rw [← (hl.point m).2.2 i j] at h1
    simp only [haff, scaleFibre, one_smul] at h1
    exact h1

/-- **The motions of the discs of a branch** for discs that converge to it. -/
theorem IsBranch.exists_parameters (h : IsBranch 𝒯 L R V N D₀ D₁ E p₀ p c e₀ e₁ e' σ T)
    (hV : IsSetting 𝒯 L R V) (hr : HasRate 𝒯 L R V δ₀) (hδ₀ : 0 < δ₀)
    (M : BranchMap 𝒯 L N V δ δ₀ D₀ D₁ E p₀ p e₀ e₁ σ T)
    (hu : ∀ m, IsEndDisc T L R V (y m) c (branchEnds p₀ p e₀ e₁ e') (u m))
    (hl : TendstoLevels D₀ D₁ E p₀ p σ s y u x t x' t' q₀ q₁ q') :
    ∃ (θ₀ : ℕ → Fin k₀ × Fin 2 ⊕ Unit → ℝ) (θ₁ : ℕ → Fin k₁ × Fin 2 → ℝ)
      (θ' : ∀ i, ℕ → Fin (k' i) × Fin 2 → ℝ),
      (Tendsto θ₀ atTop (𝓝 0) ∧ Tendsto θ₁ atTop (𝓝 0) ∧ ∀ i, Tendsto (θ' i) atTop (𝓝 0)) ∧
      ∀ m, IsMatchedBranch D₀ D₁ E p₀ p δ₀ (Real.exp (σ * s m)) (M.scale (s m)) (M.scale' (s m))
        (u m) (x m) (t m) (x' m) (t' m) (q₀ m) (q₁ m) (fun i => q' i m) (θ₀ m) (θ₁ m)
        fun i => θ' i m := by
  have := h.subsingleton
  obtain ⟨hT, hT₀, hT₁, hT'⟩ := h.mem
  obtain ⟨hD₀, hD₁, hE⟩ := h.isRegular
  obtain ⟨hd₀, hd₁⟩ := hl.tendsto_div_scale M hδ₀
  -- points near a puncture of the converging discs
  have hne (m : ℕ) {X S b : ℝ} (hS : 0 < S) {i : BranchIndex p₀ p k'} (hb : X + S * b = y m i) :
      ∀ᶠ z in 𝓝[upperHalf \ {(b : ℂ)}] (b : ℂ), z ∈ upperHalf ∧ ∀ j, (X + S * z : ℂ) ≠ y m j := by
    have h1 (j : BranchIndex p₀ p k') (hj : j ≠ i) :
        ∀ᶠ z in 𝓝 (b : ℂ), (X + S * z : ℂ) ≠ y m j := by
      refine (by fun_prop : Continuous fun z : ℂ => (X + S * z : ℂ)).continuousAt.eventually_ne ?_
      rw [← Complex.ofReal_mul, ← Complex.ofReal_add, hb]
      exact fun h2 => hj ((hu m).1 (Complex.ofReal_injective h2)).symm
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_all.2 fun j =>
      eventually_imp_distrib_left.2 (h1 j))] with z hz hz'
    refine ⟨hz.1, fun j => ?_⟩
    by_cases hj : j = i
    · rw [hj, ← hb, Complex.ofReal_add, Complex.ofReal_mul]
      exact fun h2 => hz.2 (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hS.ne') (add_left_cancel h2))
    · exact hz' j hj
  have ht m := (hl.pos m).1
  have ht' m := (hl.pos m).2
  have hsqrt : Tendsto (fun m => √(t m)) atTop (𝓝 0) := by simpa using hl.tendsto_unit.1.sqrt
  have hsqrt' i : Tendsto (fun m => √(t' m i / t m)) atTop (𝓝 0) := by
    simpa using (hl.tendsto_unit.2 i).sqrt
  have hsep {k : ℕ} {q : ℕ → Fin k → ℝ} {b : Fin k → ℝ} (hb : b.Injective)
      (hq : ∀ j, Tendsto (fun m => q m j) atTop (𝓝 (b j))) {j l : Fin k} (hjl : j ≠ l) {f : ℕ → ℝ}
      (hf : Tendsto f atTop (𝓝 0)) : ∀ᶠ m in atTop, f m < ‖(q m j - q m l : ℂ)‖ := by
    have h1 := ((hq j).sub (hq l)).abs
    filter_upwards [hf.eventually_lt h1 (abs_pos.2 (sub_ne_zero.2 (hb.ne hjl)))] with m hm
    rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hsmall {f q : ℕ → ℝ} {b : ℝ} (hf : Tendsto f atTop (𝓝 0)) (hq : Tendsto q atTop (𝓝 b)) :
      ∀ᶠ m in atTop, f m * ‖(q m : ℂ)‖ < 1 := by
    refine Tendsto.eventually_lt_const one_pos ?_
    simpa using hf.mul hq.abs
  have hcyl m := hl.hasCylinderAt hV hT (hu m)
  -- the first disc
  have hq₀ := (hl.first 1 le_rfl).tendsto_point
  have hS₀ : ∀ j ∉ range fun _ : Unit => p₀, ∀ᶠ m in atTop,
      ∀ᶠ z in 𝓝[upperHalf \ {(q₀ m j : ℂ)}] (q₀ m j : ℂ),
        z ∈ {z | z ∈ upperHalf ∧ (∀ j, z ≠ y m j) ∧ √(t m) ≤ 1 * ‖z - x m‖} := by
    intro j hj
    have hj' : j ≠ p₀ := fun h1 => hj ⟨(), h1.symm⟩
    filter_upwards [hsep h.strictMono.1.injective hq₀ hj' hsqrt] with m hm
    rw [(hl.joint m).1] at hm
    filter_upwards [hne m (X := 0) one_pos (i := .inl ⟨j, hj'⟩)
      (by rw [zero_add, one_mul, (hl.point m).1 ⟨j, hj'⟩]), nhdsWithin_le_nhds ((continuous_id.sub
        continuous_const).norm.continuousAt.eventually_const_lt hm)] with z hz hz'
    exact ⟨hz.1, by simpa using hz.2, by simpa using hz'.le⟩
  obtain ⟨θ₀, hθ₀, hθ₀d, hθ₀m⟩ := hD₀.1.exists_isMatched (p := fun _ : Unit => p₀) hV hr
    (hl.first 1 le_rfl) (fun _ _ _ => rfl) (fun _ => hd₀) hS₀ (fun j hj m => (hcyl m).1 j fun h1 =>
      hj ⟨(), h1.symm⟩) (h.isEndDisc.hasCylinderAt hT₀)
  obtain ⟨d, hd, hdr⟩ := (hl.first 1 le_rfl).exists_rate_top hV hr (.of_forall fun m => by
    filter_upwards [mem_inf_of_right (mem_principal_self upperHalf), mem_inf_of_left
      (eventually_all.2 fun j => eventually_ne_cobounded (y m j : ℂ)), mem_inf_of_left
        ((tendsto_norm_cobounded_atTop.comp (tendsto_sub_const_cobounded
          (x m : ℂ))).eventually_ge_atTop √(t m))] with z hz hz' hz''
    exact ⟨hz, hz', by simpa using hz''⟩)
    (fun m => (hu m).hasCylinderAtTop hT) (h.isEndDisc.hasCylinderAtTop hT₀)
  -- the middle disc
  have hq₁ := (hl.middle 1 le_rfl).tendsto_point
  have hS₁ : ∀ j ∉ range p, ∀ᶠ m in atTop, ∀ᶠ z in 𝓝[upperHalf \ {(q₁ m j : ℂ)}] (q₁ m j : ℂ),
      z ∈ {z | z ∈ upperHalf ∧ (∀ j, (x m + t m * z : ℂ) ≠ y m j) ∧ √(t m) * ‖z‖ ≤ 1 ∧
        ∀ i, √(t' m i / t m) ≤ 1 * ‖z - q₁ m (p i)‖} := by
    intro j hj
    filter_upwards [hsmall hsqrt (hq₁ j), eventually_all.2 fun i =>
      hsep h.strictMono.2.1.injective hq₁ (fun h1 => hj ⟨i, h1.symm⟩) (hsqrt' i)] with m hm hm'
    filter_upwards [hne m (ht m) ((hl.point m).2.1 ⟨j, hj⟩), nhdsWithin_le_nhds
      ((continuous_const.mul continuous_norm).continuousAt.eventually_lt_const hm),
      nhdsWithin_le_nhds (eventually_all.2 fun i => (continuous_id.sub
        continuous_const).norm.continuousAt.eventually_const_lt (hm' i))] with z hz hz' hz''
    exact ⟨hz.1, hz.2, hz'.le, fun i => by simpa using (hz'' i).le⟩
  obtain ⟨θ₁, hθ₁, hθ₁d, hθ₁m⟩ := hD₁.1.exists_isMatched hV hr (hl.middle 1 le_rfl) h.injective
    hd₁ hS₁ (fun j hj m => (hcyl m).2.1 j hj) (h.isEndDisc_middle.hasCylinderAt hT₁)
  -- the last discs
  have hS' i : ∀ j ∉ range (Empty.elim : Empty → Fin (k' i)), ∀ᶠ m in atTop,
      ∀ᶠ z in 𝓝[upperHalf \ {(q' i m j : ℂ)}] (q' i m j : ℂ), z ∈ {z | z ∈ upperHalf ∧
        (∀ j, (x' m i + t' m i * z : ℂ) ≠ y m j) ∧ √(t' m i / t m) * ‖z‖ ≤ 1} := by
    intro j hj
    filter_upwards [hsmall (hsqrt' i) ((hl.last 1 le_rfl i).tendsto_point j)] with m hm
    filter_upwards [hne m (ht' m i) ((hl.point m).2.2 i j), nhdsWithin_le_nhds
      ((continuous_const.mul continuous_norm).continuousAt.eventually_lt_const hm)] with z hz hz'
    exact ⟨hz.1, hz.2, hz'.le⟩
  choose θ' hθ' _ hθ'm using fun i => (hE i).1.exists_isMatched hV hr (hl.last 1 le_rfl i)
    (fun i => i.elim) (d := fun _ => Empty.elim) (fun i => i.elim) (hS' i)
      (fun j _ m => (hcyl m).2.2 i j) ((h.isEndDisc_last i).hasCylinderAt (hT' i))
  refine ⟨fun m => Sum.elim (θ₀ m) fun _ => d m - 1, θ₁, θ', ⟨?_, hθ₁, hθ'⟩, fun m =>
    ⟨⟨hθ₀d m (), hθ₁d m⟩, hθ₀m m, hθ₁m m, fun i => hθ'm i m, ?_⟩⟩
  · refine tendsto_pi_nhds.2 (Sum.rec (fun j => ?_) fun _ => ?_)
    · exact tendsto_pi_nhds.1 hθ₀ j
    · simpa using hd.sub_const 1
  · simpa using (hdr m).2

end KnotContact.Gluing

end
