/-
Places of the half plane from which discs near a building converge to a disc.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.HalfMaps
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.UniqueLimits

/-!
# Places with discs

Discs that converge to a building of two levels may converge to another disc, too, after Möbius
transformations and scalings.  If these move apart from the places of all discs of the building, the
limit is a cylinder up to a Möbius transformation, and it has no energy, since the energies of the
discs of the building add up to that of the sequence.  Otherwise the limit is one of these discs up
to a symmetry.

## Main results

* `KnotContact.Compactness.IsSetting.eq_one_of_tendsto_cocompact`,
  `KnotContact.Compactness.IsSetting.le_sum_action_of_tendsto_cocompact`: places that move apart.
* `KnotContact.Compactness.IsSetting.exists_seen_move`: places with discs.
-/

open Filter Topology UpperHalfPlane
open scoped MatrixGroups

noncomputable section

namespace KnotContact.Compactness

variable {ι κ κ₁ : Type*} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι}
  {T : ℕ → Target} {T' : Target} {T'' : κ₁ → Target} {f : κ → κ₁} {A : Set κ₁} {e : κ → ι}
  {e₁ : κ₁ → ι} {a : ℕ → κ → ℝ} {u : ℕ → ℂ → Phase} {b : κ₁ → ℝ} {w : ℂ → Phase} {b' : κ → ℝ}
  {w' : κ₁ → ℂ → Phase} {q t s r : ℕ → κ₁ → ℝ} {c : ι}

/-- A disc seen from a place that moves apart from all discs of a building has one puncture. -/
theorem IsSetting.eq_one_of_tendsto_cocompact (h : IsSetting 𝒯 L R V) [Finite κ] [Finite κ₁]
    (hw : IsEndDisc T' L R V b c e₁ w)
    (hw' : ∀ i ∈ A,
      IsEndDisc (T'' i) L R V (fun j : {j // f j = i} => b' j) (e₁ i) (fun j => e j) (w' i))
    (hu : TendstoStar f A a u b w b' w' q t s r) {U : ℕ → HalfMap}
    (hU : ∀ n (z : ℍ), U n z = u n z) {T₀ : Target} {m : ℕ} {b₀ : Fin m → ℝ} {c₀ : ι}
    {e₀ : Fin m → ι} {w₀ : ℂ → Phase} (hw₀ : IsEndDisc T₀ L R V b₀ c₀ e₀ w₀) {W : HalfMap}
    (hW : ∀ z : ℍ, W z = w₀ z) {g : ℕ → SL(2, ℝ)} {p : ℕ → ℝ} (hp : ∀ n, 0 < p n)
    (hlim : Tendsto (fun n => (U n).move (g n) (p n)) atTop (𝓝 W))
    (hg : Tendsto g atTop (cocompact SL(2, ℝ)))
    (hg' : ∀ i ∈ A, ∀ v : ℕ → ℍ, (∀ n, (v n : ℂ) = q n i + t n i * Complex.I) →
      Tendsto (fun n => (toSL2R (v n))⁻¹ * g n) atTop (cocompact SL(2, ℝ))) : m = 1 := by
  have hl := Nat.hyperfilter_le_atTop
  set l := hyperfilter ℕ
  -- the place without its rotation
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℕ → ℍ, ∀ n, ζ n = g n • I := ⟨_, fun _ => rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, Tendsto (fun n => (g n)⁻¹ * toSL2R (ζ n)) l (𝓝 k) := by
    obtain ⟨k, -, hk⟩ := (isProperMap_smul_I.isCompact_preimage
      (isCompact_singleton (x := I))).ultrafilter_le_nhds (l.map fun n => (g n)⁻¹ * toSL2R (ζ n))
        (le_principal_iff.2 (Ultrafilter.mem_map.2 (Eventually.of_forall fun n => by
          simp [mul_smul, hζ])))
    exact ⟨k, hk⟩
  have h₁ (z : ℂ) (hz : 0 < z.im) : (W (k • ofComplex z)).2 ≠ 0 ∧
      Tendsto (fun n => scaleFibre (p n) (u n ((ζ n).re + (ζ n).im * z))) l
        (𝓝 (W (k • ofComplex z))) := by
    refine ⟨hW _ ▸ hw₀.snd_ne_zero _, ((continuous_eval.tendsto (W, k • ofComplex z)).comp
      ((hlim.mono_left hl).prodMk_nhds (hk.smul_const (ofComplex z)))).congr fun n => ?_⟩
    have h₂ := coe_toSL2R_smul (ζ n) (ofComplex z)
    rw [ofComplex_apply_of_im_pos hz] at h₂ ⊢
    simp only [Function.comp_apply, HalfMap.move, ContinuousMap.coe_mk, mul_smul, smul_inv_smul, hU,
      h₂, add_comm]
    rfl
  obtain ⟨y₀, σ₀, -, hσ₀, -, h₂, h₃, -⟩ | ⟨i, hi, y₀, σ₀, -, hσ₀, -, h₂, h₃, -⟩ |
    ⟨i, x₀, ρ₀, hρ, h₂⟩ | ⟨y₀, h₂⟩ := h.seen_ultrafilter hw hw' hu hl
      (fun n => ⟨(ζ n).im_pos, hp n⟩) h₁
  · refine absurd ((tendsto_cocompact_iff_smul.1 hg).mono_left hl)
      (not_tendsto_cocompact_of_coe (z := y₀ + σ₀ * Complex.I) (by simpa) ?_)
    exact (h₂.ofReal.add (h₃.ofReal.mul_const _)).congr fun n => hζ n ▸ Complex.re_add_im (ζ n : ℂ)
  · have hi' (n : ℕ) := (hu.pos n i hi).1
    choose v hv using fun n => (⟨⟨q n i + t n i * Complex.I, by simpa using hi' n⟩, rfl⟩ :
      ∃ v : ℍ, (v : ℂ) = q n i + t n i * Complex.I)
    refine absurd ((tendsto_cocompact_iff_smul.1 (hg' i hi v hv)).mono_left hl)
      (not_tendsto_cocompact_of_coe (z := y₀ + σ₀ * Complex.I) (by simpa) ?_)
    refine (h₂.ofReal.add (h₃.ofReal.mul_const _)).congr fun n => ?_
    have h₄ : (v n).re = q n i ∧ (v n).im = t n i :=
      ⟨by simpa using congrArg Complex.re (hv n), by simpa using congrArg Complex.im (hv n)⟩
    rw [mul_smul, ← hζ, coe_toSL2R_inv_smul, h₄.1, h₄.2, ← Complex.re_add_im (ζ n), coe_re, coe_im]
    push_cast
    ring
  · obtain ⟨k', -, hk'⟩ := exists_smul_eq_add_mul (-x₀) one_pos
    refine hw₀.eq_one_of_smul h hρ (g := k' * k⁻¹) (i := i) fun z => ?_
    have h₃ := h₂ (k⁻¹ • z : ℍ) (k⁻¹ • z).im_pos
    rw [ofComplex_apply, smul_inv_smul, hW] at h₃
    rw [h₃, mul_smul, hk']
    congr 2
    push_cast
    ring
  · refine absurd ⟨y₀, fun z hz => ?_⟩ (hw₀.eq_one h).2
    have h₃ := h₂ (k⁻¹ • (⟨z, hz⟩ : ℍ) : ℍ) (k⁻¹ • (⟨z, hz⟩ : ℍ)).im_pos
    rwa [ofComplex_apply, smul_inv_smul, hW] at h₃

/-- The actions of the ends of the discs of a building. -/
theorem TendstoStar.sum_action [Fintype κ] [Fintype κ₁] [DecidableEq κ₁] [Fintype A]
    (hu : TendstoStar f A a u b w b' w' q t s r) (he₁ : ∀ j, f j ∉ A → e j = e₁ (f j))
    {M : Type*} [AddCommGroup M] (S : ι → M) :
    ∑ i : A, (S (e₁ i) - ∑ j : {j // f j = i}, S (e j)) = ∑ i, S (e₁ i) - ∑ j, S (e j) := by
  rw [Finset.sum_set_coe (f := fun i => S (e₁ i) - ∑ j : {j // f j = i}, S (e j)),
    Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_, Finset.sum_sub_distrib,
    Fintype.sum_fiberwise f fun j => S (e j)]
  obtain ⟨j, rfl, hj⟩ := hu.existsUnique i (by simpa using hi)
  rw [Fintype.sum_eq_single (⟨j, rfl⟩ : {j' // f j' = f j}) fun j' hj' =>
    absurd (Subtype.ext (hj _ j'.2)) hj', he₁ j (by simpa using hi), sub_self]

/-- Discs seen from places that move apart from all discs of a building have no energy. -/
theorem IsSetting.le_sum_action_of_tendsto_cocompact (h : IsSetting 𝒯 L R V) [Fintype κ]
    [Fintype κ₁] [DecidableEq κ₁] [Fintype A]
    (hTu : ∀ n, T n ∈ 𝒯 ∧ IsEndDisc (T n) L R V (a n) c e (u n))
    (hw : T' ∈ 𝒯 ∧ IsEndDisc T' L R V b c e₁ w) (hTw : TendstoTarget T T')
    (hw' : ∀ i ∈ A, T'' i ∈ 𝒯 ∧
      IsEndDisc (T'' i) L R V (fun j : {j // f j = i} => b' j) (e₁ i) (fun j => e j) (w' i))
    (hTw' : ∀ i ∈ A, TendstoTarget (fun n => (T n).scale (s n i)⁻¹) (T'' i))
    (he₁ : ∀ j, f j ∉ A → e j = e₁ (f j)) (hu : TendstoStar f A a u b w b' w' q t s r)
    {U : ℕ → HalfMap} (hU : ∀ n (z : ℍ), U n z = u n z) {W₁ : HalfMap} (hW₁ : ∀ z : ℍ, W₁ z = w z)
    {v : A → ℕ → ℍ} (hv : ∀ i n, (v i n : ℂ) = q n i + t n i * Complex.I) {W₂ : A → HalfMap}
    (hW₂ : ∀ i (z : ℍ), W₂ i z = w' i z) {T₀ : Target} (hT₀ : T₀ ∈ 𝒯) {m : ℕ}
    {b₀ : Fin m → ℝ} {c₀ : ι} {e₀ : Fin m → ι} {w₀ : ℂ → Phase}
    (hw₀ : IsEndDisc T₀ L R V b₀ c₀ e₀ w₀) {W : HalfMap}
    (hW : ∀ z : ℍ, W z = w₀ z) {g : ℕ → SL(2, ℝ)} {p : ℕ → ℝ} (hp : ∀ n, 0 < p n)
    (hT : TendstoTarget (fun n => (T n).scale (p n)⁻¹) T₀)
    (hlim : Tendsto (fun n => (U n).move (g n) (p n)) atTop (𝓝 W))
    (hg : Tendsto g atTop (cocompact SL(2, ℝ)))
    (hg' : ∀ i, Tendsto (fun n => (toSL2R (v i n))⁻¹ * g n) atTop (cocompact SL(2, ℝ))) :
    V.action c₀ ≤ ∑ i, V.action (e₀ i) := by
  have hv' (i : A) (n : ℕ) : (v i n).re = q n i ∧ (v i n).im = t n i :=
    ⟨by simpa using congrArg Complex.re (hv i n), by simpa using congrArg Complex.im (hv i n)⟩
  have h₁ := h.isFamily.sum_energy_le h.isLagrangianCone (α := Option (Option A))
    (U := U) (T := T) (W := fun j => j.elim W fun j => j.elim W₁ W₂)
    (T'' := fun j => j.elim T₀ fun j => j.elim T' fun i => T'' i)
    (g := fun n j => j.elim (g n) fun j => j.elim 1 fun i => toSL2R (v i n))
    (s := fun n j => j.elim (p n) fun j => j.elim 1 fun i => s n i) (fun n => (hTu n).1)
    (fun n => (hTu n).2.isCurve_toComplex (hU n)) ?_ ?_ ?_ ?_ ?_
  · obtain ⟨h₂, h₃⟩ := hw₀.energy_toComplex hW h hT₀
    obtain ⟨h₄, h₅⟩ := hw.2.energy_toComplex hW₁ h hw.1
    have h₆ (i : A) := (hw' i i.2).2.energy_toComplex (hW₂ i) h (hw' i i.2).1
    have h₇ (n : ℕ) := (hTu n).2.energy_toComplex (hU n) h (hTu n).1
    simp only [Fintype.sum_option, Option.elim, h₃, h₅, fun i => (h₆ i).2, fun n => (h₇ n).2,
      liminf_const] at h₁
    have h₈ := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sub_nonneg.2 (h₆ i).1
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => sub_nonneg.2 (h₆ i).1,
      ← ENNReal.ofReal_add (sub_nonneg.2 h₄) h₈,
      ← ENNReal.ofReal_add (sub_nonneg.2 h₂) (add_nonneg (sub_nonneg.2 h₄) h₈),
      ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 (h₇ 0).1), hu.sum_action he₁] at h₁
    linarith
  · rintro n (_ | _ | i)
    exacts [hp n, one_pos, (hu.pos n i i.2).2.1]
  · rintro (_ | _ | i)
    · exact hT
    · simpa only [Option.elim, inv_one, Target.scale_one] using hTw
    · exact hTw' i i.2
  · rintro (_ | _ | i) z
    · exact hW z ▸ hw₀.snd_ne_zero z
    · exact hW₁ z ▸ hw.2.snd_ne_zero z
    · exact hW₂ i z ▸ (hw' i i.2).2.snd_ne_zero z
  · rintro (_ | _ | i)
    · exact hlim
    · refine hu.tendsto_halfMap (fun n z => ?_) hW₁ fun z => hW₁ z ▸ hw.2.snd_ne_zero z
      simp [HalfMap.move, hU]
    · exact hu.tendsto_move i.2 hU (hv i) (hW₂ i) fun z => hW₂ i z ▸ (hw' i i.2).2.snd_ne_zero z
  · have h₂ (i : A) : Tendsto (fun n => t n i) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨((hu.tendsto_radius i i.2).1.div_atTop
        (hu.tendsto_radius i i.2).2).congr fun n => div_div_cancel₀ (hu.pos n i i.2).2.2.ne',
          .of_forall fun n => (hu.pos n i i.2).1⟩
    have h₃ (i : A) : Tendsto (fun n => (v i n : ℂ)) atTop (𝓝 (b i)) := by
      simpa [hv] using (hu.top.tendsto_point i).ofReal.add
        ((tendsto_nhds_of_tendsto_nhdsWithin (h₂ i)).ofReal.mul_const Complex.I)
    have h₄ (i : A) : Tendsto (fun n => toSL2R (v i n)) atTop (cocompact SL(2, ℝ)) :=
      tendsto_cocompact_iff_smul.2 (by simpa using tendsto_cocompact_of_coe (Or.inl ⟨_, h₃ i⟩))
    rintro (_ | _ | i) (_ | _ | j) hij
    · exact absurd rfl hij
    · simpa using tendsto_cocompact_symm (g := fun _ => 1) (g' := g) (by simpa using hg)
    · exact tendsto_cocompact_symm (hg' j)
    · simpa using hg
    · exact absurd rfl hij
    · simpa using h₄ j
    · exact hg' i
    · simpa using tendsto_cocompact_symm (g := fun _ => 1) (by simpa using h₄ i)
    · refine tendsto_cocompact_iff_smul.2 (tendsto_cocompact_of_coe (Or.inr
        (tendsto_norm_atTop_iff_cobounded.1 ?_)))
      have h₅ : b j - b i ≠ 0 := sub_ne_zero.2 fun h => hij (by
        rw [Subtype.ext (hw.2.1 h)])
      have h₆ := ((h₃ j).sub (hu.top.tendsto_point i).ofReal).norm.pos_mul_atTop
        (by rwa [norm_pos_iff, ← Complex.ofReal_sub, Complex.ofReal_ne_zero])
        (tendsto_inv_nhdsGT_zero.comp (h₂ i))
      refine h₆.congr fun n => ?_
      simp [mul_smul, coe_toSL2R_inv_smul, (hv' i n).1, (hv' i n).2, div_eq_mul_inv,
        abs_of_pos (hu.pos n i i.2).1]

/-- **Places with discs.**  Let discs converge to a building of two levels.  If they converge after
the Möbius transformations `g n` and scalings `p n` to a disc that is no cylinder, this is one of
the discs of the building up to a symmetry, to which the transformations, seen from that disc,
converge for a subsequence. -/
theorem IsSetting.exists_seen_move (h : IsSetting 𝒯 L R V) [Finite κ] [Finite κ₁]
    (hTu : ∀ n, T n ∈ 𝒯 ∧ IsEndDisc (T n) L R V (a n) c e (u n))
    (hw : T' ∈ 𝒯 ∧ IsEndDisc T' L R V b c e₁ w) (hTw : TendstoTarget T T')
    (hw' : ∀ i ∈ A, T'' i ∈ 𝒯 ∧
      IsEndDisc (T'' i) L R V (fun j : {j // f j = i} => b' j) (e₁ i) (fun j => e j) (w' i))
    (hTw' : ∀ i ∈ A, TendstoTarget (fun n => (T n).scale (s n i)⁻¹) (T'' i))
    (he₁ : ∀ j, f j ∉ A → e j = e₁ (f j)) (hu : TendstoStar f A a u b w b' w' q t s r)
    {U : ℕ → HalfMap} (hU : ∀ n (z : ℍ), U n z = u n z) {T₀ : Target} (hT₀ : T₀ ∈ 𝒯) {m : ℕ}
    {b₀ : Fin m → ℝ} {c₀ : ι} {e₀ : Fin m → ι} {w₀ : ℂ → Phase}
    (hw₀ : IsEndDisc T₀ L R V b₀ c₀ e₀ w₀)
    (hne : m = 1 → ∑ i, V.action (e₀ i) < V.action c₀) {W : HalfMap} (hW : ∀ z : ℍ, W z = w₀ z)
    {g : ℕ → SL(2, ℝ)} {p : ℕ → ℝ} (hp : ∀ n, 0 < p n)
    (hT : TendstoTarget (fun n => (T n).scale (p n)⁻¹) T₀)
    (hlim : Tendsto (fun n => (U n).move (g n) (p n)) atTop (𝓝 W)) :
    ∃ (φ : ℕ → ℕ) (g₀ : SL(2, ℝ)) (p₀ : ℝ), StrictMono φ ∧ 0 < p₀ ∧
      (Tendsto (fun n => g (φ n)) atTop (𝓝 g₀) ∧ Tendsto (fun n => p (φ n)) atTop (𝓝 p₀) ∧
          (∀ z : ℍ, W z = scaleFibre p₀ (w ↑(g₀ • z))) ∨
        ∃ i ∈ A, Tendsto (fun n => p (φ n) / s (φ n) i) atTop (𝓝 p₀) ∧
          (∀ z : ℍ, W z = scaleFibre p₀ (w' i ↑(g₀ • z))) ∧
          ∀ v : ℕ → ℍ, (∀ n, (v n : ℂ) = q n i + t n i * Complex.I) →
            Tendsto (fun n => (toSL2R (v (φ n)))⁻¹ * g (φ n)) atTop (𝓝 g₀)) := by
  classical
  have := Fintype.ofFinite κ
  have := Fintype.ofFinite κ₁
  have hW' (z : ℍ) : W z ∈ punctured := hW z ▸ hw₀.snd_ne_zero z
  obtain ⟨W₁, hW₁⟩ := hw.2.exists_halfMap
  have hW₁' (z : ℍ) : W₁ z ∈ punctured := hW₁ z ▸ hw.2.snd_ne_zero z
  by_cases hg : Tendsto g atTop (cocompact SL(2, ℝ))
  swap
  · obtain ⟨φ, hφ, g₀, p₀, hp₀, h₁, h₂, rfl⟩ := exists_tendsto_of_not_cocompact hp hW₁' hW'
      (hu.tendsto_halfMap hU hW₁ hW₁') hlim hg
    exact ⟨φ, g₀, p₀, hφ, hp₀, Or.inl ⟨h₁, h₂, fun z => by rw [← hW₁]; rfl⟩⟩
  have hv (i : A) (n : ℕ) : ∃ v : ℍ, (v : ℂ) = q n i + t n i * Complex.I :=
    ⟨⟨q n i + t n i * Complex.I, by simpa using (hu.pos n i i.2).1⟩, rfl⟩
  choose v hv using hv
  choose W₂ hW₂ using fun i : A => (hw' i i.2).2.exists_halfMap
  by_cases hg' : ∀ i, Tendsto (fun n => (toSL2R (v i n))⁻¹ * g n) atTop (cocompact SL(2, ℝ))
  swap
  · push Not at hg'
    obtain ⟨i, hi⟩ := hg'
    have hW₂' (z : ℍ) : W₂ i z ∈ punctured := hW₂ i z ▸ (hw' i i.2).2.snd_ne_zero z
    have hs (n : ℕ) : 0 < s n i := (hu.pos n i i.2).2.1
    obtain ⟨φ, hφ, g₀, p₀, hp₀, h₁, h₂, rfl⟩ := exists_tendsto_of_not_cocompact
      (fun n => div_pos (hp n) (hs n)) hW₂' hW' (hu.tendsto_move i.2 hU (hv i) (hW₂ i) hW₂')
      (hlim.congr fun n => by
        rw [HalfMap.move_move, mul_inv_cancel_left, div_mul_cancel₀ _ (hs n).ne']) hi
    refine ⟨φ, g₀, p₀, hφ, hp₀, Or.inr ⟨i, i.2, h₂, fun z => by rw [← hW₂]; rfl, fun v' hv' => ?_⟩⟩
    obtain rfl : v' = v i := funext fun n => UpperHalfPlane.ext ((hv' n).trans (hv i n).symm)
    exact h₁
  have hm : m = 1 := h.eq_one_of_tendsto_cocompact hw.2 (fun i hi => (hw' i hi).2) hu hU hw₀ hW hp
    hlim hg fun i hi v' hv' => ?_
  · exact absurd (hne hm) (h.le_sum_action_of_tendsto_cocompact hTu hw hTw hw' hTw' he₁ hu hU hW₁ hv
      hW₂ hT₀ hw₀ hW hp hT hlim hg hg').not_gt
  · obtain rfl : v' = v ⟨i, hi⟩ := funext fun n =>
      UpperHalfPlane.ext ((hv' n).trans (hv ⟨i, hi⟩ n).symm)
    exact hg' ⟨i, hi⟩

end KnotContact.Compactness
