/-
Limits of discs are unique up to symmetries.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.ScaledTargets
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.SeveralPlaces
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.NearMoved

/-!
# Limits of discs are unique

Two limits of a sequence of curves, seen from two places of the half plane and at two scales of the
covectors, agree up to a symmetry if their energies do not fit side by side into those of the
curves.  If several limits have all the energy of the curves, any further one is one of them.

## Main results

* `KnotContact.Compactness.exists_tendsto_of_not_cocompact`
* `KnotContact.Compactness.IsFamily.exists_tendsto_place`
* `KnotContact.Compactness.IsFamily.exists_tendsto_move`
-/

open Set Filter Topology UpperHalfPlane
open scoped MatrixGroups

noncomputable section

namespace KnotContact.Compactness

variable {𝒯 : Set Target} {L : Set Phase} {T : ℕ → Target}

/-- Two limits of maps, seen from places that do not move apart, agree up to a symmetry. -/
theorem exists_tendsto_of_not_cocompact {U : ℕ → HalfMap} {W W' : HalfMap} {g : ℕ → SL(2, ℝ)}
    {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (hW : ∀ z, W z ∈ punctured) (hW' : ∀ z, W' z ∈ punctured)
    (h₁ : Tendsto U atTop (𝓝 W)) (h₂ : Tendsto (fun n => (U n).move (g n) (s n)) atTop (𝓝 W'))
    (hg : ¬ Tendsto g atTop (cocompact SL(2, ℝ))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (g₀ : SL(2, ℝ)) (s₀ : ℝ), 0 < s₀ ∧
      Tendsto (fun n => g (φ n)) atTop (𝓝 g₀) ∧ Tendsto (fun n => s (φ n)) atTop (𝓝 s₀) ∧
        W' = W.move g₀ s₀ := by
  obtain ⟨A, hA, hf⟩ := not_tendsto_iff_exists_frequently_notMem.1 hg
  obtain ⟨K, hK, hKA⟩ := mem_cocompact.1 hA
  have : FirstCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin 2 → Fin 2 → ℝ))
  have : FirstCountableTopology SL(2, ℝ) := IsInducing.subtypeVal.firstCountableTopology
  obtain ⟨g₀, -, φ, hφ, hg₀⟩ := hK.tendsto_subseq' (hf.mono fun n hn => by
    by_contra h
    exact hn (hKA h))
  have h3 (z : ℍ) : Tendsto (fun n => U (φ n) (g (φ n) • z)) atTop (𝓝 (W (g₀ • z))) :=
    (continuous_eval.tendsto (W, g₀ • z)).comp ((h₁.comp hφ.tendsto_atTop).prodMk_nhds
      (((continuous_id.smul continuous_const).tendsto g₀).comp hg₀))
  have h4 (z : ℍ) : Tendsto (fun n => scaleFibre (s (φ n)) (U (φ n) (g (φ n) • z))) atTop
      (𝓝 (W' z)) :=
    ((continuous_eval_const z).tendsto W').comp (h₂.comp hφ.tendsto_atTop)
  have h5 : Tendsto (fun n => s (φ n)) atTop (𝓝 (‖(W' I).2‖ / ‖(W (g₀ • I)).2‖)) := by
    refine ((h4 I).snd_nhds.norm.div (h3 I).snd_nhds.norm (norm_ne_zero_iff.2 (hW _))).congr' ?_
    filter_upwards [(h3 I).snd_nhds.eventually_ne (hW _)] with n hn
    simp [scaleFibre, norm_smul, hn, (hs (φ n)).le]
  refine ⟨φ, hφ, g₀, _, div_pos (norm_pos_iff.2 (hW' I)) (norm_pos_iff.2 (hW _)), hg₀, h5, ?_⟩
  ext1 z
  exact tendsto_nhds_unique (h4 z) ((h3 z).fst_nhds.prodMk_nhds (h5.smul (h3 z).snd_nhds))

/-- **Limits are seen from near known places.**  If limits of curves, seen from places that move
apart, have together with a further one more energy than the curves, this one is seen from near one
of these places, and agrees with the limit there up to a symmetry. -/
theorem IsFamily.exists_tendsto_place (h : IsFamily 𝒯) (hL : IsLagrangianCone L)
    (hT : ∀ n, T n ∈ 𝒯) {U : ℕ → HalfMap}
    (hU : ∀ n, IsCurve (T n).acs L univ {z | 0 < z.im} (U n).toComplex) {α : Type*} [Fintype α]
    {W : α → HalfMap} {T' : α → Target} {g : ℕ → α → SL(2, ℝ)} {s : ℕ → α → ℝ}
    (hs : ∀ n i, 0 < s n i) (hT' : ∀ i, TendstoTarget (fun n => (T n).scale (s n i)⁻¹) (T' i))
    (hW : ∀ i z, W i z ∈ punctured)
    (hconv : ∀ i, Tendsto (fun n => (U n).move (g n i) (s n i)) atTop (𝓝 (W i)))
    (hg : ∀ i j, i ≠ j → Tendsto (fun n => (g n i)⁻¹ * g n j) atTop (cocompact SL(2, ℝ)))
    {W' : HalfMap} {T'' : Target} {g' : ℕ → SL(2, ℝ)} {s' : ℕ → ℝ} (hs' : ∀ n, 0 < s' n)
    (hT'' : TendstoTarget (fun n => (T n).scale (s' n)⁻¹) T'') (hW' : ∀ z, W' z ∈ punctured)
    (hconv' : Tendsto (fun n => (U n).move (g' n) (s' n)) atTop (𝓝 W'))
    (hE : liminf (fun n => (T n).energy univ {z | 0 < z.im} (U n).toComplex) atTop <
      ∑ i, (T' i).energy univ {z | 0 < z.im} (W i).toComplex +
        T''.energy univ {z | 0 < z.im} W'.toComplex) :
    ∃ i, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (g₀ : SL(2, ℝ)) (s₀ : ℝ), 0 < s₀ ∧
      Tendsto (fun n => (g (φ n) i)⁻¹ * g' (φ n)) atTop (𝓝 g₀) ∧
        Tendsto (fun n => s' (φ n) / s (φ n) i) atTop (𝓝 s₀) ∧ W' = (W i).move g₀ s₀ := by
  obtain ⟨i, hi⟩ : ∃ i, ¬ Tendsto (fun n => (g n i)⁻¹ * g' n) atTop (cocompact SL(2, ℝ)) := by
    by_contra! hi
    refine (h.sum_energy_le hL (α := Option α) (W := fun i => i.elim W' W)
      (T'' := fun i => i.elim T'' T') (g := fun n i => i.elim (g' n) (g n))
      (s := fun n i => i.elim (s' n) (s n)) hT hU ?_ ?_ ?_ ?_ ?_).not_gt ?_
    · rintro n (_ | i)
      exacts [hs' n, hs n i]
    · rintro (_ | i)
      exacts [hT'', hT' i]
    · rintro (_ | i)
      exacts [hW', hW i]
    · rintro (_ | i)
      exacts [hconv', hconv i]
    · rintro (_ | i) (_ | j) hij
      · exact absurd rfl hij
      · simpa [Function.comp_def] using
          (Homeomorph.inv SL(2, ℝ)).isClosedEmbedding.tendsto_cocompact.comp (hi j)
      · exact hi i
      · exact hg i j fun h => hij (h ▸ rfl)
    · simpa [Fintype.sum_option, add_comm] using hE
  exact ⟨i, exists_tendsto_of_not_cocompact (fun n => div_pos (hs' n) (hs n i)) (hW i) hW' (hconv i)
    (hconv'.congr fun n => by
      rw [HalfMap.move_move, mul_inv_cancel_left, div_mul_cancel₀ _ (hs n i).ne']) hi⟩

/-- **Limits are unique.**  If two limits of curves, seen from two places, have together more energy
than the curves, the places stay near each other, and the limits agree up to a symmetry. -/
theorem IsFamily.exists_tendsto_move (h : IsFamily 𝒯) (hL : IsLagrangianCone L)
    (hT : ∀ n, T n ∈ 𝒯) {U : ℕ → HalfMap}
    (hU : ∀ n, IsCurve (T n).acs L univ {z | 0 < z.im} (U n).toComplex) {W W' : HalfMap}
    {T' T'' : Target} {g : ℕ → SL(2, ℝ)} {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
    (hT' : TendstoTarget T T') (hT'' : TendstoTarget (fun n => (T n).scale (s n)⁻¹) T'')
    (hW : ∀ z, W z ∈ punctured) (hW' : ∀ z, W' z ∈ punctured) (h₁ : Tendsto U atTop (𝓝 W))
    (h₂ : Tendsto (fun n => (U n).move (g n) (s n)) atTop (𝓝 W'))
    (hE : liminf (fun n => (T n).energy univ {z | 0 < z.im} (U n).toComplex) atTop <
      T'.energy univ {z | 0 < z.im} W.toComplex + T''.energy univ {z | 0 < z.im} W'.toComplex) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (g₀ : SL(2, ℝ)) (s₀ : ℝ), 0 < s₀ ∧
      Tendsto (fun n => g (φ n)) atTop (𝓝 g₀) ∧ Tendsto (fun n => s (φ n)) atTop (𝓝 s₀) ∧
        W' = W.move g₀ s₀ := by
  have h1 (n : ℕ) : (T n).scale 1⁻¹ = T n := by rw [inv_one, Target.scale_one]
  have h2 (n : ℕ) : (U n).move 1 1 = U n := by ext z <;> simp [HalfMap.move]
  obtain ⟨-, φ, hφ, g₀, s₀, hs₀, h3, h4, h5⟩ := h.exists_tendsto_place hL (α := Unit) hT hU
    (W := fun _ => W) (T' := fun _ => T') (g := fun _ _ => 1) (s := fun _ _ => 1)
    (fun _ _ => one_pos) (fun _ => by simpa only [h1] using hT') (fun _ => hW)
    (fun _ => by simpa only [h2] using h₁) (fun i j hij => absurd rfl hij) hs hT'' hW' h₂
    (by simpa using hE)
  exact ⟨φ, hφ, g₀, s₀, hs₀, by simpa using h3, by simpa using h4, h5⟩

end KnotContact.Compactness
