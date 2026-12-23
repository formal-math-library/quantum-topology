/-
Limits of discs with a second positive puncture, when this puncture stays on the upper disc.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.KnotCone
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.DoubleDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.StarSides

/-!
# Limits of discs with two positive punctures

Discs with a second positive puncture converge to a building of two levels.  If this puncture stays
on the upper disc, then it is the last one there, and the upper disc has its boundary on the fibre
right of it and on the conormal left of it: it is a disc with a second positive puncture, too.

## Main results

* `KnotContact.Compactness.HasSides.exists_isDoubleDisc`: discs with sides, punctures in order.
* `KnotContact.Compactness.StarLimit.exists_isDoubleDisc`: the upper disc.
-/

open Set Filter Topology

noncomputable section

namespace KnotContact.Compactness

variable {ι : Type} {κ : Type*} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι}

/-- The edges at a puncture of a disc have the base points of the edges of the cylinder there. -/
theorem IsEndDisc.fst_map_eq (h : IsSetting 𝒯 L R V) {T : Target} {b : κ → ℝ} {c : ι} {e : κ → ι}
    {w : ℂ → Phase} (hw : IsEndDisc T L R V b c e w) (i : κ) {ε : ℝ} (hε : ε ≠ 0) {p : Space}
    (hp : ∀ᶠ t : ℝ in 𝓝[>] 0, (w (b i + t * ε : ℝ)).1 = p) : (V.map (e i) ε).1 = p := by
  obtain ⟨s, hs, h1⟩ := hw.exists_end i
  obtain ⟨κ', hV⟩ := h.map_mul (e i)
  have h2 : Tendsto (fun t : ℝ => ((b i + t * ε : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝[upperHalf \ {(b i : ℂ)}] b i) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) =>
      ⟨by simp [upperHalf], by simp [ht.ne', hε]⟩⟩
    have h3 : Continuous fun t : ℝ => ((b i + t * ε : ℝ) : ℂ) := by fun_prop
    simpa using (h3.tendsto 0).mono_left nhdsWithin_le_nhds
  refine (eq_of_sub_eq_zero (norm_le_zero_iff.1 (ge_of_tendsto (h1.comp h2) ?_))).symm
  filter_upwards [hp, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
  have h3 : ((b i + t * ε : ℝ) : ℂ) - b i = t * ε := by simp
  rw [Function.comp_apply, h3, hV t ht0 _ (by simp [upperHalf]) (Complex.ofReal_ne_zero.2 hε), ← ht]
  exact le_add_of_nonneg_right (by positivity)

variable {K : SpaceKnot} {p : Space}

/-- **A puncture with the fibre on its right is the last one**, if no cylinder has both edges over
the point. -/
theorem HasSides.lt_of_ne [Finite κ] (h : IsSetting 𝒯 L R V)
    (hp : ∀ i, (V.map i 1).1 = p → (V.map i (-1)).1 ≠ p) {T : Target} {b : κ → ℝ} {c : ι}
    {e : κ → ι} {w : ℂ → Phase} (hw : IsEndDisc T L R V b c e w) {L₀ : Set Phase} {i i₀ : κ}
    (hs : HasSides V L₀ (fibreCone p) b e i₀ w) (hi : i ≠ i₀) : b i < b i₀ := by
  by_contra! hlt
  replace hlt := hlt.lt_of_ne (hw.1.ne hi.symm)
  have h1 {ε : ℝ} (hε : ε ≠ 0) : (V.map (e i) ε).1 = p := by
    refine hw.fst_map_eq h i hε ?_
    have h2 : Tendsto (fun t : ℝ => b i + t * ε) (𝓝[>] 0) (𝓝[≠] (b i)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) => by
        simp [ht.ne', hε]⟩
      have h3 : Continuous fun t : ℝ => b i + t * ε := by fun_prop
      simpa using (h3.tendsto 0).mono_left nhdsWithin_le_nhds
    have h3 : ∀ᶠ x in 𝓝[≠] (b i), ∀ j, x ≠ b j := eventually_all.2 fun j => by
      obtain rfl | hj := eq_or_ne j i
      · exact self_mem_nhdsWithin
      · exact mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds (hw.1.ne hj.symm))
    filter_upwards [h2.eventually h3, h2.eventually (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hlt))]
      with t h4 h5
    exact (hs.right _ h5 h4).1
  exact hp _ (by simpa using h1 one_ne_zero) (by simpa using h1 (neg_ne_zero.2 one_ne_zero))

/-- **Discs with sides** are discs with a second positive puncture. -/
theorem HasSides.exists_isDoubleDisc (h : IsSetting 𝒯 L R V)
    (hp : ∀ i, (V.map i 1).1 = p → (V.map i (-1)).1 ≠ p) {T : Target} {m : ℕ} {b : Fin m → ℝ}
    {c : ι} {e : Fin m → ι} {w : ℂ → Phase} (hw : IsEndDisc T L R V b c e w) {i₀ : Fin m}
    (hs : HasSides V (conormalCone K) (fibreCone p) b e i₀ w) :
    ∃ (k : ℕ) (σ : Fin (k + 1) ≃ Fin m), σ (Fin.last k) = i₀ ∧
      IsDoubleDisc K p T L R V (fun i => b (σ i.castSucc)) (b i₀) c (fun i => e (σ i.castSucc))
        (e i₀) w := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero i₀.pos.ne'
  set σ := Tuple.sort b
  have hb : StrictMono (b ∘ σ) :=
    (Tuple.monotone_sort b).strictMono_of_injective (hw.1.comp σ.injective)
  have hσ : σ (Fin.last k) = i₀ := by
    by_contra h1
    have h2 := hb.monotone (Fin.le_last (σ.symm i₀))
    rw [Function.comp_apply, σ.apply_symm_apply] at h2
    exact (hs.lt_of_ne h hp hw h1).not_ge h2
  refine ⟨k, σ, hσ, ?_⟩
  have hsnoc {A : Type} (f : Fin (k + 1) → A) :
      (Fin.snoc (fun i => f (σ i.castSucc)) (f i₀) : Fin (k + 1) → A) = fun i => f (σ i) := by
    rw [← hσ]
    exact Fin.snoc_init_self fun i => f (σ i)
  rw [IsDoubleDisc, hsnoc, hsnoc]
  exact ⟨hb, hw.comp_equiv σ, hσ ▸ hs.action_neg, fun i hi => hs.action_pos _
    (hσ ▸ σ.injective.ne hi), fun t ht ht' => hs.right t (by rwa [hσ] at ht)
      fun i => by simpa using ht' (σ.symm i), fun t ht ht' => hs.left t (by rwa [hσ] at ht)
      fun i => by simpa using ht' (σ.symm i)⟩

variable {k : ℕ} {T : ℕ → Target} {b : ℕ → Fin k → ℝ} {b' : ℕ → ℝ}
  {u : ℕ → ℂ → Phase} {c f : ι} {e : Fin k → ι}

/-- **The upper disc** of the limit of discs with a second positive puncture is such a disc, if this
puncture stays there. -/
theorem StarLimit.exists_isDoubleDisc (h : IsSetting 𝒯 L R V)
    (hp : ∀ i, (V.map i 1).1 = p → (V.map i (-1)).1 ≠ p)
    (hu : ∀ n, IsDoubleDisc K p (T n) L R V (b n) (b' n) c e f (u n))
    (s : StarLimit 𝒯 L R V T (fun n => Fin.snoc (b n) (b' n)) u c (Fin.snoc e f))
    (hs : s.source (Fin.last k) ∉ s.broken) :
    ∃ (N : ℕ) (τ : Fin (N + 1) ≃o Fin s.arity), τ (Fin.last N) = s.source (Fin.last k) ∧
      IsDoubleDisc K p s.target L R V (fun i => s.point (τ i.castSucc)) (s.point (τ (Fin.last N))) c
        (fun i => s.chord (τ i.castSucc)) f s.map := by
  set i₀ := s.source (Fin.last k)
  have hf : s.chord i₀ = f := (s.chord_source _ hs).trans (Fin.snoc_last _ _)
  have hedge {x : ℝ} := s.map_mem (x := x) (isLagrangianCone_conormalCone K)
    (isLagrangianCone_fibreCone p) fun n => (hu n).2.2
  have hsides : HasSides V (conormalCone K) (fibreCone p) s.point s.chord i₀ s.map :=
    ⟨by simpa [hf] using (hu 0).2.2.action_neg,
      fun i => s.action_chord_pos_of_ne (fun n => (hu n).2.2) h,
      fun x h1 hx => (hedge hx).1 h1, fun x h1 hx => (hedge hx).2 h1⟩
  have hlast (i : Fin s.arity) : i ≤ i₀ := by
    by_contra! hi
    exact (hsides.lt_of_ne h hp s.isEndDisc hi.ne').not_gt (s.strictMono_point hi)
  obtain ⟨N, hN⟩ := Nat.exists_eq_add_one_of_ne_zero (Fin.pos i₀).ne'
  set τ : Fin (N + 1) ≃o Fin s.arity := Fin.castOrderIso hN.symm
  have hτ : τ (Fin.last N) = i₀ := (hlast _).antisymm (τ.symm_apply_le.1 (Fin.le_last _))
  have h1 : (Fin.snoc (fun i => s.point (τ i.castSucc)) (s.point (τ (Fin.last N))) :
      Fin (N + 1) → ℝ) = fun i => s.point (τ i) :=
    Fin.snoc_init_self (α := fun _ => ℝ) fun i => s.point (τ i)
  have h2 : (Fin.snoc (fun i => s.chord (τ i.castSucc)) f : Fin (N + 1) → ι) =
      fun i => s.chord (τ i) :=
    (congrArg (Fin.snoc _) ((congrArg s.chord hτ).trans hf).symm).trans
      (Fin.snoc_init_self (α := fun _ => ι) fun i => s.chord (τ i))
  refine ⟨N, τ, hτ, ?_, ?_, ?_⟩
  · rw [h1]
    exact s.strictMono_point.comp τ.strictMono
  · rw [h1, h2]
    exact s.isEndDisc.comp_equiv τ.toEquiv
  · rw [h1, h2]
    exact τ.toEquiv.symm_apply_eq.2 hτ.symm ▸ hsides.comp_equiv τ.toEquiv

end KnotContact.Compactness
