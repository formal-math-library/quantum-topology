/-
Chains of limits of solutions without small squares, and the turns of maps to the circle.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.WindowTurns
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.WindowsOnDomains

/-!
# Chains with the turns of given maps

Let solutions be given on the strip without boundedly many squares whose sides tend to zero, with
bounded Dirichlet integral there and ends at two common points of the boundary sets, and let maps
of the whole disc to the circle be given that agree outside the squares with maps of the target.
A subsequence converges in windows of time to a chain of solutions that are not constant, and along
the disc the maps turn as along that chain.  What happens in the squares does not enter: the maps
may come from another target, as the outer parts of the discs of a long neck do.

## Main results

* `FurtherProofs.FloerNaturality.exists_turning_chain_of_near`: the chain, and the turns of maps
  that come close to the solutions.
* `FurtherProofs.FloerNaturality.exists_turning_chain`: those of the solutions.
-/

open Filter Set Metric MeasureTheory HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {T₀ T₁ : Set X} {e : X → W} [FiniteDimensional ℝ E] [CompactSpace X] [FiniteDimensional ℝ W]

/-- **Chains with the turns of maps nearby.**  The solutions `v n` live on open sets containing the
strip without the open squares about `Z n i` of half side `δ n → 0`, with Dirichlet integral at
most `A` outside the closed squares and ends at `x` and `y`; the maps `f n` come uniformly close to
them, and the maps `G n i` of the disc to the circle are `h i (f n z)` outside the closed squares
and at the ends.  A subsequence has windows in which it converges off finitely many points to
solutions that are not constant, from `p j` to `p (j + 1)`, and `G n i` eventually turns as `h i`
along the chain of their discs. -/
theorem exists_turning_chain_of_near (T : IsStripTarget (E := E) T₀ T₁ e)
    {κ : Type*} {F : κ → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hfam : IsStructureFamily T₀ T₁ F)
    (hshift : ∀ i (a : ℝ), ∃ i', (fun z => F i (z + (0, a))) = F i')
    (hsub : ∀ r : ℕ → κ, ∃ (χ : ℕ → ℕ) (i : κ), StrictMono χ ∧
      ∀ (x : X), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ y ∈ (chartAt E x).target,
        Tendsto (fun p : ℕ × E => chartCoeff (chartAt E x) (F (r (χ p.1))) (z, p.2))
          (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt E x) (F i) (z, y))))
    {ι : Type*} [Finite ι] {Z : ℕ → ι → ℝ × ℝ} {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    {r : ℕ → κ} {D : ℕ → Set (ℝ × ℝ)} {v : ℕ → ℝ × ℝ → X}
    (hD : ∀ n, Icc (0 : ℝ) 1 ×ˢ univ \ (⋃ i, ball (Z n i) (δ n)) ⊆ D n)
    (hv : ∀ n, IsStripSolution T₀ T₁ (F (r n)) (D n) (v n)) {A : ℝ}
    (hA : ∀ n, ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ univ \ ⋃ i, closedBall (Z n i) (δ n),
      ENNReal.ofReal (‖fderiv ℝ (e ∘ v n) z‖ ^ 2) ≤ ENNReal.ofReal A)
    {x y : X} (hx : x ∈ T₀ ∩ T₁) (hy : y ∈ T₀ ∩ T₁)
    (hbot : ∀ n, ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), dist (e (v n z)) (e x) < ε)
    (htop : ∀ n, ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, dist (e (v n z)) (e y) < ε)
    {f : ℕ → ℝ × ℝ → X} (hf : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z, dist (e (f n z)) (e (v n z)) < ε)
    {I : Type*} [Finite I] (h : I → C(X, Circle)) {G : ℕ → I → C(closedBall (0 : ℂ) 1, Circle)}
    (hG : ∀ n i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (∀ j, δ n < dist z (Z n j)) →
      stripForm (G n i) z = h i (f n z))
    (hGe : ∀ n i, G n i StripPath.bottomPoint = h i x ∧ G n i StripPath.topPoint = h i y) :
    ∃ (ψ : ℕ → ℕ) (m : ℕ) (c : ℕ → Fin m → ℝ) (B : Fin m → Set (ℝ × ℝ))
      (w : Fin m → ℝ × ℝ → X) (p : Fin (m + 1) → X),
      StrictMono ψ ∧ (∀ i j, i ≠ j → Tendsto (fun n => |c n i - c n j|) atTop atTop) ∧
      (∀ j, (∃ i, IsStripSolution T₀ T₁ (F i) univ (w j)) ∧
        IsPuncturedLimit (fun n z => e (v (ψ n) (z.1, z.2 + c n j))) 0 (B j) (e ∘ w j) ∧
        ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ \ B j, ∃ r > 0, ∀ᶠ n in atTop, ∀ i, Disjoint (closedBall z r)
          (closedBall ((Z (ψ n) i).1, (Z (ψ n) i).2 - c n j) (δ (ψ n)))) ∧
      (∀ i, p i ∈ T₀ ∩ T₁) ∧ p 0 = x ∧ p (Fin.last m) = y ∧
      (∀ i, (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R),
          dist (e (w i z)) (e (p i.castSucc)) < ε) ∧
        (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R,
          dist (e (w i z)) (e (p i.succ)) < ε) ∧
        ∃ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), w i z ≠ p i.castSucc) ∧
      ∀ u : Fin m → C(closedBall (0 : ℂ) 1, X),
        (∀ j, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), stripForm (u j) z = w j z) →
        (∀ j, u j StripPath.bottomPoint = p j.castSucc ∧ u j StripPath.topPoint = p j.succ) →
        ∀ᶠ n in atTop, ∀ i (Θ : C(closedBall (0 : ℂ) 1, ℝ))
          (Θ' : Fin m → C(closedBall (0 : ℂ) 1, ℝ)),
          (∀ z, Circle.exp (Θ z) = G (ψ n) i z) → (∀ j z, Circle.exp (Θ' j z) = h i (u j z)) →
          Θ StripPath.topPoint - Θ StripPath.bottomPoint =
            ∑ j, (Θ' j StripPath.topPoint - Θ' j StripPath.bottomPoint) := by
  classical
  obtain ⟨ρ, hρ, hturn⟩ :=
    Bubble.exists_radius_eventually_turn_of_eqOn T.isClosedEmbedding.isEmbedding h
  obtain ⟨ψ, m, c, B, w, p, R, hψ, hgap, hwin, hp, hp0, hp1, hends, hgaps⟩ :=
    T.exists_window_chain_on_domains hfam hshift hsub hδ hD hv hA hx hy hbot htop (half_pos hρ)
  -- the limits that are not constant
  let keep : Fin m → Prop := fun j =>
    ∃ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), w j z ≠ p j.castSucc
  have hconst : ∀ j, ¬ keep j → p j.castSucc = p j.succ := fun j hj => by
    refine T.isClosedEmbedding.injective (eq_of_forall_dist_le fun ε hε => ?_)
    obtain ⟨R', hR'⟩ := (hends j).2 ε hε
    have h := hR' (0, R') ⟨left_mem_Icc.2 zero_le_one, mem_Ici.2 le_rfl⟩
    rw [not_not.1 fun h => hj ⟨_, ⟨left_mem_Icc.2 zero_le_one, mem_univ R'⟩, h⟩] at h
    exact h.le
  obtain ⟨l, ι', p', hι, hp'0, hp'1, hp', hcard⟩ := Bubble.exists_subchain p keep
    (fun j => if keep j then (1 : ℕ) else 0) fun j hj => ⟨hconst j hj, if_neg hj⟩
  have hrange : ∀ j, keep j → j ∈ range ι' := fun j hj => by
    have h : Finset.univ.image ι' = Finset.univ.filter keep := by
      refine Finset.eq_of_subset_of_card_le (fun a ha => ?_) ?_
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hp' i).1⟩
      · rw [Finset.card_image_of_injective _ hι, Finset.card_filter, ← hcard]
        simp [(fun i => (hp' i).1)]
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (h ▸ Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩)
    exact ⟨i, hi⟩
  refine ⟨ψ, l, fun n i => c n (ι' i), fun i => B (ι' i), fun i => w (ι' i), p', hψ,
    fun i j hij => ?_, fun j => ⟨(hwin (ι' j)).1, (hwin (ι' j)).2.2⟩, fun i => ?_,
    hp'0.trans hp0, hp'1.trans hp1, fun i => ⟨(hp' i).2.1.symm ▸ (hends (ι' i)).1,
      (hp' i).2.2.symm ▸ (hends (ι' i)).2, (hp' i).2.1.symm ▸ (hp' i).1⟩, fun u hug hue => ?_⟩
  · rcases lt_or_gt_of_ne (hι.ne hij) with h | h
    · exact tendsto_atTop_mono (fun n => le_abs_self _) (hgap _ _ h) |>.congr
        fun n => abs_sub_comm _ _
    · exact tendsto_atTop_mono (fun n => le_abs_self _) (hgap _ _ h)
  · refine Fin.cases ?_ (fun j => ?_) i
    · exact hp'0 ▸ hp 0
    · exact (hp' j).2.2 ▸ hp _
  -- the discs of all limits
  let v' : Fin m → C(closedBall (0 : ℂ) 1, X) := fun j =>
    if h : ∃ i, ι' i = j then u h.choose else ContinuousMap.const _ (p j.castSucc)
  have hvι : ∀ i, v' (ι' i) = u i := fun i => by
    have h : ∃ i', ι' i' = ι' i := ⟨i, rfl⟩
    simp only [v', dif_pos h]
    rw [hι h.choose_spec]
  have hvc : ∀ j, j ∉ range ι' → v' j = ContinuousMap.const _ (p j.castSucc) := fun j hj =>
    dif_neg fun ⟨i, hi⟩ => hj ⟨i, hi⟩
  have hvw : ∀ j, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), stripForm (v' j) z = w j z := by
    intro j z hz
    by_cases hj : j ∈ range ι'
    · obtain ⟨i, rfl⟩ := hj
      rw [hvι]
      exact hug i z hz
    · rw [hvc j hj, not_not.1 fun h => hj (hrange j ⟨z, hz, h⟩)]
      simp only [stripForm, diskExtension]
      split_ifs <;> rfl
  have hvends : ∀ j, v' j StripPath.bottomPoint = p j.castSucc ∧
      v' j StripPath.topPoint = p j.succ := by
    intro j
    by_cases hj : j ∈ range ι'
    · obtain ⟨i, rfl⟩ := hj
      rw [hvι, ← (hp' i).2.1, ← (hp' i).2.2]
      exact hue i
    · rw [hvc j hj]
      exact ⟨rfl, hconst j fun h => hj (hrange j h)⟩
  have hev := hturn (c := c) (B := B) (u := fun n => f (ψ n))
    (O := fun n => {z | ∀ i, δ (ψ n) < dist z (Z (ψ n) i)}) (G := fun n => G (ψ n)) (v := v')
    (p := p) (R := R) hgap (fun j => (hwin j).2.2.1.finite)
    (fun j => by
      have h' := (hwin j).2.2.1.tendsto.congr_right (g := fun z => e (stripForm (v' j) z))
        fun z hz => congrArg e (hvw j z hz.1).symm
      rw [Metric.tendstoLocallyUniformlyOn_iff] at h' ⊢
      intro ε hε z hz
      obtain ⟨t, ht, hev⟩ := h' (ε / 2) (half_pos hε) z hz
      refine ⟨t, ht, ?_⟩
      filter_upwards [hev, hψ.tendsto_atTop.eventually (hf (ε / 2) (half_pos hε))]
        with n hn hn' y hy
      have h1 := hn y hy
      have h2 := hn' (y.1, y.2 + c n j)
      rw [dist_comm] at h2
      exact (dist_triangle _ _ _).trans_lt ((add_lt_add h1 h2).trans_eq (add_halves ε)))
    (fun j z hz => by
      obtain ⟨r, hr, hev⟩ := (hwin j).2.2.2 z hz
      refine ⟨r, hr, hev.mono fun n hn y hy i => not_le.1 fun hle =>
        disjoint_left.1 (hn i) hy (mem_closedBall.2 ?_)⟩
      have hd : dist y ((Z (ψ n) i).1, (Z (ψ n) i).2 - c n j) =
          dist (y.1, y.2 + c n j) (Z (ψ n) i) := by
        simp only [Prod.dist_eq, Real.dist_eq]
        ring_nf
      exact hd.trans_le hle)
    (fun n i z hz hoff => hG (ψ n) i z hz hoff)
    (fun n i => ⟨(hGe (ψ n) i).1.trans (congrArg _ hp0.symm),
      (hGe (ψ n) i).2.trans (congrArg _ hp1.symm)⟩) hvends
    (by
      filter_upwards [hgaps, hψ.tendsto_atTop.eventually (hf (ρ / 2) (half_pos hρ))]
        with n hn hn' j t h1 h2 s hs
      obtain ⟨h3, h4⟩ := hn j t h1 h2 s hs
      exact ⟨h3, (dist_triangle _ _ _).trans_lt ((add_lt_add (hn' (s, t)) h4).trans_eq
        (add_halves ρ))⟩)
  filter_upwards [hev] with n hn i Θ Θ' hΘ hΘ'
  let Φ : Fin m → C(closedBall (0 : ℂ) 1, ℝ) := fun j =>
    if hj : ∃ i, ι' i = j then Θ' hj.choose
    else ContinuousMap.const _ (Complex.arg (h i (p j.castSucc)))
  have hΦι : ∀ i, Φ (ι' i) = Θ' i := fun i => by
    have h : ∃ i', ι' i' = ι' i := ⟨i, rfl⟩
    simp only [Φ, dif_pos h]
    rw [hι h.choose_spec]
  refine (hn i Θ Φ hΘ fun j z => ?_).trans (Fintype.sum_of_injective ι' hι _ _ (fun j hj => ?_)
    fun i => by rw [hΦι]).symm
  · by_cases hj : j ∈ range ι'
    · obtain ⟨i', rfl⟩ := hj
      rw [hΦι, hvι]
      exact hΘ' i' z
    · simp only [Φ, hvc j hj, dif_neg fun h : ∃ i, ι' i = j => hj h]
      exact Circle.exp_arg _
  · simp [Φ, dif_neg fun h : ∃ i, ι' i = j => hj h]

/-- **Chains with the turns of given maps.**  The solutions `v n` live on open sets containing the
strip without the open squares about `Z n i` of half side `δ n → 0`, with Dirichlet integral at
most `A` outside the closed squares and ends at `x` and `y`; the maps `G n i` of the disc to the
circle are `h i (v n z)` outside the closed squares and at the ends.  A subsequence has windows in
which it converges off finitely many points to solutions that are not constant, from `p j` to
`p (j + 1)`, and `G n i` eventually turns as `h i` along the chain of their discs. -/
theorem exists_turning_chain (T : IsStripTarget (E := E) T₀ T₁ e)
    {κ : Type*} {F : κ → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hfam : IsStructureFamily T₀ T₁ F)
    (hshift : ∀ i (a : ℝ), ∃ i', (fun z => F i (z + (0, a))) = F i')
    (hsub : ∀ r : ℕ → κ, ∃ (χ : ℕ → ℕ) (i : κ), StrictMono χ ∧
      ∀ (x : X), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ y ∈ (chartAt E x).target,
        Tendsto (fun p : ℕ × E => chartCoeff (chartAt E x) (F (r (χ p.1))) (z, p.2))
          (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt E x) (F i) (z, y))))
    {ι : Type*} [Finite ι] {Z : ℕ → ι → ℝ × ℝ} {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    {r : ℕ → κ} {D : ℕ → Set (ℝ × ℝ)} {v : ℕ → ℝ × ℝ → X}
    (hD : ∀ n, Icc (0 : ℝ) 1 ×ˢ univ \ (⋃ i, ball (Z n i) (δ n)) ⊆ D n)
    (hv : ∀ n, IsStripSolution T₀ T₁ (F (r n)) (D n) (v n)) {A : ℝ}
    (hA : ∀ n, ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ univ \ ⋃ i, closedBall (Z n i) (δ n),
      ENNReal.ofReal (‖fderiv ℝ (e ∘ v n) z‖ ^ 2) ≤ ENNReal.ofReal A)
    {x y : X} (hx : x ∈ T₀ ∩ T₁) (hy : y ∈ T₀ ∩ T₁)
    (hbot : ∀ n, ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), dist (e (v n z)) (e x) < ε)
    (htop : ∀ n, ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, dist (e (v n z)) (e y) < ε)
    {I : Type*} [Finite I] (h : I → C(X, Circle)) {G : ℕ → I → C(closedBall (0 : ℂ) 1, Circle)}
    (hG : ∀ n i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (∀ j, δ n < dist z (Z n j)) →
      stripForm (G n i) z = h i (v n z))
    (hGe : ∀ n i, G n i StripPath.bottomPoint = h i x ∧ G n i StripPath.topPoint = h i y) :
    ∃ (ψ : ℕ → ℕ) (m : ℕ) (c : ℕ → Fin m → ℝ) (B : Fin m → Set (ℝ × ℝ))
      (w : Fin m → ℝ × ℝ → X) (p : Fin (m + 1) → X),
      StrictMono ψ ∧ (∀ i j, i ≠ j → Tendsto (fun n => |c n i - c n j|) atTop atTop) ∧
      (∀ j, (∃ i, IsStripSolution T₀ T₁ (F i) univ (w j)) ∧
        IsPuncturedLimit (fun n z => e (v (ψ n) (z.1, z.2 + c n j))) 0 (B j) (e ∘ w j) ∧
        ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ \ B j, ∃ r > 0, ∀ᶠ n in atTop, ∀ i, Disjoint (closedBall z r)
          (closedBall ((Z (ψ n) i).1, (Z (ψ n) i).2 - c n j) (δ (ψ n)))) ∧
      (∀ i, p i ∈ T₀ ∩ T₁) ∧ p 0 = x ∧ p (Fin.last m) = y ∧
      (∀ i, (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R),
          dist (e (w i z)) (e (p i.castSucc)) < ε) ∧
        (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R,
          dist (e (w i z)) (e (p i.succ)) < ε) ∧
        ∃ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), w i z ≠ p i.castSucc) ∧
      ∀ u : Fin m → C(closedBall (0 : ℂ) 1, X),
        (∀ j, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), stripForm (u j) z = w j z) →
        (∀ j, u j StripPath.bottomPoint = p j.castSucc ∧ u j StripPath.topPoint = p j.succ) →
        ∀ᶠ n in atTop, ∀ i (Θ : C(closedBall (0 : ℂ) 1, ℝ))
          (Θ' : Fin m → C(closedBall (0 : ℂ) 1, ℝ)),
          (∀ z, Circle.exp (Θ z) = G (ψ n) i z) → (∀ j z, Circle.exp (Θ' j z) = h i (u j z)) →
          Θ StripPath.topPoint - Θ StripPath.bottomPoint =
            ∑ j, (Θ' j StripPath.topPoint - Θ' j StripPath.bottomPoint) :=
  exists_turning_chain_of_near T hfam hshift hsub hδ hD hv hA hx hy hbot htop
    (fun _ hε => Eventually.of_forall fun _ _ => (dist_self _).trans_lt hε) h hG hGe

end FurtherProofs.FloerNaturality

end
