/-
Sheets of a visible fibre as first holes.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.FirstHole
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.MoreSheet
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.SeamSheets
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Top
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Collar

/-!
# The largest rate of a sheet

Let the fibre of `G` be visible and have three more sheets than that of `G₃`, the first two of them
parallel.  The hole is taken apart into three holes along the sheets and one along the fibre of
`G₃`.  Then the insertions of the first sheet have the largest possible rate, since those of `G`
have.

## Main results

* `FurtherProofs.PropertyP.exists_hasGrowth_of_hasMoreSheet`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  {a b G A₁ A₂ A₃ G₁ G₂ G₃ : N → ℂ} {J₁ J₂ J₃ : S × ℝ → N} {ρ₁ ρ₂ ρ₃ : ℝ} {g₁ g₂ g₃ : S → ℂ}
  {μ₁ μ₂ μ₃ ν₁ ν₂ ν₃ : ℝ → ℝ} {n : Counting} {α : ℝ} {σ : ℤ → Finset ℂ}
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {v : N → ℍ[ℝ]}

/-- **The surface of three sheets has the largest possible rate.** -/
theorem exists_hasGrowth_of_hasMoreSheet (o : Manifold.Orientation (𝓡 3) N) (hn : IsInvariant n)
    (hα : 0 < α) (hσ : IsSpectrum n α σ) (hs : SplitsHoles n)
    (hr : ∀ x, G x = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) G x ≠ 0) (hc : IsConnected {x | G x = 1})
    (hA₁ : IsCircleMap A₁) (hA₂ : IsCircleMap A₂)
    (h₁ : HasMoreSheet b A₁ G₁ G J₁ ρ₁ g₁ μ₁ ν₁) (h₂ : HasMoreSheet b A₂ G₂ G₁ J₂ ρ₂ g₂ μ₂ ν₂)
    (h₃ : HasMoreSheet b A₃ G₃ G₂ J₃ ρ₃ g₃ μ₃ ν₃)
    (hA : ∃ φ : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ φ ∧
      ∀ x, A₂ x = A₁ x * Complex.exp (φ x * Complex.I))
    (hpos : 0 < complexity A₁) (hpos' : 0 < complexity G) (hV : IsVisible n α N a b G)
    {t₀ t₁ t₂ t₃ : ℝ} (ht₀ : 0 < t₀) (ht₁ : t₀ < t₁) (ht₂ : t₁ < t₂) (ht₃ : t₂ < t₃)
    (hG₂ : IsCircleMap G₂) (H' : IsStack a b [(t₀, A₁), (t₁, A₂), (t₂, A₃), (t₃, G₃)])
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) (hv : IsNormalField f G v) :
    ∃ (X : TwistedSpace) (j : (H'.cylinder hf).piece → X.toPiece)
      (hj : (H'.cylinder hf).IsIn v X j) (l : List (Place X.toPiece)) (k : ℕ), X.IsConnected ∧
        IsSeparated l ∧ (∀ p ∈ l, Disjoint p.zeros (range j)) ∧
          HasGrowth (α * complexity A₁ / 2) fun m => H'.number hf n hj l
            (List.replicate k ⟨G₂, hG₂⟩ ++ List.replicate m ⟨A₁, hA₁⟩) := by
  obtain ⟨_, _, _, H, hV⟩ := hV
  obtain ⟨X, j, hj, l, hX, hl, hlj, hgr⟩ := hV f hf v hv
  have hG := (H.hole _ List.mem_cons_self).2
  have hG₁ := h₁.isCircleMap hA₁ hG
  have hr₁ : ∀ x, G₁ x = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) G₁ x ≠ 0 := fun x =>
    h₁.mfderiv_ne_zero hA₁ hG hr
  have hr₂ : ∀ x, G₂ x = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) G₂ x ≠ 0 := fun x =>
    h₂.mfderiv_ne_zero hA₂ hG₁ hr₁
  have hc₂ := h₂.isConnected hA₂ (h₁.isConnected hA₁ hc)
  have ht : t₃ < 1 := (H'.hole (t₃, G₃) (by simp)).1.2
  obtain ⟨o₁⟩ := h₁.isCollar.nonempty_orientation h₁.lt_pi.le hA₁.contMDiff o
  obtain ⟨m, hm, hgm⟩ := h₁.isCrossing.exists_odd (H.right.contMDiff.comp
    (h₁.isCollar.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)))
    (fun _ => H.right.norm_eq_one _) o₁
  have hb : ∃ (o : Manifold.Orientation (𝓡 2) S) (u : S → ℂ) (m : ℤ),
      ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ u ∧ (∀ s, ‖u s‖ = 1) ∧ Odd m ∧
        circlePairing o u (fun s => b (J₁ (s, 0))) = m :=
    ⟨o₁, g₁, m, h₁.isCrossing.contMDiff, h₁.isCrossing.norm_eq_one, hm, hgm⟩
  -- the stacks in between
  have K₀ : IsStack a b [] := ⟨H.left, H.right, fun h hh => by simp at hh⟩
  have K₁ : IsStack a b [(t₀, A₁), (t₁, G₁)] :=
    ((K₀.cons (by linarith) (by linarith) hG₁).cons ht₀.le (by linarith) hA₁)
  have K₂ : IsStack a b [(t₀, A₁), (t₁, A₂), (t₂, G₂)] :=
    (((K₀.cons (by linarith) (by linarith) hG₂).cons (by linarith) (by linarith) hA₂).cons ht₀.le
      (by linarith) hA₁)
  have M₁ : IsStack a b [(t₀, G₁), (t₂, A₁)] :=
    ((K₀.cons (by linarith) (by linarith) hA₁).cons ht₀.le (by linarith) hG₁)
  have M₂ : IsStack a b [(t₀, G₂), (t₁, A₂), (t₂, A₁)] :=
    (((K₀.cons (by linarith) (by linarith) hA₁).cons (by linarith) (by linarith) hA₂).cons ht₀.le
      (by linarith) hG₂)
  have e₁ : H.IsReplaceable n K₁ :=
    hs o h₁ (L := []) (L' := []) (.inl ⟨rfl, rfl⟩) (by simp) (by simp [ht₁]) H K₁
  have e₂ : K₁.IsReplaceable n K₂ :=
    hs o h₂ (L := [(t₀, A₁)]) (L' := []) (.inl ⟨rfl, rfl⟩) (by simp [ht₁])
      (by simp [ht₁, ht₂, ht₁.trans ht₂]) K₁ K₂
  have e₃ : K₂.IsReplaceable n H' :=
    hs o h₃ (L := [(t₀, A₁), (t₁, A₂)]) (L' := []) (.inl ⟨rfl, rfl⟩)
      (by simp [ht₁, ht₂, ht₁.trans ht₂])
      (by simp [ht₁, ht₂, ht₃, ht₁.trans ht₂, ht₂.trans ht₃, ht₁.trans (ht₂.trans ht₃)]) K₂ H'
  have e₄ : H.IsReplaceable n M₁ :=
    hs o h₁ (L := []) (L' := []) (.inr ⟨rfl, rfl⟩) (by simp) (by simp [ht₁.trans ht₂]) H M₁
  have e₅ : M₁.IsReplaceable n M₂ :=
    hs o h₂ (L := []) (L' := [(t₂, A₁)]) (.inr ⟨rfl, rfl⟩) (by simp [ht₁.trans ht₂])
      (by simp [ht₁, ht₂, ht₁.trans ht₂]) M₁ M₂
  have r₁ : H.IsReplaceable n K₂ := e₁.trans e₂
  have r₂ : H.IsReplaceable n H' := r₁.trans e₃
  have r₃ : H.IsReplaceable n M₂ := e₄.trans e₅
  obtain ⟨X', j', hj', l', c, hX', hl', hlj', hc0, hnum⟩ :=
    r₂ hf hv.contMDiff hv.mul_self hj hX hl hlj
  obtain ⟨X₂, j₂, hj₂, l₂, d, hX₂, hl₂, hlj₂, hd0, hnum₂⟩ :=
    r₃ hf hv.contMDiff hv.mul_self hj hX hl hlj
  -- the linear form
  let e : Fin 2 → {E : N → ℂ // IsCircleMap E} := ![⟨A₁, hA₁⟩, ⟨G₂, hG₂⟩]
  let φ := insertionForm n ((H.slab hf).map hj.isPart) l fun k => H.angle hf hj (e k)
  have h0 : ∀ p, φ ((∏ r ∈ σ (complexity A₁), (MvPolynomial.X 0 - MvPolynomial.C r)) * p) = 0 :=
    fun p => by
      have h5 := hσ.insertionForm_eq_zero H' ht₀ (by
        simp [ht₁, ht₁.trans ht₂, ht₁.trans (ht₂.trans ht₃)]) hf h₁.isCollar
        h₁.lt_pi hb hn hv.contMDiff hv.mul_self hX' hj' hl' hlj' e (i := 0) rfl p
      rw [IsStack.insertionForm_eq_mul hnum e] at h5
      exact (mul_eq_zero.1 h5).resolve_left (by exact_mod_cast hc0)
  obtain ⟨S', _, _, _, _, _, _, J', ρ', hJ', hρ'⟩ :=
    exists_isCollar hG₂.contMDiff hG₂.norm_eq_one hr₂ hc₂
  obtain ⟨o'⟩ := hJ'.nonempty_orientation hρ'.le hG₂.contMDiff o
  have h1 : ∀ p, φ ((∏ r ∈ σ (complexity G₂), (MvPolynomial.X 1 - MvPolynomial.C r)) * p) = 0 :=
    fun p => by
      have h5 := hσ.insertionForm_eq_zero M₂ ht₀ (by simp [ht₁, ht₁.trans ht₂]) hf hJ' hρ'
        ⟨o', h₂.exists_odd hA₂ hG₁ H.right hJ' o'⟩ hn hv.contMDiff hv.mul_self hX₂ hj₂ hl₂ hlj₂
        e (i := 1) rfl p
      rw [IsStack.insertionForm_eq_mul hnum₂ e] at h5
      exact (mul_eq_zero.1 h5).resolve_left (by exact_mod_cast hd0)
  -- the complexities
  have k₁ := h₁.complexity_eq hA₁ hG hr
  have k₂ := h₂.complexity_eq hA₂ hG₁ hr₁
  have k₃ : complexity A₂ = complexity A₁ :=
    h₂.isCollar.complexity_eq.trans h₁.isCollar.complexity_eq.symm
  have hr0 : 0 < α * complexity A₁ / 2 := by
    have : (0 : ℝ) < complexity A₁ := by exact_mod_cast hpos
    positivity
  have hfree : ((H.slab hf).map hj.isPart).IsFree l (slotTime 0) 1 := fun p hp x hx hxS =>
    (disjoint_left.1 (hlj p hp) hx (image_subset_range _ _ hxS)).elim
  have hrate : (2 : ℕ) * (α * complexity A₁ / 2) + α * complexity G₂ / 2 =
      α * complexity G / 2 := by
    rw [k₁, k₂, k₃]
    push_cast
    ring
  have hgr' : HasGrowth ((2 : ℕ) * (α * complexity A₁ / 2) + α * complexity G₂ / 2) fun m =>
      φ ((((2 : ℕ) : MvPolynomial (Fin 2) ℂ) * MvPolynomial.X 0 + MvPolynomial.X 1) ^ m) := by
    have h2 : ((H.slab hf).map hj.isPart).IsHomotopic (H.angle hf hj ⟨G, hG⟩)
        (H.angle hf hj (e 0) ^ 2 * H.angle hf hj (e 1)) := by
      obtain ⟨φ₁, hφ₁, q₁⟩ := h₁.exists_eq_mul_exp hA₁
      obtain ⟨φ₂, hφ₂, q₂⟩ := h₂.exists_eq_mul_exp hA₂
      obtain ⟨φ₃, hφ₃, q₃⟩ := hA
      have key : ∀ y, A₁ y ^ 2 * G₂ y =
          G y * Complex.exp ((-(φ₁ y + φ₂ y + φ₃ y) : ℝ) * Complex.I) := fun y => by
        have q₅ := Complex.exp_ne_zero ((φ₁ y + φ₂ y + φ₃ y : ℝ) * Complex.I)
        rw [q₁, q₂, q₃, Complex.ofReal_neg, neg_mul, Complex.exp_neg, ← div_eq_mul_inv,
          eq_div_iff q₅]
        push_cast
        rw [add_mul, add_mul, Complex.exp_add, Complex.exp_add]
        ring
      refine H.isHomotopic_angle hf hj (φ := fun x => -(φ₁ x + φ₂ x + φ₃ x))
        ((hφ₁.add hφ₂).add hφ₃).neg fun x => ?_
      have q₄ : ∀ E : {E : N → ℂ // IsCircleMap E}, (H.angle hf hj E : X.toPiece → ℂ) (j x) =
          E.1 ((H.cylinder hf).base x).2 := fun E =>
        hj.isPart.injective.extend_apply (fun x => E.1 ((H.cylinder hf).base x).2) 0 x
      show (H.angle hf hj (e 0) : X.toPiece → ℂ) (j x) ^ 2 *
        (H.angle hf hj (e 1) : X.toPiece → ℂ) (j x) = _
      rw [q₄, q₄]
      exact key _
    rw [hrate]
    simp only [φ, insertionForm_pow (E := fun k => H.angle hf hj (e k)) hn hX hl hfree h2]
    simpa [IsStack.number] using hgr
  have hs0 : 0 ≤ α * complexity G₂ / 2 := by
    rcases (σ (complexity G₂)).eq_empty_or_nonempty with h2 | ⟨r, hr⟩
    · refine (hgr' 0 le_rfl ?_ ?_).elim
      · rw [hrate]
        have : (0 : ℝ) < complexity G := by exact_mod_cast hpos'
        positivity
      · have h3 : ∀ p, φ p = 0 := fun p => by simpa [h2] using h1 p
        simpa [h3] using Asymptotics.isBigO_zero _ _
    · exact (norm_nonneg r).trans (hσ.norm_le _ r hr)
  obtain ⟨r, hrσ, hrn, k, hk⟩ := exists_top h0 h1 two_pos hr0 hs0 (hσ.norm_le _) (hσ.norm_le _) hgr'
  refine ⟨X', j', hj', l', k, hX', hl', hlj', ?_⟩
  let ψ : Polynomial ℂ →ₗ[ℂ] ℂ := φ ∘ₗ (LinearMap.mulRight ℂ (MvPolynomial.X 1 ^ k)) ∘ₗ
    (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ)).toLinearMap
  have hψ : ∀ q, ψ q = φ (Polynomial.aeval (MvPolynomial.X 0) q * MvPolynomial.X 1 ^ k) :=
    fun _ => rfl
  have h2 : HasGrowth (α * complexity A₁ / 2) fun m => ψ (Polynomial.X ^ m) := by
    refine (hasGrowth_iff ψ (S := σ (complexity A₁)) (fun q => ?_) hr0).2 ⟨r, hrσ, hrn.ge, hk⟩
    have h3 := h0 (Polynomial.aeval (MvPolynomial.X 0) q * MvPolynomial.X 1 ^ k)
    rw [hψ, map_mul (Polynomial.aeval _), mul_assoc, map_prod]
    simpa using h3
  have h3 := h2.const_mul (c := (c : ℂ)) (by exact_mod_cast hc0)
  have h4 : ∀ m, (c : ℂ) * ψ (Polynomial.X ^ m) = H'.number hf n hj' l'
      (List.replicate k ⟨G₂, hG₂⟩ ++ List.replicate m ⟨A₁, hA₁⟩) := fun m => by
    have h5 : (Polynomial.aeval (MvPolynomial.X 0) (Polynomial.X ^ m : Polynomial ℂ) *
        MvPolynomial.X 1 ^ k : MvPolynomial (Fin 2) ℂ) =
        ((List.replicate k (1 : Fin 2) ++ List.replicate m 0).map MvPolynomial.X).prod := by
      simp [mul_comm]
    have h6 := congrArg (fun q : ℚ => (q : ℂ)) (hnum (List.replicate k ⟨G₂, hG₂⟩ ++
      List.replicate m ⟨A₁, hA₁⟩))
    push_cast at h6
    rw [h6, hψ, h5, insertionForm_prod hn hX hl hfree, IsStack.number]
    simp [e]
  simpa only [h4] using h3

end FurtherProofs.PropertyP
