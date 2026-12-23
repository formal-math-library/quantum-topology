/-
Three holes along parallel fibres show the product of a fibre and a disc with three holes.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.HoledCollar
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.MovedFibre
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.ShiftedHoles
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Sheets

/-!
# Three holes along parallel fibres

Let the first three holes of a cylinder with holes lie along parallel copies of a fibre of a map to
the circle.  If there are numbers of the cylinder with the right growth, then the fibre is visible
in the disc with three holes: the holes are turned to the same fibre, and everything is made a
product next to it.

## Main results

* `FurtherProofs.PropertyP.IsStack.isReplaceable_turn`: a hole is turned to a parallel fibre.
* `FurtherProofs.PropertyP.IsCollar.isDiscVisible`: the fibre is visible in the disc.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {a b E : N → ℂ} {L : List (ℝ × (N → ℂ))}
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {ρ ε : ℝ} {v : N → ℍ[ℝ]} {n : Counting}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {J : S × ℝ → N}

/-- **A hole in a collar is turned** to a parallel fibre. -/
theorem IsStack.isReplaceable_turn [Nonempty S] (hn : IsInvariant n) (hE : IsCircleMap E)
    (hJ : IsCollar E J ρ) {M M' R : List (ℝ × (N → ℂ))} {t τ : ℝ} (hτ : |τ| < ρ) {A : N → ℂ}
    (hA : ∀ y, A y = E y * Complex.exp (τ * Complex.I)) (H : IsStack a b M) (H' : IsStack a b M')
    (hM : M.Perm ((t, A) :: R)) (hM' : M'.Perm ((t, E) :: R)) (ht : 0 < t)
    (hR : ∀ h ∈ R, h.1 ≠ t) : H.IsReplaceable n H' := by
  refine (H'.isReplaceable_of_path hn H hM' hM ht hR (φ := fun _ => τ) contMDiff_const hA
    isClosed_univ (fun s hs y _ hy => ?_) fun y hy => (hy trivial).elim).2
  have h1 : |s * τ| < ρ := by
    rw [abs_mul, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (abs_nonneg τ) hs.2).trans_lt hτ
  refine hJ.mfderiv_ne_zero_of_lt (g := fun _ => 1) (μ := fun t => t + s * τ) (fun _ => norm_one)
    (hE.mul (IsCircleMap.exp (f := fun _ => s * τ) contMDiff_const))
    (contDiff_id.add contDiff_const) (fun t => by simp) (fun s' t ht => ?_) ?_
  · rw [hJ.apply_eq s' t ht, one_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  · have h2 := abs_lt.1 (h1.trans_le hJ.le_pi)
    have h3 : E y = Complex.exp ((-(s * τ) : ℝ) * Complex.I) := by
      rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg]
      exact eq_inv_of_mul_eq_one_left hy
    rwa [h3, Complex.arg_exp_mul_I, (toIocMod_eq_self _).2 ⟨by linarith, by linarith⟩, abs_neg]

/-- Holes along three parallel fibres are replaced by holes along the same fibre. -/
theorem IsCollar.exists_isReplaceable [Nonempty S] (hn : IsInvariant n) (hE : IsCircleMap E)
    (hJ : IsCollar E J ρ) {E₀ E₁ E₂ : N → ℂ} {t₀ t₁ t₂ : ℝ}
    (H : IsStack a b ((t₀, E₀) :: (t₁, E₁) :: (t₂, E₂) :: L))
    (hL : ((t₀, E₀) :: (t₁, E₁) :: (t₂, E₂) :: L).Pairwise fun h h' => h.1 < h'.1)
    (hEi : ∀ A ∈ [E₀, E₁, E₂], ∃ τ : ℝ, |τ| < ρ ∧
      ∀ y, A y = E y * Complex.exp (τ * Complex.I)) (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    ∃ L' : List (ℝ × (N → ℂ)), (∀ h ∈ L', 1 / 2 + ε ≤ h.1) ∧
      ∃ H' : IsStack a b ((1 / 2 - ε / 4, E) :: (1 / 2, E) :: (1 / 2 + ε / 4, E) :: L'),
        H.IsReplaceable n H' := by
  let L' : List (ℝ × (N → ℂ)) := L.map fun h => ((3 + h.1) / 4, h.2)
  have hL' : ∀ h ∈ L', h.1 ∈ Ico (3 / 4 : ℝ) 1 ∧ IsCircleMap h.2 := List.forall_mem_map.2
    fun h hh => by
      obtain ⟨h1, h2⟩ := H.hole h (by simp [hh])
      exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, h2⟩
  have hS : ∀ {A₀ A₁ A₂ : N → ℂ}, IsCircleMap A₀ → IsCircleMap A₁ → IsCircleMap A₂ →
      IsStack a b ((1 / 2 - ε / 4, A₀) :: (1 / 2, A₁) :: (1 / 2 + ε / 4, A₂) :: L') :=
    fun h₀ h₁ h₂ => ⟨H.left, H.right, by
      simp only [List.forall_mem_cons]
      exact ⟨⟨⟨by linarith, by linarith⟩, h₀⟩, ⟨by norm_num, h₁⟩, ⟨⟨by linarith, by linarith⟩, h₂⟩,
        fun h hh => ⟨⟨by linarith [(hL' h hh).1.1], (hL' h hh).1.2⟩, (hL' h hh).2⟩⟩⟩
  have h₀ : IsCircleMap E₀ := (H.hole (t₀, E₀) (by simp)).2
  have h₁ : IsCircleMap E₁ := (H.hole (t₁, E₁) (by simp)).2
  have h₂ : IsCircleMap E₂ := (H.hole (t₂, E₂) (by simp)).2
  obtain ⟨⟨τ₀, hτ₀, e₀⟩, ⟨τ₁, hτ₁, e₁⟩, ⟨τ₂, hτ₂, e₂⟩, -⟩ := by
    simpa only [List.forall_mem_cons] using hEi
  refine ⟨L', fun h hh => by linarith [(hL' h hh).1.1], hS hE hE hE, ?_⟩
  have r₀ : H.IsReplaceable n (hS h₀ h₁ h₂) := H.isReplaceable_of_map_snd hn _ (by simp [L']) hL
    (by
      simp only [List.pairwise_cons, List.forall_mem_cons] at hL ⊢
      exact ⟨⟨by linarith, by linarith, fun h hh => by linarith [(hL' h hh).1.1]⟩,
        ⟨by linarith, fun h hh => by linarith [(hL' h hh).1.1]⟩,
        fun h hh => by linarith [(hL' h hh).1.1],
        List.pairwise_map.2 (hL.2.2.2.imp fun h => by linarith)⟩)
  have r₁ : (hS h₀ h₁ h₂).IsReplaceable n (hS hE h₁ h₂) :=
    (hS h₀ h₁ h₂).isReplaceable_turn hn hE hJ hτ₀ e₀ (hS hE h₁ h₂) .rfl .rfl (by linarith) (by
      simp only [List.forall_mem_cons]
      exact ⟨by linarith, by linarith, fun h hh => by linarith [(hL' h hh).1.1]⟩)
  have r₂ : (hS hE h₁ h₂).IsReplaceable n (hS hE hE h₂) :=
    (hS hE h₁ h₂).isReplaceable_turn hn hE hJ hτ₁ e₁ (hS hE hE h₂) (.swap _ _ _) (.swap _ _ _)
      (by norm_num) (by
      simp only [List.forall_mem_cons]
      exact ⟨by linarith, by linarith, fun h hh => by linarith [(hL' h hh).1.1]⟩)
  have r₃ : (hS hE hE h₂).IsReplaceable n (hS hE hE hE) :=
    (hS hE hE h₂).isReplaceable_turn (R := _ :: _ :: L') hn hE hJ hτ₂ e₂ (hS hE hE hE)
      (List.perm_middle (l₁ := [_, _])) (List.perm_middle (l₁ := [_, _]))
      (by linarith) (by
      simp only [List.forall_mem_cons]
      exact ⟨by linarith, by linarith, fun h hh => by linarith [(hL' h hh).1.1]⟩)
  exact fun {_} hf => r₀.trans (r₁.trans (r₂.trans r₃)) hf

/-- **A surface with three holes along parallel copies** is visible in the disc with three holes. -/
theorem IsProductCollar.isDiscVisible {K : SurfaceNeck} {J : K × ℝ → N} (hn : IsInvariant n)
    {α : ℝ} {E₀ E₁ E₂ : N → ℂ} {t₀ t₁ t₂ : ℝ}
    (H : IsStack a b ((t₀, E₀) :: (t₁, E₁) :: (t₂, E₂) :: L))
    (hL : ((t₀, E₀) :: (t₁, E₁) :: (t₂, E₂) :: L).Pairwise fun h h' => h.1 < h'.1)
    (hE : IsCircleMap E) (hEi : ∀ A ∈ [E₀, E₁, E₂], ∃ τ : ℝ, |τ| < ρ ∧
      ∀ y, A y = E y * Complex.exp (τ * Complex.I))
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ v) (hv1 : ∀ y, v y * v y = -1) (hJ : IsCollar E J ρ)
    (hp : IsProductCollar J ρ K.normal K.tangent f v a b) (haK : ∀ s, a (J (s, 0)) = K.left s)
    (hbK : ∀ s, b (J (s, 0)) = K.right s) {X : TwistedSpace} (hX : X.IsConnected)
    {j : (H.cylinder hf).piece → X.toPiece} (hj : (H.cylinder hf).IsIn v X j)
    {l : List (Place X.toPiece)} (hl : IsSeparated l) (hlj : ∀ p ∈ l, Disjoint p.zeros (range j))
    {w : List {E : N → ℂ // IsCircleMap E}} {F : {E : N → ℂ // IsCircleMap E}} {τ : ℝ}
    (hF : ∀ y, F.1 y = E y * Complex.exp (τ * Complex.I)) (hg : HasGrowth (α * K.complexity / 2)
      fun m => H.number hf n hj l (w ++ List.replicate m F)) :
    K.IsDiscVisible ![-1 / 4, 0, 1 / 4] n α := by
  obtain ⟨ε, hε, hε1, hερ⟩ : ∃ ε > 0, ε ≤ 1 / 4 ∧ ε < ρ :=
    ⟨min (1 / 4) (ρ / 2), lt_min (by norm_num) (half_pos hJ.pos), min_le_left _ _,
      (min_le_right _ _).trans_lt (half_lt_self hJ.pos)⟩
  obtain ⟨L', hL', H', h⟩ := hJ.exists_isReplaceable hn hE H hL hEi hε hε1
  obtain ⟨X', j', hj', l', c, hX', hl', hlj', hc, hnum⟩ := h hf hv hv1 hj hX hl hlj
  refine hp.isDiscVisible_of_stack hn H' hf hL' hJ haK hbK hε (by linarith) hερ hX' hj' hl' hlj'
    (w := w) hF ?_
  have h1 : ∀ m, (H'.number hf n hj' l' (w ++ List.replicate m F) : ℂ) =
      c * H.number hf n hj l (w ++ List.replicate m F) := fun m => by exact_mod_cast hnum _
  simpa only [h1] using hg.const_mul (c := (c : ℂ)) (by exact_mod_cast hc)

/-- **The frame, the complex structure and the labels** of a cylinder with holes in a space can be
changed. -/
theorem IsStack.exists_isIn_of_sq {a' b' c d : N → ℂ} (H : IsStack a b L) (H' : IsStack a' b' L)
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    {f' : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
    (hf' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f' univ)
    (hff' : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ fun i => f i x + t • (f' i x - f i x))
    (hc : IsCircleMap c) (hd : IsCircleMap d) (ha : ∀ x, a' x = c x ^ 2 * a x)
    (hb : ∀ x, b' x = d x ^ 2 * b x) {Q : ℝ × N → ℍ[ℝ]}
    (hQ : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ Q) (hQ1 : ∀ p, ‖Q p‖ = 1)
    (hQ0 : ∀ x, Q (0, x) = 1) {v' : N → ℍ[ℝ]}
    (hv : ∀ x, v' x = star (Q (1, x)) * v x * Q (1, x)) {X : TwistedSpace}
    {j : (H.cylinder hf).piece → X.toPiece} (hj : (H.cylinder hf).IsIn v X j) :
    ∃ (j' : (H'.cylinder hf').piece → X.toPiece) (hj' : (H'.cylinder hf').IsIn v' X j'),
      range j' ⊆ range j ∧ ∀ l w, H'.number hf' n hj' l w = H.number hf n hj l w := by
  have h1 : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ fun i => f' i x + t • (f i x - f' i x) := fun x t ht => by
    have h : (fun i => f i x + (1 - t) • (f' i x - f i x)) =
      fun i => f' i x + t • (f i x - f' i x) := funext fun i => by module
    exact h ▸ hff' x (1 - t) ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
  have h2 : ∀ {z : ℂ} (x : ℂ), z ≠ 0 → x = z⁻¹ ^ 2 * (z ^ 2 * x) := fun x hz => by
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hz, one_pow, one_mul]
  obtain ⟨m, hms, hm, hmv, hmb⟩ := H'.exists_map_of_sq H hf' hf h1
    (hc.contMDiff.continuous.inv₀ hc.ne_zero) (hd.contMDiff.continuous.inv₀ hd.ne_zero)
    (fun x => (h2 _ (hc.ne_zero x)).trans (by rw [ha, Pi.inv_apply]))
    (fun x => (h2 _ (hd.ne_zero x)).trans (by rw [hb, Pi.inv_apply]))
    (Q := fun p => star (Q p)) (conjugation.contDiff.comp_contMDiff hQ)
    (fun p => (norm_star _).trans (hQ1 p)) (fun x => by rw [hQ0, star_one]) (v := v') (v' := v)
    fun x => by
      have h3 := self_mul_star_of_norm_eq_one (hQ1 (1, x))
      rw [hv, star_star, mul_assoc, mul_assoc, mul_assoc, h3, mul_one, ← mul_assoc, h3, one_mul]
  exact ⟨j ∘ m, ⟨hj.isPart.comp hm, hj.carriesField.comp hmv hj.isPart hm⟩,
    range_comp_subset_range m j, H'.number_comp H hf' hf hms hmb hj _⟩

/-- **A fibre with three holes along parallel copies** is visible in the disc with three holes, for
every frame and every complex structure for which it is a complex curve. -/
theorem IsCollar.isDiscVisible [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]
    [ConnectedSpace S] (hn : IsInvariant n) {α : ℝ} {E₀ E₁ E₂ : N → ℂ} {t₀ t₁ t₂ : ℝ}
    (H : IsStack a b ((t₀, E₀) :: (t₁, E₁) :: (t₂, E₂) :: L))
    (hL : ((t₀, E₀) :: (t₁, E₁) :: (t₂, E₂) :: L).Pairwise fun h h' => h.1 < h'.1)
    (hE : IsCircleMap E) (hEi : ∀ A ∈ [E₀, E₁, E₂], ∃ τ : ℝ, |τ| < ρ ∧
      ∀ y, A y = E y * Complex.exp (τ * Complex.I))
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) (hv : IsNormalField f E v)
    (hJ : IsCollar E J ρ) (hb : ∃ (o : Manifold.Orientation (𝓡 2) S) (u : S → ℂ) (m : ℤ),
      ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ u ∧ (∀ s, ‖u s‖ = 1) ∧ Odd m ∧
        circlePairing o u (fun s => b (J (s, 0))) = m) {X : TwistedSpace} (hX : X.IsConnected)
    {j : (H.cylinder hf).piece → X.toPiece} (hj : (H.cylinder hf).IsIn v X j)
    {l : List (Place X.toPiece)} (hl : IsSeparated l) (hlj : ∀ p ∈ l, Disjoint p.zeros (range j))
    {w : List {E : N → ℂ // IsCircleMap E}} {F : {E : N → ℂ // IsCircleMap E}} {τ : ℝ}
    (hF : ∀ y, F.1 y = E y * Complex.exp (τ * Complex.I))
    (hg : HasGrowth (α * (hJ.neck hf H.left H.right hb).complexity / 2)
      fun m => H.number hf n hj l (w ++ List.replicate m F)) :
    (hJ.neck hf H.left H.right hb).IsDiscVisible ![-1 / 4, 0, 1 / 4] n α := by
  obtain ⟨c, d, Q, f', hc, hd, hQ, hQ1, hQ0, hf', hseg, hv', hab, r, hr, hp⟩ :=
    hJ.exists_isProductCollar hE H.left H.right hf hv
  obtain ⟨ε, hε, hε1, hεr⟩ : ∃ ε > 0, ε ≤ 1 / 4 ∧ ε < r :=
    ⟨min (1 / 4) (r / 2), lt_min (by norm_num) (half_pos hr.1), min_le_left _ _,
      (min_le_right _ _).trans_lt (half_lt_self hr.1)⟩
  obtain ⟨L', hL', H', h⟩ := hJ.exists_isReplaceable hn hE H hL hEi hε hε1
  obtain ⟨X', j', hj', l', q, hX', hl', hlj', hq, hnum⟩ :=
    h hf hv.contMDiff hv.mul_self hj hX hl hlj
  -- the frame, the complex structure and the labels are changed
  have H'' : IsStack (fun x => c x ^ 2 * a x) (fun x => d x ^ 2 * b x)
      ((1 / 2 - ε / 4, E) :: (1 / 2, E) :: (1 / 2 + ε / 4, E) :: L') :=
    ⟨(hc.pow 2).mul H.left, (hd.pow 2).mul H.right, H'.hole⟩
  obtain ⟨j'', hj'', hjj, hnum'⟩ := H'.exists_isIn_of_sq H'' hf hf' hseg hc hd (fun _ => rfl)
    (fun _ => rfl) hQ hQ1 hQ0 (fun _ => rfl) hj'
  refine hp.isDiscVisible_of_stack (K := hJ.neck hf H.left H.right hb) hn H'' hf' hL'
    (hJ.mono hr.1 hr.2) (fun s => (hab s).1) (fun s => (hab s).2) hε (by linarith) hεr hX' hj'' hl'
    (fun p hp => (hlj' p hp).mono_right hjj) (w := w) hF ?_
  have h1 : ∀ m, (H''.number hf' n hj'' l' (w ++ List.replicate m F) : ℂ) =
      q * H.number hf n hj l (w ++ List.replicate m F) := fun k => by
    rw [hnum']
    exact_mod_cast hnum _
  simpa only [h1] using hg.const_mul (c := (q : ℂ)) (by exact_mod_cast hq)

end FurtherProofs.PropertyP
