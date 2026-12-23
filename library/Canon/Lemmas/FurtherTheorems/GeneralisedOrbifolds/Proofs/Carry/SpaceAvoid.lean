/-
Curves and squares in space are moved off a set covered by countably many `C¹` curves.
-/
import Canon.Bridge.Proofs.CGP.Exists.Shrink
import Canon.Homfly.GraphBasis.Proofs.Spanning.Drawable
import Canon.Homfly.GraphBasis.Proofs.Spanning.Upright
import Canon.Lemmas.Analysis.LipschitzPerturbation
import Canon.Lemmas.RibbonGraph.AxisGerm
import Canon.Lemmas.Skein.TwoCores.Generic

/-!
# Drawings are moved off curves

A drawing in space is made of finitely many curves and disjoint embedded squares.  A small move
with support in a given open set carries it off a closed set that is covered there by countably
many curves of class `C¹`: the squares are shrunk towards their centres, and the result is
translated.  By a count of dimensions almost every translation carries all curves and centres off
the set, for all factors of a sequence at once, and for a small factor it then carries off the
squares too.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_shrink`: squares shrunk towards their centres.
* `FurtherTheorems.GeneralisedOrbifolds.exists_shift`: a compact set translated.
* `FurtherTheorems.GeneralisedOrbifolds.exists_supported_avoid`: the move.
-/

open Function RibbonGraphB RibbonGraphB.Exists Set SkeinStructure.GraphBasis
open scoped ContDiff Manifold NNReal Topology

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

variable {m : ℕ} {sq : Fin m → ℝ × ℝ → ℝ × ℝ × ℝ}

/-- Disjoint embedded squares in an open set are shrunk by any factor towards their centres, by a
diffeomorphism with support in the open set. -/
theorem exists_shrink (hsq : ∀ b, ContDiff ℝ ∞ (sq b))
    (himm : ∀ b, ∀ q ∈ unitSquare, Injective (fderiv ℝ (sq b) q))
    (hinj : ∀ b b', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare, sq b q = sq b' q' → b = b' ∧ q = q')
    {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U) (hsqU : ∀ b, ∀ q ∈ unitSquare, sq b q ∈ U) {μ : ℝ}
    (hμ : μ ∈ Ioc (0 : ℝ) 1) :
    ∃ g : SpaceDiffeo, IsSupportedIn g U ∧
      ∀ b, ∀ q ∈ unitSquare, g (sq b q) = sq b (mid + μ • (q - mid)) := by
  have hc : IsCompact unitSquare := isCompact_Icc.prod isCompact_Icc
  have hmem : ∀ q ∈ unitSquare, mid + μ • (q - mid) ∈ unitSquare := fun q hq => by
    have hmid : mid ∈ unitSquare := by norm_num [mid, unitSquare]
    have hconv : Convex ℝ unitSquare := (convex_Icc _ _).prod (convex_Icc _ _)
    have := hconv.add_smul_sub_mem hmid hq ⟨hμ.1.le, hμ.2⟩
    exact this
  obtain ⟨G, hG, hGU, -, hshrink⟩ : ∃ G, IsMove G ∧ (∀ τ, ∀ x ∉ U, G τ 0 x = x) ∧
      (∀ τ, ∀ b ∉ (Finset.univ : Finset (Fin m)), ∀ q ∈ unitSquare, G τ 0 (sq b q) = sq b q) ∧
      ∀ b ∈ (Finset.univ : Finset (Fin m)), ∀ q ∈ unitSquare,
        G 1 0 (sq b q) = sq b (mid + μ • (q - mid)) := by
    generalize (Finset.univ : Finset (Fin m)) = S
    induction S using Finset.induction with
    | empty => exact ⟨_, isMove_id, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, by simp⟩
    | insert a S ha ih =>
      obtain ⟨G, hG, hGU, hfix, hshrink⟩ := ih
      set K : Set (ℝ × ℝ × ℝ) := Uᶜ ∪ ⋃ b ∈ ({a}ᶜ : Set (Fin m)), sq b '' unitSquare with hK
      have hKc : IsClosed K := hU.isClosed_compl.union ((toFinite _).isClosed_biUnion fun b _ =>
        (hc.image (hsq b).continuous).isClosed)
      obtain ⟨H, hH, hHfix, hHsq⟩ := exists_shrinkMove (κ := fun p => sq a p.2)
        ((hsq a).comp contDiff_snd) (fun s _ q hq => himm a q hq)
        (fun s _ q hq q' hq' h => (hinj a a q hq q' hq' h).2)
        ((isClosed_singleton (x := (0 : ℝ))).prod hKc) (fun s _ q hq hm => by
          rcases hm.2 with h | h
          · exact h (hsqU a q hq)
          · obtain ⟨b, hb, q', hq', he⟩ := mem_iUnion₂.1 h
            exact hb (hinj b a q' hq' q hq he).1) hμ
      have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
      have hHK : ∀ τ, ∀ x ∈ K, H τ 0 x = x := fun τ x hx =>
        hHfix τ 0 h0 x ⟨mem_singleton _, hx⟩
      have hHb : ∀ b ≠ a, ∀ τ, ∀ q ∈ unitSquare, H τ 0 (sq b q) = sq b q := fun b hb τ q hq =>
        hHK τ _ (Or.inr (mem_iUnion₂.2 ⟨b, hb, mem_image_of_mem _ hq⟩))
      refine ⟨thenMove G H, hG.then_isMove hH, fun τ x hx => ?_, fun τ b hb q hq => ?_,
        fun b hb q hq => ?_⟩
      · show H _ 0 (G _ 0 x) = x
        rw [hGU _ x hx, hHK _ x (Or.inl hx)]
      · simp only [Finset.mem_insert, not_or] at hb
        show H _ 0 (G _ 0 _) = _
        rw [hfix _ b hb.2 q hq, hHb b hb.1 _ q hq]
      · rw [thenMove_one]
        rcases eq_or_ne b a with rfl | hne
        · rw [hfix 1 b ha q hq, hHsq 1 0 h0 q hq, Real.smoothTransition.one_of_one_le le_rfl,
            one_mul, sub_sub_cancel]
        · rw [hshrink b ((Finset.mem_insert.1 hb).resolve_left hne) q hq,
            hHb b hne 1 _ (hmem q hq)]
  obtain ⟨g, C, hC, hCU, hfix, hdet, heq⟩ := exists_supported_diffeomorph hU
    (θ := fun u x => G u 0 x)
    (hG.contDiff.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))).contDiffOn
    (fun u x hx => by
      by_contra h
      have := hG.injective u 0 ((hGU u _ h).trans rfl)
      exact h (this.symm ▸ hx))
    (fun u => (hG.injective u 0).injOn) (fun u p _ => hG.immersion u 0 p)
    (fun x _ => hG.eq_id 0 le_rfl 0 x)
    (isCompact_iUnion fun b => hc.image (hsq b).continuous)
    (iUnion_subset fun b => image_subset_iff.2 fun q hq => hsqU b q hq)
  exact ⟨g, ⟨hdet, C, hC, hCU, hfix⟩, fun b q hq =>
    (heq (mem_iUnion.2 ⟨b, mem_image_of_mem _ hq⟩)).trans
      (hshrink b (Finset.mem_univ b) q hq)⟩

/-- A compact subset of an open set is translated by any short vector, by a diffeomorphism with
support in the open set that moves no point further than the vector. -/
theorem exists_shift {L W : Set (ℝ × ℝ × ℝ)} (hL : IsCompact L) (hW : IsOpen W) (hLW : L ⊆ W) :
    ∃ ε > (0 : ℝ), ∀ v : ℝ × ℝ × ℝ, ‖v‖ < ε → ∃ g : SpaceDiffeo, IsSupportedIn g W ∧
      (∀ x ∈ L, g x = x + v) ∧ ∀ x, dist (g x) x ≤ ‖v‖ := by
  obtain ⟨C, hC, hLC, hCW⟩ := exists_compact_between hL hW hLW
  obtain ⟨f, hf1, hf0, hf⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤)
    𝓘(ℝ, ℝ × ℝ × ℝ) hL.isClosed hLC
  have hfs : ContDiff ℝ ∞ f := contMDiff_iff_contDiff.1 f.contMDiff
  obtain ⟨k, hk⟩ := hfs.lipschitzWith_of_hasCompactSupport (HasCompactSupport.intro hC hf0)
    (by simp)
  refine ⟨1 / ((k : ℝ) + 1), by positivity, fun v hv => ?_⟩
  have hkv : (k : ℝ) * ‖v‖ < 1 := by
    have h1 : ‖v‖ * ((k : ℝ) + 1) < 1 := (lt_div_iff₀ (by positivity)).1 hv
    nlinarith [norm_nonneg v]
  set u : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => f x • v
  have huL : LipschitzWith (k * ‖v‖₊) u := LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm, ← sub_smul, norm_smul, NNReal.coe_mul, coe_nnnorm, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by simpa [dist_eq_norm] using hk.dist_le_mul x y)
      (norm_nonneg v)
  have hu : ContDiff ℝ ∞ u := hfs.smul contDiff_const
  have hk1 : k * ‖v‖₊ < 1 := NNReal.coe_lt_coe.1 (by simpa using hkv)
  set Φ := LipschitzPerturbation.homeomorph u huL hk1
  have hΦ : ∀ x, Φ x = x + f x • v := fun x => rfl
  refine ⟨{ toEquiv := Φ.toEquiv
            contMDiff_toFun := (LipschitzPerturbation.contDiff_homeomorph huL hk1 hu).contMDiff
            contMDiff_invFun :=
              (LipschitzPerturbation.contDiff_homeomorph_symm huL hk1 (by simp) hu).contMDiff },
    ⟨fun p => ?_, C, hC, hCW, fun x hx => ?_⟩, fun x hx => ?_, fun x => ?_⟩
  · rw [det3_eq_det]
    exact LipschitzPerturbation.det_fderiv_homeomorph_pos huL hk1 (hu.differentiable (by simp)) p
  · show Φ x = x
    rw [hΦ, hf0 x hx, zero_smul, add_zero]
  · show Φ x = x + v
    rw [hΦ, hf1.self_of_nhdsSet x hx, one_smul]
  · show dist (Φ x) x ≤ ‖v‖
    rw [hΦ, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hf x).1]
    exact mul_le_of_le_one_left (norm_nonneg v) (hf x).2

/-- **A drawing is moved off curves.**  Let finitely many curves and disjoint embedded squares
meet the closed set `Γ` only in the interior of the compact subset `K` of the open set `W`, and let
the squares lie there.  When `Γ` is covered in `W` by countably many curves of class `C¹`, a
diffeomorphism with support in `W` carries all the curves and squares off `Γ`. -/
theorem exists_supported_avoid {n : ℕ} {γ : Fin n → ℝ → ℝ × ℝ × ℝ} (hγ : ∀ r, ContDiff ℝ ∞ (γ r))
    (hsq : ∀ b, ContDiff ℝ ∞ (sq b)) (himm : ∀ b, ∀ q ∈ unitSquare, Injective (fderiv ℝ (sq b) q))
    (hinj : ∀ b b', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare, sq b q = sq b' q' → b = b' ∧ q = q')
    {W K : Set (ℝ × ℝ × ℝ)} (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W)
    (hsqK : ∀ b, ∀ q ∈ unitSquare, sq b q ∈ interior K) {Γ : Set (ℝ × ℝ × ℝ)} (hΓ : IsClosed Γ)
    {ι : Type*} [Countable ι] {c : ι → ℝ → ℝ × ℝ × ℝ} {D : ι → Set ℝ} (hD : ∀ i, IsOpen (D i))
    (hc : ∀ i, ContDiffOn ℝ 1 (c i) (D i)) (hΓc : Γ ∩ W ⊆ ⋃ i, c i '' D i)
    (hbad : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, γ r s ∈ Γ → γ r s ∈ interior K) :
    ∃ g : SpaceDiffeo, IsSupportedIn g W ∧ (∀ r, ∀ s ∈ Icc (0 : ℝ) 1, g (γ r s) ∉ Γ) ∧
      ∀ b, ∀ q ∈ unitSquare, g (sq b q) ∉ Γ := by
  have hsqc : IsCompact unitSquare := isCompact_Icc.prod isCompact_Icc
  have hmid : mid ∈ unitSquare := by norm_num [mid, unitSquare]
  -- the part of the curves that stays where it is, but for the translation
  set A : Set (ℝ × ℝ × ℝ) := (⋃ r, γ r '' Icc 0 1) \ interior K
  have hA : IsCompact A :=
    (isCompact_iUnion fun r => isCompact_Icc.image (hγ r).continuous).diff isOpen_interior
  obtain ⟨δ, hδ, hδA⟩ := hA.exists_cthickening_subset_open hΓ.isOpen_compl fun x hx hxΓ => by
    obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hx.1
    exact hx.2 (hbad r s hs hxΓ)
  -- the squares shrunk by the factors `1 / (k + 1)`
  have hμ : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ∈ Ioc (0 : ℝ) 1 := fun k =>
    ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [k.cast_nonneg (α := ℝ)])⟩
  choose η hη hηsq using fun k => exists_shrink hsq himm hinj isOpen_interior hsqK (hμ k)
  obtain ⟨ε, hε, hshift⟩ := exists_shift hK hW hKW
  -- a short translation that carries all curves and centres off the set
  let σ : (ℕ × Fin n) ⊕ Fin m → ℝ → ℝ × ℝ × ℝ :=
    Sum.elim (fun p => η p.1 ∘ γ p.2) fun b _ => sq b mid
  have hσ : ∀ j, ContDiff ℝ 1 (σ j) := by
    rintro (p | b)
    · exact ((η p.1).contMDiff.contDiff.comp (hγ p.2)).of_le (by simp)
    · exact contDiff_const
  obtain ⟨v, hvball, hv⟩ := (Skein.dense_compl_iUnion_image_of_contDiffOn (P := ℝ × ℝ)
    (f := fun (i : ι × ((ℕ × Fin n) ⊕ Fin m)) q => c i.1 q.1 - σ i.2 q.2)
    (D := fun i => D i.1 ×ˢ univ) (fun i => (hD i.1).prod isOpen_univ)
    (fun i => ((hc i.1).comp contDiff_fst.contDiffOn fun q hq => hq.1).sub
      ((hσ i.2).comp contDiff_snd).contDiffOn) (by simp)).inter_open_nonempty _ Metric.isOpen_ball
    ⟨0, Metric.mem_ball_self (lt_min hε hδ)⟩
  rw [mem_ball_zero_iff, lt_min_iff] at hvball
  obtain ⟨g, hg, hgK, hgd⟩ := hshift v hvball.1
  have hoff : ∀ j u, σ j u ∈ K → σ j u + v ∉ Γ := fun j u hm hmΓ => by
    have hmW : σ j u + v ∈ W := hgK _ hm ▸ hg.apply_mem_iff.2 (hKW hm)
    obtain ⟨i, s, hs, he⟩ := mem_iUnion.1 (hΓc ⟨hmΓ, hmW⟩)
    refine hv (mem_iUnion.2 ⟨(i, j), (s, u), ⟨hs, mem_univ _⟩, ?_⟩)
    show c i s - σ j u = v
    rw [he, add_sub_cancel_left]
  -- a small factor
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ∀ b, ∀ q ∈ unitSquare,
      sq b (mid + (1 / ((k : ℝ) + 1)) • (q - mid)) + v ∉ Γ := by
    have hev : ∀ᶠ μ in 𝓝 (0 : ℝ), ∀ b, ∀ q ∈ unitSquare, sq b (mid + μ • (q - mid)) + v ∉ Γ :=
      Filter.eventually_all.2 fun b => hsqc.eventually_forall_of_forall_eventually fun q _ => by
        have hcont : Continuous fun x : ℝ × (ℝ × ℝ) => sq b (mid + x.1 • (x.2 - mid)) + v :=
          ((hsq b).continuous.comp (by fun_prop)).add continuous_const
        refine hcont.continuousAt.eventually_mem (hΓ.isOpen_compl.mem_nhds ?_)
        simpa [σ] using hoff (Sum.inr b) 0 (interior_subset (hsqK b mid hmid))
    exact (tendsto_one_div_add_atTop_nhds_zero_nat.eventually hev).exists
  have hmem : ∀ x ∈ interior K, η k x ∈ K := fun x hx =>
    interior_subset ((hη k).apply_mem_iff.2 hx)
  refine ⟨(η k).trans g, ((hη k).mono (interior_subset.trans hKW)).trans hg, fun r s hs => ?_,
    fun b q hq => ?_⟩
  · show g (η k (γ r s)) ∉ Γ
    by_cases h : γ r s ∈ interior K
    · rw [hgK _ (hmem _ h)]
      exact hoff (Sum.inl (k, r)) s (hmem _ h)
    · rw [(hη k).apply_eq h]
      exact hδA (Metric.mem_cthickening_of_dist_le _ (γ r s) δ A
        ⟨mem_iUnion.2 ⟨r, s, hs, rfl⟩, h⟩ ((hgd _).trans hvball.2.le))
  · show g (η k (sq b q)) ∉ Γ
    rw [hgK _ (hmem _ (hsqK b q hq)), hηsq k b q hq]
    exact hk b q hq

end FurtherTheorems.GeneralisedOrbifolds

end
