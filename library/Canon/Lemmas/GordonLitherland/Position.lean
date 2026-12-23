/-
Two surfaces of a link in position to be compared.
-/
import Canon.Lemmas.GordonLitherland.EdgeTube
import Canon.Lemmas.GordonLitherland.LevelSurface
import Canon.Lemmas.GordonLitherland.SurfaceTurn
import Canon.Lemmas.Knot.ArfLink
import Canon.Lemmas.Knot.GordonLitherland.InwardPush
import Canon.Lemmas.Knot.GordonLitherland.PushIn
import Canon.Lemmas.Knot.SeifertJump

/-!
# A spanning surface of slope zero against a Seifert surface

A spanning surface whose double push-off does not link the link and any Seifert surface, turned
at the link by an isotopy, cross one level surface as in `IsCrossedPair`.  On an oriented surface
the two-sided push-off makes of a Seifert matrix `V` the matrix `V + Vᵀ`.

## Main results

* `Knot.GordonLitherland.exists_crossedPairs_orientedSurface`: the position.
* `Knot.GordonLitherland.exists_crossedPairs_seifertSurface`: the same for some Seifert surface.
* `Knot.GordonLitherland.isTransferMatrix_add_transpose`: the transfer matrix of an oriented
  surface.
-/

open scoped Manifold ContDiff Topology InnerProductSpace
open Set Filter

namespace Knot.GordonLitherland

variable {n : ℕ} {L : Link (𝓡 3) E3 n} {F G : Set E3} {ν : E3 → E3}

/-- The linking number with a closed curve run twice is twice the linking number. -/
theorem curveLinkingNumber_comp_two_mul {a c : ℝ → E3} (ha : ContDiff ℝ ∞ a)
    (hc : ContDiff ℝ ∞ c) (hpa : Function.Periodic a (2 * Real.pi))
    (hpc : Function.Periodic c (2 * Real.pi)) (hne : ∀ s t, a s ≠ c t) :
    curveLinkingNumber a (fun t => c (2 * t)) = 2 * curveLinkingNumber a c := by
  obtain ⟨k, hk⟩ := exists_int_linkingIntegral (ha.of_le (by simp)) (hc.of_le (by simp)) hpa hpc
    hne
  rw [Link.curveLinkingNumber_eq_of_linkingIntegral_eq hk,
    Link.curveLinkingNumber_eq_of_linkingIntegral_eq (m := 2 * k) ?_]
  have h := linkingIntegral_comp_int_mul_right (ha.of_le (by simp)) (hc.of_le (by simp)) hpc hne 2
  push_cast at h ⊢
  rw [h, hk]
  ring

/-- On an oriented surface the matrix of the two-sided push-offs of loops is the sum of the
matrix of their push-offs to the positive side and its transpose. -/
theorem isTransferMatrix_add_transpose (hG : IsSeifertMatrix.IsOrientedSurface L G ν) {r : ℕ}
    {a : Fin r → ℝ → E3} (ha : ∀ i, IsLoopIn G (a i)) {V : Matrix (Fin r) (Fin r) ℤ}
    (hV : IsSeifertMatrix.OfCurves ν a V) : IsTransferMatrix G a (V + V.transpose) := by
  obtain ⟨-, hint, hedge, hν, hν1, ho⟩ := id hG
  intro i j
  refine ⟨fun t => ν (a j t), ⟨hν.comp (ha j).contDiff, fun t => ⟨hν1 _ ((ha j).mem t),
    fun w hw => hG.inner_eq_zero ((ha j).mem t) hw⟩⟩, ?_⟩
  obtain ⟨ε₀, hε₀, hcol, hoff⟩ := exists_pos_forall_ne_add_smul hG.isCompact hint hedge
    hν.continuous.continuousOn hν1 fun γ w hγ hw => (ho γ w hγ hw).1
  filter_upwards [hV, Ioo_mem_nhdsGT hε₀] with ε hVε hε
  have hsm : ∀ c : ℝ, ContDiff ℝ ∞ (IsSeifertMatrix.pushOff ν c (a j)) := fun c =>
    (ha j).contDiff.add ((hν.comp (ha j).contDiff).const_smul c)
  have hper : ∀ c : ℝ, Function.Periodic (IsSeifertMatrix.pushOff ν c (a j)) (2 * Real.pi) :=
    fun c t => by simp only [IsSeifertMatrix.pushOff, (ha j).periodic t]
  have hne : ∀ c : ℝ, c ≠ 0 → |c| < ε₀ → ∀ s t, a i s ≠ IsSeifertMatrix.pushOff ν c (a j) t :=
    fun c h0 hc s t => hoff c h0 hc _ ((ha i).mem s) _ ((ha j).mem t)
  have hεabs : |ε| < ε₀ := by rw [abs_of_pos hε.1]; exact hε.2
  have h1 := curveLinkingNumber_comp_two_mul (ha i).contDiff (hsm ε) (ha i).periodic (hper ε)
    (hne ε hε.1.ne' hεabs)
  have h2 := curveLinkingNumber_comp_two_mul (ha i).contDiff (hsm (-ε)) (ha i).periodic
    (hper (-ε)) (hne (-ε) (neg_ne_zero.2 hε.1.ne') (by rwa [abs_neg]))
  have hswap : curveLinkingNumber (a i) (IsSeifertMatrix.pushOff ν (-ε) (a j)) = V j i := by
    rw [hVε j i, curveLinkingNumber, curveLinkingNumber,
      ← linkingIntegral_pushOff_eq_pushOff_neg hν (hcol ε hε.1 hε.2)
        (hoff (-ε) (neg_ne_zero.2 hε.1.ne') (by rwa [abs_neg])) (ha i).contDiff (ha j).contDiff
        (ha i).periodic (ha j).periodic (ha i).mem (ha j).mem]
  rw [hswap] at h2
  rw [← hVε i j] at h1
  simp only [IsSeifertMatrix.pushOff, neg_smul, ← sub_eq_add_neg] at h1 h2
  rw [h1, h2, Matrix.add_apply, Matrix.transpose_apply]
  ring

/-- **The position.**  If the transfer numbers of every component of the edge of a spanning
surface with the whole link sum to zero, then for every oriented surface of the link some surface
crosses both the spanning surface and an oriented surface with the same Seifert forms in
circles. -/
theorem exists_crossedPairs_orientedSurface (hF : L.IsSpanningSurface F)
    {m : Fin n → Fin n → ℤ} (hm : ∀ i j, IsTransferLinkingNumber F (L i) (L j) (m i j))
    (hm0 : ∀ j, ∑ i, m i j = 0) (hG : IsSeifertMatrix.IsOrientedSurface L G ν) :
    ∃ (S G' : Set E3) (ν' : E3 → E3), (∃ k c, IsCrossedPair (m := k) L c F S) ∧
      (∃ k c, IsCrossedPair (m := k) L c G' S) ∧ IsSeifertMatrix.IsOrientedSurface L G' ν' ∧
      ∀ (r : ℕ) (V : Matrix (Fin r) (Fin r) ℤ), IsSeifertMatrix.OnSurface G ν V →
        IsSeifertMatrix.OnSurface G' ν' V := by
  obtain ⟨v, hv, hvin⟩ := hF.exists_inwardField
  have hslope : ∀ j, ∀ᶠ e in 𝓝[>] (0 : ℝ),
      ∑ i, curveLinkingNumber (L i) (fun t => L j t + e • v j t) = 0 := fun j => by
    filter_upwards [eventually_all.2 fun i =>
      hF.eventually_transferLinkingNumber_eq (hm i j) hv hvin] with e he
    have h := hm0 j
    simp only [he, ← Finset.mul_sum] at h
    simpa using h
  obtain ⟨T, hT, hTv⟩ :=
    exists_edgeTube_linkingIntegral_eq_zero hv (fun j t => (hvin j t).2) hslope
  obtain ⟨G', ν', hG', hV, hdir⟩ := exists_turnedSurface T hT hG
  obtain ⟨S, hS⟩ := exists_crossedPairs (κ := Bool) T hT (fun b => cond b F G')
    (fun b => by cases b; exacts [hG'.isCompact, hF.1])
    (fun b => by cases b; exacts [hG'.2.1, hF.2.2.1])
    (fun b => by cases b; exacts [hG'.2.2.1, hF.2.2.2])
    (fun b j t => by
      cases b
      · exact hdir j t
      · obtain ⟨c, hc, hcv⟩ := hTv j
        exact ⟨v j t, (hvin j t).1, c, hc.ne', hcv t⟩)
  exact ⟨S, G', ν', hS true, hS false, hG', hV⟩

/-- A spanning surface of slope zero and some Seifert surface, with one of its Seifert matrices,
are crossed in circles by one surface. -/
theorem exists_crossedPairs_seifertSurface (hn : 0 < n) (hF : L.IsSpanningSurface F)
    {m : Fin n → Fin n → ℤ} (hm : ∀ i j, IsTransferLinkingNumber F (L i) (L j) (m i j))
    (hm0 : ∀ j, ∑ i, m i j = 0) :
    ∃ (S G : Set E3) (ν : E3 → E3) (r : ℕ) (V : Matrix (Fin r) (Fin r) ℤ),
      (∃ k c, IsCrossedPair (m := k) L c F S) ∧ (∃ k c, IsCrossedPair (m := k) L c G S) ∧
      IsSeifertMatrix.IsOrientedSurface L G ν ∧ IsSeifertMatrix.OnSurface G ν V := by
  obtain ⟨r, V, G₀, ν₀, hG₀, hV₀⟩ := IsSeifertMatrix.exists_of_link hn L
  obtain ⟨S, G, ν, h1, h2, h3, h4⟩ := exists_crossedPairs_orientedSurface hF hm hm0 hG₀
  exact ⟨S, G, ν, r, V, h1, h2, h3, h4 r V hV₀⟩

end Knot.GordonLitherland
