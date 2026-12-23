/-
The resolution of a singular link of closed curves is determined by the signs.
-/
import Canon.Published2.FiniteType.Resolution
import Canon.Lemmas.Clasper.SingularLink
import Canon.Lemmas.Links2.FiniteType.ResolvingPath

/-!
# Resolutions are unique

Two families that open the double points of a singular link of closed curves in a real vector space
with the same signs end at equivalent links: close to the singular link the straight line between
the two families consists of links.
-/

namespace Published2.FiniteType

open scoped Manifold ContDiff
open Clasper Set

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {c : ℕ}
  {P : Fin 0 × Bool → V}

/-- The first and the last link of a smooth path of links of closed curves are equivalent. -/
theorem equivalent_of_path {F : ℝ → Fin c → ℝ → V}
    (hF : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 j p.2)
    (hper : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, Function.Periodic (F u i) (2 * Real.pi))
    (hderiv : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, deriv (F u i) t ≠ 0)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t, F u i s = F u j t →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    {L L' : Link 𝓘(ℝ, V) V P c} (hL : ∀ j t, L.toFun j t = F 0 j t)
    (hL' : ∀ j t, L'.toFun j t = F 1 j t) : L.Equivalent L' := by
  obtain ⟨ψ, hψ, hψ0, hψ1, -⟩ := Knot.exists_diffeomorph_family_of_curveFamily_Icc hF hper hderiv hinj
  refine ⟨ψ, Knot.Link.contMDiff_prod_self_iff_contDiff.2 hψ, hψ0, fun t e => e.1.elim0,
    fun i => i.elim0, fun j => ⟨Diffeomorph.refl _ _ _, fun s => rfl, fun s => ?_⟩⟩
  rw [hL', hL]
  exact (hψ1 j s).symm

variable {o : Manifold.Orientation 𝓘(ℝ, V) V} {γ : SingularLink 𝓘(ℝ, V) V P c}
  {ε : γ.doublePoints → ℤˣ} {F F' : ℝ → CurveParam 0 c → V}

omit [FiniteDimensional ℝ V] in
/-- The closed curves of a resolving family in a vector space are smooth in the sense of
calculus. -/
theorem IsResolvingFamily.contDiff (hF : IsResolvingFamily o γ ε F) (j : Fin c) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 (Sum.inr (j, p.2)) := by
  have h := hF.circle_contMDiff j
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact contMDiff_iff_contDiff.1 h

/-- The members of a resolving family at two times are equivalent if all members between them are
links. -/
theorem IsResolvingFamily.equivalent (hF : IsResolvingFamily o γ ε F) {s s' : ℝ}
    (hss : ∀ u ∈ Icc (0 : ℝ) 1, ∃ L : Link 𝓘(ℝ, V) V P c, L.curves = F ((1 - u) * s + u * s'))
    {L L' : Link 𝓘(ℝ, V) V P c} (hL : L.curves = F s) (hL' : L'.curves = F s') :
    L.Equivalent L' := by
  refine equivalent_of_path (F := fun u j t => F ((1 - u) * s + u * s') (Sum.inr (j, t)))
    (fun j => ?_) (fun u hu i => ?_) (fun u hu i t => ?_) (fun u hu i j t t' h => ?_) (fun j t => ?_)
    fun j t => ?_
  · exact (hF.contDiff j).comp (((((contDiff_const.sub contDiff_fst).mul contDiff_const)).add
      (contDiff_fst.mul contDiff_const)).prodMk contDiff_snd)
  · obtain ⟨L, hL⟩ := hss u hu
    rw [← hL]
    exact L.toLink.periodic i
  · obtain ⟨L, hL⟩ := hss u hu
    rw [← hL]
    exact L.toLink.deriv_ne_zero i t
  · obtain ⟨L, hL⟩ := hss u hu
    rw [← hL] at h
    exact L.toLink.injective h
  · simp only [sub_zero, one_mul, zero_mul, add_zero, ← hL]
    rfl
  · simp only [sub_self, one_mul, zero_mul, zero_add, ← hL']
    rfl

/-- Two families that resolve a singular link with the same signs have equivalent members at small
positive times. -/
theorem IsResolvingFamily.exists_equivalent (hF : IsResolvingFamily o γ ε F)
    (hF' : IsResolvingFamily o γ ε F') (hγ : γ.doublePoints.Nonempty) :
    ∃ δ > 0, ∀ L L' : Link 𝓘(ℝ, V) V P c, L.curves = F δ → L'.curves = F' δ → L.Equivalent L' := by
  obtain ⟨K, hK⟩ := γ.exists_knot
  have hK' : ∀ j, (fun t => γ.curves (Sum.inr (j, t))) = K j := fun j => funext fun t => (hK j t).symm
  let Y : ℝ → ℝ → Fin c → ℝ → V := fun τ s i t =>
    (1 - τ) • F s (Sum.inr (i, t)) + τ • F' s (Sum.inr (i, t))
  have hY0 : ∀ τ i, Y τ 0 i = K i := by
    intro τ i
    funext t
    show (1 - τ) • F 0 _ + τ • F' 0 _ = _
    rw [hF.apply_zero, hF'.apply_zero, ← add_smul, sub_add_cancel, one_smul, hK]
  have hYd : ∀ τ i t, deriv (fun s => Y τ s i t) 0 =
      (1 - τ) • Knot.velocity 𝓘(ℝ, V) (fun s => F s (Sum.inr (i, t))) 0 +
        τ • Knot.velocity 𝓘(ℝ, V) (fun s => F' s (Sum.inr (i, t))) 0 := by
    intro τ i t
    have hd : ∀ {G : ℝ → CurveParam 0 c → V}, IsResolvingFamily o γ ε G →
        HasDerivAt (fun s => G s (Sum.inr (i, t)))
          (Knot.velocity 𝓘(ℝ, V) (fun s => G s (Sum.inr (i, t))) 0) 0 := by
      intro G hG
      rw [Knot.velocity_eq_deriv]
      exact (((hG.contDiff i).comp (contDiff_id.prodMk contDiff_const)).differentiable
        (by simp) 0).hasDerivAt
    exact (((hd hF).const_smul _).add ((hd hF').const_smul _)).deriv
  have hY : ∀ i, ContDiff ℝ ∞ fun w : ℝ × ℝ × ℝ => Y w.1 w.2.1 i w.2.2 := fun i =>
    ((contDiff_const.sub contDiff_fst).smul ((hF.contDiff i).comp contDiff_snd)).add
      (contDiff_fst.smul ((hF'.contDiff i).comp contDiff_snd))
  have hper : ∀ τ s i t, Y τ s i (t + 2 * Real.pi) = Y τ s i t := by
    intro τ s i t
    show (1 - τ) • F s _ + τ • F' s _ = (1 - τ) • F s _ + τ • F' s _
    rw [hF.apply_eq_of_sameParam s _ _ (sameParam_add_two_pi i t),
      hF'.apply_eq_of_sameParam s _ _ (sameParam_add_two_pi i t)]
  have hind : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ j, LinearIndependent ℝ
      ![deriv (Y τ 0 (K.branch j true).1) (K.branch j true).2,
        deriv (Y τ 0 (K.branch j false).1) (K.branch j false).2,
        deriv (fun s => Y τ s (K.branch j true).1 (K.branch j true).2) 0 -
          deriv (fun s => Y τ s (K.branch j false).1 (K.branch j false).2) 0] := by
    intro τ hτ j
    have hv : ∀ b, velocity 𝓘(ℝ, V) γ.curves (Sum.inr (K.branch j b)) =
        deriv (K (K.branch j b).1) (K.branch j b).2 := fun b => by
      rw [← hK']
      exact velocity_inr_eq_deriv _ _ _
    have hne : ¬ SameParam (Sum.inr (K.branch j true) : CurveParam 0 c)
        (Sum.inr (K.branch j false)) := fun h => K.not_sameParam_branch j (sameParam_inr_inr.1 h)
    have heq : γ.curves (Sum.inr (K.branch j false)) = γ.curves (Sum.inr (K.branch j true)) := by
      rw [← hK, ← hK]
      exact (K.apply_branch j).symm
    have hp : γ.curves (Sum.inr (K.branch j true)) ∈ γ.doublePoints :=
      (γ.mem_doublePoints _).2 ⟨_, _, hne, rfl, heq⟩
    have h := hF.isPositiveFrame ⟨_, hp⟩ _ _ hne rfl heq
    have h' := hF'.isPositiveFrame ⟨_, hp⟩ _ _ hne rfl heq
    rw [hY0, hY0, hYd, hYd, ← hv, ← hv, add_sub_add_comm, ← smul_sub, ← smul_sub]
    have h1 : (0 : ℝ) < 1 - τ + τ := by simp
    rcases Int.units_eq_one_or (ε ⟨_, hp⟩) with h0 | h0 <;> rw [h0] at h h'
    · rw [one_smul] at h h'
      exact h.linearIndependent_combo h' (sub_nonneg.2 hτ.2) hτ.1 h1
    · have g := h.neg (o' := -o) rfl
      have g' := h'.neg (o' := -o) rfl
      rw [Units.neg_smul, one_smul, neg_neg] at g g'
      exact g.linearIndependent_combo g' (sub_nonneg.2 hτ.2) hτ.1 h1
  obtain ⟨δ, hδ, H⟩ := exists_pos_forall_embedded hγ.card_pos hY hper K.branch_injective
    (fun τ _ i t => by
      rw [hY0]
      exact K.deriv_ne_zero i t)
    (fun τ _ p q h => by
      rw [hY0, hY0] at h
      exact (K.eq_iff p q).1 h)
    (fun τ j => by
      rw [hY0, hY0]
      exact K.apply_branch j) hind
  refine ⟨δ, hδ, fun L L' hL hL' => equivalent_of_path (F := fun τ => Y τ δ)
    (fun j => (hY j).comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)))
    (fun τ _ => hper τ δ) (fun τ hτ => (H δ hδ le_rfl τ hτ).1)
    (fun τ hτ i j s t => (H δ hδ le_rfl τ hτ).2 (i, s) (j, t)) (fun j t => ?_) fun j t => ?_⟩
  · show L.curves (Sum.inr (j, t)) = (1 - (0 : ℝ)) • F δ _ + (0 : ℝ) • F' δ _
    rw [hL, sub_zero, one_smul, zero_smul, add_zero]
  · show L'.curves (Sum.inr (j, t)) = (1 - (1 : ℝ)) • F δ _ + (1 : ℝ) • F' δ _
    rw [hL', sub_self, one_smul, zero_smul, zero_add]

/-- **The resolution is determined by the signs.**  Two resolutions of a singular link of closed
curves in a real vector space, with the same sign at every double point, are equivalent links. -/
theorem IsResolution.equivalent {L L' : Link 𝓘(ℝ, V) V P c} (h : IsResolution o γ ε L)
    (h' : IsResolution o γ ε L') : L.Equivalent L' := by
  obtain ⟨F, L₁, hF, h1, h2⟩ := h
  obtain ⟨F', L₁', hF', h1', h2'⟩ := h'
  refine (h2.symm.trans ?_).trans h2'
  rcases γ.doublePoints.eq_empty_or_nonempty with h0 | h0
  · obtain ⟨L₀, hL₀⟩ := γ.exists_link_iff.2 h0
    have key : ∀ {G : ℝ → CurveParam 0 c → V} {N : Link 𝓘(ℝ, V) V P c},
        IsResolvingFamily o γ ε G → N.curves = G 1 → L₀.Equivalent N := fun {G N} hG hN =>
      hG.equivalent (s := 0) (s' := 1) (fun u hu => by
        rcases hu.1.eq_or_lt with rfl | hu0
        · exact ⟨L₀, by simpa [hG.apply_zero] using hL₀⟩
        · exact hG.exists_link _ (by linarith)) (hL₀.trans hG.apply_zero.symm) hN
    exact (key hF h1).symm.trans (key hF' h1')
  · obtain ⟨δ, hδ, H⟩ := hF.exists_equivalent hF' h0
    obtain ⟨L₂, hL₂⟩ := hF.exists_link δ hδ
    obtain ⟨L₂', hL₂'⟩ := hF'.exists_link δ hδ
    have key : ∀ {G : ℝ → CurveParam 0 c → V}, IsResolvingFamily o γ ε G →
        ∀ u ∈ Icc (0 : ℝ) 1, ∃ L : Link 𝓘(ℝ, V) V P c, L.curves = G ((1 - u) * 1 + u * δ) :=
      fun hG u hu => hG.exists_link _ (by nlinarith [hu.1, hu.2, mul_nonneg hu.1 hδ.le])
    exact ((hF.equivalent (key hF) h1 hL₂).trans (H _ _ hL₂ hL₂')).trans
      (hF'.equivalent (key hF') h1' hL₂').symm

end Published2.FiniteType
