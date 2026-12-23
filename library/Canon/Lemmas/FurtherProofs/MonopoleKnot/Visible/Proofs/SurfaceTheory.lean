/-
Monopole homology measures surfaces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.SurfaceTheory
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Proofs.Regluing
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Visible.Basic

/-!
# Monopole homology measures surfaces

The first Chern classes of the structures with non-zero monopole homology obey the laws of a theory
that measures surfaces.  The bound is taken for a surface bundle, since the double of a bundle is a
product; and if it is taken on the double of the complement of a fibre then it is taken on the
manifold.  Both follow from excision.

## Main results

* `FurtherProofs.MonopoleKnot.Laws.isSurfaceTheory`
-/

open scoped Manifold ContDiff Polynomial DirectSum TensorProduct ComplexConjugate
open Set Complex MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot (IsAdditive IsBounded IsConnectedFibre IsSurfaceTheory)
open PropertyP (IsCircleMap IsCollar IsFold complexity exists_isCollar)

/-- A sum of groups does not vanish with complex coefficients if and only if one of them does
not. -/
theorem nontrivial_tensor_iff {ι : Type*} {A : ι → Type*} [∀ i, AddCommGroup (A i)] {V : Type*}
    [AddCommGroup V] [Module ℤ V] (e : (⨁ i, A i) ≃+ V) :
    Nontrivial (ℂ ⊗[ℤ] V) ↔ ∃ i, Nontrivial (ℂ ⊗[ℤ] A i) := by
  classical
  rw [((TensorProduct.congr (.refl ℤ ℂ) e.symm.toIntLinearEquiv).trans
    (TensorProduct.directSumRight ℤ ℤ ℂ A)).toEquiv.nontrivial_congr]
  refine ⟨fun h => ?_, fun ⟨i, h⟩ => (DirectSum.of_injective i).nontrivial⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : ⨁ i, ℂ ⊗[ℤ] A i)
  by_contra! h0
  exact hx (DFinsupp.ext fun i => Subsingleton.elim (h := h0 i) _ _)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {w : Set N} {K : (N → ℂ) → ℂ}
  {E : N → ℂ} {k : ℤ} {g : ℕ} {r : ℝ}

/-- The angle of a double, after a quarter turn. -/
theorem isCircleMap_neg_I_mul_angle (H : IsFold 3 E r) : IsCircleMap fun y => -I * H.angle y :=
  ⟨(contDiff_const.mul contDiff_id).contMDiff.comp H.contMDiff_angle, fun y => by
    rw [norm_mul, norm_neg, norm_I, one_mul, H.norm_angle]⟩

variable [ConnectedSpace N]

/-- The values of a first Chern class are additive. -/
theorem IsChernFunction.isAdditive (h : IsChernFunction N o w K) : IsAdditive K := by
  obtain ⟨_, _, s, A, -, -, hK⟩ := h
  refine ⟨fun hE hE' => ?_, fun hf => ?_⟩
  · obtain ⟨a, ha, hKa⟩ := hK _ hE
    obtain ⟨b, hb, hKb⟩ := hK _ hE'
    obtain ⟨c, hc, hKc⟩ := hK _ (hE.mul hE')
    rw [hKa, hKb, hKc, hasChernValue_unique hc (hasChernValue_mul ha hb), Int.cast_add]
  · obtain ⟨a, ha, hKa⟩ := hK _ (.exp hf)
    rw [hKa, hasChernValue_unique ha (hasChernValue_exp o s hf), Int.cast_zero]

/-- A structure with non-zero homology gives a function. -/
theorem exists_isChernFunction [T2Space N] [CompactSpace N] (w : Set N) (hE : IsCircleMap E)
    {V : ModuleCat.{0} ℤ} (hV : IsHomologySum o {s | HasChernValue o s E k} V)
    (h : Nontrivial (ℂ ⊗[ℤ] V)) :
    ∃ K, IsChernFunction N o w K ∧ K E = k := by
  obtain ⟨A, hA, ⟨e⟩⟩ := hV
  obtain ⟨⟨s, hs⟩, hsA⟩ := (nontrivial_tensor_iff e.toAddEquiv).1 h
  choose! c hc using fun θ (hθ : IsCircleMap θ) => exists_hasChernValue o s hθ
  exact ⟨fun θ => c θ, ⟨‹_›, ‹_›, s, A ⟨s, hs⟩, hA ⟨s, hs⟩, hsA, fun θ hθ => ⟨c θ, hc θ hθ, rfl⟩⟩,
    congrArg Int.cast (hasChernValue_unique (hc E hE) hs)⟩

variable (L : Laws)
include L

/-- The value on a surface is at most what its genus allows. -/
theorem Laws.exists_int_abs_le (h : IsChernFunction N o w K) (hE : IsCircleMap E)
    (hg : Surface.IsOfType {y | E y = 1} g 0 0) (hg1 : 1 ≤ g)
    (h0 : ∀ y, E y = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E y ≠ 0) :
    ∃ n : ℤ, K E = n ∧ |n| ≤ 2 * g - 2 := by
  obtain ⟨_, _, s, A, hA, hA0, hK⟩ := h
  obtain ⟨k, hs, hk⟩ := hK E hE
  refine ⟨k, hk, not_lt.1 fun h1 => ?_⟩
  have := L.subsingleton_of_lt_abs o hg hg1 h0 hs h1 hA
  exact not_subsingleton (ℂ ⊗[ℤ] A) inferInstance

variable [T2Space N] [CompactSpace N]

/-- The sum of the groups of some structures does not vanish if that of one of them does not. -/
theorem Laws.exists_nontrivial_of_mem (hk : k ≠ 0) {T : Set (Manifold.VectorFieldClass (𝓡 3) N)}
    (hT : ∀ t ∈ T, HasChernValue o t E k) {s : Manifold.VectorFieldClass (𝓡 3) N} (hs : s ∈ T)
    {A : ModuleCat.{0} ℤ[X]} (hA : IsCheckHomology o s A) (hA0 : Nontrivial (ℂ ⊗[ℤ] A)) :
    ∃ V : ModuleCat.{0} ℤ, IsHomologySum o T V ∧ Nontrivial (ℂ ⊗[ℤ] V) := by
  have h1 (t : T) : ∃ B : ModuleCat.{0} ℤ[X], IsCheckHomology o t.1 B ∧
      (t.1 = s → Nontrivial (ℂ ⊗[ℤ] B)) := by
    by_cases ht : t.1 = s
    · exact ⟨A, ht ▸ hA, fun _ => hA0⟩
    · obtain ⟨B, hB⟩ := L.exists_isCheckHomology o hk (hT t t.2)
      exact ⟨B, hB, fun h => absurd h ht⟩
  choose B hB hB' using h1
  exact ⟨.of ℤ (⨁ t, B t), ⟨B, hB, ⟨.refl ℤ _⟩⟩,
    (nontrivial_tensor_iff (.refl _)).2 ⟨⟨s, hs⟩, hB' _ rfl⟩⟩

/-- The sum of the groups of the structures with a given value does not vanish if it is the value of
a function. -/
theorem Laws.exists_nontrivial (h : IsChernFunction N o w K) (hE : IsCircleMap E) (hk : k ≠ 0)
    (hKE : K E = k) : ∃ V : ModuleCat.{0} ℤ,
      IsHomologySum o {s | HasChernValue o s E k} V ∧ Nontrivial (ℂ ⊗[ℤ] V) := by
  obtain ⟨_, _, s, A, hA, hA0, hK⟩ := h
  obtain ⟨k', hs, hk'⟩ := hK E hE
  obtain rfl : k = k' := by exact_mod_cast hKE.symm.trans hk'
  exact L.exists_nontrivial_of_mem hk (fun _ => id) hs hA hA0

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S] {J : S × ℝ → N} {ρ : ℝ}

/-- **From the double to the manifold.**  The angle of the double of the complement of a fibre is,
after a quarter turn, dual to a copy of the fibre, and if the bound is taken there then it is taken
on the manifold. -/
theorem Laws.exists_double (hE : IsConnectedFibre E) (hJ : IsCollar E J ρ)
    (o : Manifold.Orientation (𝓡 3) N) (H : IsFold 3 E r) [ConnectedSpace H.Double]
    (hr : Real.pi - ρ < r) (w : Set N) :
    ∃ (o' : Manifold.Orientation (𝓡 3) H.Double) (g : ℕ), Surface.IsOfType S g 0 0 ∧ 2 ≤ g ∧
      complexity E = 2 * g - 2 ∧ Surface.IsOfType {y | -I * H.angle y = 1} g 0 0 ∧
      (∀ y, -I * H.angle y = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun y => -I * H.angle y) y ≠ 0) ∧
      ∀ {U : ModuleCat.{0} ℤ}, IsHomologySum o'
          {s | HasChernValue o' s (fun y => -I * H.angle y) (2 * g - 2)} U →
        Nontrivial (ℂ ⊗[ℤ] U) → ∃ K, IsChernFunction N o w K ∧ K E = complexity E := by
  have hr0 := H.mem_Ioo
  obtain ⟨δ, h1, h2⟩ := exists_between (lt_min (show Real.pi - r < ρ by linarith)
    (show Real.pi - r < Real.pi by linarith [hr0.1]))
  obtain ⟨ρ', h3, h4⟩ := exists_between h2
  have hρ' : ρ' < Real.pi := h4.trans_le (min_le_right _ _)
  have hJ' : IsCollar E J ρ' := hJ.mono (by linarith [hr0.2]) (h4.le.trans (min_le_left _ _))
  obtain ⟨g, hg, hg2, hEg⟩ := hE.exists_genus hJ' hρ' o
  obtain ⟨o', l, ψ, v₁, v₂, Ψ, hl, hl0, hlδ, hΨ, hd, hψ, hψ', hψv, -⟩ :=
    InstantonKnot.exists_isCrossGluing_double hJ' hρ' o H h1 h3
  have hθ := isCircleMap_neg_I_mul_angle H
  have hv := hΨ.isLocalDiffeomorph_fst.contMDiff
  refine ⟨o', g, hg, hg2, hEg, ?_, fun y hy h0 => ?_, fun {U} hU hU0 => ?_⟩
  · have hi : Function.Injective fun s => v₁ (s, 0) := fun s s' h => by
      simpa using hΨ.isReglued.isOpenEmbedding_target.injective (a₁ := (.inl s, 0))
        (a₂ := (.inl s', 0)) h
    have h5 : Continuous fun s => v₁ (s, 0) := hv.continuous.comp (.prodMk_left 0)
    exact hg.of_homeomorph ((h5.isClosedEmbedding hi).isEmbedding.toHomeomorph.trans
      (.setCongr (Set.ext fun y => (hd.eq_one_iff y).symm)))
  · obtain ⟨s, rfl⟩ := (hd.eq_one_iff y).1 hy
    have h5 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t => v₁ (s, t) :=
      hv.comp (contMDiff_const.prodMk contMDiff_id)
    have h6 := (hθ.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.comp (0 : ℝ)
      (h5.mdifferentiableAt (by simp)).hasMFDerivAt
    rw [h0, ContinuousLinearMap.zero_comp] at h6
    have h7 : HasFDerivAt ((fun y => -I * H.angle y) ∘ fun t => v₁ (s, t)) (0 : ℝ →L[ℝ] ℂ) 0 :=
      h6.hasFDerivAt
    have h8 := ((hψ.differentiable (by simp) 0).hasDerivAt.ofReal_comp.mul_const I).cexp
    exact mul_ne_zero (exp_ne_zero _) (mul_ne_zero (ofReal_ne_zero.2 (hψ' 0).ne') I_ne_zero)
      ((h8.congr_of_eventuallyEq (.of_forall (hψv s))).unique h7.hasDerivAt)
  · have hk : (2 * g - 2 : ℤ) ≠ 0 := by omega
    have hE' := hE.toIsCircleMap
    have hl' (t) : |l t| < ρ' := (hlδ t).trans h3
    obtain ⟨V, hV⟩ := L.exists_isHomologySum o hk
      (A := {s | HasChernValue o s E (2 * g - 2)}) fun _ => id
    obtain ⟨W, hW⟩ := L.exists_isHomologySum (-o) hk
      (A := {s | HasChernValue (-o) s (fun y => conj (E y)) (2 * g - 2)}) fun _ => id
    rw [hEg]
    exact exists_isChernFunction w hE' hV <| (L.excision_top hg hg2 hΨ hE'
      (InstantonKnot.isDual_of_isCollar hJ' hE' hρ' hl hl0 hl') hE'.star
      (InstantonKnot.isDual_of_isCollar (hJ'.reverse hρ'.le) hE'.star hρ' hl hl0 hl') hθ hd hV hW
      hU).2.2 hU0

/-- **The bound on connected fibres.** -/
theorem IsChernFunction.isBounded (h : IsChernFunction N o w K) (hE : IsConnectedFibre E) :
    IsBounded K E := by
  obtain ⟨S, _, _, _, _, _, _, J, ρ, hJ, hρ⟩ :=
    exists_isCollar hE.contMDiff hE.norm_eq_one hE.mfderiv_ne_zero hE.isConnected
  obtain ⟨g, hg, hg2, hEg⟩ := hE.exists_genus hJ hρ o
  obtain ⟨n, hn, hle⟩ := L.exists_int_abs_le h hE.toIsCircleMap
    (hg.of_homeomorph hJ.nonempty_homeomorph.some) (by omega) hE.mfderiv_ne_zero
  exact ⟨n, hn, hEg ▸ (le_abs_self n).trans hle⟩

/-- **The bound is taken for surface bundles.** -/
theorem Laws.exists_isChernFunction_of_mfderiv_ne_zero (o : Manifold.Orientation (𝓡 3) N)
    (w : Set N) (hE : IsConnectedFibre E) (h0 : ∀ x, mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E x ≠ 0) :
    ∃ K, IsChernFunction N o w K ∧ K E = complexity E := by
  obtain ⟨S, _, _, _, _, _, _, J, ρ, hJ, hρ⟩ :=
    exists_isCollar hE.contMDiff hE.norm_eq_one hE.mfderiv_ne_zero hE.isConnected
  let r := Real.pi - ρ / 2
  have H : IsFold 3 E r := ⟨hE.contMDiff, hE.norm_eq_one, ⟨by simp only [r]; linarith [Real.pi_pos],
    by simp only [r]; linarith [hJ.pos]⟩, fun x _ => h0 x⟩
  obtain ⟨f, hf, hf1, hf2, hf3⟩ := InstantonKnot.isProduct_double hJ H h0
  have : ConnectedSpace H.Double :=
    (surjOn_univ.1 (hf2.surjOn.mono (subset_univ _) subset_rfl)).connectedSpace
      hf.contMDiff.continuous
  obtain ⟨o', g, hg, hg2, hEg, -, -, h1⟩ := L.exists_double hE hJ o H
    (by simp only [r]; linarith [hJ.pos]) w
  obtain ⟨U, hU⟩ := L.exists_isHomologySum o' (k := 2 * g - 2) (by omega)
    (A := {s | HasChernValue o' s (fun y => -I * H.angle y) (2 * g - 2)}) fun _ => id
  obtain ⟨e⟩ := L.nonempty_equiv_int_of_product o' hg hg2 (isCircleMap_neg_I_mul_angle H) hf hf1 hf2
    hf3 (V := U) (by rwa [structuresWith, inter_self])
  exact h1 hU ((TensorProduct.congr (.refl ℤ ℂ) e).trans (TensorProduct.rid ℤ ℂ)).toEquiv.nontrivial

/-- **Monopole homology measures surfaces.** -/
theorem Laws.isSurfaceTheory : IsSurfaceTheory IsChernFunction fun _ _ _ _ _ => True where
  isAdditive h := h.isAdditive
  odd_of_mul _ _ _ _ := trivial
  isBounded h hE _ := h.isBounded L hE
  of_mfderiv_ne_zero o w _ hE _ h0 := L.exists_isChernFunction_of_mfderiv_ne_zero o w hE h0
  of_double := by
    intro N _ _ _ _ _ _ o w E hE _ S _ _ _ _ _ _ J ρ hJ r H hr _ γ b _ _ _ G k _ _
    obtain ⟨o', g, -, hg2, hEg, h1, h2, h3⟩ := L.exists_double hE hJ o H hr w
    refine ⟨o', ∅, trivial, fun K hK => ?_⟩
    have hθ := isCircleMap_neg_I_mul_angle H
    obtain ⟨n, hn, hle⟩ := L.exists_int_abs_le hK hθ h1 (by omega) h2
    refine ⟨n, ?_, hEg ▸ (le_abs_self n).trans hle, fun hnE => ?_⟩
    · rw [← hn, hK.isAdditive.apply_neg_I_mul ⟨H.contMDiff_angle, H.norm_angle⟩]
    · obtain ⟨U, hU, hU0⟩ := L.exists_nontrivial hK hθ (k := 2 * g - 2) (by omega)
        (by rw [hn, hnE, hEg])
      exact h3 hU hU0

end FurtherProofs.MonopoleKnot
