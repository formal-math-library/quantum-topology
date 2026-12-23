/-
The grading of framed skeins by the total degree over a circle.
-/
import Canon.Lemmas.Homfly.FramedSkein.LoopDegreeSum
import Canon.Lemmas.Skein.Fibred.SkeinPosition
import Canon.Lemmas.Skein.SqrtSign
import Mathlib.Algebra.DirectSum.Module

/-!
# The grading by the total degree

For a map of a three-manifold to the circle the three relations of the framed skein involve only
links of one total degree: the oriented smoothing of a crossing keeps the sum of the degrees of the
components.  So the skein is the direct sum of the spans of the links of each total degree, for
every value of the parameters.

## Main definitions and results

* `Homfly.IsFramedSkeinTriple.sum_degree_eq`: smoothing keeps the total degree.
* `Homfly.FramedSkein.degreePiece`: the span of the links of one total degree.
* `Homfly.FramedSkein.isInternal_degreePiece`: the skein is the direct sum of these pieces.
-/

noncomputable section

namespace Homfly

open scoped Manifold ContDiff
open Set Function Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {p : M → Circle}

/-- The oriented smoothing of a crossing keeps the total degree. -/
theorem IsFramedSkeinTriple.sum_degree_eq [T2Space M] (hp : Continuous p) {n m : ℕ}
    {bp bm : Fin n → ℝ × ℝ → M} {bz : Fin m → ℝ × ℝ → M} (h : IsFramedSkeinTriple o bp bm bz)
    {d : Fin n → ℤ} {e : Fin m → ℤ} (hd : ∀ i, HasDegree (fun s => p (bp i (s, 0))) (d i))
    (he : ∀ j, HasDegree (fun s => p (bz j (s, 0))) (e j)) : ∑ i, d i = ∑ j, e j := by
  obtain ⟨φ, hφ, hbp, -, hbz, ⟨i₁, t₁, c₁, e₁, hc₁, he₁, h₁⟩, ⟨i₂, t₂, c₂, e₂, hc₂, he₂, h₂⟩,
    hP, -, -, -, hpz, hzp⟩ := h
  obtain ⟨θ, hθ, hθp⟩ := exists_lift_circle (hp.comp hφ.1.continuous)
  set ψ := Function.invFunOn φ standardBall with hψ
  have hψl : ∀ q ∈ standardBall, ψ (φ q) = q := hφ.2.2.leftInvOn_invFunOn
  have hψc : ContinuousOn ψ (φ '' standardBall) := by
    refine continuousOn_iff_isClosed.2 fun t ht =>
      ⟨φ '' (standardBall ∩ t),
        ((isCompact_standardBall.inter_right ht).image hφ.1.continuous).isClosed, ?_⟩
    ext x
    constructor
    · rintro ⟨hx, q, hq, rfl⟩
      exact ⟨⟨q, ⟨hq, by rwa [mem_preimage, hψl q hq] at hx⟩, rfl⟩, q, hq, rfl⟩
    · rintro ⟨⟨q, ⟨hq, hqt⟩, rfl⟩, hx⟩
      exact ⟨by rwa [mem_preimage, hψl q hq], hx⟩
  refine sum_degree_eq_of_runsAlong hbp hbz (isCompact_standardBall.image hφ.1.continuous)
    (hθ.comp_continuousOn hψc) ?_ hpz hzp ![i₁, i₂] ![t₁ + c₁ * (-3), t₂ + c₂ * (-3)]
    ![t₁ + c₁ * 3, t₂ + c₂ * 3] (fun i s => ?_) hd he
  · rintro _ ⟨q, hq, rfl⟩
    simp [hψl q hq, hθp q]
  have hs : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  constructor
  · rintro ⟨x, hx, hxe⟩
    rcases Fibred.exists_strand_of_core_eq hbp hφ.2.2 he₁ he₂
      (fun x hx s hs => (h₁ x hx s hs).1) (fun y hy s hs => (h₂ y hy s hs).1) hP hx hxe.symm with
      ⟨u, hu, -, rfl, k, hk⟩ | ⟨u, hu, -, rfl, k, hk⟩
    · refine ⟨0, rfl, -k, ?_, ?_⟩ <;> simp <;> nlinarith [hu.1, hu.2]
    · refine ⟨1, rfl, -k, ?_, ?_⟩ <;> simp <;> nlinarith [hu.1, hu.2]
  · have hmem : ∀ (i : Fin n) (t c ε : ℝ) (S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)), 0 < c →
        (∀ x ∈ Icc (-3 : ℝ) 3, S (x, 0) ∈ standardBall) →
        (∀ x ∈ Icc (-3 : ℝ) 3, bp i (t + c * x, ε * 0) = φ (S (x, 0))) →
        ∀ r : ℤ, t + c * (-3) + r ≤ s → s ≤ t + c * 3 + r → bp i (s, 0) ∈ φ '' standardBall := by
      intro i t c ε S hc hS hb r h3 h4
      have hx : (s - r - t) / c ∈ Icc (-3 : ℝ) 3 :=
        ⟨by rw [le_div_iff₀ hc]; linarith, by rw [div_le_iff₀ hc]; linarith⟩
      refine ⟨_, hS _ hx, ?_⟩
      rw [← hb _ hx, mul_zero, mul_div_cancel₀ _ hc.ne', add_sub_cancel, sub_eq_add_neg,
        ← Int.cast_neg, apply_add_int_of_periodic (hbp.2.1 i)]
    rintro ⟨k, rfl, r, h3, h4⟩
    fin_cases k
    · exact hmem _ _ _ e₁ overStrip hc₁
        (fun x hx => overStrip_mem_standardBall ⟨hx, by norm_num, zero_le_one⟩)
        (fun x hx => (h₁ x hx 0 hs).1) r h3 h4
    · exact hmem _ _ _ e₂ underStrip hc₂
        (fun x hx => underStrip_mem_standardBall ⟨hx, by norm_num, zero_le_one⟩)
        (fun x hx => (h₂ x hx 0 hs).1) r h3 h4

variable {R : Type*} [CommRing R] (o) (a z δ : R) (p)

/-- The combinations of links of total degree `k` over the circle. -/
def FramedSkein.degreePiece (k : ℤ) : Submodule R (FramedSkein o a z δ) :=
  Submodule.span R {x | ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (hb : IsBandFamily I b) (d : Fin n → ℤ),
    (∀ i, HasDegree (fun s => p (b i (s, 0))) (d i)) ∧ ∑ i, d i = k ∧
      x = FramedSkein.mk o a z δ b hb}

variable {o a z δ p}

/-- The degree of a link extends to a linear map which sorts the links by it. -/
theorem FramedSkein.exists_degree_decomposition [T2Space M] (hp : Continuous p) :
    ∃ D : FramedSkein o a z δ →ₗ[R] ℤ →₀ FramedSkein o a z δ,
      ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (hb : IsBandFamily I b) (d : Fin n → ℤ),
        (∀ i, HasDegree (fun s => p (b i (s, 0))) (d i)) →
          D (FramedSkein.mk o a z δ b hb) =
            Finsupp.single (∑ i, d i) (FramedSkein.mk o a z δ b hb) := by
  choose deg hdeg using fun (L : OrientedFramedLink I M) => exists_hasDegree_band hp L.2.2
  let f : OrientedLinkClass I M → ℤ →₀ FramedSkein o a z δ :=
    Quotient.lift (fun L => Finsupp.single (∑ i, deg L i) (FramedSkein.mk o a z δ L.2.1 L.2.2))
      fun L L' h => by
    refine congrArg₂ Finsupp.single ?_ (FramedSkein.mk_congr o a z δ (Quotient.sound h))
    induction h with
    | rel L L' h =>
      obtain ⟨F, σ, e, hF, hfam, -, h0, h1⟩ := h
      refine Fintype.sum_equiv σ _ _ fun i => ?_
      refine HasDegree.of_family
        (G := fun q => p (F (Set.projIcc 0 1 zero_le_one q.1) i (q.2, 0)))
        (hp.comp ((hF i).continuous.comp
          ((continuous_subtype_val.comp ((continuous_projIcc (h := zero_le_one' ℝ)).comp
            continuous_fst)).prodMk (continuous_snd.prodMk continuous_const))))
        (fun u s => congrArg p ((hfam _ (Set.projIcc 0 1 zero_le_one u).2).2.1 i s 0)) ?_ ?_
      · simpa [Set.projIcc_of_le_left, h0] using hdeg L i
      · simpa [Set.projIcc_of_right_le, h1] using hdeg L' (σ i)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  refine ⟨FramedSkein.lift f ?_ ?_ ?_, fun n b hb d hd => ?_⟩
  · intro n m bp bm bz hp' hm' hz' h
    show Finsupp.single (∑ i, deg ⟨n, bp, hp'⟩ i) (mk o a z δ bp hp') -
        Finsupp.single (∑ i, deg ⟨n, bm, hm'⟩ i) (mk o a z δ bm hm') =
      z • Finsupp.single (∑ i, deg ⟨m, bz, hz'⟩ i) (mk o a z δ bz hz')
    rw [Finset.sum_congr rfl fun i _ => (hdeg ⟨n, bp, hp'⟩ i).eq_of_triple hp h i
      (hdeg ⟨n, bm, hm'⟩ i), ← h.sum_degree_eq hp (hdeg ⟨n, bp, hp'⟩) (hdeg ⟨m, bz, hz'⟩),
      ← Finsupp.single_sub, FramedSkein.mk_triple hp' hm' hz' h, Finsupp.smul_single]
  · intro n b k c hb hc h
    show Finsupp.single (∑ i, deg ⟨n, update b k c, hc⟩ i) (mk o a z δ (update b k c) hc) =
      a • Finsupp.single (∑ i, deg ⟨n, b, hb⟩ i) (mk o a z δ b hb)
    rw [FramedSkein.mk_twist hb hc h, Finsupp.smul_single]
    obtain ⟨-, -, ⟨ρ, hρ, hρe⟩, -⟩ := h
    refine congrArg (fun t => Finsupp.single t _) (Finset.sum_congr rfl fun i _ => ?_)
    by_cases hne : i = k
    · refine HasDegree.of_strictMono (γ := fun s : ℝ => b i (s, (0 : ℝ)))
        ((hb.1 i).continuous.comp (Continuous.prodMk_left 0))
        ((hc.1 i).continuous.comp (Continuous.prodMk_left 0)) (fun s => hb.2.1 i s 0)
        (fun s => hc.2.1 i s 0) (fun s t h => exists_int_of_centre_eq hb h)
        (fun s t h => exists_int_of_centre_eq hc h) hρ (fun s => ?_) (hdeg ⟨n, b, hb⟩ i)
        (hdeg ⟨n, update b k c, hc⟩ i)
      rw [hne, Function.update_self]
      exact hρe s
    · have h1 := hdeg ⟨n, update b k c, hc⟩ i
      simp only [Function.update_of_ne hne] at h1
      exact h1.unique (hdeg ⟨n, b, hb⟩ i)
  · intro n b φ hb hb' hφ hd
    show Finsupp.single (∑ i, deg ⟨n + 1, _, hb'⟩ i) (mk o a z δ _ hb') =
      δ • Finsupp.single (∑ i, deg ⟨n, b, hb⟩ i) (mk o a z δ b hb)
    rw [FramedSkein.mk_circle hb hb' hφ hd, Finsupp.smul_single, Fin.sum_univ_castSucc]
    refine congrArg (fun t => Finsupp.single t _) ?_
    have h0 := hdeg ⟨n + 1, _, hb'⟩ (Fin.natAdd n (0 : Fin 1))
    simp only [Fin.append_right] at h0
    rw [show deg ⟨n + 1, _, hb'⟩ (Fin.last n) = 0 from
      h0.unique (hasDegree_circleBand hp hφ.1.continuous), add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := hdeg ⟨n + 1, _, hb'⟩ (Fin.castAdd 1 i)
    simp only [Fin.append_left] at h1
    exact h1.unique (hdeg ⟨n, b, hb⟩ i)
  · rw [FramedSkein.lift_mk]
    show Finsupp.single (∑ i, deg ⟨n, b, hb⟩ i) (mk o a z δ b hb) = _
    rw [Finset.sum_congr rfl fun i _ => (hdeg ⟨n, b, hb⟩ i).unique (hd i)]

/-- The skein is the direct sum of the spans of the links of each total degree. -/
theorem FramedSkein.isInternal_degreePiece [T2Space M] (hp : Continuous p) :
    DirectSum.IsInternal (FramedSkein.degreePiece o p a z δ) := by
  classical
  obtain ⟨D, hD⟩ := FramedSkein.exists_degree_decomposition (o := o) (a := a) (z := z) (δ := δ) hp
  have hval : ∀ k, ∀ x ∈ degreePiece o p a z δ k, D x = Finsupp.single k x := by
    intro k x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨n, b, hb, d, hd, rfl, rfl⟩ := hx; exact hD n b hb d hd
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy, Finsupp.single_add]
    | smul c x _ hx => rw [map_smul, hx, Finsupp.smul_single]
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2 ⟨?_, ?_⟩
  · refine iSupIndep_def.2 fun k => Submodule.disjoint_def.2 fun x hx hx' => ?_
    have hker : (⨆ (l) (_ : l ≠ k), degreePiece o p a z δ l) ≤
        LinearMap.ker ((Finsupp.lapply k).comp D) := iSup₂_le fun l hl y hy => by
      simp [hval l y hy, Finsupp.single_eq_of_ne hl.symm]
    simpa [hval k x hx] using hker hx'
  · refine eq_top_iff.2 fun x _ => ?_
    have h : (⨆ k, degreePiece o p a z δ k).mkQ = 0 := FramedSkein.hom_ext fun n b hb => by
      choose d hd using exists_hasDegree_band hp hb
      exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_iSup_of_mem (∑ i, d i)
        (Submodule.subset_span ⟨n, b, hb, d, hd, rfl, rfl⟩))
    exact (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun h x)

end Homfly

end
