/-
Framed links put together from strips whose ends are joined in pairs.
-/
import Canon.Lemmas.Skein.RibbonSurgery.PieceSystem

/-!
# Framed links from strips

Finitely many strips in a manifold without boundary, whose ends are joined in pairs, are swept out
by a family of bands.  Every arc across a band is an arc across a strip.

## Main results

* `FurtherNotions.RelativeHandlebody.exists_isBandFamily_of_strips`
-/

open Set Function Skein Skein.RibbonSurgery
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.RelativeHandlebody

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- **Framed links from strips.**  The strips `R p`, of lengths `ℓ p`, are embedded and disjoint,
and their ends are joined in pairs by the involution `mate`: read from the two ends, two joined
strips are the two halves of one strip.  Then they are swept out by a family of bands, and locally
every band runs along one of the strips. -/
theorem exists_isBandFamily_of_strips {P : Type u} [Finite P] {R : P → ℝ × ℝ → M} {ℓ : P → ℝ}
    {mate : P × Bool → P × Bool} {ρ : ℝ} {U : P → Set (ℝ × ℝ)} (hρ : 0 < ρ) (hℓ : ∀ p, ρ < ℓ p)
    (hmate : ∀ e, mate e ≠ e) (hmate' : Involutive mate) (hU : ∀ p, IsOpen (U p))
    (hmem : ∀ p x t, -ρ < x → x < ℓ p + ρ → |t| ≤ 1 → (x, t) ∈ U p)
    (hR : ∀ p, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (R p) (U p))
    (hjoin : ∀ e x t, |x| < ρ → |t| ≤ 1 → endChart R ℓ (mate e) (x, t) = endChart R ℓ e (-x, t))
    (himm : ∀ p, ∀ x ∈ Icc 0 (ℓ p), ∀ t, |t| ≤ 1 →
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (R p) (x, t)))
    (hinj : ∀ p q, ∀ x ∈ Icc 0 (ℓ p), ∀ y ∈ Icc 0 (ℓ q), ∀ t t', |t| ≤ 1 → |t'| ≤ 1 →
      R p (x, t) = R q (y, t') → t = t' ∧ ((p = q ∧ x = y) ∨
        ∃ β γ, mate (p, β) = (q, γ) ∧ x = endPos ℓ (p, β) ∧ y = endPos ℓ (q, γ))) :
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M), IsBandFamily I b ∧
      bandSet b = ⋃ p, R p '' (Icc 0 (ℓ p) ×ˢ Icc (-1) 1) ∧
      ∀ i s, ∃ p, ∃ x ∈ Icc 0 (ℓ p), ∃ w : ℝ, w ≠ 0 ∧ ∀ r t, |r| < ρ → |t| ≤ 1 →
        b i (s + w * r, t) = R p (x + r, t) := by
  have hrect : ∀ p, ∀ z ∈ Icc 0 (ℓ p) ×ˢ Icc (-1 : ℝ) 1, z ∈ U p := fun p z hz =>
    hmem p z.1 z.2 (by linarith [hz.1.1]) (by linarith [hz.1.2]) (abs_le.2 hz.2)
  have hsys : IsPieceSystem I R ℓ (fun e => some (mate e)) ρ :=
    { rho_pos := hρ
      rho_lt := hℓ
      mate_ne := fun e e' h => by
        obtain rfl := Option.some_injective _ h
        exact hmate e
      mate_symm := fun e e' h => by
        obtain rfl := Option.some_injective _ h
        exact congrArg some (hmate' e)
      contMDiffOn := fun p => (hR p).mono (hrect p)
      contMDiffOn_endChart := by
        rintro ⟨p, β⟩ e' -
        cases β
        · refine ((hR p).mono ?_ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (R p) _)
          rintro ⟨x, t⟩ ⟨hx, ht⟩
          exact hmem p x t hx.1 (by linarith [hx.2, hℓ p]) (abs_le.2 ht)
        · have h : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun q : ℝ × ℝ => (ℓ p - q.1, q.2) :=
            ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd).contMDiff
          refine (hR p).comp h.contMDiffOn ?_
          rintro ⟨x, t⟩ ⟨hx, ht⟩
          exact hmem p _ t (by linarith [hx.2, hℓ p]) (by linarith [hx.1]) (abs_le.2 ht)
      join := fun e e' h x t hx ht => by
        obtain rfl := Option.some_injective _ h
        exact hjoin e x t hx ht
      injective_mfderivWithin := fun p z hz => by
        have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (Icc 0 (ℓ p) ×ˢ Icc (-1 : ℝ) 1) z :=
          ((uniqueDiffOn_Icc (hρ.trans (hℓ p))).prod (uniqueDiffOn_Icc (by norm_num)) z
            hz).uniqueMDiffWithinAt
        rw [mfderivWithin_eq_mfderiv hu (((hR p).contMDiffAt
          ((hU p).mem_nhds (hrect p z hz))).mdifferentiableAt (by simp))]
        exact himm p z.1 hz.1 z.2 (abs_le.2 hz.2)
      inj := fun p q x y t t' hx hy ht ht' h => by
        obtain ⟨h1, h2⟩ := hinj p q x hx y hy t t' (abs_le.2 ht) (abs_le.2 ht') h
        exact ⟨h1, h2.imp_right fun ⟨β, γ, h3, h4⟩ => ⟨β, γ, congrArg some h3, h4⟩⟩
      mem_boundary_iff := fun p x _ t _ => by
        simp [ModelWithCorners.Boundaryless.boundary_eq_empty]
      exists_extension := fun p x hx t ht _ =>
        ⟨U p, (hU p).mem_nhds (hrect p _ ⟨hx, ht⟩), R p, hR p, fun _ _ _ => rfl⟩ }
  obtain ⟨n, m, c, a, hca, hset, hwin, hends, -⟩ := exists_isBandSystem_of_isPieceSystem hsys
  obtain rfl : m = 0 := by
    by_contra hm
    obtain ⟨e, he, -⟩ := hends ⟨0, Nat.pos_of_ne_zero hm⟩ false
    exact Option.some_ne_none _ he
  have hset' : bandSet c = ⋃ p, R p '' (Icc 0 (ℓ p) ×ˢ Icc (-1) 1) := by
    rw [← hset, bandSystemSet, arcBandSet, iUnion_of_empty, union_empty]
  refine ⟨n, c, hca.1, hset', fun i s => ?_⟩
  have hs : c i (s, 0) ∈ bandSet c := ⟨i, s, 0, by simp, rfl⟩
  rw [hset'] at hs
  obtain ⟨p, ⟨x, t₀⟩, ⟨hx, ht₀⟩, hxs⟩ := mem_iUnion.1 hs
  obtain ⟨k, s₀, w, hw, hk⟩ := hwin p
  obtain k | k := k
  · have h0 := (hk x (Or.inl hx.1) (Or.inl hx.2)).2 t₀ ht₀
    rw [Sum.elim_inl, hxs] at h0
    obtain ⟨rfl, rfl, j, hj⟩ := hca.1.2.2.2.1 k i _ _ _ _ (abs_le.2 ht₀) (by simp) h0
    refine ⟨p, x, hx, w, hw, fun r t hr ht => ?_⟩
    have h1 := (hk (x + r) (Or.inr ⟨Option.some_ne_none _, by linarith [(abs_lt.1 hr).1, hx.1]⟩)
      (Or.inr ⟨Option.some_ne_none _, by linarith [(abs_lt.1 hr).2, hx.2]⟩)).2 t (abs_le.1 ht)
    have hper : Periodic (fun s => c k (s, t)) 1 := fun s => hca.1.2.1 k s t
    rw [← h1, Sum.elim_inl, show s + w * r = s₀ + w * (x + r) + j by linear_combination hj]
    simpa using hper.int_mul j (s₀ + w * (x + r))
  · exact k.elim0

end FurtherNotions.RelativeHandlebody

end
