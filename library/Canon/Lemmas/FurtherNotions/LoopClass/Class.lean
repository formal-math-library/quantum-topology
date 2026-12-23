/-
The class in the skein algebra of a closed curve in an annular neighbourhood of a loop.
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.Room
import Canon.Lemmas.MarkedSurface.Moves.Swap
import Canon.Lemmas.MarkedSurface.PlanarParity
import Canon.Lemmas.FurtherNotions.Bracelet.Chain
import Canon.Lemmas.FurtherNotions.LoopClass.JordanWinding
import Canon.Lemmas.FurtherNotions.LoopClass.LocalShape
import Canon.Lemmas.FurtherNotions.LoopClass.Surgery

/-!
# The class of a closed curve in an annulus

Let a closed curve in an annular neighbourhood of the loop `L` run `w` times around `L` and let it
have `n` double points, all of them transverse.  Its class in the skein algebra is
`(-1) ^ (n + 1 + w) T_w(⟨L⟩)`, where `T_w` is the Chebyshev polynomial of the first kind.

* `FurtherNotions.LoopClass.ncard_isCrossing_union`: the crossings of two diagrams that meet
  transversally.
* `FurtherNotions.LoopClass.mk_ringMap_range`: the class of a closed curve.
-/

open Set Topology MarkedSurface
open Polynomial hiding ring

namespace FurtherNotions.LoopClass

/-- The crossings of the union of two diagrams that meet transversally are the crossings of the two
diagrams and their common points. -/
theorem ncard_isCrossing_union {S : Type*} [TopologicalSpace S] [T2Space S] {M A B : Set S}
    (hA : IsCurveDiagram M A) (hB : IsCurveDiagram M B) (hAM : Disjoint A M) (h : Transverse M A B)
    (hf : (A ∩ B).Finite) : {p | IsCrossing M (A ∪ B) p}.ncard =
      {p | IsCrossing M A p}.ncard + {p | IsCrossing M B p}.ncard + (A ∩ B).ncard := by
  have hcr : ∀ p ∈ A ∩ B, CrossesAt A B p := fun p hp => h.1 p hp (disjoint_left.1 hAM hp.1)
  have hnA : ∀ p ∈ A ∩ B, ¬ IsCrossing M A p := fun p hp h1 =>
    PlanarAt.not_cross (hcr p hp).symm.planarAt_right h1.2.2
  have hnB : ∀ p ∈ A ∩ B, ¬ IsCrossing M B p := fun p hp h1 =>
    PlanarAt.not_cross (hcr p hp).planarAt_right h1.2.2
  -- away from the common points, the union is one of the two diagrams
  have hloc : ∀ {K K' : Set S}, IsCompact K' → ∀ p ∉ K', (IsCrossing M (K ∪ K') p ↔
      IsCrossing M K p) := by
    intro K K' hK' p hp
    have h1 : ∀ᶠ x in 𝓝 p, (x ∈ K ∪ K' ↔ x ∈ K) := by
      filter_upwards [hK'.isClosed.isOpen_compl.mem_nhds hp] with x hx
      exact or_iff_left hx
    exact and_congr h1.self_of_nhds (and_congr_right fun _ =>
      ⟨fun h2 => h2.congr_of_eventually h1,
        fun h2 => h2.congr_of_eventually (h1.mono fun _ h3 => h3.symm)⟩)
  have hset : {p | IsCrossing M (A ∪ B) p} =
      ({p | IsCrossing M A p} ∪ {p | IsCrossing M B p}) ∪ (A ∩ B) := by
    ext p
    by_cases hpA : p ∈ A
    · by_cases hpB : p ∈ B
      · exact ⟨fun _ => Or.inr ⟨hpA, hpB⟩, fun _ => ⟨Or.inl hpA, disjoint_left.1 hAM hpA,
          (hcr p ⟨hpA, hpB⟩).planarAt_union⟩⟩
      · refine (hloc hB.isCompact p hpB).trans ⟨fun h1 => Or.inl (Or.inl h1), ?_⟩
        rintro ((h1 | h1) | h1)
        exacts [h1, absurd h1.1 hpB, absurd h1.2 hpB]
    · rw [union_comm A B]
      refine (hloc hA.isCompact p hpA).trans ⟨fun h1 => Or.inl (Or.inr h1), ?_⟩
      rintro ((h1 | h1) | h1)
      exacts [absurd h1.1 hpA, h1, absurd h1.1 hpA]
  have hd : Disjoint {p | IsCrossing M A p} {p | IsCrossing M B p} :=
    disjoint_left.2 fun p h1 h2 => hnA p ⟨h1.1, h2.1⟩ h1
  rw [hset, ncard_union_eq (disjoint_left.2 fun p h1 h2 => h1.elim (hnA p h2) (hnB p h2))
    (hA.finite_crossings.union hB.finite_crossings) hf, ncard_union_eq hd hA.finite_crossings
    hB.finite_crossings]

open Bracelet

variable {S : Type*} [TopologicalSpace S] [T2Space S] {M L : Set S} {φ : Circle × ℝ → S}

omit [T2Space S] in
/-- The class of the union of two diagrams of the ring that meet transversally is the product of
the classes. -/
theorem mk_ringMap_union_of_transverse (hφ : IsAnnularNeighbourhood M L φ) {A B : Set ℂ}
    (hAr : A ⊆ ring) (hBr : B ⊆ ring) (hA : IsCurveDiagram ringᶜ A) (hB : IsCurveDiagram ringᶜ B)
    (hu : IsCurveDiagram ringᶜ (A ∪ B)) (h : Transverse ringᶜ A B) :
    SkeinAlgebra.mk M (ringMap φ '' (A ∪ B)) =
      SkeinAlgebra.mk M (ringMap φ '' A) * SkeinAlgebra.mk M (ringMap φ '' B) := by
  obtain ⟨r, hrs, hrt, hr⟩ := exists_ringChart hφ
  have hmem : ∀ {K : Set ℂ}, K ⊆ ring → ∀ x ∈ r.source, x ∈ univ →
      (x ∈ ringMap φ '' K ↔ r x ∈ K) := by
    intro K hK x hx _
    constructor
    · rintro ⟨z, hz, rfl⟩
      rwa [← hr z (hK hz), r.right_inv (hrt ▸ hK hz)]
    · intro hxK
      exact ⟨r x, hxK, by rw [← hr _ (hK hxK), r.left_inv hx]⟩
  have hd := isCurveDiagram_ringMap hφ (union_subset hAr hBr) hu
  rw [image_union] at hd ⊢
  refine SkeinAlgebra.mk_union_of_transverse (isCurveDiagram_ringMap hφ hAr hA)
    (isCurveDiagram_ringMap hφ hBr hB) hd ⟨?_, ?_⟩
  · rintro _ ⟨⟨a, ha, rfl⟩, b, hb, hab⟩ -
    obtain rfl := injOn_ringMap hφ (hBr hb) (hAr ha) hab
    have hrb : r (ringMap φ b) = b := by rw [← hr b (hBr hb), r.right_inv (hrt ▸ hBr hb)]
    refine CrossesAt.of_openPartialHomeomorph r isOpen_univ (hmem hAr) (hmem hBr) ?_ (mem_univ _) ?_
    · rw [← hr b (hBr hb)]
      exact r.map_target (hrt ▸ hBr hb)
    · rw [hrb]
      exact h.1 b ⟨ha, hb⟩ fun h1 => h1 (hBr hb)
  · rintro _ ⟨⟨a, ha, rfl⟩, -⟩ haM
    exact absurd haM (ringMap_notMem hφ (hAr ha))

/-- The image of a generic closed curve of the ring is a curve diagram of the ring. -/
theorem isCurveDiagram_range {c : ℝ → ℂ} {T : ℝ} (h : IsGenericLoop c T) (hr : ∀ u, c u ∈ ring) :
    IsCurveDiagram ringᶜ (range c) :=
  h.isCurveDiagram (fun _ => ⟨OpenPartialHomeomorph.refl ℂ, mem_univ _⟩) fun u hu => hu (hr u)

/-- The signs and polynomials of the two resolutions of a closed curve. -/
theorem sum_resolutions {A : Type*} [CommRing A] (x : A) {N a b d k : ℕ} {w m : ℤ}
    (hd : Even d) (h₁ : a + b + d + 1 = N) (h₂ : k + 1 = N) :
    (((a + 1 + m : ℤ).negOnePow : ℤˣ) : ℤ) • aeval x (Chebyshev.C ℤ m) *
        (((b + 1 + (w - m) : ℤ).negOnePow : ℤˣ) : ℤ) • aeval x (Chebyshev.C ℤ (w - m)) +
      (((k + 1 + (w - 2 * m) : ℤ).negOnePow : ℤˣ) : ℤ) • aeval x (Chebyshev.C ℤ (w - 2 * m)) =
      (((N + 1 + w : ℤ).negOnePow : ℤˣ) : ℤ) • aeval x (Chebyshev.C ℤ w) := by
  obtain ⟨d, rfl⟩ := hd
  have h3 : (a + 1 + m : ℤ).negOnePow * (b + 1 + (w - m) : ℤ).negOnePow =
      (N + 1 + w : ℤ).negOnePow := by
    rw [← Int.negOnePow_add, ← h₁]
    push_cast
    rw [show (a + b + (d + d) + 1 + 1 + w : ℤ) = a + 1 + m + (b + 1 + (w - m)) + 2 * d by ring,
      Int.negOnePow_add _ (2 * d), Int.negOnePow_two_mul, mul_one]
  have h4 : (k + 1 + (w - 2 * m) : ℤ).negOnePow = -(N + 1 + w : ℤ).negOnePow := by
    rw [← Int.negOnePow_succ, ← h₂]
    push_cast
    rw [show (k + 1 + 1 + w + 1 : ℤ) = k + 1 + (w - 2 * m) + 2 * (m + 1) by ring,
      Int.negOnePow_add _ (2 * (m + 1)), Int.negOnePow_two_mul, mul_one]
  have h5 : aeval x (Chebyshev.C ℤ m) * aeval x (Chebyshev.C ℤ (w - m)) =
      aeval x (Chebyshev.C ℤ w) + aeval x (Chebyshev.C ℤ (w - 2 * m)) := by
    rw [← map_mul, Chebyshev.C_mul_C, map_add, add_sub_cancel, ← Chebyshev.C_neg ℤ (w - 2 * m)]
    congr 3
    ring
  rw [smul_mul_smul_comm, ← Units.val_mul, h3, h4, h5, Units.val_neg, neg_smul, smul_add,
    add_neg_cancel_right]

/-- **The class of a closed curve in an annulus.** Let the ring be an annular neighbourhood of the
loop `L`.  The class of a generic closed curve with `n` double points that runs `w` times around the
ring is `(-1) ^ (n + 1 + w) T_w(⟨L⟩)`, with the Chebyshev polynomial `T_w` of the first kind. -/
theorem mk_ringMap_range (hφ : IsAnnularNeighbourhood M L φ) {c : ℝ → ℂ} {T : ℝ} {w : ℤ}
    (h : IsGenericLoop c T) (hr : ∀ u, c u ∈ ring) (hw : HasWinding c T w) :
    SkeinAlgebra.mk M (ringMap φ '' range c) =
      ((({p | ∃ s t, c s = p ∧ c t = p ∧ ¬ Congruent T s t}.ncard + 1 + w : ℤ).negOnePow : ℤˣ) :
        ℤ) • aeval (SkeinAlgebra.mk M L) (Chebyshev.C ℤ w) := by
  have hcr : ∀ {c : ℝ → ℂ} {T : ℝ}, IsGenericLoop c T → (∀ u, c u ∈ ring) →
      {p | IsCrossing ringᶜ (range c) p} = {p | ∃ s t, c s = p ∧ c t = p ∧ ¬ Congruent T s t} :=
    fun h hr => Set.ext fun p => h.isCrossing_iff (M := ringᶜ)
      (fun _ => ⟨OpenPartialHomeomorph.refl ℂ, mem_univ _⟩) fun u hu => hu (hr u)
  rw [← hcr h hr]
  induction hN : {p | IsCrossing ringᶜ (range c) p}.ncard using Nat.strong_induction_on
    generalizing c T w with
  | _ N ih =>
  have hrange : ∀ {c : ℝ → ℂ}, (∀ u, c u ∈ ring) → range c ⊆ ring := fun h => range_subset_iff.2 h
  by_cases hi : ∀ s t, c s = c t → Congruent T s t
  · -- a simple closed curve
    have hJ := isJordanCurve_range h.pos h.continuous h.periodic hi
    have hN0 : N = 0 := by
      rw [← hN, hcr h hr, ncard_eq_zero (h.finite)]
      rw [eq_empty_iff_forall_notMem]
      rintro p ⟨s, t, hs, ht, hn⟩
      exact hn (hi s t (hs.trans ht.symm))
    rcases hw.of_injective h.pos hi with ⟨h0, hw1⟩ | ⟨h0, rfl⟩
    · rw [mk_ringMap_image_of_zero_mem_inside hφ hJ (hrange hr) h0, hN0]
      rcases hw1 with rfl | rfl
      · rw [show ((0 : ℕ) + 1 + 1 : ℤ) = 2 * 1 by norm_num, Int.negOnePow_two_mul, Chebyshev.C_one,
          aeval_X, Units.val_one, one_smul]
      · rw [show ((0 : ℕ) + 1 + -1 : ℤ) = 2 * 0 by norm_num, Int.negOnePow_two_mul,
          Chebyshev.C_neg_one, aeval_X, Units.val_one, one_smul]
    · rw [mk_ringMap_image_of_zero_notMem_inside hφ hJ (hrange hr) h0, hN0,
        show ((0 : ℕ) + 1 + 0 : ℤ) = 1 by norm_num, Int.negOnePow_one, Chebyshev.C_zero, map_ofNat,
        Units.val_neg, Units.val_one, neg_smul, one_smul]
  · push Not at hi
    obtain ⟨s, t₀, hst₀, hn⟩ := hi
    obtain ⟨t, ht, htt₀⟩ := Congruent.exists_mem_Ico h.pos s t₀
    have hc : c s = c t := hst₀.trans (h.apply_eq htt₀.symm)
    have hst : s < t := lt_of_le_of_ne ht.1 fun h1 => hn (h1 ▸ htt₀)
    obtain ⟨α, β, γ, m, ⟨hα, hαw, hαr⟩, ⟨hβ, hβw, hβr⟩, ⟨hγ, hγw, hγr⟩, htr, hres⟩ :=
      h.exists_surgery hw isOpen_ring hr hst ht.2 hc
    have hd := isCurveDiagram_range h hr
    have hdα := isCurveDiagram_range hα hαr
    have hdβ := isCurveDiagram_range hβ hβr
    have hu := hres.isCurveDiagram_left hd
    have hαM : Disjoint (range α) ringᶜ := disjoint_compl_right_iff_subset.2 (hrange hαr)
    -- the numbers of crossings
    obtain ⟨hfin, heven⟩ := even_ncard_inter_of_forall_chart hdα.isCompact hdβ.isCompact
      (fun p hp => hdα.unmarked p hp fun h1 => h1 (hrange hαr hp))
      (fun p hp => hdβ.unmarked p hp fun h1 => h1 (hrange hβr hp))
      fun p hp => htr.1 p hp fun h1 => h1 (hrange hαr hp.1)
    have hp : c s ∈ {p | IsCrossing ringᶜ (range c) p} := by
      rw [hcr h hr]
      exact ⟨s, t₀, rfl, hst₀.symm, hn⟩
    have hcard : ∀ {K : Set ℂ},
        (∀ q, IsCrossing ringᶜ K q ↔ IsCrossing ringᶜ (range c) q ∧ q ≠ c s) →
        {p | IsCrossing ringᶜ K p}.ncard + 1 = N := fun {K} hK => by
      have h1 : {p | IsCrossing ringᶜ K p} = {p | IsCrossing ringᶜ (range c) p} \ {c s} :=
        Set.ext hK
      rw [h1, ncard_sdiff_singleton_add_one hp hd.finite_crossings, hN]
    have h₁ := hcard hres.isCrossing_left
    have h₂ := hcard hres.isCrossing_right
    rw [ncard_isCrossing_union hdα hdβ hαM htr hfin] at h₁
    rw [mk_ringMap_eq_add hφ (hrange hr) (union_subset (hrange hαr) (hrange hβr)) (hrange hγr) hd
        hres, mk_ringMap_union_of_transverse hφ (hrange hαr) (hrange hβr) hdα hdβ hu htr,
      ih _ (by omega) hα hαr hαw rfl, ih _ (by omega) hβ hβr hβw rfl,
      ih _ (by omega) hγ hγr hγw rfl]
    exact sum_resolutions _ heven h₁ h₂

end FurtherNotions.LoopClass
