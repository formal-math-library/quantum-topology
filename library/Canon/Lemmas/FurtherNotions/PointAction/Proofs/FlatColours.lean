/-
Flat framed links with the colours of a theory.
-/
import Canon.Lemmas.FurtherNotions.FlatCrossing.OpenPart
import Canon.Lemmas.FurtherNotions.FlatCrossing.Proofs.StripReduction
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.BesideMap
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.EvenCable
import Canon.Lemmas.FurtherNotions.Proofs.MarkedPoints.Colours

/-!
# Flat framed links with the colours of a theory

Let `A` have the order `2 p`, and let a framed link pass some level of tubes as flat strips.  Modulo
the radical it is a combination of such framed links whose numbers of strips are colours of the
theory `V_p`.  The same is true beside other framed links away from the tubes.

## Main results

* `FurtherNotions.PointAction.mk_mem_radical_sup_span_colours`
* `FurtherNotions.PointAction.sum_mk_union_mem_radical_sup_span_colours`
-/

open scoped Manifold ContDiff
open Function FurtherNotions.FlatCrossing FurtherNotions.MarkedPoints QuantumRep Set Skein

noncomputable section

namespace FurtherNotions.PointAction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (hE : Module.finrank ℝ E = 3) {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [SecondCountableTopology M] [IsManifold I ∞ M] {o : Manifold.Orientation I M} {A : ℂˣ} {p : ℕ}
  (hp : 3 ≤ p) (hA : orderOf A = 2 * p) {ι : Type*} [Finite ι] {B a m r : ℝ} (ha : 0 < a)
  (haB : a < B) {e : ι → ℂ × ℝ → M} (he : IsTubes I (annulus ×ˢ Ioo (-B) B) e) (hr : 0 < r)
  (hm : 0 < m - r) (hm1 : m + r < 1) {V : Set M} (hV : IsOpen V)
  (heV : ∀ i, ∀ q ∈ annulus ×ˢ Ioo (-B) B, e i q ∈ V)
  (hVQ : ∀ K ⊆ V, IsCompact K → ∃ Q ⊆ annulus, IsCompact Q ∧
    ∀ i, ∀ v ∈ annulus, ∀ z ∈ Ioo (-B) B, e i (v, z) ∈ K → v ∈ Q)
  {N : ι → ℕ} {J : FramedLink I M} (hJ : IsFlat annulus e a m r N J) (hJV : (J : Set M) ⊆ V)
include hE hp hA ha haB he hr hm hm1 hV heV hVQ hJ hJV

/-- **The colours of the theory.**  Modulo the radical a flat framed link is a combination of flat
framed links whose numbers of strips are colours of the theory. -/
theorem mk_mem_radical_sup_span_colours :
    SkeinModule.mk o ℂ A J ∈ radical o A ⊔ Submodule.span ℂ (SkeinModule.mk o ℂ A ''
      {J' | (J' : Set M) ⊆ V ∧
        ∃ N', IsFlat annulus e a m r N' J' ∧ ∀ i, N' i ∈ theoryColours p}) := by
  have hA' : IsPrimitiveRoot (A : ℂ) (2 * p) := by
    rw [← hA, ← orderOf_units]
    exact IsPrimitiveRoot.orderOf _
  have hA4 := orderOf_pow' A (n := 4) (by norm_num)
  rw [hA] at hA4
  have hred : ∀ {q : ℕ}, 2 ≤ q → orderOf (A ^ 4) = q → ∀ {N} {J : FramedLink I M},
      IsFlat annulus e a m r N J → (J : Set M) ⊆ V →
      SkeinModule.mk o ℂ A J ∈ radical o A ⊔ Submodule.span ℂ (SkeinModule.mk o ℂ A ''
        {J' | (J' : Set M) ⊆ V ∧ ∃ N', IsFlat annulus e a m r N' J' ∧
          ∀ j, N' j + 2 ≤ q ∧ N' j % 2 = N j % 2}) := fun hq hAq _ _ hJ hJV =>
    mk_mem_sup_span_isFlat_of_le ha haB he hr hm hm1 hV heV hVQ o hE hq hAq
      (by exact_mod_cast (by omega : _ ≠ 0))
      (fun n b hb Q i hi => threadFamily_mem_radical hb hq hAq hi) hJ hJV
  obtain ⟨k, rfl | rfl⟩ := p.even_or_odd'
  · have h4 : orderOf (A ^ 4) = k := by
      rw [hA4, show 2 * (2 * k) = 4 * k by ring, Nat.gcd_mul_right_left]
      omega
    refine SetLike.le_def.1 (sup_le_sup_left (Submodule.span_mono (image_mono ?_)) _)
      (hred (by omega) h4 hJ hJV)
    rintro J' ⟨hJ'V, N', hJ', hN'⟩
    refine ⟨hJ'V, N', hJ', fun i => ?_⟩
    rw [theoryColours, if_pos (even_two_mul k), mem_colours]
    have := (hN' i).1
    omega
  · have h4 : orderOf (A ^ 4) = 2 * k + 1 := by
      have h1 : Nat.gcd (2 * (2 * k + 1)) 4 = 2 := by
        rw [show 4 = 2 * 2 by norm_num, Nat.gcd_mul_left]
        simp
      rw [hA4, h1]
      omega
    refine SetLike.le_def.1 (sup_le le_sup_left (Submodule.span_le.2 ?_))
      (mk_mem_radical_sup_span_even (by omega) hA' isOpen_annulus haB he hr
        (fun u => ofReal_mem_annulus hm hm1) hJ)
    rintro _ ⟨N₁, J₁, hN₁, hJ₁, hsub₁, rfl⟩
    refine SetLike.le_def.1 (sup_le_sup_left (Submodule.span_mono (image_mono ?_)) _)
      (hred (by omega) h4 hJ₁ (hsub₁.trans (union_subset hJV (iUnion_subset fun i =>
        image_subset_iff.2 (heV i)))))
    rintro J' ⟨hJ'V, N', hJ', hN'⟩
    refine ⟨hJ'V, N', hJ', fun i => ?_⟩
    rw [theoryColours, if_neg (by simp), mem_evenColours, Nat.even_iff]
    have := (hN' i).1
    have := (hN' i).2
    have := Nat.even_iff.1 (hN₁ i)
    omega

/-- **The colours of the theory, beside other framed links** `L k` with the coefficients `w k`. -/
theorem sum_mk_union_mem_radical_sup_span_colours {σ : Type*} {s : Finset σ} (w : σ → ℂ)
    {L : σ → FramedLink I M} (hL : ∀ k ∈ s, Disjoint (L k : Set M) V) :
    ∑ k ∈ s, w k • SkeinModule.mk o ℂ A ((L k).union J) ∈ radical o A ⊔ Submodule.span ℂ
      ((fun J' => ∑ k ∈ s, w k • SkeinModule.mk o ℂ A ((L k).union J')) ''
        {J' | (J' : Set M) ⊆ V ∧
          ∃ N', IsFlat annulus e a m r N' J' ∧ ∀ i, N' i ∈ theoryColours p}) := by
  obtain ⟨U, hVU, Φ, hΦ, hΦr⟩ := exists_besideMap o A w hL
  have hmD : ∀ u ∈ Icc (m - r) (m + r), (u : ℂ) ∈ annulus := fun u => ofReal_mem_annulus hm hm1
  obtain ⟨e', he'T, he'⟩ := he.exists_opens (U := U) (isOpen_annulus.prod isOpen_Ioo)
    ⟨((m : ℝ), 0), hmD m ⟨by linarith, by linarith⟩, by constructor <;> linarith⟩ fun i q hq =>
      hVU (heV i q hq)
  have he'a : ∀ i, ∀ v ∈ annulus, ∀ z ∈ Icc (-a) a, (e' i (v, z) : M) = e i (v, z) :=
    fun i v hv z hz => he' i (v, z) ⟨hv, by linarith [hz.1], hz.2.trans_lt haB⟩
  obtain ⟨J₁, hJ₁, hJ₁f⟩ := hJ.exists_opens hr hmD he'a (hJV.trans hVU)
  rw [← hΦ J₁ J hJ₁, ← Submodule.mem_comap]
  refine (?_ : _ ≤ Submodule.comap Φ _) (mk_mem_radical_sup_span_colours (o := o.restrictOpens U) hE
    hp hA ha haB he'T hr hm hm1 (hV.preimage continuous_subtype_val)
    (fun i q hq => ?_) (fun K hKV hK => ?_) hJ₁f ?_)
  · refine sup_le (fun y hy => Submodule.mem_sup_left (hΦr y hy)) (Submodule.span_le.2 ?_)
    rintro _ ⟨J', ⟨hJ'V, N', hJ', hN'⟩, rfl⟩
    have h := FramedLink.coe_map contMDiff_subtype_val Subtype.val_injective
      (o.restrictOpens_preserves U) J'
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨J'.map Subtype.val,
      ⟨h ▸ image_subset_iff.2 hJ'V, N', hJ'.of_opens hr hmD he'a h.symm, hN'⟩,
      (hΦ J' _ h.symm).symm⟩)
  · exact mem_preimage.2 ((he' i q hq).symm ▸ heV i q hq)
  · obtain ⟨Q, hQ, hQc, h⟩ := hVQ (Subtype.val '' K) (image_subset_iff.2 hKV)
      (hK.image continuous_subtype_val)
    exact ⟨Q, hQ, hQc, fun i v hv z hz hK => h i v hv z hz ⟨_, hK, he' i (v, z) ⟨hv, hz⟩⟩⟩
  · exact image_subset_iff.1 (hJ₁ ▸ hJV)

end FurtherNotions.PointAction
