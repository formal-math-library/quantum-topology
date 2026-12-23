import Canon.AlgebraicGeometry.AffineGrassmannian.Schubert
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.Dominance
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.RootDatum
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.PolarForm
import Canon.Lemmas.LanglandsTheory.LoopPosition.Cartan

/-!
# The cell of an orbit as a family of arcs

For a dominant cocharacter `l`, an arc over affine space of dimension `⟨2ρ, l⟩`, the product over
the positive roots `α` of the root points at the polynomials of degree less than `⟨α, l⟩`, moves
`t^l` to pairwise distinct classes of the affine Grassmannian at the rational points.

## Main result

* `LanglandsTheory.LoopFamilies.exists_cellArc`: the arc.
-/

noncomputable section

universe u

open HopfAlgebra
open Multiplicative (ofAdd)
open AlgebraicGeometry (LoopGroup ArcGroup)

namespace LanglandsTheory.LoopFamilies

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (P : BorelTorus k H Λ)

/-- **The cell of an orbit**: an arc over affine space of dimension `⟨2ρ, l⟩` whose translates of
`t^l` have distinct classes at distinct rational points. -/
theorem exists_cellArc (hG : IsReductive k H) {l : Λ →+ ℤ} (hl : P.IsDominant l) :
    ∃ (d : ℕ) (a : ArcGroup k H (MvPolynomial (Fin d) k)), (d : ℤ) = l P.twoRho ∧
      ∀ z z₂ : MvPolynomial (Fin d) k →ₐ[k] k,
        (ArcGroup.toLoopGroup k H k (ArcGroup.map k H z a) * loopTranslation P l k)⁻¹ *
            (ArcGroup.toLoopGroup k H k (ArcGroup.map k H z₂ a) * loopTranslation P l k) ∈
          (ArcGroup.toLoopGroup k H k).range → z = z₂ := by
  classical
  obtain ⟨ι, _, D, b, F, htor, -, -, _, hev, hlpos, -, -, -, hpos⟩ := P.exists_cellDatum hG
  have := Fintype.ofFinite ι
  have hdom := (BorelTorus.isDominant_iff hev hpos).1 hl
  let m : ι → ℕ := fun i => if b.IsPos i then (D.P.root' i l).toNat else 0
  let e := Finite.equivFin (Σ i, Fin (m i))
  let q : ι → PowerSeries (MvPolynomial (Fin (Nat.card (Σ i, Fin (m i)))) k) := fun i =>
    ∑ j : Fin (m i), PowerSeries.C (MvPolynomial.X (e ⟨i, j⟩)) * PowerSeries.X ^ (j : ℕ)
  refine ⟨_, (D.lpos.map fun i => D.x i (q i)).prod, ?_, fun z z₂ h => ?_⟩
  · rw [← hev, BorelTorus.twoRho_eq hpos,
      finsum_mem_eq_sum_of_inter_support_eq (t := Finset.univ.filter b.IsPos) _ (by ext; simp),
      map_sum, LinearMap.sum_apply, Nat.card_sigma, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.card_fin]
    simp only [m]
    split_ifs with hi
    · exact Int.toNat_of_nonneg (b.root'_nonneg_of_isPos hdom hi)
    · rfl
  · let s : (MvPolynomial (Fin (Nat.card (Σ i, Fin (m i)))) k →ₐ[k] k) → ι → LaurentSeries k :=
      fun z i => LaurentSeries.ofPowerSeriesAlgHom k k (PowerSeries.mapAlgHom z (q i))
    have hmap : ∀ z, ArcGroup.toLoopGroup k H k
        (ArcGroup.map k H z (D.lpos.map fun i => D.x i (q i)).prod) =
          (D.lpos.map fun i => D.x i (s z i)).prod := fun z => by
      simp only [ArcGroup.toLoopGroup, ArcGroup.map, map_list_prod, List.map_map]
      exact congrArg List.prod
        (List.map_congr_left fun i _ => (congrArg _ (D.map_x _ i _)).trans (D.map_x _ i _))
    have hcoeff : ∀ z i (n : ℕ), (s z i).coeff (n : ℤ) =
        ∑ j : Fin (m i), if n = j then z (MvPolynomial.X (e ⟨i, j⟩)) else 0 := fun z i n => by
      refine (HahnSeries.ofPowerSeries_apply_coeff _ n).trans ?_
      change z (PowerSeries.coeff n (q i)) = _
      simp only [q, map_sum, PowerSeries.coeff_C_mul_X_pow, apply_ite z, map_zero]
    have hser : ∀ z, ∀ i ∈ D.lpos, ∀ j, D.P.root' i l ≤ j → (s z i).coeff j = 0 := by
      intro z i hi j hj
      have hi' := (hlpos i).1 hi
      have h0 : 0 ≤ D.P.root' i l := b.root'_nonneg_of_isPos hdom hi'
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (h0.trans hj)
      rw [hcoeff]
      refine Finset.sum_eq_zero fun p _ => if_neg fun hn => ?_
      have := p.isLt
      have : m i = (D.P.root' i l).toNat := if_pos hi'
      omega
    have ht : loopTranslation P l k = D.tpow (ofAdd l) := by
      rw [loopTranslation, cocharacterUnitPoint_eq_torusPoint P D hev htor,
        show variableUnit k = LaurentSeries.unitT k from Units.ext rfl]
      rfl
    rw [hmap, hmap, ht] at h
    have heq := D.polarForm_unique b D.lpos_nodup (fun i hi => (hlpos i).1 hi) (hser z) (hser z₂) h
    refine MvPolynomial.algHom_ext fun p => ?_
    obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective p
    have hi : i ∈ D.lpos :=
      (hlpos i).2 (by_contra fun hne => absurd j.isLt (by simp [m, hne]))
    have hj : ∀ z, (s z i).coeff ((j : ℕ) : ℤ) = z (MvPolynomial.X (e ⟨i, j⟩)) := fun z => by
      rw [hcoeff, Finset.sum_eq_single j (fun p _ hp => if_neg fun hn => hp (Fin.ext hn.symm))
        (by simp), if_pos rfl]
    rw [← hj z, ← hj z₂, heq i hi]

end LanglandsTheory.LoopFamilies
