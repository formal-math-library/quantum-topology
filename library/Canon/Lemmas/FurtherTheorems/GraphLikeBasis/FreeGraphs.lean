/-
Coordinates of coloured graphs in a piece of the 3-sphere.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.FlatLinks
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.FlatPresentation
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.FreeVectors
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.NoCircles
import Canon.Lemmas.Skein.BandGerm
import Canon.Lemmas.TemperleyLieb.JonesWenzlTwoSum

/-!
# Coordinates of coloured graphs

At `p = 4` and `A = exp (π i / 3)` the links in a piece of the 3-sphere have coordinates, and the
Jones–Wenzl elements on at most two strands have the coefficients `1` and `-1`.  So the coordinates
of a coloured graph are integers, and `1` at the link of its cables if this link is thin enough to
be none of the others.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_thinner`: a framed link has infinitely many thinner ones.
* `FurtherTheorems.GraphLikeBasis.exists_int_apply_sum`: the coordinates of coloured graphs.
* `FurtherTheorems.GraphLikeBasis.exists_apply_eq_one`: a coloured graph with the coordinate one.
-/

open scoped Manifold ContDiff
open BordismB WRT Set Skein TemperleyLiebB

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {S : ExtendedSurface} {H : ExtendedBordismB ExtendedSurface.empty S}

/-- **Thinner links.**  A framed link that is not empty has infinitely many thinner ones round the
same centre lines. -/
theorem exists_thinner {T K : Set H.toBordismB.carrier} (h : IsRelFramingOf (𝓡∂ (2 + 1)) univ
      (fun j t => H.toBordismB.outCollar
        (Manifold.halfLineMk 0, (BandedPoints.empty S).cable j t)) T K) (hT : T.Nonempty)
    {s : Set (Set H.toBordismB.carrier)} (hs : s.Finite) :
    ∃ T' ∉ s, T' ⊆ T ∧ (BandedPoints.empty S).IsTangle H.toBordismB.outCollar T' ∧
      IsRelFramingOf (𝓡∂ (2 + 1)) univ (fun j t => H.toBordismB.outCollar
        (Manifold.halfLineMk 0, (BandedPoints.empty S).cable j t)) T' K := by
  obtain ⟨-, n, m, b, a, hb, rfl, rfl⟩ := h
  have hi := FlatLinks.isEmpty_fin_strandCount (S := S)
  have hm : IsEmpty (Fin m) := ⟨fun j => (hb.2.2.2.2.2.2.2.1 j).elim fun i _ => hi.elim i⟩
  have ha : arcSet a = ∅ := eq_empty_of_forall_notMem fun x ⟨j, _⟩ => hm.elim j
  rw [ha, union_empty] at hT ⊢
  obtain ⟨-, i, -⟩ := hT
  have hmem : ∀ {w : ℝ}, w ∈ Ioc 0 1 → ∀ {t : ℝ}, |t| ≤ 1 → |w * t| ≤ 1 := fun {w} hw {t} ht => by
    rw [abs_mul, abs_of_pos hw.1]
    exact (mul_le_of_le_one_right hw.1.le ht).trans hw.2
  have hinj : InjOn (fun w : ℝ => bandSet (thinBand w b)) (Ioc 0 1) := by
    have key : ∀ w ∈ Ioc (0 : ℝ) 1, ∀ w' ∈ Ioc (0 : ℝ) 1,
        bandSet (thinBand w b) = bandSet (thinBand w' b) → w ≤ w' := fun w hw w' hw' h => by
      obtain ⟨j, s, t, ht, he⟩ := h.subset ⟨i, 0, 1, abs_one.le, rfl⟩
      rw [thinBand_apply, thinBand_apply, mul_one] at he
      obtain ⟨-, h', -⟩ := hb.1.2.2.2.1 _ _ _ _ _ _ (hmem hw' ht)
        ((abs_of_pos hw.1).trans_le hw.2) he
      rw [← h']
      exact mul_le_of_le_one_right hw'.1.le ((le_abs_self t).trans ht)
    exact fun w hw w' hw' h => (key w hw w' hw' h).antisymm (key w' hw' w hw h.symm)
  obtain ⟨T', ⟨w, hw, rfl⟩, hT'⟩ := (((Ioc_infinite one_pos).image hinj).sdiff hs).nonempty
  have hb' := hb.1.thinBand hw.1 hw.2
  have hp : IsRelLinkParam (𝓡∂ (2 + 1)) univ (fun j t => H.toBordismB.outCollar
      (Manifold.halfLineMk 0, (BandedPoints.empty S).cable j t)) (thinBand w b) a :=
    ⟨hb', fun _ _ _ _ => by simp, fun j => hm.elim j, fun j => hm.elim j, fun j => hm.elim j,
      fun _ j => hm.elim j, fun j => hm.elim j, fun j => hm.elim j, fun i => hi.elim i⟩
  have he : bandSet (thinBand w b) = bandSet (thinBand w b) ∪ arcSet a := by rw [ha, union_empty]
  refine ⟨_, hT', ?_, (PointStateSpace.isTangle_empty_outCollar_iff H _).2
    ⟨⟨_, n, _, hb', rfl⟩, rfl⟩, ⟨n, m, _, a, ⟨⟨fun _ => 1, fun _ => abs_one, by simpa using hp⟩,
      fun j => hm.elim j⟩, he⟩, n, m, _, a, hp, he, ?_⟩
  · rintro _ ⟨j, s, t, ht, rfl⟩
    exact ⟨j, s, w * t, hmem hw ht, (thinBand_apply w b j s t).symm⟩
  · simp only [thinBand_apply, mul_zero]

variable {A : ℂˣ} (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 3))
include hA

/-- The number `1 - A²` is not real. -/
theorem one_sub_sq_ne_ofReal (r : ℝ) : 1 - (A : ℂ) ^ 2 ≠ r := by
  intro h
  have h1 := (constants_four hA).1
  have h2 : (A : ℂ) = (2 - r : ℝ) := by
    push_cast
    linear_combination -h - (A : ℂ) * h1 + A.mul_inv
  rw [h2] at h
  have h3 : 1 - (2 - r) ^ 2 = r := by exact_mod_cast h
  nlinarith [sq_nonneg (2 * r - 3)]

/-- The coefficients of Jones–Wenzl elements on at most two strands are `1` and `-1`. -/
theorem repr_jonesWenzl_four {n : ℕ} (hn : n ≤ 2) (D : Diagram n n) :
    (TL.basis ℂ (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) n).repr (jonesWenzl ℂ _ n) D =
      if D = Diagram.id n then 1 else -1 := by
  have h1 := (constants_four hA).1
  have hδ : -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 = 1 := by
    linear_combination -((A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ) + 1) * h1 + 2 * A.mul_inv
  rcases hn.lt_or_eq with h | rfl
  · have := FurtherTheory.subsingleton_diagram (Nat.lt_succ_iff.1 h)
    rw [FurtherTheory.repr_jonesWenzl_le_one _ (Nat.lt_succ_iff.1 h),
      if_pos (Subsingleton.elim _ _)]
  · rw [repr_jonesWenzl_two, hδ, Ring.inverse_one]

variable {nE : ℕ} {σ : Fin nE → ℕ} (hσ : ∀ e, σ e ≤ 2)
include hσ

/-- **Coordinates of coloured graphs.**  They are integers if those of all diagrams are. -/
theorem exists_int_apply_sum {V : Type*} [AddCommGroup V] [Module ℂ V] (φ : V →ₗ[ℂ] ℂ)
    {w : (∀ e, Diagram (σ e) (σ e)) → V} (hw : ∀ D, ∃ n : ℤ, φ (w D) = n) :
    ∃ n : ℤ, φ (∑ D, (∏ e, (TL.basis ℂ (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) (σ e)).repr
      (jonesWenzl ℂ _ (σ e)) (D e)) • w D) = n := by
  choose n hn using hw
  refine ⟨∑ D, (∏ e, if D e = Diagram.id (σ e) then 1 else -1) * n D, ?_⟩
  simp only [map_sum, map_smul, smul_eq_mul, hn, repr_jonesWenzl_four hA (hσ _)]
  push_cast
  rfl

/-- **A coordinate which is one.**  Some functional is zero or one on every link in a piece of the
3-sphere and one on a vector of the coloured graph. -/
theorem exists_apply_eq_one {N : ExtendedBordismB S ExtendedSurface.empty}
    {j₁ : H.toBordismB.carrier → (BordismB.sphere 2).carrier}
    {j₂ : N.toBordismB.carrier → (BordismB.sphere 2).carrier}
    (hG : H.IsGluing N ⟨BordismB.sphere 2, 0⟩ j₁ j₂) {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] {nV : ℕ}
    {G : StripGraph F nV nE}
    {κ : H.toBordismB.carrier → F × ℝ} {e : Fin nE} (he : 0 < σ e)
    (hw : ∀ D, ∃ w : PointStateSpace 4 A (.empty S), IsFlatVector G
      (Fin.elim0 : Fin 0 → Fin nE) H κ σ D (∅ : Finset (Σ _ : Fin 0, Fin 0)) w) :
    ∃ φ : PointStateSpace 4 A (.empty S) →ₗ[ℂ] ℂ,
      (∀ T hT, φ (.mk 4 A ⟨⟨ExtendedSurface.empty, inferInstance⟩, H, T, hT⟩) = 0 ∨
        φ (.mk 4 A ⟨⟨ExtendedSurface.empty, inferInstance⟩, H, T, hT⟩) = 1) ∧
      ∃ u, IsFlatGraphVector G (Fin.elim0 : Fin 0 → Fin nE) H κ σ u ∧ φ u = 1 := by
  classical
  choose w₀ hw using hw
  choose C Z l T K hT hC hZ hl hK hKκ hTκ hmk using hw
  let D₀ : ∀ e, Diagram (σ e) (σ e) := fun e => Diagram.id (σ e)
  have hne : (T D₀).Nonempty := by
    refine (FlatLinks.nonempty_iff_of_isRelFramingOf (hK D₀)).2
      ((image_nonempty (f := κ)).1 ?_)
    rw [hKκ]
    exact ((FlatLinks.nonempty_of_isTangleState he (hC D₀)).prod (singleton_nonempty 0)).inl
  obtain ⟨T', hT', hsub, htan, hfr⟩ := exists_thinner (hK D₀) hne (finite_range T)
  obtain ⟨φ, hφ, hφ'⟩ := exists_coordinate_sphere hA hG htan
  refine ⟨φ, fun T'' hT'' => ?_, relLollipopFactor G (Fin.elim0 : Fin 0 → Fin nE) A σ •
    ∑ D, (∏ e, (TL.basis ℂ (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) (σ e)).repr
      (jonesWenzl ℂ _ (σ e)) (D e)) • Function.update w₀ D₀
        (PointStateSpace.mk 4 A ⟨⟨ExtendedSurface.empty, inferInstance⟩, H, T', htan⟩) D, ?_, ?_⟩
  · rcases eq_or_ne T'' T' with rfl | h'
    exacts [Or.inr hφ, Or.inl (hφ' _ _ h')]
  · apply (exists_sum_iff (fun i => i.elim0)
      (fun σ' D _ s (w : PointStateSpace 4 A (.empty S)) =>
        IsFlatVector G (Fin.elim0 : Fin 0 → Fin nE) H κ σ' D s w) _ _ _ _).2
    refine ⟨Function.update w₀ D₀
        (PointStateSpace.mk 4 A ⟨⟨ExtendedSurface.empty, inferInstance⟩, H, T', htan⟩),
        fun D => ?_, rfl⟩
    rcases eq_or_ne D D₀ with rfl | hD
    · rw [Function.update_self]
      exact ⟨_, _, _, T', _, htan, hC D₀, hZ D₀, hl D₀, hfr, hKκ D₀,
        (image_mono hsub).trans (hTκ D₀), rfl⟩
    · rw [Function.update_of_ne hD]
      exact ⟨_, _, _, _, _, hT D, hC D, hZ D, hl D, hK D, hKκ D, hTκ D, hmk D⟩
  · rw [show relLollipopFactor G (Fin.elim0 : Fin 0 → Fin nE) A σ = 1 by simp [relLollipopFactor],
      one_smul, map_sum, Finset.sum_eq_single D₀ (fun D _ hD => by
        rw [Function.update_of_ne hD, ← hmk, map_smul,
          hφ' _ _ fun h => hT' (h ▸ mem_range_self D), smul_zero])
      (fun h => absurd (Finset.mem_univ _) h), Function.update_self, map_smul, hφ]
    simp only [repr_jonesWenzl_four hA (hσ _)]
    simp [D₀]

end FurtherTheorems.GraphLikeBasis
