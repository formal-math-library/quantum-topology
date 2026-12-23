/-
Signs of closed curves for the lifts of two bifold bundles.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.TwinValues
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.BundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.FrameSigns

/-!
# Signs of closed curves for two lifts

Let two bifold bundles have lifts over a part of a three-dimensional bifold, and let their bundles
of quaternion algebras be isomorphic over the orbifold.  The transports of two connections which the
isomorphism exchanges differ by signs of the closed curves.

## Main definition

* `FurtherProofs.Orbifold.TwinData.twist`: the function for other signs.

## Main result

* `FurtherProofs.Orbifold.Official.exists_isSign_map`: the signs.
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonWeb TopologicalSpace
open FurtherProofs.InstantonKnot (formMap)

noncomputable section

namespace FurtherProofs.Orbifold

/-- The cylinder function with the signs `ε` of the pairs. -/
def TwinData.twist {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {R : Set M} (D : TwinData R) (ε : Fin D.l → ℝ) : TwinData R where
  __ := D
  f v := D.f (ε * v)
  contDiff_f := D.contDiff_f.comp (contDiff_const.mul contDiff_id)

namespace Official

open RegularPart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [LindelofSpace M] [T2Space M] {K U w : Set M}
  {A : BifoldAtlas 3 I M K} (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {P P' : BifoldBundle A} {B B' : FrameOneForm A}
  (hB : P.IsConnection B) (hB' : P'.IsConnection B') (L : SpinLift P (U \ (K ∪ w)))
  (L' : SpinLift P' (U \ (K ∪ w)))

/-- **Two lifts** of isomorphic bundles differ by signs of the closed curves. -/
theorem exists_isSign_map {Φ : Bifold A → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {c : Bifold A → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (h : (quaternionBundle g ho hA hB).IsBundleMap (quaternionBundle g ho hA hB') (.refl _) Φ 1 c) :
    ∃ δ : (ℝ → RegularPart (𝓡 3) (Bifold A)) → ℝ,
      IsSign {z | ((toRegular A).symm z : M) ∈ U \ w} δ ∧
        ∀ {O : Opens (RegularPart (𝓡 3) (Bifold A))} {R : Set O}
          (hR : ∀ z ∈ R, ((toRegular A).symm z.1 : M) ∈ U \ w) (D : TwinData R) a b,
          (quaternionBundle g ho hA hB).IsConnection a →
            (quaternionBundle g ho hA hB').IsConnection b →
              (∀ x, a x = formMap 1 (Φ x).symm (b x) + c x) →
                (D.datum g ho hA hR).eval L' (B' + ofForm g hA P' b) =
                  ((D.twist fun k => δ fun τ => (D.tori.q (D.pair (k, 1)) τ 0).1).datum
                    g ho hA hR).eval L (B + ofForm g hA P a) := by
  obtain ⟨κ, G, hG, h1⟩ := exists_unitFrames_twin g ho hA hB L
  obtain ⟨κ', G', hG', h1'⟩ := exists_unitFrames_twin g ho hA hB' L'
  have h0 := (quaternionBundle g ho hA hB).toMetricBundle.isIdentification_refl
  obtain ⟨δ, hδ, h2⟩ := exists_isSign_of_isBundleMap G
    (h.onRegular h0.toIsIdentification.isPositive) rfl G'
      (R := {z | ((toRegular A).symm z : M) ∈ U \ w}) fun z hz => ⟨hG z hz, hG' z hz⟩
  refine ⟨δ, hδ, fun {O R} hR D a b ha hb hab => ?_⟩
  obtain ⟨ε, hε⟩ : ∃ ε : Fin D.l → ℝ, ε = fun k => δ fun τ => (D.tori.q (D.pair (k, 1)) τ 0).1 :=
    ⟨_, rfl⟩
  rw [← hε]
  refine MeasureTheory.integral_congr_ae (.of_forall fun y => ?_)
  rcases lt_or_ge ‖y‖ 1 with hy | hy
  · refine congrArg (· * D.tori.μ y) ?_
    rcases Nat.eq_zero_or_pos D.tori.l with hl | hl
    · have h3 : IsEmpty (Fin D.tori.l) := hl ▸ Fin.isEmpty'
      have : IsEmpty (Fin (D.datum g ho hA hR).l) := h3
      have : IsEmpty (Fin ((D.twist ε).datum g ho hA hR).l) := h3
      have : IsEmpty (Fin D.l) := ⟨fun k => h3.elim (D.pair (k, 0))⟩
      rw [value_of_isEmpty (D.datum g ho hA hR) L' _ y 1,
        value_of_isEmpty ((D.twist ε).datum g ho hA hR) L _ y 1]
      split_ifs
      exacts [congrArg D.f (Subsingleton.elim _ _), rfl]
    · obtain ⟨V', m', hm', h3⟩ := h1' hR D hl hb hy
      obtain ⟨V, m, hm, h4⟩ := h1 hR (D.twist ε) hl ha hy
      rw [show (fun z : RegularPart (𝓡 3) (Bifold A) => a z.1) =
        fun z => formMap 1 (Φ z.1).symm (b z.1) + c z.1 from funext fun z => hab z.1] at hm
      obtain ⟨q, hq, h5⟩ := h2 (A := fun z => b z.1) (c := fun j t => (D.tori.q j t y).1)
        (s := {j | (D.pair.symm j).2 = 1}) (fun j hj => range_subset_iff.2 fun t => by
          obtain ⟨⟨k, i⟩, rfl⟩ := D.pair.surjective j
          obtain rfl : i = 1 := by simpa using hj
          exact hR _ (D.mem_q k t y hy.le)) hm hm'
      refine h3.trans ((congrArg D.f (funext fun k => ?_)).trans h4.symm)
      have h6 := hδ.apply_eq_core (q := fun t y => (D.tori.q (D.pair (k, 1)) t y).1)
        (contMDiff_subtype_val.comp (D.tori.contMDiff_q _))
          (fun y => congrArg Subtype.val (D.tori.periodic_q _ y).eq)
            (fun t y hy => hR _ (D.mem_q k t y hy)) hy.le
      have h7 : D.pair (k, 1) ∈ {j | (D.pair.symm j).2 = 1} := by simp
      have h8 := twin_eq_mul hq (m := fun i => m (D.pair (k, i)))
        (m' := fun i => m' (D.pair (k, i))) (hm.norm_eq_one _) (hm'.norm_eq_one _)
          (h5 (D.pair (k, 0))).1 ((h5 (D.pair (k, 1))).2 h7)
      rw [h6] at h8
      exact h8.trans (congrArg (· * _) (congrFun hε k).symm)
  · obtain ⟨r, hr, h2⟩ := D.tori.support_μ
    have h3 : D.tori.μ y = 0 := h2 y (hr.le.trans hy)
    show _ * D.tori.μ y = _ * D.tori.μ y
    rw [h3, mul_zero, mul_zero]

end Official

end FurtherProofs.Orbifold
