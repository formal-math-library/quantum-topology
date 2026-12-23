/-
Integral combinations of 3-manifolds with tangles that pair to zero with the turnbacks.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.CylinderAbsorption
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.SideTangles
import Canon.Lemmas.FurtherTheorems.IntegralForm.Proofs.IdempotentCoefficients
import Canon.Lemmas.FurtherTheorems.IntegralForm.Proofs.Pairing
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.OddSticks

/-!
# Lifts of the vectors of 3-manifolds with tangles

A 3-manifold with a tangle is continued behind its boundary by flat pictures of matchings of the
strands of each banded point with themselves.  All but the straight pictures turn back, so a
combination of these continuations whose straight one has coefficient one has the vector of the
3-manifold.  If the combination of the matchings of each point is killed by the turnbacks at that
point, then the combination of the continuations pairs to zero with all turnbacks.

## Main results

* `FurtherTheorems.IntegralForm.exists_lift_of_pictures`
-/

open BordismB Function WRT
open WRT.PointStateSpace (mkLinear mkLinear_single)
open Canon (PlanarMatching)
open CategoryTheory (eqToHom)
open scoped CategoryTheory
open GilmerMasbaum
open WRT.PointFilling (Test testValue testEval)

noncomputable section

namespace FurtherTheorems.IntegralForm

/-- A sum over families vanishes if the partial sums over one place vanish. -/
theorem sum_prod_mul_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (f : ∀ i, α i → ℂ) (g : (∀ i, α i) → ℂ) (i : ι)
    (h : ∀ v, ∑ x, f i x * g (update v i x) = 0) : ∑ v, (∏ l, f l (v l)) * g v = 0 := by
  have h1 : ∀ v : ∀ i, α i, ∑ x, (∏ l, f l (update v i x l)) * g (update v i x) = 0 := fun v => by
    rw [← mul_zero (∏ l ∈ Finset.univ.erase i, f l (v l)), ← h v, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), update_self,
      Finset.prod_congr rfl fun l hl => by rw [update_of_ne (Finset.ne_of_mem_erase hl)]]
    ring
  have h2 : ∑ q : (∀ i, α i) × α i, (∏ l, f l (q.1 l)) * g q.1 = 0 := by
    have h3 : ∑ q : (∀ i, α i) × α i,
        (∏ l, f l (update q.1 i q.2 l)) * g (update q.1 i q.2) = 0 :=
      (Fintype.sum_prod_type _).trans (Finset.sum_eq_zero fun v _ => h1 v)
    refine Eq.trans ?_ h3
    exact Finset.sum_nbij' (fun q => (update q.1 i q.2, q.1 i)) (fun q => (update q.1 i q.2, q.1 i))
      (by simp) (by simp) (by simp) (by simp) (by simp)
  rcases isEmpty_or_nonempty (α i) with hα | hα
  · exact Finset.sum_eq_zero fun v _ => (hα.false (v i)).elim
  · rw [Fintype.sum_prod_type_right] at h2
    simpa [Fintype.card_ne_zero] using h2

variable {p : ℕ} {A : ℂˣ} {S : ExtendedSurface} {P : BandedPoints S}

section Lift

variable {θ : ℝ → ℝ} (hθ : IsPictureLevels θ 1)
  {W : ∀ l, PlanarMatching (P.colour l) (P.colour l) → Set (ℝ × ℝ)}
  {N M : ∀ l, PlanarMatching (P.colour l) (P.colour l) → ℕ}
  {b : ∀ l v, Fin (N l v) → ℝ × ℝ → ℝ × ℝ} {a : ∀ l v, Fin (M l v) → ℝ × ℝ → ℝ × ℝ}
  (hS : ∀ l v, IsStick (P.colour l) v (W l v) (b l v) (a l v))
  (F : PointFilling P) {X : ExtendedBordismB F.1.1 S}
  {j₁ : F.2.1.toBordismB.carrier → X.toBordismB.carrier}
  {j₂ : (cylinder S.surface).carrier → X.toBordismB.carrier}
  (hj : F.2.1.IsGluing (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian)
    X j₁ j₂)

/-- A 3-manifold with a tangle, continued behind its boundary by the pictures of matchings of the
strands of the banded points. -/
def continued (v : ∀ l, PlanarMatching (P.colour l) (P.colour l)) : PointFilling P :=
  ⟨F.1, X, _, isTangle_union_pictures P (θ := fun _ => θ) (fun _ => hθ) P.colour P.colour
    (fun l => (hS l (v l)).1) F X hj⟩

include hθ hS hj

/-- The straight pictures do not change the vector. -/
theorem mk_continued_id (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) :
    PointStateSpace.mk p A (continued hθ hS F hj fun l => PlanarMatching.id (P.colour l)) =
      PointStateSpace.mk p A F := by
  refine PointFilling.mk_cylinder_eq hp hA F hj (continued hθ hS F hj _).2.2.2 ?_
  show _ ∪ _ = _ ∪ _
  rw [← iUnion_straightPictures P (θ := fun _ => θ) fun _ => hθ]
  exact congrArg (fun Y => _ ∪ j₂ '' Y) (Set.iUnion_congr fun l => congrArg _ ((hS l _).2.1 rfl))

/-- Pictures which are not all straight have no vector. -/
theorem mk_continued_eq_zero (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    {v : ∀ l, PlanarMatching (P.colour l) (P.colour l)}
    (hv : v ≠ fun l => PlanarMatching.id (P.colour l)) :
    PointStateSpace.mk p A (continued hθ hS F hj v) = 0 := by
  obtain ⟨i, hi⟩ := ne_iff.1 hv
  obtain ⟨k, k', hk, hc, hU⟩ := (hS i (v i)).2.2 hi
  exact mk_pictures_eq_zero hp hA (θ := fun _ => θ) (fun _ => hθ) (fun l => (hS l (v l)).1) hk
    (by constructor <;> norm_num) hU hc hj (continued hθ hS F hj v).2.2.2 rfl

/-- **Integral lifts.**  If the continuations of a 3-manifold with a tangle by the pictures of
matchings satisfy, paired with a turnback, the relations of the matchings with a cap, then the
vector of the 3-manifold is the vector of an integral combination of them which pairs to zero with
all turnbacks. -/
theorem exists_lift_of_pictures (hp : p.Prime) (hodd : Odd p)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (hP : ∀ i, P.colour i + 2 ≤ p) {δ : ℂ}
    (hδ : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)
    (hkill : ∀ T : PointFilling P, T.HasTurnback → ∃ i,
      ∀ f : PlanarMatching (P.colour i) (P.colour i) → ℂ, (∀ D, f D.reflect = f D) →
        (∀ (m : ℕ) (h : P.colour i = m + 2) (q : Fin (m + 1)),
          (∑ D, f D • Canon.TL.diagram δ D) ≫ eqToHom (congrArg (Canon.TLCat.of δ) h) ≫
            Canon.TL.diagram δ (PlanarMatching.capAt q) = 0) →
        ∀ v, ∑ D, f D *
          testValue p A (reversedTest (continued hθ hS F hj (update v i D))) T = 0) :
    ∃ x ∈ lifts p A P, mkLinear p A P x = PointStateSpace.mk p A F ∧
      ∀ G ∈ x.support, x G ∈ integralRing p A ∧ ∃ v, G = continued hθ hS F hj v := by
  classical
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    obtain ⟨k, rfl⟩ := hodd
    omega
  choose f hf1 hfO hfr hfs hfc using fun i => exists_idempotent_coefficients hp hodd hA hδ (hP i)
  let H := fun v => continued hθ hS F hj v
  let c : (∀ l, PlanarMatching (P.colour l) (P.colour l)) → ℂ := fun v => ∏ l, f l (v l)
  have hc : ∀ v, starRingEnd ℂ (c v) = c v := fun v => by
    simp only [c, map_prod, hfr]
  refine ⟨∑ v, Finsupp.single (H v) (c v), fun T hT => ?_, ?_, fun G hG => ⟨?_, ?_⟩⟩
  · obtain ⟨i, hi⟩ := hkill T hT
    have h := sum_prod_mul_eq_zero f (fun v => testValue p A (reversedTest (H v)) T) i
      (hi (f i) (hfs i) (hfc i))
    rw [pairWith_single, one_mul, ← Finsupp.sum_finsetSum_index
      (fun _ => by rw [map_zero, zero_mul]) fun _ _ _ => by rw [map_add, add_mul]]
    refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) h
    rw [Finsupp.sum_single_index (by rw [map_zero, zero_mul]), hc]
  · rw [map_sum]
    simp only [mkLinear_single]
    rw [Finset.sum_eq_single (fun l => PlanarMatching.id (P.colour l))
      (fun v _ hv => by rw [mk_continued_eq_zero hθ hS F hj hp3 hA hv, smul_zero])
      fun h => absurd (Finset.mem_univ _) h, mk_continued_id hθ hS F hj hp3 hA]
    simp only [c, hf1, Finset.prod_const_one, one_smul]
  · rw [Finsupp.finsetSum_apply]
    refine Subring.sum_mem _ fun v _ => ?_
    rw [Finsupp.single_apply]
    split_ifs
    exacts [Subring.prod_mem _ fun l _ => hfO l _, zero_mem _]
  · by_contra hne
    push Not at hne
    refine Finsupp.mem_support_iff.1 hG ?_
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun v _ => Finsupp.single_eq_of_ne (hne v)

end Lift

end FurtherTheorems.IntegralForm

end
