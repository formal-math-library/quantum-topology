/-
The linear map of a framed link that is cut into an upper and a lower half.
-/
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.SplitMaps
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.StackedTurnback
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.WideTurnback

/-!
# Framed links made of two halves

A framed link of the cylinder over a surface, beside the straight strands of banded points, is cut
into a lower half, straight strips and an upper half.  So its linear map is a composite.  With
weighted rings round the strands and the strips in the middle it factors through the surface without
points.

## Main results

* `FurtherNotions.PointAction.throughMap_halves`: the composite.
* `FurtherNotions.PointAction.exists_halfMaps`: the factorisation.
-/

noncomputable section

open BordismB hiding cylinder
open Function Manifold Metric Set
open Canon (PlanarMatching)
open Canon.PlanarMatching (rowMap)
open Canon.Skein.Encircling (rootPoly)
open Canon.TL (gramMatrix)
open Skein (FramedLink cableStrand)
open GilmerMasbaum
open WRT (BandedPoints PointFilling)
open FurtherNotions.QuantumAction (cylinder squeeze)
open scoped Manifold ContDiff

namespace FurtherNotions.PointAction

/-- A union of sets over the three parts of a space, to which the points over a set are added. -/
theorem union_halves {C X : Type*} {pt : C → X} {κ κ' ν ν' : C → C}
    (hκ : ∀ w, (∃ u, κ u = w) ∨ ∃ u, κ' u = w) (hν : ∀ w, (∃ u, ν' u = w) ∨ ∃ u, ν u = w)
    (hpt : ∀ w, pt (κ w) = pt w ∧ pt (κ' w) = pt w ∧ pt (ν w) = pt w ∧ pt (ν' w) = pt w)
    (D : Set X) (L U V Q : Set C) :
    κ '' L ∪ κ' '' (ν' '' (V ∪ Q) ∪ ν '' U) ∪ pt ⁻¹' D =
      κ '' (pt ⁻¹' D ∪ L) ∪ κ' '' (ν' '' (V ∪ (pt ⁻¹' D ∪ Q)) ∪ ν '' (pt ⁻¹' D ∪ U)) := by
  have hD : κ '' (pt ⁻¹' D) ∪ κ' '' (ν' '' (pt ⁻¹' D) ∪ ν '' (pt ⁻¹' D)) = pt ⁻¹' D := by
    ext w
    simp only [mem_union, mem_image, mem_preimage]
    constructor
    · rintro (⟨w, hw, rfl⟩ | ⟨_, ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩, rfl⟩)
      · rwa [(hpt w).1]
      · rwa [(hpt _).2.1, (hpt w).2.2.2]
      · rwa [(hpt _).2.1, (hpt w).2.2.1]
    · intro hw
      rcases hκ w with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · exact Or.inl ⟨u, by rwa [(hpt u).1] at hw, rfl⟩
      · rw [(hpt u).2.1] at hw
        refine Or.inr ⟨u, ?_, rfl⟩
        rcases hν u with ⟨v, rfl⟩ | ⟨v, rfl⟩
        · exact Or.inl ⟨v, by rwa [(hpt v).2.2.2] at hw, rfl⟩
        · exact Or.inr ⟨v, by rwa [(hpt v).2.2.1] at hw, rfl⟩
  nth_rw 1 [← hD]
  simp only [image_union]
  ac_rfl

variable {S : ExtendedSurface} {P Q W : BandedPoints S} {p : ℕ} {A : ℂˣ}

/-- The straight strands of `P` beside a lower half link. -/
theorem IsJoin.isThrough_strands_union (h : IsJoin P Q W)
    {L : Set (cylinder S).toBordismB.carrier}
    (hL : IsThrough (BandedPoints.empty S) Q (cylinder S).toBordismB L)
    (hLP : ∀ w ∈ L, (cylinderDiffeomorph S.surface w).2 ∉ intervalSet P) :
    IsThrough P W (cylinder S).toBordismB (P.strands ∪ L) :=
  (isJoin_empty P).isThrough_union h (isThrough_strands P) hL
    (disjoint_left.2 fun w hw hw' => hLP w hw' (cableSet_subset_intervalSet P hw))

/-- The straight strands of `P` beside an upper half link. -/
theorem IsJoin.isThrough_strands_union' (h : IsJoin P Q W)
    {U : Set (cylinder S).toBordismB.carrier}
    (hU : IsThrough Q (BandedPoints.empty S) (cylinder S).toBordismB U)
    (hUP : ∀ w ∈ U, (cylinderDiffeomorph S.surface w).2 ∉ intervalSet P) :
    IsThrough W P (cylinder S).toBordismB (P.strands ∪ U) :=
  h.isThrough_union (isJoin_empty P) (isThrough_strands P) hU
    (disjoint_left.2 fun w hw hw' => hUP w hw' (cableSet_subset_intervalSet P hw))

/-- **A framed link made of two halves** beside the straight strands acts by a composite. -/
theorem throughMap_halves (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (h : IsJoin P Q W)
    {κ κ' ν ν' : (cylinder S).toBordismB.carrier → (cylinder S).toBordismB.carrier}
    (hκ : (cylinder S).IsGluing (cylinder S) (cylinder S) κ κ')
    (hν : (cylinder S).IsGluing (cylinder S) (cylinder S) ν' ν)
    (hpt : ∀ w, (cylinderDiffeomorph S.surface (κ w)).2 = (cylinderDiffeomorph S.surface w).2 ∧
      (cylinderDiffeomorph S.surface (κ' w)).2 = (cylinderDiffeomorph S.surface w).2 ∧
      (cylinderDiffeomorph S.surface (ν w)).2 = (cylinderDiffeomorph S.surface w).2 ∧
      (cylinderDiffeomorph S.surface (ν' w)).2 = (cylinderDiffeomorph S.surface w).2)
    {L U V X : Set (cylinder S).toBordismB.carrier}
    (hL : IsThrough P W (cylinder S).toBordismB (P.strands ∪ L))
    (hU : IsThrough W P (cylinder S).toBordismB (P.strands ∪ U))
    (hV : IsThrough W W (cylinder S).toBordismB (V ∪ W.strands))
    (hX : IsThrough P P (cylinder S).toBordismB X)
    (hset : X = κ '' L ∪ κ' '' (ν' '' (V ∪ Q.strands) ∪ ν '' U) ∪ P.strands) :
    throughMap hp hA hX = throughMap hp hA hU ∘ₗ throughMap hp hA hV ∘ₗ throughMap hp hA hL := by
  have h1 := hV.union hν.1 hU
  rw [throughMap_comp hp hA hκ hL h1 hX ?_, throughMap_comp hp hA hν hV hU h1 rfl,
    LinearMap.comp_assoc]
  have hW : W.strands = P.strands ∪ Q.strands := by
    ext w
    show _ ∈ W.cableSet ↔ _ ∈ P.cableSet ∨ _ ∈ Q.cableSet
    rw [h.cableSet_eq, mem_union]
  refine hset.trans ((union_halves hκ.1.exists_eq hν.1.exists_eq hpt P.cableSet L U V
    Q.strands).trans ?_)
  rw [hW]
  rfl

/-- A linear map after a double sum of composites through one map. -/
theorem comp_sum_comp {K V V' H W₀ W : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    [AddCommGroup V'] [Module K V'] [AddCommGroup H] [Module K H] [AddCommGroup W₀] [Module K W₀]
    [AddCommGroup W] [Module K W] {ι κ : Type*} [Fintype ι] [Fintype κ] (f : V →ₗ[K] V')
    (g : ι → H →ₗ[K] V) (Z : W₀ →ₗ[K] H) (d : κ → W →ₗ[K] W₀) (c : ι → κ → K) :
    f ∘ₗ ∑ m, ∑ m', c m m' • g m ∘ₗ Z ∘ₗ d m' = ∑ m, (f ∘ₗ g m) ∘ₗ Z ∘ₗ ∑ m', c m m' • d m' := by
  ext x
  simp [LinearMap.sum_apply]

/-- **Weighted rings under an upper half link.**  Let wide intervals carry the strands of the banded
points `P` and as many further strands.  Weighted rings round all these strands, with a framed link
`K` beside them, are followed by the straight strands of `P` and an upper half link `U` that ends
at the further strands.  On the vector space of `P` this factors through the surface without points,
by two linear maps which depend on neither `K` nor `U`: all planar matchings but one turn back
between two strands of `P`. -/
theorem exists_halfMaps (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    {F : Fin P.count → EuclideanSpace ℝ (Fin 2) → S.surface.carrier}
    (hF : ∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (F i)) (hFi : ∀ i, Injective (F i))
    (hFd : Pairwise fun i j => Disjoint (range (F i)) (range (F j)))
    (hFo : ∀ i, (Manifold.Orientation.euclidean 2).Preserves S.surface.orientation (F i))
    (hFP : ∀ i (k k' : Fin (P.colour i)), ∀ u ∈ Icc (cableStrand _ k (-1)) (cableStrand _ k' 1),
      F i !₂[(1 + u) * (P.colour i / (P.colour i + P.colour i : ℕ)) - 1, 0] = P.interval i u)
    {w : EuclideanSpace ℝ (Fin 2)} (hw : w = !₂[1, 0]) (hw0 : w ≠ 0)
    {q : Polynomial ℂ} (hq : ∀ i, rootPoly A (P.colour i + P.colour i) ∣ q)
    (hdet : ∀ i, IsUnit (gramMatrix (-((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2))
      (P.colour i + P.colour i)).det)
    {r : ℝ} (hr : 0 < r) {T : ℕ → Finset ℝ} (hTc : ∀ j ≤ q.natDegree, (T j).card = j)
    (hT : ∀ j ≤ q.natDegree, (T j : Set ℝ).Pairwise fun s t => 2 * r < |s - t|)
    (hT1 : ∀ j ≤ q.natDegree, ∀ t ∈ T j, |t| + r ≤ 1) (hW : W = segmentPoints hF hFi hFd 0 hw0
      fun i => P.colour i + P.colour i) :
    ∃ (u : RawSpace p A (BandedPoints.empty S) →ₗ[ℂ] RawSpace p A W)
      (l : RawSpace p A W →ₗ[ℂ] RawSpace p A (BandedPoints.empty S)),
      ∀ (K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S.surface.carrier × ℝ)),
        (∀ y ∈ K, |y.2| ≤ 1 ∧ ∀ i, y.1 ∉ F i '' closedBall 0 13) →
        ∀ (hK : IsThrough (BandedPoints.empty S) (BandedPoints.empty S) (cylinder S).toBordismB
            (squeeze S.surface '' K))
          {X : (Fin P.count → ℕ) → Set (cylinder S).toBordismB.carrier}
          (hX : ∀ k, IsThrough W W (cylinder S).toBordismB (X k)),
          (∀ k ∈ Fintype.piFinset fun _ => Finset.range (q.natDegree + 1),
            X k = squeeze S.surface '' ((K : Set _) ∪
              ⋃ i, ((F i ∘ ellipse) '' sphere 0 1) ×ˢ ⋃ t ∈ T (k i), Icc (t - r) (t + r)) ∪
                W.strands) →
          ∀ {Q : BandedPoints S}, IsJoin P Q W → ∀ {U : Set (cylinder S).toBordismB.carrier},
            IsThrough Q (BandedPoints.empty S) (cylinder S).toBordismB U →
            (∀ w ∈ U, (cylinderDiffeomorph S.surface w).2 ∉ intervalSet P) →
            ∀ hU : IsThrough W P (cylinder S).toBordismB (P.strands ∪ U),
              toState p A P ∘ₗ throughMap hp hA hU ∘ₗ
                ∑ k ∈ Fintype.piFinset fun _ => Finset.range (q.natDegree + 1),
                  (∏ i, q.coeff (k i)) • throughMap hp hA (hX k) =
              toState p A P ∘ₗ throughMap hp hA hU ∘ₗ u ∘ₗ throughMap hp hA hK ∘ₗ l := by
  subst hW
  classical
  obtain ⟨low, up, hlow, hup, hturn, h⟩ := exists_splitMaps (P := segmentPoints hF hFi hFd 0 hw0
    fun i => P.colour i + P.colour i) hp hA (fun i => (hF i).contMDiff) hFi hFo hFd
    (fun i t _ => congrArg (F i) (by subst hw; ext j; fin_cases j <;> simp)) hq hdet hr hTc hT hT1
  let l := fun m : ∀ i, PlanarMatching 0 (P.colour i + P.colour i) => ∑ m',
    (∏ i, q.eval (-((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) *
      (gramMatrix (-((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) (P.colour i + P.colour i))⁻¹
        (m i) (m' i)) • throughMap hp hA (hlow m')
  have hzero : ∀ m, (∃ i, ∃ k k' : Fin (P.colour i), (k : ℕ) + 1 = k' ∧
      rowMap (m i) (k.castAdd _) = k'.castAdd _) → ∀ {Q : BandedPoints S},
        IsJoin P Q (segmentPoints hF hFi hFd 0 hw0 fun i => P.colour i + P.colour i) →
        ∀ {U : Set (cylinder S).toBordismB.carrier},
          IsThrough Q (BandedPoints.empty S) (cylinder S).toBordismB U →
          (∀ w ∈ U, (cylinderDiffeomorph S.surface w).2 ∉ intervalSet P) →
          ∀ hU : IsThrough _ P (cylinder S).toBordismB (P.strands ∪ U),
            toState p A P ∘ₗ throughMap hp hA hU ∘ₗ throughMap hp hA (hup m) = 0 := by
    rintro m ⟨i, k, k', hk, hm⟩ Q hQ U hU' hUP hU
    obtain ⟨a, ha, hconn, hsep⟩ := hturn m i (k.castAdd _) (k'.castAdd _) hk hm
    have hbox := cylinderBox_segmentPoints hF hFi hFd hFP hw hw0 i k k' a
    rw [hbox] at hconn hsep
    exact toState_comp_turnback_eq_zero hp hA hQ (hup m) hU' hUP hU hk ha hconn hsep
  by_cases h0 : ∃ m₀ : ∀ i, PlanarMatching 0 (P.colour i + P.colour i),
      ∀ i, ∀ k k' : Fin (P.colour i), (k : ℕ) + 1 = k' → rowMap (m₀ i) (k.castAdd _) ≠ k'.castAdd _
  · obtain ⟨m₀, hm₀⟩ := h0
    refine ⟨throughMap hp hA (hup m₀), l m₀, fun K hKF hK X hX hXk Q hQ U hU' hUP hU => ?_⟩
    refine (congrArg (fun s => toState p A P ∘ₗ throughMap hp hA hU ∘ₗ s)
      (h K hKF hK hX hXk)).trans ((comp_sum_comp (toState p A P ∘ₗ throughMap hp hA hU) _ _ _
        _).trans (Fintype.sum_eq_single m₀ fun m hm => ?_))
    by_cases hm' : ∃ i, ∃ k k' : Fin (P.colour i), (k : ℕ) + 1 = k' ∧
        rowMap (m i) (k.castAdd _) = k'.castAdd _
    · exact (congrArg (· ∘ₗ _) (hzero m hm' hQ hU' hUP hU)).trans (LinearMap.zero_comp _)
    · push Not at hm'
      exact (hm (funext fun i => eq_of_forall_rowMap_ne (hm' i) (hm₀ i))).elim
  · push Not at h0
    refine ⟨0, 0, fun K hKF hK X hX hXk Q hQ U hU' hUP hU => ?_⟩
    refine (congrArg (fun s => toState p A P ∘ₗ throughMap hp hA hU ∘ₗ s)
      (h K hKF hK hX hXk)).trans ((comp_sum_comp (toState p A P ∘ₗ throughMap hp hA hU) _ _ _
        _).trans ((Finset.sum_eq_zero fun m _ => ?_).trans ?_))
    · exact (congrArg (· ∘ₗ _) (hzero m (h0 m) hQ hU' hUP hU)).trans (LinearMap.zero_comp _)
    · ext x
      simp

end FurtherNotions.PointAction

end
