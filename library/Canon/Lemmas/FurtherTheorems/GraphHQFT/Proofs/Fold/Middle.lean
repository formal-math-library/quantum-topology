/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cut.Degrees
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.SlitLinear
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.SplitAverage
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Exists
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Linear

/-!
# The state sum with states at the middles of arcs

In place of a splitting of the colour of every arc one can take dual bases of the morphisms to and
from the colours of all slits, with the labels at the slit.

## Main definitions

* `FurtherTheorems.GraphHQFT.ColouredCutGraph.middleWeight`: the weight.

## Main results

* `FurtherTheorems.GraphHQFT.ColouredCutGraph.sum_congr_slit`: the labels at the slits have the degrees
  of the slits.
* `FurtherTheorems.GraphHQFT.ColouredCutGraph.sum_middleWeight`: the state sum is the same.
-/

open Set CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat DefectTQFT
open FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CouponRows FieldTheoryResults.CutExterior FurtherProofs.HQFTComparison
open HQFT HQFT.StateSum TensorCat.Grading TensorCat.Grading.GCentre
open CenterInduction CategoryTheory.Semisimple CategoryTheory.PivotalCategoryB
open FieldTheoryResults.DeltaSurface (sideMiddlePoint edgeMiddle_succAbove)

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.ColouredCutGraph

attribute [local instance] leftDualPairing summandPairing

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {hγ : γ.IsGFusion k} {R : Reps k γ} [IsIdempotentComplete C]
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A} {φ : FundamentalGroup.Concat X x ≃* G}
  (P : ColouredCutGraph (Crossing.structure' hγ.anchor cr) φ)
  (p : ∀ r (hi lo : R.Label), ℕ → (P.colouring.colour r ⟶ slitObj R hi lo))
  (q : ∀ r (hi lo : R.Label), ℕ → (slitObj R hi lo ⟶ P.colouring.colour r))

/-- The slits at the middles of the arcs with the labels there. -/
def middleSlit (χ : P.space.W → R.Label) (n : P.graph.Strand → ℕ) (r : P.graph.Strand) :
    SlitMap R (P.colouring.colour r) where
  hi := χ (P.graph.slitSide r.1.1 r.1.2 true)
  lo := χ (P.graph.slitSide r.1.1 r.1.2 false)
  p := p r _ _ (n r)
  q := q r _ _ (n r)

open scoped Classical in
/-- The weight of labels and states on the sheets, summed over the states at the middles of the
arcs. -/
def middleWeight (N : P.graph.Strand → R.Label → R.Label → ℕ) (χ : P.space.W → R.Label)
    (s : P.space.W → ℕ) : k :=
  ∑ n ∈ Fintype.piFinset fun r => Finset.range (N r (χ (P.graph.slitSide r.1.1 r.1.2 true))
      (χ (P.graph.slitSide r.1.1 r.1.2 false))),
    ∏ c, pageWeight hγ cr (P.middleSlit p q χ n) (P.colouring.hom c) (P.graph.size_pos c)
      (fun b => χ ∘ P.graph.sheet c b) fun b => s ∘ P.graph.sheet c b

open scoped Classical in
/-- The weight of the sheets with splittings for all arcs. -/
theorem weight_of_cut_eq_empty (hP : P.graph.cut = ∅)
    (D : ∀ r, ColourSplit R (P.colouring.degree r) (P.colouring.colour r)) (m : P.CutSlits R)
    (χ : P.space.W → R.Label) (s : P.space.W → ℕ) :
    P.weight (fun r => D r.1) m χ s =
      ∑ κ : ∀ r, (D r).ι, P.slitWeight (fun r => splitMap (D r) (κ r)) χ s := by
  have h : ∀ r : P.graph.Strand, r.1.1 ∉ P.graph.cut := by simp [hP]
  let e : (∀ r : {r : P.graph.Strand // r.1.1 ∉ P.graph.cut}, (D r.1).ι) ≃ ∀ r, (D r).ι :=
    ⟨fun κ r => κ ⟨r, h r⟩, fun κ r => κ r.1, fun _ => rfl, fun _ => rfl⟩
  exact Fintype.sum_equiv e _ _ fun κ => congrArg (P.slitWeight · χ s)
    (funext fun r => dif_neg (h r))

open scoped Classical in
/-- **An average of splittings** gives the states at the middles of the arcs, for labels of the
degrees of the slits. -/
theorem sum_mul_weight [IsAlgClosed k] (hP : P.graph.cut = ∅) (hc : categoryDim k (R.S 1) ≠ 0)
    {N : P.graph.Strand → R.Label → R.Label → ℕ} {I : P.graph.Strand → Type}
    [∀ r, Fintype (I r)] (c : ∀ r, I r → k)
    (D : ∀ r, I r → ColourSplit R (P.colouring.degree r) (P.colouring.colour r))
    (hD : ∀ r, ∀ β : ∀ hi lo, (P.colouring.colour r ⟶ slitObj R hi lo) →ₗ[k]
        (slitObj R hi lo ⟶ P.colouring.colour r) →ₗ[k] k,
      ∑ i, c r i * ∑ l, β ((D r i).hi l) ((D r i).lo l) ((D r i).p l) ((D r i).q l) =
        (categoryDim k (R.S 1) * categoryDim k (R.S 1))⁻¹ *
          ∑ i : Fin (R.n (P.colouring.degree r)⁻¹), ∑ j : Fin (R.n 1),
            R.weight ⟨(P.colouring.degree r)⁻¹, i⟩ * R.weight ⟨1, j⟩ *
              ∑ n ∈ Finset.range (N r ⟨(P.colouring.degree r)⁻¹, i⟩ ⟨1, j⟩),
                β ⟨(P.colouring.degree r)⁻¹, i⟩ ⟨1, j⟩
                  (p r ⟨(P.colouring.degree r)⁻¹, i⟩ ⟨1, j⟩ n)
                  (q r ⟨(P.colouring.degree r)⁻¹, i⟩ ⟨1, j⟩ n))
    (m : P.CutSlits R) {χ : P.space.W → R.Label} (s : P.space.W → ℕ)
    (hhi : ∀ r : P.graph.Strand, (χ (P.graph.slitSide r.1.1 r.1.2 true)).1 =
      (P.colouring.degree r)⁻¹)
    (hlo : ∀ r : P.graph.Strand, (χ (P.graph.slitSide r.1.1 r.1.2 false)).1 = 1) :
    ∑ i : ∀ r, I r, (∏ r, c r (i r)) * P.weight (fun r => D r.1 (i r.1)) m χ s =
      P.middleWeight p q N χ s := by
  set d := categoryDim k (R.S 1)
  let hi (r : P.graph.Strand) : R.Label := χ (P.graph.slitSide r.1.1 r.1.2 true)
  let lo (r : P.graph.Strand) : R.Label := χ (P.graph.slitSide r.1.1 r.1.2 false)
  -- one arc
  have h₁ : ∀ r (m : ∀ r, SlitMap R (P.colouring.colour r)),
      ∑ x : Σ i, (D r i).ι, c r x.1 *
          P.slitWeight (Function.update m r (splitMap (D r x.1) x.2)) χ s =
        ∑ n : Fin (N r (hi r) (lo r)), (d * d)⁻¹ * (R.weight (hi r) * R.weight (lo r)) *
          P.slitWeight (Function.update m r ⟨hi r, lo r, p r _ _ n, q r _ _ n⟩) χ s := by
    intro r m
    have hlin := P.isLinearMap_slitWeight hP m χ s r
    have hzero : ∀ {hi' lo'} (p' : P.colouring.colour r ⟶ slitObj R hi' lo')
        (q' : slitObj R hi' lo' ⟶ P.colouring.colour r), ¬(hi r = hi' ∧ lo r = lo') →
          P.slitWeight (Function.update m r ⟨hi', lo', p', q'⟩) χ s = 0 := fun p' q' h => by
      rw [slitWeight, Finset.prod_eq_zero (Finset.mem_univ r), zero_mul]
      rw [strandWeight, Function.update_self]
      exact if_neg h
    rw [Fintype.sum_sigma]
    simp only [← Finset.mul_sum]
    refine (hD r fun hi' lo' => LinearMap.mk₂ k (fun p' q' => P.slitWeight
      (Function.update m r ⟨hi', lo', p', q'⟩) χ s) (fun x y q' => ((hlin _ _).1 q').map_add x y)
      (fun b x q' => ((hlin _ _).1 q').map_smul b x) (fun p' x y => ((hlin _ _).2 p').map_add x y)
      fun b p' x => ((hlin _ _).2 p').map_smul b x).trans ?_
    rw [mul_assoc]
    refine congrArg _ ?_
    have key : ∀ hi' lo' : R.Label, hi'.1 = (P.colouring.degree r)⁻¹ → lo'.1 = 1 →
        (∀ {hi'' lo''} (p' : P.colouring.colour r ⟶ slitObj R hi'' lo'')
          (q' : slitObj R hi'' lo'' ⟶ P.colouring.colour r), ¬(hi' = hi'' ∧ lo' = lo'') →
            P.slitWeight (Function.update m r ⟨hi'', lo'', p', q'⟩) χ s = 0) →
        ∑ i : Fin (R.n (P.colouring.degree r)⁻¹), ∑ j : Fin (R.n 1),
            R.weight ⟨(P.colouring.degree r)⁻¹, i⟩ * R.weight ⟨1, j⟩ *
              ∑ n ∈ Finset.range (N r ⟨(P.colouring.degree r)⁻¹, i⟩ ⟨1, j⟩),
                P.slitWeight (Function.update m r ⟨_, _,
                  p r ⟨(P.colouring.degree r)⁻¹, i⟩ ⟨1, j⟩ n,
                  q r ⟨(P.colouring.degree r)⁻¹, i⟩ ⟨1, j⟩ n⟩) χ s =
          R.weight hi' * R.weight lo' * ∑ n : Fin (N r hi' lo'),
            P.slitWeight (Function.update m r ⟨hi', lo', p r _ _ n, q r _ _ n⟩) χ s := by
      rintro ⟨_, i₀⟩ ⟨_, j₀⟩ rfl rfl h
      rw [Finset.sum_eq_single i₀, Finset.sum_eq_single j₀, Finset.sum_range]
      · intro j _ hj
        rw [Finset.sum_eq_zero, mul_zero]
        exact fun n _ => h _ _ fun e => hj (by simpa using e.2.symm)
      · exact fun h => absurd (Finset.mem_univ _) h
      · refine fun i _ hi => Finset.sum_eq_zero fun j _ => ?_
        rw [Finset.sum_eq_zero, mul_zero]
        exact fun n _ => h _ _ fun e => hi (by simpa using e.1.symm)
      · exact fun h => absurd (Finset.mem_univ _) h
    exact key _ _ (hhi r) (hlo r) hzero
  -- all arcs
  have h₂ := DefectTQFT.SurgeryHQFT.sum_prod_exchange _ _ _ _ (fun m => P.slitWeight m χ s) h₁
  let e : (Σ i : ∀ r, I r, ∀ r, (D r (i r)).ι) ≃ ∀ r, Σ i, (D r i).ι :=
    ⟨fun z r => ⟨z.1 r, z.2 r⟩, fun x => ⟨fun r => (x r).1, fun r => (x r).2⟩, fun _ => rfl,
      fun _ => rfl⟩
  calc _ = ∑ z : Σ i : ∀ r, I r, ∀ r, (D r (i r)).ι, (∏ r, c r (z.1 r)) *
          P.slitWeight (fun r => splitMap (D r (z.1 r)) (z.2 r)) χ s := by
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [P.weight_of_cut_eq_empty hP fun r => D r (i r), Finset.mul_sum]
    _ = _ := (Fintype.sum_equiv e _ _ fun _ => rfl).trans h₂
    _ = _ := ?_
  refine Finset.sum_nbij (fun y r => (y r : ℕ)) (fun y _ => ?_) (fun y _ y' _ h => ?_)
    (fun n hn => ?_) fun y _ => ?_
  · simp [hi, lo]
  · exact funext fun r => Fin.ext (congrFun h r)
  · have hn' := Fintype.mem_piFinset.1 hn
    exact ⟨fun r => ⟨n r, Finset.mem_range.1 (hn' r)⟩, Finset.mem_univ _, rfl⟩
  · refine (mul_assoc _ _ _).symm.trans ((congrArg (· * _) ?_).trans (one_mul _))
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun r _ => ?_
    have hr : r.1.2 = false := Bool.eq_false_iff.2 fun h => by simpa [hP] using r.2 h
    rw [strandWeight, if_pos ⟨rfl, rfl⟩, hr]
    have h₃ := FieldTheoryResults.SurgeryHQFT.weight_ne_zero R hγ (hi r)
    have h₄ := FieldTheoryResults.SurgeryHQFT.weight_ne_zero R hγ (lo r)
    show (d * d)⁻¹ * (R.weight (hi r) * R.weight (lo r)) *
      (d ^ 2 * (R.weight (hi r) * R.weight (lo r))⁻¹) = 1
    field_simp

/-- **The state sum sees only labels of the degrees of the slits.** -/
theorem sum_congr_slit [Nonempty R.Label] (hP : P.graph.cut = ∅) {T : Type}
    {f : T → C(stdSimplex ℝ (Fin 3), P.space.W)} {η : ∀ q, Path (P.map q) x}
    (hreg : (P.region f η).IsRegular)
    (hη : ∀ v, (η ⟨P.graph.corner v, P.graph.corner_mem v⟩).Homotopic (P.colouring.cornerPath v))
    {Φ Ψ : (P.space.W → R.Label) → (P.space.W → ℕ) → k}
    (h : ∀ χ s, (∀ r : P.graph.Strand,
        (χ (P.graph.slitSide r.1.1 r.1.2 true)).1 = (P.colouring.degree r)⁻¹) →
      (∀ r : P.graph.Strand, (χ (P.graph.slitSide r.1.1 r.1.2 false)).1 = 1) → Φ χ s = Ψ χ s) :
    (P.region f η).sum φ R Φ = (P.region f η).sum φ R Ψ := by
  by_cases hS : Nonempty ((P.region f η).System φ)
  swap
  · simp [Region.sum, hS]
  obtain ⟨S⟩ := hS
  have hreg' := hreg.isProper
  choose d hd using hreg.exists_isSideDegree φ
  have hdeg : ∀ {i l a}, (P.region f η).IsSideDegree φ i l a → d i l = a := fun {i l a} h => by
    obtain ⟨z, hz⟩ := S.range_place.symm ▸ hreg'.face_mem i (sideMiddlePoint l)
    exact (hd i l S z hz).symm.trans (h S z hz)
  refine hreg'.sum_congr hd fun χ s hχ _ => ?_
  have hslit : ∀ r : P.graph.Strand,
      (χ (P.graph.slitSide r.1.1 r.1.2 true)).1 = (P.colouring.degree r)⁻¹ ∧
        (χ (P.graph.slitSide r.1.1 r.1.2 false)).1 = 1 := by
    rintro ⟨⟨⟨b, j⟩, _ | _⟩, h⟩
    · have h₁ := R.mem_labelsOfDegree.1 (hχ (.inl ⟨b, false, j, 1⟩) 2)
      have h₂ := R.mem_labelsOfDegree.1 (hχ (.inl ⟨b, false, j, 2⟩) 0)
      rw [hdeg (P.isSideDegree_upperSlit hreg' hη b false j), ← edgeMiddle_succAbove] at h₁
      rw [hdeg (P.isSideDegree_lowerSlit hreg' hη b false j), ← edgeMiddle_succAbove] at h₂
      have e : P.graph.strand ⟨b, j⟩ false = ⟨(⟨b, j⟩, false), h⟩ := dif_neg (by simp [hP])
      exact ⟨h₁.trans (congrArg (fun r => (P.colouring.degree r)⁻¹) e), h₂⟩
    · simpa [hP] using h rfl
  exact h χ s (fun r => (hslit r).1) fun r => (hslit r).2

/-- **The state sum with states at the middles of the arcs** is the one with splittings of their
colours. -/
theorem sum_middleWeight [IsAlgClosed k] [Nonempty R.Label] (hP : P.graph.cut = ∅)
    (hc : categoryDim k (R.S 1) ≠ 0) {T : Type} {f : T → C(stdSimplex ℝ (Fin 3), P.space.W)}
    {η : ∀ q, Path (P.map q) x} (hreg : (P.region f η).IsRegular)
    (hη : ∀ v, (η ⟨P.graph.corner v, P.graph.corner_mem v⟩).Homotopic (P.colouring.cornerPath v))
    {m : P.CutSlits R} {Φ : (P.space.W → R.Label) → (P.space.W → ℕ) → k}
    (hD : ∀ D D' : P.Splits R, P.value D m f η Φ = P.value D' m f η Φ)
    {N : P.graph.Strand → R.Label → R.Label → ℕ}
    (hp : ∀ r hi lo, hi.1 = (P.colouring.degree r)⁻¹ → lo.1 = 1 →
      Submodule.span k (Set.range fun n : Fin (N r hi lo) => p r hi lo n) = ⊤)
    (hpq : ∀ r hi lo, hi.1 = (P.colouring.degree r)⁻¹ → lo.1 = 1 → ∀ m n, m < N r hi lo →
      n < N r hi lo → _root_.StateSum.sphericalTrace k (P.colouring.colour r).1
        (p r hi lo m ≫ q r hi lo n).f = if m = n then categoryDim k (R.S 1) else 0)
    (D : P.Splits R) :
    (P.region f η).sum φ R (fun χ s => Φ χ s * P.middleWeight p q N χ s) = P.value D m f η Φ := by
  classical
  choose I _ c D' hc₁ hβ using fun r => exists_colourSplit_average R hγ hc _ _
    (P.colouring.colour_mem r) (p r) (q r) (hp r) hc (hpq r)
  have hval : P.value D m f η Φ = ∑ i : ∀ r, I r, (∏ r, c r (i r)) *
      P.value (fun r => D' r.1 (i r.1)) m f η Φ := by
    simp only [fun i : ∀ r, I r => hD (fun r => D' r.1 (i r.1)) D]
    rw [← Finset.sum_mul, ← Fintype.prod_sum, Finset.prod_eq_one fun r _ => hc₁ r, one_mul]
  rw [hval]
  simp only [value]
  rw [← Region.sum_sum_mul]
  refine P.sum_congr_slit hP hreg hη fun χ s hhi hlo => ?_
  rw [← P.sum_mul_weight p q hP hc c D' hβ m s hhi hlo, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

end FurtherTheorems.GraphHQFT.ColouredCutGraph

end
