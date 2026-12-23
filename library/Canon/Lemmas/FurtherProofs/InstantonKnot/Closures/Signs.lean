/-
The value of a double cover on a closed curve.
-/
import Canon.InstantonFloer.Admissible.Sutured
import Canon.Lemmas.Covering.TransportTube
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.CurveSign
import Canon.Lemmas.Skein.Homotopy.TraceSimpleLoops
import Canon.Lemmas.SpinTQFT.Rigid.MatrixSign

/-!
# The value of a double cover on a closed curve

A path transport with values in the signs has one value on a closed curve, whatever circles make it
up (`InstantonKnot.HasSign.unique`): the circles are the components of the curve, and two
parametrisations of a circle differ by a map of degree one or minus one.

## Main results

* `InstantonKnot.HasSign.prod_eq`, `InstantonKnot.HasSign.unique`
* `InstantonKnot.HasSign.union`, `InstantonKnot.HasSign.mul`
* `InstantonKnot.HasSign.image_of_homotopic`
* `InstantonKnot.exists_hasSign`
-/

open scoped Manifold ContDiff
open Set Topology Function
open InstantonFloer.Admissible

noncomputable section

namespace PathTransport

variable {X G : Type*} [TopologicalSpace X] [Group G]

/-- The transport of a loop run backwards. -/
theorem toFun_circleLoop_comp_invMap (τ : PathTransport X G) (c : C(Circle, X)) :
    τ.toFun (FundamentalGroup.circleLoop (c.comp Circle.invMap)) =
      (τ.toFun (FundamentalGroup.circleLoop c))⁻¹ := by
  rw [← τ.toFun_symm]
  refine τ.toFun_congr _ _ fun t => ?_
  show c (Circle.exp (2 * Real.pi * t))⁻¹ = c (Circle.exp (2 * Real.pi * (1 - t)))
  rw [← Circle.exp_neg, mul_sub, mul_one, Circle.exp_sub, Circle.exp_two_pi, one_div,
    ← Circle.exp_neg]

end PathTransport

namespace FurtherProofs.InstantonKnot

namespace HasSign

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {ρ ρ' : PathTransport Y ℤˣ}
  {w w' : Set Y} {ε ε' : ℤˣ}

/-- The value may be read on any family of disjoint circles that make up the curve. -/
theorem prod_eq [T2Space Y] (h : HasSign ρ w ε) {m : ℕ} {c : Fin m → C(Circle, Y)}
    (hc : ∀ k, IsEmbedding (c k))
    (hd : Pairwise fun k l => Disjoint (range (c k)) (range (c l)))
    (hw : w = ⋃ k, range (c k)) : ∏ k, ρ.toFun (FundamentalGroup.circleLoop (c k)) = ε := by
  obtain ⟨n, b, hb, hbd, hbw, rfl⟩ := h
  obtain ⟨e, he⟩ := FundamentalGroup.exists_equiv_homotopic_of_iUnion_range_eq
    (fun k => (hc k).injective) hd (fun k => (hb k).injective) hbd (hw.symm.trans hbw)
  refine Fintype.prod_equiv e _ _ fun k => ?_
  rcases he k with ⟨⟨F⟩⟩ | ⟨⟨F⟩⟩
  · exact ρ.toFun_circleLoop_eq_of_homotopic F
  · rw [ρ.toFun_circleLoop_eq_of_homotopic F, ρ.toFun_circleLoop_comp_invMap,
      Int.units_inv_eq_self]

/-- The value does not depend on the circles. -/
theorem unique [T2Space Y] (h : HasSign ρ w ε) (h' : HasSign ρ w ε') : ε = ε' := by
  obtain ⟨n, c, hc, hd, hw, rfl⟩ := h
  exact h'.prod_eq hc hd hw

/-- The value on two disjoint closed curves. -/
theorem union (h : HasSign ρ w ε) (h' : HasSign ρ w' ε') (hd : Disjoint w w') :
    HasSign ρ (w ∪ w') (ε * ε') := by
  obtain ⟨n, c, hc, hcd, rfl, rfl⟩ := h
  obtain ⟨n', c', hc', hcd', rfl, rfl⟩ := h'
  have hx : ∀ k l, Disjoint (range (c k)) (range (c' l)) := fun k l =>
    hd.mono (subset_iUnion (fun k => range (c k)) k) (subset_iUnion (fun l => range (c' l)) l)
  let b : Fin (n + n') → C(Circle, Y) := Fin.append c c'
  have hl : ∀ i, b (Fin.castAdd n' i) = c i := Fin.append_left c c'
  have hr : ∀ i, b (Fin.natAdd n i) = c' i := Fin.append_right c c'
  refine ⟨n + n', b, fun k => ?_, fun k l hkl => ?_, ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · exact (hl i).symm ▸ hc i
    · exact (hr i).symm ▸ hc' i
  · revert hkl
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) l <;> intro hij
    · rw [hl, hl]
      exact hcd fun e => hij (e ▸ rfl)
    · rw [hl, hr]
      exact hx i j
    · rw [hr, hl]
      exact (hx j i).symm
    · rw [hr, hr]
      exact hcd' fun e => hij (e ▸ rfl)
  · ext y
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · exact ⟨_, (hl i).symm ▸ hi⟩
      · exact ⟨_, (hr i).symm ▸ hi⟩
    · rintro ⟨k, hk⟩
      revert hk
      refine Fin.addCases (fun i hi => ?_) (fun i hi => ?_) k
      · exact Or.inl ⟨i, hl i ▸ hi⟩
      · exact Or.inr ⟨i, hr i ▸ hi⟩
  · let v : C(Circle, Y) → ℤˣ := fun c => ρ.toFun (FundamentalGroup.circleLoop c)
    show ∏ k, v (b k) = (∏ i, v (c i)) * ∏ i, v (c' i)
    rw [Fin.prod_univ_add]
    exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => congrArg v (hl i))
      (Finset.prod_congr rfl fun i _ => congrArg v (hr i))

/-- The value of the product of two double covers. -/
theorem mul [T2Space Y] (h : HasSign ρ w ε) (h' : HasSign ρ' w ε') :
    HasSign (ρ.mul ρ') w (ε * ε') := by
  obtain ⟨n, c, hc, hd, hw, rfl⟩ := h
  refine ⟨n, c, hc, hd, hw, ?_⟩
  rw [← h'.prod_eq hc hd hw, ← Finset.prod_mul_distrib]
  rfl

/-- Homotopic maps carry a closed curve to closed curves with the same values. -/
theorem image_of_homotopic [T2Space Z] {ρ : PathTransport Z ℤˣ} {f g : C(Y, Z)}
    (hfg : f.Homotopic g) (hw : IsCompact w) (hf : InjOn f w) (hg : InjOn g w)
    (h : HasSign ρ (f '' w) ε) : HasSign ρ (g '' w) ε := by
  obtain ⟨n, c, hc, hd, hcw, rfl⟩ := h
  have := isCompact_iff_compactSpace.1 hw
  have he : IsEmbedding (w.domRestrict f) :=
    ((f.continuous.comp continuous_subtype_val).isClosedEmbedding
      (injOn_iff_injective.1 hf)).isEmbedding
  have hmem : ∀ k z, c k z ∈ range (w.domRestrict f) := fun k z => by
    rw [range_domRestrict, hcw]
    exact mem_iUnion.2 ⟨k, mem_range_self z⟩
  let b : Fin n → C(Circle, Y) := fun k =>
    ⟨fun z => (he.toHomeomorph.symm ⟨c k z, hmem k z⟩ : w),
      continuous_subtype_val.comp (he.toHomeomorph.symm.continuous.comp
        ((c k).continuous.subtype_mk _))⟩
  have hbw : ∀ k z, b k z ∈ w := fun k z => Subtype.property _
  have hfb : ∀ k, f.comp (b k) = c k := fun k => by
    ext1 z
    exact congrArg Subtype.val (he.toHomeomorph.apply_symm_apply ⟨c k z, hmem k z⟩)
  have hfb' : ∀ k z, f (b k z) = c k z := fun k z => DFunLike.congr_fun (hfb k) z
  refine ⟨n, fun k => g.comp (b k), fun k => ?_, fun k l hkl => ?_, ?_, ?_⟩
  · refine ((g.comp (b k)).continuous.isClosedEmbedding fun z z' hz => ?_).isEmbedding
    refine (hc k).injective ?_
    rw [← hfb', ← hfb', hg (hbw k z) (hbw k z') hz]
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨z', hz⟩
    refine disjoint_left.1 (hd hkl) (mem_range_self z) ⟨z', ?_⟩
    rw [← hfb', ← hfb', hg (hbw l z') (hbw k z) hz]
  · refine subset_antisymm ?_ (iUnion_subset fun k => ?_)
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨k, z, hz⟩ := mem_iUnion.1 (hcw ▸ mem_image_of_mem f hy)
      refine mem_iUnion.2 ⟨k, z, congrArg g (hf (hbw k z) hy ?_)⟩
      rw [hfb', hz]
    · rintro _ ⟨z, rfl⟩
      exact mem_image_of_mem g (hbw k z)
  · refine Finset.prod_congr rfl fun k _ => ?_
    obtain ⟨F⟩ := (hfg.symm.comp (ContinuousMap.Homotopic.refl (b k)))
    rw [ρ.toFun_circleLoop_eq_of_homotopic F, hfb]

end HasSign

/-- Every double cover has a value on a closed curve. -/
theorem exists_hasSign {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {θ : Y → ℂ} {w : Set Y}
    (hw : IsTransverseCurve (𝓡 3) θ w) (ρ : PathTransport Y ℤˣ) : ∃ ε, HasSign ρ w ε := by
  obtain ⟨n, c, hc, hd, hw, -⟩ := hw
  exact ⟨_, n, fun k => (c k : C(Circle, Y)), hc, hd, hw, rfl⟩

end FurtherProofs.InstantonKnot
