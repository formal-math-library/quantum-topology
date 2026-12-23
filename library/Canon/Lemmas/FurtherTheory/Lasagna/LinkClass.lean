/-
The class of a lasagna filling whose boundary link has points is not zero.
-/
import Canon.Lemmas.AlgebraicTopology.ChainPush
import Canon.Lemmas.FurtherTheory.Lasagna.BoundaryClass
import Canon.Lemmas.Manifold.RealFundamentalClass

/-!
# Fillings of non-empty links

The sum of the loops of finitely many disjoint simple closed curves is not a boundary in their
union.  So a filling with a non-empty boundary link has a non-zero class relative to the link.

## Main results

* `Lasagna.sum_loopChain_ne_boundary`: the loops of the curves.
* `Lasagna.Filling.HasRelativeClass.ne_zero`: the class of the filling.
* `Lasagna.Filling.sum_components_eq_zero`: the link is null-homologous in the manifold.
-/

open scoped Manifold ContDiff
open CategoryTheory Simplicial Opposite AlgebraicTopology Module Function Metric Set

noncomputable section

namespace Lasagna

/-- The loop of a closed curve is carried by the curve. -/
theorem loopChain_mem_singularChainsIn {Y : Type} [TopologicalSpace Y] (c : C(Circle, Y)) :
    loopChain c ∈ singularChainsIn Y (range c) 1 := by
  rw [← Manifold.FlatTorus.push_cubeCycle_one]
  exact singularChainPush_mem_singularChainsIn (S := (univ : Set (Manifold.FlatTorus 1))) _
    (c.comp Manifold.FlatTorus.toUnitCircle)
    (fun t _ => (⟨Manifold.FlatTorus.toUnitCircle t, rfl⟩ : _ ∈ range c))
    (by simp [mem_singularChainsIn_iff])

/-- The sum of the loops of disjoint simple closed curves is not a boundary in their union. -/
theorem sum_loopChain_ne_boundary {Y : Type} [TopologicalSpace Y] [T2Space Y] {n : ℕ}
    {c : Fin n → C(Circle, Y)} (hinj : ∀ i j s t, c i s = c j t → i = j ∧ s = t)
    (hcov : ⋃ i, range (c i) = univ) (i₀ : Fin n) (w : singularChain Y 2) :
    singularChainBoundary Y 2 w ≠ ∑ i, loopChain (c i) := by
  classical
  intro hw
  let B : Set Y := ⋃ i : {i // i ≠ i₀}, range (c i)
  let κ : C(Manifold.FlatTorus 1, Y) := (c i₀).comp Manifold.FlatTorus.toUnitCircle
  have hκ : Injective κ := fun s t h =>
    Manifold.FlatTorus.injective_toUnitCircle (hinj i₀ i₀ _ _ h).2
  have hA : IsClosed (range (c i₀)) := (isCompact_range (c i₀).continuous).isClosed
  have hB : IsClosed B := isClosed_iUnion_of_finite fun i =>
    (isCompact_range (c i).continuous).isClosed
  have hAB : Disjoint (range (c i₀)) B := by
    refine disjoint_left.2 ?_
    rintro _ ⟨s, rfl⟩ hs
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 hs
    exact i.2 (hinj _ _ _ _ ht).1
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_add_of_mem_singularChainsIn_union_of_isClosed hA hB hAB
    (c := w) (by
      have : range (c i₀) ∪ B = univ := by
        refine eq_univ_of_forall fun y => ?_
        obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov.symm.subset (mem_univ y))
        by_cases h : i = i₀
        · exact Or.inl (h ▸ hi)
        · exact Or.inr (mem_iUnion.2 ⟨⟨i, h⟩, hi⟩)
      rw [this]
      simp [mem_singularChainsIn_iff])
  -- the part in the first curve bounds its loop
  have h1 : singularChainBoundary Y 2 a = loopChain (c i₀) := by
    rw [← sub_eq_zero]
    refine eq_zero_of_mem_singularChainsIn_of_disjoint hAB (Submodule.sub_mem _
      (singularChainBoundary_mem_singularChainsIn (n := 2) ha)
      (loopChain_mem_singularChainsIn (c i₀))) ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), map_add] at hw
    rw [sub_eq_iff_eq_add'.2 ((eq_sub_of_add_eq hw).trans (add_sub_assoc _ _ _))]
    exact Submodule.sub_mem _ (Submodule.sum_mem _ fun i hi => singularChainsIn_mono
      (subset_iUnion (fun i : {i // i ≠ i₀} => range (c i)) ⟨i, (Finset.mem_erase.1 hi).1⟩) _
      (loopChain_mem_singularChainsIn (c i)))
      (singularChainBoundary_mem_singularChainsIn (n := 2) hb)
  -- so the standard cycle of the circle is a boundary
  have hr : range (c i₀) = range κ := by
    refine (range_comp_subset_range _ _).antisymm' ?_
    rintro _ ⟨s, rfl⟩
    obtain ⟨q, hq⟩ := Manifold.FlatTorus.bijective_toPiCircle.2 (fun _ : Fin 1 => s)
    exact ⟨q, congrArg (c i₀) (congrFun hq 0)⟩
  rw [hr] at ha
  obtain ⟨d, rfl⟩ := exists_singularChainPush_eq_of_isEmbedding
    (κ.continuous.isClosedEmbedding hκ).isEmbedding ha
  rw [singularChainBoundary_singularChainPush, ← Manifold.FlatTorus.push_cubeCycle_one] at h1
  refine (Manifold.FlatTorus.isFundamentalCycle_cubeCycle 0).zsmul_ne_boundary one_ne_zero d ?_
  rw [one_smul]
  exact singularChainPush_injective 1 hκ h1

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W]
  [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W] {o : Manifold.Orientation I W}
  {ι : Type} [Finite ι] {L : ι → SphereLink} {bd : OrientedFramedLink I W}

omit [FiniteDimensional ℝ E] [T2Space W] in
/-- The components of an oriented link are simple closed curves in it, disjoint and covering it. -/
theorem OrientedFramedLink.exists_circles (bd : OrientedFramedLink I W) :
    ∃ (n : ℕ) (K : Knot.Link I W n) (c : Fin n → C(Circle, bd.carrier)),
      bd.tangents = {v | ∃ i t, ∃ a : ℝ, 0 < a ∧
        v = ⟨K i t, a • mfderiv 𝓘(ℝ, ℝ) I (K i) t (1 : ℝ)⟩} ∧
      (∀ i t, (c i (Circle.exp t) : W) = K i t) ∧
      (∀ i j s t, c i s = c j t → i = j ∧ s = t) ∧ ⋃ i, range (c i) = univ := by
  obtain ⟨n, K, ν, -, -, -, -, htan, -⟩ := bd.exists_parametrization'
  let k : Fin n → ℝ → bd.carrier := fun i t =>
    ⟨K i t, ⟨_, htan.symm.subset ⟨i, t, 1, one_pos, rfl⟩, rfl⟩⟩
  have hk : ∀ i, Periodic (k i) (2 * Real.pi) := fun i t => Subtype.ext (K.periodic i t)
  have hkc : ∀ i, Continuous (k i) := fun i => (K.contMDiff i).continuous.subtype_mk _
  let c : Fin n → C(Circle, bd.carrier) := fun i =>
    ⟨(hk i).lift ∘ AddCircle.homeomorphCircle'.symm,
      (continuous_coinduced_dom.2 (hkc i) :
        Continuous ((hk i).lift : AddCircle (2 * Real.pi) → bd.carrier)).comp
          AddCircle.homeomorphCircle'.symm.continuous⟩
  have hc : ∀ i t, c i (Circle.exp t) = k i t := fun i t => by
    show (hk i).lift (AddCircle.homeomorphCircle'.symm (Circle.exp t)) = k i t
    rw [← AddCircle.homeomorphCircle'_apply_mk, Homeomorph.symm_apply_apply]
    rfl
  refine ⟨n, K, c, htan, fun i t => congrArg Subtype.val (hc i t), fun i j s t h => ?_,
    eq_univ_of_forall fun w => ?_⟩
  · obtain ⟨a, rfl⟩ : ∃ a, Circle.exp a = s := ⟨_, Circle.exp_arg s⟩
    obtain ⟨b, rfl⟩ : ∃ b, Circle.exp b = t := ⟨_, Circle.exp_arg t⟩
    rw [hc, hc] at h
    obtain ⟨rfl, m, hm⟩ := K.injective (congrArg Subtype.val h)
    exact ⟨rfl, Circle.exp_eq_exp.2 ⟨m, by linarith⟩⟩
  · obtain ⟨v, hv, hvw⟩ := w.2
    rw [htan] at hv
    obtain ⟨i, t, a, -, rfl⟩ := hv
    exact mem_iUnion.2 ⟨i, Circle.exp t, (hc i t).trans (Subtype.ext hvw)⟩

/-- **A filling of a link with points is not null-homologous.**  Its class relative to the link is
not zero. -/
theorem Filling.HasRelativeClass.ne_zero {F : Filling o bd L}
    {x : relativeHomology ℤ (univ : Set W) bd.carrier (subset_univ _) 2} (hx : F.HasRelativeClass x)
    (hbd : bd.carrier.Nonempty) : x ≠ 0 := by
  obtain ⟨n, K, c, hK, hc, hinj, hcov⟩ := bd.exists_circles
  obtain ⟨p, hp⟩ := hbd
  obtain ⟨i₀, -⟩ := mem_iUnion.1 (hcov.symm.subset (mem_univ (⟨p, hp⟩ : bd.carrier)))
  rintro rfl
  have h := hx.boundary_eq hK hc
  have h0 : singularChainBoundary bd.carrier 1 (∑ i, loopChain (c i)) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => singularChainBoundary_loopChain (c i)
  rw [map_zero, ← cycleClass_sum ℤ 1 _ _ fun i _ => isCycle_singularChainLinearEquivFinsupp_symm _
    (singularChainBoundary_loopChain (c i)), ← map_sum] at h
  obtain ⟨w, hw⟩ := (cycleClass_eq_zero_iff ℤ 1 _
    (isCycle_singularChainLinearEquivFinsupp_symm _ h0)).1 h.symm
  refine sum_loopChain_ne_boundary hinj hcov i₀ (singularChainLinearEquivFinsupp ℤ _ 2 w) ?_
  apply (singularChainLinearEquivFinsupp ℤ _ 1).symm.injective
  rw [singularChainLinearEquivFinsupp_symm_singularChainBoundary, LinearEquiv.symm_apply_apply]
  exact hw

/-- **A link with a filling is null-homologous.**  The sum of the components of the boundary link of
a filling vanishes in the homology of the manifold. -/
theorem Filling.sum_components_eq_zero (F : Filling o bd L) {n : ℕ} {K : Knot.Link I W n}
    (hK : bd.tangents = {v | ∃ i t, ∃ a : ℝ, 0 < a ∧
      v = ⟨K i t, a • mfderiv 𝓘(ℝ, ℝ) I (K i) t (1 : ℝ)⟩})
    {c : Fin n → C(Circle, bd.carrier)} (hc : ∀ i t, (c i (Circle.exp t) : W) = K i t) :
    ∑ i, cycleClass ℤ (singularChainComplexB ℤ W) 1 ((singularChainLinearEquivFinsupp ℤ W 1).symm
      (loopChain ((⟨Subtype.val, continuous_subtype_val⟩ : C(bd.carrier, W)).comp (c i)))) = 0 := by
  obtain ⟨y, -, hy⟩ := F.exists_boundary_eq_sum_loopChain hK hc
  rw [← cycleClass_sum ℤ 1 _ _ fun i _ => isCycle_singularChainLinearEquivFinsupp_symm _
    (singularChainBoundary_loopChain _), ← map_sum,
    ← Finset.sum_congr rfl fun i _ => lmapDomain_loopChain _ (c i), ← map_sum]
  refine (congrArg (fun u => cycleClass ℤ (singularChainComplexB ℤ W) 1
    ((singularChainLinearEquivFinsupp ℤ W 1).symm u)) hy.symm).trans ?_
  rw [singularChainLinearEquivFinsupp_symm_singularChainBoundary]
  exact cycleClass_d ℤ 1 _

end Lasagna

end
