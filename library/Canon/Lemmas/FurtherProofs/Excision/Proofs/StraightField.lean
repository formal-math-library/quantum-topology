import Canon.Lemmas.InstantonFloer.Closed.Proofs.FrameExists
import Canon.Lemmas.Manifold.EmbeddedPushforward
import Canon.Lemmas.FurtherProofs.Excision.CollarComponents
import Canon.Lemmas.FurtherProofs.Excision.TangentComponents

/-!
# Fields straight on two tori

A closed oriented three-manifold with a link and two collared tori off the link has a vector field
without zeros that is tangent to the link and near the tori is the direction of the height.

## Main results

* `FarTopology.Excision.IsCollarPair.exists_field`
-/

open scoped Manifold ContDiff
open Set Filter InstantonWeb GaugeAnalysis.TwistedLinkAtlas FurtherProofs

noncomputable section

namespace FarTopology.Excision

/-- **A field tangent to a link and straight on two tori.**  The field has no zeros, near the link
it kills the two functions that cut out the link, and up to the height one the collars carry the
direction of the height to it. -/
theorem IsCollarPair.exists_field {X : TwistedLink} {F : Finset (Circle × Circle)}
    {c : Fin 2 → TorusLine → X.Y} (hc : IsCollarPair X F c) {f g : X.Y → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) (hg : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ g)
    (hcov : ∀ p, ∃ i : LinkBox X.orientation X.link f g ⊕ FreeBox X.orientation X.link,
      ∃ x ∈ boxDomain i, boxChart i x = p) :
    ∃ V : (y : X.Y) → TangentSpace (𝓡 3) y,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, V y⟩ : TangentBundle (𝓡 3) X.Y)) ∧
      (∀ y, V y ≠ 0) ∧ (∀ p ∈ X.link, ∀ᶠ y in nhds p,
        mfderiv (𝓡 3) 𝓘(ℝ) f y (V y) = 0 ∧ mfderiv (𝓡 3) 𝓘(ℝ) g y (V y) = 0) ∧
      ∀ k q, |q 2| ≤ 1 → V (c k (torusCoord q)) =
        mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (c k ∘ torusCoord) q (EuclideanSpace.single 2 (1 : ℝ)) := by
  obtain ⟨e⟩ := InstantonFloer.Closed.nonempty_orientedFrame_of_compactSpace X.orientation
  have he := e.isFrame
  let Z : Set X.Y := ⋃ k, c k '' (univ ×ˢ Icc (-2) 2)
  have hZ : IsClosed Z := isClosed_iUnion_of_finite fun k =>
    ((isCompact_univ.prod isCompact_Icc).image (hc.1 k).1.continuous).isClosed
  have hKZ : Disjoint X.link Z := disjoint_iUnion_right.2 fun k =>
    (hc.1 k).2.2.2.1.symm.mono_right (image_subset_range _ _)
  obtain ⟨a, u, ha, hu0, hu, huZ, hulink⟩ :=
    exists_tangentComponents X.isSmoothLink hf hg hcov he hZ hKZ
  have ha' : (WithLp.toLp 2 a : Coord 3) ≠ 0 := by simpa using ha
  choose W hW hW0 hW1 hWa using fun k =>
    exists_torusComponents he (hc.isLocalDiffeomorph k) ha'
  let D : Fin 2 → X.Y → Coord 3 := fun k =>
    Function.extend (c k) (fun p => W k p - WithLp.toLp 2 a) 0
  have hD (k : Fin 2) : ContMDiff (𝓡 3) 𝓘(ℝ, Coord 3) ∞ (D k) :=
    Manifold.contMDiff_extend_zero (hc.isLocalDiffeomorph k) (hc.1 k).1.injective
      ((hW k).sub contMDiff_const) (isCompact_univ.prod (isCompact_Icc (a := (-2 : ℝ)) (b := 2)))
      fun p hp => by
        rw [hWa k p (le_of_not_gt fun h => hp ⟨mem_univ _, abs_le.1 h.le⟩), sub_self]
  have hD0 {k : Fin 2} {y : X.Y} (hy : y ∉ c k '' (univ ×ˢ Icc (-2) 2)) : D k y = 0 := by
    by_cases h : y ∈ range (c k)
    · obtain ⟨p, rfl⟩ := h
      refine ((hc.1 k).1.injective.extend_apply _ _ _).trans (sub_eq_zero.2 (hWa k p ?_))
      exact le_of_not_gt fun h => hy ⟨p, ⟨mem_univ _, abs_le.1 h.le⟩, rfl⟩
    · exact Function.extend_apply' _ _ _ h
  let U : X.Y → Coord 3 := fun y => WithLp.toLp 2 (u y) + ∑ k, D k y
  have hout {y : X.Y} (hy : y ∉ Z) : U y = WithLp.toLp 2 (u y) := add_eq_left.2
    (Finset.sum_eq_zero fun k _ => hD0 fun h => hy (mem_iUnion.2 ⟨k, h⟩))
  have hin (k : Fin 2) {p : TorusLine} (hp : |p.2| ≤ 2) : U (c k p) = W k p := by
    have h1 : u (c k p) = a := huZ _ (mem_iUnion.2 ⟨k, p, ⟨mem_univ _, abs_le.1 hp⟩, rfl⟩)
    have h2 : ∑ k', D k' (c k p) = W k p - WithLp.toLp 2 a := by
      refine (Finset.sum_eq_single k (fun k' _ hk => hD0 ?_) (by simp)).trans
        ((hc.1 k).1.injective.extend_apply _ _ _)
      rintro ⟨p', -, h⟩
      fin_cases k <;> fin_cases k'
      · exact hk rfl
      · exact disjoint_left.1 hc.2 ⟨p, rfl⟩ ⟨p', h⟩
      · exact disjoint_left.1 hc.2 ⟨p', rfl⟩ ⟨p, h.symm⟩
      · exact hk rfl
    simp only [U, h1, h2, add_sub_cancel]
  have hU0 (y : X.Y) : U y ≠ 0 := by
    by_cases hy : y ∈ Z
    · obtain ⟨k, p, hp, rfl⟩ := mem_iUnion.1 hy
      exact (hin k (abs_le.2 hp.2)).trans_ne (hW0 k p)
    · rw [hout hy]
      simpa using hu0 y
  have hU : ContMDiff (𝓡 3) 𝓘(ℝ, Coord 3) ∞ U :=
    ((EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.contMDiff.comp (contMDiff_pi_space.2 hu)).add
      (contMDiff_finsetSum fun k _ => hD k)
  refine ⟨fun y => ∑ j, U y j • e.toFun j y, ?_, fun y h => hU0 y ?_, fun p hp => ?_,
    fun k q hq => ?_⟩
  · exact contMDiffOn_univ.1 (ContMDiffOn.sum_section fun j _ => ContMDiffOn.smul_section
      ((EuclideanSpace.proj (𝕜 := ℝ) j).contMDiff.comp hU).contMDiffOn (he.contMDiffOn j))
  · ext j
    exact Fintype.linearIndependent_iff.1 (he.linearIndependent (mem_univ y)) _ h j
  · filter_upwards [hZ.isOpen_compl.mem_nhds (disjoint_left.1 hKZ hp), hulink p hp] with y hy h
    simpa only [hout hy] using h
  · have h := (hin k (p := torusCoord q) (hq.trans one_le_two)).trans (hW1 k q hq)
    exact (congrArg (fun v : Coord 3 => ∑ j, v j • e.toFun j (c k (torusCoord q))) h).trans
      (sum_frameComponents he q _)

end FarTopology.Excision
