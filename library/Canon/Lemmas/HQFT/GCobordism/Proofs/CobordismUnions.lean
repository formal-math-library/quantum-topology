/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.GCobordism.Proofs.Composition
import Canon.Lemmas.HQFT.GCobordism.SurfaceUnions
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.Elbows

/-!
# Disjoint unions of `G`-cobordisms

## Main definitions and results

* `HQFT.GCobordism.sum M M'`: the disjoint union.
* `HQFT.GCobordism.IsEquivalent.sum`, `HQFT.GCobordism.IsGluing.sum`: it respects equivalences and
  gluings.
-/

open scoped Manifold ContDiff
open Set Topology FieldTheoryResults.HQFTUnique

universe v

noncomputable section

namespace HQFT

variable {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ}

namespace HomotopyXCobordism

/-- The disjoint union of two homotopy X-cobordisms. -/
def sum (V W : HomotopyXCobordism.{0} X x n) : HomotopyXCobordism.{0} X x n :=
  { sumBare V.toCobordism W.toCobordism with
    charClass := (V.charClass.sum W.charClass).comap (.id _) (by
      rintro _ (⟨_, ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩, rfl⟩ | ⟨_, ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩, rfl⟩)
      exacts [.inl ⟨_, .inl ⟨p, hp, rfl⟩, rfl⟩, .inr ⟨_, .inl ⟨p, hp, rfl⟩, rfl⟩,
        .inl ⟨_, .inr ⟨p, hp, rfl⟩, rfl⟩, .inr ⟨_, .inr ⟨p, hp, rfl⟩, rfl⟩]) }

variable (V W : HomotopyXCobordism.{0} X x n)

/-- The incoming base of a disjoint union. -/
def sumBase₀ : (V.hBase₀.sum W.hBase₀).XHomeomorph (V.sum W).hBase₀ where
  toDiffeomorph := Diffeomorph.refl (𝓡 n) (V.base₀.M ⊕ W.base₀.M) ∞
  isPreserving := ManifoldOrientation.isPreserving_id _
  image_basepoints := image_id _
  charClass_comp := by
    obtain ⟨g, hg⟩ := Quotient.exists_rep V.charClass
    obtain ⟨g', hg'⟩ := Quotient.exists_rep W.charClass
    change BasedMap.HomotopyClass.comap _ _ (BasedMap.HomotopyClass.comap _ _
      (BasedMap.HomotopyClass.comap _ _ (V.charClass.sum W.charClass))) =
        (V.charClass.comap _ _).sum (W.charClass.comap _ _)
    rw [← hg, ← hg']
    exact congrArg BasedMap.HomotopyClass.mk (Subtype.ext (ContinuousMap.ext (by
      rintro (m | m) <;> rfl)))

/-- The outgoing base of a disjoint union. -/
def sumBase₁ : (V.hBase₁.sum W.hBase₁).XHomeomorph (V.sum W).hBase₁ where
  toDiffeomorph := Diffeomorph.refl (𝓡 n) (V.base₁.M ⊕ W.base₁.M) ∞
  isPreserving := ManifoldOrientation.isPreserving_id _
  image_basepoints := image_id _
  charClass_comp := by
    obtain ⟨g, hg⟩ := Quotient.exists_rep V.charClass
    obtain ⟨g', hg'⟩ := Quotient.exists_rep W.charClass
    change BasedMap.HomotopyClass.comap _ _ (BasedMap.HomotopyClass.comap _ _
      (BasedMap.HomotopyClass.comap _ _ (V.charClass.sum W.charClass))) =
        (V.charClass.comap _ _).sum (W.charClass.comap _ _)
    rw [← hg, ← hg']
    exact congrArg BasedMap.HomotopyClass.mk (Subtype.ext (ContinuousMap.ext (by
      rintro (m | m) <;> rfl)))

end HomotopyXCobordism

namespace GCobordism

variable {S T U S' T' U' : HomotopyXManifold.{0} X x n}

/-- The disjoint union of two `G`-cobordisms. -/
def sum (M : GCobordism S T) (M' : GCobordism S' T') : GCobordism (S.sum S') (T.sum T') where
  space := M.space.sum M'.space
  source := (M.source.sumCongr M'.source).trans (M.space.sumBase₀ M'.space)
  target := (M.target.sumCongr M'.target).trans (M.space.sumBase₁ M'.space)

variable {W W' V V' : XCobordism.{0} X x n} {a : S.XHomeomorph W.xBase₀.toHomotopy}
  {b : T.XHomeomorph W.xBase₁.toHomotopy} {a' : S'.XHomeomorph W'.xBase₀.toHomotopy}
  {b' : T'.XHomeomorph W'.xBase₁.toHomotopy}

/-- The disjoint union of X-cobordisms with identifications of their ends. -/
theorem ofX_sum : (ofX W a b).sum (ofX W' a' b') = ofX (sumCobordism W W')
    ((a.sumCongr a').trans (W.toHomotopy.sumBase₀ W'.toHomotopy))
    ((b.sumCongr b').trans (W.toHomotopy.sumBase₁ W'.toHomotopy)) :=
  rfl

/-- The base points of a disjoint union. -/
theorem basepoints_sumCobordism_subset (W W' : XCobordism.{0} X x n) :
    (sumCobordism W W').basepoints ⊆ Sum.inl '' W.basepoints ∪ Sum.inr '' W'.basepoints := by
  rintro _ (⟨_, ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩, rfl⟩ | ⟨_, ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩, rfl⟩)
  exacts [.inl ⟨_, .inl ⟨p, hp, rfl⟩, rfl⟩, .inr ⟨_, .inl ⟨p, hp, rfl⟩, rfl⟩,
    .inl ⟨_, .inr ⟨p, hp, rfl⟩, rfl⟩, .inr ⟨_, .inr ⟨p, hp, rfl⟩, rfl⟩]

/-- Disjoint unions of equivalent `G`-cobordisms are equivalent. -/
theorem IsEquivalent.sum {M N : GCobordism S T} {M' N' : GCobordism S' T'} (h : M.IsEquivalent N)
    (h' : M'.IsEquivalent N') : (M.sum M').IsEquivalent (N.sum N') := by
  obtain ⟨W, a, b, rfl⟩ := M.exists_ofX
  obtain ⟨W', a', b', rfl⟩ := M'.exists_ofX
  obtain ⟨V, c, d, rfl⟩ := N.exists_ofX
  obtain ⟨V', c', d', rfl⟩ := N'.exists_ofX
  obtain ⟨f, ho, hg, ha, hb⟩ := isEquivalent_ofX_iff.1 h
  obtain ⟨f', ho', hg', ha', hb'⟩ := isEquivalent_ofX_iff.1 h'
  rw [ofX_sum, ofX_sum]
  refine isEquivalent_ofX_iff.2 ⟨f.sumCongr f', isPreserving_sumElim
    (fun m => (f.sumCongr f').mdifferentiable (by simp) m)
    ((V.orientation.isPreserving_inl V'.orientation).comp ho
      (fun m => (isLocalDiffeomorph_inl m).mdifferentiableAt (by decide))
      fun m => f.mdifferentiable (by simp) m)
    ((V.orientation.isPreserving_inr V'.orientation).comp ho'
      (fun m => (isLocalDiffeomorph_inr m).mdifferentiableAt (by decide))
      fun m => f'.mdifferentiable (by simp) m),
    (homotopicRel_sum (g := (sumCobordism W W').charMap)
      (h := (sumCobordism V V').charMap.comp ⟨f.sumCongr f', (f.sumCongr f').continuous⟩)
      hg hg').map fun F => ⟨F.toHomotopy, fun t y hy =>
      F.eq_fst t (basepoints_sumCobordism_subset W W' hy)⟩, ?_, ?_⟩
  · rintro (s | s)
    exacts [congrArg Sum.inl (ha s), congrArg Sum.inr (ha' s)]
  · rintro (s | s)
    exacts [congrArg Sum.inl (hb s), congrArg Sum.inr (hb' s)]

end GCobordism

namespace XCobordism

variable {W₀ W₁ W W₀' W₁' W' : XCobordism.{0} X x n} {f : W₀.xBase₁.XHomeomorph W₁.xBase₀}
  {f' : W₀'.xBase₁.XHomeomorph W₁'.xBase₀}

/-- A map between disjoint unions preserves orientations when it does on both pieces. -/
theorem isPreserving_sumMap {V V' : XCobordism.{0} X x n} {j : W.W → V.W} {j' : W'.W → V'.W}
    (hj : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ j) (hj' : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ j')
    (h : W.orientation.IsPreserving V.orientation j)
    (h' : W'.orientation.IsPreserving V'.orientation j') :
    (sumCobordism W W').orientation.IsPreserving (sumCobordism V V').orientation
      (Sum.map j j') :=
  isPreserving_sumElim (fun m => (hj.sumMap hj').mdifferentiable (by simp) m)
    ((V.orientation.isPreserving_inl V'.orientation).comp h
      (fun m => (isLocalDiffeomorph_inl m).mdifferentiableAt (by decide))
      fun m => hj.mdifferentiable (by simp) m)
    ((V.orientation.isPreserving_inr V'.orientation).comp h'
      (fun m => (isLocalDiffeomorph_inr m).mdifferentiableAt (by decide))
      fun m => hj'.mdifferentiable (by simp) m)

/-- The disjoint union of two gluings. -/
def Gluing.sum (D : Gluing W₀ W₁ W f) (D' : Gluing W₀' W₁' W' f') :
    Gluing (sumCobordism W₀ W₀') (sumCobordism W₁ W₁') (sumCobordism W W')
      ⟨_, (f.toHomotopy.sumCongr f'.toHomotopy).isPreserving,
        (f.toHomotopy.sumCongr f'.toHomotopy).image_basepoints, by
          rintro (m | m)
          exacts [f.charMap_comp m, f'.charMap_comp m]⟩ where
  j₀ := Sum.map D.j₀ D'.j₀
  j₁ := Sum.map D.j₁ D'.j₁
  isClosedEmbedding₀ := (D.contMDiff₀.sumMap D'.contMDiff₀).continuous.isClosedEmbedding
    (Sum.map_injective.2 ⟨D.isClosedEmbedding₀.injective, D'.isClosedEmbedding₀.injective⟩)
  isClosedEmbedding₁ := (D.contMDiff₁.sumMap D'.contMDiff₁).continuous.isClosedEmbedding
    (Sum.map_injective.2 ⟨D.isClosedEmbedding₁.injective, D'.isClosedEmbedding₁.injective⟩)
  contMDiff₀ := D.contMDiff₀.sumMap D'.contMDiff₀
  contMDiff₁ := D.contMDiff₁.sumMap D'.contMDiff₁
  isPreserving₀ := isPreserving_sumMap D.contMDiff₀ D'.contMDiff₀ D.isPreserving₀ D'.isPreserving₀
  isPreserving₁ := isPreserving_sumMap D.contMDiff₁ D'.contMDiff₁ D.isPreserving₁ D'.isPreserving₁
  glue := by
    rintro (m | m)
    exacts [congrArg Sum.inl (D.glue m), congrArg Sum.inr (D'.glue m)]
  range_inter := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨a | a, rfl⟩, ⟨b | b, h⟩⟩
      · obtain ⟨m, hm⟩ := D.range_inter.subset ⟨⟨a, rfl⟩, ⟨b, Sum.inl_injective h⟩⟩
        exact ⟨.inl m, congrArg Sum.inl hm⟩
      · exact (Sum.inr_ne_inl h).elim
      · exact (Sum.inl_ne_inr h).elim
      · obtain ⟨m, hm⟩ := D'.range_inter.subset ⟨⟨a, rfl⟩, ⟨b, Sum.inr_injective h⟩⟩
        exact ⟨.inr m, congrArg Sum.inr hm⟩
    · rintro _ ⟨m | m, rfl⟩
      exacts [⟨⟨.inl _, rfl⟩, ⟨.inl _, congrArg Sum.inl (D.glue m).symm⟩⟩,
        ⟨⟨.inr _, rfl⟩, ⟨.inr _, congrArg Sum.inr (D'.glue m).symm⟩⟩]
  range_union := eq_univ_of_forall <| by
    rintro (y | y)
    · rcases D.range_union.symm.subset (mem_univ y) with ⟨a, rfl⟩ | ⟨a, rfl⟩
      exacts [.inl ⟨.inl a, rfl⟩, .inr ⟨.inl a, rfl⟩]
    · rcases D'.range_union.symm.subset (mem_univ y) with ⟨a, rfl⟩ | ⟨a, rfl⟩
      exacts [.inl ⟨.inr a, rfl⟩, .inr ⟨.inr a, rfl⟩]
  base₀ := ⟨_, (D.base₀.toHomotopy.sumCongr D'.base₀.toHomotopy).isPreserving,
    (D.base₀.toHomotopy.sumCongr D'.base₀.toHomotopy).image_basepoints, by
      rintro (m | m)
      exacts [D.base₀.charMap_comp m, D'.base₀.charMap_comp m]⟩
  base₁ := ⟨_, (D.base₁.toHomotopy.sumCongr D'.base₁.toHomotopy).isPreserving,
    (D.base₁.toHomotopy.sumCongr D'.base₁.toHomotopy).image_basepoints, by
      rintro (m | m)
      exacts [D.base₁.charMap_comp m, D'.base₁.charMap_comp m]⟩
  incl₀_comp := by
    rintro (m | m)
    exacts [congrArg Sum.inl (D.incl₀_comp m), congrArg Sum.inr (D'.incl₀_comp m)]
  incl₁_comp := by
    rintro (m | m)
    exacts [congrArg Sum.inl (D.incl₁_comp m), congrArg Sum.inr (D'.incl₁_comp m)]
  charMap₀ := by
    rintro (m | m)
    exacts [D.charMap₀ m, D'.charMap₀ m]
  charMap₁ := by
    rintro (m | m)
    exacts [D.charMap₁ m, D'.charMap₁ m]

end XCobordism

/-- **The disjoint union of gluings is a gluing.** -/
theorem GCobordism.IsGluing.sum {S T U S' T' U' : HomotopyXManifold.{0} X x 2}
    {M : GCobordism S T} {N : GCobordism T U} {P : GCobordism S U} {M' : GCobordism S' T'}
    {N' : GCobordism T' U'} {P' : GCobordism S' U'} (h : M.IsGluing N P) (h' : M'.IsGluing N' P') :
    (M.sum M').IsGluing (N.sum N') (P.sum P') := by
  obtain ⟨W₀, W₁, W, f, D, a₀, b₀, b₁, c₁, a, c, rfl, rfl, rfl, hb, ha, hc⟩ := h.exists_ofX
  obtain ⟨W₀', W₁', W', f', D', a₀', b₀', b₁', c₁', a', c', rfl, rfl, rfl, hb', ha', hc'⟩ :=
    h'.exists_ofX
  refine isGluing_ofX (D.sum D') ?_ ?_ ?_
  · rintro (t | t)
    exacts [congrArg Sum.inl (hb t), congrArg Sum.inr (hb' t)]
  · rintro (t | t)
    exacts [congrArg Sum.inl (ha t), congrArg Sum.inr (ha' t)]
  · rintro (t | t)
    exacts [congrArg Sum.inl (hc t), congrArg Sum.inr (hc' t)]

end HQFT

end
