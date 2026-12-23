import Canon.DerivedGeometry.AffineMorphism
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.PairsMap
import Canon.Lemmas.InfinityCat.Slice
import Canon.Lemmas.InfinityCat.StronglyInitialContraction

/-!
# The pointwise criterion at a point with an initial comma

Let `z : Z ⟶ K`, let `y` be a vertex of `K` and suppose that the comma of the points of `Z` under
`y` has an initial vertex, an arrow `α` out of `y` with a point `w` of `Z` over its end.  Maps out
of the comma into a left fibration are then their values at that vertex, and maps out of the arrows
out of `y` are maps out of `α`.  So composition with a map out of pairs is a weak equivalence at
`y` as soon as it is one read at the single pair `(α, w)`: the value at `y` of the pointwise right
adjoint is the value at `w`, transported along `α`.  For an affine morphism of prestacks every
comma has such a vertex.

## Main results

* `InfinityCat.isWeakEquivalence_pairsPush_outArrows_of_leftAnodyne`: the reduction to one pair.
* `DerivedGeometry.IsAffineMorphism.exists_leftAnodyne`: affine morphisms have such vertices.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet.ArrowRetraction

noncomputable section

namespace InfinityCat

variable {K Z W M : SSet.{u}} {z : Z ⟶ K} {p : W ⟶ Z} {m : M ⟶ K}

namespace mappingFibration

variable {T' T A : SSet.{u}}

/-- The pairs of a cylinder are natural in the object over the base. -/
theorem cylinderPair_map (i : T' ⟶ T) {q' : T' ⟶ K} {q : T ⟶ K} (hi : i ≫ q = q') :
    cylinderPair q' z A ≫ pairsMap (i ▷ A) (by rw [whiskerRight_fst_assoc, hi]) z =
      (pairsMap i hi z ▷ A) ≫ cylinderPair q z A := by
  refine pullback.hom_ext ?_ ?_
  · simp only [pairsMap, cylinderPair, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    apply CartesianMonoidalCategory.hom_ext <;> simp [pullback.lift_fst]
  · simp only [pairsMap, cylinderPair, Category.assoc, pullback.lift_snd, whiskerRight_fst_assoc]

end mappingFibration

open mappingFibration

/-- Composition with a map out of pairs is natural in the source. -/
theorem pairsPush_naturality (c₀ : pullback m z ⟶ W) (hc₀ : c₀ ≫ p = pullback.snd m z)
    {T T' : Over K} (i : T' ⟶ T) :
    mapOver.precomp i.left (Over.w i) m ≫ pairsPush c₀ hc₀ T' =
      pairsPush c₀ hc₀ T ≫
        mapOver.precomp (pairsMap i.left (Over.w i) z) (pullback.lift_snd _ _ _) p := by
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun h ↦ Subtype.ext ?_
  change cylinderPair T'.hom z _ ≫ pairsMap ((i.left ▷ _) ≫ h.1) _ z ≫ c₀ =
    (pairsMap i.left (Over.w i) z ▷ _) ≫ cylinderPair T.hom z _ ≫ pairsMap h.1 h.2 z ≫ c₀
  rw [← reassoc_of% cylinderPair_map (z := z) i.left (Over.w i)]
  exact congrArg (cylinderPair T'.hom z _ ≫ ·) ((congrArg (· ≫ c₀)
    (pairsMap_comp (i.left ▷ _) h.1 _ h.2 z).symm).trans (Category.assoc _ _ _))

/-- Restriction of maps over the base composes. -/
theorem mapOver.precomp_comp {A B C X : SSet.{u}} (i : A ⟶ B) (j : B ⟶ C) {a : A ⟶ K}
    {b : B ⟶ K} {c : C ⟶ K} (hi : i ≫ b = a) (hj : j ≫ c = b) (q : X ⟶ K) :
    mapOver.precomp j hj q ≫ mapOver.precomp i hi q =
      mapOver.precomp (i ≫ j) (by rw [Category.assoc, hj, hi]) q := by
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun h ↦ Subtype.ext ?_
  change (i ▷ _) ≫ (j ▷ _) ≫ h.1 = ((i ≫ j) ▷ _) ≫ h.1
  rw [comp_whiskerRight_assoc]

/-- **The criterion at an initial comma vertex.**  Let the arrow `α` out of `y`, with the point
`w` of `Z` over its end, be a vertex with left anodyne inclusion in the comma of `z` under `y`.
If composition with `c₀`, read on maps out of `α` at the pair of its end and `w`, is a weak
equivalence, then so is composition with `c₀` on the arrows out of `y`. -/
theorem isWeakEquivalence_pairsPush_outArrows (hm : SSet.leftFibrations m)
    (hp : SSet.leftFibrations p) (c₀ : pullback m z ⟶ W) (hc₀ : c₀ ≫ p = pullback.snd m z)
    (y : K _⦋0⦌) {A : Over K} (i : A ⟶ outArrows (SSet.const y : Δ[0] ⟶ K))
    (a : Δ[0] ⟶ A.left) (ha : SSet.leftAnodyne a) (hai : a ≫ i.left = constPair _)
    (e : Δ[0] ⟶ pullback A.hom z) {w : Δ[0] ⟶ Z} (hw : e ≫ pullback.snd A.hom z = w)
    (hc : SSet.leftAnodyne (e ≫ pairsMap i.left (Over.w i) z))
    (h : HigherCat.IsWeakEquivalence (pairsPush c₀ hc₀ A ≫ mapOver.precomp e hw p)) :
    HigherCat.IsWeakEquivalence (pairsPush c₀ hc₀ (outArrows (SSet.const y : Δ[0] ⟶ K))) := by
  let O := outArrows (SSet.const y : Δ[0] ⟶ K)
  have := mono_constPair (SSet.const y : Δ[0] ⟶ K)
  have : Mono a := mono_of_mono_fac hai
  let c := e ≫ pairsMap i.left (Over.w i) z
  have : Mono c := SplitMono.mono
    ⟨SSet.stdSimplex.isTerminalObj₀.from _, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hcw : c ≫ pullback.snd O.hom z = w :=
    (Category.assoc _ _ _).trans ((congrArg (e ≫ ·) (pullback.lift_snd _ _ _)).trans hw)
  have hA : a ≫ A.hom = SSet.const y := by
    rw [← Over.w i, reassoc_of% hai]
    exact constPair_hom _
  have hi : HigherCat.IsWeakEquivalence (mapOver.precomp i.left (Over.w i) m) := by
    refine (hm.isWeakEquivalence_precomp a ha hA).of_comp_right ?_
    rw [mapOver.precomp_comp]
    have := hm.isWeakEquivalence_precomp (constPair (SSet.const y : Δ[0] ⟶ K))
      (leftAnodyne_constPair _) (constPair_hom _)
    simpa only [hai] using this
  refine (hp.isWeakEquivalence_precomp c hc hcw).of_comp_right ?_
  have key : mapOver.precomp i.left (Over.w i) m ≫ pairsPush c₀ hc₀ A ≫
      mapOver.precomp e hw p = pairsPush c₀ hc₀ O ≫ mapOver.precomp c hcw p := by
    rw [← Category.assoc, pairsPush_naturality, Category.assoc, mapOver.precomp_comp]
  exact key ▸ hi.comp h

/-- The start of a cylinder on a point has left anodyne inclusion. -/
theorem leftAnodyne_ι₀_point : SSet.leftAnodyne (SSet.ι₀ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1]) := by
  have : Mono (SSet.ι₀ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1]) := mono_of_mono_fac (SSet.ι₀_fst _)
  refine SSet.leftAnodyne_of_deformation _ (fst _ _)
    (lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ SSet.InitialVertex.minMap))
    (fst _ _) ?_ ?_ ?_ <;>
  refine CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  · rw [Category.assoc, lift_snd, comp_lift_assoc, SSet.ι₀_fst_assoc, SSet.ι₀_snd,
      SSet.lift_comp_minMap_const_zero, Category.assoc, SSet.ι₀_snd, SSet.comp_const]
  · rw [Category.assoc, lift_snd, comp_lift_assoc, SSet.ι₁_fst_assoc, SSet.ι₁_snd,
      SSet.lift_comp_minMap_const_one, Category.id_comp]
  · rw [Category.assoc, Category.assoc, lift_snd, comp_lift_assoc, whiskerRight_fst_assoc,
      SSet.ι₀_snd, SSet.comp_const, SSet.lift_const_zero_comp_minMap]

/-- **The criterion at the arrow of an initial comma vertex.**  The comma vertex `c` is an arrow
out of `y` with a point of `Z` over its end; composition with `c₀` is a weak equivalence at `y` if
it is one read from that arrow to that point. -/
theorem isWeakEquivalence_pairsPush_outArrows_of_leftAnodyne (hm : SSet.leftFibrations m)
    (hp : SSet.leftFibrations p) (c₀ : pullback m z ⟶ W) (hc₀ : c₀ ≫ p = pullback.snd m z)
    (y : K _⦋0⦌) (g : Δ[0] ⟶ (ihom Δ[1]).obj K) (w : Δ[0] ⟶ Z)
    (hg : SSet.const y = g ≫ source K) (hw : g ≫ target K = w ≫ z)
    (hc : SSet.leftAnodyne (pullback.lift (pullback.lift (𝟙 _) g ((Category.id_comp _).trans hg)) w
      ((pullback.lift_snd_assoc _ _ _ _).trans hw) :
        Δ[0] ⟶ pullback (outArrows (SSet.const y : Δ[0] ⟶ K)).hom z))
    (h : HigherCat.IsWeakEquivalence (pairsPush c₀ hc₀ (Over.mk (toHomotopy g)) ≫
      mapOver.precomp (pullback.lift SSet.ι₁ w ((comp_target g).symm.trans hw))
        (pullback.lift_snd _ _ _) p)) :
    HigherCat.IsWeakEquivalence (pairsPush c₀ hc₀ (outArrows (SSet.const y : Δ[0] ⟶ K))) := by
  let j : Δ[0] ⊗ Δ[1] ⟶ arrowPairs (SSet.const y : Δ[0] ⟶ K) :=
    pullback.lift (fst _ _) (grow g) (by rw [grow_source, ← hg])
  let i : Over.mk (toHomotopy g) ⟶ outArrows (SSet.const y : Δ[0] ⟶ K) :=
    Over.homMk j ((pullback.lift_snd_assoc _ _ _ _).trans (grow_target g))
  refine isWeakEquivalence_pairsPush_outArrows hm hp c₀ hc₀ y i SSet.ι₀ leftAnodyne_ι₀_point ?_
    (pullback.lift SSet.ι₁ w ((comp_target g).symm.trans hw)) (pullback.lift_snd _ _ _) ?_ h
  · refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    simp only [i, j, constPair, Over.homMk_left, Category.assoc, pullback.lift_snd, ι₀_grow, ← hg]
  · convert hc using 1
    refine pullback.hom_ext (pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_) ?_
    · simp only [i, j, pairsMap, Over.homMk_left, Category.assoc, pullback.lift_fst_assoc,
        pullback.lift_fst, pullback.lift_snd, ι₁_grow]
    · simp only [pairsMap, Category.assoc, pullback.lift_snd]

end InfinityCat

namespace DerivedGeometry.pointFibreProduct

variable {X Y : SSet.{u}} (f : X ⟶ Y) (y : Y _⦋0⦌)

/-- The arrow of a simplex of the slice under a vertex, as a family of arrows. -/
abbrev sliceArrows {n : SimplexCategoryᵒᵖ}
    (s : (InfinityCat.altSlice (SSet.const y : Δ[0] ⟶ Y)).obj n) :
    SSet.stdSimplex.obj n.unop ⟶ (ihom Δ[1]).obj Y :=
  toArrows ((lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ▷ Δ[1]) ≫ s.1.1)

/-- The arrows of a simplex of the slice start at the vertex and end at its projection. -/
theorem sliceArrows_ends {n : SimplexCategoryᵒᵖ}
    (s : (InfinityCat.altSlice (SSet.const y : Δ[0] ⟶ Y)).obj n) :
    sliceArrows y s ≫ source Y = SSet.const y ∧ sliceArrows y s ≫ target Y = s.1.2 := by
  rw [comp_source, comp_target, toHomotopy_toArrows, ← Category.assoc, ← Category.assoc,
    SSet.ι₀_comp, SSet.ι₁_comp, Category.assoc, Category.assoc, s.2.1, s.2.2]
  simp

/-- A simplex of the fibre product with an affine point, as a pair of an arrow out of the point
and a simplex over its end. -/
def toPairs : (pointFibreProduct f y : SSet.{u}) ⟶
    pullback (outArrows (SSet.const y : Δ[0] ⟶ Y)).hom f where
  app n := ↾fun x ↦ SSet.yonedaEquiv (pullback.lift
    (pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _) (sliceArrows y x.1.2)
      ((SSet.comp_const _ _).trans (sliceArrows_ends y x.1.2).1.symm))
    (SSet.yonedaEquiv.symm x.1.1) (by
      refine ((pullback.lift_snd_assoc _ _ _ _).trans (sliceArrows_ends y x.1.2).2).trans ?_
      refine SSet.yonedaEquiv.injective ?_
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact x.2.symm))
  naturality n k φ := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    refine (congrArg SSet.yonedaEquiv ?_).trans (SSet.yonedaEquiv_naturality φ.unop _).symm
    refine pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd]
      refine toHomotopy_injective ?_
      rw [toHomotopy_comp, toHomotopy_toArrows, toHomotopy_toArrows]
      change (_ ▷ _) ≫ (_ ▷ Δ[1]) ≫ x.1.2.1.1 = _
      rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
      congr 2
    · simp only [Category.assoc, pullback.lift_snd]
      exact (SSet.yonedaEquiv_symm_naturality_left _ _).symm

/-- A pair of an arrow out of the point and a simplex over its end, as a simplex of the fibre
product. -/
def ofPairs : pullback (outArrows (SSet.const y : Δ[0] ⟶ Y)).hom f ⟶
    (pointFibreProduct f y : SSet.{u}) where
  app n := ↾fun x ↦
    let t := SSet.yonedaEquiv.symm x
    let g := t ≫ pullback.fst (outArrows (SSet.const y : Δ[0] ⟶ Y)).hom f ≫ pullback.snd _ _
    ⟨((pullback.snd _ f).app n x, ⟨(snd _ _ ▷ Δ[1] ≫ toHomotopy g, g ≫ target Y), by
      rw [SSet.ι₀_comp_assoc, SSet.ι₁_comp_assoc, ← comp_source, ← comp_target]
      refine ⟨?_, rfl⟩
      simp only [g, Category.assoc, ← pullback.condition (f := (SSet.const y : Δ[0] ⟶ Y)),
        SSet.comp_const]⟩), by
      change f.app n _ = SSet.yonedaEquiv (g ≫ target Y)
      refine Eq.trans ?_ (congrArg SSet.yonedaEquiv (show g ≫ target Y = t ≫ pullback.snd _ f ≫ f
        from (Category.assoc _ _ _).trans (congrArg (t ≫ ·)
          ((Category.assoc _ _ _).trans pullback.condition)))).symm
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl⟩
  naturality n k φ := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext (Prod.ext ?_ (Subtype.ext
      (Prod.ext ?_ ?_)))
    · exact NatTrans.naturality_apply (pullback.snd _ f) φ x
    · let a := SSet.stdSimplex.map φ.unop
      let π := pullback.fst (outArrows (SSet.const y : Δ[0] ⟶ Y)).hom f ≫
        pullback.snd (SSet.const y : Δ[0] ⟶ Y) (source Y)
      change snd Δ[0] _ ▷ Δ[1] ≫ toHomotopy
          (SSet.yonedaEquiv.symm ((pullback (outArrows _).hom f).map φ x) ≫ π) =
        (_ ◁ a) ▷ Δ[1] ≫ (snd Δ[0] _ ▷ Δ[1]) ≫ toHomotopy (SSet.yonedaEquiv.symm x ≫ π)
      have hn : SSet.yonedaEquiv.symm ((pullback (outArrows _).hom f).map φ x) =
          a ≫ SSet.yonedaEquiv.symm x :=
        (SSet.yonedaEquiv_symm_naturality_left φ.unop x).symm
      rw [hn, Category.assoc, toHomotopy_comp,
        ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, whiskerLeft_snd]
    · let a := SSet.stdSimplex.map φ.unop
      let π := pullback.fst (outArrows (SSet.const y : Δ[0] ⟶ Y)).hom f ≫
        pullback.snd (SSet.const y : Δ[0] ⟶ Y) (source Y)
      change (SSet.yonedaEquiv.symm ((pullback (outArrows _).hom f).map φ x) ≫ π) ≫ target Y =
        a ≫ (SSet.yonedaEquiv.symm x ≫ π) ≫ target Y
      have hn : SSet.yonedaEquiv.symm ((pullback (outArrows _).hom f).map φ x) =
          a ≫ SSet.yonedaEquiv.symm x :=
        (SSet.yonedaEquiv_symm_naturality_left φ.unop x).symm
      rw [hn]
      simp only [Category.assoc]

/-- The two readings of the fibre product agree. -/
theorem toPairs_ofPairs : toPairs f y ≫ ofPairs f y = 𝟙 _ := by
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  have e : SSet.yonedaEquiv.symm ((toPairs f y).app n x) = _ := Equiv.symm_apply_apply _ _
  refine Subtype.ext (Prod.ext ?_ (Subtype.ext (Prod.ext ?_ ?_)))
  · change (pullback.snd (outArrows (SSet.const y : Δ[0] ⟶ Y)).hom f).app n
      ((toPairs f y).app n x) = _
    rw [← Equiv.apply_symm_apply SSet.yonedaEquiv ((toPairs f y).app n x), ← SSet.yonedaEquiv_comp,
      e, pullback.lift_snd, Equiv.apply_symm_apply]
    rfl
  · change snd _ _ ▷ Δ[1] ≫ toHomotopy (SSet.yonedaEquiv.symm ((toPairs f y).app n x) ≫ _) = _
    rw [e, pullback.lift_fst_assoc, pullback.lift_snd, toHomotopy_toArrows,
      ← comp_whiskerRight_assoc]
    refine (congrArg (fun t ↦ t ▷ Δ[1] ≫ _) ?_).trans ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _))
    ext : 1
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp
  · change (SSet.yonedaEquiv.symm ((toPairs f y).app n x) ≫ _) ≫ target Y = _
    rw [e, pullback.lift_fst_assoc, pullback.lift_snd]
    exact (sliceArrows_ends y x.1.2).2

/-- The two readings of the fibre product agree. -/
theorem ofPairs_toPairs : ofPairs f y ≫ toPairs f y = 𝟙 _ := by
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  refine SSet.yonedaEquiv.symm.injective ((Equiv.symm_apply_apply _ _).trans ?_)
  refine pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · simp only [pullback.lift_snd, pullback.lift_fst, Category.assoc]
    refine toHomotopy_injective ?_
    rw [toHomotopy_toArrows]
    change _ ▷ _ ≫ snd _ _ ▷ _ ≫ toHomotopy _ = _
    rw [← comp_whiskerRight_assoc, lift_snd, id_whiskerRight, Category.id_comp]
    rfl
  · simp only [pullback.lift_snd]
    refine SSet.yonedaEquiv.injective ?_
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl

/-- The fibre product with an affine point is the comma of the points under that point. -/
def pairsIso : (pointFibreProduct f y : SSet.{u}) ≅
    pullback (outArrows (SSet.const y : Δ[0] ⟶ Y)).hom f where
  hom := toPairs f y
  inv := ofPairs f y
  hom_inv_id := toPairs_ofPairs f y
  inv_hom_id := ofPairs_toPairs f y

end DerivedGeometry.pointFibreProduct

/-- **Affine morphisms have initial commas.**  Under every point of the target, the comma of the
points of the source has a vertex with left anodyne inclusion. -/
theorem DerivedGeometry.IsAffineMorphism.exists_leftAnodyne {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : IsAffineMorphism f) (y : Y _⦋0⦌) :
    ∃ c : Δ[0] ⟶ pullback (outArrows (SSet.const y : Δ[0] ⟶ Y)).hom f, SSet.leftAnodyne c := by
  obtain ⟨v, hv⟩ := hf y
  exact ⟨_, ((InfinityCat.isStronglyInitial_app_iff_of_isIso
    (pointFibreProduct.pairsIso f y).hom v).2 hv).leftAnodyne⟩
