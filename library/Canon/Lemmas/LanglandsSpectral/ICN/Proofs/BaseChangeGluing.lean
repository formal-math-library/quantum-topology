import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.HigherCat.HomotopyPullback.Witnesses.SegalCovers
import Canon.Lemmas.InfinityCat.EquivalenceOverOfFibres
import Canon.Lemmas.InfinityCat.PathFibreProduct.MapTerms
import Canon.Lemmas.InfinityCat.PathFibreProductMapFirst
import Canon.Lemmas.InfinityCat.RigidifiedFibreContractible
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.GenericAtlas
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.SmoothAffineComparison
import Canon.Lemmas.LanglandsSpectral.LS.CurveGluing

/-!
# Base changes to a chart of a map pulled back from another one

Let `r : V ⟶ W` be, on fibres, the homotopy base change of `h : A ⟶ K` along `W ⟶ K`.  The base
change of its path replacement to the affine of a smooth algebra is then the fibre product of this
affine and `h` by paths.  So its deformations are connected when those of `A` and `K` are, and it
is Postnikov local when `V` and `W` are.

See more: Lurie, *Higher Topos Theory*, Lemma 4.4.2.1.

## Main results

* `LanglandsSpectral.isEquivalenceOver_mapTerms_baseChange`: the comparison.
* `LanglandsSpectral.injectiveOnShift_pointSlice`, `isPostnikovLocal_pointSlice`: the affine.
* `LanglandsSpectral.injectiveOnShift_chartBaseChange`: transfer from the fibre product by paths.
* `LanglandsSpectral.isPostnikovLocal_pullback_chartMap`,
  `LanglandsSpectral.injectiveOnShift_pullback_chartMap`: the base change.
-/

universe u

open CategoryTheory Limits Simplicial Opposite HomotopicalAlgebra SSet.modelCategoryQuillen
open InfinityCat DerivedGeometry DerivedGeometry.Prestack
open SSet (overFibreMap leftFibrations)

noncomputable section

namespace LanglandsSpectral

section Generic

variable {B : SSet.{u}} [SSet.Quasicategory B] {S W V A K : Over B} (σ : S ⟶ W) (r : V ⟶ W)
  (ρW : W ⟶ K) (ρA : V ⟶ A) (h : A ⟶ K) (w : r ≫ ρW = ρA ≫ h)

/-- **Base change of a homotopy base change.**  Along a left fibration `σ` the fibre product by
paths with `r` is that of the composite with `h`. -/
theorem isEquivalenceOver_mapTerms_baseChange (hS : leftFibrations S.hom)
    (hW : leftFibrations W.hom) (hV : leftFibrations V.hom) (hA : leftFibrations A.hom)
    (hK : leftFibrations K.hom) (hσ : leftFibrations σ.left)
    (hsq : ∀ s, HigherCat.IsHomotopyPullback (overFibreMap r s) (overFibreMap ρA s)
      (overFibreMap ρW s) (overFibreMap h s)) :
    IsEquivalenceOver (pathFibreProduct σ r).hom (pathFibreProduct (σ ≫ ρW) h).hom
      (pathFibreProduct.mapTerms (f' := σ ≫ ρW) (g' := h) (𝟙 S) ρA ρW
        (Category.id_comp _).symm w).left := by
  refine isEquivalenceOver_of_isWeakEquivalence_fibres
    (pathFibreProduct.leftFibrations_hom _ _ hS hV hW)
    (pathFibreProduct.leftFibrations_hom _ _ hS hA hK) _ fun s => ?_
  let T : Over B := Over.mk (pullback.fst σ.left r.left ≫ S.hom)
  let a : T ⟶ S := Over.homMk (pullback.fst σ.left r.left) rfl
  let b : T ⟶ V := Over.homMk (pullback.snd σ.left r.left) (by
    change _ ≫ V.hom = pullback.fst σ.left r.left ≫ S.hom
    rw [← Over.w r, ← Over.w σ, pullback.condition_assoc])
  have hab : a ≫ σ = b ≫ r := Over.OverMorphism.ext pullback.condition
  let m := pathFibreProduct.mapTerms (f := σ) (g := r) (f' := σ ≫ ρW) (g' := h) (𝟙 S) ρA ρW
    (Category.id_comp _).symm w
  have hm : pathFibreProduct.lift a b hab ≫ m =
      pathFibreProduct.lift a (b ≫ ρA) (by rw [reassoc_of% hab, w, Category.assoc]) := by
    obtain ⟨h₁, h₂, h₃⟩ := pathFibreProduct.lift_projections a b hab
    obtain ⟨l₁, l₂, l₃⟩ := pathFibreProduct.lift_projections (f := σ ≫ ρW) (g := h) a (b ≫ ρA)
      (by rw [reassoc_of% hab, w, Category.assoc])
    have e₁ : m.left ≫ (pathFibreProduct.fst (σ ≫ ρW) h).left =
        (pathFibreProduct.fst σ r).left ≫ (𝟙 S : S ⟶ S).left :=
      congrArg CommaMorphism.left (pathFibreProduct.mapTerms_fst _ _ _ _ _)
    have e₂ : m.left ≫ (pathFibreProduct.snd (σ ≫ ρW) h).left =
        (pathFibreProduct.snd σ r).left ≫ ρA.left :=
      congrArg CommaMorphism.left (pathFibreProduct.mapTerms_snd _ _ _ _ _)
    refine Over.OverMorphism.ext (pathFibreProduct.hom_ext ?_ ?_ ?_)
    · rw [Over.comp_left, Category.assoc, l₁, e₁, Over.id_left, Category.comp_id, h₁]
    · rw [Over.comp_left, Category.assoc, l₂, e₂, reassoc_of% h₂, Over.comp_left]
    · rw [l₃, Over.comp_left, MonoidalCategory.comp_whiskerRight_assoc,
        pathFibreProduct.mapTerms_homotopy, reassoc_of% h₃, Over.comp_left]
  have := kanComplex_fibre_of_leftFibration hS s
  have := kanComplex_fibre_of_leftFibration hW s
  have := kanComplex_fibre_of_leftFibration hV s
  have := kanComplex_fibre_of_leftFibration hA s
  have := kanComplex_fibre_of_leftFibration hK s
  have hσs : leftFibrations (overFibreMap σ s) := by
    refine MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (IsPullback.flip ?_ : IsPullback (pullback.fst S.hom (SSet.const (X := Δ[0]) s))
        (overFibreMap σ s) σ.left (pullback.fst W.hom (SSet.const (X := Δ[0]) s))) hσ
    refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback W.hom _).flip
    rw [show overFibreMap σ s ≫ pullback.snd _ _ = pullback.snd _ _ from
      (pullback.lift_snd _ _ _).trans (Category.comp_id _), Over.w σ]
    exact (IsPullback.of_hasPullback S.hom _).flip
  have := hσs.fibration_of_kanComplex
  have hT := pathFibreProduct.isPullback_pullbackFibreMap (a := a) (c := b) (f := σ) (g := r)
    (IsPullback.of_hasPullback σ.left r.left) (SSet.const (X := Δ[0]) s)
  have h₁ : HigherCat.IsHomotopyPullback (overFibreMap a s) (overFibreMap b s) (overFibreMap σ s)
      (overFibreMap r s) :=
    .of_isWeakEquivalence_lift hT.w
      (HigherCat.isWeakEquivalence_hoPullback_lift_of_isPullback_of_fibration_left hT)
  have h₂ := (HigherCat.IsHomotopyPullback.paste_iff (hsq s) hT.w).2 h₁
  have hl := (pathFibreProduct.isWeakEquivalence_fibre_lift_iff σ r hS hV hW a b hab s).2 h₁
  have hl' : HigherCat.IsWeakEquivalence (overFibreMap (pathFibreProduct.lift a b hab ≫ m) s) := by
    rw [hm]
    refine (pathFibreProduct.isWeakEquivalence_fibre_lift_iff (σ ≫ ρW) h hS hA hK a (b ≫ ρA)
      _ s).2 ?_
    rw [← pathFibreProduct.overFibreMap_comp_eq, ← pathFibreProduct.overFibreMap_comp_eq] at h₂
    exact h₂
  rw [pathFibreProduct.overFibreMap_comp_eq] at hl'
  exact hl.of_comp_left hl'

end Generic

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] DivisionRing.toRatAlgebra

variable {X : DerivedGeometry.Prestack k} (x : DiscretePoint X.proj)

/-- The affine of a point as an object over animated algebras. -/
abbrev pointSlice : Over (animatedAlgebras k : SSet.{u + 1}) :=
  Over.mk (chartMap X x.pt ≫ X.proj)

/-- The affine of a point over a smooth algebra has connected deformations. -/
theorem injectiveOnShift_pointSlice [Algebra.Smooth k x.R] (n : ℕ) :
    InjectiveOnShift (pointSlice x) (n + 1 : ℕ) := by
  intro T _ _ N _ _ _ _ _ _ z z' y hz hz'
  have := animatedAlgebras.quasicategory k
  have : SSet.Quasicategory X.points := quasicategory_of_leftFibrations X.property
  exact π₀_mk_eq_of_transports_of_smooth (W := pointSlice x) x.R
    (isEquivalence_toAnimated (k := k))
    (MorphismProperty.comp_mem SSet.leftHornInclusions.{u + 1}.rlp _ _
      (altSlice.leftFibrations_forget _) X.property)
    (HomInitial.isStronglyInitial_identity x.pt) (DiscretePoint.identity x).over
    (fun j hj => squareZeroShift_connective k T N (Int.natCast_nonneg (n + 1)) j hj)
    (fun j hj => splitSquareZero_quotient_discrete k T N ((n + 1 : ℕ) : ℤ) j hj.ne)
    (bijective_homologyZeroMap_splitQuotient T N n) hz hz'

/-- The affine of a point is Postnikov local. -/
theorem isPostnikovLocal_pointSlice : IsPostnikovLocal (pointSlice x) := by
  have := animatedAlgebras.quasicategory k
  have : SSet.Quasicategory X.points := quasicategory_of_leftFibrations X.property
  have hx : (SSet.const x.pt : Δ[0] ⟶ X.points) ≫ X.proj = SSet.const (X.proj.app _ x.pt) :=
    SSet.const_comp _ _
  have : IsIso (𝟙 (pointSlice x) : pointSlice x ⟶ pointSlice x).left :=
    (Over.forget _).map_isIso (𝟙 (pointSlice x))
  exact IsPostnikovLocal.of_trivialSpan (P := pointSlice x) (𝟙 _)
    (Over.homMk (altSlice.postcomp X.proj hx) (altSlice.postcomp_forget X.proj hx) :
      pointSlice x ⟶ (Prestack.Spec (X.proj.app _ x.pt)).obj)
    (MorphismProperty.comp_mem SSet.leftHornInclusions.{u + 1}.rlp _ _
      (altSlice.leftFibrations_forget _) X.property)
    (Prestack.Spec _).property (MorphismProperty.of_isIso _ _)
    (altSlice.trivialFibrations_postcomp_vertex X.property x.pt hx)
    (isPostnikovLocal_spec (isEquivalence_toAnimated (k := k)) _)

variable {V : DerivedGeometry.Prestack k} (f : V ⟶ X)

/-- The base change of a path replacement to the affine of a point. -/
abbrev chartBaseChange : Over (animatedAlgebras k : SSet.{u + 1}) :=
  Over.mk (pullback.fst (chartMap X x.pt) (Hom.points (pathReplacement.proj f)) ≫
    chartMap X x.pt ≫ X.proj)

/-- The map of the affine of a point to the prestack. -/
abbrev pointSliceMap : pointSlice x ⟶ X.obj :=
  Over.homMk (chartMap X x.pt) rfl

omit [CharZero k] in
/-- The base change of a path replacement is the fibre product by paths. -/
theorem exists_iso_chartBaseChange :
    Nonempty (pathFibreProduct (pointSliceMap x) f.hom ≅ chartBaseChange x f) := by
  let sq := (pathFibreProduct.isPullback_mapFirst (pointSliceMap x) f.hom).flip
  exact ⟨Over.isoMk sq.isoPullback ((sq.isoPullback_hom_fst_assoc _).trans
    (Over.w (pathFibreProduct.fst (pointSliceMap x) f.hom)))⟩

/-- **Locality of the base change.** -/
theorem isPostnikovLocal_pullback_chartMap (hX : IsPostnikovLocal X.obj)
    (hV : IsPostnikovLocal V.obj) : IsPostnikovLocal (chartBaseChange x f) := by
  have := animatedAlgebras.quasicategory k
  have : SSet.Quasicategory X.points := quasicategory_of_leftFibrations X.property
  obtain ⟨i⟩ := exists_iso_chartBaseChange x f
  have : IsIso i.hom.left := (Over.forget _).map_isIso i.hom
  have : IsIso i.inv.left := (Over.forget _).map_isIso i.inv
  have hS : leftFibrations (pointSlice x).hom :=
    MorphismProperty.comp_mem SSet.leftHornInclusions.{u + 1}.rlp _ _
      (altSlice.leftFibrations_forget _) X.property
  have hP := pathFibreProduct.leftFibrations_hom (pointSliceMap x) f.hom hS V.property X.property
  have : IsIso (𝟙 (pathFibreProduct (pointSliceMap x) f.hom) :
      pathFibreProduct (pointSliceMap x) f.hom ⟶ _).left :=
    (Over.forget _).map_isIso (𝟙 (pathFibreProduct (pointSliceMap x) f.hom))
  exact IsPostnikovLocal.of_trivialSpan i.hom (𝟙 _)
    (Over.w i.inv ▸ MorphismProperty.comp_mem SSet.leftHornInclusions.{u + 1}.rlp _ _
      (MorphismProperty.of_isIso _ _) hP) hP (MorphismProperty.of_isIso _ _)
    (MorphismProperty.of_isIso _ _)
    ((isPostnikovLocal_pointSlice x).pathFibreProduct hS V.property X.property hV hX _ _)

/-- The base change has the deformations of the fibre product by paths. -/
theorem injectiveOnShift_chartBaseChange {n : ℤ}
    (h : InjectiveOnShift (pathFibreProduct (pointSliceMap x) f.hom) n) :
    InjectiveOnShift (chartBaseChange x f) n := by
  have := animatedAlgebras.quasicategory k
  have : SSet.Quasicategory X.points := quasicategory_of_leftFibrations X.property
  obtain ⟨i⟩ := exists_iso_chartBaseChange x f
  have : IsIso i.inv.left := (Over.forget _).map_isIso i.inv
  have hP := pathFibreProduct.leftFibrations_hom (pointSliceMap x) f.hom
    (MorphismProperty.comp_mem SSet.leftHornInclusions.{u + 1}.rlp _ _
      (altSlice.leftFibrations_forget _) X.property) V.property X.property
  have hF : leftFibrations (chartBaseChange x f).hom :=
    Over.w i.inv ▸ MorphismProperty.comp_mem SSet.leftHornInclusions.{u + 1}.rlp _ _
      (MorphismProperty.of_isIso _ _) hP
  refine h.of_isEquivalenceOver hF hP i.inv ?_
  exact isEquivalenceOver_of_isWeakEquivalence_fibres hF hP i.inv fun s =>
    have : IsIso (overFibreMap i.inv s) := by
      refine ⟨overFibreMap i.hom s, ?_, ?_⟩ <;>
      · rw [← pathFibreProduct.overFibreMap_comp_eq]
        refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
        simp only [Iso.inv_hom_id, Iso.hom_inv_id, pullback.lift_fst]
        exact (Category.comp_id _).trans (Category.id_comp _).symm
    HigherCat.isWeakEquivalence_of_isIso _

/-- **Connected deformations of the base change** of a map which is the homotopy base change of
one with connected deformations over an object with connected deformations one degree below. -/
theorem injectiveOnShift_pullback_chartMap [Algebra.Smooth k x.R]
    {A K : Over (animatedAlgebras k : SSet.{u + 1})} (hA : leftFibrations A.hom)
    (hK : leftFibrations K.hom) (ρX : X.obj ⟶ K) (ρA : V.obj ⟶ A) (h : A ⟶ K)
    (w : f.hom ≫ ρX = ρA ≫ h)
    (hsq : ∀ s, HigherCat.IsHomotopyPullback (overFibreMap f.hom s) (overFibreMap ρA s)
      (overFibreMap ρX s) (overFibreMap h s))
    (hlK : IsPostnikovLocal K) (n : ℕ) (hiA : InjectiveOnShift A (n + 1 : ℕ))
    (hiK : InjectiveOnShift K (n + 1 : ℕ)) (hiK₀ : InjectiveOnShift K n) :
    InjectiveOnShift (chartBaseChange x f) (n + 1 : ℕ) := by
  have := animatedAlgebras.quasicategory k
  have : SSet.Quasicategory X.points := quasicategory_of_leftFibrations X.property
  have hσ : leftFibrations (pointSliceMap x).left := altSlice.leftFibrations_forget _
  have hS : leftFibrations (pointSlice x).hom :=
    MorphismProperty.comp_mem SSet.leftHornInclusions.{u + 1}.rlp _ _ hσ X.property
  have hP := pathFibreProduct.leftFibrations_hom (pointSliceMap x) f.hom hS V.property X.property
  have hiS := injectiveOnShift_pointSlice x n
  simp only [Nat.cast_add, Nat.cast_one] at hiS hiA hiK ⊢
  have hP' := (InjectiveOnShift.pathFibreProduct (pointSliceMap x ≫ ρX) h hS hA hK n hiS hiA hiK
    hiK₀ hlK).of_isEquivalenceOver hP (pathFibreProduct.leftFibrations_hom _ _ hS hA hK) _
    (isEquivalenceOver_mapTerms_baseChange (pointSliceMap x) f.hom ρX ρA h w hS X.property
      V.property hA hK hσ hsq)
  exact injectiveOnShift_chartBaseChange x f hP'

end LanglandsSpectral

end
