/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.PartClasses
import Canon.Lemmas.LanglandsSatake.Exact.ProductDimension

/-!
# Degrees of families of classes

A family of classes with values in a module on a smooth `X` has degree `e` when its class of
`Ext` degree `n` lives on the part of dimension `n - e`, as the classes of degree `e` of the
pushforward to the point do.  The projections onto these pieces commute with maps, lower `e` by
`δ` along classes living on the parts of relative dimension `δ + q`, and add on external products.
So these pieces are independent, are kept by pairings and added by products, and products with a
fixed homogeneous class reflect them when they are injective.

## Main definitions

* `LanglandsSatake.degreeProjection`, `LanglandsSatake.degreeClasses`.

## Main results

* `LanglandsSatake.iSupIndep_degreeClasses`
* `LanglandsSatake.degreeProjection_pullback_comp`
* `LanglandsSatake.degreeProjection_external`
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian TopologicalSpace AlgebraicGeometry DerivedGeometry
  ClassicalLanglands

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt

section Projections

variable {T : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} {V W : Opens T}
  (hV : IsClosed (V : Set T)) (hW : IsClosed (W : Set T)) {A B : SheafOfModules.{u} R} {n : ℕ}

/-- Following a class by two projections is following it by that of the intersection. -/
theorem comp_clopenProjection_comp (x : Ext A B n) :
    (x.comp (Ext.mk₀ ((clopenProjection R hV).app B)) (add_zero n)).comp
        (Ext.mk₀ ((clopenProjection R hW).app B)) (add_zero n) =
      x.comp (Ext.mk₀ ((clopenProjection R (W := V ⊓ W) (hV.inter hW)).app B)) (add_zero n) := by
  rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, ← NatTrans.comp_app,
    clopenProjection_comp]

variable {V' W' : Opens T}

/-- Two projections after a class only depend on the intersection. -/
theorem comp_clopenProjection_comp_congr {hV' : IsClosed (V' : Set T)}
    {hW' : IsClosed (W' : Set T)} (h : V ⊓ W = V' ⊓ W') (x : Ext A B n) :
    (x.comp (Ext.mk₀ ((clopenProjection R hV).app B)) (add_zero n)).comp
        (Ext.mk₀ ((clopenProjection R hW).app B)) (add_zero n) =
      (x.comp (Ext.mk₀ ((clopenProjection R hV').app B)) (add_zero n)).comp
        (Ext.mk₀ ((clopenProjection R hW').app B)) (add_zero n) := by
  rw [comp_clopenProjection_comp, comp_clopenProjection_comp,
    clopenProjection_congr h _ (hV'.inter hW')]

end Projections

section Composite

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasExt.{w₁} C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasExt.{w₂} D] (F : C ⥤ D) [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- An endomorphism after a class is one after its composite, when the next class commutes. -/
theorem mapExactFunctor_comp_mk₀_comp {A M : C} {N : D} {i j n : ℕ} (x : Ext A M i) (e : M ⟶ M)
    (z : Ext (F.obj M) N j) (f : N ⟶ N) (h : i + j = n)
    (hef : (Ext.mk₀ (F.map e)).comp z (zero_add j) = z.comp (Ext.mk₀ f) (add_zero j)) :
    ((x.comp (Ext.mk₀ e) (add_zero i)).mapExactFunctor F).comp z h =
      ((x.mapExactFunctor F).comp z h).comp (Ext.mk₀ f) (add_zero n) := by
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_second_deg_zero, hef,
    Ext.comp_assoc_of_third_deg_zero]

end Composite

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- The part of dimension `n - e`. -/
def degreeLocus (e : ℤ) (n : ℕ) : X.left.Opens :=
  ⨆ (d : ℕ) (_ : (d : ℤ) + e = n), dimensionLocus X d

variable {X} [Smooth X.hom]

/-- At a point of dimension `m` the part of dimension `n - e` is read off. -/
theorem mem_degreeLocus_iff {e : ℤ} {n m : ℕ} {x : X.left} (hm : x ∈ dimensionLocus X m) :
    x ∈ degreeLocus X e n ↔ (m : ℤ) + e = n := by
  refine ⟨fun hx => ?_, fun h => Opens.mem_iSup.2 ⟨m, Opens.mem_iSup.2 ⟨h, hm⟩⟩⟩
  obtain ⟨d, hd⟩ := Opens.mem_iSup.1 hx
  obtain ⟨h, hd⟩ := Opens.mem_iSup.1 hd
  obtain rfl := dimensionLocus_unique hm hd
  exact h

theorem isClosed_degreeLocus (e : ℤ) (n : ℕ) : IsClosed (degreeLocus X e n : Set X.left) := by
  refine isClosed_iff_nhds.2 fun x hx => ?_
  obtain ⟨m, hm⟩ := exists_mem_dimensionLocus (X := X) x
  obtain ⟨y, hym, hy⟩ := hx _ ((dimensionLocus X m).isOpen.mem_nhds hm)
  exact (mem_degreeLocus_iff hm).2 ((mem_degreeLocus_iff hym).1 hy)

theorem degreeLocus_inf_of_ne {e e' : ℤ} (h : e ≠ e') (n : ℕ) :
    degreeLocus X e n ⊓ degreeLocus X e' n = ⊥ :=
  eq_bot_iff.2 fun x ⟨hx, hx'⟩ => by
    obtain ⟨m, hm⟩ := exists_mem_dimensionLocus (X := X) x
    have := (mem_degreeLocus_iff hm).1 hx
    have := (mem_degreeLocus_iff hm).1 hx'
    omega

section Pieces

variable (e : ℤ) (A M : SheafOfModules.{u} (differentialOperatorSheaf X))

/-- The component of degree `e` of a family of classes. -/
def degreeProjection : (∀ n, Ext A M n) →ₗ[k] ∀ n, Ext A M n :=
  LinearMap.pi fun n => (Ext.mk₀ ((clopenProjection (differentialOperatorSheaf X)
    (isClosed_degreeLocus e n)).app M)).postcompOfLinear k A (add_zero n) ∘ₗ LinearMap.proj n

/-- The families of degree `e`. -/
def degreeClasses : Submodule k (∀ n, Ext A M n) :=
  LinearMap.eqLocus (degreeProjection e A M) LinearMap.id

variable {e A M}

theorem degreeProjection_apply (x : ∀ n, Ext A M n) (n : ℕ) :
    degreeProjection e A M x n = (x n).comp (Ext.mk₀ ((clopenProjection
      (differentialOperatorSheaf X) (isClosed_degreeLocus e n)).app M)) (add_zero n) :=
  rfl

theorem mem_degreeClasses_iff {x : ∀ n, Ext A M n} :
    x ∈ degreeClasses e A M ↔ degreeProjection e A M x = x :=
  Iff.rfl

/-- The components are of their degree. -/
theorem degreeProjection_mem (x : ∀ n, Ext A M n) :
    degreeProjection e A M x ∈ degreeClasses e A M :=
  mem_degreeClasses_iff.2 <| funext fun n => by
    simp only [degreeProjection_apply]
    rw [comp_clopenProjection_comp,
      clopenProjection_congr (inf_idem _) _ (isClosed_degreeLocus e n)]

/-- A family of another degree has no component. -/
theorem degreeProjection_eq_zero {e' : ℤ} (h : e' ≠ e) {x : ∀ n, Ext A M n}
    (hx : x ∈ degreeClasses e' A M) : degreeProjection e A M x = 0 := by
  rw [← mem_degreeClasses_iff.1 hx]
  funext n
  simp only [degreeProjection_apply]
  rw [comp_clopenProjection_comp, clopenProjection_congr (degreeLocus_inf_of_ne h n) _
    (by rw [Opens.coe_bot]; exact isClosed_empty), clopenProjection_bot]
  exact (congrArg (fun z => (x n).comp z (add_zero n)) (Ext.mk₀_zero _ _)).trans
    (Ext.comp_zero _ _ _ _ _)

/-- **The degrees are independent.** -/
theorem iSupIndep_degreeClasses : iSupIndep fun e => degreeClasses e A M := fun e => by
  refine Submodule.disjoint_def.2 fun x hx hx' => ?_
  have : ⨆ (e') (_ : e' ≠ e), degreeClasses e' A M ≤ LinearMap.ker (degreeProjection e A M) :=
    iSup₂_le fun e' h y hy => degreeProjection_eq_zero h hy
  exact (mem_degreeClasses_iff.1 hx).symm.trans (this hx')

/-- The components commute with maps of the target. -/
theorem degreeProjection_gradedPost (x : ∀ n, Ext A M n)
    {N : SheafOfModules.{u} (differentialOperatorSheaf X)} (g : M ⟶ N) :
    degreeProjection e A N (gradedPost x g) = gradedPost (degreeProjection e A M x) g :=
  funext fun n => by
    simp only [degreeProjection_apply, gradedPost, Ext.comp_assoc_of_second_deg_zero,
      Ext.mk₀_comp_mk₀]
    exact congrArg (fun f => (x n).comp (Ext.mk₀ f) (add_zero n))
      ((clopenProjection _ (isClosed_degreeLocus e n)).naturality g)

/-- The components commute with maps of the source. -/
theorem degreeProjection_gradedPre {A' : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (g : A' ⟶ A) (x : ∀ n, Ext A M n) :
    degreeProjection e A' M (gradedPre g x) = gradedPre g (degreeProjection e A M x) :=
  funext fun _ => Ext.comp_assoc_of_third_deg_zero _ _ _ _

end Pieces

section Pullback

variable {Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] (g : X ⟶ Y)
  [PreservesFiniteLimits (transferBimodule g).sheafTensorOnSheaves]
  [PreservesFiniteColimits (transferBimodule g).sheafTensorOnSheaves]
  {A M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf X)} {δ : ℕ}
  {z : ∀ n, Ext ((transferBimodule g).sheafTensorOnSheaves.obj M) N n}

/-- **Inverse image followed by classes of the codimensions `δ + q` lowers degrees by `δ`.** -/
theorem degreeProjection_pullback_comp (hz : z ∈ codimensionClasses g δ M N)
    (x : ∀ n, Ext A M n) (e : ℤ) :
    degreeProjection (e - δ) _ N
        (gradedComp (gradedMap (transferBimodule g).sheafTensorOnSheaves x) z) =
      gradedComp (gradedMap (transferBimodule g).sheafTensorOnSheaves
        (degreeProjection e A M x)) z := by
  funext n
  simp only [degreeProjection_apply, gradedComp_eq, finset_sum_comp]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  have hq := (mem_codimensionClasses_iff_post (f := g) (δ := δ) (M := M) (N := N) (x := z)).1 hz p.2
  have hW : IsClosed ((g.left ⁻¹ᵁ degreeLocus Y e p.1 : X.left.Opens) : Set X.left) :=
    (isClosed_degreeLocus e p.1).preimage g.left.continuous
  have key : g.left ⁻¹ᵁ degreeLocus Y e p.1 ⊓ codimensionLocus g δ p.2 =
      codimensionLocus g δ p.2 ⊓ degreeLocus X (e - δ) n := by
    ext x
    obtain ⟨m, hm⟩ := exists_mem_dimensionLocus (X := X) x
    obtain ⟨m', hm'⟩ := exists_mem_dimensionLocus (X := Y) (g.left x)
    simp only [codimensionLocus_eq_relativeDimensionPart, Opens.coe_inf, Set.mem_inter_iff,
      SetLike.mem_coe, mem_relativeDimensionPart_iff g hm hm', mem_degreeLocus_iff hm]
    rw [show x ∈ g.left ⁻¹ᵁ degreeLocus Y e p.1 ↔ (m' : ℤ) + e = p.1 from mem_degreeLocus_iff hm']
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> omega
  simp only [compIn, dif_pos hp', gradedMap, degreeProjection_apply]
  refine Eq.trans ?_ (mapExactFunctor_comp_mk₀_comp _ (x p.1) _ (z p.2)
    ((clopenProjection (differentialOperatorSheaf X) hW).app N) hp' ?_).symm
  · rw [show ((x p.1).mapExactFunctor _).comp (z p.2) hp' =
      (((x p.1).mapExactFunctor _).comp (z p.2) hp').comp
        (Ext.mk₀ ((clopenProjection (differentialOperatorSheaf X)
          (isClosed_codimensionLocus g δ p.2)).app N)) (add_zero n) by
        rw [Ext.comp_assoc_of_third_deg_zero, hq]]
    exact comp_clopenProjection_comp_congr _ _ (key.symm.trans (inf_comm _ _)) _
  · rw [sheafTensorOnSheaves_map_clopenProjection (transferBimodule g)
      (isClosed_degreeLocus e p.1) hW]
    exact mk₀_clopenProjection_comp hW (z p.2)

end Pullback

section External

variable {Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] [Smooth (X ⨯ Y).hom]
  (F : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Y) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf (X ⨯ Y)))
  [∀ M, (F.obj M).Additive] [∀ N, (F.flip.obj N).Additive]
  [∀ M, PreservesFiniteLimits (F.obj M)] [∀ M, PreservesFiniteColimits (F.obj M)]
  [∀ N, PreservesFiniteLimits (F.flip.obj N)] [∀ N, PreservesFiniteColimits (F.flip.obj N)]
  (hl : ∀ M N (W : X.left.Opens) (hW : IsClosed (W : Set X.left)),
    (F.map ((clopenProjection _ hW).app M)).app N =
      (clopenProjection (differentialOperatorSheaf (X ⨯ Y))
        (W := (prod.fst : X ⨯ Y ⟶ X).left ⁻¹ᵁ W)
        (hW.preimage (prod.fst : X ⨯ Y ⟶ X).left.continuous)).app ((F.obj M).obj N))
  (hr : ∀ M N (W : Y.left.Opens) (hW : IsClosed (W : Set Y.left)),
    (F.obj M).map ((clopenProjection _ hW).app N) =
      (clopenProjection (differentialOperatorSheaf (X ⨯ Y))
        (W := (prod.snd : X ⨯ Y ⟶ Y).left ⁻¹ᵁ W)
        (hW.preimage (prod.snd : X ⨯ Y ⟶ Y).left.continuous)).app ((F.obj M).obj N))
  {A M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {B N : SheafOfModules.{u} (differentialOperatorSheaf Y)}

include hl hr

set_option maxHeartbeats 400000 in
-- the functors of one variable of the bifunctor are compared by unfolding
/-- **External products add degrees.** -/
theorem degreeProjection_external (x : ∀ n, Ext A M n) {y : ∀ n, Ext B N n} (e : ℤ) {e' : ℤ}
    (hy : y ∈ degreeClasses e' B N) :
    degreeProjection (e + e') _ _
        (gradedComp (gradedMap (F.flip.obj B) x) (gradedMap (F.obj M) y)) =
      gradedComp (gradedMap (F.flip.obj B) (degreeProjection e A M x))
        (gradedMap (F.obj M) y) := by
  rw [← mem_degreeClasses_iff.1 hy]
  funext n
  simp only [degreeProjection_apply, gradedComp_eq, finset_sum_comp]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  have key : (prod.snd : X ⨯ Y ⟶ Y).left ⁻¹ᵁ degreeLocus Y e' p.2 ⊓
        (prod.fst : X ⨯ Y ⟶ X).left ⁻¹ᵁ degreeLocus X e p.1 =
      (prod.snd : X ⨯ Y ⟶ Y).left ⁻¹ᵁ degreeLocus Y e' p.2 ⊓
        degreeLocus (X ⨯ Y) (e + e') n := by
    ext x
    obtain ⟨m, hm⟩ := exists_mem_dimensionLocus (X := X) ((prod.fst : X ⨯ Y ⟶ X).left x)
    obtain ⟨m', hm'⟩ := exists_mem_dimensionLocus (X := Y) ((prod.snd : X ⨯ Y ⟶ Y).left x)
    simp only [Opens.coe_inf, Set.mem_inter_iff, SetLike.mem_coe,
      mem_degreeLocus_iff (mem_dimensionLocus_prod hm hm')]
    rw [show x ∈ (prod.fst : X ⨯ Y ⟶ X).left ⁻¹ᵁ degreeLocus X e p.1 ↔ (m : ℤ) + e = p.1 from
        mem_degreeLocus_iff hm,
      show x ∈ (prod.snd : X ⨯ Y ⟶ Y).left ⁻¹ᵁ degreeLocus Y e' p.2 ↔ (m' : ℤ) + e' = p.2 from
        mem_degreeLocus_iff hm']
    push_cast
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> omega
  simp only [compIn, dif_pos hp', gradedMap, degreeProjection_apply]
  let PY := clopenProjection (differentialOperatorSheaf (X ⨯ Y))
    (W := (prod.snd : X ⨯ Y ⟶ Y).left ⁻¹ᵁ degreeLocus Y e' p.2)
    ((isClosed_degreeLocus e' p.2).preimage (prod.snd : X ⨯ Y ⟶ Y).left.continuous)
  let PX := clopenProjection (differentialOperatorSheaf (X ⨯ Y))
    (W := (prod.fst : X ⨯ Y ⟶ X).left ⁻¹ᵁ degreeLocus X e p.1)
    ((isClosed_degreeLocus e p.1).preimage (prod.fst : X ⨯ Y ⟶ X).left.continuous)
  have hy' : ((y p.2).comp (Ext.mk₀ ((clopenProjection (differentialOperatorSheaf Y)
        (isClosed_degreeLocus e' p.2)).app N)) (add_zero p.2)).mapExactFunctor (F.obj M) =
      ((y p.2).mapExactFunctor (F.obj M)).comp (Ext.mk₀ (PY.app ((F.obj M).obj N)))
        (add_zero p.2) := by
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, hr]
  have hx' : (Ext.mk₀ ((F.flip.obj B).map ((clopenProjection (differentialOperatorSheaf X)
        (isClosed_degreeLocus e p.1)).app M))).comp
        (((y p.2).mapExactFunctor (F.obj M)).comp (Ext.mk₀ (PY.app ((F.obj M).obj N)))
          (add_zero p.2)) (zero_add p.2) =
      (((y p.2).mapExactFunctor (F.obj M)).comp (Ext.mk₀ (PY.app ((F.obj M).obj N)))
          (add_zero p.2)).comp (Ext.mk₀ (PX.app ((F.obj M).obj N))) (add_zero p.2) := by
    have e₁ : (F.flip.obj B).map ((clopenProjection (differentialOperatorSheaf X)
        (isClosed_degreeLocus e p.1)).app M) = PX.app ((F.obj M).obj B) :=
      hl M B _ (isClosed_degreeLocus e p.1)
    have e₂ := mk₀_clopenProjection_comp (R := differentialOperatorSheaf (X ⨯ Y))
      (W := (prod.fst : X ⨯ Y ⟶ X).left ⁻¹ᵁ degreeLocus X e p.1)
      ((isClosed_degreeLocus e p.1).preimage (prod.fst : X ⨯ Y ⟶ X).left.continuous)
      (A := (F.obj M).obj B) (B := (F.obj M).obj N)
      (((y p.2).mapExactFunctor (F.obj M)).comp (Ext.mk₀ (PY.app ((F.obj M).obj N)))
          (add_zero p.2))
    rw [e₁]
    exact e₂
  rw [hy']
  refine Eq.trans ?_ (mapExactFunctor_comp_mk₀_comp (F.flip.obj B) (x p.1) _ _
    (PX.app ((F.obj M).obj N)) hp' hx').symm
  let y₁ := (y p.2).mapExactFunctor (F.obj M)
  let x₁ := (x p.1).mapExactFunctor (F.flip.obj B)
  have e₃ : ∀ f : (F.obj M).obj N ⟶ (F.obj M).obj N, x₁.comp (y₁.comp (Ext.mk₀ f) (add_zero p.2)) hp' =
      (x₁.comp y₁ hp').comp (Ext.mk₀ f) (add_zero n) := fun f =>
    (Ext.comp_assoc_of_third_deg_zero x₁ y₁ (Ext.mk₀ f) hp').symm
  have e₄ := comp_clopenProjection_comp_congr
    (R := differentialOperatorSheaf (X ⨯ Y))
    (hV := (isClosed_degreeLocus e' p.2).preimage (prod.snd : X ⨯ Y ⟶ Y).left.continuous)
    (hW := isClosed_degreeLocus (e + e') n)
    (V' := (prod.snd : X ⨯ Y ⟶ Y).left ⁻¹ᵁ degreeLocus Y e' p.2)
    (W' := (prod.fst : X ⨯ Y ⟶ X).left ⁻¹ᵁ degreeLocus X e p.1)
    (hV' := (isClosed_degreeLocus e' p.2).preimage (prod.snd : X ⨯ Y ⟶ Y).left.continuous)
    (hW' := (isClosed_degreeLocus e p.1).preimage (prod.fst : X ⨯ Y ⟶ X).left.continuous)
    key.symm (x₁.comp y₁ hp')
  change (x₁.comp (y₁.comp (Ext.mk₀ (PY.app ((F.obj M).obj N))) (add_zero p.2)) hp').comp
      (Ext.mk₀ ((clopenProjection (differentialOperatorSheaf (X ⨯ Y))
        (isClosed_degreeLocus (e + e') n)).app ((F.obj M).obj N))) (add_zero n) =
    (x₁.comp (y₁.comp (Ext.mk₀ (PY.app ((F.obj M).obj N))) (add_zero p.2)) hp').comp
      (Ext.mk₀ (PX.app ((F.obj M).obj N))) (add_zero n)
  rw [e₃]
  exact e₄

end External

end LanglandsSatake

end
