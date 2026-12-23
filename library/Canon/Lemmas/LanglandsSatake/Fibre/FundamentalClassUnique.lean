import Canon.Lemmas.LanglandsSatake.Fibre.FundamentalClass

/-!
# Fundamental classes are unique up to an automorphism of the structure module

The components of a fundamental class compose bijectively. So two fundamental classes of a closed
immersion of constant codimension have the codimension as degree and differ by an automorphism of
`O_X`, that is by a locally constant unit.

## Main results

* `LanglandsSatake.bijective_parts_of_isFundamentalClass`
* `LanglandsSatake.degree_eq_of_isFundamentalClass`
* `LanglandsSatake.exists_iso_of_isFundamentalClass`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement

namespace LanglandsSatake

section Sum

variable {C : Type*} [Category C] [Abelian C] [HasExt C] {ι : Type*} {A B : C} {c : ℕ}

/-- A class is the sum of its components at projections adding up to the identity of the source. -/
theorem sum_mk₀_comp_eq (t : Finset ι) (f : ι → (A ⟶ A)) (hf : ∑ i ∈ t, f i = 𝟙 A)
    (z : Ext A B c) : ∑ i ∈ t, (Ext.mk₀ (f i)).comp z (zero_add c) = z := by
  have := map_sum (((Ext.bilinearComp A A B 0 c c (zero_add c)).flip z).comp
    (Ext.addEquiv₀ (X := A) (Y := A)).symm.toAddMonoidHom) f t
  rw [hf] at this
  exact this.symm.trans (Ext.mk₀_id_comp z)

/-- A class is the sum of its components at projections adding up to the identity of the target. -/
theorem sum_comp_mk₀_eq (t : Finset ι) (f : ι → (B ⟶ B)) (hf : ∑ i ∈ t, f i = 𝟙 B)
    (z : Ext A B c) : ∑ i ∈ t, z.comp (Ext.mk₀ (f i)) (add_zero c) = z := by
  have := map_sum (((Ext.bilinearComp A B B c 0 c (add_zero c)) z).comp
    (Ext.addEquiv₀ (X := B) (Y := B)).symm.toAddMonoidHom) f t
  rw [hf] at this
  exact this.symm.trans (Ext.comp_mk₀_id z)

end Sum

attribute [local instance] sectionsAlgebra SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] (g : X ⟶ Y)
  [PreservesFiniteLimits (pushforwardDModule g)] [PreservesFiniteColimits (pushforwardDModule g)]
  {c : ℕ}

omit [CharZero k] [Smooth Y.hom] [PreservesFiniteLimits (pushforwardDModule g)]
  [PreservesFiniteColimits (pushforwardDModule g)] in
/-- The structure module of an occurring dimension is not zero. -/
theorem not_isZero_structureModuleOfDim {n : ℕ} (hn : dimensionLocus X n ≠ ⊥) :
    ¬ IsZero (structureModuleOfDim X n) := fun h => by
  let D := dimensionLocus X n
  obtain ⟨x, hx⟩ : ∃ x, x ∈ D := by
    by_contra h'
    exact hn (eq_bot_iff.2 fun x hx => (h' ⟨x, hx⟩).elim)
  have : Nonempty D := ⟨⟨x, hx⟩⟩
  have h0 := congrArg Subtype.val
    (congrArg (fun q => (q.val.app (op D)).hom ((1 : Γ(X.left, D)) : (structureModule X).val.obj _))
      (h.eq_of_tgt (structureModuleRetraction X n) 0))
  change restrictSections X le_top (dimensionFunction X n) * (1 : Γ(X.left, D)) = 0 at h0
  rw [mul_one, dimensionFunction_restrict X n le_rfl, if_pos rfl] at h0
  exact one_ne_zero h0

omit [CharZero k] [Smooth Y.hom] [PreservesFiniteLimits (pushforwardDModule g)]
  [PreservesFiniteColimits (pushforwardDModule g)] in
/-- A part is the retraction followed by the inclusion. -/
theorem structureModuleRetraction_sectionsSupportedInι (n : ℕ) :
    structureModuleRetraction X n ≫ sectionsSupportedInι (structureModule X) (dimensionLocus X n) =
      dimensionProjection X n :=
  structureEnd_ext X fun _ _ => rfl

/-- **The components of a fundamental class compose bijectively.** -/
theorem bijective_parts_of_isFundamentalClass
    {γ : Ext (structureModule Y) ((pushforwardDModule g).obj (structureModule X)) c}
    (hγ : IsFundamentalClass γ) (n : ℕ) (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    {l q : ℕ} (h : c + l = q) :
    Function.Bijective fun x : Ext (structureModuleOfDim X n) M l =>
      (gysinClassPart γ (n + c) n).comp (x.mapExactFunctor (pushforwardDModule g)) h := by
  classical
  subst h
  let e : ℤ := (l : ℤ) - n
  let v₀ (x : Ext (structureModuleOfDim X n) M l) :
      IntExt (structureModuleOfDim X n) M ((n : ℤ) + e) :=
    fun l' => (show l = l'.1 by have := l'.2; omega) ▸ x
  let v (x : Ext (structureModuleOfDim X n) M l) :
      ∀ n : ℕ, IntExt (structureModuleOfDim X n) M ((n : ℤ) + e) := Pi.single n (v₀ x)
  have hv : ∀ x, v x n ⟨l, by omega⟩ = x := fun x => (congrFun (Pi.single_eq_same
    (M := fun n : ℕ => IntExt (structureModuleOfDim X n) M ((n : ℤ) + e)) n (v₀ x))
      ⟨l, by omega⟩).trans rfl
  constructor
  · intro x y hxy
    suffices h : v x = v y by rw [← hv x, h, hv]
    refine (hγ e M).1 (funext fun p => funext fun m => ?_)
    by_cases hp : c ≤ p ∧ p - c = n
    · obtain rfl : p = n + c := by omega
      obtain ⟨m, hm⟩ := m
      obtain rfl : m = c + l := by omega
      refine (gysinMap_apply_part g γ (v x) n _ ⟨l, by omega⟩ rfl).trans
        (Eq.trans ?_ (gysinMap_apply_part g γ (v y) n _ ⟨l, by omega⟩ rfl).symm)
      rw [hv, hv]
      exact hxy
    · have h0 : ∀ x, ((gysinMap γ e).app M).hom (v x) p = 0 := fun x => by
        change gysinPart γ e p M (v x) = 0
        rw [gysinPart]
        split_ifs with hc
        · have h' : v x (p - c) = 0 := Pi.single_eq_of_ne
            (M := fun n : ℕ => IntExt (structureModuleOfDim X n) M ((n : ℤ) + e))
            (fun h => hp ⟨hc, h⟩) (v₀ x)
          rw [LinearMap.comp_apply, LinearMap.proj_apply, h', map_zero]
        · rfl
      rw [h0 x, h0 y]
  · intro z
    let z₀ : IntExt (structureModuleOfDim Y (n + c)) ((pushforwardDModule g).obj M)
        (((n + c : ℕ) : ℤ) + e) := fun m => (show c + l = m.1 by have := m.2; omega) ▸ z
    let Z : ∀ p : ℕ, IntExt (structureModuleOfDim Y p) ((pushforwardDModule g).obj M)
        ((p : ℤ) + e) := Pi.single (n + c) z₀
    obtain ⟨x, hx⟩ := (hγ e M).2 Z
    refine ⟨x n ⟨l, by omega⟩, (gysinMap_apply_part g γ x n ⟨c + l, by omega⟩ _ rfl).symm.trans ?_⟩
    rw [hx]
    exact (congrFun (Pi.single_eq_same (M := fun p : ℕ => IntExt (structureModuleOfDim Y p)
      ((pushforwardDModule g).obj M) ((p : ℤ) + e)) (n + c) z₀) _).trans rfl

variable [QuasiCompact X.hom] [QuasiCompact Y.hom] [IsClosedImmersion g.left]
  (hc : ∀ n, dimensionLocus X n ≤ g.left ⁻¹ᵁ dimensionLocus Y (n + c))

omit [QuasiCompact X.hom] [PreservesFiniteLimits (pushforwardDModule g)]
  [PreservesFiniteColimits (pushforwardDModule g)] in
include hc in
/-- Only the parts `(n + c, n)` of a class are not zero. -/
theorem gysinClassPart_eq_zero {c' p n : ℕ}
    (γ : Ext (structureModule Y) ((pushforwardDModule g).obj (structureModule X)) c')
    (h : p ≠ n + c) : gysinClassPart γ p n = 0 := by
  let : ∀ Z : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Z)) :=
    fun Z => HasDerivedCategory.standard _
  exact (subsingleton_ext_pushforward_of_isZeroOn g
    (isZeroOn_structureModuleOfDim (preimage_inf_dimensionLocus_eq_bot g hc h)) c').elim _ _

omit [QuasiCompact X.hom] in
include hc in
/-- **The degree of a fundamental class is the codimension.** -/
theorem degree_eq_of_isFundamentalClass {c' : ℕ}
    {γ : Ext (structureModule Y) ((pushforwardDModule g).obj (structureModule X)) c'}
    (hγ : IsFundamentalClass γ) {n : ℕ} (hn : dimensionLocus X n ≠ ⊥) : c' = c := by
  by_contra hne
  have h0 := gysinClassPart_eq_zero g hc γ (p := n + c') (n := n) (by omega)
  have := (bijective_parts_of_isFundamentalClass g hγ n (structureModuleOfDim X n)
    (add_zero c')).1 (a₁ := Ext.mk₀ (𝟙 _)) (a₂ := 0) (by simp [h0])
  refine not_isZero_structureModuleOfDim hn ((IsZero.iff_id_eq_zero _).2 ?_)
  exact (Ext.mk₀_bijective _ _).1 (this.trans (Ext.mk₀_zero _ _).symm)

omit [PreservesFiniteLimits (pushforwardDModule g)]
  [PreservesFiniteColimits (pushforwardDModule g)] in
include hc in
/-- Classes with equal parts are equal. -/
theorem ext_gysinClassPart
    {γ γ' : Ext (structureModule Y) ((pushforwardDModule g).obj (structureModule X)) c}
    (h : ∀ n, gysinClassPart γ (n + c) n = gysinClassPart γ' (n + c) n) : γ = γ' := by
  classical
  let F := pushforwardDModule g
  obtain ⟨s, hs⟩ := exists_dimensionLocus_le X
  obtain ⟨t, ht⟩ := exists_dimensionLocus_le Y
  let rX := fun n => Ext.mk₀ (F.map (structureModuleRetraction X n))
  have hr : ∀ n, γ.comp (rX n) (add_zero c) = γ'.comp (rX n) (add_zero c) := fun n => by
    have key : ∀ z : Ext (structureModule Y) (F.obj (structureModuleOfDim X n)) c, z =
        ∑ p ∈ t, (Ext.mk₀ (structureModuleRetraction Y p)).comp ((Ext.mk₀ (sectionsSupportedInι
          (structureModule Y) (dimensionLocus Y p))).comp z (zero_add c)) (zero_add c) :=
      fun z => by
      simp only [Ext.mk₀_comp_mk₀_assoc, structureModuleRetraction_sectionsSupportedInι]
      exact (sum_mk₀_comp_eq t (dimensionProjection Y) (sum_dimensionProjection Y ht) z).symm
    rw [key (γ.comp _ _), key (γ'.comp _ _)]
    refine Finset.sum_congr rfl fun p _ => congrArg (fun z => Ext.comp _ z _) ?_
    change gysinClassPart γ p n = gysinClassPart γ' p n
    by_cases hp : p = n + c
    · exact hp ▸ h n
    · rw [gysinClassPart_eq_zero g hc γ hp, gysinClassPart_eq_zero g hc γ' hp]
  have key : ∀ z : Ext (structureModule Y) (F.obj (structureModule X)) c, z =
      ∑ n ∈ s, (z.comp (rX n) (add_zero c)).comp (Ext.mk₀ (F.map (sectionsSupportedInι
        (structureModule X) (dimensionLocus X n)))) (add_zero c) := fun z => by
    simp only [Ext.comp_assoc_of_third_deg_zero, rX, Ext.mk₀_comp_mk₀, ← Functor.map_comp,
      structureModuleRetraction_sectionsSupportedInι]
    exact (sum_comp_mk₀_eq s (fun n => F.map (dimensionProjection X n))
      (by rw [← Functor.map_sum, sum_dimensionProjection X hs, F.map_id]) z).symm
  rw [key γ, key γ']
  simp only [hr]

omit [QuasiCompact X.hom] [QuasiCompact Y.hom] [IsClosedImmersion g.left] in
/-- On each part two fundamental classes differ by an automorphism. -/
theorem exists_iso_gysinClassPart
    {γ γ' : Ext (structureModule Y) ((pushforwardDModule g).obj (structureModule X)) c}
    (hγ : IsFundamentalClass γ) (hγ' : IsFundamentalClass γ') (n : ℕ) :
    ∃ a : structureModuleOfDim X n ≅ structureModuleOfDim X n,
      gysinClassPart γ' (n + c) n = (gysinClassPart γ (n + c) n).comp
        (Ext.mk₀ ((pushforwardDModule g).map a.hom)) (add_zero c) := by
  have hex : ∀ {δ δ' : Ext (structureModule Y) ((pushforwardDModule g).obj (structureModule X)) c},
      IsFundamentalClass δ → ∃ a : structureModuleOfDim X n ⟶ structureModuleOfDim X n,
        gysinClassPart δ' (n + c) n = (gysinClassPart δ (n + c) n).comp
          (Ext.mk₀ ((pushforwardDModule g).map a)) (add_zero c) := by
    intro δ δ' hδ
    obtain ⟨a, ha⟩ := (bijective_parts_of_isFundamentalClass g hδ n _ (add_zero c)).2
      (gysinClassPart δ' (n + c) n)
    obtain ⟨a, rfl⟩ := (Ext.mk₀_bijective _ _).2 a
    exact ⟨a, ha.symm.trans (congrArg (fun z => Ext.comp _ z _) (Ext.mapExactFunctor_mk₀ _ _))⟩
  obtain ⟨a, ha⟩ := hex (δ' := γ') hγ
  obtain ⟨b, hb⟩ := hex (δ' := γ) hγ'
  have hid : ∀ {δ : Ext (structureModule Y) ((pushforwardDModule g).obj (structureModule X)) c},
      IsFundamentalClass δ → ∀ f : structureModuleOfDim X n ⟶ structureModuleOfDim X n,
        gysinClassPart δ (n + c) n = (gysinClassPart δ (n + c) n).comp
          (Ext.mk₀ ((pushforwardDModule g).map f)) (add_zero c) → f = 𝟙 _ := by
    intro δ hδ f hf
    refine (Ext.mk₀_bijective _ _).1
      ((bijective_parts_of_isFundamentalClass g hδ n _ (add_zero c)).1 ?_)
    dsimp only
    rw [Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, ← hf, CategoryTheory.Functor.map_id,
      Ext.comp_mk₀_id]
  exact ⟨⟨a, b, hid hγ _ (by rw [Functor.map_comp, ← Ext.mk₀_comp_mk₀,
      ← Ext.comp_assoc_of_third_deg_zero, ← ha, ← hb]),
    hid hγ' _ (by rw [Functor.map_comp, ← Ext.mk₀_comp_mk₀,
      ← Ext.comp_assoc_of_third_deg_zero, ← hb, ← ha])⟩, ha⟩

omit [CharZero k] [Smooth Y.hom] [PreservesFiniteLimits (pushforwardDModule g)]
  [PreservesFiniteColimits (pushforwardDModule g)] [QuasiCompact Y.hom]
  [IsClosedImmersion g.left] in
/-- Automorphisms of the parts make one of `O_X`. -/
theorem exists_iso_retraction (a : ∀ n, structureModuleOfDim X n ≅ structureModuleOfDim X n) :
    ∃ A : structureModule X ≅ structureModule X, ∀ n,
      A.hom ≫ structureModuleRetraction X n = structureModuleRetraction X n ≫ (a n).hom := by
  classical
  obtain ⟨s, hs⟩ := exists_dimensionLocus_le X
  let A := fun a : ∀ n, structureModuleOfDim X n ⟶ structureModuleOfDim X n =>
    ∑ n ∈ s, structureModuleRetraction X n ≫ a n ≫
      sectionsSupportedInι (structureModule X) (dimensionLocus X n)
  have hr : ∀ a n, A a ≫ structureModuleRetraction X n = structureModuleRetraction X n ≫ a n :=
    fun a n => by
      simp only [A, Preadditive.sum_comp, Category.assoc]
      rw [Finset.sum_eq_single n (fun m _ hm => by
        simp [sectionsSupportedInι_retraction_of_ne hm]) fun h => ?_]
      · simp [sectionsSupportedInι_retraction_self]
      · exact (isZero_sectionsSupportedIn (structureModule X) (hs n h)).eq_of_tgt _ _
  have hA : ∀ a b, A a ≫ A b = A fun n => a n ≫ b n := fun a b => by
    conv_lhs => rhs; simp only [A]
    simp only [Preadditive.comp_sum, reassoc_of% hr]
    simp only [A, Category.assoc]
  have hA1 : A (fun _ => 𝟙 _) = 𝟙 (structureModule X) := by
    simp only [A, Category.id_comp, structureModuleRetraction_sectionsSupportedInι]
    exact sum_dimensionProjection X hs
  exact ⟨⟨A fun n => (a n).hom, A fun n => (a n).inv, by simp [hA, hA1], by simp [hA, hA1]⟩,
    fun n => hr _ n⟩

include hc in
/-- **Fundamental classes differ by an automorphism of `O_X`.** -/
theorem exists_iso_of_isFundamentalClass
    {γ γ' : Ext (structureModule Y) ((pushforwardDModule g).obj (structureModule X)) c}
    (hγ : IsFundamentalClass γ) (hγ' : IsFundamentalClass γ') :
    ∃ a : structureModule X ≅ structureModule X,
      γ' = γ.comp (Ext.mk₀ ((pushforwardDModule g).map a.hom)) (add_zero c) := by
  choose a ha using exists_iso_gysinClassPart g hγ hγ'
  obtain ⟨A, hA⟩ := exists_iso_retraction a
  refine ⟨A, ext_gysinClassPart g hc fun n => (ha n).trans ?_⟩
  simp only [gysinClassPart, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    ← Functor.map_comp, hA n]

end LanglandsSatake

end
