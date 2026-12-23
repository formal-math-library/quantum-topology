import Canon.Lemmas.GeometricCanonicalBasis.PushforwardIso
import Canon.Lemmas.GeometricCanonicalBasis.Recollement.OpenUnionComplex
import Canon.Lemmas.GeometricCanonicalBasis.Stout

/-!
# Stout perverse sheaves and open subschemes

Nonzero morphisms between stout perverse sheaves are isomorphisms. The restriction of a stout
perverse sheaf to an open subscheme is stout or zero, and conversely stoutness can be checked on two
open subschemes that cover the scheme.

## Main results

* `AdicComplex.IsStout.isIso`: nonzero morphisms between stout perverse sheaves.
* `AdicComplex.IsStout.pullback_of_isOpenImmersion`: the restriction to an open subscheme.
* `isStout_of_openUnion`: stoutness on a union of two open subschemes.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated TopologicalSpace

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {X U V W : Scheme.{u}}

section

variable {K K' : AdicComplex ℓ X}

/-- There are no morphisms of negative degree between perverse sheaves. -/
theorem AdicComplex.IsPerverse.eq_zero_of_lt (hK : K.IsPerverse) (hK' : K'.IsPerverse) {m n : ℤ}
    (h : n < m) (f : K⟦m⟧ ⟶ K'⟦n⟧) : f = 0 := by
  refine (shiftFunctor (AdicComplex ℓ X) (-n)).map_injective
    ((cancel_mono ((shiftShiftNeg K' n).hom)).1 ?_)
  rw [Functor.map_zero, zero_comp]
  exact hK'.eq_zero _ _ (isConstructible_shift (isConstructible_shift hK.isConstructible _) _)
    (supportLE_shift_iff.2 (supportLE_shift_iff.2 (supportLE_mono (by lia) hK.supportLE)))

/-- If two shifts of a nonzero complex are perverse, then they are equal. -/
theorem eq_of_isPerverse_shift (h₀ : ¬ IsZero K) {m n : ℤ} (hm : (K⟦m⟧).IsPerverse)
    (hn : (K⟦n⟧).IsPerverse) : m = n := by
  have key {m n : ℤ} (hm : (K⟦m⟧).IsPerverse) (hn : (K⟦n⟧).IsPerverse) : m ≤ n := by
    by_contra! h
    have e : K⟦m⟧ ≅ (K⟦n⟧)⟦m - n⟧ := (shiftFunctorAdd' _ n (m - n) m (by lia)).app K
    have h₁ : e.inv = 0 := hm.eq_zero _ _ (isConstructible_shift hn.isConstructible _)
      (supportLE_shift_iff.2 (supportLE_mono (by lia) hn.supportLE))
    have h₂ : IsZero (K⟦m⟧) := (IsZero.iff_id_eq_zero _).2 (by rw [← e.hom_inv_id, h₁, comp_zero])
    exact h₀ (((shiftFunctor _ (-m)).map_isZero h₂).of_iso (shiftShiftNeg K m).symm)
  exact le_antisymm (key hm hn) (key hn hm)

/-- Nonzero morphisms between stout perverse sheaves are isomorphisms. -/
theorem AdicComplex.IsStout.isIso [NoetherianSpace X] (hK : K.IsStout) (hK' : K'.IsStout)
    {f : K ⟶ K'} (hf : f ≠ 0) : IsIso f := by
  obtain ⟨F, i, δ, hT⟩ := distinguished_cocone_triangle₁ f
  have hF : (F⟦(1 : ℤ)⟧).SupportLE (-1) := hK'.supportLE f δ _ (rot_of_distTriang _ hT)
    hK.isPerverse.isConstructible hK.isPerverse.supportLE hf
  have hF' : F.IsConstructible := ObjectProperty.ext_of_isTriangulatedClosed₁
    (AdicComplex.IsConstructible (X := X)) _ hT hK.isPerverse.isConstructible
    hK'.isPerverse.isConstructible
  have hi : i = 0 := by
    by_contra hi
    exact hK'.not_isZero ((IsZero.iff_id_eq_zero _).2 (hK'.isPerverse.eq_zero _ _
      hK'.isPerverse.isConstructible (hK.supportLE i f δ hT hF' (supportLE_shift_iff.1 hF) hi)))
  obtain ⟨s, hs⟩ := Triangle.coyoneda_exact₁ _ hT (𝟙 (F⟦(1 : ℤ)⟧)) (by
    change _ ≫ i⟦(1 : ℤ)⟧' = 0
    rw [hi, Functor.map_zero, comp_zero])
  refine (Triangle.isZero₁_iff_isIso₂ _ hT).1 ((IsZero.iff_id_eq_zero _).2
    ((shiftFunctor (AdicComplex ℓ X) (1 : ℤ)).map_injective ?_))
  rw [CategoryTheory.Functor.map_id, Functor.map_zero]
  exact hs.trans ((congrArg (· ≫ δ) (hK'.isPerverse.eq_zero _ s (isConstructible_shift hF' 1)
    hF)).trans zero_comp)

/-- The endomorphisms of a stout perverse sheaf form a local ring. -/
theorem AdicComplex.IsStout.isLocalRing_end [NoetherianSpace X] (hK : K.IsStout) :
    IsLocalRing (End K) := by
  have : Nontrivial (End K) := ⟨1, 0, fun h => hK.not_isZero ((IsZero.iff_id_eq_zero _).2 h)⟩
  refine .of_isUnit_or_isUnit_one_sub_self fun f => ?_
  by_cases hf : f = 0
  · right
    rw [hf, sub_zero]
    exact isUnit_one
  · left
    have := hK.isIso hK hf
    exact (isUnit_iff_isIso f).2 this

end

section

variable [NoetherianSpace X] {k : Type u} [Field k] (a : X ⟶ Spec (.of k)) [LocallyOfFiniteType a]
  (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j] {K : AdicComplex ℓ X}

include a

/-- The restriction of a perverse sheaf to an open subscheme is perverse. -/
theorem AdicComplex.IsPerverse.pullback_of_isOpenImmersion (hK : K.IsPerverse) :
    ((AdicComplex.pullback ℓ j).obj K).IsPerverse where
  isConstructible := hK.isConstructible.pullback j
  supportLE := supportLE_pullback_of_isImmersion a j hK.supportLE
  eq_zero L _ hL hL' := ((AdicComplex.extendByZeroAdjunction ℓ j).homEquiv L K).symm.injective
    ((hK.eq_zero _ _ (isConstructible_extendByZero j hL) (supportLE_extendByZero j hL a hL')).trans
      (hK.eq_zero _ _ (isConstructible_extendByZero j hL)
        (supportLE_extendByZero j hL a hL')).symm)

/-- The restriction of a stout perverse sheaf to an open subscheme is stout or zero. -/
theorem AdicComplex.IsStout.pullback_of_isOpenImmersion (hK : K.IsStout)
    (h₀ : ¬ IsZero ((AdicComplex.pullback ℓ j).obj K)) :
    ((AdicComplex.pullback ℓ j).obj K).IsStout := by
  refine ⟨hK.isPerverse.pullback_of_isOpenImmersion a j, h₀, fun {L C} f g δ hT hL hL' hf => ?_⟩
  let adj := AdicComplex.extendByZeroAdjunction ℓ j
  let f' : (AdicComplex.extendByZero ℓ j).obj L ⟶ K := (adj.homEquiv L K).symm f
  have hf' : f' ≠ 0 := fun h => hf ((adj.homEquiv L K).symm.injective
    (h.trans (by rw [adj.homEquiv_counit, Functor.map_zero, zero_comp])))
  obtain ⟨C', g', δ', hT'⟩ := distinguished_cocone_triangle f'
  have hC' := hK.supportLE f' g' δ' hT' (isConstructible_extendByZero j hL)
    (supportLE_extendByZero j hL a hL') hf'
  have e : adj.unit.app L ≫ (AdicComplex.pullback ℓ j).map f' = f :=
    (adj.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)
  let t := (AdicComplex.pullback ℓ j).map_distinguished _ hT'
  exact supportLE_of_iso (Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _ t hT
    (asIso (adj.unit.app L)).symm (Iso.refl _) ((Category.comp_id _).trans
      ((Iso.eq_inv_comp (asIso (adj.unit.app L))).2 e))))
    (supportLE_pullback_of_isImmersion a j hC')

omit [IsOpenImmersion j] [QuasiCompact j] in
/-- Isomorphisms of schemes respect stout perverse sheaves. -/
theorem AdicComplex.IsStout.pullback_of_isIso [IsIso j] (hK : K.IsStout) :
    ((AdicComplex.pullback ℓ j).obj K).IsStout :=
  have := (AdicComplex.pullbackPushforwardAdjunction ℓ j).isEquivalence_left_of_isEquivalence_right
  hK.pullback_of_isOpenImmersion a j fun h => hK.not_isZero ((IsZero.iff_id_eq_zero _).2
    ((AdicComplex.pullback ℓ j).map_injective (h.eq_of_src _ _)))

end

/-- The cone of a morphism `L ⟶ N` satisfies the support condition that `L⟦1⟧` and `N` satisfy. -/
theorem supportLE_cone {k : Type u} [Field k] (a : X ⟶ Spec (.of k)) [LocallyOfFiniteType a]
    {L N Q : AdicComplex ℓ X} {f : L ⟶ N} {g : N ⟶ Q} {δ : Q ⟶ L⟦(1 : ℤ)⟧} {n : ℤ}
    (hT : Triangle.mk f g δ ∈ distTriang (AdicComplex ℓ X)) (hL : L.SupportLE (n + 1))
    (hN : N.SupportLE n) : Q.SupportLE n :=
  supportLE_of_distTriang a (T := (Triangle.mk f g δ).rotate) (rot_of_distTriang _ hT) hN
    (supportLE_shift_iff.2 hL)

section

variable {j₁ : U ⟶ X} {j₂ : V ⟶ X} [IsImmersion j₁] [IsImmersion j₂] [QuasiCompact j₁]
  [QuasiCompact j₂] (h : ∀ x, x ∈ Set.range j₁ ∨ x ∈ Set.range j₂)

include h

/-- The support condition and constructibility can be checked on two subschemes. -/
theorem isConstructible_and_supportLE_of_forall [NoetherianSpace X] {k : Type u} [Field k]
    (a : X ⟶ Spec (.of k)) [LocallyOfFiniteType a] {K : AdicComplex ℓ X} {n : ℤ}
    (h₁ : ((AdicComplex.pullback ℓ j₁).obj K).IsConstructible)
    (h₂ : ((AdicComplex.pullback ℓ j₂).obj K).IsConstructible)
    (h₁' : AdicComplex.SupportLE ((AdicComplex.pullback ℓ j₁).obj K) n)
    (h₂' : AdicComplex.SupportLE ((AdicComplex.pullback ℓ j₂).obj K) n) :
    K.IsConstructible ∧ K.SupportLE n := by
  let Z (b : Bool) : Scheme.{u} := match b with | true => U | false => V
  let i (b : Bool) : Z b ⟶ X := match b with | true => j₁ | false => j₂
  have (b : Bool) : IsImmersion (i b) := match b with
    | true => inferInstanceAs (IsImmersion j₁)
    | false => inferInstanceAs (IsImmersion j₂)
  have (b : Bool) : QuasiCompact (i b) := match b with
    | true => inferInstanceAs (QuasiCompact j₁)
    | false => inferInstanceAs (QuasiCompact j₂)
  have hi (x : X) : ∃ b, x ∈ Set.range (i b) := (h x).elim (⟨true, ·⟩) (⟨false, ·⟩)
  have hK : K.IsConstructible := isConstructible_complex_of_isImmersion i hi fun b ↦ match b with
    | true => h₁
    | false => h₂
  exact ⟨hK, supportLE_of_isImmersion a hK i hi fun b ↦ match b with
    | true => h₁'
    | false => h₂'⟩

end

section

variable {k : Type u} [Field k] {j₁ : U ⟶ X} {j₂ : V ⟶ X} {w₁ : W ⟶ U} {w₂ : W ⟶ V}
  [IsOpenImmersion j₁] [IsOpenImmersion j₂] [QuasiCompact j₁] [QuasiCompact j₂]
  (sq : IsPullback w₁ w₂ j₁ j₂) (h : ∀ x, x ∈ Set.range j₁ ∨ x ∈ Set.range j₂)

include sq h

/-- Let `N` be a complex that is not zero on the intersection of two open subschemes `U` and `V` and
that is perverse on `V`. A morphism to `N` whose cone satisfies the strict support condition on `U`
is not zero on `V`. -/
theorem map_ne_zero_of_supportLE [NoetherianSpace X] (a : X ⟶ Spec (.of k)) [LocallyOfFiniteType a]
    {L N Q : AdicComplex ℓ X} {f : L ⟶ N} {g : N ⟶ Q} {δ : Q ⟶ L⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g δ ∈ distTriang (AdicComplex ℓ X)) (hQ : Q.IsConstructible)
    (hQ' : AdicComplex.SupportLE ((AdicComplex.pullback ℓ j₁).obj Q) (-1))
    (hN : ((AdicComplex.pullback ℓ j₂).obj N).IsPerverse)
    (hN' : ¬ IsZero ((AdicComplex.pullback ℓ w₂).obj ((AdicComplex.pullback ℓ j₂).obj N))) :
    (AdicComplex.pullback ℓ j₂).map f ≠ 0 := by
  refine map_ne_zero_of_distTriang (AdicComplex.extendByZeroAdjunction ℓ j₁) hT (fun h₀ => hN' ?_)
    fun k => hN.eq_zero _ k ((isConstructible_extendByZero j₁ (hQ.pullback j₁)).pullback _)
      (supportLE_pullback_of_isImmersion a j₂ (supportLE_extendByZero j₁ (hQ.pullback j₁) a hQ'))
  have := (isOpenUnion (ℓ := ℓ) sq h).isIso_map_map_counit N
  exact IsZero.of_epi_eq_zero _ ((congrArg (AdicComplex.pullback ℓ w₂).map h₀).trans
    (Functor.map_zero _ _ _))

/-- Stoutness can be checked on two open subschemes. -/
theorem isStout_of_openUnion [NoetherianSpace X] (a : X ⟶ Spec (.of k))
    [LocallyOfFiniteType a] {N : AdicComplex ℓ X}
    (h₁ : ((AdicComplex.pullback ℓ j₁).obj N).IsStout)
    (h₂ : ((AdicComplex.pullback ℓ j₂).obj N).IsStout ∨ IsZero ((AdicComplex.pullback ℓ j₂).obj N))
    (h₁₂ : IsZero ((AdicComplex.pullback ℓ w₂).obj ((AdicComplex.pullback ℓ j₂).obj N)) →
      IsZero ((AdicComplex.pullback ℓ j₂).obj N)) : N.IsStout := by
  have u := isOpenUnion (ℓ := ℓ) sq h
  have u' := isOpenUnion (ℓ := ℓ) sq.flip fun x => (h x).symm
  obtain ⟨hN, hN'⟩ := isConstructible_and_supportLE_of_forall h a (n := 0)
    h₁.isPerverse.isConstructible
    (h₂.elim (·.isPerverse.isConstructible) isConstructible_of_isZero_complex)
    h₁.isPerverse.supportLE (h₂.elim (·.isPerverse.supportLE) (supportLE_of_isZero · _))
  have h₀ {L : AdicComplex ℓ V} (hL : L.IsConstructible) (hL' : L.SupportLE (-1))
      (f : L ⟶ (AdicComplex.pullback ℓ j₂).obj N) : f = 0 :=
    h₂.elim (·.isPerverse.eq_zero _ f hL hL') (·.eq_of_tgt _ _)
  have h₃ {L : AdicComplex ℓ X} (f : L ⟶ N) (hL : L.IsConstructible) (hL' : L.SupportLE 0)
      (hf₁ : (AdicComplex.pullback ℓ j₁).map f = 0) (hf₂ : (AdicComplex.pullback ℓ j₂).map f = 0) :
      f = 0 := by
    refine u.eq_zero f hf₁ hf₂ (h₀ ?_ ?_)
    · exact isConstructible_shift ((isConstructible_extendByZero j₁ (hL.pullback j₁)).pullback _) _
    · exact supportLE_shift_iff.2 (supportLE_pullback_of_isImmersion a j₂
        (supportLE_extendByZero j₁ (hL.pullback j₁) a (supportLE_pullback_of_isImmersion a j₁ hL')))
  refine ⟨⟨hN, hN', fun L f hL hL' => ?_⟩, fun h => ?_, fun {L Q} f g δ hT hL hL' hf => ?_⟩
  · exact h₃ f hL (supportLE_mono (by simp) hL') (h₁.isPerverse.eq_zero _ _ (hL.pullback _)
      (supportLE_pullback_of_isImmersion a j₁ hL')) (h₀ (hL.pullback _)
      (supportLE_pullback_of_isImmersion a j₂ hL') _)
  · exact h₁.not_isZero (Functor.map_isZero _ h)
  · have hQ : Q.IsConstructible :=
      ObjectProperty.ext_of_isTriangulatedClosed₃ AdicComplex.IsConstructible _ hT hL hN
    have hT₁ := (AdicComplex.pullback ℓ j₁).map_distinguished _ hT
    have hT₂ := (AdicComplex.pullback ℓ j₂).map_distinguished _ hT
    have key : AdicComplex.SupportLE ((AdicComplex.pullback ℓ j₁).obj Q) (-1) ∧
        AdicComplex.SupportLE ((AdicComplex.pullback ℓ j₂).obj Q) (-1) := by
      by_cases hf₁ : (AdicComplex.pullback ℓ j₁).map f = 0
      · have hf₂ : (AdicComplex.pullback ℓ j₂).map f ≠ 0 := fun h => hf (h₃ f hL hL' hf₁ h)
        obtain h₂ | h₂ := h₂
        · have := h₂.supportLE _ _ _ hT₂ (hL.pullback _)
            (supportLE_pullback_of_isImmersion a j₂ hL') hf₂
          refine absurd hf₁ (map_ne_zero_of_supportLE sq.flip (fun x => (h x).symm) a hT hQ this
            h₁.isPerverse fun h₀ => h₂.not_isZero (h₁₂ (h₀.of_iso ?_)))
          exact (AdicComplex.pullbackComp ℓ w₂ j₂).app N ≪≫
            (eqToIso (congrArg _ sq.w.symm)).app N ≪≫ (AdicComplex.pullbackComp ℓ w₁ j₁).symm.app N
        · exact absurd (h₂.eq_of_tgt _ _) hf₂
      · have := h₁.supportLE _ _ _ hT₁ (hL.pullback _)
          (supportLE_pullback_of_isImmersion a j₁ hL') hf₁
        refine ⟨this, h₂.elim (fun h₂ => h₂.supportLE _ _ _ hT₂ (hL.pullback _)
          (supportLE_pullback_of_isImmersion a j₂ hL')
          (map_ne_zero_of_supportLE sq h a hT hQ this h₂.isPerverse (mt h₁₂ h₂.not_isZero)))
          fun h₂ => ?_⟩
        exact supportLE_cone (j₂ ≫ a) hT₂ (supportLE_pullback_of_isImmersion a j₂ hL')
          (supportLE_of_isZero h₂ _)
    exact (isConstructible_and_supportLE_of_forall h a (hQ.pullback _) (hQ.pullback _) key.1
      key.2).2

end

end ComparisonTheorems.GeometricCanonicalBasis
