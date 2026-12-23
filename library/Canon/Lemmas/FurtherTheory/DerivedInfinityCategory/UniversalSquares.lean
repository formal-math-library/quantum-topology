import Canon.Lemmas.FurtherTheory.DerivedInfinityCategory.SquareDataOpposite
import Canon.Lemmas.Algebra.Homology.SquareApex
import Canon.Lemmas.InfinityCat.DerivedCategory.FibrantReplacement
import Canon.Lemmas.InfinityCat.RightComplete.LiftingEdge

/-!
# Universal square data between chain complexes

The cone representing the families on a span, read as a chain complex, gives square data universal
at the last corner, and the cocone representing those on a cospan data universal at the first
corner.  Both complexes are fibrant when the given corners are.

## Main definitions and results

* `FurtherTheory.DerivedInfinityCategory.spanData`: the data at the apex of a span.
* `FurtherTheory.DerivedInfinityCategory.cospanData`: the data at the apex of a cospan.
-/

universe v u

open CategoryTheory CategoryTheory.Limits ZeroObject Opposite CochainComplex.HomComplex
  InfinityCat InfinityCat.DGNerve

noncomputable section

namespace FurtherTheory.DerivedInfinityCategory

open EnrichedDGCategory DGNerve

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- A cochain complex read as a chain complex. -/
abbrev ofUp (K : CochainComplex A ℤ) : ChainComplex A ℤ :=
  (ChainComplex.cochainComplexEquivalence A).inverse.obj K

/-- Its reindexing. -/
abbrev upIso (K : CochainComplex A ℤ) : reindexUp A (ofUp K) ≅ K :=
  (ChainComplex.cochainComplexEquivalence A).counitIso.app K

/-- A K-injective complex of injective objects gives a fibrant complex. -/
theorem isFibrantComplex_ofUp (K : CochainComplex A ℤ) (hK : K.IsKInjective)
    (hi : ∀ n, Injective (K.X n)) : IsFibrantComplex A (ofUp K) :=
  (isFibrantComplex_iff_rlp _).2 ((MorphismProperty.arrow_mk_iso_iff _
    (Arrow.isoMk (upIso K) (Iso.refl _) ((isZero_zero _).eq_of_tgt _ _))).2
      ((CochainComplex.rlp_zero_iff_isKInjective _).2 ⟨hK, hi⟩))

/-- Chain complexes that are fibrant give K-injective complexes of injective objects. -/
theorem IsFibrantComplex.reindexUp {M : ChainComplex A ℤ} (h : IsFibrantComplex A M) :
    (reindexUp A M).IsKInjective ∧ ∀ n, Injective ((EnrichedDGCategory.reindexUp A M).X n) :=
  (isFibrantComplex_iff_isKInjective M).1 h

/-- A sum of K-injective complexes of injective objects. -/
theorem isKInjective_biprod {K L : CochainComplex A ℤ}
    (hK : K.IsKInjective ∧ ∀ n, Injective (K.X n)) (hL : L.IsKInjective ∧ ∀ n, Injective (L.X n)) :
    (K ⊞ L).IsKInjective ∧ ∀ n, Injective ((K ⊞ L).X n) := by
  have e := (CochainComplex.rlp_zero_iff_isKInjective (K ⊞ L)).1 fun X Y i hi => ⟨fun {t b} w => by
    have hK' := (CochainComplex.rlp_zero_iff_isKInjective K).2 hK i hi
    have hL' := (CochainComplex.rlp_zero_iff_isKInjective L).2 hL i hi
    have s₁ : CommSq (t ≫ biprod.fst) i (0 : K ⟶ 0) 0 := ⟨(isZero_zero _).eq_of_tgt _ _⟩
    have s₂ : CommSq (t ≫ biprod.snd) i (0 : L ⟶ 0) 0 := ⟨(isZero_zero _).eq_of_tgt _ _⟩
    exact ⟨⟨{ l := biprod.lift s₁.lift s₂.lift
              fac_left := by refine biprod.hom_ext _ _ ?_ ?_ <;> simp
              fac_right := (isZero_zero _).eq_of_tgt _ _ }⟩⟩⟩
  exact e

/-- The cone of a map between such complexes. -/
theorem isKInjective_cone {K L : CochainComplex A ℤ} (u : K ⟶ L)
    (hK : K.IsKInjective ∧ ∀ n, Injective (K.X n)) (hL : L.IsKInjective ∧ ∀ n, Injective (L.X n)) :
    (CochainComplex.mappingCone u).IsKInjective ∧
      ∀ n, Injective ((CochainComplex.mappingCone u).X n) := by
  have := hK.1
  have := hL.1
  refine ⟨CochainComplex.isKInjective_mappingCone u, fun n => ?_⟩
  have := hK.2 (n + 1)
  have := hL.2 n
  exact Injective.of_iso (HomologicalComplex.homotopyCofiber.XIsoBiprod u n (n + 1) (by simp)).symm
    inferInstance

/-- The cocone of a map between such complexes. -/
theorem isKInjective_cocone {K L : CochainComplex A ℤ} (u : K ⟶ L)
    (hK : K.IsKInjective ∧ ∀ n, Injective (K.X n)) (hL : L.IsKInjective ∧ ∀ n, Injective (L.X n)) :
    (CochainComplex.mappingCocone u).IsKInjective ∧
      ∀ n, Injective ((CochainComplex.mappingCocone u).X n) := by
  obtain ⟨h₁, h₂⟩ := isKInjective_cone u hK hL
  exact ⟨inferInstanceAs ((CategoryTheory.shiftFunctor (CochainComplex A ℤ) (-1 : ℤ)).obj
      (CochainComplex.mappingCone u)).IsKInjective, fun n => h₂ (n + -1)⟩

section Span

variable {a b c : ChainComplex A ℤ} (φ : reindexUp A a ⟶ reindexUp A b)
  (γ : reindexUp A a ⟶ reindexUp A c)

/-- The chain complex representing the families on a span. -/
abbrev spanCorner : ChainComplex A ℤ :=
  ofUp (CochainComplex.mappingCone (CochainComplex.spanApex.edgesMap φ γ))

/-- It is fibrant when the corners are. -/
theorem isFibrantComplex_spanCorner (ha : IsFibrantComplex A a) (hb : IsFibrantComplex A b)
    (hc : IsFibrantComplex A c) : IsFibrantComplex A (spanCorner φ γ) :=
  have h := isKInjective_cone (CochainComplex.spanApex.edgesMap φ γ)
    (isKInjective_biprod (IsFibrantComplex.reindexUp ha) (IsFibrantComplex.reindexUp ha))
    (isKInjective_biprod (IsFibrantComplex.reindexUp ha)
      (isKInjective_biprod (IsFibrantComplex.reindexUp hb) (IsFibrantComplex.reindexUp hc)))
  isFibrantComplex_ofUp _ h.1 h.2

/-- The data at the apex of a span. -/
def spanData : SquareData ℤ a b c (spanCorner φ γ) where
  top := (Cochain.ofHom φ : Cochain _ _ 0)
  left := (Cochain.ofHom γ : Cochain _ _ 0)
  right := (Cochain.ofHom (CochainComplex.spanApex.right φ γ ≫ (upIso _).inv) : Cochain _ _ 0)
  bottom := (Cochain.ofHom (CochainComplex.spanApex.bottom φ γ ≫ (upIso _).inv) : Cochain _ _ 0)
  diag := (Cochain.ofHom (CochainComplex.spanApex.diag φ γ ≫ (upIso _).inv) : Cochain _ _ 0)
  upperCell := (CochainComplex.spanApex.upperCell φ γ).comp (Cochain.ofHom (upIso _).inv)
    (add_zero (-1))
  lowerCell := (CochainComplex.spanApex.lowerCell φ γ).comp (Cochain.ofHom (upIso _).inv)
    (add_zero (-1))
  d_top := δ_ofHom φ
  d_left := δ_ofHom γ
  d_right := δ_ofHom _
  d_bottom := δ_ofHom _
  d_diag := δ_ofHom _
  d_upperCell := by
    refine (δ_comp_ofHom (m := 0) (CochainComplex.spanApex.upperCell φ γ) (upIso _).inv).trans ?_
    rw [CochainComplex.spanApex.δ_upperCell, Cochain.sub_comp, ← Cochain.ofHom_comp,
      ← Cochain.ofHom_comp, Category.assoc, Cochain.ofHom_comp φ]
    rfl
  d_lowerCell := by
    refine (δ_comp_ofHom (m := 0) (CochainComplex.spanApex.lowerCell φ γ) (upIso _).inv).trans ?_
    rw [CochainComplex.spanApex.δ_lowerCell, Cochain.sub_comp, ← Cochain.ofHom_comp,
      ← Cochain.ofHom_comp, Category.assoc, Cochain.ofHom_comp γ]
    rfl

/-- Composites after the change of indices. -/
theorem ofHom_comp_comp {K L L' V : CochainComplex A ℤ} (f : K ⟶ L) (g : L ⟶ L') {n : ℤ}
    (x : Cochain L' V n) : (Cochain.ofHom (f ≫ g)).comp x (zero_add n) =
      (Cochain.ofHom f).comp ((Cochain.ofHom g).comp x (zero_add n)) (zero_add n) := by
  rw [Cochain.ofHom_comp, Cochain.comp_assoc_of_first_is_zero_cochain]

/-- Morphisms out of the reindexed complex are those out of the complex. -/
theorem upIso_inv_comp_injective {K V : CochainComplex A ℤ} {n : ℤ}
    {x : Cochain (reindexUp A (ofUp K)) V n}
    (h : (Cochain.ofHom (upIso K).inv).comp x (zero_add n) = 0) : x = 0 := by
  have h' := congrArg (fun y => (Cochain.ofHom (upIso K).hom).comp y (zero_add n)) h
  rw [← ofHom_comp_comp, Iso.hom_inv_id, Cochain.id_comp, Cochain.comp_zero] at h'
  exact h'

/-- **The span data are universal.** -/
theorem isUniversal_spanData :
    (spanData φ γ).IsUniversal {M | IsFibrantComplex A M} where
  eq_zero {V} _ r ψ h₀ h₁ h₂ h₃ h₄ := by
    refine upIso_inv_comp_injective (K := CochainComplex.mappingCone
      (CochainComplex.spanApex.edgesMap φ γ)) (x := (ψ : Cochain _ _ (-r))) ?_
    refine CochainComplex.spanApex.ext (show -(r + 1) + 1 = -r by lia) ?_ ?_ ?_ ?_ ?_ <;>
      rw [Cochain.comp_zero]
    · exact (ofHom_comp_comp _ _ _).symm.trans h₀
    · exact (ofHom_comp_comp _ _ _).symm.trans h₁
    · exact (ofHom_comp_comp _ _ _).symm.trans h₂
    · exact (Cochain.comp_assoc_of_second_is_zero_cochain _ _ _ _).symm.trans h₃
    · exact (Cochain.comp_assoc_of_second_is_zero_cochain _ _ _ _).symm.trans h₄
  exists_comp_eq {V} _ r φ₀ φ₁ φ₂ η₁ η₂ := by
    obtain ⟨e₀, e₁, e₂, e₃, e₄⟩ := CochainComplex.spanApex.desc_leg (φ := φ) (γ := γ)
      (V := reindexUp A V) (show -((r + 1 : ℕ) : ℤ) + 1 = -(r : ℤ) by lia) φ₀ φ₁ φ₂ η₁ η₂
    let x : Cochain (CochainComplex.mappingCone (CochainComplex.spanApex.edgesMap φ γ))
        (reindexUp A V) (-(r : ℤ)) :=
      CochainComplex.spanApex.desc (show -((r + 1 : ℕ) : ℤ) + 1 = -(r : ℤ) by lia) φ₀ φ₁ φ₂ η₁ η₂
    have key : (Cochain.ofHom (upIso _).inv).comp ((Cochain.ofHom (upIso
        (CochainComplex.mappingCone (CochainComplex.spanApex.edgesMap φ γ))).hom).comp x
          (zero_add _)) (zero_add _) = x := by
      rw [← ofHom_comp_comp, Iso.inv_hom_id, Cochain.id_comp]
    refine ⟨(Cochain.ofHom (upIso _).hom).comp x (zero_add _), ?_, ?_, ?_, ?_, ?_⟩
    · exact ((ofHom_comp_comp _ _ _).trans (congrArg (fun y => Cochain.comp _ y _) key)).trans e₀
    · exact ((ofHom_comp_comp _ _ _).trans (congrArg (fun y => Cochain.comp _ y _) key)).trans e₁
    · exact ((ofHom_comp_comp _ _ _).trans (congrArg (fun y => Cochain.comp _ y _) key)).trans e₂
    · exact ((Cochain.comp_assoc_of_second_is_zero_cochain _ _ _ _).trans
        (congrArg (fun y => Cochain.comp _ y _) key)).trans e₃
    · exact ((Cochain.comp_assoc_of_second_is_zero_cochain _ _ _ _).trans
        (congrArg (fun y => Cochain.comp _ y _) key)).trans e₄

end Span

section Cospan

variable {b c d : ChainComplex A ℤ} (g : reindexUp A b ⟶ reindexUp A d)
  (f : reindexUp A c ⟶ reindexUp A d)

/-- The chain complex representing the families on a cospan. -/
abbrev cospanCorner : ChainComplex A ℤ :=
  ofUp (CochainComplex.mappingCocone (CochainComplex.cospanApex.edgesMap g f))

/-- It is fibrant when the corners are. -/
theorem isFibrantComplex_cospanCorner (hb : IsFibrantComplex A b) (hc : IsFibrantComplex A c)
    (hd : IsFibrantComplex A d) : IsFibrantComplex A (cospanCorner g f) :=
  have h := isKInjective_cocone (CochainComplex.cospanApex.edgesMap g f)
    (isKInjective_biprod (IsFibrantComplex.reindexUp hb)
      (isKInjective_biprod (IsFibrantComplex.reindexUp hc) (IsFibrantComplex.reindexUp hd)))
    (isKInjective_biprod (IsFibrantComplex.reindexUp hd) (IsFibrantComplex.reindexUp hd))
  isFibrantComplex_ofUp _ h.1 h.2

/-- The data at the apex of a cospan. -/
def cospanData : SquareData ℤ (cospanCorner g f) b c d where
  top := (Cochain.ofHom ((upIso _).hom ≫ CochainComplex.cospanApex.right g f) : Cochain _ _ 0)
  left := (Cochain.ofHom ((upIso _).hom ≫ CochainComplex.cospanApex.bottom g f) : Cochain _ _ 0)
  right := (Cochain.ofHom g : Cochain _ _ 0)
  bottom := (Cochain.ofHom f : Cochain _ _ 0)
  diag := (Cochain.ofHom ((upIso _).hom ≫ CochainComplex.cospanApex.diag g f) : Cochain _ _ 0)
  upperCell := (Cochain.ofHom (upIso _).hom).comp (CochainComplex.cospanApex.upperCell g f)
    (zero_add (-1))
  lowerCell := (Cochain.ofHom (upIso _).hom).comp (CochainComplex.cospanApex.lowerCell g f)
    (zero_add (-1))
  d_top := δ_ofHom _
  d_left := δ_ofHom _
  d_right := δ_ofHom g
  d_bottom := δ_ofHom f
  d_diag := δ_ofHom _
  d_upperCell := by
    refine (δ_ofHom_comp (upIso _).hom (CochainComplex.cospanApex.upperCell g f) 0).trans ?_
    rw [CochainComplex.cospanApex.δ_upperCell, Cochain.comp_sub, ← Cochain.ofHom_comp,
      ← Cochain.ofHom_comp, ← Category.assoc, Cochain.ofHom_comp _ g]
    rfl
  d_lowerCell := by
    refine (δ_ofHom_comp (upIso _).hom (CochainComplex.cospanApex.lowerCell g f) 0).trans ?_
    rw [CochainComplex.cospanApex.δ_lowerCell, Cochain.comp_sub, ← Cochain.ofHom_comp,
      ← Cochain.ofHom_comp, ← Category.assoc, Cochain.ofHom_comp _ f]
    rfl

/-- Morphisms into the reindexed complex are those into the complex. -/
theorem comp_upIso_hom_injective {K V : CochainComplex A ℤ} {n : ℤ}
    {x : Cochain V (reindexUp A (ofUp K)) n}
    (h : x.comp (Cochain.ofHom (upIso K).hom) (add_zero n) = 0) : x = 0 := by
  have h' := congrArg (fun y => Cochain.comp y (Cochain.ofHom (upIso K).inv) (add_zero n)) h
  rw [Cochain.comp_assoc_of_second_is_zero_cochain, ← Cochain.ofHom_comp, Iso.hom_inv_id,
    Cochain.comp_id, Cochain.zero_comp] at h'
  exact h'

/-- Composites before the change of indices. -/
theorem comp_ofHom_comp {K L L' V : CochainComplex A ℤ} {p : ℤ} (x : Cochain V K p) (f : K ⟶ L)
    (g' : L ⟶ L') : x.comp (Cochain.ofHom (f ≫ g')) (add_zero p) =
      (x.comp (Cochain.ofHom f) (add_zero p)).comp (Cochain.ofHom g') (add_zero p) := by
  rw [Cochain.ofHom_comp, Cochain.comp_assoc_of_second_is_zero_cochain]

/-- **The cospan data are universal in the opposite.** -/
theorem isUniversal_cospanData :
    (cospanData g f).op.IsUniversal (unop ⁻¹' {M | IsFibrantComplex A M}) where
  eq_zero {V} _ r ψ h₀ h₁ h₂ h₃ h₄ := by
    refine comp_upIso_hom_injective (K := CochainComplex.mappingCocone
      (CochainComplex.cospanApex.edgesMap g f)) (x := (ψ : Cochain _ _ (-r))) ?_
    refine CochainComplex.cospanApex.ext (show -(r + 1) + 1 = -r by lia) ?_ ?_ ?_ ?_ ?_ <;>
      rw [Cochain.zero_comp]
    · exact (comp_ofHom_comp _ _ _).symm.trans ((smul_eq_zero_iff_eq _).1
        ((comp_op_apply 0 r r (zero_add r) (cospanData g f).diag ψ).symm.trans h₀))
    · exact (comp_ofHom_comp _ _ _).symm.trans ((smul_eq_zero_iff_eq _).1
        ((comp_op_apply 0 r r (zero_add r) (cospanData g f).top ψ).symm.trans h₁))
    · exact (comp_ofHom_comp _ _ _).symm.trans ((smul_eq_zero_iff_eq _).1
        ((comp_op_apply 0 r r (zero_add r) (cospanData g f).left ψ).symm.trans h₂))
    · exact (Cochain.comp_assoc_of_second_is_zero_cochain _ _ _ _).trans
        ((smul_eq_zero_iff_eq _).1
          ((comp_op_apply 1 r (r + 1) (add_comm 1 r) (cospanData g f).upperCell ψ).symm.trans h₃))
    · exact (Cochain.comp_assoc_of_second_is_zero_cochain _ _ _ _).trans
        ((smul_eq_zero_iff_eq _).1
          ((comp_op_apply 1 r (r + 1) (add_comm 1 r) (cospanData g f).lowerCell ψ).symm.trans h₄))
  exists_comp_eq {V} _ r φ₀ φ₁ φ₂ η₁ η₂ := by
    let s : ℤˣ := ((r : ℤ) * 1).negOnePow
    have hm : -((r + 1 : ℕ) : ℤ) + 1 = -(r : ℤ) := by lia
    obtain ⟨e₀, e₁, e₂, e₃, e₄⟩ := CochainComplex.cospanApex.lift_leg (g := g) (f := f)
      (V := reindexUp A V.unop) hm φ₀ φ₁ φ₂ (s • η₁) (s • η₂)
    let x : Cochain (reindexUp A V.unop)
        (CochainComplex.mappingCocone (CochainComplex.cospanApex.edgesMap g f)) (-(r : ℤ)) :=
      CochainComplex.cospanApex.lift hm φ₀ φ₁ φ₂ (s • η₁) (s • η₂)
    have key : (x.comp (Cochain.ofHom (upIso _).inv) (add_zero _)).comp
        (Cochain.ofHom (upIso _).hom) (add_zero _) = x := by
      rw [Cochain.comp_assoc_of_second_is_zero_cochain, ← Cochain.ofHom_comp, Iso.inv_hom_id,
        Cochain.comp_id]
    have one : ((r : ℤ) * 0).negOnePow = 1 := by rw [mul_zero, Int.negOnePow_zero]
    refine ⟨x.comp (Cochain.ofHom (upIso _).inv) (add_zero _), ?_, ?_, ?_, ?_, ?_⟩
    · exact ((congrArg (· • _) one).trans (one_smul _ _)).trans
        (((comp_ofHom_comp _ _ _).trans (congrArg (fun y => Cochain.comp y _ _) key)).trans e₀)
    · exact ((congrArg (· • _) one).trans (one_smul _ _)).trans
        (((comp_ofHom_comp _ _ _).trans (congrArg (fun y => Cochain.comp y _ _) key)).trans e₁)
    · exact ((congrArg (· • _) one).trans (one_smul _ _)).trans
        (((comp_ofHom_comp _ _ _).trans (congrArg (fun y => Cochain.comp y _ _) key)).trans e₂)
    · exact (congrArg (s • ·) (((Cochain.comp_assoc_of_second_is_zero_cochain _ _ _ _).symm.trans
        (congrArg (fun y => Cochain.comp y _ _) key)).trans e₃)).trans
          ((smul_smul _ _ _).trans (by rw [Int.units_mul_self, one_smul]))
    · exact (congrArg (s • ·) (((Cochain.comp_assoc_of_second_is_zero_cochain _ _ _ _).symm.trans
        (congrArg (fun y => Cochain.comp y _ _) key)).trans e₄)).trans
          ((smul_smul _ _ _).trans (by rw [Int.units_mul_self, one_smul]))

end Cospan

end FurtherTheory.DerivedInfinityCategory
