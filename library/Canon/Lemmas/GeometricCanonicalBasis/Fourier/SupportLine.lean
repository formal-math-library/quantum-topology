import Canon.Lemmas.GeometricCanonicalBasis.Fourier.StoutComplex
import Canon.Lemmas.GeometricCanonicalBasis.Line.StoutLine
import Canon.Lemmas.GeometricCanonicalBasis.LineShriek

/-!
# The support condition for constructible complexes on a line

The support condition of the middle perversity is a property of the objects of the category of
constructible complexes. We show how it behaves for extensions, shifts and inverse images. Let `X`
be a scheme of finite type over a field, let `q` be the projection of an affine line over `X` and
let `q^!` be the right adjoint of `q_!`. We show that the support condition passes from a complex
`K` on the line to the fibre of the unit `K ⟶ q^! q_! K`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated TopologicalSpace

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}}

/-- The shift preserves the support condition. -/
theorem supportLE_shift [NoetherianSpace X] {K : ConstructibleComplex ℓ X} (h : supportLE ℓ X K) :
    supportLE ℓ X (K⟦(1 : ℤ)⟧) :=
  supportLE_shift_iff'.2 (supportLE_mono zero_le_one h)

section

variable {k : Type u} [Field k] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
include s

/-- The support condition is stable under extensions. -/
theorem isTriangulatedClosed₂_supportLE [NoetherianSpace X] :
    (supportLE ℓ X).IsTriangulatedClosed₂ :=
  .mk' fun T hT (h₁ : T.obj₁.obj.SupportLE 0) (h₃ : T.obj₃.obj.SupportLE 0) ↦ by
    have := supportLE_of_distTriang s ((ObjectProperty.ι _).map_distinguished _ hT) h₁ h₃
    exact this

/-- The support condition for the inverse image along an isomorphism. -/
theorem supportLE_pullback_of_isIso (e : Y ⟶ X) [IsIso e] {K : ConstructibleComplex ℓ X}
    (h : supportLE ℓ X K) : supportLE ℓ Y ((ConstructibleComplex.pullback ℓ e).obj K) :=
  supportLE_pullback_of_isImmersion s e h

/-- The support condition for the inverse image on a line. -/
theorem supportLE_pullback_line_iff [CompactSpace X] {N : AdicComplex ℓ X}
    (hN : N.IsConstructible) {n : ℤ} :
    ((AdicComplex.pullback ℓ (𝔸(PUnit.{u + 1}; X) ↘ X)).obj N).SupportLE (n + 1) ↔
      N.SupportLE n := by
  refine ⟨fun h ↦ ?_, fun h ↦ supportLE_pullback_line s h rfl⟩
  have := noetherianSpace_of_locallyOfFiniteType s
  refine (supportLE_iff_forall_isLEAt s hN).2 fun x ↦ ?_
  obtain ⟨κ, _, _, σ, z, rfl⟩ := exists_geometricPoint x
  have h' := (isLEAt_pullback_iff _ _).1 (isLEAt_of_supportLE (𝔸(PUnit.{u + 1}; X) ↘ X ≫ s) h
    (lineFiber σ (genericLinePoint κ default)))
  rw [lineFiber_over σ _ z, pointDim_lineFiber_genericLinePoint σ s z] at h'
  exact h'.mono (by lia)

end

/-- The universal property of the unit for a right adjoint that begins with an equivalence. -/
theorem bijective_unit_comp_map {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {T : D ⥤ D}
    [T.IsEquivalence] {G : D ⥤ C} (adj : F ⊣ T ⋙ G) (K : C) (M : D) :
    Function.Bijective fun g : T.obj (F.obj K) ⟶ M ↦ adj.unit.app K ≫ G.map g := by
  let i := T.objObjPreimageIso M
  let e : (T.obj (F.obj K) ⟶ M) ≃ (K ⟶ G.obj M) :=
    i.symm.homToEquiv.trans ((Functor.FullyFaithful.ofFullyFaithful T).homEquiv.symm.trans
      ((adj.homEquiv K _).trans (G.mapIso i).homToEquiv))
  have h : ⇑e = fun g ↦ adj.unit.app K ≫ G.map g := funext fun g ↦ by
    change adj.homEquiv K _ (T.preimage (g ≫ i.inv)) ≫ G.map i.hom = _
    rw [Adjunction.homEquiv_unit, Functor.comp_map, T.map_preimage, Category.assoc, ← G.map_comp,
      Category.assoc, i.inv_hom_id, Category.comp_id]
  exact h ▸ e.bijective

section

variable {K : AdicComplex ℓ 𝔸(PUnit.{u + 1}; X)} {N N' : AdicComplex ℓ X}
  {η : K ⟶ (AdicComplex.pullback ℓ (𝔸(PUnit.{u + 1}; X) ↘ X)).obj N}
  {η' : K ⟶ (AdicComplex.pullback ℓ (𝔸(PUnit.{u + 1}; X) ↘ X)).obj N'}

/-- If `K` has a line unit, then every morphism from `K` with the universal property for the inverse
images of constructible complexes is a line unit. -/
theorem AdicComplex.IsLineUnit.of_bijective (h' : AdicComplex.IsLineUnit η')
    (hN : N.IsConstructible) (h : ∀ M : AdicComplex ℓ X, M.IsConstructible →
      Function.Bijective fun g : N ⟶ M ↦
        η ≫ (AdicComplex.pullback ℓ (𝔸(PUnit.{u + 1}; X) ↘ X)).map g) :
    AdicComplex.IsLineUnit η := by
  obtain ⟨g, hg⟩ := h'.exists_eq η hN
  obtain ⟨g', hg'⟩ := (h N' h'.1).2 η'
  dsimp only at hg'
  have hgg : g' ≫ g = 𝟙 N := (h N hN).1 (by
    dsimp only
    rw [Functor.map_comp, reassoc_of% hg', hg, CategoryTheory.Functor.map_id, Category.comp_id])
  refine ⟨hN, fun f hM ↦ (h _ hM).2 f, fun κ _ _ s m a ha ↦ ?_⟩
  rw [← Category.id_comp a, ← hgg, Category.assoc, h'.eq_zero κ s m (g ≫ a) (by
    rw [Functor.map_comp, reassoc_of% hg, ha]), comp_zero]

end

section

variable {F : ConstructibleComplex ℓ 𝔸(PUnit.{u + 1}; X) ⥤ ConstructibleComplex ℓ X}
  [NoetherianSpace X]
  (adj : F ⊣ shiftFunctor _ (2 : ℤ) ⋙ ConstructibleComplex.pullback ℓ (𝔸(PUnit.{u + 1}; X) ↘ X))
  {K : ConstructibleComplex ℓ 𝔸(PUnit.{u + 1}; X)}

/-- The unit of an adjunction with the inverse image on the line, shifted by two, is a line unit at
every complex that has a line unit. -/
theorem isLineUnit_unit {N : AdicComplex ℓ X}
    {η : K.obj ⟶ (AdicComplex.pullback ℓ (𝔸(PUnit.{u + 1}; X) ↘ X)).obj N}
    (h : AdicComplex.IsLineUnit η) : AdicComplex.IsLineUnit (N := ((F.obj K)⟦(2 : ℤ)⟧).obj)
      (adj.unit.app K).hom :=
  h.of_bijective ((F.obj K)⟦(2 : ℤ)⟧).property fun M hM ↦ by
    have := bijective_unit_comp_map adj K ⟨M, hM⟩
    refine ⟨fun g g' h ↦ ?_, fun f ↦ ?_⟩
    · exact congrArg (·.hom) (this.1 (a₁ := ObjectProperty.homMk g) (a₂ := ObjectProperty.homMk g')
        (ObjectProperty.hom_ext _ h))
    · obtain ⟨g, hg⟩ := this.2 (ObjectProperty.homMk f)
      exact ⟨g.hom, congrArg (·.hom) hg⟩

end

namespace ConstructibleComplex

variable (k : Type u) [Field k] [IsAlgClosed k] [NeZero (ℓ : k)] [NoetherianSpace X]
  [NoetherianSpace 𝔸(PUnit.{u + 1}; X)] [h : IsOfFiniteType k X]

/-- The support condition for the right adjoint. -/
theorem supportLE_lineUpper_iff {N : ConstructibleComplex ℓ X} :
    supportLE ℓ _ (((lineUpper ℓ k X).obj N)⟦(-1 : ℤ)⟧) ↔ supportLE ℓ X N := by
  obtain ⟨s, _, _⟩ := h.exists_locallyOfFiniteType
  let e : ((lineUpper ℓ k X).obj N)⟦(-1 : ℤ)⟧ ≅
      ((pullback ℓ (𝔸(PUnit.{u + 1}; X) ↘ X)).obj N)⟦(1 : ℤ)⟧ :=
    (shiftFunctor _ (-1 : ℤ)).mapIso ((lineIso ℓ k X).app N) ≪≫
      ((shiftFunctorAdd' _ (2 : ℤ) (-1) 1 (by simp)).app _).symm
  rw [(supportLE ℓ _).prop_iff_of_iso e, supportLE_shift_iff']
  exact supportLE_pullback_line_iff s N.property (n := 0)

/-- **The lemma on lines**: the support condition passes to the fibre of the unit. -/
theorem supportLE_of_distTriang_lineAdj {K K' : ConstructibleComplex ℓ 𝔸(PUnit.{u + 1}; X)}
    {i : K' ⟶ K} {δ : (lineUpper ℓ k X).obj
      ((lowerShriek ℓ k (𝔸(PUnit.{u + 1}; X) ↘ X)).obj K) ⟶ K'⟦(1 : ℤ)⟧}
    (hT : Triangle.mk i ((lineAdj ℓ k X).unit.app K) δ ∈ distTriang _) (hK : supportLE ℓ _ K) :
    supportLE ℓ _ K' := by
  obtain ⟨s, _, _⟩ := h.exists_locallyOfFiniteType
  obtain ⟨adj⟩ := nonempty_line_adjunction ℓ k X
  obtain ⟨c, h₁⟩ : ∃ c, Triangle.mk (adj.unit.app K) c (-i⟦(1 : ℤ)⟧' ) ∈ distTriang _ := by
    rw [← Adjunction.unit_rightAdjointUniq_hom_app (lineAdj ℓ k X) adj]
    exact ⟨_, mk_mem_distTriang_of_iso (((lineAdj ℓ k X).rightAdjointUniq adj).symm.app _)
      (rot_of_distTriang _ hT)⟩
  obtain ⟨N, η, hη⟩ := exists_isLineUnit s K.property
  have h₂ := (isLineUnit_unit adj hη).supportLE_cone s K.property hK
    ((ObjectProperty.ι _).map_distinguished _ h₁)
  exact (supportLE_shift_iff (m := 0 - 1) (n := 1)).1
    (supportLE_of_iso (((ObjectProperty.ι _).commShiftIso (1 : ℤ)).app K') h₂)

end ConstructibleComplex

end ComparisonTheorems.GeometricCanonicalBasis
