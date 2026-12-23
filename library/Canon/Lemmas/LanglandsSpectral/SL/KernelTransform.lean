import Canon.Lemmas.CategoryTheory.Monoidal.ProjectionFormula
import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Round trips given by a kernel

A round trip which is pullback, tensor product with a kernel and pushforward is the identity as
soon as the left adjoint of pullback carries the kernel to that of the identity, commutes with
pushforward and has the projection formula.  Only an isomorphism of the two kernels is needed.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `LanglandsSpectral.nonempty_iso_of_universal`: left adjoints commute with pushforward.
* `LanglandsSpectral.nonempty_iso_tensorLeft`: a pull-push is tensoring with a kernel.
* `LanglandsSpectral.nonempty_iso_id_of_diagonal`: the kernel of the identity.
* `LanglandsSpectral.nonempty_roundTrip_iso_id`: round trips with that kernel.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace LanglandsSpectral

variable {A B M Q : Type*} [Category* A] [Category* B] [Category* M] [Category* Q]
  [MonoidalCategory A] [MonoidalCategory M]

/-- **A pull-push is tensoring with the pushforward of the unit**, by the projection formula. -/
theorem nonempty_iso_tensorLeft {c : A ⥤ M} [c.Monoidal] {c' : M ⥤ A} (adj : c ⊣ c')
    (h : ∀ X, IsIso (adj.projectionMapRight (𝟙_ M) X)) :
    Nonempty (c ⋙ c' ≅ tensorLeft (c'.obj (𝟙_ M))) := by
  refine ⟨(NatIso.ofComponents (F := tensorLeft (c'.obj (𝟙_ M))) (G := c ⋙ c')
    (fun X => @asIso _ _ _ _ (adj.projectionMapRight (𝟙_ M) X) (h X) ≪≫ c'.mapIso (λ_ (c.obj X)))
    fun {X Y} g => ?_).symm⟩
  have e : ∀ Z, adj.projectionMapRight (𝟙_ M) Z ≫ c'.map (λ_ (c.obj Z)).hom =
      adj.homEquiv _ _ (δ c (c'.obj (𝟙_ M)) Z ≫ adj.counit.app (𝟙_ M) ▷ c.obj Z ≫ (λ_ _).hom) :=
    fun Z => by
      rw [Adjunction.projectionMapRight, ← adj.homEquiv_naturality_right, Category.assoc]
  simp only [Iso.trans_hom, Functor.mapIso_hom, asIso_hom, Functor.comp_map]
  change (c'.obj (𝟙_ M) ◁ g) ≫ _ = _
  rw [e, e, ← adj.homEquiv_naturality_left]
  refine Eq.trans ?_ (adj.homEquiv_naturality_right _ _)
  congr 1
  simp only [Category.assoc]
  rw [← δ_natural_right_assoc, whisker_exchange_assoc]
  dsimp only [Functor.id_obj]
  rw [leftUnitor_naturality]

/-- **The kernel of the identity.**  Tensoring with the pushforward of the unit along a section
`c` of both projections gives the identity. -/
theorem nonempty_iso_id_of_diagonal {c : A ⥤ M} [c.Monoidal] {c' : M ⥤ A} (adj : c ⊣ c')
    (h : ∀ X, IsIso (adj.projectionMapRight (𝟙_ M) X)) {s : M ⥤ A} (hs : s ⋙ c ≅ 𝟭 M)
    {q : M ⥤ A} {R : A ⥤ M} (adjq : q ⊣ R) (hq : q ⋙ c ≅ 𝟭 M) :
    Nonempty (s ⋙ tensorLeft (c'.obj (𝟙_ M)) ⋙ R ≅ 𝟭 M) := by
  obtain ⟨i⟩ := nonempty_iso_tensorLeft adj h
  let j : c' ⋙ R ≅ 𝟭 M := ((adjq.comp adj).ofNatIsoLeft hq).rightAdjointUniq Adjunction.id
  exact ⟨Functor.isoWhiskerLeft s (Functor.isoWhiskerRight i.symm R) ≪≫
    Functor.isoWhiskerLeft s (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft c j ≪≫
      Functor.rightUnitor _) ≪≫ hs⟩

omit [MonoidalCategory A] [MonoidalCategory M] in
/-- A square that carries universal arrows to universal arrows commutes with the left adjoints. -/
theorem nonempty_iso_of_universal {p : Q ⥤ B} {push : B ⥤ Q} (adjp : push ⊣ p) {p' : A ⥤ M}
    {push' : M ⥤ A} (adjp' : push' ⊣ p') {R : A ⥤ Q} {R' : M ⥤ B} (e : p' ⋙ R' ≅ R ⋙ p)
    (hswap : ∀ (X : M) (N : A) (η : X ⟶ p'.obj N), p'.IsUniversalArrowTo η →
      p.IsUniversalArrowTo (R'.map η ≫ e.hom.app N)) :
    Nonempty (R' ⋙ push ≅ push' ⋙ R) := by
  let τ := ((mateEquiv adjp' adjp).symm (TwoSquare.mk _ _ _ _ e.hom)).natTrans
  have : ∀ X, IsIso (τ.app X) := fun X =>
    (adjp'.isIso_mate_app_iff adjp e X).2 (hswap X)
  have := NatIso.isIso_of_isIso_app τ
  exact ⟨asIso τ⟩

/-- **Round trips with the kernel of the identity are the identity.** -/
theorem nonempty_roundTrip_iso_id {p : Q ⥤ B} {push : B ⥤ Q}
    {p' : A ⥤ M} [p'.Monoidal] {push' : M ⥤ A} (adjp' : push' ⊣ p') {R : A ⥤ Q} {R' : M ⥤ B}
    (swap : R' ⋙ push ≅ push' ⋙ R)
    {K : M} (hleft : ∀ (N : A) (η : K ⟶ p'.obj N), p'.IsUniversalArrowTo η →
      ∀ X, p'.IsUniversalArrowTo (η ▷ p'.obj X ≫ μ p' N X))
    {s : Q ⥤ A} {E : B ⥤ B} (hE : p ⋙ E ≅ s ⋙ p' ⋙ tensorLeft K ⋙ R') {D : A}
    (hK : push'.obj K ≅ D) (hD : s ⋙ tensorLeft D ⋙ R ≅ 𝟭 Q) :
    Nonempty (p ⋙ E ⋙ push ≅ 𝟭 Q) := by
  let ψ : ∀ X, push'.obj (K ⊗ p'.obj X) ⟶ push'.obj K ⊗ X := fun X =>
    (adjp'.homEquiv _ _).symm (adjp'.unit.app K ▷ p'.obj X ≫ μ p' (push'.obj K) X)
  have : ∀ X, IsIso (ψ X) := fun X => (adjp'.isUniversalArrowTo_iff _).1
    (hleft _ _ (adjp'.isUniversalArrowTo_unit K) X)
  let ν : p' ⋙ tensorLeft K ⋙ push' ≅ tensorLeft (push'.obj K) :=
    NatIso.ofComponents (fun X => asIso (ψ X)) fun {X Y} g => by
      apply (adjp'.homEquiv _ _).injective
      simp only [Functor.comp_map, asIso_hom]
      change adjp'.homEquiv _ _ (push'.map (K ◁ p'.map g) ≫ ψ Y) =
        adjp'.homEquiv _ _ (ψ X ≫ push'.obj K ◁ g)
      rw [adjp'.homEquiv_naturality_left, adjp'.homEquiv_naturality_right,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply, Category.assoc, whisker_exchange_assoc]
      dsimp only [Functor.comp_obj]
      rw [μ_natural_right]
  exact ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight hE push ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft s (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft p' (Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (tensorLeft K) swap)) ≪≫
    Functor.isoWhiskerLeft s (Functor.isoWhiskerLeft p' (Functor.associator _ _ _).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight ν R ≪≫
        Functor.isoWhiskerRight ((curriedTensor A).mapIso hK) R) ≪≫ hD⟩

end LanglandsSpectral
