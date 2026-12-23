import Canon.Lemmas.CategoryTheory.FiberedCategory.SegalActionNatural
import Canon.Lemmas.InfinityCat.FamilyTriangles
import Canon.Lemmas.InfinityCat.LinearAdjoint.MateComparison

/-!
# The action of an object on homotopy categories, read off from families of arrows

## Main results

* `InfinityCat.nonempty_iso_act_of_families`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)
open CategoryTheory.SegalAction InfinityCat.HomotopyAction

noncomputable section

namespace InfinityCat

variable {A M : SSet.{u}} [Quasicategory A] [Quasicategory M] {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}

omit [Quasicategory A] in
/-- A family of coCartesian arrows over a map from `[0]` to `[1]` is strongly cocartesian. -/
theorem isStronglyCocartesian_component {K : SSet.{u}} {a b : K ⟶ M} {Q : K ⊗ Δ[1] ⟶ M}
    (Q₀ : ι₀ ≫ Q = a) (Q₁ : ι₁ ≫ Q = b) (i : Fin 2)
    (Qp : Q ≫ r ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk (vertexHom 1 i)).edge)
    (Qc : IsCoCartesianArrows (r ≫ p) Q) (x : K _⦋0⦌) {R : (DeltaN.{u} 1)ᵒᵖ} (hR : R = ordinal 1) :
    (toBaseHo r ⋙ baseFunctor p).IsStronglyCocartesian (eqToHom hR ≫ vertexHom 1 i)
      (HomotopyCategory.homMk (MapEdge.component Q Q₀ Q₁ x).toTruncated) := by
  subst hR
  rw [eqToHom_refl, Category.id_comp, toBaseHo_comp_baseFunctor]
  refine IsCoCartesianEdge.isStronglyCocartesian_homMk
    (p := (show M ⟶ nerve (DeltaN.{u} 1)ᵒᵖ from r ≫ p)) (e := MapEdge.component Q Q₀ Q₁ x) (Qc x)
      (vertexHom 1 i) ?_
  refine ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) Qp).trans ?_)))).trans
      (SSet.yonedaEquiv.apply_symm_apply (nerve.edgeMk (vertexHom 1 i)).edge)
  exact (lift_snd_assoc _ _ _).trans (Category.id_comp _)

/-- Constant maps are constant on objects. -/
theorem const_obj {K X : SSet.{u}} (x : X _⦋0⦌) (k : K _⦋0⦌) :
    (toBaseHo (SSet.const x : K ⟶ X)).obj (HomotopyCategory.mk k) = HomotopyCategory.mk x :=
  congrArg (HomotopyCategory.mk (V := (truncation 2).obj X)) (const_app_vertex x k)

/-- Constant maps give constant functors. -/
theorem toBaseHo_const {K X : SSet.{u}} (x : X _⦋0⦌) :
    toBaseHo (SSet.const x : K ⟶ X) = (Functor.const _).obj (HomotopyCategory.mk x) := by
  refine HomotopyCategory.functor_ext (fun k => const_obj x k)
    fun k l e => ?_
  obtain ⟨h, he⟩ := toBaseHo_map_eq_eqToHom (SSet.const x : K ⟶ X) (Edge.ofTruncated e) (a := x)
    (const_app_one x (Edge.ofTruncated e).edge)
  refine he.trans ?_
  change _ = eqToHom _ ≫ 𝟙 _ ≫ eqToHom _
  rw [Category.id_comp, eqToHom_trans]

/-- An arrow over the identity of an object lies over the identity of the image of its target. -/
theorem isHomLift_id_obj {𝒳 𝒟 : Type*} [Category* 𝒳] [Category* 𝒟] {q : 𝒳 ⥤ 𝒟} {R : 𝒟} {a b : 𝒳}
    {φ : a ⟶ b} (h : q.IsHomLift (𝟙 R) φ) : q.IsHomLift (𝟙 (q.obj b)) φ := by
  obtain rfl := IsHomLift.codomain_eq q (𝟙 R) φ
  exact h

/-- Composites with identities lie over the same arrows. -/
theorem isHomLift_comp_eqToHom {𝒳 𝒟 : Type*} [Category* 𝒳] [Category* 𝒟] {q : 𝒳 ⥤ 𝒟} {R S : 𝒟}
    {f : R ⟶ S} {a b b' : 𝒳} {φ : a ⟶ b} (h : b = b') (H : q.IsHomLift f φ) :
    q.IsHomLift f (φ ≫ eqToHom h) := by
  subst h
  rwa [eqToHom_refl, Category.comp_id]

/-- Composites of isomorphisms with identities are isomorphisms. -/
theorem isIso_id_comp_eqToHom {𝒳 : Type*} [Category* 𝒳] {a b b' : 𝒳} {φ : a ⟶ b} (h : b = b')
    (H : IsIso φ) : IsIso (𝟙 a ≫ φ ≫ eqToHom h) := by
  subst h
  rwa [eqToHom_refl, Category.comp_id, Category.id_comp]

/-- **The action of an object** on the homotopy category is given by families of pairs with this
object. -/
theorem nonempty_iso_act_of_families
    (hT : IsTensored (baseFunctor p) (toBaseHo r) (ordinal 0) IsLastVertex)
    (a : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌)
    {E : (tensoredUnderlying p r : SSet.{u}) ⟶ M}
    {B : (tensoredUnderlying p r : SSet.{u}) ⟶ (tensoredUnderlying p r : SSet.{u})}
    {Γ : (tensoredUnderlying p r : SSet.{u}) ⊗ Δ[1] ⟶ A} (Γ₀ : ι₀ ≫ Γ = E ≫ r)
    (Γ₁ : ι₁ ≫ Γ = SSet.const a.1) (Γp : Γ ≫ p = SSet.const (NDelta.pt fun _ => ⦋1⦌))
    (Γc : ∀ x, A.IsInvertibleEdge (MapEdge.component Γ Γ₀ Γ₁ x).edge)
    {Q R : (tensoredUnderlying p r : SSet.{u}) ⊗ Δ[1] ⟶ M} (Q₀ : ι₀ ≫ Q = E)
    (Q₁ : ι₁ ≫ Q = (tensoredUnderlying p r).ι)
    (Qp : Q ≫ r ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk (vertexHom 1 1)).edge)
    (Qc : IsCoCartesianArrows (r ≫ p) Q) (R₀ : ι₀ ≫ R = E)
    (R₁ : ι₁ ≫ R = B ≫ (tensoredUnderlying p r).ι)
    (Rp : R ≫ r ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk (vertexHom 1 0)).edge)
    (Rc : IsCoCartesianArrows (r ≫ p) R) :
    Nonempty (fibreHo p r 0 ⋙ act hT (objectWord p a) ≅ toBaseHo B ⋙ fibreHo p r 0) := by
  let γ : toBaseHo E ⋙ toBaseHo r ⟶ (Functor.const _).obj (objectWord p a).obj :=
    eqToHom (toBaseHo_comp E r).symm ≫ homotopyNatTrans Γ Γ₀ Γ₁ ≫ eqToHom (toBaseHo_const a.1)
  have key (x : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌) :
      γ.app (HomotopyCategory.mk x) = 𝟙 _ ≫ HomotopyCategory.homMk
      (MapEdge.component Γ Γ₀ Γ₁ x).toTruncated ≫ eqToHom
        (const_obj a.1 x) := by
    refine (congrArg₂ (fun f g => f ≫ _ ≫ g) (eqToHom_app _ _) (eqToHom_app _ _)).trans ?_
    rfl
  have : ∀ c, IsIso (γ.app c) := fun c => by
    obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective c
    have := (isInvertibleEdge_iff_isIso_homMk _).1 (Γc x)
    refine (congrArg (fun f => IsIso f) (key x)).mpr ?_
    exact isIso_id_comp_eqToHom _ this
  let γ' := NatIso.ofComponents (fun c => asIso (γ.app c)) fun f => γ.naturality f
  refine nonempty_iso_act hT (objectWord p a) (fibreHo p r 0) (toBaseHo B ⋙ fibreHo p r 0)
    (toBaseHo E) γ' ?_ (homotopyNatTrans Q Q₀ Q₁) ?_
      (homotopyNatTrans R R₀ R₁ ≫ eqToHom (toBaseHo_comp B (tensoredUnderlying p r).ι)) ?_
  · intro c
    obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective c
    refine isHomLift_id_obj (R := ordinal 1) ?_
    refine (congrArg (fun f => (baseFunctor p).IsHomLift (𝟙 (ordinal 1)) f)
      ((key x).trans (Category.id_comp _))).mpr ?_
    have : (baseFunctor p).IsHomLift (𝟙 (ordinal 1)) (HomotopyCategory.homMk
        (MapEdge.component Γ Γ₀ Γ₁ x).toTruncated) := by
      refine isHomLift_homMk (D := (DeltaN.{u} 1)ᵒᵖ) p _ _ ?_
      refine (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) Γp))).trans ?_)
      rw [comp_const, yonedaEquiv_const_one]
      exact nerve.σ₀_mk₀_eq _
    exact isHomLift_comp_eqToHom _ this
  · intro c
    obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective c
    exact isStronglyCocartesian_component Q₀ Q₁ 1 Qp Qc x _
  · intro c
    obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective c
    have h := isStronglyCocartesian_component R₀ R₁ 0 Rp Rc x
      (baseFunctor_obj_deltaUnderlying a)
    refine (congrArg (fun f => (toBaseHo r ⋙ baseFunctor p).IsStronglyCocartesian
      (objectWord p a).s f) ?_).mpr h
    refine (congrArg (_ ≫ ·) (eqToHom_app _ _)).trans (Category.comp_id _)

end InfinityCat

end
