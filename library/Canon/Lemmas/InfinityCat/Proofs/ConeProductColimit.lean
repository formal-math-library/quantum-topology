/-
Colimit cocones on the product of a simplicial set with a cone.
-/
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitColumn
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoconeVertices

/-!
# Cocones on a product with a cone

Let `G` be a map on `K ⊗ cone L` that is a colimit cocone on `L` at every vertex of `K`.  A
cocone under `G` is then a colimit cocone on the base `K ⊗ L` exactly when it is one at the tip,
on `K`: restriction to either end is a trivial fibration.  This is the form of iterated colimits
that also descends from the product to a factor.

See more: Lurie, *Higher topos theory*, Lemma 5.5.2.3.

## Main results

* `SSet.cone.ι₁_body`
* `SSet.cone.isColimitCylinder_base_iff_tip`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet.cone

variable {K L Y : SSet.{u}}

/-- The end of the cylinder of a cone is its tip. -/
theorem ι₁_body (L : SSet.{u}) : ι₁ ≫ body L = const (tip L) :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    (eq_tip_of_mem (L := L) (fun _ ↦ rfl)).trans rfl

variable [Quasicategory Y]

/-- If a map on `K ⊗ cone L` is a colimit cocone at every vertex of `K`, restriction of the
cocones under it to `K ⊗ L` is a trivial fibration. -/
theorem rlp_reindex_whiskerLeft_base (G : K ⊗ cone L ⟶ Y)
    (hG : ∀ a : K _⦋0⦌, IsColimitCylinder (body L ≫ lift (const a) (𝟙 _) ≫ G)
      ((lift (const a) (𝟙 _) ≫ G).app _ (tip L))) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (coconeSpace_o.reindex (K ◁ base L) G) := by
  have hr : Subcomplex.range (K ◁ base L) =
      (⊤ : K.Subcomplex).prod (Subcomplex.range (base L)) := by
    ext m ⟨a, x⟩
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨trivial, y.2, congrArg Prod.snd hy⟩,
      fun ⟨_, l, hl⟩ ↦ ⟨(a, l), Prod.ext rfl hl⟩⟩
  have : Mono (K ◁ base L) := by
    have : ∀ m, Mono ((K ◁ base L).app m) := fun m ↦ (mono_iff_injective _).2 fun x y hxy ↦
      Prod.ext (congrArg Prod.fst hxy :) ((mono_iff_injective ((base L).app m)).1
        inferInstance (congrArg Prod.snd hxy :))
    exact NatTrans.mono_of_mono_app _
  have hvert : ∀ a : K _⦋0⦌,
      ExtendsCocones (Subcomplex.range (base L)) (lift (const a) (𝟙 _) ≫ G) := by
    intro a W W' b k k₀ k₁
    have := rlp_reindex_base _ (hG a) W'.ι (inferInstanceAs (Mono _))
    exact coconeSpace_o.exists_coconeExtension_of_hasLiftingProperty (base L) _ W' b k k₀ k₁
  refine coconeSpace_o.rlp_reindex_of_extension _ G fun n ↦ ?_
  rw [hr]
  exact extendsCocones_top_prod hvert ∂Δ[n]

/-- Restriction of cocones on `K ⊗ cone L` to the tip is a trivial fibration. -/
theorem rlp_reindex_tipPart_prod (G : K ⊗ cone L ⟶ Y) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (coconeSpace_o.reindex ((⊤ : K.Subcomplex).prod (tipPart L)).ι G) := by
  refine coconeSpace_o.rlp_reindex_of_deformation _
    (lift (fst _ _ ≫ fst _ _) (snd _ _ ▷ Δ[1] ≫ push L)) ?_ ?_ G
  · rw [CartesianMonoidalCategory.comp_lift, ι₀_comp_assoc, ι₀_push, Category.comp_id]
    exact CartesianMonoidalCategory.hom_ext _ _ (SSet.hom_ext fun _ ↦ rfl)
      (SSet.hom_ext fun _ ↦ rfl)
  · rintro m ⟨⟨a, x⟩, e⟩ hz
    refine ⟨trivial, tipPart_unionProd_le L m (?_ : ((x, e) : (cone L ⊗ Δ[1]).obj m) ∈ _)⟩
    rcases hz with ⟨-, he⟩ | ⟨⟨-, hx⟩, -⟩
    exacts [Or.inl ⟨trivial, he⟩, Or.inr ⟨hx, trivial⟩]

/-- **Cocones on a product with a cone.**  If `G` is a colimit cocone on `L` at every vertex of
`K`, a cocone under `G` is a colimit cocone on `K ⊗ L` exactly when it is one at the tip. -/
theorem isColimitCylinder_base_iff_tip (G : K ⊗ cone L ⟶ Y)
    (ξ : (K ⊗ cone L) ⊗ Δ[1] ⟶ Y) (z : Y _⦋0⦌) (h₀ : ι₀ ≫ ξ = G) (h₁ : ι₁ ≫ ξ = const z)
    (hG : ∀ a : K _⦋0⦌, IsColimitCylinder (body L ≫ lift (const a) (𝟙 _) ≫ G)
      ((lift (const a) (𝟙 _) ≫ G).app _ (tip L))) :
    IsColimitCylinder ((K ◁ base L) ▷ Δ[1] ≫ ξ) z ↔
      IsColimitCylinder (lift (𝟙 K) (const (tip L)) ▷ Δ[1] ≫ ξ) z := by
  let H : Homotopy G (const z) :=
    { h := ξ
      rel := by ext _ ⟨⟨_, h⟩, _⟩; exact h.elim
      h₀ := h₀
      h₁ := h₁ }
  let restr : ∀ {A : SSet.{u}} (i : A ⟶ K ⊗ cone L), Homotopy (i ≫ G) (const z) := fun {A} i ↦
    { h := i ▷ Δ[1] ≫ ξ
      rel := by ext _ ⟨⟨_, h⟩, _⟩; exact h.elim
      h₀ := by rw [ι₀_comp_assoc, h₀]; rfl
      h₁ := by rw [ι₁_comp_assoc, h₁]; rfl }
  have hrestr : ∀ {A : SSet.{u}} (i : A ⟶ K ⊗ cone L),
      (coconeSpace_o.reindex i G).app _ (coconeSpace_o.ofHomotopy H) =
        coconeSpace_o.ofHomotopy (restr i) :=
    fun i ↦ CoconeSimplex.ext rfl (SSet.hom_ext fun _ ↦ rfl)
  let A : (K ⊗ cone L).Subcomplex := (⊤ : K.Subcomplex).prod (tipPart L)
  let j : K ⟶ (A : SSet.{u}) := Subcomplex.lift (lift (𝟙 K) (const (tip L))) (by
    rintro m - ⟨a, rfl⟩
    exact ⟨trivial, fun i ↦ rfl⟩)
  have : IsIso j := ⟨A.ι ≫ fst _ _, SSet.hom_ext fun _ ↦ rfl, SSet.hom_ext fun m ↦
    ConcreteCategory.hom_ext _ _ fun ⟨⟨a, x⟩, hx⟩ ↦ by
      refine Subtype.ext ?_
      exact Prod.ext (α := K.obj m) rfl (eq_tip_of_mem hx.2).symm⟩
  refine (isColimitCylinder_iff (restr (K ◁ base L))).trans
    (Iff.trans ?_ (isColimitCylinder_iff (restr (j ≫ A.ι))).symm)
  rw [← hrestr, ← hrestr]
  refine (isInitialVertex_map_iff_of_rlp (rlp_reindex_whiskerLeft_base G hG) _).trans ?_
  refine (isInitialVertex_map_iff_of_rlp (rlp_reindex_tipPart_prod G) _).symm.trans ?_
  refine (coconeSpace_o.isColimitCocone_reindex_rightAnodyne j (rightAnodyne.of_isIso j) _
    _).symm.trans ?_
  exact iff_of_eq (congrArg IsColimitCocone_o (CoconeSimplex.ext rfl (SSet.hom_ext fun _ ↦ rfl)))

end SSet.cone
