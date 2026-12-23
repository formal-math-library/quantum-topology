import Canon.Lemmas.InfinityCat.SpacesPointwiseProducts

/-!
# Transformations into a product of functors to spaces

If two transformations out of a functor to spaces exhibit it, value by value, as the product of
their targets in the homotopy category of spaces, then a class of transformations into it is
determined by its composites with the two: pairing with the diagonal gives a transformation from
it to the product of the targets with invertible components.

## Main results

* `InfinityCat.SpacesProduct.cls_jointly_injective`: classes with equal composites are equal.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial SimplicialCategory Limits Opposite SSet
  CoherentNerve
open CartesianMonoidalCategory (fst snd lift)

noncomputable section

namespace InfinityCat.SpacesProduct

open MapEdge (cls component mapVertex)

attribute [local instance] CoherentNerve.quasicategory_simplicialNerve

variable {T : SSet.{u + 1}}

/-- The pairing of two transformations, followed by the product map, starts at the square. -/
theorem ι₀_pair_comp_map {X Y Z : T ⟶ kanComplexNerve.{u}}
    (π ρ : T ⊗ Δ[1] ⟶ kanComplexNerve.{u}) (π₀ : ι₀ ≫ π = X) (ρ₀ : ι₀ ≫ ρ = Y)
    (hZ : lift X Y ≫ map = Z) : ι₀ ≫ lift π ρ ≫ map = Z := by
  rw [← hZ, ← π₀, ← ρ₀, ← Category.assoc, CartesianMonoidalCategory.comp_lift]

/-- The pairing of two transformations, followed by the product map, ends at the product. -/
theorem ι₁_pair_comp_map {X Y Z : T ⟶ kanComplexNerve.{u}}
    (π ρ : T ⊗ Δ[1] ⟶ kanComplexNerve.{u}) (π₁ : ι₁ ≫ π = X) (ρ₁ : ι₁ ≫ ρ = Y)
    (hZ : lift X Y ≫ map = Z) : ι₁ ≫ lift π ρ ≫ map = Z := by
  rw [← hZ, ← π₁, ← ρ₁, ← Category.assoc, CartesianMonoidalCategory.comp_lift]

/-- Pairings of composable classes compose. -/
theorem cls_pair_comp {f g h f' g' h' : T ⟶ kanComplexNerve.{u}}
    {a b c a' b' c' : T ⊗ Δ[1] ⟶ kanComplexNerve.{u}}
    {a₀ : ι₀ ≫ a = f} {a₁ : ι₁ ≫ a = g} {b₀ : ι₀ ≫ b = g} {b₁ : ι₁ ≫ b = h}
    {c₀ : ι₀ ≫ c = f} {c₁ : ι₁ ≫ c = h} {a'₀ : ι₀ ≫ a' = f'} {a'₁ : ι₁ ≫ a' = g'}
    {b'₀ : ι₀ ≫ b' = g'} {b'₁ : ι₁ ≫ b' = h'} {c'₀ : ι₀ ≫ c' = f'} {c'₁ : ι₁ ≫ c' = h'}
    (e : cls a a₀ a₁ ≫ cls b b₀ b₁ = cls c c₀ c₁)
    (e' : cls a' a'₀ a'₁ ≫ cls b' b'₀ b'₁ = cls c' c'₀ c'₁) :
    cls (lift a a' ≫ map) (ι₀_pair_comp_map a a' a₀ a'₀ rfl) (ι₁_pair_comp_map a a' a₁ a'₁ rfl) ≫
      cls (lift b b' ≫ map) (ι₀_pair_comp_map b b' b₀ b'₀ rfl)
        (ι₁_pair_comp_map b b' b₁ b'₁ rfl) =
      cls (lift c c' ≫ map) (ι₀_pair_comp_map c c' c₀ c'₀ rfl)
        (ι₁_pair_comp_map c c' c₁ c'₁ rfl) := by
  obtain ⟨σ, h₂, h₀, h₁⟩ := (MapEdge.cls_comp_cls_iff a b c a₀ a₁ b₀ b₁ c₀ c₁).1 e
  obtain ⟨σ', h₂', h₀', h₁'⟩ :=
    (MapEdge.cls_comp_cls_iff a' b' c' a'₀ a'₁ b'₀ b'₁ c'₀ c'₁).1 e'
  refine (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨lift σ σ' ≫ map, ?_, ?_, ?_⟩
  all_goals rw [← Category.assoc, CartesianMonoidalCategory.comp_lift]
  · rw [h₂, h₂']
  · rw [h₀, h₀']
  · rw [h₁, h₁']

/-- The component of a pairing followed by the product map is the image of the pair of
components. -/
theorem component_pair_comp_map {f g f' g' : T ⟶ kanComplexNerve.{u}}
    (a a' : T ⊗ Δ[1] ⟶ kanComplexNerve.{u}) (a₀ : ι₀ ≫ a = f) (a₁ : ι₁ ≫ a = g)
    (a'₀ : ι₀ ≫ a' = f') (a'₁ : ι₁ ≫ a' = g') (t : T _⦋0⦌) :
    (component (lift a a' ≫ map) (ι₀_pair_comp_map a a' a₀ a'₀ rfl)
        (ι₁_pair_comp_map a a' a₁ a'₁ rfl) t).edge =
      map.app _ ((component a a₀ a₁ t).edge, (component a' a'₀ a'₁ t).edge) :=
  rfl

/-- **Classes of transformations into a pointwise product are determined by their composites with
the projections.** -/
theorem cls_jointly_injective {f X Y Z : T ⟶ kanComplexNerve.{u}}
    (π ρ : T ⊗ Δ[1] ⟶ kanComplexNerve.{u}) (π₀ : ι₀ ≫ π = X) (π₁ : ι₁ ≫ π = Y)
    (ρ₀ : ι₀ ≫ ρ = X) (ρ₁ : ι₁ ≫ ρ = Z)
    (hprod : ∀ (t : T _⦋0⦌) (w : kanComplexNerve.{u} _⦋0⦌), Function.Bijective
      fun v : homotopyObj w ⟶ homotopyObj (X.app _ t) =>
        (v ≫ homotopyHom (component π π₀ π₁ t), v ≫ homotopyHom (component ρ ρ₀ ρ₁ t)))
    {θ θ' : Truncated.HomotopyCategory.mk (V := (truncation 2).obj (sHom T kanComplexNerve.{u}))
      (mapVertex f) ⟶ Truncated.HomotopyCategory.mk (mapVertex X)}
    (hπ : θ ≫ cls π π₀ π₁ = θ' ≫ cls π π₀ π₁) (hρ : θ ≫ cls ρ ρ₀ ρ₁ = θ' ≫ cls ρ ρ₀ ρ₁) :
    θ = θ' := by
  have hd₀ : ∀ h : T ⟶ kanComplexNerve.{u}, ι₀ ≫ h ▷ Δ[1] ≫ diagonal = h := fun h => by
    rw [ι₀_comp_assoc, ι₀_diagonal, Category.comp_id]
  have hd₁ : ∀ h : T ⟶ kanComplexNerve.{u}, ι₁ ≫ h ▷ Δ[1] ≫ diagonal = lift h h ≫ map :=
    fun h => by
      rw [ι₁_comp_assoc, ι₁_diagonal, ← Category.assoc, CartesianMonoidalCategory.comp_lift,
        Category.comp_id]
  let δ := cls (X ▷ Δ[1] ≫ diagonal) (hd₀ X) (hd₁ X)
  let μ := cls (lift π ρ ≫ map) (ι₀_pair_comp_map π ρ π₀ ρ₀ rfl) (ι₁_pair_comp_map π ρ π₁ ρ₁ rfl)
  obtain ⟨c, c₀, c₁, hc⟩ := MapEdge.exists_cls_eq (δ ≫ μ)
  have : IsIso (cls c c₀ c₁) := by
    refine MapEdge.isIso_cls c c₀ c₁
      ((MapEdge.isInvertibleTransformation_iff c c₀ c₁).2 fun t => ?_)
    change IsIso (homotopyHom (component c c₀ c₁ t))
    rw [← MapEdge.homotopyHom_component_of_cls_comp hc.symm t]
    obtain ⟨p, q, ⟨hlim⟩, hpair⟩ := exists_isLimit_binaryFan (Y.app _ t) (Z.app _ t)
    let d := component (X ▷ Δ[1] ≫ diagonal) (hd₀ X) (hd₁ X) t
    let m := component (lift π ρ ≫ map) (ι₀_pair_comp_map π ρ π₀ ρ₀ rfl)
      (ι₁_pair_comp_map π ρ π₁ ρ₁ rfl) t
    have hd : d.edge = diagonal.app (op ⦋1⦌)
        (kanComplexNerve.{u}.σ 0 (X.app _ t), stdSimplex.objMk₁ 1) := by
      refine (MapEdge.component_precomp_edge diagonal ι₀_diagonal ι₁_diagonal X _ _ t).trans
        ((TwoCells.component_eq_app diagonal _).trans (congrArg (diagonal.app (op ⦋1⦌))
          (Prod.ext ?_ (SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl))))
      exact congrArg (fun φ => kanComplexNerve.{u}.map (Quiver.Hom.op φ) _)
        (SimplexCategory.isTerminalZero.hom_ext _ _)
    obtain ⟨k₁, k₂⟩ := hpair (X.app _ t) (component π π₀ π₁ t) (component ρ ρ₀ ρ₁ t) d m hd
      (component_pair_comp_map π ρ π₀ π₁ ρ₀ ρ₁ t)
    obtain ⟨r, hr⟩ := (hprod t (map.app _ (Y.app _ t, Z.app _ t))).2 (p, q)
    have hr₁ : r ≫ homotopyHom (component π π₀ π₁ t) = p := congrArg Prod.fst hr
    have hr₂ : r ≫ homotopyHom (component ρ ρ₀ ρ₁ t) = q := congrArg Prod.snd hr
    refine ⟨r, (hprod t _).1 (Prod.ext ?_ ?_), BinaryFan.IsLimit.hom_ext hlim ?_ ?_⟩
    · exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hr₁)).trans
        (((Category.assoc _ _ _).trans k₁).trans (Category.id_comp _).symm)
    · exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hr₂)).trans
        (((Category.assoc _ _ _).trans k₂).trans (Category.id_comp _).symm)
    · exact ((Category.assoc _ _ _).trans
        (congrArg (r ≫ ·) ((Category.assoc _ _ _).trans k₁))).trans
        (hr₁.trans (Category.id_comp _).symm)
    · exact ((Category.assoc _ _ _).trans
        (congrArg (r ≫ ·) ((Category.assoc _ _ _).trans k₂))).trans
        (hr₂.trans (Category.id_comp _).symm)
  obtain ⟨a, a₀, a₁, hα⟩ := MapEdge.exists_cls_eq (θ ≫ cls π π₀ π₁)
  obtain ⟨b, b₀, b₁, hβ⟩ := MapEdge.exists_cls_eq (θ ≫ cls ρ ρ₀ ρ₁)
  have key : ∀ (η : Truncated.HomotopyCategory.mk
      (V := (truncation 2).obj (sHom T kanComplexNerve.{u})) (mapVertex f) ⟶
        Truncated.HomotopyCategory.mk (mapVertex X)),
      η ≫ cls π π₀ π₁ = cls a a₀ a₁ → η ≫ cls ρ ρ₀ ρ₁ = cls b b₀ b₁ →
      η ≫ cls c c₀ c₁ = cls (f ▷ Δ[1] ≫ diagonal) (hd₀ f) (hd₁ f) ≫
        cls (lift a b ≫ map) (ι₀_pair_comp_map a b a₀ b₀ rfl)
          (ι₁_pair_comp_map a b a₁ b₁ rfl) := by
    intro η e₁ e₂
    obtain ⟨z, z₀, z₁, rfl⟩ := MapEdge.exists_cls_eq η
    have hnat : cls z z₀ z₁ ≫ δ = cls (f ▷ Δ[1] ≫ diagonal) (hd₀ f) (hd₁ f) ≫
        cls (lift z z ≫ map) (ι₀_pair_comp_map z z z₀ z₀ rfl)
          (ι₁_pair_comp_map z z z₁ z₁ rfl) := by
      refine MapEdge.cls_square (z ▷ Δ[1] ≫ diagonal) _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
      · rw [ι₀_comp_assoc, ι₀_diagonal, Category.comp_id]
      · rw [← comp_whiskerRight_assoc, z₁]
      · rw [← comp_whiskerRight_assoc, z₀]
      · rw [ι₁_comp_assoc, ι₁_diagonal, ← Category.assoc, CartesianMonoidalCategory.comp_lift,
          Category.comp_id]
    rw [hc, ← Category.assoc, hnat, Category.assoc]
    exact congrArg (_ ≫ ·) (cls_pair_comp e₁ e₂)
  rw [← cancel_mono (cls c c₀ c₁), key θ hα.symm hβ.symm,
    key θ' (hπ.symm.trans hα.symm) (hρ.symm.trans hβ.symm)]

end InfinityCat.SpacesProduct

end
