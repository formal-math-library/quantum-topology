import Canon.InfinityCat.Adjunction
import Canon.Lemmas.InfinityCat.ComparisonMap

/-!
# The unit of an adjunction is a unit transformation

For an adjunction of quasicategories with unit `u` and counit `c` the map
`Map(x, G y) ⟶ Map(F x, y)` that applies `F` and composes with `c y` is inverse up to homotopy to
the map that applies `G` and precomposes with `u x`: this follows from the two triangle
equalities and the naturality of the counit and the unit along the tautological families.

## Main results

* `InfinityCat.Adjunction.isUnitTransformation`: the unit is a unit transformation.
* `InfinityCat.Adjunction.isLeftAdjoint`: the left adjoint of an adjunction is a left adjoint.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace MapEdge

variable {K K' X Y : SSet.{u}} [X.Quasicategory] {f g k : K ⟶ X} {a b c : K ⊗ Δ[1] ⟶ X}
  {a₀ : ι₀ ≫ a = f} {a₁ : ι₁ ≫ a = g} {b₀ : ι₀ ≫ b = g} {b₁ : ι₁ ≫ b = k}
  {c₀ : ι₀ ≫ c = f} {c₁ : ι₁ ≫ c = k}

/-- Restriction along a map preserves composites of classes. -/
theorem cls_comp_cls_restrict (h : cls a a₀ a₁ ≫ cls b b₀ b₁ = cls c c₀ c₁) (χ : K' ⟶ K)
    {f' g' k' : K' ⟶ X} {a' b' c' : K' ⊗ Δ[1] ⟶ X} (ha : (χ ▷ Δ[1]) ≫ a = a')
    (hb : (χ ▷ Δ[1]) ≫ b = b') (hc : (χ ▷ Δ[1]) ≫ c = c')
    (a₀' : ι₀ ≫ a' = f') (a₁' : ι₁ ≫ a' = g') (b₀' : ι₀ ≫ b' = g') (b₁' : ι₁ ≫ b' = k')
    (c₀' : ι₀ ≫ c' = f') (c₁' : ι₁ ≫ c' = k') :
    cls a' a₀' a₁' ≫ cls b' b₀' b₁' = cls c' c₀' c₁' := by
  obtain ⟨σ, h₂, h₀, h₁⟩ := (cls_comp_cls_iff a b c a₀ a₁ b₀ b₁ c₀ c₁).1 h
  refine (cls_comp_cls_iff a' b' c' a₀' a₁' b₀' b₁' c₀' c₁').2 ⟨(χ ▷ Δ[2]) ≫ σ, ?_, ?_, ?_⟩
  · rw [← Category.assoc, whisker_exchange, Category.assoc, h₂, ha]
  · rw [← Category.assoc, whisker_exchange, Category.assoc, h₀, hb]
  · rw [← Category.assoc, whisker_exchange, Category.assoc, h₁, hc]

/-- Composition with a map preserves composites of classes. -/
theorem cls_comp_cls_map [Y.Quasicategory] (h : cls a a₀ a₁ ≫ cls b b₀ b₁ = cls c c₀ c₁)
    (F : X ⟶ Y) {f' g' k' : K ⟶ Y} {a' b' c' : K ⊗ Δ[1] ⟶ Y} (ha : a ≫ F = a')
    (hb : b ≫ F = b') (hc : c ≫ F = c')
    (a₀' : ι₀ ≫ a' = f') (a₁' : ι₁ ≫ a' = g') (b₀' : ι₀ ≫ b' = g') (b₁' : ι₁ ≫ b' = k')
    (c₀' : ι₀ ≫ c' = f') (c₁' : ι₁ ≫ c' = k') :
    cls a' a₀' a₁' ≫ cls b' b₀' b₁' = cls c' c₀' c₁' := by
  obtain ⟨σ, h₂, h₀, h₁⟩ := (cls_comp_cls_iff a b c a₀ a₁ b₀ b₁ c₀ c₁).1 h
  refine (cls_comp_cls_iff a' b' c' a₀' a₁' b₀' b₁' c₀' c₁').2 ⟨σ ≫ F, ?_, ?_, ?_⟩
  · rw [← Category.assoc, h₂, ha]
  · rw [← Category.assoc, h₀, hb]
  · rw [← Category.assoc, h₁, hc]

end MapEdge

namespace Adjunction

open MapSpace

variable {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}

/-- The component of a transformation at a vertex, as a family of edges on any shape. -/
theorem snd_component {X Y : SSet.{u}} (M : SSet.{u}) (h : X ⊗ Δ[1] ⟶ Y) (x : X _⦋0⦌) :
    snd M Δ[1] ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ h)) =
      (SSet.const x ▷ Δ[1]) ≫ h := by
  rw [Equiv.symm_apply_apply, comp_lift_assoc, comp_const, Category.comp_id]
  congr 1

/-- The unit of an adjunction is a unit transformation. -/
theorem isUnitTransformation (adj : Adjunction F G) :
    IsUnitTransformation F.hom G.hom adj.unit := by
  have : C.obj.Quasicategory := C.property
  have : D.obj.Quasicategory := D.property
  refine ⟨adj.ι₀_unit, adj.ι₁_unit, fun x => ?_⟩
  let e : Edge x (G.hom.app _ (F.hom.app _ x)) := Edge.mk
    (yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ adj.unit))
    ((δ_one_component _ _).trans (by rw [adj.ι₀_unit]; rfl))
    ((δ_zero_component _ _).trans (by rw [adj.ι₁_unit]; rfl))
  have u₀' : ∀ {Z : SSet.{u}} (k : C.obj ⟶ Z), ι₀ ≫ adj.unit ≫ k = k := fun k => by
    rw [← Category.assoc, adj.ι₀_unit, Category.id_comp]
  have u₁' : ∀ {Z : SSet.{u}} (k : C.obj ⟶ Z), ι₁ ≫ adj.unit ≫ k = F.hom ≫ G.hom ≫ k :=
    fun k => by rw [← Category.assoc, adj.ι₁_unit, Category.assoc]
  have c₀' : ∀ {Z : SSet.{u}} (k : D.obj ⟶ Z), ι₀ ≫ adj.counit ≫ k = G.hom ≫ F.hom ≫ k :=
    fun k => by rw [← Category.assoc, adj.ι₀_counit, Category.assoc]
  have c₁' : ∀ {Z : SSet.{u}} (k : D.obj ⟶ Z), ι₁ ≫ adj.counit ≫ k = k := fun k => by
    rw [← Category.assoc, adj.ι₁_counit, Category.id_comp]
  refine ⟨e, rfl, fun y => ?_⟩
  let fx := F.hom.app _ x
  let gy := G.hom.app _ y
  let M := SSet.mapSpace D.obj fx y
  let N := SSet.mapSpace C.obj x gy
  obtain ⟨φ, hφ⟩ := exists_isComparisonMap e y
  let u₁ : M ⊗ Δ[1] ⟶ C.obj := (SSet.const x ▷ Δ[1]) ≫ adj.unit
  have hu : snd M Δ[1] ≫ SSet.yonedaEquiv.symm e.edge = u₁ := snd_component M adj.unit x
  obtain ⟨σ, s₂, s₀, s₁⟩ := hφ
  have φEq := (MapEdge.cls_comp_cls_iff (K := M) (f := SSet.const x)
    (g := SSet.const (G.hom.app _ fx)) (k := SSet.const gy) u₁ (mapSpaceEval _ fx y ≫ G.hom)
    (family φ) (by simp [u₁, adj.ι₀_unit, u₀']) (by simp [u₁, adj.ι₁_unit, u₁', fx])
    (by simp) (by simp [gy]) (ι₀_family φ) (ι₁_family φ)).2 ⟨σ, s₂.trans hu, s₀, s₁⟩
  let cy : N ⊗ Δ[1] ⟶ D.obj := (SSet.const y ▷ Δ[1]) ≫ adj.counit
  obtain ⟨h, h₀, h₁, hh⟩ := MapEdge.exists_cls_eq
    (MapEdge.cls (K := N) (f := SSet.const fx) (g := SSet.const (F.hom.app _ gy))
        (mapSpaceEval C.obj x gy ≫ F.hom) (by simp [fx]) (by simp [gy]) ≫
      MapEdge.cls (g := SSet.const y) cy (by simp [cy, adj.ι₀_counit, c₀', gy])
        (by simp [cy, adj.ι₁_counit, c₁']))
  obtain ⟨ψ, rfl⟩ := exists_family_eq h h₀ h₁
  refine ⟨φ, ⟨σ, s₂, s₀, s₁⟩, (isHomotopyEquivalence_iff φ).2 ⟨ψ, ?_, ?_⟩⟩
  · have a := MapEdge.cls_comp_cls_map φEq F.hom (f' := SSet.const fx)
      (g' := SSet.const (F.hom.app _ (G.hom.app _ fx))) (k' := SSet.const (F.hom.app _ gy))
      rfl rfl rfl (by simp [u₁, adj.ι₀_unit, u₀', fx]) (by simp [u₁, adj.ι₁_unit, u₁', fx])
      (by simp [gy]) (by simp [gy]) (by simp [fx]) (by simp [gy])
    have b := MapEdge.cls_comp_cls_restrict hh.symm φ
      (a' := family φ ≫ F.hom) (b' := (SSet.const y ▷ Δ[1]) ≫ adj.counit)
      (c' := family (φ ≫ ψ)) (f' := SSet.const fx) (g' := SSet.const (F.hom.app _ gy))
      (k' := SSet.const y) (by simp [family, gy]) (by simp [cy, ← comp_whiskerRight_assoc])
      (family_comp φ ψ).symm (by simp [fx]) (by simp [gy]) (by simp [adj.ι₀_counit, c₀', gy])
      (by simp [adj.ι₁_counit, c₁']) (ι₀_family _) (ι₁_family _)
    have n := MapEdge.cls_square ((mapSpaceEval D.obj fx y ▷ Δ[1]) ≫ adj.counit)
      (f := SSet.const (F.hom.app _ (G.hom.app _ fx))) (g := SSet.const (F.hom.app _ gy))
      (g' := SSet.const fx) (k := SSet.const y) ((mapSpaceEval D.obj fx y ≫ G.hom) ≫ F.hom)
      ((SSet.const y ▷ Δ[1]) ≫ adj.counit) ((SSet.const fx ▷ Δ[1]) ≫ adj.counit)
      (family (𝟙 M)) (by simp [gy]) (by simp [gy]) (by simp [adj.ι₀_counit, c₀', gy])
      (by simp [adj.ι₁_counit, c₁']) (by simp [adj.ι₀_counit, c₀']) (by simp [adj.ι₁_counit, c₁', fx])
      (ι₀_family _) (ι₁_family _) (by simp [adj.ι₀_counit, c₀'])
      (by rw [← comp_whiskerRight_assoc, ι₁_eval]) (by rw [← comp_whiskerRight_assoc, ι₀_eval])
      (by simp [M, family_id, adj.ι₁_counit, c₁'])
    obtain ⟨τ, t₂, t₀, t₁⟩ := adj.left_triangle
    have t := (MapEdge.cls_comp_cls_iff (K := M) (f := SSet.const fx)
      (g := SSet.const (F.hom.app _ (G.hom.app _ fx))) (k := SSet.const fx) (u₁ ≫ F.hom)
      ((SSet.const fx ▷ Δ[1]) ≫ adj.counit) (fst M Δ[1] ≫ SSet.const fx)
      (by simp [u₁, adj.ι₀_unit, u₀', fx]) (by simp [u₁, adj.ι₁_unit, u₁', fx])
      (by simp [adj.ι₀_counit, c₀']) (by simp [adj.ι₁_counit, c₁', fx]) (ι₀_fst_assoc _ _)
      (ι₁_fst_assoc _ _)).2 ⟨(SSet.const x ▷ Δ[2]) ≫ τ,
        by rw [← Category.assoc, whisker_exchange, Category.assoc, t₂]; simp [u₁],
        by rw [← Category.assoc, whisker_exchange, Category.assoc, t₀,
          ← comp_whiskerRight_assoc, const_comp],
        by rw [← Category.assoc, whisker_exchange, Category.assoc, t₁]; simp [fx]⟩
    refine b.symm.trans ?_
    rw [← a, Category.assoc, n, ← Category.assoc, t, MapEdge.cls_fst, Category.id_comp]
    rfl
  · have a := MapEdge.cls_comp_cls_restrict φEq ψ
      (a' := (SSet.const x ▷ Δ[1]) ≫ adj.unit) (b' := family ψ ≫ G.hom)
      (c' := family (ψ ≫ φ)) (f' := SSet.const x) (g' := SSet.const (G.hom.app _ fx))
      (k' := SSet.const gy) (by simp [u₁, ← comp_whiskerRight_assoc]) (by simp [family])
      (family_comp ψ φ).symm (by simp [adj.ι₀_unit, u₀']) (by simp [adj.ι₁_unit, u₁', fx])
      (by simp) (by simp [gy]) (ι₀_family _) (ι₁_family _)
    have b := MapEdge.cls_comp_cls_map hh.symm G.hom
      (f' := SSet.const (G.hom.app _ fx))
      (g' := SSet.const (G.hom.app _ (F.hom.app _ gy))) (k' := SSet.const gy)
      rfl rfl rfl (by simp [fx]) (by simp [gy]) (by simp [cy, adj.ι₀_counit, c₀', gy])
      (by simp [cy, adj.ι₁_counit, c₁', gy]) (by simp) (by simp [gy])
    have n := MapEdge.cls_square ((mapSpaceEval C.obj x gy ▷ Δ[1]) ≫ adj.unit)
      (f := SSet.const x) (g := SSet.const gy)
      (g' := SSet.const (G.hom.app _ fx)) (k := SSet.const (G.hom.app _ (F.hom.app _ gy)))
      (family (𝟙 N)) ((SSet.const gy ▷ Δ[1]) ≫ adj.unit) ((SSet.const x ▷ Δ[1]) ≫ adj.unit)
      ((mapSpaceEval C.obj x gy ≫ F.hom) ≫ G.hom)
      (ι₀_family _) (ι₁_family _) (by simp [adj.ι₀_unit, u₀']) (by simp [adj.ι₁_unit, u₁'])
      (by simp [adj.ι₀_unit, u₀']) (by simp [adj.ι₁_unit, u₁', fx]) (by simp [fx]) (by simp)
      (by simp [N, family_id, adj.ι₀_unit, u₀']) (by rw [← comp_whiskerRight_assoc, ι₁_eval])
      (by rw [← comp_whiskerRight_assoc, ι₀_eval]) (by simp [adj.ι₁_unit, u₁'])
    obtain ⟨τ, t₂, t₀, t₁⟩ := adj.right_triangle
    have t := (MapEdge.cls_comp_cls_iff (K := N) (f := SSet.const gy)
      (g := SSet.const (G.hom.app _ (F.hom.app _ gy))) (k := SSet.const gy)
      ((SSet.const gy ▷ Δ[1]) ≫ adj.unit) (cy ≫ G.hom) (fst N Δ[1] ≫ SSet.const gy)
      (by simp [adj.ι₀_unit, u₀']) (by simp [adj.ι₁_unit, u₁']) (by simp [cy, adj.ι₀_counit, c₀', gy])
      (by simp [cy, adj.ι₁_counit, c₁', gy]) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)).2
      ⟨(SSet.const y ▷ Δ[2]) ≫ τ,
        by rw [← Category.assoc, whisker_exchange, Category.assoc, t₂,
          ← comp_whiskerRight_assoc, const_comp],
        by rw [← Category.assoc, whisker_exchange, Category.assoc, t₀]; simp [cy],
        by rw [← Category.assoc, whisker_exchange, Category.assoc, t₁]; simp [gy]⟩
    refine a.symm.trans ?_
    rw [← b, ← Category.assoc, ← n, Category.assoc, t, MapEdge.cls_fst, Category.comp_id]
    rfl

/-- The left functor of an adjunction is left adjoint to the right one in the sense of unit
transformations. -/
theorem isLeftAdjoint (adj : Adjunction F G) : IsLeftAdjoint F.hom G.hom :=
  ⟨adj.unit, adj.isUnitTransformation⟩

end Adjunction

end InfinityCat
