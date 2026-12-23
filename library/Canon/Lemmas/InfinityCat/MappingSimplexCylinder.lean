import Canon.Lemmas.InfinityCat.MappingSimplexPairs
import Canon.Lemmas.InfinityCat.CoCartesianSectionsUniversal

/-!
# Mapping cylinders of a map of diagrams

The mapping cylinders of the components of a map of diagrams of simplicial sets form a diagram,
whose free end is a monomorphism and which retracts onto the target. On pairs over the mapping
simplices the cylinder coordinate is a homotopy between the two ends.

## Main definitions

* `InfinityCat.diagramMappingSimplex.cylinder`, with its two ends and its retraction.
* `InfinityCat.diagramMappingSimplex.cylinderPairs`: the cylinder coordinate on pairs.
* `InfinityCat.diagramMappingSimplex.pairsProd`: the pairs over a cylinder of `K`.
-/

universe v u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet Limits

noncomputable section

namespace InfinityCat.diagramMappingSimplex

variable {C : Type u} [Category.{v} C] {G G' : C ⥤ SSet.{max u v}} (ι : G' ⟶ G)

/-- The mapping cylinders of a map of diagrams. -/
def cylinder : C ⥤ SSet.{max u v} where
  obj c := pushout (ι.app c) (ι₀ : G'.obj c ⟶ G'.obj c ⊗ Δ[1])
  map f := pushout.map _ _ _ _ (G.map f) (G'.map f ▷ Δ[1]) (G'.map f) (ι.naturality f).symm
    (ι₀_comp _).symm
  map_id c := by
    apply pushout.hom_ext <;> simp
  map_comp f g := by
    apply pushout.hom_ext
    · simp only [pushout.map]
      rw [pushout.inl_desc, pushout.inl_desc_assoc, Category.assoc, pushout.inl_desc]
      simp
    · simp only [pushout.map]
      rw [pushout.inr_desc, pushout.inr_desc_assoc, Category.assoc, pushout.inr_desc]
      simp

/-- The base of the cylinders. -/
def cylinderBottom : G ⟶ cylinder ι where
  app _ := pushout.inl _ _
  naturality _ _ _ := (pushout.inl_desc _ _ _).symm

/-- The free end of the cylinders. -/
def cylinderTop : G' ⟶ cylinder ι where
  app c := ι₁ ≫ pushout.inr _ _
  naturality c c' f := by
    simp only [cylinder, pushout.map, Category.assoc]
    rw [pushout.inr_desc, ι₁_comp_assoc]

/-- The retraction of the cylinders. -/
def cylinderRetraction : cylinder ι ⟶ G where
  app c := pushout.desc (𝟙 _) (fst _ _ ≫ ι.app c) (by rw [Category.comp_id, ι₀_fst_assoc])
  naturality c c' f := by
    apply pushout.hom_ext
    · simp only [cylinder, pushout.map]
      rw [pushout.inl_desc_assoc, pushout.inl_desc_assoc, Category.assoc, pushout.inl_desc]
      simp
    · simp only [cylinder, pushout.map]
      rw [pushout.inr_desc_assoc, pushout.inr_desc_assoc, Category.assoc, pushout.inr_desc]
      simp

theorem cylinderBottom_retraction : cylinderBottom ι ≫ cylinderRetraction ι = 𝟙 G := by
  ext c : 2
  exact pushout.inl_desc _ _ _

theorem cylinderTop_retraction : cylinderTop ι ≫ cylinderRetraction ι = ι := by
  ext c : 2
  exact (Category.assoc _ _ _).trans ((congrArg _ (pushout.inr_desc _ _ _)).trans
    (ι₁_fst_assoc _ _))

instance (c : C) : Mono ((cylinderTop ι).app c) := mono_ι₁_inr (ι.app c)

variable {K : SSet.{max u v}} {b : K ⟶ nerve Cᵒᵖ}

/-- A map of diagrams with monomorphic components is a monomorphism on pairs. -/
theorem mono_pairsMap {F F' : C ⥤ SSet.{max u v}} (μ : F' ⟶ F) [∀ c, Mono (μ.app c)] :
    Mono (pairsMap (b := b) μ) := by
  have : ∀ d, Mono ((pairsMap (b := b) μ).app d) := fun d => by
    refine (mono_iff_injective _).2 ?_
    rintro ⟨⟨k, c, x⟩, hp⟩ ⟨⟨k', c', x'⟩, hp'⟩ h
    obtain rfl : k = k' := congrArg (fun p => p.1.1) h
    obtain rfl : c = c' := (show b.app d k = c from hp).symm.trans (show b.app d k = c' from hp')
    have hx : (μ.app _).app d x = (μ.app _).app d x' :=
      eq_of_heq (Sigma.ext_iff.1 (congrArg (fun p => p.1.2) h)).2
    obtain rfl := (mono_iff_injective ((μ.app _).app d)).1 inferInstance hx
    rfl
  exact NatTrans.mono_of_mono_app _

/-- The cylinder coordinate on pairs. -/
def cylinderPairs : (pairs b G' : SSet.{max u v}) ⊗ Δ[1] ⟶ pairs b (cylinder ι) where
  app d := ↾fun p => ⟨(p.1.1.1, ⟨p.1.1.2.1,
    (pushout.inr (ι.app _) (ι₀ : G'.obj _ ⟶ G'.obj _ ⊗ Δ[1])).app d (p.1.1.2.2, p.2)⟩), p.1.2⟩
  naturality {d d'} θ := by
    ext ⟨⟨⟨k, c, x⟩, hp⟩, a⟩
    refine Subtype.ext (Prod.ext rfl (Sigma.ext rfl (heq_of_eq ?_)))
    let f := (c.map (homOfLE (Fin.le_last (θ.unop.toOrderHom (Fin.last _))))).unop
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (pushout.inr_desc (f := ι.app (c.obj (Fin.last d.unop.len)).unop) (g := ι₀)
        (G.map f ≫ pushout.inl (ι.app (c.obj (θ.unop.toOrderHom (Fin.last _))).unop) ι₀)
        (G'.map f ▷ Δ[1] ≫ pushout.inr (ι.app _) ι₀) ?_) d')
      (((G'.obj (c.obj (Fin.last d.unop.len)).unop).map θ x, (Δ[1] : SSet.{max u v}).map θ a) :
        (G'.obj (c.obj (Fin.last d.unop.len)).unop ⊗ Δ[1] : SSet.{max u v}).obj d')).symm.trans ?_
    · rw [ι₀_comp_assoc, ← pushout.condition, ← reassoc_of% ι.naturality f]
    · exact congrArg _ (NatTrans.naturality_apply (pushout.inr (ι.app _)
        (ι₀ : G'.obj (c.obj (Fin.last _)).unop ⟶ G'.obj _ ⊗ Δ[1])) θ
      ((x, a) : (G'.obj (c.obj (Fin.last d.unop.len)).unop ⊗ Δ[1] : SSet.{max u v}).obj d))

theorem ι₀_cylinderPairs :
    ι₀ ≫ cylinderPairs ι = pairsMap (b := b) ι ≫ pairsMap (cylinderBottom ι) := by
  ext d ⟨⟨k, c, x⟩, hp⟩
  refine Subtype.ext (Prod.ext rfl (Sigma.ext rfl (heq_of_eq ?_)))
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (pushout.condition
    (f := ι.app (c.obj (Fin.last _)).unop) (g := ι₀)) d) x).symm

theorem ι₁_cylinderPairs : ι₁ ≫ cylinderPairs ι = pairsMap (b := b) (cylinderTop ι) := rfl

variable {D Z S M : SSet.{max u v}} {q : M ⟶ S} {ν : K ⟶ Z}
  {α : G ⟶ (CategoryTheory.Functor.const C).obj D} {χ : D ⊗ Z ⟶ S}

theorem cylinderPairs_pairsBase :
    cylinderPairs ι ≫ pairsBase ν (cylinderRetraction ι ≫ α) χ =
      fst _ _ ≫ pairsBase (b := b) ν (ι ≫ α) χ := by
  ext d ⟨⟨⟨k, c, x⟩, hp⟩, a⟩
  refine congrArg (fun w => χ.app d w) (Prod.ext ?_ rfl)
  exact congrArg ((α.app _).app d) (ConcreteCategory.congr_hom (NatTrans.congr_app
    (pushout.inr_desc (f := ι.app (c.obj (Fin.last _)).unop) (g := ι₀)
      (𝟙 _) (fst _ _ ≫ ι.app _) (by rw [Category.comp_id, ι₀_fst_assoc])) d)
        ((x, a) : (G'.obj (c.obj (Fin.last _)).unop ⊗ Δ[1] : SSet.{max u v}).obj d))

/-- The pairs over a cylinder of `K` are a cylinder of the pairs. -/
def pairsProd (b : K ⟶ nerve Cᵒᵖ) (G : C ⥤ SSet.{max u v}) :
    (pairs (fst K Δ[1] ≫ b) G : SSet.{max u v}) ≅ (pairs b G : SSet.{max u v}) ⊗ Δ[1] where
  hom :=
    { app := fun _ => ↾fun p => (⟨(p.1.1.1, p.1.2), p.2⟩, p.1.1.2)
      naturality := fun _ _ _ => rfl }
  inv :=
    { app := fun _ => ↾fun p => ⟨((p.1.1.1, p.2), p.1.1.2), p.1.2⟩
      naturality := fun _ _ _ => rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

end InfinityCat.diagramMappingSimplex

end
