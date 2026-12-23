import Canon.HigherCat.MonoidalFun
import Canon.Lemmas.HigherCat.CoherentNat
import Canon.Lemmas.HigherCat.HomotopyClass
import Canon.Lemmas.HigherCat.NerveComposition
import Canon.Lemmas.HigherCat.ZeroTruncatedMaps

/-!
# Coherent maps of spaces into a space without higher homotopy

With no direction a homotopy coherent family is determined by its map on the chain of length
zero. So, for a Kan complex `E` with fillers in dimensions at least `2`, precomposition with an
endomorphism of the source that moves no vertex out of its path component is homotopic to the
identity of the space of coherent maps into `E`.

## Main definitions and results

* `HigherCat.coherentNat.ofFamily`: the map classified by a coherent family.
* `HigherCat.coherentNat.homotopyClass_precomp_eq_id`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

open NUpleSimplicialSpace

section General

variable {D : Type} [SmallCategory D] {F F' G : D ⥤ SSet.{u}} {K K' : SSet.{u}}

/-- The map from the parameter object of a coherent family to the homotopy coherent natural
transformations. -/
def coherentNat.ofFamily (φ : CoherentFamily F G K) (h : φ.IsCoherent) : K ⟶ coherentNat F G where
  app q := ↾fun x => ⟨φ.comap (SSet.yonedaEquiv.symm x), h.comap _⟩
  naturality q q' f := by
    refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
    refine Eq.trans ?_ (φ.comap_comp _ _)
    exact congrArg (fun κ => φ.comap κ) (SSet.yonedaEquiv_symm_naturality_left f.unop x).symm

/-- Reparametrisation of a family precomposes the map that it classifies. -/
theorem coherentNat.comp_ofFamily (κ : K' ⟶ K) (φ : CoherentFamily F G K) (h : φ.IsCoherent) :
    κ ≫ coherentNat.ofFamily φ h = coherentNat.ofFamily (φ.comap κ) (h.comap κ) := by
  ext q x
  refine Subtype.ext ?_
  exact (congrArg (fun t => φ.comap t) (SSet.yonedaEquiv_symm_comp x κ).symm).trans
    (φ.comap_comp κ _)

/-- The universal family classifies the identity. -/
theorem coherentNat.ofFamily_universal (F G : D ⥤ SSet.{u}) :
    coherentNat.ofFamily (coherentNat.universal F G) (coherentNat.universal_isCoherent F G) =
      𝟙 _ := by
  ext q φ
  refine Subtype.ext (funext fun m => funext fun σ => ?_)
  ext r ⟨a, t, p⟩
  refine congrArg (fun w => (φ.1 m σ).app r ⟨a, t, w⟩) ?_
  exact (SSet.stdSimplex.map_objEquiv_symm _ _).trans
    ((congrArg SSet.stdSimplex.objEquiv.symm (Category.id_comp _)).trans
      (Equiv.symm_apply_apply _ _))

/-- The precomposed universal family classifies precomposition. -/
theorem coherentNat.ofFamily_universal_precomp (α : F' ⟶ F) (G : D ⥤ SSet.{u}) :
    coherentNat.ofFamily ((coherentNat.universal F G).precomp α)
      ((coherentNat.universal_isCoherent F G).precomp α) = coherentNat.precomp α G := by
  rw [← Category.id_comp (coherentNat.precomp α G), ← coherentNat.ofFamily_universal F G]
  ext q x
  exact Subtype.ext (CoherentFamily.precomp_comap α _ _).symm

end General

section Zero

/-- The only multi-index of length `0`. -/
abbrev onlyIndex : (Fin 0 → SimplexCategory)ᵒᵖ :=
  op (zeroIndex 0)

/-- The morphism between any two multi-indices of length `0`. -/
def homZero (a b : (Fin 0 → SimplexCategory)ᵒᵖ) : a ⟶ b :=
  Quiver.Hom.op fun i => Fin.elim0 i

variable {F G : NUpleSimplicialSpace.{u} 0} {K K' : SSet.{u}}

/-- The family, with no direction, of a map on the chain of length zero. -/
def CoherentFamily.ofZero (h : F.obj onlyIndex ⊗ Δ[0] ⊗ K ⟶ G.obj onlyIndex) :
    CoherentFamily F G K :=
  fun m σ => F.map (homZero σ.left onlyIndex) ▷ (Δ[m] ⊗ K) ≫
    F.obj onlyIndex ◁ (SSet.stdSimplex.isTerminalObj₀.from Δ[m] ▷ K) ≫ h ≫
      G.map (homZero onlyIndex σ.right)

/-- The family of a map on the chain of length zero is coherent. -/
theorem CoherentFamily.ofZero_isCoherent (h : F.obj onlyIndex ⊗ Δ[0] ⊗ K ⟶ G.obj onlyIndex) :
    (CoherentFamily.ofZero h).IsCoherent := by
  intro k m θ σ
  have gen : ∀ {a b c e : (Fin 0 → SimplexCategory)ᵒᵖ} (x : a ⟶ b) (y : c ⟶ e),
      F.map x ▷ (Δ[k] ⊗ K) ≫ (F.map (homZero b onlyIndex) ▷ (Δ[k] ⊗ K) ≫
        F.obj onlyIndex ◁ (SSet.stdSimplex.isTerminalObj₀.from Δ[k] ▷ K) ≫ h ≫
          G.map (homZero onlyIndex c)) ≫ G.map y =
      F.obj a ◁ (SSet.stdSimplex.map θ ▷ K) ≫ F.map (homZero a onlyIndex) ▷ (Δ[m] ⊗ K) ≫
        F.obj onlyIndex ◁ (SSet.stdSimplex.isTerminalObj₀.from Δ[m] ▷ K) ≫ h ≫
          G.map (homZero onlyIndex e) := by
    intro a b c e x y
    obtain rfl := eq_op_zeroIndex_zero a
    obtain rfl := eq_op_zeroIndex_zero b
    obtain rfl := eq_op_zeroIndex_zero c
    obtain rfl := eq_op_zeroIndex_zero e
    obtain rfl : x = 𝟙 _ := hom_fin_zero_ext _ _
    obtain rfl : y = 𝟙 _ := hom_fin_zero_ext _ _
    rw [hom_fin_zero_ext (homZero onlyIndex onlyIndex) (𝟙 _), F.map_id, G.map_id]
    simp only [id_whiskerRight, Category.id_comp, Category.comp_id]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← comp_whiskerRight]
    congr 3
  exact gen _ _

/-- With no direction a coherent family is the family of its map on the chain of length zero. -/
theorem CoherentFamily.eq_ofZero {φ : CoherentFamily F G K} (hφ : φ.IsCoherent) :
    φ = CoherentFamily.ofZero (φ 0 (ComposableArrows.mk₀ onlyIndex)) := by
  funext m σ
  let θ : ⦋m⦌ ⟶ ⦋0⦌ := SimplexCategory.const ⦋m⦌ ⦋0⦌ 0
  obtain rfl : σ = (nerve (Fin 0 → SimplexCategory)ᵒᵖ).map θ.op (ComposableArrows.mk₀ onlyIndex) :=
    CategoryTheory.Functor.ext (fun _ => Opposite.unop_injective (funext fun i => i.elim0))
      fun _ _ _ => hom_fin_zero_ext _ _
  have gen : ∀ {a b : (Fin 0 → SimplexCategory)ᵒᵖ} (ψ : F.obj a ⊗ Δ[m] ⊗ K ⟶ G.obj b)
      (ψ₀ : F.obj onlyIndex ⊗ Δ[0] ⊗ K ⟶ G.obj onlyIndex) (x : onlyIndex ⟶ a) (y : b ⟶ onlyIndex),
      F.map x ▷ (Δ[m] ⊗ K) ≫ ψ ≫ G.map y = F.obj onlyIndex ◁ (SSet.stdSimplex.map θ ▷ K) ≫ ψ₀ →
      ψ = F.map (homZero a onlyIndex) ▷ (Δ[m] ⊗ K) ≫
        F.obj onlyIndex ◁ (SSet.stdSimplex.isTerminalObj₀.from Δ[m] ▷ K) ≫ ψ₀ ≫
          G.map (homZero onlyIndex b) := by
    intro a b ψ ψ₀ x y h
    obtain rfl := eq_op_zeroIndex_zero a
    obtain rfl := eq_op_zeroIndex_zero b
    obtain rfl : x = 𝟙 _ := hom_fin_zero_ext _ _
    obtain rfl : y = 𝟙 _ := hom_fin_zero_ext _ _
    rw [hom_fin_zero_ext (homZero onlyIndex onlyIndex) (𝟙 _), SSet.stdSimplex.isTerminalObj₀.hom_ext
      (SSet.stdSimplex.isTerminalObj₀.from Δ[m]) (SSet.stdSimplex.map θ)]
    simpa using h
  exact gen _ _ _ _ (hφ m 0 θ (ComposableArrows.mk₀ onlyIndex))

/-- Coherent families with no direction are equal when their maps on the chain of length zero
are. -/
theorem CoherentFamily.ext_zero {φ ψ : CoherentFamily F G K} (hφ : φ.IsCoherent)
    (hψ : ψ.IsCoherent)
    (h : φ 0 (ComposableArrows.mk₀ onlyIndex) = ψ 0 (ComposableArrows.mk₀ onlyIndex)) : φ = ψ := by
  rw [CoherentFamily.eq_ofZero hφ, CoherentFamily.eq_ofZero hψ, h]

/-- The map on the chain of length zero of the family of a map. -/
theorem CoherentFamily.ofZero_apply_zero (h : F.obj onlyIndex ⊗ Δ[0] ⊗ K ⟶ G.obj onlyIndex) :
    CoherentFamily.ofZero h 0 (ComposableArrows.mk₀ onlyIndex) = h := by
  change F.map (homZero onlyIndex onlyIndex) ▷ (Δ[0] ⊗ K) ≫
    F.obj onlyIndex ◁ (SSet.stdSimplex.isTerminalObj₀.from Δ[0] ▷ K) ≫ h ≫
      G.map (homZero onlyIndex onlyIndex) = h
  rw [hom_fin_zero_ext (homZero onlyIndex onlyIndex) (𝟙 _), F.map_id, G.map_id,
    SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.stdSimplex.isTerminalObj₀.from Δ[0]) (𝟙 _)]
  simp

/-- With no direction, precomposition with an endomorphism that keeps every vertex in its path
component is homotopic to the identity of the coherent maps into a Kan complex with fillers in
dimensions at least `2`. -/
theorem coherentNat.homotopyClass_precomp_eq_id [SSet.KanComplex (G.obj onlyIndex)]
    (hG : ∀ k : ℕ, 2 ≤ k → ∀ f : (∂Δ[k] : SSet.{u}) ⟶ G.obj onlyIndex,
      ∃ g : Δ[k] ⟶ G.obj onlyIndex, (∂Δ[k]).ι ≫ g = f)
    (γ : F ⟶ F)
    (hγ : ∀ x : (F.obj onlyIndex) _⦋0⦌, SSet.π₀.mk ((γ.app onlyIndex).app _ x) = SSet.π₀.mk x) :
    HomotopyClass.mk (coherentNat.precomp γ G) = HomotopyClass.mk (𝟙 (coherentNat F G)) := by
  let u := coherentNat.universal F G 0 (ComposableArrows.mk₀ onlyIndex)
  obtain ⟨H⟩ := nonempty_homotopy_of_π₀_mk_eq hG
    (A := F.obj onlyIndex ⊗ Δ[0] ⊗ coherentNat F G) ((γ.app onlyIndex) ▷ _ ≫ u) u <| by
    rintro ⟨x, t⟩
    have val : ∀ z : (F.obj onlyIndex) _⦋0⦌,
        SSet.π₀.mk (u.app (op ⦋0⦌) (z, t)) =
          SSet.mapπ₀ (lift (𝟙 (F.obj onlyIndex)) (SSet.const t) ≫ u) (SSet.π₀.mk z) := fun z =>
      congrArg (fun w => SSet.π₀.mk (u.app (op ⦋0⦌) (z, w))) (const_app_vertex t z).symm
    exact (val _).trans ((congrArg _ (hγ x)).trans (val x).symm)
  let h : F.obj onlyIndex ⊗ Δ[0] ⊗ (coherentNat F G ⊗ Δ[1]) ⟶ G.obj onlyIndex :=
    F.obj onlyIndex ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫ H.h
  have key : ∀ (κ : coherentNat F G ⟶ coherentNat F G ⊗ Δ[1])
      (κ' : F.obj onlyIndex ⊗ Δ[0] ⊗ coherentNat F G ⟶
        (F.obj onlyIndex ⊗ Δ[0] ⊗ coherentNat F G) ⊗ Δ[1]),
      F.obj onlyIndex ◁ (Δ[0] ◁ κ) ≫ F.obj onlyIndex ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv = κ' →
      ∀ {φ : CoherentFamily F G (coherentNat F G)} (hφ : φ.IsCoherent),
      κ' ≫ H.h = φ 0 (ComposableArrows.mk₀ onlyIndex) →
      κ ≫ coherentNat.ofFamily _ (CoherentFamily.ofZero_isCoherent h) =
        coherentNat.ofFamily φ hφ := by
    intro κ κ' hκ φ hφ e
    rw [coherentNat.comp_ofFamily]
    congr 1
    refine CoherentFamily.ext_zero ((CoherentFamily.ofZero_isCoherent h).comap κ) hφ ?_
    rw [← e, ← hκ, CoherentFamily.comap, CoherentFamily.ofZero_apply_zero]
    simp only [h, Category.assoc]
    rfl
  have endpoint : ∀ i : Fin 2,
      F.obj onlyIndex ◁ (Δ[0] ◁ lift (𝟙 (coherentNat F G))
          (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i))) ≫
        F.obj onlyIndex ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv =
      lift (𝟙 (F.obj onlyIndex ⊗ Δ[0] ⊗ coherentNat F G))
        (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) := by
    intro i
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · simp
      · apply CartesianMonoidalCategory.hom_ext <;> simp
    · simp [SSet.comp_const]
  refine HomotopyClass.mk_eq_of_homotopy
    { h := coherentNat.ofFamily _ (CoherentFamily.ofZero_isCoherent h)
      h₀ := (key SSet.ι₀ SSet.ι₀ (endpoint 0)
        ((coherentNat.universal_isCoherent F G).precomp γ) H.h₀).trans
          (coherentNat.ofFamily_universal_precomp γ G)
      h₁ := (key SSet.ι₁ SSet.ι₁ (endpoint 1)
        (coherentNat.universal_isCoherent F G) H.h₁).trans (coherentNat.ofFamily_universal F G)
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        simp at hx }

end Zero

end HigherCat
