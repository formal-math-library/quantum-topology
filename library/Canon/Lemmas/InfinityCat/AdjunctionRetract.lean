import Canon.Lemmas.InfinityCat.AdjunctionTranspose
import Canon.Lemmas.InfinityCat.CommaCylinder

/-!
# An adjunction identifies the arrows out of `F x` with those out of `x`

For an adjunction `F ⊣ G` of quasicategories and an object `x`, transposition makes the comma
object of the arrows `F x ⟶ d` homotopy equivalent, over the object `d`, to that of the arrows
`x ⟶ G d`.  Both maps are given by transposed cylinders, and the two round trips of transposition
give the homotopies.

## Main results

* `InfinityCat.MapEdge.exists_commaHomotopy`: a relation between classes of cylinders gives a
  homotopy of maps to a comma object over the product.
* `InfinityCat.Adjunction.exists_comma_equivalence`: the equivalence.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace MapEdge

variable {D : SSet.{u}} [SSet.Quasicategory D]

/-- Maps `f`, `f'` to a comma object with the same map to the product and cylinders of the same
class are homotopic over the product. -/
theorem exists_commaHomotopy {E F T : SSet.{u}} {p : E ⟶ D} {q : F ⟶ D}
    (f f' : T ⟶ comma p q) (he : f ≫ comma.toProd p q = f' ≫ comma.toProd p q)
    {s t : T ⟶ D} {hs : ι₀ ≫ commaCylinder f = s} {ht : ι₁ ≫ commaCylinder f = t}
    {hs' : ι₀ ≫ commaCylinder f' = s} {ht' : ι₁ ≫ commaCylinder f' = t}
    (hcls : cls (commaCylinder f) hs ht = cls (commaCylinder f') hs' ht') :
    ∃ H : T ⊗ Δ[1] ⟶ comma p q, ι₀ ≫ H = f ∧ ι₁ ≫ H = f' ∧
      H ≫ comma.toProd p q = fst _ _ ≫ f ≫ comma.toProd p q := by
  obtain ⟨G, hG₀, hG₁, hG₂, hG₃⟩ := exists_square_of_cls_eq hcls
  have hs_eq : s = f ≫ comma.toProd p q ≫ fst E F ≫ p := hs.symm.trans (ι₀_commaCylinder f)
  have ht_eq : t = f ≫ comma.toProd p q ≫ snd E F ≫ q := ht.symm.trans (ι₁_commaCylinder f)
  obtain ⟨H, hHc, hHe⟩ := exists_commaCylinder_eq (p := p) (q := q)
    (fst T Δ[1] ≫ f ≫ comma.toProd p q) G (by rw [hG₀, hs_eq]; simp only [Category.assoc])
    (by rw [hG₁, ht_eq]; simp only [Category.assoc])
  exact ⟨H, comma_hom_ext (by rw [commaCylinder_comp, hHc, hG₂])
      (by rw [Category.assoc, hHe, ι₀_fst_assoc]),
    comma_hom_ext (by rw [commaCylinder_comp, hHc, hG₃])
      (by rw [Category.assoc, hHe, ι₁_fst_assoc, he]), hHe⟩

end MapEdge

namespace Adjunction

open MapEdge

variable {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}

attribute [local instance] quasicategory_obj

/-- The arrows out of `F x` and the arrows from `x` to the values of `G` are homotopy equivalent
over their targets. -/
theorem exists_comma_equivalence (adj : InfinityCat.Adjunction F G) (x : C.obj _⦋0⦌) :
    ∃ (Φ : comma (SSet.const (X := Δ[0]) (F.hom.app _ x)) (𝟙 D.obj) ⟶
        comma (SSet.const (X := Δ[0]) x) G.hom)
      (Ψ : comma (SSet.const (X := Δ[0]) x) G.hom ⟶
        comma (SSet.const (X := Δ[0]) (F.hom.app _ x)) (𝟙 D.obj))
      (H : comma (SSet.const (X := Δ[0]) (F.hom.app _ x)) (𝟙 D.obj) ⊗ Δ[1] ⟶
        comma (SSet.const (X := Δ[0]) (F.hom.app _ x)) (𝟙 D.obj))
      (H' : comma (SSet.const (X := Δ[0]) x) G.hom ⊗ Δ[1] ⟶
        comma (SSet.const (X := Δ[0]) x) G.hom),
      Φ ≫ comma.toProd _ _ = comma.toProd _ _ ∧ Ψ ≫ comma.toProd _ _ = comma.toProd _ _ ∧
        (ι₀ ≫ H = Φ ≫ Ψ ∧ ι₁ ≫ H = 𝟙 _ ∧
          H ≫ comma.toProd _ _ = fst _ _ ≫ comma.toProd _ _) ∧
        ι₀ ≫ H' = Ψ ≫ Φ ∧ ι₁ ≫ H' = 𝟙 _ ∧
          H' ≫ comma.toProd _ _ = fst _ _ ≫ comma.toProd _ _ := by
  let y := F.hom.app _ x
  let A := comma (SSet.const (X := Δ[0]) y) (𝟙 D.obj)
  let M := comma (SSet.const (X := Δ[0]) x) G.hom
  let πA : A ⟶ D.obj := comma.toProd _ _ ≫ snd _ _
  let πM : M ⟶ D.obj := comma.toProd _ _ ≫ snd _ _
  let τA : A ⊗ Δ[1] ⟶ D.obj := commaCylinder (𝟙 A)
  let τM : M ⊗ Δ[1] ⟶ C.obj := commaCylinder (𝟙 M)
  have τA₀ : ι₀ ≫ τA = (SSet.const x : A ⟶ C.obj) ≫ F.hom := by
    simp [τA, ι₀_commaCylinder, A, y]
  have τA₁ : ι₁ ≫ τA = πA := by simp [τA, πA, ι₁_commaCylinder, A]
  have τM₀ : ι₀ ≫ τM = SSet.const x := by simp [τM, ι₀_commaCylinder, M]
  have τM₁ : ι₁ ≫ τM = πM ≫ G.hom := by simp [τM, πM, ι₁_commaCylinder, M]
  obtain ⟨h, h₀, h₁, hh⟩ := exists_cls_eq
    (cls (((SSet.const x : A ⟶ C.obj) ▷ Δ[1]) ≫ adj.unit) (adj.ι₀_whisker_unit _)
        (adj.ι₁_whisker_unit _) ≫
      cls (τA ≫ G.hom) (by rw [← Category.assoc, τA₀]) (by rw [← Category.assoc, τA₁]))
  obtain ⟨k, k₀, k₁, hk⟩ := exists_cls_eq
    (cls (τM ≫ F.hom) (by rw [← Category.assoc, τM₀] :
        ι₀ ≫ τM ≫ F.hom = (SSet.const x : M ⟶ C.obj) ≫ F.hom)
      (by rw [← Category.assoc, τM₁] : ι₁ ≫ τM ≫ F.hom = (πM ≫ G.hom) ≫ F.hom) ≫
      cls ((πM ▷ Δ[1]) ≫ adj.counit) (adj.ι₀_whisker_counit _) (adj.ι₁_whisker_counit _))
  obtain ⟨Φ, hΦc, hΦ⟩ := exists_commaCylinder_eq (p := SSet.const (X := Δ[0]) x) (q := G.hom)
    (comma.toProd (SSet.const (X := Δ[0]) y) (𝟙 D.obj)) h
    (by rw [h₀]; simp only [comp_const]) (by rw [h₁]; simp only [πA, Category.assoc])
  obtain ⟨Ψ, hΨc, hΨ⟩ := exists_commaCylinder_eq (p := SSet.const (X := Δ[0]) y)
    (q := 𝟙 D.obj) (comma.toProd (SSet.const (X := Δ[0]) x) G.hom) k
    (by rw [k₀]; simp only [comp_const, const_comp, y])
    (by rw [k₁]; simp only [πM, Category.comp_id])
  have hΦπ : Φ ≫ πM = πA := by simp only [πA, πM, reassoc_of% hΦ]
  have hΨπ : Ψ ≫ πA = πM := by simp only [πA, πM, reassoc_of% hΨ]
  have ec : commaCylinder (Φ ≫ Ψ) = (Φ ▷ Δ[1]) ≫ k := by rw [commaCylinder_comp, hΨc]
  have ec' : commaCylinder (Ψ ≫ Φ) = (Ψ ▷ Δ[1]) ≫ h := by rw [commaCylinder_comp, hΦc]
  have hΦτ : (Φ ▷ Δ[1]) ≫ τM = h := by rw [← commaCylinder_comp, Category.comp_id, hΦc]
  have hΨτ : (Ψ ▷ Δ[1]) ≫ τA = k := by rw [← commaCylinder_comp, Category.comp_id, hΨc]
  have hcls : cls (commaCylinder (Φ ≫ Ψ))
        (by rw [ec, ι₀_comp_assoc, k₀, ← Category.assoc, comp_const] :
          _ = (SSet.const x : A ⟶ C.obj) ≫ F.hom)
        (by rw [ec, ι₁_comp_assoc, k₁, hΦπ] : _ = πA) =
      cls (commaCylinder (𝟙 A)) τA₀ τA₁ := by
    refine Eq.trans ?_ (adj.cls_transpose_symm τA₀ τA₁ h₀ h₁ hh.symm)
    obtain ⟨σ, s₂, s₀, s₁⟩ := (cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 (cls_comp_precomp Φ hk.symm)
    exact ((cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨σ, s₂.trans (by rw [← Category.assoc, hΦτ]),
      s₀.trans (by rw [← comp_whiskerRight_assoc, hΦπ]), s₁.trans ec.symm⟩).symm
  have hcls' : cls (commaCylinder (Ψ ≫ Φ))
        (by rw [ec', ι₀_comp_assoc, h₀, comp_const] : _ = SSet.const x)
        (by rw [ec', ι₁_comp_assoc, h₁, ← Category.assoc, hΨπ] : _ = πM ≫ G.hom) =
      cls (commaCylinder (𝟙 M)) τM₀ τM₁ := by
    refine Eq.trans ?_ (adj.cls_transpose k₀ k₁ τM₀ τM₁ hk.symm)
    obtain ⟨σ, s₂, s₀, s₁⟩ := (cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 (cls_comp_precomp Ψ hh.symm)
    exact ((cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨σ,
      s₂.trans (by rw [← comp_whiskerRight_assoc, comp_const]),
      s₀.trans (by rw [← Category.assoc, hΨτ]), s₁.trans ec'.symm⟩).symm
  obtain ⟨H, H₀, H₁, Hπ⟩ := MapEdge.exists_commaHomotopy (Φ ≫ Ψ) (𝟙 A)
    (by rw [Category.assoc, hΨ, hΦ, Category.id_comp]) hcls
  obtain ⟨H', H₀', H₁', Hπ'⟩ := MapEdge.exists_commaHomotopy (Ψ ≫ Φ) (𝟙 M)
    (by rw [Category.assoc, hΦ, hΨ, Category.id_comp]) hcls'
  exact ⟨Φ, Ψ, H, H', hΦ, hΨ, ⟨H₀, H₁, by rw [Hπ, Category.assoc, hΨ, hΦ]⟩, H₀', H₁',
    by rw [Hπ', Category.assoc, hΦ, hΨ]⟩

end Adjunction

end InfinityCat
