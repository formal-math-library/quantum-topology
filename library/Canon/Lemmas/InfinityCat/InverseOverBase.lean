import Canon.InfinityCat.OperadFibration
import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase
import Canon.Lemmas.InfinityCat.FibrewiseEquivalence
import Canon.Lemmas.InfinityCat.InitialExtension
import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# Equivalences over a base of an isofibration

An equivalence `F : M ⟶ N` over a quasicategory `A`, from an isofibration to an inner fibration,
has an inverse over `A` up to invertible transformations over `A` (Lurie, *Higher topos theory*,
3.3.1.5; Kerodon, Tag 01LB).  An adjoint inverse is moved over `A` along an invertible
transformation lifted through the isofibration, and the two transformations are composites over
prisms of `A` whose long sides are constant.

## Main results

* `InfinityCat.IsIsofibration.exists_lift_transformation`: lifting invertible transformations.
* `InfinityCat.IsEquivalence.exists_inverse_over_isofibration`: the inverse over the base.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open MapEdge (component cls cls_comp_cls_iff cls_fst exists_cls_comp_eq_id)

variable {K M N A : SSet.{u}} {r : M ⟶ A} {s : N ⟶ A}

/-- An invertible transformation of the base of an isofibration lifts from a lift of its start,
to an invertible transformation. -/
theorem IsIsofibration.exists_lift_transformation (hr : IsIsofibration r) (a : K ⟶ M)
    (v : K ⊗ Δ[1] ⟶ A) (hav : a ≫ r = ι₀ ≫ v) (hv : IsInvertibleTransformation v) :
    ∃ H : K ⊗ Δ[1] ⟶ M, ι₀ ≫ H = a ∧ H ≫ r = v ∧ IsInvertibleTransformation H := by
  obtain ⟨hM, hA, hri, hlift⟩ := hr
  let g : ((⊥ : K.Subcomplex) : SSet.{u}) ⊗ Δ[1] ⟶ M :=
    { app := fun d => TypeCat.ofHom fun x => x.1.2.elim
      naturality := fun d d' f => by
        ext x
        exact x.1.2.elim }
  obtain ⟨H, -, hH₀, hHr, hHc⟩ := exists_coCartesian_homotopy_extension (p := r) ⊥ g a v
    (by ext d x; exact x.2.elim) (by ext d x; exact x.1.2.elim) hav (fun k => k.2.elim)
    fun b _ => by
      obtain ⟨I⟩ := (isInvertibleEdge_iff_edge _).1 (hv b)
      have hb : (SSet.Edge.mk' (yonedaEquiv (lift (SSet.const b) (𝟙 Δ[1]) ≫ v))).edge =
          (component v hav.symm rfl b).edge := rfl
      obtain ⟨x', e, ⟨J⟩, he⟩ := hlift (a.app _ b) _ (component v hav.symm rfl b)
        ⟨I.ofEq hb⟩
      exact ⟨e.edge, e.src_eq, he,
        isCoCartesianEdge_of_isInvertibleEdge hri e ⟨J.ofEq rfl⟩⟩
  refine ⟨H, hH₀, hHr, fun k => (isInvertibleEdge_iff_edge _).2
    ((hHc k).isInvertibleEdge_of_base hri (Edge.mk' _) ?_)⟩
  have e : r.app _ (Edge.mk' (yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H))).edge =
      yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ v) := by
    rw [Edge.mk'_edge, ← SSet.yonedaEquiv_comp, Category.assoc, hHr]
  rw [e]
  exact (isInvertibleEdge_iff_edge _).1 (hv k)

/-- Two composable invertible transformations over the sides of a prism of the base with constant
long side have an invertible composite over the constant transformation. -/
theorem exists_transformation_over_of_prism [InnerFibration r] [Quasicategory M] {t : K ⟶ A}
    (a b : K ⊗ Δ[1] ⟶ M) (hab : ι₁ ≫ a = ι₀ ≫ b) (π : K ⊗ Δ[2] ⟶ A)
    (h₂ : K ◁ stdSimplex.δ 2 ≫ π = a ≫ r) (h₀ : K ◁ stdSimplex.δ 0 ≫ π = b ≫ r)
    (h₁ : K ◁ stdSimplex.δ 1 ≫ π = fst _ _ ≫ t)
    (ha : IsInvertibleTransformation a) (hb : IsInvertibleTransformation b) :
    ∃ c : K ⊗ Δ[1] ⟶ M, ι₀ ≫ c = ι₀ ≫ a ∧ ι₁ ≫ c = ι₁ ≫ b ∧ c ≫ r = fst _ _ ≫ t ∧
      IsInvertibleTransformation c := by
  obtain ⟨ρ, hρ₂, hρ₀, hρ⟩ := exists_prism_over a b hab π h₂ h₀
  have c₀ : ι₀ ≫ (K ◁ stdSimplex.δ (1 : Fin 3)) ≫ ρ = ι₀ ≫ a := by
    rw [← hρ₂, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ ρ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    ext ⟨⟨m⟩⟩ p i
    rfl
  have c₁ : ι₁ ≫ (K ◁ stdSimplex.δ (1 : Fin 3)) ≫ ρ = ι₁ ≫ b := by
    rw [← hρ₀, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ ρ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    ext ⟨⟨m⟩⟩ p i
    rfl
  refine ⟨(K ◁ stdSimplex.δ 1) ≫ ρ, c₀, c₁, by rw [Category.assoc, hρ, h₁],
    (MapEdge.isInvertibleTransformation_iff _ c₀ c₁).2 fun k => ?_⟩
  obtain ⟨σ⟩ := MapEdge.nonempty_compStruct_component (a₀ := (rfl : ι₀ ≫ a = _)) (a₁ := hab)
    (b₀ := rfl) (b₁ := (rfl : ι₁ ≫ b = _)) (c₀ := c₀) (c₁ := c₁) hρ₂ hρ₀ rfl k
  rw [← Truncated.HomotopyCategory.homMk_comp_homMk σ.toTruncated]
  have := (MapEdge.isInvertibleTransformation_iff a rfl hab).1 ha k
  have := (MapEdge.isInvertibleTransformation_iff b rfl rfl).1 hb k
  infer_instance

/-- A transformation with invertible components restricts to one along a map. -/
theorem IsInvertibleTransformation.restrict {L X : SSet.{u}} {h : K ⊗ Δ[1] ⟶ X}
    (hh : IsInvertibleTransformation h) (F : L ⟶ K) :
    IsInvertibleTransformation ((F ▷ Δ[1]) ≫ h) := fun l =>
  isInvertibleEdge_of_edge_eq (f := Edge.mk' _)
    (congrArg yonedaEquiv (by rw [lift_whiskerRight_assoc, const_comp])) (hh (F.app _ l))

/-- The image of a transformation with invertible components has invertible components. -/
theorem IsInvertibleTransformation.image {L X : SSet.{u}} [Quasicategory L] [Quasicategory X]
    {h : K ⊗ Δ[1] ⟶ L} (hh : IsInvertibleTransformation h) (F : L ⟶ X) :
    IsInvertibleTransformation (h ≫ F) := fun k =>
  (isInvertibleEdge_iff_edge _).2 (by
    rw [Edge.mk'_edge, ← Category.assoc, SSet.yonedaEquiv_comp]
    exact LocalizationExistence.isInvertibleEdge_app F
      ((isInvertibleEdge_iff_edge _).1 (hh k)))

/-- **An equivalence over the base, out of an isofibration, has an inverse over the base.** -/
theorem IsEquivalence.exists_inverse_over_isofibration {F : M ⟶ N} (hF : IsEquivalence F)
    (hr : IsIsofibration r) [InnerFibration s] (hFs : F ≫ s = r) :
    ∃ (G : N ⟶ M) (H : M ⊗ Δ[1] ⟶ M) (K : N ⊗ Δ[1] ⟶ N), G ≫ r = s ∧
      (ι₀ ≫ H = F ≫ G ∧ ι₁ ≫ H = 𝟙 M ∧ H ≫ r = fst M Δ[1] ≫ r ∧
        IsInvertibleTransformation H) ∧
      (ι₀ ≫ K = G ≫ F ∧ ι₁ ≫ K = 𝟙 N ∧ K ≫ s = fst N Δ[1] ≫ s ∧
        IsInvertibleTransformation K) := by
  obtain ⟨hM, hN, -⟩ := id hF
  obtain ⟨-, hA, hri, -⟩ := id hr
  obtain ⟨G₀, η, ε, η₀, η₁, ε₀, ε₁, hη, hε, σ, hσ₂, hσ₀, hσ₁⟩ := hF.exists_adjointInverse
  -- the inverse moved over the base
  obtain ⟨v, v₀, hvr, hv⟩ := hr.exists_lift_transformation G₀ (ε ≫ s)
    (by rw [← Category.assoc, ε₀, Category.assoc, hFs]) (hε.image s)
  let G := ι₁ ≫ v
  have hG : G ≫ r = s := by
    rw [Category.assoc, hvr, ← Category.assoc, ε₁, Category.id_comp]
  obtain ⟨v', v'₀, v'₁, hv'v, hv'⟩ := exists_cls_comp_eq_id v v₀ (rfl : ι₁ ≫ v = G) hv
  obtain ⟨τ, hτ₂, hτ₀, hτ₁⟩ := (cls_comp_cls_iff v' v (fst N Δ[1] ≫ G) v'₀ v'₁ v₀ rfl
    (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)).1 (by rw [hv'v, cls_fst])
  obtain ⟨η', η'₀, η'₁, hη'η, hη'⟩ := exists_cls_comp_eq_id η η₀ η₁ hη
  obtain ⟨θ, hθ₂, hθ₀, hθ₁⟩ := (cls_comp_cls_iff η' η (fst M Δ[1] ≫ F ≫ G₀) η'₀ η'₁ η₀ η₁
    (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)).1 (by rw [hη'η, cls_fst])
  -- the classes in the maps to the base
  have x₀ : ι₀ ≫ η ≫ r = r := by rw [← Category.assoc, η₀, Category.id_comp]
  have x₁ : ι₁ ≫ η ≫ r = F ≫ G₀ ≫ r := by rw [← Category.assoc, η₁, Category.assoc]
  have x'₀ : ι₀ ≫ η' ≫ r = F ≫ G₀ ≫ r := by rw [← Category.assoc, η'₀, Category.assoc]
  have x'₁ : ι₁ ≫ η' ≫ r = r := by rw [← Category.assoc, η'₁, Category.id_comp]
  have y₀ : ι₀ ≫ (F ▷ Δ[1]) ≫ ε ≫ s = F ≫ G₀ ≫ r := by
    rw [← hvr, ι₀_comp_assoc, ← Category.assoc ι₀, v₀]
  have y₁ : ι₁ ≫ (F ▷ Δ[1]) ≫ ε ≫ s = r := by
    rw [ι₁_comp_assoc, ← Category.assoc ι₁, ε₁, Category.id_comp, hFs]
  have y'₀ : ι₀ ≫ (F ▷ Δ[1]) ≫ v' ≫ r = r := by
    rw [ι₀_comp_assoc, ← Category.assoc ι₀, v'₀, hG, hFs]
  have y'₁ : ι₁ ≫ (F ▷ Δ[1]) ≫ v' ≫ r = F ≫ G₀ ≫ r := by
    rw [ι₁_comp_assoc, ← Category.assoc ι₁, v'₁]
  have hxy : cls (η ≫ r) x₀ x₁ ≫ cls ((F ▷ Δ[1]) ≫ ε ≫ s) y₀ y₁ = 𝟙 _ := by
    rw [← cls_fst r (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)]
    refine (cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨σ ≫ s, ?_, ?_, ?_⟩
    · rw [← Category.assoc, hσ₂, Category.assoc, hFs]
    · rw [← Category.assoc, hσ₀, Category.assoc]
    · rw [← Category.assoc, hσ₁, Category.assoc, hFs]
  have hy'y : cls ((F ▷ Δ[1]) ≫ v' ≫ r) y'₀ y'₁ ≫ cls ((F ▷ Δ[1]) ≫ ε ≫ s) y₀ y₁ = 𝟙 _ := by
    rw [← cls_fst r (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)]
    refine (cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨(F ▷ Δ[2]) ≫ τ ≫ r, ?_, ?_, ?_⟩
    · rw [whisker_exchange_assoc, ← Category.assoc (_ ◁ _) τ, hτ₂]
    · rw [whisker_exchange_assoc, ← Category.assoc (_ ◁ _) τ, hτ₀, hvr]
    · rw [whisker_exchange_assoc, ← Category.assoc (_ ◁ _) τ, hτ₁, Category.assoc, hG,
        whiskerRight_fst_assoc, hFs]
  have hx'x : cls (η' ≫ r) x'₀ x'₁ ≫ cls (η ≫ r) x₀ x₁ = 𝟙 _ := by
    rw [← cls_fst (F ≫ G₀ ≫ r) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)]
    refine (cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨θ ≫ r, ?_, ?_, ?_⟩
    · rw [← Category.assoc, hθ₂]
    · rw [← Category.assoc, hθ₀]
    · rw [← Category.assoc, hθ₁]
      simp only [Category.assoc]
  have hy'x' : cls ((F ▷ Δ[1]) ≫ v' ≫ r) y'₀ y'₁ ≫ cls (η' ≫ r) x'₀ x'₁ = 𝟙 _ := by
    calc _ = cls ((F ▷ Δ[1]) ≫ v' ≫ r) y'₀ y'₁ ≫ cls (η' ≫ r) x'₀ x'₁ ≫
          (cls (η ≫ r) x₀ x₁ ≫ cls ((F ▷ Δ[1]) ≫ ε ≫ s) y₀ y₁) := by
            rw [hxy, Category.comp_id]
      _ = 𝟙 _ := by rw [reassoc_of% hx'x, hy'y]
  obtain ⟨π, hπ₂, hπ₀, hπ₁⟩ := (cls_comp_cls_iff _ _ (fst M Δ[1] ≫ r) _ _ _ _
    (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)).1 (hy'x'.trans (cls_fst r _ _).symm)
  obtain ⟨H, H₀, H₁, hH, hHi⟩ := exists_transformation_over_of_prism (r := r)
    ((F ▷ Δ[1]) ≫ v') η' (by rw [ι₁_comp_assoc, v'₁, η'₀]) π
    (by rw [hπ₂, Category.assoc]) hπ₀ hπ₁ (hv'.restrict F) hη'
  obtain ⟨L, L₀, L₁, hL, hLi⟩ := exists_transformation_over_of_prism (r := s) (v' ≫ F) ε
    (by rw [← Category.assoc, v'₁, ε₀]) (τ ≫ r)
    (by rw [← Category.assoc, hτ₂, Category.assoc, hFs])
    (by rw [← Category.assoc, hτ₀, hvr])
    (by rw [← Category.assoc, hτ₁, Category.assoc, hG]) (hv'.image F) hε
  exact ⟨G, H, L, hG,
    ⟨H₀.trans (by rw [ι₀_comp_assoc, v'₀]), H₁.trans η'₁, hH, hHi⟩,
    ⟨L₀.trans (by rw [← Category.assoc, v'₀]), L₁.trans ε₁, hL, hLi⟩⟩

end InfinityCat
