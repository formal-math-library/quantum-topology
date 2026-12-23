import Canon.Lemmas.SSet.CommaNerveCat
import Canon.Lemmas.SSet.NerveRightKanExtension
import Mathlib.CategoryTheory.Comma.Basic

/-!
# The comma object of two nerves and Mathlib's comma category

For functors `F : A ⥤ T` and `G : B ⥤ T` the comma object of their nerves is the nerve of the
category `Comma F G`, with the same projections: `FurtherNotions.exists_nerve_comma_iso`.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Opposite InfinityCat

namespace FurtherNotions

variable {A B T : Type (max u v)} [Category.{v} A] [Category.{v} B] [Category.{v} T]
  (F : A ⥤ T) (G : B ⥤ T)

/-- The arrows of the comma category are a family of arrows of `T`, and so a map to the comma
object. -/
theorem exists_nerve_comma_hom :
    ∃ d : nerve (Comma F G) ⟶ comma (nerveMap F) (nerveMap G),
      d ≫ comma.toArrow _ _ = curry ((β_ _ _).hom ≫ nerveHomotopy (Comma.natTrans F G)) ∧
      d ≫ comma.toProd _ _ = lift (nerveMap (Comma.fst F G)) (nerveMap (Comma.snd F G)) := by
  refine exists_comma_lift _ _ _ _ _ ?_ ?_
  · have e : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (nerve (Comma F G))) ≫
        (β_ (Δ[1] : SSet.{max u v}) _).hom = ι₀ :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    rw [reassoc_of% e, ι₀_nerveHomotopy]
    rfl
  · have e : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (nerve (Comma F G))) ≫
        (β_ (Δ[1] : SSet.{max u v}) _).hom = ι₁ :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    rw [reassoc_of% e, ι₁_nerveHomotopy]
    rfl

variable {F G}

/-- An object of the comma category is determined by its two components and the edge of its
arrow. -/
theorem comma_obj_ext {c c' : Comma F G} (h₁ : c.left = c'.left) (h₂ : c.right = c'.right)
    (h : ComposableArrows.mk₁ c.hom = ComposableArrows.mk₁ c'.hom) : c = c' := by
  obtain ⟨l, r, f⟩ := c
  obtain ⟨l', r', f'⟩ := c'
  obtain rfl : l = l' := h₁
  obtain rfl : r = r' := h₂
  exact congrArg (Comma.mk l r) (mk₁_injective h)

/-- An edge of the nerve of the comma category is determined by its ends and its two
components. -/
theorem comma_edge_ext {x x' : (nerve (Comma F G)) _⦋1⦌} (h₀ : x.left = x'.left)
    (h₁ : x.right = x'.right)
    (hl : (nerveMap (Comma.fst F G)).app _ x = (nerveMap (Comma.fst F G)).app _ x')
    (hr : (nerveMap (Comma.snd F G)).app _ x = (nerveMap (Comma.snd F G)).app _ x') : x = x' := by
  obtain ⟨c, d, f, rfl⟩ := ComposableArrows.mk₁_surjective x
  obtain ⟨c', d', f', rfl⟩ := ComposableArrows.mk₁_surjective x'
  obtain rfl : c = c' := h₀
  obtain rfl : d = d' := h₁
  rw [nerveMap_app_mk₁, nerveMap_app_mk₁] at hl hr
  exact congrArg ComposableArrows.mk₁ (CommaMorphism.ext (mk₁_injective hl) (mk₁_injective hr))

/-- A map to the nerve of the comma category is determined by its two components and its
arrows. -/
theorem comma_hom_ext {W : SSet.{max u v}} {L L' : W ⟶ nerve (Comma F G)}
    (h₁ : L ≫ nerveMap (Comma.fst F G) = L' ≫ nerveMap (Comma.fst F G))
    (h₂ : L ≫ nerveMap (Comma.snd F G) = L' ≫ nerveMap (Comma.snd F G))
    (h₃ : (L ▷ Δ[1]) ≫ nerveHomotopy (Comma.natTrans F G) =
      (L' ▷ Δ[1]) ≫ nerveHomotopy (Comma.natTrans F G)) : L = L' := by
  have hv (w : W _⦋0⦌) : nerveEquiv (L.app _ w) = nerveEquiv (L'.app _ w) := by
    have hc (M : W ⟶ nerve (Comma F G)) :
        yonedaEquiv (lift (const w) (𝟙 Δ[1]) ≫ (M ▷ Δ[1]) ≫ nerveHomotopy (Comma.natTrans F G)) =
          ComposableArrows.mk₁ (nerveEquiv (M.app _ w)).hom := by
      have e : lift (const w) (𝟙 Δ[1]) ≫ (M ▷ Δ[1]) =
          lift (const (nerveEquiv.symm (nerveEquiv (M.app _ w)))) (𝟙 Δ[1]) := by
        refine Eq.trans ?_ (congrArg (fun z => lift (const z) (𝟙 Δ[1]))
          (Equiv.symm_apply_apply nerveEquiv (M.app _ w)).symm)
        rw [lift_whiskerRight, const_comp]
      exact (congrArg (fun φ => yonedaEquiv (φ ≫ nerveHomotopy (Comma.natTrans F G))) e).trans
        (component_nerveHomotopy (Comma.natTrans F G) (nerveEquiv (M.app _ w)))
    refine comma_obj_ext ?_ ?_ ((hc L).symm.trans ((congrArg _ (congrArg _ h₃)).trans (hc L')))
    · exact congrArg (fun φ : W ⟶ nerve A => nerveEquiv (φ.app _ w)) h₁
    · exact congrArg (fun φ : W ⟶ nerve B => nerveEquiv (φ.app _ w)) h₂
  refine hom_ext_of_app_one fun e => comma_edge_ext ?_ ?_
    (congrArg (fun φ : W ⟶ nerve A => φ.app _ e) h₁)
    (congrArg (fun φ : W ⟶ nerve B => φ.app _ e) h₂)
  · have h (M : W ⟶ nerve (Comma F G)) : nerveEquiv (M.app _ (W.δ 1 e)) = (M.app _ e).left :=
      congrArg nerveEquiv (δ_naturality_apply M _ _)
    exact (h L).symm.trans ((hv _).trans (h L'))
  · have h (M : W ⟶ nerve (Comma F G)) : nerveEquiv (M.app _ (W.δ 0 e)) = (M.app _ e).right :=
      congrArg nerveEquiv (δ_naturality_apply M _ _)
    exact (h L).symm.trans ((hv _).trans (h L'))

/-- The morphism of the image of an edge under the nerve of a functor. -/
theorem homEquiv_map_nerveMap {X : SSet.{max u v}} (P : X ⟶ nerve A) {x y : X _⦋0⦌}
    (e : Edge x y) :
    nerve.homEquiv (e.map (P ≫ nerveMap F)) = F.map (nerve.homEquiv (e.map P)) :=
  mk₁_injective (((mk₁_homEquiv_map (P ≫ nerveMap F) e).trans
    (congrArg ((nerveMap F).app _) (mk₁_homEquiv_map P e).symm)).trans (nerveMap_app_mk₁ F _))

/-- Two maps to nerves with a natural family of arrows between them give a map to the nerve of
the comma category. -/
theorem exists_comma_nerveLift {W : SSet.{max u v}} (P : W ⟶ nerve A) (Q : W ⟶ nerve B)
    (H : W ⊗ Δ[1] ⟶ nerve T) (h₀ : ι₀ ≫ H = P ≫ nerveMap F) (h₁ : ι₁ ≫ H = Q ≫ nerveMap G) :
    ∃ L : W ⟶ nerve (Comma F G), L ≫ nerveMap (Comma.fst F G) = P ∧
      L ≫ nerveMap (Comma.snd F G) = Q ∧
      (L ▷ Δ[1]) ≫ nerveHomotopy (Comma.natTrans F G) = H := by
  let obj (w : W _⦋0⦌) : Comma F G :=
    { left := nerveEquiv (P.app _ w)
      right := nerveEquiv (Q.app _ w)
      hom := nerve.homEquiv (componentEdge H h₀ h₁ w) }
  let map {w w' : W _⦋0⦌} (e : Edge w w') : obj w ⟶ obj w' :=
    { left := nerve.homEquiv (e.map P)
      right := nerve.homEquiv (e.map Q)
      w := by
        have h := homEquiv_map_comp_componentEdge H h₀ h₁ e
        rw [homEquiv_map_nerveMap, homEquiv_map_nerveMap] at h
        exact h }
  have map_id (w : W _⦋0⦌) : map (Edge.id w) = 𝟙 (obj w) :=
    CommaMorphism.ext ((congrArg nerve.homEquiv (Edge.map_id w P)).trans (nerve.homEquiv_id _))
      ((congrArg nerve.homEquiv (Edge.map_id w Q)).trans (nerve.homEquiv_id _))
  have map_comp {x y z : W _⦋0⦌} {e₀₁ : Edge x y} {e₁₂ : Edge y z} {e₀₂ : Edge x z}
      (h : Edge.CompStruct e₀₁ e₁₂ e₀₂) : map e₀₁ ≫ map e₁₂ = map e₀₂ :=
    CommaMorphism.ext (nerve.homEquiv_comp (h.map P)) (nerve.homEquiv_comp (h.map Q))
  let L : W ⟶ nerve (Comma F G) := nerveLift obj map map_id map_comp
  have hL₀ (w : W _⦋0⦌) : L.app _ w = nerveEquiv.symm (obj w) :=
    nerveLift_app_zero obj map map_id map_comp w
  have hL₁ (e : W _⦋1⦌) : L.app _ e = ComposableArrows.mk₁ (map (Edge.mk' e)) :=
    nerveLift_app_edge obj map map_id map_comp (Edge.mk' e)
  have hP : L ≫ nerveMap (Comma.fst F G) = P := hom_ext_of_app_one fun e =>
    ((congrArg ((nerveMap (Comma.fst F G)).app _) (hL₁ e)).trans (nerveMap_app_mk₁ _ _)).trans
      (mk₁_homEquiv_map P (Edge.mk' e))
  have hQ : L ≫ nerveMap (Comma.snd F G) = Q := hom_ext_of_app_one fun e =>
    ((congrArg ((nerveMap (Comma.snd F G)).app _) (hL₁ e)).trans (nerveMap_app_mk₁ _ _)).trans
      (mk₁_homEquiv_map Q (Edge.mk' e))
  refine ⟨L, hP, hQ, cylinder_hom_ext ?_ ?_ fun w => ?_⟩
  · rw [ι₀_comp_assoc, ι₀_nerveHomotopy, h₀, ← hP]
    rfl
  · rw [ι₁_comp_assoc, ι₁_nerveHomotopy, h₁, ← hQ]
    rfl
  · have e : (L ▷ Δ[1]).app _
        ((W.σ 0 w, yonedaEquiv (𝟙 (Δ[1] : SSet.{max u v}))) : (W ⊗ Δ[1]) _⦋1⦌) =
          ((nerve (Comma F G)).σ 0 (nerveEquiv.symm (obj w)), yonedaEquiv (𝟙 Δ[1])) :=
      Prod.ext ((σ_naturality_apply L (n := 0) 0 w).trans (congrArg _ (hL₀ w))) rfl
    exact ((congrArg ((nerveHomotopy (Comma.natTrans F G)).app _) e).trans
      ((component_eq_app_σ _ _).symm.trans (component_nerveHomotopy _ (obj w)))).trans
        ((nerve.mk₁_homEquiv_apply _).trans (ComposableArrows.mk₁_hom _))

variable (F G)

/-- Agreement with Mathlib. The comma object of the nerves of two functors `F : A ⥤ T` and
`G : B ⥤ T` is the nerve of the comma category `Comma F G`. The projections to the two sources
agree, and the arrows of the comma object are those of the comma category. -/
theorem exists_nerve_comma_iso :
    ∃ e : nerve (Comma F G) ≅ comma (nerveMap F) (nerveMap G),
      e.hom ≫ comma.toProd _ _ = lift (nerveMap (Comma.fst F G)) (nerveMap (Comma.snd F G)) ∧
      e.hom ≫ comma.toArrow _ _ =
        curry ((β_ _ _).hom ≫ nerveHomotopy (Comma.natTrans F G)) := by
  obtain ⟨d, hd, hd'⟩ := exists_nerve_comma_hom F G
  let N := comma (nerveMap F) (nerveMap G)
  let a : N ⟶ (ihom Δ[1]).obj (nerve T) := comma.toArrow (nerveMap F) (nerveMap G)
  have hs : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 N) ≫ uncurry a =
        (comma.toProd _ _ ≫ fst _ _) ≫ nerveMap F ∧
      lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 N) ≫ uncurry a =
        (comma.toProd _ _ ≫ snd _ _) ≫ nerveMap G :=
    comma_slices (nerveMap F) (nerveMap G) (𝟙 N)
  have e₀ : (ι₀ : N ⟶ _) ≫ (β_ N Δ[1]).hom = lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 N) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  have e₁ : (ι₁ : N ⟶ _) ≫ (β_ N Δ[1]).hom = lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 N) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  obtain ⟨L, hP, hQ, hH⟩ := exists_comma_nerveLift (F := F) (G := G)
    (comma.toProd (nerveMap F) (nerveMap G) ≫ fst _ _)
    (comma.toProd (nerveMap F) (nerveMap G) ≫ snd _ _) ((β_ N Δ[1]).hom ≫ uncurry a)
    (by rw [reassoc_of% e₀]; exact hs.1) (by rw [reassoc_of% e₁]; exact hs.2)
  refine ⟨⟨d, L, comma_hom_ext ?_ ?_ ?_, pullback.hom_ext ?_ ?_⟩, hd', hd⟩
  · rw [Category.assoc, hP, reassoc_of% hd', lift_fst, Category.id_comp]
  · rw [Category.assoc, hQ, reassoc_of% hd', lift_snd, Category.id_comp]
  · rw [comp_whiskerRight, Category.assoc, hH, id_whiskerRight, Category.id_comp,
      BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left]
    refine (congrArg (fun z => (β_ _ _).hom ≫ uncurry z) hd).trans ?_
    rw [uncurry_curry, SymmetricCategory.symmetry_assoc]
  · refine (Category.assoc _ _ _).trans ((congrArg (L ≫ ·) hd).trans ?_)
    refine (curry_natural_left L _).symm.trans (Eq.trans ?_ (curry_uncurry a))
    rw [BraidedCategory.braiding_naturality_right_assoc, hH, SymmetricCategory.symmetry_assoc]
  · refine (Category.assoc _ _ _).trans ((congrArg (L ≫ ·) hd').trans ?_)
    rw [comp_lift, hP, hQ]
    exact (lift_comp_fst_snd _).trans (Category.id_comp _).symm

end FurtherNotions
