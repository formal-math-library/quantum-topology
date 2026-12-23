import Canon.HigherCat.HoCat
import Canon.HigherCat.NFold
import Canon.Lemmas.HigherCat.ArrowsOverPoint
import Canon.Lemmas.HigherCat.HoArrow
import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.HigherCat.PathArrow
import Canon.Lemmas.HigherFusion.GappedBoundary.Chains.PairEquivalence

/-!
# Arrows in one component of all arrows

In a complete fold Segal space two arrows, with any ends, that lie in one component of the space
of all arrows differ in the homotopy category by isomorphisms of their ends.

* `HigherFusion.ArrowConjugate.exists_iso_of_π₀_eq`: the statement.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat NUpleSimplicialSpace HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace HigherFusion.ArrowConjugate

/-- A fibration lifts an edge that starts at the image of a vertex to an edge from that vertex. -/
theorem exists_lifted_edge {E B : SSet.{u}} (ρ : E ⟶ B) [Fibration ρ] (x : E _⦋0⦌) {y : B _⦋0⦌}
    (e : SSet.Edge (ρ.app _ x) y) :
    ∃ x' : E _⦋0⦌, ρ.app _ x' = y ∧ SSet.π₀.mk x = SSet.π₀.mk x' := by
  have : HasLiftingProperty (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).ι ρ :=
    SSet.anodyneExtensions.horn_ι (n := 1) 0 ρ ((HomotopicalAlgebra.fibration_iff ρ).1 inferInstance)
  have sq : CommSq ((Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫ SSet.const x)
      (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).ι ρ (SSet.yonedaEquiv.symm e.edge) := ⟨by
    apply SSet.horn.hom_ext
    intro j hj
    obtain rfl : j = 1 := by
      fin_cases j
      · exact absurd rfl hj
      · rfl
    rw [← SSet.horn.yonedaEquiv_ι, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp,
      Category.assoc, SSet.horn.ι_ι_assoc, SSet.horn.ι_ι_assoc,
      SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply, e.src_eq,
      SSet.const_comp, SSet.comp_const, SSet.yonedaEquiv_const]⟩
  let l := SSet.yonedaEquiv sq.lift
  have hl : ρ.app _ l = e.edge := by
    rw [← SSet.yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]
  have h₁ : E.δ 1 l = x := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.horn.ι_ι (0 : Fin 2) 1 (by decide),
      Category.assoc, sq.fac_left, SSet.horn.ι_ι_assoc, SSet.comp_const, SSet.yonedaEquiv_const]
  exact ⟨E.δ 0 l, (SSet.δ_naturality_apply _ 0 l).trans ((congrArg _ hl).trans e.tgt_eq),
    SSet.π₀.sound (SSet.Edge.mk l h₁ rfl)⟩

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}

/-- The arrow of a point of the space of arrows in the first direction. -/
def pointArrow {x y : X.Obj}
    (φ : Δ[0] ⟶ mapSpace X.zeroSlice (X.objZero x) (X.objZero y)) : (X.homSpace x y).Obj :=
  SSet.yonedaEquiv φ

/-- A morphism has an arrow over every edge of its component, with some paths at the ends. -/
theorem exists_pathPoint (hX : IsCompleteNFoldSegal X) {x y : X.Obj} (a : (X.homSpace x y).Obj)
    {e : (X.zeroSlice _⦋1⦌) _⦋0⦌}
    (he : SSet.π₀.mk (X := X.zeroSlice _⦋1⦌)
      (objMap (TensorCat.TCPresentation.homSpaceArrow X x y) a) = SSet.π₀.mk e) :
    ∃ (p q : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
      (hp₀ : intervalVertex 0 ≫ p = SSet.const (edgeSource X.zeroSlice e))
      (hp₁ : intervalVertex 1 ≫ p = SSet.const (X.objZero x))
      (hq₀ : intervalVertex 0 ≫ q = SSet.const (edgeTarget X.zeroSlice e))
      (hq₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero y)),
      hoCat.homMk (x := x) (y := y) (pointArrow
        (mapSpace.pathPoint X.zeroSlice e p q hp₀ hp₁ hq₀ hq₁)) = hoCat.homMk a := by
  have hS := (PairEquivalence.isCompleteSegalSpace_zeroSlice hX).1
  have := hS.1 0
  have := hS.1 1
  have := kanComplex_stdSimplex_zero.{u}
  have := kanComplex_tensor (X.zeroSlice _⦋0⦌) (X.zeroSlice _⦋0⦌)
  let π : mapSpace X.zeroSlice (X.objZero x) (X.objZero y) ⟶ X.zeroSlice _⦋1⦌ := hoPullback.fst _ _
  have : Fibration π := fibration_hoPullback_fst _ _
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq (X.zeroSlice _⦋1⦌) he
  obtain ⟨b, hb, hab⟩ := exists_lifted_edge π
    (a : (mapSpace X.zeroSlice (X.objZero x) (X.objZero y)) _⦋0⦌) γ
  obtain ⟨e', p, q, hp₀, hp₁, hq₀, hq₁, hφ⟩ :=
    mapSpace.exists_eq_pathPoint X.zeroSlice (SSet.yonedaEquiv.symm b)
  obtain rfl : e' = e := by
    rw [← hb, ← SSet.yonedaEquiv.apply_symm_apply b, hφ, ← SSet.yonedaEquiv_comp]
    exact ((congrArg SSet.yonedaEquiv (hoPullback.mk_fst ..)).trans
      (SSet.yonedaEquiv_const e')).symm
  refine ⟨p, q, hp₀, hp₁, hq₀, hq₁, (congrArg (hoCat.homMk (x := x) (y := y))
    ((congrArg SSet.yonedaEquiv hφ).symm.trans (SSet.yonedaEquiv.apply_symm_apply b))).trans ?_⟩
  exact hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq hab.symm)

/-- The three sides of a triangle with paths at its vertices compose. -/
theorem homMk_comp_pathPoint {x y z : X.Obj} (t : (X.zeroSlice _⦋2⦌) _⦋0⦌)
    (p q r : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
    (v₀ : intervalVertex 0 ≫ p = SSet.const (triangleVertex X.zeroSlice t 0))
    (hp₁ : intervalVertex 1 ≫ p = SSet.const (X.objZero x))
    (v₁ : intervalVertex 0 ≫ q = SSet.const (triangleVertex X.zeroSlice t 1))
    (hq₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero y))
    (v₂ : intervalVertex 0 ≫ r = SSet.const (triangleVertex X.zeroSlice t 2))
    (hr₁ : intervalVertex 1 ≫ r = SSet.const (X.objZero z))
    {e₂ e₀ e₁ : (X.zeroSlice _⦋1⦌) _⦋0⦌} (h₂ : (X.zeroSlice.δ 2).app (op ⦋0⦌) t = e₂)
    (h₀ : (X.zeroSlice.δ 0).app (op ⦋0⦌) t = e₀) (h₁ : (X.zeroSlice.δ 1).app (op ⦋0⦌) t = e₁) :
    ∀ hp hq hq' hr hp' hr',
      hoCat.homMk (x := x) (y := y)
          (pointArrow (mapSpace.pathPoint X.zeroSlice e₂ p q hp hp₁ hq hq₁)) ≫
        hoCat.homMk (x := y) (y := z)
          (pointArrow (mapSpace.pathPoint X.zeroSlice e₀ q r hq' hq₁ hr hr₁)) =
        hoCat.homMk (x := x) (y := z)
          (pointArrow (mapSpace.pathPoint X.zeroSlice e₁ p r hp' hp₁ hr' hr₁)) := by
  subst h₂ h₀ h₁
  intro hp hq hq' hr hp' hr'
  simp only [pointArrow, ← compSpace.pathPoint_first X.zeroSlice t p q r v₀ hp₁ v₁ hq₁ v₂ hr₁,
    ← compSpace.pathPoint_second X.zeroSlice t p q r v₀ hp₁ v₁ hq₁ v₂ hr₁,
    ← compSpace.pathPoint_composite X.zeroSlice t p q r v₀ hp₁ v₁ hq₁ v₂ hr₁]
  exact hoCat.homMk_comp (x := x) (y := y) (z := z) (SSet.yonedaEquiv
    (compSpace.pathPoint X.zeroSlice t p q r v₀ hp₁ v₁ hq₁ v₂ hr₁) : _)

/-- Arrows over degenerate edges are isomorphisms. -/
theorem isIso_homMk_σ {x y : X.Obj} (v : (X.zeroSlice _⦋0⦌) _⦋0⦌)
    (p q : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
    (hp : intervalVertex 0 ≫ p = SSet.const v)
    (hp₁ : intervalVertex 1 ≫ p = SSet.const (X.objZero x))
    (hq : intervalVertex 0 ≫ q = SSet.const v)
    (hq₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero y)) :
    IsIso (hoCat.homMk (x := x) (y := y) (pointArrow (mapSpace.pathPoint X.zeroSlice
      ((X.zeroSlice.σ 0).app (op ⦋0⦌) v) p q
      (hp.trans (congrArg SSet.const (mapSpace.edgeSource_σ _ v).symm)) hp₁
      (hq.trans (congrArg SSet.const (mapSpace.edgeTarget_σ _ v).symm)) hq₁))) := by
  let t := (X.zeroSlice.σ 0).app (op ⦋0⦌) ((X.zeroSlice.σ 0).app (op ⦋0⦌) v)
  have hv : ∀ i : Fin 3, triangleVertex X.zeroSlice t i = v := fun i => by
    simp only [t, triangleVertex, SimplicialObject.σ, ← NatTrans.comp_app_apply,
      ← Functor.map_comp, ← op_comp]
    rw [show SimplexCategory.const ⦋0⦌ ⦋2⦌ i ≫ SimplexCategory.σ 0 ≫ SimplexCategory.σ 0 = 𝟙 _
      from Subsingleton.elim _ _, op_id, X.zeroSlice.map_id]
    rfl
  have key : ∀ {z : X.Obj} (γ : Δ[1] ⟶ X.zeroSlice _⦋0⦌) (h : intervalVertex 0 ≫ γ = SSet.const v)
      (h₁ : intervalVertex 1 ≫ γ = SSet.const (X.objZero z)),
      hoCat.homMk (x := z) (y := z) (pointArrow (mapSpace.pathPoint X.zeroSlice
        ((X.zeroSlice.σ 0).app (op ⦋0⦌) v) γ γ
        (h.trans (congrArg SSet.const (mapSpace.edgeSource_σ _ v).symm)) h₁
        (h.trans (congrArg SSet.const (mapSpace.edgeTarget_σ _ v).symm)) h₁)) =
        𝟙 (hoCat.mk z) := fun {z} γ h h₁ => by
    refine (hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq ?_)).trans (hoCat.homMk_idHom z)
    refine (SSet.π₀.sound (edgeOfEndpoints (mapSpace.pathEdge X.zeroSlice γ h₁)
      (mapSpace.vertex_zero_comp_pathEdge X.zeroSlice γ h h₁)
      (mapSpace.vertex_one_comp_pathEdge X.zeroSlice γ h₁))).trans ?_
    exact congrArg SSet.π₀.mk (X.idHom_eq_idPoint z).symm
  have v' : ∀ {γ : Δ[1] ⟶ X.zeroSlice _⦋0⦌}, intervalVertex 0 ≫ γ = SSet.const v →
      ∀ i, intervalVertex 0 ≫ γ = SSet.const (triangleVertex X.zeroSlice t i) :=
    fun h i => h.trans (congrArg SSet.const (hv i).symm)
  exact ⟨hoCat.homMk (x := y) (y := x) (pointArrow
      (mapSpace.pathPoint X.zeroSlice ((X.zeroSlice.σ 0).app (op ⦋0⦌) v) q p
        (hq.trans (congrArg SSet.const (mapSpace.edgeSource_σ _ v).symm)) hq₁
        (hp.trans (congrArg SSet.const (mapSpace.edgeTarget_σ _ v).symm)) hp₁)),
    (homMk_comp_pathPoint t p q p (v' hp 0) hp₁ (v' hq 1) hq₁ (v' hp 2) hp₁ (δ_σ_σ v 2)
      (δ_σ_σ v 0) (δ_σ_σ v 1) _ _ _ _ _ _).trans (key p hp hp₁),
    (homMk_comp_pathPoint t q p q (v' hq 0) hq₁ (v' hp 1) hp₁ (v' hq 2) hq₁ (δ_σ_σ v 2)
      (δ_σ_σ v 0) (δ_σ_σ v 1) _ _ _ _ _ _).trans (key q hq hq₁)⟩

/-- **Arrows in one component of all arrows differ by isomorphisms of their ends.** -/
theorem exists_iso_of_π₀_eq (hX : IsCompleteNFoldSegal X) {x y x' y' : X.Obj}
    (a : (X.homSpace x y).Obj) (a' : (X.homSpace x' y').Obj)
    (h : SSet.π₀.mk (X := X.zeroSlice _⦋1⦌)
        (objMap (TensorCat.TCPresentation.homSpaceArrow X x y) a) =
      SSet.π₀.mk (X := X.zeroSlice _⦋1⦌)
        (objMap (TensorCat.TCPresentation.homSpaceArrow X x' y') a')) :
    ∃ (u : hoCat.mk x' ≅ hoCat.mk x) (v : hoCat.mk y ≅ hoCat.mk y'),
      hoCat.homMk a' = u.hom ≫ hoCat.homMk a ≫ v.hom := by
  let Z := X.zeroSlice
  let e : (Z _⦋1⦌) _⦋0⦌ := objMap (TensorCat.TCPresentation.homSpaceArrow X x y) a
  obtain ⟨p, q, hp₀, hp₁, hq₀, hq₁, hf⟩ := exists_pathPoint hX a (e := e) rfl
  obtain ⟨p', q', hp'₀, hp'₁, hq'₀, hq'₁, hf'⟩ := exists_pathPoint hX a' (e := e) h.symm
  have app : ∀ {i j k : ℕ} (α : ⦋i⦌ ⟶ ⦋j⦌) (β : ⦋j⦌ ⟶ ⦋k⦌) (w : (Z _⦋k⦌) _⦋0⦌),
      (Z.map α.op).app (op ⦋0⦌) ((Z.map β.op).app (op ⦋0⦌) w) =
        (Z.map (α ≫ β).op).app (op ⦋0⦌) w := fun α β w => by
    rw [op_comp, Z.map_comp]
    rfl
  have side : ∀ (j : Fin 3) (l : Fin 2) (α : ⦋1⦌ ⟶ ⦋1⦌),
      SimplexCategory.δ (n := 1) j ≫ SimplexCategory.σ l = α →
      (Z.δ j).app (op ⦋0⦌) ((Z.σ l).app (op ⦋0⦌) e) = (Z.map α.op).app (op ⦋0⦌) e :=
    fun j l α hα => by
      refine (app _ _ e).trans ?_
      rw [hα]
  have keep : ∀ (j : Fin 3) (l : Fin 2),
      SimplexCategory.δ (n := 1) j ≫ SimplexCategory.σ l = 𝟙 _ →
        (Z.δ j).app (op ⦋0⦌) ((Z.σ l).app (op ⦋0⦌) e) = e := fun j l hjl => by
    rw [side j l _ hjl, op_id, Z.map_id]
    rfl
  have deg : ∀ (i : Fin 2) (j : Fin 3) (l : Fin 2),
      SimplexCategory.δ (n := 1) j ≫ SimplexCategory.σ l =
        SimplexCategory.σ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ i →
      (Z.δ j).app (op ⦋0⦌) ((Z.σ l).app (op ⦋0⦌) e) =
        (Z.σ 0).app (op ⦋0⦌) ((Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌) e) :=
    fun i j l hjl => (side j l _ hjl).trans (app _ _ e).symm
  have vert : ∀ (i : Fin 3) (l : Fin 2) (k : Fin 2),
      SimplexCategory.const ⦋0⦌ ⦋2⦌ i ≫ SimplexCategory.σ l = SimplexCategory.const ⦋0⦌ ⦋1⦌ k →
      triangleVertex Z ((Z.σ l).app (op ⦋0⦌) e) i =
        (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op).app (op ⦋0⦌) e := fun i l k hk => by
    refine (app _ _ e).trans ?_
    rw [hk]
  have hu := isIso_homMk_σ (x := x') (y := x) (edgeSource Z e) p' p hp'₀ hp'₁ hp₀ hp₁
  have hv := isIso_homMk_σ (x := y) (y := y') (edgeTarget Z e) q q' hq₀ hq₁ hq'₀ hq'₁
  refine ⟨@asIso _ _ _ _ _ hu, @asIso _ _ _ _ _ hv, ?_⟩
  rw [asIso_hom, asIso_hom, ← hf, ← hf',
    homMk_comp_pathPoint ((Z.σ (1 : Fin 2)).app (op ⦋0⦌) e) p q q'
      (hp₀.trans (congrArg SSet.const (vert 0 1 0 (by decide)).symm)) hp₁
      (hq₀.trans (congrArg SSet.const (vert 1 1 1 (by decide)).symm)) hq₁
      (hq'₀.trans (congrArg SSet.const (vert 2 1 1 (by decide)).symm)) hq'₁
      (keep 2 1 (by decide)) (deg 1 0 1 (by decide)) (keep 1 1 (by decide)) hp₀ hq₀ _ _ hp₀ hq'₀,
    homMk_comp_pathPoint ((Z.σ (0 : Fin 2)).app (op ⦋0⦌) e) p' p q'
      (hp'₀.trans (congrArg SSet.const (vert 0 0 0 (by decide)).symm)) hp'₁
      (hp₀.trans (congrArg SSet.const (vert 1 0 0 (by decide)).symm)) hp₁
      (hq'₀.trans (congrArg SSet.const (vert 2 0 1 (by decide)).symm)) hq'₁
      (deg 0 2 0 (by decide)) (keep 0 0 (by decide)) (keep 1 0 (by decide)) _ _ hp₀ hq'₀ hp'₀ hq'₀]

end HigherFusion.ArrowConjugate

end
