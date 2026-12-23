/-
Final vertices of comma categories of adjunctions.
-/
import Canon.Lemmas.InfinityCat.OverSliceRightFibration
import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.InfinityCat.AdjunctionTranspose

/-!
# Final vertices of comma categories of adjunctions

For an adjunction `F ⊣ G` of quasicategories and a vertex `d`, the value `G d` with the counit at
`d` is final in the comma category `F / d`: a transformation from the identity of `F / d` to the
constant map there is the transpose of the tautological cocone, and its component at that vertex
is a triangle composite.  A final vertex is a deformation retract, so maps into a simplicial set
over a base that lifts homotopies from the end `1` extend from it.

## Main results

* `InfinityCat.isStronglyFinal_of_transformation_over`: the criterion, relative to a base.
* `InfinityCat.IsStronglyFinal.exists_contraction`: final vertices are deformation retracts.
* `InfinityCat.LiftsHomotopiesFromOne.exists_extension_of_retraction`: the extension.
* `InfinityCat.Adjunction.isStronglyFinal_counitObject`: the final vertex of `F / d`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

variable {E B R S : SSet.{u}}

/-- Let `q` lift homotopies from the end `1`, with target a quasicategory.  If a transformation
from the identity of the source to the constant map at `t` has a component at `t` that `q` sends
to an invertible edge, then `t` is strongly final. -/
theorem isStronglyFinal_of_transformation_over [Quasicategory B] {q : E ⟶ B}
    (hq : LiftsHomotopiesFromOne q) {t : E _⦋0⦌} (H : E ⊗ Δ[1] ⟶ E) (h₀ : ι₀ ≫ H = 𝟙 E)
    (h₁ : ι₁ ≫ H = SSet.const t)
    (ht : InfinityCat.IsInvertibleEdge
      (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const t) (𝟙 Δ[1]) ≫ H ≫ q)))) :
    IsStronglyFinal t := by
  intro n σ hσ
  let A : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  have hA : ∀ x : (Δ[n + 1] : SSet.{u}) _⦋0⦌, x ∈ A.obj (op ⦋0⦌) := fun x => by
    simp [A, boundary_obj_eq_univ]
  obtain ⟨I⟩ := IsInvertibleEdge.nonempty_invStruct ht
  obtain ⟨G, hG, hG₁⟩ := exists_cylinder_extension A hA ((σ ▷ Δ[1]) ≫ H ≫ q)
    (SSet.const (q.app _ t))
    (by rw [ι₁_comp_assoc, ← Category.assoc ι₁, h₁, const_comp, comp_const, comp_const])
    fun m c _ hc => by
      refine ⟨I.ofEq ?_⟩
      have hs : Function.Surjective (stdSimplex.asOrderHom c) := by
        by_contra h
        exact hc h
      obtain ⟨i, hi⟩ := hs (Fin.last (n + 1))
      have hlast : σ.app _ (⟨(Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌
          (Fin.last (m + 1))).op c, hA _⟩ : (A : SSet.{u}) _⦋0⦌) = t := by
        refine Eq.trans (congrArg (σ.app _) (Subtype.ext (stdSimplex.ext _ _ fun _ => ?_))) hσ
        exact le_antisymm (Fin.le_last _)
          (hi.symm.le.trans ((stdSimplex.asOrderHom c).monotone (Fin.le_last i)))
      refine congrArg SSet.yonedaEquiv ?_
      refine Eq.trans ?_ (Category.assoc _ _ _)
      refine congrArg (· ≫ H ≫ q) (Eq.trans ?_ (lift_whiskerRight _ _ σ).symm)
      exact congrArg (fun k => lift k (𝟙 Δ[1])) ((congrArg SSet.const hlast).symm.trans
        (SSet.const_comp _ σ).symm)
  obtain ⟨L, hL, -, -⟩ := hq A G ((σ ▷ Δ[1]) ≫ H) (SSet.const t)
    (by rw [Category.assoc, hG]) (by rw [const_comp, hG₁])
    (by rw [ι₁_comp_assoc, h₁, comp_const, comp_const])
  exact ⟨ι₀ ≫ L, by rw [← ι₀_comp_assoc, hL, ι₀_comp_assoc, h₀, Category.comp_id]⟩

/-- A strongly final vertex is a deformation retract. -/
theorem IsStronglyFinal.exists_contraction {t : E _⦋0⦌} (ht : IsStronglyFinal t) :
    ∃ H : E ⊗ Δ[1] ⟶ E, ι₀ ≫ H = 𝟙 E ∧ ι₁ ≫ H = SSet.const t ∧
      ((SSet.yonedaEquiv.symm t : Δ[0] ⟶ E) ▷ Δ[1]) ≫ H = SSet.const t := by
  let T : E.Subcomplex := Subcomplex.range (SSet.yonedaEquiv.symm t)
  have hT : T.ι = SSet.const t := by
    ext d ⟨y, z, hz⟩
    subst hz
    exact congrArg (fun φ : Δ[0] ⟶ E => φ.app d z) (SSet.yonedaEquiv_symm_zero t)
  obtain ⟨f, hf₀, hf₁, hfT⟩ := exists_glueEnds T (SSet.const t) (𝟙 E) (SSet.const t)
    (by rw [comp_const, Category.comp_id, hT]) (by rw [comp_const, comp_const])
  let A : (E ⊗ Δ[1]).Subcomplex := T.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  obtain ⟨H, hH, -⟩ := IsFinalOver.exists_extension A
    (fun b => (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [boundary_obj_eq_univ]))) f
    (stdSimplex.isTerminalObj₀.from _) (π := stdSimplex.isTerminalObj₀.from E)
    (stdSimplex.isTerminalObj₀.hom_ext _ _) fun m b _ hb => by
      intro k σ τ _ hlast
      have hb' : b.2 ∉ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj (op ⦋m + 1⦌) := fun h =>
        hb ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h))
      obtain ⟨j, hj⟩ := not_not.1 hb' 1
      have h1 : b.2 (Fin.last (m + 1)) = 1 := le_antisymm (Fin.le_last _)
        (hj ▸ stdSimplex.monotone_apply b.2 (Fin.le_last j))
      obtain ⟨l, hl⟩ := ht k σ (hlast.trans ((hf₁ _ _ (SSet.stdSimplex.ext _ _ fun i => by
        fin_cases i
        exact h1)).trans (SSet.const_app_vertex t _)))
      exact ⟨l, hl, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hend : ∀ (d : SimplexCategoryᵒᵖ) (x : E.obj d) (i : Fin 2),
      (x, endSimplex d i) ∈ A.obj d := fun d x i =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
      ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  refine ⟨H, ?_, ?_, ?_⟩
  · ext d x
    exact (congrArg (fun φ => φ.app d ⟨(x, endSimplex d 0), hend d x 0⟩) hH).trans (hf₀ d _ rfl)
  · ext d x
    exact (congrArg (fun φ => φ.app d ⟨(x, endSimplex d 1), hend d x 1⟩) hH).trans (hf₁ d _ rfl)
  · ext d ⟨z, s⟩
    exact (congrArg (fun φ => φ.app d ⟨((SSet.yonedaEquiv.symm t).app d z, s),
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ⟨z, rfl⟩)⟩) hH).trans
        (hfT d _ ⟨z, rfl⟩)

/-- Extension along a deformation retraction into a map that lifts homotopies from the end `1`,
over any map to the base. -/
theorem LiftsHomotopiesFromOne.exists_extension_of_retraction {π : R ⟶ B}
    (hπ : LiftsHomotopiesFromOne π) {A : S.Subcomplex} (r : S ⟶ (A : SSet.{u}))
    (H : S ⊗ Δ[1] ⟶ S) (h₀ : ι₀ ≫ H = 𝟙 S) (h₁ : ι₁ ≫ H = r ≫ A.ι)
    (hA : (A.ι ▷ Δ[1]) ≫ H = fst _ _ ≫ A.ι) {Z : SSet.{u}} (Y : Z.Subcomplex)
    (a : (A.unionProd Y : SSet.{u}) ⟶ R) (v : S ⊗ Z ⟶ B) (ha : a ≫ π = (A.unionProd Y).ι ≫ v) :
    ∃ c : S ⊗ Z ⟶ R, (A.unionProd Y).ι ≫ c = a ∧ c ≫ π = v := by
  let j := (A.unionProd Y).ι
  let D : (S ⊗ Z) ⊗ Δ[1] ⟶ S ⊗ Z := lift ((fst S Z ▷ Δ[1]) ≫ H) (fst _ _ ≫ snd S Z)
  have hD₀ : ι₀ ≫ D = 𝟙 _ := by
    rw [comp_lift, ι₀_comp_assoc, h₀, Category.comp_id, ι₀_fst_assoc, lift_fst_snd]
  have hD₁ : ι₁ ≫ D = (r ≫ A.ι) ▷ Z := by
    rw [comp_lift, ι₁_comp_assoc, h₁, ι₁_fst_assoc]
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  have hρ : Subcomplex.range ((j ▷ Δ[1]) ≫ D) ≤ A.unionProd Y := by
    rintro n _ ⟨⟨⟨⟨s, z⟩, hy⟩, τ⟩, rfl⟩
    refine (Subcomplex.mem_unionProd_iff A Y _).2 ?_
    rcases (Subcomplex.mem_unionProd_iff A Y _).1 hy with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      change H.app n (s, τ) ∈ A.obj n
      exact (congrArg (fun f : (A : SSet.{u}) ⊗ Δ[1] ⟶ S => f.app n (⟨s, h⟩, τ)) hA).symm ▸ h
  have hρ₁ : Subcomplex.range ((r ≫ A.ι) ▷ Z) ≤ A.unionProd Y := by
    rintro n _ ⟨⟨s, z⟩, rfl⟩
    exact (Subcomplex.mem_unionProd_iff A Y _).2 (Or.inr (r.app n s).2)
  let ρ : (A.unionProd Y : SSet.{u}) ⊗ Δ[1] ⟶ (A.unionProd Y : SSet.{u}) := Subcomplex.lift _ hρ
  let ρ₁ : S ⊗ Z ⟶ (A.unionProd Y : SSet.{u}) := Subcomplex.lift _ hρ₁
  have hρj : ρ ≫ j = (j ▷ Δ[1]) ≫ D := Subcomplex.lift_ι _ _
  have hρ₁j : ρ₁ ≫ j = (r ≫ A.ι) ▷ Z := Subcomplex.lift_ι _ _
  have e₀ : ι₀ ≫ ρ = 𝟙 _ := by
    rw [← cancel_mono j, Category.assoc, hρj, ι₀_comp_assoc, hD₀, Category.comp_id,
      Category.id_comp]
  have e₁ : ι₁ ≫ ρ = j ≫ ρ₁ := by
    rw [← cancel_mono j, Category.assoc, hρj, ι₁_comp_assoc, hD₁, Category.assoc, hρ₁j]
  obtain ⟨L, hLu, -, hL⟩ := hπ (A.unionProd Y) (D ≫ v) (ρ ≫ a) (ρ₁ ≫ a)
    (by rw [Category.assoc, ha, reassoc_of% hρj])
    (by rw [Category.assoc, ha, reassoc_of% hρ₁j, reassoc_of% hD₁])
    (by rw [← Category.assoc, e₁, Category.assoc])
  refine ⟨ι₀ ≫ L, ?_, ?_⟩
  · rw [← ι₀_comp_assoc, hLu, reassoc_of% e₀]
  · rw [Category.assoc, hL, reassoc_of% hD₀]

/-- The collapse of the square onto a triangle that contracts its side at the end `1`. -/
def squareToTopTriangle : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[2] :=
  mapOfPair ⟨fun p => if p.2 = 0 then p.1.castSucc else 2, fun p p' h => by
    have : ∀ a b a' b' : Fin 2, a ≤ a' → b ≤ b' →
        (if b = 0 then a.castSucc else (2 : Fin 3)) ≤ (if b' = 0 then a'.castSucc else 2) := by
      decide
    exact this _ _ _ _ h.1 h.2⟩

namespace Adjunction

open MapEdge (cls component)

attribute [local instance] Adjunction.quasicategory_obj

variable {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}

/-- The value of the right adjoint at `d` with the counit at `d`, as an object over `d`. -/
def counitObject (adj : InfinityCat.Adjunction F G) (d : D.obj _⦋0⦌) :
    (overObjects F.hom d) _⦋0⦌ :=
  SSet.yonedaEquiv (overObjects.mk (SSet.const (G.hom.app _ d))
    ((SSet.const d ▷ Δ[1]) ≫ adj.counit)
    (by rw [adj.ι₀_whisker_counit, const_comp])
    (adj.ι₁_whisker_counit _))

/-- For an adjunction the value of the right adjoint with the counit is final among the objects
over `d`. -/
theorem isStronglyFinal_counitObject (adj : InfinityCat.Adjunction F G) (d : D.obj _⦋0⦌) :
    IsStronglyFinal (adj.counitObject d) := by
  let X := overObjects F.hom d
  let b : X ⟶ C.obj := overObjects.base F.hom d
  let r : X ⊗ Δ[1] ⟶ D.obj := overObjects.homotopy (𝟙 X)
  let f : X ⟶ D.obj := SSet.const d
  have r₀ : ι₀ ≫ r = b ≫ F.hom := by rw [overObjects.ι₀_homotopy, Category.id_comp]
  have r₁ : ι₁ ≫ r = f := overObjects.ι₁_homotopy _
  obtain ⟨α, α₀, α₁, hα⟩ := MapEdge.exists_cls_eq
    (cls ((b ▷ Δ[1]) ≫ adj.unit) (adj.ι₀_whisker_unit b) (adj.ι₁_whisker_unit b) ≫
      cls (r ≫ G.hom) (by rw [← Category.assoc, r₀] : _ = (b ≫ F.hom) ≫ G.hom)
        (by rw [← Category.assoc, r₁] : _ = f ≫ G.hom))
  have htr := adj.cls_transpose_symm r₀ r₁ α₀ α₁ hα.symm
  obtain ⟨σ, s₂, s₀, s₁⟩ := (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 htr
  let R' : (X ⊗ Δ[1]) ⊗ Δ[1] ⟶ D.obj :=
    lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ squareToTopTriangle) ≫ σ
  have hR₀ : ι₀ ≫ R' = α ≫ F.hom := by
    rw [← s₂]
    ext m ⟨x, s⟩
    refine congrArg (σ.app m) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l => ?_))
    exact (by decide : ∀ a : Fin 2, (if (0 : Fin 2) = 0 then a.castSucc else (2 : Fin 3)) =
      (2 : Fin 3).succAbove a) (stdSimplex.asOrderHom s l)
  have hR₁ : ι₁ ≫ R' = SSet.const d := by
    rw [show ι₁ ≫ R' = fst X Δ[1] ≫ ι₁ ≫ (f ▷ Δ[1]) ≫ adj.counit from ?_,
      adj.ι₁_whisker_counit, comp_const]
    rw [← s₀]
    ext m ⟨x, s⟩
    refine congrArg (σ.app m) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l => ?_))
    exact (by decide : ∀ a : Fin 2, (if (1 : Fin 2) = 0 then a.castSucc else (2 : Fin 3)) =
      (0 : Fin 3).succAbove 1) (stdSimplex.asOrderHom s l)
  let H : X ⊗ Δ[1] ⟶ X := overObjects.mk α R' hR₀ hR₁
  have hH₀ : ι₀ ≫ H = 𝟙 X := by
    refine overObjects.hom_ext ?_ ?_
    · rw [Category.assoc, overObjects.mk_base, α₀, Category.id_comp]
    · rw [overObjects.homotopy_comp, overObjects.homotopy_mk]
      change _ = r
      rw [← s₁]
      ext m ⟨x, s⟩
      refine congrArg (σ.app m) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l => ?_))
      exact (by decide : ∀ a : Fin 2, (if a = 0 then (0 : Fin 2).castSucc else (2 : Fin 3)) =
        (1 : Fin 3).succAbove a) (stdSimplex.asOrderHom s l)
  have hpt : (SSet.const (adj.counitObject d) : X ⟶ X) =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫
        SSet.yonedaEquiv.symm (adj.counitObject d) := by
    rw [SSet.yonedaEquiv_symm_zero, comp_const]
  have hH₁ : ι₁ ≫ H = SSet.const (adj.counitObject d) := by
    rw [hpt, counitObject, Equiv.symm_apply_apply]
    refine overObjects.hom_ext ?_ ?_
    · rw [Category.assoc, overObjects.mk_base, α₁, Category.assoc, overObjects.mk_base,
        comp_const, const_comp]
    · rw [overObjects.homotopy_comp, overObjects.homotopy_mk, overObjects.homotopy_comp,
        overObjects.homotopy_mk, ← comp_whiskerRight_assoc, comp_const]
      change _ = (f ▷ Δ[1]) ≫ adj.counit
      rw [← s₀]
      ext m ⟨x, s⟩
      refine congrArg (σ.app m) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l => ?_))
      exact (by decide : ∀ a : Fin 2, (if a = 0 then (1 : Fin 2).castSucc else (2 : Fin 3)) =
        (0 : Fin 3).succAbove a) (stdSimplex.asOrderHom s l)
  refine isStronglyFinal_of_transformation_over (overObjects.liftsHomotopiesFromOne_base _ d)
    H hH₀ hH₁ ?_
  rw [overObjects.mk_base]
  -- restrict to the point and use the triangle
  let φ : Δ[0] ⟶ X := SSet.yonedaEquiv.symm (adj.counitObject d)
  let c : Δ[0] ⟶ D.obj := SSet.const d
  have hφb : φ ≫ b = c ≫ G.hom := by
    simp only [φ, b, c, counitObject, Equiv.symm_apply_apply, overObjects.mk_base, const_comp]
  have hφf : φ ≫ f = c := comp_const _ _
  have hφr : (φ ▷ Δ[1]) ≫ r = (c ▷ Δ[1]) ≫ adj.counit := by
    rw [← overObjects.homotopy_comp, Category.comp_id]
    simp only [φ, counitObject, Equiv.symm_apply_apply, overObjects.homotopy_mk, c]
  obtain ⟨τ, t₂, t₀, t₁⟩ :=
    (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 (MapEdge.cls_comp_precomp φ hα.symm)
  have e₀ : ι₀ ≫ (φ ▷ Δ[1]) ≫ α = c ≫ G.hom := by rw [ι₀_comp_assoc, α₀, hφb]
  have e₁ : ι₁ ≫ (φ ▷ Δ[1]) ≫ α = c ≫ G.hom := by
    rw [ι₁_comp_assoc, α₁, ← Category.assoc, hφf]
  have hid : cls ((φ ▷ Δ[1]) ≫ α) e₀ e₁ = 𝟙 _ := by
    rw [← adj.cls_right_triangle c]
    refine ((MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨τ, ?_, ?_, t₁⟩).symm
    · rw [t₂, ← comp_whiskerRight_assoc, hφb]
    · rw [t₀, ← Category.assoc, hφr]
  rw [← MapEdge.cls_fst (c ≫ G.hom) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)] at hid
  have key := (MapEdge.cls_fst (c ≫ G.hom) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _))
  obtain ⟨τ', u₂, u₀, u₁⟩ := (MapEdge.cls_comp_cls_iff ((φ ▷ Δ[1]) ≫ α)
    (fst _ _ ≫ c ≫ G.hom) (fst _ _ ≫ c ≫ G.hom) e₀ e₁ (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)
    (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)).1 (by rw [hid, key, Category.id_comp])
  let p : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  obtain ⟨K⟩ := MapEdge.nonempty_compStruct_component (a₀ := e₀) (a₁ := e₁)
    (b₀ := ι₀_fst_assoc _ _) (b₁ := ι₁_fst_assoc _ _) (c₀ := ι₀_fst_assoc _ _)
    (c₁ := ι₁_fst_assoc _ _) u₂ u₀ u₁ p
  rw [MapEdge.component_fst] at K
  have hp : φ.app _ p = adj.counitObject d := by
    rw [show φ = SSet.const (adj.counitObject d) from SSet.yonedaEquiv_symm_zero _,
      const_app_vertex]
  have := (MapEdge.isInvertibleTransformation_iff_at ((φ ▷ Δ[1]) ≫ α) e₀ e₁ p).2 (by
    have h := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨K⟩
    have h' : Truncated.HomotopyCategory.homMk (component _ e₀ e₁ p).toTruncated = 𝟙 _ :=
      (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·)
        (Truncated.HomotopyCategory.homMk_id _).symm).trans
          (h.trans (Truncated.HomotopyCategory.homMk_id _)))
    rw [h']
    infer_instance)
  rwa [← Category.assoc, lift_whiskerRight, const_comp, hp] at this

end Adjunction

end InfinityCat
