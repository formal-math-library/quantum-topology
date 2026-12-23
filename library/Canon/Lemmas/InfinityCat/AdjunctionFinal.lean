import Canon.Lemmas.InfinityCat.CommaInitial
import Canon.Lemmas.InfinityCat.AdjunctionTranspose
import Canon.Lemmas.InfinityCat.SmallModelHomotopy

/-!
# The counit of an adjunction is strongly final among the objects over its target

For an adjunction `F ⊣ G` of quasicategories and an object `d` of `D` the arrow
`F (G d) ⟶ d` of the counit is a strongly final vertex of `F / d`.  A boundary there is
transposed to a cylinder on the boundary that ends at `G d` and is invertible at the last vertex;
it extends to the simplex, and its transpose back agrees with the given one up to a homotopy
relative to the ends.  Consequently left adjoints carry colimit cocones to colimit cocones
(Lurie, *Higher topos theory*, Proposition 5.2.3.5).

## Main results

* `InfinityCat.Adjunction.exists_isStronglyFinal_overObjects`: the strongly final vertices.
* `InfinityCat.Adjunction.isColimitCocone_comp`: left adjoints preserve colimit cocones.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace MapEdge

/-- The edge at a vertex of a homotopy with the class of a constant one is invertible. -/
theorem nonempty_invStruct_homotopyTrace_of_cls_eq {K X : SSet.{u}} [SSet.Quasicategory X]
    {f : K ⟶ X} {h : K ⊗ Δ[1] ⟶ X} {h₀ : ι₀ ≫ h = f} {h₁ : ι₁ ≫ h = f}
    (e : cls h h₀ h₁ = cls (fst K Δ[1] ≫ f) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)) (k : K _⦋0⦌) :
    Nonempty (SSet.Edge.mk' (homotopyTrace h k)).InvStruct := by
  have e' : cls h h₀ h₁ ≫ cls (fst K Δ[1] ≫ f) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) =
      cls (fst K Δ[1] ≫ f) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) := by
    rw [e, cls_fst, Category.comp_id]
  obtain ⟨σ, s₂, s₀, s₁⟩ := (cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 e'
  obtain ⟨s⟩ := nonempty_compStruct_component (a₀ := h₀) (a₁ := h₁)
    (b₀ := ι₀_fst_assoc _ _) (b₁ := ι₁_fst_assoc _ _) (c₀ := ι₀_fst_assoc _ _)
    (c₁ := ι₁_fst_assoc _ _) s₂ s₀ s₁ k
  have t := Truncated.HomotopyCategory.homMk_comp_homMk s.toTruncated
  rw [component_fst] at t
  have ht : Truncated.HomotopyCategory.homMk (component h h₀ h₁ k).toTruncated = 𝟙 _ :=
    (Category.comp_id _).symm.trans
      ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _).symm).trans
        (t.trans (Truncated.HomotopyCategory.homMk_id _)))
  have : IsIso (Truncated.HomotopyCategory.homMk (component h h₀ h₁ k).toTruncated) := by
    rw [ht]
    infer_instance
  obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk _ this
  exact ⟨I.ofEq rfl⟩

end MapEdge

namespace Adjunction

open MapEdge

variable {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}

attribute [local instance] quasicategory_obj

/-- The counit at `d` is a strongly final vertex of the objects of `C` over `d`. -/
theorem exists_isStronglyFinal_overObjects (adj : InfinityCat.Adjunction F G)
    (d : D.obj _⦋0⦌) : ∃ u : (overObjects F.hom d) _⦋0⦌, IsStronglyFinal u := by
  let pd : (Δ[0] : SSet.{u}) ⟶ D.obj := SSet.const d
  let ν : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ D.obj := (pd ▷ Δ[1]) ≫ adj.counit
  have ν₀ : ι₀ ≫ ν = (pd ≫ G.hom) ≫ F.hom := adj.ι₀_whisker_counit pd
  have ν₁ : ι₁ ≫ ν = SSet.const d := adj.ι₁_whisker_counit pd
  refine ⟨SSet.yonedaEquiv (overObjects.mk (F := F.hom) (pd ≫ G.hom) ν ν₀ ν₁),
    fun n σ hσ => ?_⟩
  let A : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  have hA : ∀ v : (Δ[n + 1] : SSet.{u}) _⦋0⦌, v ∈ A.obj (op ⦋0⦌) := fun v => by
    simp [A, boundary_obj_eq_univ]
  let last : (Δ[0] : SSet.{u}) ⟶ (A : SSet.{u}) :=
    SSet.yonedaEquiv.symm (boundaryVertex n (Fin.last (n + 1)))
  have hlast : last ≫ σ = overObjects.mk (F := F.hom) (pd ≫ G.hom) ν ν₀ ν₁ :=
    SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact hσ)
  let b : (A : SSet.{u}) ⟶ C.obj := σ ≫ overObjects.base F.hom d
  let R : (A : SSet.{u}) ⊗ Δ[1] ⟶ D.obj := overObjects.homotopy σ
  let cd : (A : SSet.{u}) ⟶ D.obj := SSet.const d
  have R₀ : ι₀ ≫ R = b ≫ F.hom := overObjects.ι₀_homotopy σ
  have R₁ : ι₁ ≫ R = cd := overObjects.ι₁_homotopy σ
  have hb : last ≫ b = pd ≫ G.hom := by
    change last ≫ σ ≫ _ = _
    rw [← Category.assoc, hlast, overObjects.mk_base]
  have hR : (last ▷ Δ[1]) ≫ R = ν := by
    change _ ≫ overObjects.homotopy σ = _
    rw [← overObjects.homotopy_comp, hlast, overObjects.homotopy_mk]
  -- the transposed cylinder on the boundary
  obtain ⟨R', R'₀, R'₁, hR'⟩ := MapEdge.exists_cls_eq
    (cls ((b ▷ Δ[1]) ≫ adj.unit) (adj.ι₀_whisker_unit b) (adj.ι₁_whisker_unit b) ≫
      cls (R ≫ G.hom) (by rw [← Category.assoc, R₀]) (by rw [← Category.assoc, R₁] :
        ι₁ ≫ R ≫ G.hom = cd ≫ G.hom))
  have hback := adj.cls_transpose_symm R₀ R₁ R'₀ R'₁ hR'.symm
  have hl₀ : ι₀ ≫ (last ▷ Δ[1]) ≫ R' = pd ≫ G.hom := by rw [ι₀_comp_assoc, R'₀, hb]
  have hl₁ : ι₁ ≫ (last ▷ Δ[1]) ≫ R' = pd ≫ G.hom := by
    rw [ι₁_comp_assoc, R'₁, ← Category.assoc]
    exact congrArg (· ≫ G.hom) (comp_const _ _)
  have hunit : cls ((last ▷ Δ[1]) ≫ R') hl₀ hl₁ =
      cls (fst Δ[0] Δ[1] ≫ pd ≫ G.hom) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) := by
    rw [cls_fst, ← adj.cls_right_triangle pd]
    obtain ⟨s, s₂, s₀, s₁⟩ := (cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1
      (cls_comp_precomp last hR'.symm)
    exact ((cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2
      ⟨s, s₂.trans (by rw [← comp_whiskerRight_assoc, hb]),
        s₀.trans (by rw [← Category.assoc, hR]), s₁⟩).symm
  obtain ⟨H, hHA, H₁⟩ := exists_cylinder_one A hA R' (SSet.const (G.hom.app _ d))
    (by rw [R'₁, const_comp, comp_const]) fun m c hc => by
      have hv : (⟨(Δ[n + 1] : SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op c, hA _⟩ :
            (A : SSet.{u}) _⦋0⦌) = boundaryVertex n (Fin.last (n + 1)) := by
        refine Subtype.ext (SSet.stdSimplex.ext _ _ fun _ => ?_)
        have hsurj : Function.Surjective (stdSimplex.asOrderHom c) := by
          by_contra h
          exact hc h
        obtain ⟨i, hi⟩ := hsurj (Fin.last (n + 1))
        exact le_antisymm (Fin.le_last _)
          (hi.ge.trans ((stdSimplex.asOrderHom c).monotone (Fin.le_last i)))
      obtain ⟨I⟩ := nonempty_invStruct_homotopyTrace_of_cls_eq hunit
        (stdSimplex.obj₀Equiv.symm 0)
      refine ⟨I.ofEq ?_⟩
      refine (homotopyTrace_whiskerRight last R' _).trans (congrArg (homotopyTrace R') ?_)
      rw [hv]
      exact (yonedaEquiv_zero last).symm.trans (Equiv.apply_symm_apply _ _)
  -- its transpose on the simplex
  let pn : (Δ[n + 1] : SSet.{u}) ⟶ D.obj := SSet.const d
  have H₁' : ι₁ ≫ H = pn ≫ G.hom := H₁.trans (const_comp d G.hom).symm
  obtain ⟨Q, Q₀, Q₁, hQ⟩ := MapEdge.exists_cls_eq
    (cls (f := (ι₀ ≫ H) ≫ F.hom) (g := (pn ≫ G.hom) ≫ F.hom) (H ≫ F.hom)
        (Category.assoc _ _ _).symm (by rw [← Category.assoc, H₁']) ≫
      cls ((pn ▷ Δ[1]) ≫ adj.counit) (adj.ι₀_whisker_counit pn) (adj.ι₁_whisker_counit pn))
  have hH₀ : A.ι ≫ ι₀ ≫ H = b := by rw [← ι₀_comp_assoc, hHA, R'₀]
  have hpn : A.ι ≫ pn = cd := comp_const _ _
  have Q'₀ : ι₀ ≫ (A.ι ▷ Δ[1]) ≫ Q = b ≫ F.hom := by
    rw [ι₀_comp_assoc, Q₀, ← Category.assoc, hH₀]
  have Q'₁ : ι₁ ≫ (A.ι ▷ Δ[1]) ≫ Q = cd := by rw [ι₁_comp_assoc, Q₁, hpn]
  have hQR : cls ((A.ι ▷ Δ[1]) ≫ Q) Q'₀ Q'₁ = cls R R₀ R₁ := by
    refine Eq.trans ?_ hback
    obtain ⟨s, s₂, s₀, s₁⟩ := (cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1
      (cls_comp_precomp A.ι hQ.symm)
    exact ((cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2
      ⟨s, s₂.trans (by rw [← Category.assoc, hHA]),
        s₀.trans (by rw [← comp_whiskerRight_assoc, hpn]), s₁⟩).symm
  obtain ⟨S, S₀, S₁, S₂, S₃⟩ := exists_square_of_cls_eq hQR
  let sw : ((A : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ ((A : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] :=
    lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)
  have sw₀ : (ι₀ ▷ Δ[1]) ≫ sw = ι₀ := by ext : 2 <;> rfl
  have sw₁ : (ι₁ ▷ Δ[1]) ≫ sw = ι₁ := by ext : 2 <;> rfl
  have sw₂ : ι₀ ≫ sw = ι₀ ▷ Δ[1] := by ext : 2 <;> rfl
  have sw₃ : ι₁ ≫ sw = ι₁ ▷ Δ[1] := by ext : 2 <;> rfl
  obtain ⟨L, hLA, hL₀, hL₁, -⟩ := exists_square_zero A (sw ≫ S) (fst _ _ ≫ ι₀ ≫ Q)
    (fst _ _ ≫ ι₁ ≫ Q) Q
    (by rw [← Category.assoc, sw₀, S₀, whiskerRight_fst_assoc, ← ι₀_comp_assoc, Q'₀])
    (by rw [← Category.assoc, sw₁, S₁, whiskerRight_fst_assoc, ← ι₁_comp_assoc, Q'₁])
    (by rw [← Category.assoc, sw₂, S₂])
    (by rw [ι₀_fst_assoc]) (by rw [ι₀_fst_assoc])
    fun m c _ => ⟨_, homotopyTrace_fst _ _⟩
  refine ⟨overObjects.mk (ι₀ ≫ H) (ι₁ ≫ L) ?_ ?_, overObjects.hom_ext ?_ ?_⟩
  · rw [← ι₁_comp_assoc, hL₀, ι₁_fst_assoc, Q₀]
  · rw [← ι₁_comp_assoc, hL₁, ι₁_fst_assoc, Q₁]
  · rw [Category.assoc, overObjects.mk_base]
    exact hH₀
  · rw [overObjects.homotopy_comp, overObjects.homotopy_mk, ← ι₁_comp_assoc, hLA,
      ← Category.assoc, sw₃]
    exact S₃

/-- A left adjoint carries colimit cocones to colimit cocones. -/
theorem isColimitCocone_comp (adj : InfinityCat.Adjunction F G) {K : SSet.{u}}
    {h : K ⊗ Δ[1] ⟶ C.obj} {x : C.obj _⦋0⦌} (hh : IsColimitCocone h x) :
    IsColimitCocone (h ≫ F.hom) (F.hom.app _ x) :=
  hh.map_of_overObjects adj.exists_isStronglyFinal_overObjects

end Adjunction

end InfinityCat
