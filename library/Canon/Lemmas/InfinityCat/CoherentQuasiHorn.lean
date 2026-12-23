import Canon.Lemmas.InfinityCat.CoherentInner
import Canon.Lemmas.InfinityCat.CoherentQuasiBox
import Canon.Lemmas.InfinityCat.InvertibleEdge

/-!
# Extending a diagram from an inner horn along an invertible edge

A partial coherent diagram on the chains of paths that avoid some element other than `k`,
strictly between the least element `z` and the greatest element `t`, extends to a coherent
diagram when the mapping object from `obj z` to `obj t` is a quasicategory and the edge from
the path through all elements but `k` to the path through all elements has an invertible value.

## Main results

* `CoherentNerve.HornDiagram.exists_diagram_of_invertible`: the extension.
* `SSet.nonempty_invStruct_of_kanComplex`: edges of Kan complexes are invertible.
* `CoherentNerve.nonempty_invStruct_sComp_right`, `CoherentNerve.nonempty_invStruct_sComp_left`:
  composition with a degenerate edge preserves invertible edges.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite

namespace SSet

/-- Every edge of a Kan complex is invertible. -/
theorem nonempty_invStruct_of_kanComplex {X : SSet.{u}} [KanComplex X] {x y : X _⦋0⦌}
    (f : Edge x y) : Nonempty (Edge.mk' f.edge).InvStruct := by
  have h₀ : stdSimplex.δ (1 : Fin 2) ≫ yonedaEquiv.symm f.edge =
      stdSimplex.δ (1 : Fin 2) ≫ yonedaEquiv.symm (Edge.id x).edge := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, f.src_eq,
      (Edge.id x).src_eq]
  have h₂ : stdSimplex.δ (0 : Fin 2) ≫ yonedaEquiv.symm (Edge.id y).edge =
      stdSimplex.δ (0 : Fin 2) ≫ yonedaEquiv.symm f.edge := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, f.tgt_eq,
      (Edge.id y).tgt_eq]
  obtain ⟨σ, hσ⟩ := KanComplex.hornFilling (horn₂₀.isPushout.desc _ _ h₀)
  obtain ⟨τ, hτ⟩ := KanComplex.hornFilling (horn₂₂.isPushout.desc _ _ h₂)
  have σ₂ : X.δ 2 (yonedaEquiv σ) = f.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι_assoc (0 : Fin 3) 2 (by simp), ← hσ]
    exact yonedaEquiv.symm.injective
      ((yonedaEquiv.symm_apply_apply _).trans (horn₂₀.isPushout.inl_desc _ _ h₀))
  have σ₁ : X.δ 1 (yonedaEquiv σ) = (Edge.id x).edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι_assoc (0 : Fin 3) 1 (by simp), ← hσ]
    exact yonedaEquiv.symm.injective
      ((yonedaEquiv.symm_apply_apply _).trans (horn₂₀.isPushout.inr_desc _ _ h₀))
  have τ₁ : X.δ 1 (yonedaEquiv τ) = (Edge.id y).edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι_assoc (2 : Fin 3) 1 (by simp), ← hτ]
    exact yonedaEquiv.symm.injective
      ((yonedaEquiv.symm_apply_apply _).trans (horn₂₂.isPushout.inl_desc _ _ h₂))
  have τ₀ : X.δ 0 (yonedaEquiv τ) = f.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι_assoc (2 : Fin 3) 0 (by simp), ← hτ]
    exact yonedaEquiv.symm.injective
      ((yonedaEquiv.symm_apply_apply _).trans (horn₂₂.isPushout.inr_desc _ _ h₂))
  have gs : X.δ 1 (X.δ 0 (yonedaEquiv σ)) = y := by
    rw [← f.tgt_eq, ← σ₂]
    exact (δ_comp_δ_apply (S := X) (i := 0) (j := 1) (by decide) (yonedaEquiv σ)).symm
  have gt : X.δ 0 (X.δ 0 (yonedaEquiv σ)) = x := by
    rw [← (Edge.id x).tgt_eq, ← σ₁]
    exact δ_comp_δ_self_apply (S := X) (i := 0) (yonedaEquiv σ)
  have ls : X.δ 1 (X.δ 2 (yonedaEquiv τ)) = y := by
    rw [← (Edge.id y).src_eq, ← τ₁]
    exact (δ_comp_δ_self_apply (S := X) (i := 1) (yonedaEquiv τ)).symm
  have lt : X.δ 0 (X.δ 2 (yonedaEquiv τ)) = x := by
    rw [← f.src_eq, ← τ₀]
    exact δ_comp_δ_apply (S := X) (i := 0) (j := 1) (by decide) (yonedaEquiv τ)
  exact isInvertibleEdge_of_left_right f (g := Edge.mk _ gs gt) (h := Edge.mk _ ls lt)
    (Edge.CompStruct.mk (yonedaEquiv σ) σ₂ rfl σ₁) (Edge.CompStruct.mk (yonedaEquiv τ) rfl τ₀ τ₁)

/-- A map sends invertible edges to invertible edges. -/
theorem nonempty_invStruct_app {X Y : SSet.{u}} (f : X ⟶ Y) {e : X _⦋1⦌}
    (h : Nonempty (Edge.mk' e).InvStruct) : Nonempty (Edge.mk' (f.app _ e)).InvStruct := by
  obtain ⟨I⟩ := h
  exact JoyalHorn.nonempty_invStruct_of_edge_eq (e := (Edge.mk' e).map f) rfl ⟨I.map f⟩

end SSet

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- Composition on the right with the degenerate edge at a vertex preserves invertible edges. -/
theorem nonempty_invStruct_sComp_right {X Y Z : C} (γ : (sHom X Y) _⦋1⦌) (b : (sHom Y Z) _⦋0⦌)
    (h : Nonempty (SSet.Edge.mk' γ).InvStruct) :
    Nonempty (SSet.Edge.mk'
      (sComp γ ((sHom Y Z).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op b))).InvStruct :=
  SSet.nonempty_invStruct_app (lift (𝟙 _) (SSet.const b) ≫ sHomComp X Y Z) h

/-- Composition on the left with the degenerate edge at a vertex preserves invertible edges. -/
theorem nonempty_invStruct_sComp_left {X Y Z : C} (a : (sHom X Y) _⦋0⦌) (α : (sHom Y Z) _⦋1⦌)
    (h : Nonempty (SSet.Edge.mk' α).InvStruct) :
    Nonempty (SSet.Edge.mk'
      (sComp ((sHom X Y).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a) α)).InvStruct :=
  SSet.nonempty_invStruct_app (lift (SSet.const a) (𝟙 _) ≫ sHomComp X Y Z) h

variable {J : Type v} [LinearOrder J]

namespace HornDiagram

variable {k : J} {obj : J → C} (P : HornDiagram k obj)

/-- Let `J` be a linear order with least element `z` and greatest element `t`, let `k` be
strictly between them and `e` another element strictly between them.  A partial coherent diagram
on the chains of paths that avoid some element other than `k` extends to a coherent diagram,
provided that the mapping object from `obj z` to `obj t` is a quasicategory and that the
composite of the values on the halves, cut at `e`, of the chain from the path through all
elements but `k` to the path through all elements is invertible. -/
theorem exists_diagram_of_invertible {z t : J} (hz : ∀ x, z ≤ x) (hzk : z < k) (hkt : k < t)
    (ht : ∀ x, x ≤ t) [SSet.Quasicategory (sHom (obj z) (obj t))] {e : J} (hze : z < e)
    (het : e < t) (hek : e ≠ k)
    (hedge : ∀ s : (Chains z t) _⦋1⦌, (∀ y, y ∈ (s.obj 0).I ↔ y ≠ k) →
      (∀ y, y ∈ (s.obj 1).I) →
        Nonempty (SSet.Edge.mk' (sComp
          (P.app z e _ (Chains.cutLeft e hze.le s) t hkt.ne' (Chains.mem_avoid_of_lt het _))
          (P.app e t _ (Chains.cutRight e het.le s) z hzk.ne
            (Chains.mem_avoid_of_gt hze _)))).InvStruct) :
    ∃ F : Diagram obj, F.Extends P := by
  obtain ⟨g, hg₁, hg₂⟩ := P.exists_boxMap hzk.ne hkt.ne' le_rfl (Chains.innerBox z k t)
    (fun d s hs => hs.imp (fun ⟨c, _, _, hc, h⟩ => ⟨c, hc, h⟩) id)
  obtain ⟨φ, hφ⟩ := Chains.exists_extension_of_innerBox_of_invertible hzk hkt
    ⟨e, hze, het, hek⟩ g fun x hx₀ hx₁ => by
      have hthr : x.1 ∈ (Chains.through e z t).obj _ := fun l => by
        fin_cases l
        · exact (hx₀ e).2 ⟨hze.le, het.le, hek⟩
        · exact (hx₁ e).2 ⟨hze.le, het.le⟩
      rw [show g.app _ x = _ from hg₂ _ x.1 x.2 e hze het hthr]
      exact hedge x.1 (fun y => (hx₀ y).trans ⟨fun h => h.2.2, fun h => ⟨hz y, ht y, h⟩⟩)
        fun y => (hx₁ y).2 ⟨hz y, ht y⟩
  have hφ' : ∀ (d : SimplexCategoryᵒᵖ) (s : (Chains z t).obj d)
      (hs : s ∈ (Chains.innerBox z k t).obj d), φ.app d s = g.app d ⟨s, hs⟩ := by
    intro d s hs
    rw [← hφ]
    rfl
  refine (P.exists_diagram_of_innerMap hz hzk hkt ht φ (fun d s c hc h => ?_)
    fun d e' hze' het' s u => ?_).imp fun _ h => h.1
  · have hcz : c ≠ z := fun hcz => h 0 (hcz ▸ (s.obj 0).left)
    have hct : c ≠ t := fun hct => h 0 (hct ▸ (s.obj 0).right)
    have hs : s ∈ (Chains.innerBox z k t).obj d :=
      Or.inl ⟨c, lt_of_le_of_ne (hz c) hcz.symm, lt_of_le_of_ne (ht c) hct, hc, h⟩
    rw [hφ' d s hs, hg₁ d s hs c hc h]
  · have hs : Chains.comp s u ∈ (Chains.innerBox z k t).obj d :=
      Or.inr ⟨e', hze', het', Chains.comp_mem_through s u⟩
    rw [hφ' d _ hs, hg₂ d _ hs e' hze' het' (Chains.comp_mem_through s u), throughApp_comp]

end HornDiagram

end CoherentNerve
