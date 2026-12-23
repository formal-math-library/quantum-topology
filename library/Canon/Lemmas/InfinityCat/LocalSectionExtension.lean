import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.InfinityCat.LocalAlongLifts
import Canon.Lemmas.InfinityCat.LocalCospanSquare

/-!
# Extending sections along a map for which left fibrations are local

Let `V ⟶ W` be a left fibration of left fibrations over `C`, both local along `g : T ⟶ T'`.  A
lift to `V` of the restriction to `T` of a map `T' ⟶ W` comes, up to edges over identities, from
a lift on all of `T'`.

## Main results

* `SSet.IsLocalAlong.exists_lift_extension`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat

noncomputable section

namespace SSet

variable {C : SSet.{u}} {T T' W V : Over C}

/-- **Lifts extend** along a map for which the source and the target are local. -/
theorem IsLocalAlong.exists_lift_extension [Quasicategory W.left] {g : T ⟶ T'}
    (hW : leftFibrations W.hom) (hV : leftFibrations V.hom) (f : V ⟶ W)
    (hf : leftFibrations f.left) (hgW : IsLocalAlong g W) (hgV : IsLocalAlong g V) (b : T' ⟶ W)
    (τ : T.left ⟶ V.left) (hτ : τ ≫ f.left = g.left ≫ b.left) :
    ∃ τ' : T'.left ⟶ V.left, τ' ≫ f.left = b.left ∧
      ∀ l : T.left _⦋0⦌, ∃ ε : Edge (τ'.app _ (g.left.app _ l)) (τ.app _ l),
        f.left.app _ ε.edge = (Edge.id (b.left.app _ (g.left.app _ l))).edge := by
  have hπ := (hgW.isWeakEquivalence_precomp_lift hW hV f hf hgV b).bijective_mapπ₀
  have := hf.kanComplex_mapOver (g.left ≫ b.left)
  let M := mapOver b.left f.left
  let N := mapOver (g.left ≫ b.left) f.left
  let r : M ⟶ N := mapOver.precomp g.left rfl f.left
  let t : Δ[0] ⟶ N := mapOver.curry _ _ (fst _ _ ≫ τ) (by rw [Category.assoc, hτ])
  obtain ⟨z, hz⟩ := hπ.2 (π₀.mk (yonedaEquiv t))
  obtain ⟨m, rfl⟩ := π₀.mk_surjective z
  obtain ⟨γ⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq _ hz
  let τ' : T'.left ⟶ V.left :=
    lift (𝟙 _) (SSet.const m) ≫ mapOver.ev b.left f.left
  refine ⟨τ', by rw [Category.assoc, mapOver.ev_comp, lift_fst_assoc, Category.id_comp],
    fun l => ?_⟩
  let c : Δ[1] ⟶ N := yonedaEquiv.symm γ.edge
  let h : Δ[1] ⟶ V.left :=
    lift (SSet.const l) c ≫ mapOver.ev (g.left ≫ b.left) f.left
  have hc : ∀ (x : N _⦋0⦌) (i : Fin 2), N.δ i γ.edge = x →
      stdSimplex.δ i ≫ h =
        lift (SSet.const (X := Δ[0]) l) (SSet.const x) ≫ mapOver.ev _ f.left := fun x i hx => by
    rw [← Category.assoc, comp_lift, SSet.comp_const, stdSimplex.δ_comp_yonedaEquiv_symm, hx,
      yonedaEquiv_symm_zero]
  have hm : lift (SSet.const (X := Δ[0]) l) (SSet.const (r.app _ m)) ≫ mapOver.ev _ f.left =
      SSet.const (τ'.app _ (g.left.app _ l)) := by
    rw [← SSet.const_comp m r]
    simp only [r]
    rw [show lift (SSet.const (X := Δ[0]) l) (SSet.const m ≫ mapOver.precomp g.left rfl f.left) =
      lift (SSet.const l) (SSet.const m) ≫ (T.left ◁ mapOver.precomp g.left rfl f.left) from
      (lift_whiskerLeft _ _ _).symm, Category.assoc, mapOver.whiskerLeft_precomp_ev,
      lift_whiskerRight_assoc, SSet.const_comp, ← SSet.const_comp (g.left.app _ l) τ']
    simp only [τ', ← Category.assoc, comp_lift, Category.comp_id, SSet.comp_const]
  have ht : lift (SSet.const (X := Δ[0]) l) t ≫ mapOver.ev _ f.left =
      SSet.const (τ.app _ l) := by
    rw [show lift (SSet.const (X := Δ[0]) l) t = lift (SSet.const l) (𝟙 _) ≫ (T.left ◁ t) from
      by rw [lift_whiskerLeft, Category.id_comp], Category.assoc, mapOver.whiskerLeft_curry_ev,
      lift_fst_assoc, SSet.const_comp]
  refine ⟨Edge.mk (yonedaEquiv h) ?_ ?_, ?_⟩
  · rw [← yonedaEquiv.apply_symm_apply (τ'.app _ (g.left.app _ l)), yonedaEquiv_symm_zero,
      ← hm, ← hc _ 1 γ.src_eq]
    exact (stdSimplex.yonedaEquiv_δ_comp h 1).symm
  · rw [← yonedaEquiv.apply_symm_apply (τ.app _ l), yonedaEquiv_symm_zero, ← ht,
      ← yonedaEquiv.symm_apply_apply t, yonedaEquiv_symm_zero, ← hc _ 0 γ.tgt_eq]
    exact (stdSimplex.yonedaEquiv_δ_comp h 0).symm
  · show f.left.app _ (yonedaEquiv h) = _
    rw [← yonedaEquiv_comp, Category.assoc, mapOver.ev_comp, lift_fst_assoc, SSet.const_comp,
      Edge.id_edge]
    exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => W.left.map φ.op _) (Subsingleton.elim _ _)

end SSet

end
