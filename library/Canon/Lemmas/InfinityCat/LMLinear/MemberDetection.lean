import Canon.Lemmas.ComplementaryLemmas.UnitObject.Collapse
import Canon.Lemmas.InfinityCat.CoCartesianEdgeComp

/-!
# CoCartesian edges are detected on the members of their target

Let `p : C ⟶ O` be a coCartesian fibration of infinity-operads.  An edge of `C` is `p`-coCartesian
if its composites with inert edges to the members of its target are.

## Main results

* `InfinityCat.LMLinear.isCoCartesianEdge_of_members`: this criterion.
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open FurtherTheory.InertLifts ComplementaryLemmas.UnitObject

namespace InfinityCat.LMLinear

variable {C O : SSet.{u}} {pO : O ⟶ finPointedNerve.{u}} {p : C ⟶ O}

/-- **CoCartesian edges are detected on the members of their target.** -/
theorem isCoCartesianEdge_of_members [Quasicategory O] (hp : IsCoCartesianFibration p)
    (hC : SSet.IsInfinityOperad (p ≫ pO))
    (hin : ∀ e, IsInertOver (p ≫ pO) e → IsInertOver pO (p.app _ e)) {t : C _⦋1⦌} {n : ℕ}
    (hn : (p ≫ pO).app _ (C.δ 0 t) = finStarVertex n) (A : Fin n → C _⦋2⦌)
    (hA₂ : ∀ i, C.δ 2 (A i) = t) (hA₀ : ∀ i, IsCocartesianEdge (p ≫ pO) (C.δ 0 (A i)))
    (hA : ∀ i, (p ≫ pO).app _ (C.δ 0 (A i)) = finStarEdge (FinPointed.proj n i))
    (hA₁ : ∀ i, IsCoCartesianEdge p (C.δ 1 (A i))) : IsCoCartesianEdge p t := by
  have := SSet.quasicategory_of_innerFibrations_finPointedNerve _ hC.1
  have hi : InnerFibration p := hp.1
  obtain ⟨g, hg₁, hpg, hg⟩ := hp.2 (C.δ 1 t) (p.app _ t) (SSet.δ_naturality_apply p 1 t).symm
  obtain ⟨H, hH₂, hH₁, hpH⟩ := hg.exists_two_simplex t hg₁.symm
    (O.σ 1 (p.app _ t)) ((SSet.δ_comp_σ_succ_apply (S := O) 1 _).trans hpg.symm)
    (SSet.δ_comp_σ_self_apply (S := O) 1 _)
  let h := C.δ 0 H
  have hh₀ : C.δ 0 h = C.δ 0 t := (δ_comp_δ_self_apply (S := C) (i := (0 : Fin 2)) H).trans
    (congrArg (C.δ 0) hH₁)
  have hh₁ : C.δ 1 h = C.δ 0 g := (δ_comp_δ_apply (S := C) (i := (0 : Fin 2)) (j := (1 : Fin 2))
    (Fin.zero_le _) H).symm.trans (congrArg (C.δ 0) hH₂)
  have hph : p.app _ h = O.σ 0 (p.app _ (C.δ 0 h)) :=
    (SSet.δ_naturality_apply p 0 H).trans ((congrArg (O.δ 0) hpH).trans
      ((SSet.δ_comp_σ_of_le_apply (S := O) (i := 0) (j := 0) le_rfl _).trans (congrArg (O.σ 0)
        ((SSet.δ_naturality_apply p 0 t).symm.trans (congrArg _ hh₀.symm)))))
  let g' : SSet.Edge (C.δ 1 t) (C.δ 0 g) := SSet.Edge.mk g hg₁ rfl
  let h' : SSet.Edge (C.δ 0 g) (C.δ 0 t) := SSet.Edge.mk h hh₁ hh₀
  let t' : SSet.Edge (C.δ 1 t) (C.δ 0 t) := SSet.Edge.mk t rfl rfl
  have hgh : edgeClass g' ≫ edgeClass h' = edgeClass t' :=
    (TwoCells.nonempty_compStruct_iff g' h' t').1 ⟨SSet.Edge.CompStruct.mk H hH₂ rfl hH₁⟩
  have hs (i) : C.δ 1 (C.δ 0 (A i)) = C.δ 0 t :=
    (δ_comp_δ_apply (S := C) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le _) (A i)).symm.trans
      (congrArg (C.δ 0) (hA₂ i))
  choose V hV₂ hV₀ hpV using fun i => ComplementaryLemmas.UnitObject.exists_triangle_over
    (p := p) ((hs i).trans hh₀.symm) hph
  -- the composites of the comparison with the inert edges
  have hd (i) : C.δ 1 (C.δ 1 (V i)) = C.δ 0 g :=
    (δ_comp_δ_self_apply (S := C) (i := (1 : Fin 2)) (V i)).trans
      ((congrArg (C.δ 1) (hV₂ i)).trans hh₁)
  have hpd (i) : p.app _ (C.δ 1 (V i)) = p.app _ (C.δ 0 (A i)) :=
    (SSet.δ_naturality_apply p 1 (V i)).trans ((congrArg (O.δ 1) (hpV i)).trans
      (SSet.δ_comp_σ_succ_apply (S := O) 0 _))
  have hdc (i) : IsCoCartesianEdge (p ≫ pO) (C.δ 1 (V i)) := by
    let a : SSet.Edge (C.δ 0 t) (C.δ 0 (C.δ 0 (A i))) := SSet.Edge.mk (C.δ 0 (A i)) (hs i) rfl
    let a' : SSet.Edge (C.δ 0 g) (C.δ 0 (C.δ 0 (A i))) := SSet.Edge.mk (C.δ 1 (V i)) (hd i)
      ((δ_comp_δ_self_apply (S := C) (i := (0 : Fin 2)) (V i)).symm.trans
        (congrArg (C.δ 0) (hV₀ i)))
    let d : SSet.Edge (C.δ 1 t) (C.δ 0 (C.δ 0 (A i))) := SSet.Edge.mk (C.δ 1 (A i))
      ((δ_comp_δ_self_apply (S := C) (i := (1 : Fin 2)) (A i)).trans (congrArg (C.δ 1) (hA₂ i)))
      (δ_comp_δ_self_apply (S := C) (i := (0 : Fin 2)) (A i)).symm
    have h₁ : edgeClass h' ≫ edgeClass a = edgeClass a' :=
      (TwoCells.nonempty_compStruct_iff h' a a').1 ⟨SSet.Edge.CompStruct.mk (V i) (hV₂ i) (hV₀ i) rfl⟩
    have h₂ : edgeClass t' ≫ edgeClass a = edgeClass d :=
      (TwoCells.nonempty_compStruct_iff t' a d).1 ⟨SSet.Edge.CompStruct.mk (A i) (hA₂ i) rfl rfl⟩
    refine IsCoCartesianEdge.comp_of_app (isCoCartesianEdge_of_comp hi (f := g') (g := a') (k := d)
      (by rw [← h₁, ← Category.assoc, hgh, h₂]) hg (hA₁ i)) ?_
    rw [hpd]
    refine (isCocartesianEdge_iff _ _).1 (hin _ ⟨?_, hA₀ i⟩).2
    rw [hA]
    exact FinPointed.inert_proj n i
  have hP : IsRelativeProduct (p ≫ pO) (C.δ 0 h) fun i => C.δ 0 (A i) := by
    rw [hh₀]
    exact hC.2.2.1 n _ _ hn fun i => ⟨hs i, hA i, hA₀ i⟩
  have hqh : (p ≫ pO).app _ h = finPointedNerve.σ 0 ((p ≫ pO).app _ (C.δ 0 h)) :=
    (congrArg (pO.app _) hph).trans (SSet.σ_naturality_apply pO 0 _)
  have hP' : IsRelativeProduct (p ≫ pO) (C.δ 1 h) fun i => C.δ 1 (V i) := by
    refine hC.2.2.1 n _ _ ?_ fun i => ⟨(hd i).trans hh₁.symm,
      (congrArg (pO.app _) (hpd i)).trans (hA i), (isCocartesianEdge_iff _ _).2 (hdc i)⟩
    rw [SSet.δ_naturality_apply, hqh, hh₀, hn]
    exact SSet.δ_comp_σ_succ_apply (S := finPointedNerve) 0 _
  have hinv : C.IsInvertibleEdge h'.edge := isInvertibleEdge_of_components hP hP'
    (fun i => (hs i).trans hh₀.symm) hqh V hV₂ hV₀ (fun _ => rfl) fun i =>
      (congrArg (pO.app _) (hpV i)).trans (SSet.σ_naturality_apply pO 0 _)
  exact isCoCartesianEdge_comp hi hgh hg (isCoCartesianEdge_of_isInvertibleEdge hi h' hinv)

end InfinityCat.LMLinear
