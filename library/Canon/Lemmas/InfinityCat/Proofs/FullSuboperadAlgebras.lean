import Canon.Lemmas.ComplementaryLemmas.EnAlgebra.InitialAlgebras
import Canon.Lemmas.ComplementaryLemmas.ShvCat.Proofs.AlgebraFamilies
import Canon.Lemmas.InfinityCat.CoCartesianDegenerate
import Canon.Lemmas.Links2.InfinityCat.FullSuboperad

/-!
# Algebras in a full suboperad

The algebras over an ∞-operad in a full suboperad are the algebras in the whole ∞-operad whose
values at all colours belong to the colours that span the suboperad.

## Main results

* `InfinityCat.exists_iso_operadAlgebras_fullSuboperad`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Published2
open SSet hiding operadAlgebras fullSubcomplex

namespace InfinityCat

variable {O P : SSet.{u}} {p : O ⟶ NFin.{u}} {q : P ⟶ NFin.{u}} {D : Set (Color q)}

/-- A colour in the full suboperad that `D` spans belongs to `D`, if `D` is closed under
equivalence. -/
theorem Color.mem_of_mem_fullSuboperad [Quasicategory P]
    (hD : ∀ {c d : Color q} (g : Edge (X := (underlying q : SSet.{u})) c d), IsInvertibleEdge g →
      d ∈ D → c ∈ D) {c : Color q} (h : c.1 ∈ (fullSuboperad q D).obj (op ⦋0⦌)) : c ∈ D := by
  have hc : q.app _ c.1 = NFin.pt 1 := (vertex_mem_fibre_iff _ _ _).1 c.2
  have hρ : (NFin.rho.{u} 1 0).edge = NFin.{u}.σ 0 (NFin.pt 1) := by
    refine (congrArg (ComposableArrows.mk₁ (C := FinPtd.{u})) (funext fun j => ?_)).trans
      (nerve.σ₀_mk₀_eq (C := FinPtd.{u}) (FinPtd.of 1)).symm
    rw [Subsingleton.elim j 0]
    rfl
  refine (mem_fullSuboperad_iff_of_rho hD hc (c := fun _ => c) (e := fun _ => P.σ 0 c.1)
    fun i => ⟨δ_comp_σ_succ_apply (0 : Fin 1) _, δ_comp_σ_self_apply (0 : Fin 1) _, ?_,
      isCoCartesianEdge_σ_zero (D := FinPtd) (innerFibration_of_quasicategory_nerve _) _⟩).1 h 0
  rw [Subsingleton.elim i 0]
  exact (σ_naturality_apply q 0 c.1).trans ((congrArg _ hc).trans hρ.symm)

/-- A map of ∞-operads with values in `D` at all colours takes its values in the full suboperad that
`D` spans. -/
theorem IsOperadMap.app_mem_fullSuboperad (hp : IsInfinityOperad p) {F : O ⟶ P}
    (hF : IsOperadMap p q F) (h : ∀ c : Color p, ∃ d ∈ D, F.app _ c.1 = d.1) (x : O _⦋0⦌) :
    F.app _ x ∈ (fullSuboperad q D).obj (op ⦋0⦌) := by
  have hq (m : SimplexCategoryᵒᵖ) (y : O.obj m) : q.app m (F.app m y) = p.app m y :=
    congrArg (fun φ => φ.app m y) hF.1
  obtain ⟨⟨n⟩, hn⟩ := (nerveEquiv (C := FinPtd.{u})).symm.surjective (p.app _ x)
  refine vertex_mem_fullSuboperad_iff.2 ⟨n, (hq _ x).trans hn.symm, fun i => ?_⟩
  obtain ⟨e, h₁, h₂, h₃⟩ := hp.2.1 x _ (NFin.isInertEdge_rho n i)
    ((NFin.rho n i).src_eq.trans hn)
  obtain ⟨d, hd, hdc⟩ := h ⟨O.δ 0 e, (vertex_mem_fibre_iff _ _ _).2
    ((δ_naturality_apply p 0 e).trans ((congrArg _ h₂).trans (NFin.rho n i).tgt_eq))⟩
  refine ⟨d, hd, F.app _ e, ?_, ?_, (hq _ e).trans h₂,
    (hF.2 e ⟨h₂ ▸ NFin.isInertEdge_rho n i, h₃⟩).2⟩
  · rw [← δ_naturality_apply, h₁]
  · rw [← δ_naturality_apply, hdc]

/-- **Algebras in a full suboperad.**  Let `D` be a set of colours of `q` that is closed under
equivalence.  The algebras in the full suboperad that `D` spans are the algebras in the whole
∞-operad whose values at all colours belong to `D`. -/
theorem exists_iso_operadAlgebras_fullSuboperad (hp : IsInfinityOperad p) (hq : IsInfinityOperad q)
    (hD : ∀ {c d : Color q} (g : Edge (X := (underlying q : SSet.{u})) c d), IsInvertibleEdge g →
      d ∈ D → c ∈ D) :
    ∃ e : (operadAlgebras p ((fullSuboperad q D).ι ≫ q) : SSet.{u}) ≅
        (fullSubcomplex (operadAlgebras p q : SSet.{u}) {A | ∀ c : Color p, ∃ d ∈ D,
          ((homVertexEquiv O P).symm A.1).app _ c.1 = d.1} : SSet.{u}),
      e.hom ≫ (fullSubcomplex _ _).ι ≫ (operadAlgebras p q).ι =
        (operadAlgebras p ((fullSuboperad q D).ι ≫ q)).ι ≫
          (ihom O).map (fullSuboperad q D).ι := by
  have := hq.1
  set S := fullSuboperad q D
  set Y := operadAlgebras p (S.ι ≫ q)
  set Q : Set ((operadAlgebras p q : SSet.{u}) _⦋0⦌) := {A | ∀ c : Color p, ∃ d ∈ D,
    ((homVertexEquiv O P).symm A.1).app _ c.1 = d.1}
  have hY' (t : (Y : SSet.{u}) _⦋0⦌) : IsOperadMap p (S.ι ≫ q) ((homVertexEquiv O S).symm t.1) :=
    (vertex_mem_fullSubcomplex_iff _).1 t.2.2
  -- the algebras in the suboperad are algebras
  let F := MonoidalClosed.uncurry Y.ι ≫ S.ι
  have hFv (t : (Y : SSet.{u}) _⦋0⦌) : lift (𝟙 O) (SSet.const t) ≫ F =
      (homVertexEquiv O S).symm t.1 ≫ S.ι := by
    rw [← Category.assoc, ← homVertexEquiv_symm_app_eq_lift_comp_uncurry]
    rfl
  have hF : F ≫ q = fst O (Y : SSet.{u}) ≫ p :=
    (Category.assoc _ _ _).trans (ComplementaryLemmas.EnAlgebra.uncurry_algebras_comp (𝟙 (Y : SSet.{u})))
  have hFo (t : (Y : SSet.{u}) _⦋0⦌) : IsOperadMap p q (lift (𝟙 O) (SSet.const t) ≫ F) := by
    rw [hFv]
    refine ⟨(Category.assoc _ _ _).trans (hY' t).1, fun e he => ?_⟩
    obtain ⟨h₁, h₂⟩ := (hY' t).2 e he
    exact ⟨h₁, isCoCartesianEdge_of_fullSuboperad hq h₁ h₂⟩
  let f : (Y : SSet.{u}) ⟶ (operadAlgebras p q : SSet.{u}) :=
    Subcomplex.lift (MonoidalClosed.curry F)
      (ComplementaryLemmas.FamilyAlgebras.range_curry_le_operadAlgebras hF hFo)
  have hf : Subcomplex.range f ≤ fullSubcomplex _ Q := range_le_fullSubcomplex _ fun t c => by
    have h : (homVertexEquiv O P).symm ((MonoidalClosed.curry F).app _ t) =
        (homVertexEquiv O S).symm t.1 ≫ S.ι := (homVertexEquiv_symm_app_curry F t).trans (hFv t)
    let d : Color q := ⟨(((homVertexEquiv O S).symm t.1).app _ c.1).1,
      (vertex_mem_fibre_iff _ _ _).2 ((congrArg (fun φ => φ.app _ c.1) (hY' t).1).trans
        ((vertex_mem_fibre_iff _ _ _).1 c.2))⟩
    exact ⟨d, Color.mem_of_mem_fullSuboperad hD (c := d)
      (((homVertexEquiv O S).symm t.1).app _ c.1).2, congrArg (fun φ => φ.app _ c.1) h⟩
  -- the algebras with values in `D` are algebras in the suboperad
  let i := (fullSubcomplex (operadAlgebras p q : SSet.{u}) Q).ι ≫ (operadAlgebras p q).ι
  have hi' (A : (fullSubcomplex (operadAlgebras p q : SSet.{u}) Q : SSet.{u}) _⦋0⦌) :
      lift (𝟙 O) (SSet.const A) ≫ MonoidalClosed.uncurry i = (homVertexEquiv O P).symm A.1.1 :=
    (homVertexEquiv_symm_app_eq_lift_comp_uncurry i A).symm
  have hA (A : (fullSubcomplex (operadAlgebras p q : SSet.{u}) Q : SSet.{u}) _⦋0⦌) :
      IsOperadMap p q ((homVertexEquiv O P).symm A.1.1) :=
    (vertex_mem_fullSubcomplex_iff _).1 A.1.2.2
  have hi : Subcomplex.range (MonoidalClosed.uncurry i) ≤ S := range_le_fullSubcomplex _ fun x => by
    have h := (hA x.2).app_mem_fullSuboperad hp ((vertex_mem_fullSubcomplex_iff _).1 x.2.2) x.1
    have hx : (lift (𝟙 O) (SSet.const x.2)).app _ x.1 = x := Prod.ext rfl (const_app_zero x.2 x.1)
    rw [← hi', NatTrans.comp_app_apply, hx] at h
    exact (vertex_mem_fullSubcomplex_iff _).1 h
  let G := Subcomplex.lift (MonoidalClosed.uncurry i) hi
  have hG : G ≫ S.ι ≫ q = fst O _ ≫ p := by
    rw [← Category.assoc, Subcomplex.lift_ι]
    exact ComplementaryLemmas.EnAlgebra.uncurry_algebras_comp _
  have hGo (A : (fullSubcomplex (operadAlgebras p q : SSet.{u}) Q : SSet.{u}) _⦋0⦌) :
      IsOperadMap p (S.ι ≫ q) (lift (𝟙 O) (SSet.const A) ≫ G) := by
    have h : (lift (𝟙 O) (SSet.const A) ≫ G) ≫ S.ι = (homVertexEquiv O P).symm A.1.1 := by
      rw [Category.assoc, Subcomplex.lift_ι, hi']
    refine ⟨?_, fun e he => ?_⟩
    · rw [← Category.assoc, h]
      exact (hA A).1
    · have h' := (hA A).2 e he
      rw [← h] at h'
      exact ⟨h'.1, isCoCartesianEdge_fullSubcomplex_ι_comp q _ _ h'.2⟩
  let g : (fullSubcomplex (operadAlgebras p q : SSet.{u}) Q : SSet.{u}) ⟶ (Y : SSet.{u}) :=
    Subcomplex.lift (MonoidalClosed.curry G)
      (ComplementaryLemmas.FamilyAlgebras.range_curry_le_operadAlgebras hG hGo)
  have h₁ : Subcomplex.lift f hf ≫ i = Y.ι ≫ (ihom O).map S.ι := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (Subcomplex.lift_ι f hf)).trans
      ((Subcomplex.lift_ι _ _).trans ?_))
    rw [MonoidalClosed.curry_natural_right, MonoidalClosed.curry_uncurry]
  have h₂ : g ≫ Y.ι ≫ (ihom O).map S.ι = i := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (Subcomplex.lift_ι _ _)).trans ?_)
    rw [← MonoidalClosed.curry_natural_right, Subcomplex.lift_ι, MonoidalClosed.curry_uncurry]
  have : Mono i := mono_comp _ _
  have : Mono (Y.ι ≫ (ihom O).map S.ι) := mono_comp _ _
  refine ⟨⟨Subcomplex.lift f hf, g, ?_, ?_⟩, h₁⟩
  · rw [← cancel_mono (Y.ι ≫ (ihom O).map S.ι), Category.assoc, h₂, h₁, Category.id_comp]
  · rw [← cancel_mono i, Category.assoc, h₁, h₂, Category.id_comp]

end InfinityCat
