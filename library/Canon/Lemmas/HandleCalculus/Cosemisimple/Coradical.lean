/-
A coalgebra is cosemisimple exactly when its coradical is everything.
-/
import Canon.Lemmas.HandleCalculus.Cosemisimple
import Canon.RingTheory.Coalgebra.Semisimple
import Mathlib.LinearAlgebra.Finsupp.Span

/-!
# Cosemisimple coalgebras and the coradical

The different simple subcoalgebras of a coalgebra of any dimension are independent: a form that
is the counit on one and zero on the others cuts its component out of every element.

* `HandleCalculus.Coalg.isCosemisimple_iff_coradical_eq_top`: a coalgebra is cosemisimple iff
  its coradical is everything.
-/
open TensorProduct Coalgebra

noncomputable section

namespace HandleCalculus.Coalg

variable {k C : Type*} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]

/-- Forms which agree on a subcoalgebra act alike on it. -/
theorem hitL_congr {D : Submodule k C} (hD : D.IsSubcoalgebra) {f g : Hopf.Dual k C}
    (h : ∀ d ∈ D, f d = g d) {d : C} (hd : d ∈ D) : hitL f d = hitL g d := by
  have hle : Submodule.map₂ (TensorProduct.mk k C C) D D ≤ LinearMap.eqLocus
      ((TensorProduct.rid k C).toLinearMap ∘ₗ (Hopf.Dual.linearEquiv k C f).lTensor C)
      ((TensorProduct.rid k C).toLinearMap ∘ₗ (Hopf.Dual.linearEquiv k C g).lTensor C) :=
    Submodule.map₂_le.mpr fun y _ z hz => by simp [h z hz]
  exact hle (hD d hd)

/-- A simple subcoalgebra meets the sum of finitely many others only in zero. -/
theorem disjoint_finset_sup (t : Finset (Submodule k C))
    (ht : ∀ D ∈ t, D.IsSimpleSubcoalgebra) :
    ∀ E : Submodule k C, E.IsSimpleSubcoalgebra → E ∉ t → Disjoint E (t.sup id) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert D t hDt ih =>
    intro E hE hEt
    have ht' : ∀ F ∈ t, F.IsSimpleSubcoalgebra := fun F hF => ht F (Finset.mem_insert_of_mem hF)
    have hD := ht D (Finset.mem_insert_self _ _)
    have hDR : Disjoint D (t.sup id) := ih ht' D hD hDt
    have hER : Disjoint E (t.sup id) := ih ht' E hE fun h => hEt (Finset.mem_insert_of_mem h)
    obtain ⟨Q, hQ, hQc⟩ := hDR.symm.exists_isCompl
    let φ : Hopf.Dual k C := (Hopf.Dual.linearEquiv k C).symm
      ((counit (R := k) (A := C)) ∘ₗ D.subtype ∘ₗ D.projectionOnto Q hQc.symm)
    have hφD : ∀ d ∈ D, φ d = (1 : Hopf.Dual k C) d := fun d hd => by
      show counit ((D.projectionOnto Q hQc.symm d : D) : C) = _
      rw [show d = ((⟨d, hd⟩ : D) : C) from rfl, Submodule.projectionOnto_apply_left]
      rfl
    have hφQ : ∀ q ∈ Q, φ q = (0 : Hopf.Dual k C) q := fun q hq => by
      show counit ((D.projectionOnto Q hQc.symm q : D) : C) = _
      rw [Submodule.projectionOnto_apply_eq_zero_iff _ |>.2 hq]
      simp
    have hz : ∀ q : C, hitL (0 : Hopf.Dual k C) q = 0 := fun q =>
      eq_of_apply_eq fun a => by rw [apply_hitL, mul_zero, map_zero]; rfl
    have hR : t.sup id ≤ LinearMap.ker (hitL φ) := Finset.sup_le fun F hF q hq => by
      rw [LinearMap.mem_ker, hitL_congr (ht' F hF).isSubcoalgebra
        (fun d hd => hφQ d (hQ ((Finset.le_sup hF : id F ≤ t.sup id) hd))) hq, hz]
    rw [Finset.sup_insert, id_eq, Submodule.disjoint_def]
    intro x hxE hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    have hval : hitL φ (a + b) = a := by
      rw [map_add, LinearMap.mem_ker.1 (hR hb), add_zero,
        hitL_congr hD.isSubcoalgebra hφD ha, hitL_one]
    have haE : a ∈ E := hval ▸ (isStable_of_isSubcoalgebra hE.isSubcoalgebra φ _ hxE).1
    have hDE : Disjoint D E := by
      have hs : (D ⊓ E).IsSubcoalgebra := isSubcoalgebra_of_isStable fun f y hy =>
        ⟨⟨(isStable_of_isSubcoalgebra hD.isSubcoalgebra f y hy.1).1,
            (isStable_of_isSubcoalgebra hE.isSubcoalgebra f y hy.2).1⟩,
          ⟨(isStable_of_isSubcoalgebra hD.isSubcoalgebra f y hy.1).2,
            (isStable_of_isSubcoalgebra hE.isSubcoalgebra f y hy.2).2⟩⟩
      refine disjoint_iff.2 ((hD.eq_bot_or_eq _ inf_le_left hs).resolve_right fun h => hEt ?_)
      rw [← (hE.eq_bot_or_eq D (inf_eq_left.1 h) hD.isSubcoalgebra).resolve_left hD.ne_bot]
      exact Finset.mem_insert_self _ _
    obtain rfl : a = 0 := (Submodule.disjoint_def.1 hDE) a ha haE
    rw [zero_add] at hxE ⊢
    exact (Submodule.disjoint_def.1 hER) b hxE hb

/-- A coalgebra is cosemisimple iff its coradical is everything. -/
theorem isCosemisimple_iff_coradical_eq_top :
    Coalgebra.IsCosemisimple k C ↔ Coalgebra.coradical k C = ⊤ := by
  classical
  constructor
  · rintro ⟨S, hS, -, htop⟩
    exact eq_top_iff.2 (htop ▸ sSup_le fun D hD => le_iSup₂ (f := fun D _ => D) D (hS D hD))
  · intro h
    refine ⟨{D | D.IsSimpleSubcoalgebra}, fun _ h => h, fun E hE => ?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro x hxE hx
      obtain ⟨s, hs, hxs⟩ := Submodule.mem_sSup_iff_exists_finset.1 hx
      refine (Submodule.disjoint_def.1 (disjoint_finset_sup s (fun D hD => (hs hD).1) E hE
        fun hEs => (hs hEs).2 rfl)) x hxE ?_
      rwa [Finset.sup_eq_iSup]
    · rw [sSup_eq_iSup, ← h]
      rfl

end HandleCalculus.Coalg

end
