import Canon.Lemmas.Lie.TwistedRMatrix.CoxeterFrame
import Canon.Lemmas.Lie.TwistedRMatrix.CoxeterTriple

/-!
# The triple of a family of operators

The simple weights whose vectors have a nonzero partner, and those of the partners, form a triple of
the Coxeter automorphism. It preserves the products as the weights form pairs, and it is nilpotent
as the family is unipotent on `one`.

## Main results

* `FurtherNotions.IsCoxeterFrame.exists_triple`: the triple.
-/

noncomputable section

open Module Module.End Complex LieAlgebra LieAlgebra.BelavinDrinfeld

namespace FurtherNotions

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]
  {B : LinearMap.BilinForm ℂ g} {A C : g ≃ₗ⁅ℂ⁆ g} {N M : ℕ}
  {F : ℤ → Module.End ℂ g} {h : LieSubalgebra ℂ g} {f : g × ℤ →+ ℚ} {x : g}
  {hC : IsCoxeterAutomorphism C M h} {q : simpleWeights hC → g × ℤ} {e : simpleWeights hC → g}

/-- Simple weights of the family with vectors, for the labels of its Coxeter automorphism. -/
structure IsSimpleFrame (A : g ≃ₗ⁅ℂ⁆ g) (N : ℕ) (f : g × ℤ →+ ℚ) (q : simpleWeights hC → g × ℤ)
    (e : simpleWeights hC → g) : Prop where
  isSimpleWeight : ∀ γ, IsSimpleWeight (coxeterDegree A N) h f (q γ)
  killingForm_eq : ∀ γ, ∀ k : h, killingForm ℂ g (q γ).1 k = γ.1 k
  space_eq : ∀ γ, coxeterWeightSpace C M h 1 γ.1 = loopWeight (coxeterDegree A N) h (q γ).1 (q γ).2
  mem : ∀ γ, e γ ∈ loopWeight (coxeterDegree A N) h (q γ).1 (q γ).2
  ne_zero : ∀ γ, e γ ≠ 0

namespace IsCoxeterFrame

variable (hS : IsCoxeterFrame A C N M F h f x)
include hS

/-- The simple weights and vectors exist. -/
theorem exists_isSimpleFrame : ∃ (q : simpleWeights hS.coxeter → g × ℤ)
    (e : simpleWeights hS.coxeter → g), IsSimpleFrame A N f q e := by
  choose q hq hqγ hqW using hS.exists_isSimpleWeight
  choose e he he0 using fun γ ↦ (hq γ).2.1.1.exists_mem
  exact ⟨q, e, hq, hqγ, hqW, he, he0⟩

variable (hq : IsSimpleFrame A N f q e)
include hq

/-- Every simple weight is one of the frame. -/
theorem exists_eq {p : g × ℤ} (hp : IsSimpleWeight (coxeterDegree A N) h f p) : ∃ γ, q γ = p := by
  obtain ⟨γ, hγ⟩ := hS.exists_simpleWeights hp
  exact ⟨γ, hS.eq_of_fst_eq (hq.isSimpleWeight γ) hp (hS.order.order.torus.eq_of_forall_killingForm
    (hq.isSimpleWeight γ).2.1.1.1 hp.2.1.1.1 fun z hz ↦
      (hq.killingForm_eq γ ⟨z, hz⟩).trans (hγ ⟨z, hz⟩).symm)⟩

/-- The partner of a vector of the frame. -/
theorem exists_partner (γ : simpleWeights hC) :
    IsLoopPair (coxeterDegree A N) F (q γ).2 (e γ) 0 ∨ ∃ δ, (q δ).2 = (q γ).2 ∧
      IsLoopPair (coxeterDegree A N) F 0 (q γ).1 (q δ).1 ∧
        ∃ v ∈ loopWeight (coxeterDegree A N) h (q δ).1 (q δ).2, v ≠ 0 ∧
          v ∈ loopOne (coxeterDegree A N) F (q γ).2 ∧
          IsLoopPair (coxeterDegree A N) F (q γ).2 (e γ) v := by
  obtain ⟨v, hv, hp, h0⟩ :=
    hS.order.exists_partner (hq.isSimpleWeight γ).1 (hq.isSimpleWeight γ).2.1 (hq.mem γ)
  by_cases hv0 : v = 0
  · exact Or.inl (hv0 ▸ hp)
  obtain ⟨s, hs, hs0, hsf, hvs, hp0⟩ := h0.resolve_left hv0
  obtain ⟨δ, hδ⟩ := hS.exists_eq hq
    (hS.order.isSimpleWeight_partner (hq.isSimpleWeight γ) (hq.mem γ) hp hs hs0 hsf hvs hv0)
  exact Or.inr ⟨δ, by rw [hδ], by rwa [hδ], v, by rwa [hδ], hv0, hv, hp⟩

/-- The form on the dual of the torus is a multiple of the Killing form on the elements that
represent the labels. -/
theorem dualForm_eq (hB : B.Nondegenerate) (hB_inv : B.lieInvariant g) {c : ℂ} (hc : c ≠ 0)
    (hBκ : ∀ x y, B x y = c * killingForm ℂ g x y) (γ δ : simpleWeights hC) :
    h.dualForm B γ.1 δ.1 = c⁻¹ * killingForm ℂ g (q γ).1 (q δ).1 :=
  hS.coxeter.dualForm_eq hB hB_inv (fun γ ↦ (hq.isSimpleWeight γ).2.1.1.1) hq.killingForm_eq hc
    hBκ γ δ

/-- The labels with a nonzero partner and the labels of their partners form a triple. -/
theorem exists_triple (hB : B.Nondegenerate) (hB_inv : B.lieInvariant g) :
    ∃ (T : BelavinDrinfeldTriple (h.dualForm B) ((↑) : simpleWeights hC → Dual ℂ h))
      (y : T.source → g), (∀ γ : T.source, (q (T.map γ)).2 = (q γ).2 ∧
        IsLoopPair (coxeterDegree A N) F 0 (q γ).1 (q (T.map γ)).1 ∧ y γ ≠ 0 ∧
        y γ ∈ loopWeight (coxeterDegree A N) h (q (T.map γ)).1 (q (T.map γ)).2 ∧
        IsLoopPair (coxeterDegree A N) F (q γ).2 (e γ) (y γ)) ∧
      ∀ γ ∉ T.source, IsLoopPair (coxeterDegree A N) F (q γ).2 (e γ) 0 := by
  classical
  have hV := hS.order.order.torus
  have hF := hS.order.cayley
  have hinj : Function.Injective q := fun γ δ h ↦ Subtype.ext (LinearMap.ext fun k ↦ by
    rw [← hq.killingForm_eq, ← hq.killingForm_eq, h])
  have := hS.coxeter.finite_simpleWeights
  have := Fintype.ofFinite (simpleWeights hC)
  let R : simpleWeights hC → simpleWeights hC → Prop := fun γ δ ↦ (q δ).2 = (q γ).2 ∧
    IsLoopPair (coxeterDegree A N) F 0 (q γ).1 (q δ).1 ∧
      ∃ v ∈ loopWeight (coxeterDegree A N) h (q δ).1 (q δ).2, v ≠ 0 ∧
        v ∈ loopOne (coxeterDegree A N) F (q γ).2 ∧
        IsLoopPair (coxeterDegree A N) F (q γ).2 (e γ) v
  have huniq : ∀ {γ δ γ' δ'}, R γ δ → R γ' δ' → (γ = γ' ↔ δ = δ') := by
    intro γ δ γ' δ' h1 h2
    have hw : ∀ γ, IsLoopWeight (coxeterDegree A N) h (q γ).1 (q γ).2 := fun γ ↦
      (hq.isSimpleWeight γ).2.1.1
    constructor <;> intro he <;> subst he
    · exact hinj (hS.eq_of_fst_eq (hq.isSimpleWeight _) (hq.isSimpleWeight _)
        (hV.eq_of_isLoopPair hF (hw _) (hw _) h1.2.1 h2.2.1))
    · refine hinj (hS.eq_of_fst_eq (hq.isSimpleWeight _) (hq.isSimpleWeight _)
        (hV.reverse.eq_of_isLoopPair hF.dual (m := -(q γ).2) (n := -(q γ').2) ?_ ?_
          (IsLoopPair.dual_iff.2 h1.2.1) (IsLoopPair.dual_iff.2 h2.2.1)))
      · change IsLoopWeight (coxeterDegree A N) h (q γ).1 (- -(q γ).2)
        rw [neg_neg]
        exact hw γ
      · change IsLoopWeight (coxeterDegree A N) h (q γ').1 (- -(q γ').2)
        rw [neg_neg]
        exact hw γ'
  let S : Finset (simpleWeights hC) := Finset.univ.filter fun γ ↦ ∃ δ, R γ δ
  have hS' : ∀ γ : S, ∃ δ, R γ δ := fun γ ↦ (Finset.mem_filter.1 γ.2).2
  choose p hp using hS'
  let S' : Finset (simpleWeights hC) := Finset.univ.image p
  let p' : S → S' := fun γ ↦ ⟨p γ, Finset.mem_image_of_mem p (Finset.mem_univ γ)⟩
  have hbij : Function.Bijective p' :=
    ⟨fun γ δ h ↦ Subtype.ext ((huniq (hp γ) (hp δ)).2 (congrArg Subtype.val h)), fun ⟨δ, hδ⟩ ↦ by
      obtain ⟨γ, -, rfl⟩ := Finset.mem_image.1 hδ
      exact ⟨γ, rfl⟩⟩
  choose y hy hy0 hy1 hey using fun γ : S ↦ (hp γ).2.2
  -- every orbit leaves the first set
  have hnil : ∀ γ : S, ∃ (k : ℕ) (c : Fin (k + 1) → S), c 0 = γ ∧
      (∀ j : Fin k, (p (c j.castSucc) : simpleWeights hC) = c j.succ) ∧
        (p (c (Fin.last k)) : simpleWeights hC) ∉ S := by
    intro γ
    by_contra hbad
    let bad : S → Prop := fun δ ↦ ¬∃ (k : ℕ) (c : Fin (k + 1) → S), c 0 = δ ∧
      (∀ j : Fin k, (p (c j.castSucc) : simpleWeights hC) = c j.succ) ∧
        (p (c (Fin.last k)) : simpleWeights hC) ∉ S
    have hstep : ∀ δ, bad δ → ∃ h : p δ ∈ S, bad ⟨p δ, h⟩ := by
      intro δ hδ
      have h : p δ ∈ S := by
        by_contra h
        exact hδ ⟨0, fun _ ↦ δ, rfl, fun j ↦ j.elim0, h⟩
      refine ⟨h, ?_⟩
      rintro ⟨k, c, hc0, hc, hl⟩
      refine hδ ⟨k + 1, Fin.cons δ c, rfl, fun j ↦ ?_, by simpa [← Fin.succ_last] using hl⟩
      induction j using Fin.cases with
      | zero => simp [hc0]
      | succ i => simpa [Fin.castSucc_succ] using hc i
    set n := (q γ).2 with hn
    have hmem : ∀ δ, (q δ).2 = n → ∀ w ∈ loopWeight (coxeterDegree A N) h (q δ).1 (q δ).2,
        w ∈ loopOne (coxeterDegree A N) F n := fun δ hδ w hw ↦ by
      rw [← hδ]
      exact ((hS.order.isUpperWeight_iff _ _ (hq.isSimpleWeight δ).2.1.1 (hq.isSimpleWeight δ).1).2
        (hq.isSimpleWeight δ).2.1.2).le_one hw
    have hkey : ∀ k : ℕ, ∃ δ : S, bad δ ∧ (q δ).2 = n ∧ ∃ a : ℂ, a ≠ 0 ∧
        ∃ z ∈ loopOne (coxeterDegree A N) F n, ((F n - 1) ^ k) z = a • e δ := by
      intro k
      induction k with
      | zero => exact ⟨γ, hbad, rfl, 1, one_ne_zero, e γ, hmem γ rfl _ (hq.mem γ), by simp⟩
      | succ k ih =>
        obtain ⟨δ, hδ, hδn, a, ha, z, hz, hzk⟩ := ih
        obtain ⟨hpS, hbad'⟩ := hstep δ hδ
        obtain ⟨z', hz', rfl⟩ := hF.exists_map_eq_of_mem_one hz
        obtain ⟨b, hb⟩ := hV.exists_eq_smul (hq.isSimpleWeight (p δ)).2.1.1.1
          (hq.isSimpleWeight (p δ)).1 (hq.mem (p δ)) (hq.ne_zero (p δ)) (hy δ)
        have hb0 : b ≠ 0 := by
          rintro rfl
          exact hy0 δ (by rw [hb, zero_smul])
        refine ⟨⟨p δ, hpS⟩, hbad', (hp δ).1.trans hδn, a * b, mul_ne_zero ha hb0, z', hz', ?_⟩
        have hpow : ∀ i : ℕ, ((F n - 1) ^ i) z' ∈ loopOne (coxeterDegree A N) F n := by
          intro i
          induction i with
          | zero => exact hz'
          | succ i ihi =>
            rw [pow_succ', Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply]
            exact sub_mem (hF.map_mem_eigen ihi) ihi
        have hcomm : F n (((F n - 1) ^ k) z') = a • e δ := by
          rw [← Module.End.mul_apply,
            ((Commute.refl (F n)).sub_right (Commute.one_right _) |>.pow_right k).eq,
            Module.End.mul_apply, hzk]
        have hpair : IsLoopPair (coxeterDegree A N) F n (a • e δ) (((F n - 1) ^ (k + 1)) z') := by
          rw [pow_succ', Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply, hcomm,
            IsLoopPair, sub_sub_cancel]
          exact ⟨(hpow k).1, hcomm⟩
        rw [mul_smul, ← hb]
        exact IsLoopPair.unique (hpow _) (Submodule.smul_mem _ a (hδn ▸ hy1 δ)) hpair
          ((hδn ▸ hey δ).smul a)
    obtain ⟨δ, -, -, a, ha, z, hz, hzk⟩ := hkey (finrank ℂ g)
    have h1 := hz.2
    rw [maxGenEigenspace_eq_genEigenspace_finrank, SetLike.mem_coe, mem_genEigenspace_nat,
      LinearMap.mem_ker, one_smul, hzk] at h1
    exact smul_ne_zero ha (hq.ne_zero δ) h1
  obtain ⟨c, hc, hBκ⟩ := IsSimple.exists_eq_mul_killingForm hB hB_inv
  refine ⟨⟨S, S', Equiv.ofBijective p' hbij, fun γ δ ↦ ?_, hnil⟩, y,
    fun γ ↦ ⟨(hp γ).1, (hp γ).2.1, hy0 γ, hy γ, hey γ⟩, fun γ hγ ↦ ?_⟩
  · change h.dualForm B (p γ).1 (p δ).1 = h.dualForm B γ.1.1 δ.1.1
    rw [hS.dualForm_eq hq hB hB_inv hc hBκ, hS.dualForm_eq hq hB hB_inv hc hBκ,
      (hp γ).2.1.form hF (by rw [neg_zero]; exact (hp δ).2.1)]
  · refine (hS.exists_partner hq γ).resolve_right fun h1 ↦ hγ ?_
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩

end IsCoxeterFrame

end FurtherNotions
