/-
Maps of homology given by bijections of bases.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.HomologyExact
import Mathlib.Algebra.DirectSum.Module

/-!
# Bijections of bases and finite decompositions

A bijection of bases that carries `U` and the differential of one free complex to those of
another gives an isomorphism of homologies over the polynomials, which carries the pieces of a
grading to those of a grading with a constant difference.  A finite partition of the basis that
both maps respect splits the homology.

## Main results

* `KnotFloer.SurgeryFormula.exists_equiv_of_basisEquiv`: the isomorphism, on cycles.
* `KnotFloer.SurgeryFormula.exists_gradedEquiv_of_basisEquiv`,
  `KnotFloer.SurgeryFormula.hasRelativelyGradedEquiv_of_basisEquiv`: it respects shifted gradings.
* `KnotFloer.SurgeryFormula.nonempty_homology_partition`: the splitting along a partition.
* `KnotFloer.SurgeryFormula.hasRelativelyGradedEquiv_symm`,
  `KnotFloer.SurgeryFormula.hasRelativelyGradedEquiv_trans`: isomorphisms of relatively graded
  modules compose.
-/

noncomputable section

open scoped DirectSum Polynomial

namespace KnotFloer.SurgeryFormula

open Finsupp HeegaardFloer HeegaardFloer.PolynomialHomology

section Graded

variable {R V W Z : Type*} [CommRing R] [AddCommGroup V] [Module R[X] V] [AddCommGroup W]
  [Module R[X] W] [AddCommGroup Z] [Module R[X] Z] {P : ℤ → AddSubgroup V}
  {Q : ℤ → AddSubgroup W} {T : ℤ → AddSubgroup Z}

/-- The inverse of an isomorphism of relatively graded modules is one. -/
theorem hasRelativelyGradedEquiv_symm (h : HasRelativelyGradedEquiv (R := R) P Q) :
    HasRelativelyGradedEquiv (R := R) Q P := by
  obtain ⟨φ, c, h⟩ := h
  refine ⟨φ.symm, -c, fun k x => ?_⟩
  have := h (k + -c) (φ.symm x)
  rw [LinearEquiv.apply_symm_apply, neg_add_cancel_right] at this
  exact this.symm

/-- A composite of isomorphisms of relatively graded modules is one. -/
theorem hasRelativelyGradedEquiv_trans (h : HasRelativelyGradedEquiv (R := R) P Q)
    (h' : HasRelativelyGradedEquiv (R := R) Q T) : HasRelativelyGradedEquiv (R := R) P T := by
  obtain ⟨φ, c, h⟩ := h
  obtain ⟨ψ, d, h'⟩ := h'
  refine ⟨φ.trans ψ, c + d, fun k x => (h k x).trans ?_⟩
  rw [← add_assoc]
  exact h' (k + c) (φ x)

end Graded

section BasisEquiv

variable {R : Type*} [CommRing R] {B B' : Type*} {U δ : Module.End R (B →₀ R)}
  {U' δ' : Module.End R (B' →₀ R)}

/-- A bijection of bases carrying `U` and `δ` to `U'` and `δ'` gives an isomorphism of the
homologies that sends the class of a cycle to that of its image. -/
theorem exists_equiv_of_basisEquiv (h : Commute U δ) (h' : Commute U' δ') (f : B ≃ B')
    (hU : ∀ v, mapDomain f (U v) = U' (mapDomain f v))
    (hδ : ∀ v, mapDomain f (δ v) = δ' (mapDomain f v)) :
    ∃ Φ : polynomialHomology U δ ≃ₗ[R[X]] polynomialHomology U' δ',
      ∀ v hv, Φ (cycleClass h v hv) =
        cycleClass h' (mapDomain f v) (by rw [← hδ, hv, mapDomain_zero]) := by
  let F : (B →₀ R) ≃ₗ[R] (B' →₀ R) := Finsupp.domLCongr f
  have hF : ∀ v, F v = mapDomain f v := fun v => equivMapDomain_eq_mapDomain f v
  have hδ' : ∀ v, F.symm (δ' v) = δ (F.symm v) := fun v => F.injective (by
    rw [F.apply_symm_apply, hF, hδ, ← hF, F.apply_symm_apply])
  have hU' : ∀ v, F.symm (U' v) = U (F.symm v) := fun v => F.injective (by
    rw [F.apply_symm_apply, hF, hU, ← hF, F.apply_symm_apply])
  obtain ⟨Φ, hΦ⟩ := FloerAnalysis.PolynomialHomology.exists_map h h' F.toLinearMap
    (fun v hv => by rw [LinearEquiv.coe_coe, hF, ← hδ, hv, mapDomain_zero])
    (fun v => ⟨F v, by rw [LinearEquiv.coe_coe, hF, hF, hδ]⟩)
    (fun v _ => by simp only [LinearEquiv.coe_coe, hF, hU, sub_self, zero_mem])
  obtain ⟨Ψ, hΨ⟩ := FloerAnalysis.PolynomialHomology.exists_map h' h F.symm.toLinearMap
    (fun v hv => by rw [LinearEquiv.coe_coe, ← hδ', hv, map_zero])
    (fun v => ⟨F.symm v, by rw [LinearEquiv.coe_coe, hδ']⟩)
    (fun v _ => by simp only [LinearEquiv.coe_coe, hU', sub_self, zero_mem])
  refine ⟨LinearEquiv.ofLinearMap Φ Ψ ?_ ?_, fun v hv => ?_⟩
  · refine LinearMap.ext fun c => ?_
    obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq h' c
    simp only [LinearMap.comp_apply, hΦ, hΨ, LinearMap.id_apply]
    exact cycleClass_eq h' (by simp)
  · refine LinearMap.ext fun c => ?_
    obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq h c
    simp only [LinearMap.comp_apply, hΦ, hΨ, LinearMap.id_apply]
    exact cycleClass_eq h (by simp)
  · show Φ _ = _
    rw [hΦ]
    exact cycleClass_eq h' (by simp [hF])

/-- A bijection of bases carrying `U`, `δ` and, up to one constant, the grading gives an
isomorphism of the homologies that shifts the pieces by that constant. -/
theorem exists_gradedEquiv_of_basisEquiv (h : Commute U δ) (h' : Commute U' δ') (f : B ≃ B')
    (hU : ∀ v, mapDomain f (U v) = U' (mapDomain f v))
    (hδ : ∀ v, mapDomain f (δ v) = δ' (mapDomain f v)) {gr : B → ℤ} {gr' : B' → ℤ} {c : ℤ}
    (hgr : ∀ b, gr' (f b) = gr b + c) :
    ∃ Φ : polynomialHomology U δ ≃ₗ[R[X]] polynomialHomology U' δ',
      ∀ k x, x ∈ homologyPiece U δ gr k ↔ Φ x ∈ homologyPiece U' δ' gr' (k + c) := by
  classical
  obtain ⟨Φ, hΦ⟩ := exists_equiv_of_basisEquiv h h' f hU hδ
  refine ⟨Φ, fun k x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · obtain ⟨v, hv, hs, rfl⟩ := exists_of_mem_piece h hx
    rw [hΦ]
    refine cycleClass_mem_piece h' ((mem_supported' R _).2 fun b hb => ?_)
    obtain ⟨b, rfl⟩ := f.surjective b
    rw [mapDomain_apply f.injective]
    refine (mem_supported' R v).1 hs b fun hk => hb ?_
    show gr' (f b) = k + c
    rw [hgr]
    exact congrArg (· + c) hk
  · obtain ⟨w, hw, hs, hwx⟩ := exists_of_mem_piece h' hx
    have hv : δ (mapDomain f.symm w) = 0 := mapDomain_injective f.injective (by
      rw [hδ, ← mapDomain_comp, Equiv.self_comp_symm, mapDomain_id, hw, mapDomain_zero])
    have : x = cycleClass h (mapDomain f.symm w) hv := Φ.injective (by
      rw [hΦ, ← hwx]
      exact cycleClass_eq h' (by rw [← mapDomain_comp, Equiv.self_comp_symm, mapDomain_id]; simp))
    subst this
    refine cycleClass_mem_piece h ((mem_supported' R _).2 fun b hb => ?_)
    rw [← f.symm_apply_apply b, mapDomain_apply f.symm.injective]
    refine (mem_supported' R w).1 hs (f b) fun hk => hb ?_
    change gr' (f b) = k + c at hk
    rw [hgr] at hk
    exact add_right_cancel hk

/-- A bijection of bases carrying `U`, `δ` and, up to one constant, the grading gives an
isomorphism of the relatively graded homologies. -/
theorem hasRelativelyGradedEquiv_of_basisEquiv (h : Commute U δ) (h' : Commute U' δ') (f : B ≃ B')
    (hU : ∀ v, mapDomain f (U v) = U' (mapDomain f v))
    (hδ : ∀ v, mapDomain f (δ v) = δ' (mapDomain f v)) {gr : B → ℤ} {gr' : B' → ℤ} {c : ℤ}
    (hgr : ∀ b, gr' (f b) = gr b + c) :
    HasRelativelyGradedEquiv (R := R) (homologyPiece U δ gr) (homologyPiece U' δ' gr') :=
  let ⟨Φ, hΦ⟩ := exists_gradedEquiv_of_basisEquiv h h' f hU hδ hgr
  ⟨Φ, c, hΦ⟩

end BasisEquiv

section Partition

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι] {B : Type*}
  {β : ι → Type*} {U δ : Module.End R (B →₀ R)}
  {V d : ∀ i, Module.End R (β i →₀ R)}

/-- If the basis is partitioned into finitely many parts and `U` and `δ` restrict to `V i` and
`d i` on the `i`-th part, then the homology is the direct sum of those of the parts. -/
theorem nonempty_homology_partition (h : Commute U δ) (f : ∀ i, β i → B)
    (hf : Function.Bijective fun p : Σ i, β i => f p.1 p.2)
    (hV : ∀ i v, mapDomain (f i) (V i v) = U (mapDomain (f i) v))
    (hd : ∀ i v, mapDomain (f i) (d i v) = δ (mapDomain (f i) v)) :
    Nonempty (polynomialHomology U δ ≃ₗ[R[X]] ⨁ i, polynomialHomology (V i) (d i)) := by
  classical
  let F := Equiv.ofBijective _ hf
  have hinj : ∀ i, Function.Injective (f i) := fun i a b hab =>
    eq_of_heq (Sigma.mk.inj_iff.1 (F.injective (show F ⟨i, a⟩ = F ⟨i, b⟩ from hab))).2
  have hcomm : ∀ i, Commute (V i) (d i) := fun i => LinearMap.ext fun v =>
    mapDomain_injective (hinj i) (by
      simp only [Module.End.mul_apply, hV, hd]
      rw [← Module.End.mul_apply, h.eq, Module.End.mul_apply])
  let g : ∀ i, (B →₀ R) →ₗ[R] (β i →₀ R) := fun i => Finsupp.lcomapDomain (f i) (hinj i)
  have hgf : ∀ i v, g i (mapDomain (f i) v) = v := fun i v =>
    Finsupp.ext fun b => mapDomain_apply (hinj i) v b
  have hgf' : ∀ i j v, i ≠ j → g i (mapDomain (f j) v) = 0 := fun i j v hij =>
    Finsupp.ext fun b => mapDomain_of_notMem_range (f := f j) v (f i b) (by
      rintro ⟨a, ha⟩
      exact hij (congrArg Sigma.fst (F.injective (show F ⟨j, a⟩ = F ⟨i, b⟩ from ha))).symm)
  have hsum : ∀ v, ∑ i, mapDomain (f i) (g i v) = v := fun v => Finsupp.ext fun b => by
    obtain ⟨⟨i, a⟩, rfl⟩ := F.surjective b
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
    · exact mapDomain_apply (hinj i) _ a
    · exact fun j _ hj => mapDomain_of_notMem_range (f := f j) (g j v) (f i a) (by
        rintro ⟨c, hc⟩
        exact hj (congrArg Sigma.fst (F.injective (show F ⟨j, c⟩ = F ⟨i, a⟩ from hc))))
    · exact fun hi => absurd (Finset.mem_univ i) hi
  have hg : ∀ (T : Module.End R (B →₀ R)) (t : ∀ i, Module.End R (β i →₀ R)),
      (∀ j v, mapDomain (f j) (t j v) = T (mapDomain (f j) v)) →
        ∀ i v, g i (T v) = t i (g i v) := fun T t ht i v => by
    conv_lhs => rw [← hsum v]
    simp only [map_sum]
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [← ht, hgf' i j _ hj.symm])
      fun hi => absurd (Finset.mem_univ i) hi, ← ht, hgf]
  choose φ hφ using fun i => FloerAnalysis.PolynomialHomology.exists_map (hcomm i) h
    (lmapDomain R R (f i))
    (fun v hv => by rw [lmapDomain_apply, ← hd, hv, mapDomain_zero])
    (fun v => ⟨mapDomain (f i) v, by rw [lmapDomain_apply, hd]⟩)
    (fun v _ => by simp only [lmapDomain_apply, hV, sub_self, zero_mem])
  choose ψ hψ using fun i => FloerAnalysis.PolynomialHomology.exists_map h (hcomm i) (g i)
    (fun v hv => by rw [← hg δ d hd, hv, map_zero])
    (fun v => ⟨g i v, by rw [hg δ d hd]⟩)
    (fun v _ => by rw [hg U V hV, sub_self]; exact zero_mem _)
  let P : polynomialHomology U δ →ₗ[R[X]] ⨁ i, polynomialHomology (V i) (d i) :=
    ∑ i, DirectSum.lof R[X] ι (fun i => polynomialHomology (V i) (d i)) i ∘ₗ ψ i
  let Q : (⨁ i, polynomialHomology (V i) (d i)) →ₗ[R[X]] polynomialHomology U δ :=
    DirectSum.toModule R[X] ι _ φ
  have hψφ : ∀ i j c, i ≠ j → ψ i (φ j c) = 0 := fun i j c hij => by
    obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq (hcomm j) c
    rw [hφ, hψ]
    exact (cycleClass_eq_zero (hcomm i)).2 (by simp [lmapDomain_apply, hgf' i j v hij])
  have hψφ' : ∀ i c, ψ i (φ i c) = c := fun i c => by
    obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq (hcomm i) c
    rw [hφ, hψ]
    exact cycleClass_eq (hcomm i) (by simp [lmapDomain_apply, hgf])
  have hφψ : ∀ c, ∑ i, φ i (ψ i c) = c := fun c => by
    obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq h c
    simp only [hψ, hφ, lmapDomain_apply]
    have : ∀ (s : Finset ι) (w : ι → (B →₀ R)) (hw : ∀ i, δ (w i) = 0),
        ∑ i ∈ s, cycleClass h (w i) (hw i) =
          cycleClass h (∑ i ∈ s, w i) (by simp [hw]) := fun s w hw => by
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact ((cycleClass_eq_zero h).2 (zero_mem _)).symm
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha, ih]
        exact (FloerAnalysis.PolynomialHomology.cycleClass_add h _ _ _ _).symm
    rw [this]
    exact cycleClass_eq h (by rw [hsum, sub_self]; exact zero_mem _)
  refine ⟨LinearEquiv.ofLinearMap P Q ?_ ?_⟩
  · refine DirectSum.linearMap_ext _ fun j => LinearMap.ext fun c => ?_
    show P (Q (DirectSum.lof _ ι _ j c)) = DirectSum.lof _ ι _ j c
    rw [show Q (DirectSum.lof _ ι _ j c) = φ j c from DirectSum.toModule_lof _ _ _]
    simp only [P, LinearMap.sum_apply, LinearMap.comp_apply]
    rw [Finset.sum_eq_single j (fun i _ hi => by rw [hψφ i j c hi, map_zero])
      fun hj => absurd (Finset.mem_univ j) hj, hψφ']
  · refine LinearMap.ext fun c => ?_
    show Q (P c) = c
    simp only [P, Q, LinearMap.sum_apply, LinearMap.comp_apply, map_sum, DirectSum.toModule_lof]
    exact hφψ c

end Partition

end KnotFloer.SurgeryFormula
