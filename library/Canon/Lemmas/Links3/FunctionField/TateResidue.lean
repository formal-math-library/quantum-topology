/-
Tate's residue on the sum and the intersection of two almost stable subspaces.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Residue.Abstract
import Canon.Published3.FunctionField.TateResidue

/-!
# Tate's residue for two subspaces

The residue on a subspace `B` is the residue on a smaller subspace `A` and the trace of a commutator
on a complement of `A` in `B`.  Two subspaces have a common complement of this kind in their sum and
over their intersection, so the residues on the sum and on the intersection add up to those on the
two subspaces.

## Main results

* `Published3.tateResidue_smul_D`: the residue of `f dg`.
* `Published3.residue_sup_add_residue_inf`: the residues of two subspaces.
-/

open CurveField KaehlerDifferential
open LinearMap hiding proj
open scoped LinearMap.FiniteRangeSetoid

namespace Published3

variable {k : Type*} [Field k] {R : Type*} [CommRing R] [Algebra k R]
  {V : Type*} [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V]

/-- Tate's residue of `f dg` is the trace of the commutator, for every choice of the projection. -/
theorem tateResidue_smul_D {A : Submodule k V} (hA : IsAlmostStable R A) (f g : R) :
    tateResidue hA (f • D k R g) = CurveField.residue A f g := by
  rw [tateResidue, formOfDerivation_smul_D]
  exact (residue_congr hA (Setoid.symm (compress_equiv hA (projectionTo_coe A) f))
    (Setoid.symm (compress_equiv hA (projectionTo_coe A) g))).symm

/-- The intersection of two almost stable subspaces is almost stable. -/
theorem IsAlmostStable.inf {A B : Submodule k V} (hA : IsAlmostStable R A)
    (hB : IsAlmostStable R B) : IsAlmostStable R (A ⊓ B) := fun r => by
  rw [← ker_coFG_iff_hasFiniteRange]
  refine (((hA r).comp_right (Submodule.inclusion inf_le_left)).cofg_ker.inf
    ((hB r).comp_right (Submodule.inclusion inf_le_right)).cofg_ker).of_le fun v hv => ?_
  exact (Submodule.Quotient.mk_eq_zero (A ⊓ B)).2 ⟨(Submodule.Quotient.mk_eq_zero A).1 hv.1,
    (Submodule.Quotient.mk_eq_zero B).1 hv.2⟩

/-- The sum of two almost stable subspaces is almost stable. -/
theorem IsAlmostStable.sup {A B : Submodule k V} (hA : IsAlmostStable R A)
    (hB : IsAlmostStable R B) : IsAlmostStable R (A ⊔ B) := fun r => by
  let σ : A × B →ₗ[k] ↥(A ⊔ B) := (Submodule.inclusion le_sup_left).coprod
    (Submodule.inclusion le_sup_right)
  have hσ : range σ = ⊤ := range_eq_top.2 fun ⟨v, hv⟩ => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  have h : ((A ⊔ B).mkQ ∘ₗ Algebra.lsmul k k V r ∘ₗ (A ⊔ B).subtype) ∘ₗ σ =
      (Submodule.factor le_sup_left ∘ₗ (A.mkQ ∘ₗ Algebra.lsmul k k V r ∘ₗ A.subtype)) ∘ₗ fst k A B +
      (Submodule.factor le_sup_right ∘ₗ (B.mkQ ∘ₗ Algebra.lsmul k k V r ∘ₗ B.subtype)) ∘ₗ
        snd k A B := by
    ext v <;> simp [σ]
  rw [hasFiniteRange_iff_range, ← range_comp_of_range_eq_top _ hσ, h]
  exact (((hA r).comp_left _).comp_right _).add (((hB r).comp_left _).comp_right _)

/-- The residue on a subspace is the residue on a smaller one and the trace on a complement. -/
theorem residue_eq_add_finiteRankTrace {A B C : Submodule k V} (hA : IsAlmostStable R A)
    (hB : IsAlmostStable R B) (hsup : A ⊔ C = B) {p : V →ₗ[k] C} (hpA : ∀ a ∈ A, p a = 0)
    (hpC : ∀ c : C, p c = c) (f g : R) :
    CurveField.residue B f g = CurveField.residue A f g +
      ((p ∘ₗ mulOp V f ∘ₗ C.subtype) ∘ₗ (p ∘ₗ mulOp V g ∘ₗ C.subtype) -
        (p ∘ₗ mulOp V g ∘ₗ C.subtype) ∘ₗ (p ∘ₗ mulOp V f ∘ₗ C.subtype)).finiteRankTrace := by
  have hAB : A ≤ B := hsup ▸ le_sup_left
  have hCB : C ≤ B := hsup ▸ le_sup_right
  let i : A →ₗ[k] B := Submodule.inclusion hAB
  let j : C →ₗ[k] B := Submodule.inclusion hCB
  let s : B →ₗ[k] C := p ∘ₗ B.subtype
  let q : B →ₗ[k] A := (B.subtype - C.subtype ∘ₗ s).codRestrict A fun ⟨v, hv⟩ => by
    obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 (hsup.symm ▸ hv)
    simpa [s, hpA a ha, hpC ⟨c, hc⟩] using ha
  have hqi (a) : q (i a) = a := Subtype.ext (by simp [q, i, s, hpA a a.2])
  have hqj (c) : q (j c) = 0 := Subtype.ext (by simp [q, j, s, hpC c])
  have hsi (a) : s (i a) = 0 := hpA a a.2
  have hsj (c) : s (j c) = c := hpC c
  have hid (b) : i (q b) + j (s b) = b := Subtype.ext (by simp [q, i, j])
  let F (r : R) : B →ₗ[k] B := i ∘ₗ compress A r ∘ₗ q +
    (i ∘ₗ q ∘ₗ compress B r ∘ₗ j + j ∘ₗ p ∘ₗ mulOp V r ∘ₗ C.subtype) ∘ₗ s
  -- the compression to `B` is triangular up to finite rank
  have hF (r : R) : compress B r ≈ F r := by
    have h1 : (proj B - i ∘ₗ proj A) ∘ₗ (mulOp V r ∘ₗ A.subtype) ≈ 0 :=
      comp_equiv_zero_of_ker A (fun a ha => by
        simp [proj_coe A ⟨a, ha⟩, proj_coe B ⟨a, hAB ha⟩, i, Submodule.inclusion_apply]) (hA r)
    have h2 : (s ∘ₗ proj B - p) ∘ₗ (mulOp V r ∘ₗ C.subtype) ≈ 0 :=
      comp_equiv_zero_of_ker B (fun b hb => by simp [proj_coe B ⟨b, hb⟩, s]) ((hB r).comp_right j)
    rw [FiniteRangeSetoid.equiv_zero_iff_hasFiniteRange] at h1 h2
    rw [FiniteRangeSetoid.equiv_iff_hasFiniteRange]
    refine (congrArg HasFiniteRange (LinearMap.ext fun b => ?_)).mpr
      ((h1.comp_right q).add ((h2.comp_right s).comp_left j))
    have e1 : compress B r b = compress B r (i (q b)) + compress B r (j (s b)) := by
      rw [← map_add, hid]
    change compress B r b - (i (compress A r (q b)) + (i (q (compress B r (j (s b)))) +
      j (p (r • (s b : V))))) = (compress B r (i (q b)) - i (compress A r (q b))) +
      j (s (compress B r (j (s b))) - p (r • (s b : V)))
    rw [map_sub]
    linear_combination (norm := module) e1 - hid (compress B r (j (s b)))
  have hfr := (commutator_congr (hF f) (hF g) (hasFiniteRange_commutator hB f g)).1
  set T := F f ∘ₗ F g - F g ∘ₗ F f
  have hT : T = i ∘ₗ (compress A f ∘ₗ compress A g - compress A g ∘ₗ compress A f) ∘ₗ q +
      (i ∘ₗ (q ∘ₗ T ∘ₗ j) ∘ₗ s + j ∘ₗ (s ∘ₗ T ∘ₗ j) ∘ₗ s) := LinearMap.ext fun b => by
    have e1 : T b = T (i (q b)) + T (j (s b)) := by rw [← map_add, hid]
    have e2 : T (i (q b)) =
        i ((compress A f ∘ₗ compress A g - compress A g ∘ₗ compress A f) (q b)) := by
      simp [T, F, hqi, hsi]
    rw [e1, e2, ← hid (T (j (s b)))]
    rfl
  have hc : s ∘ₗ T ∘ₗ j = (p ∘ₗ mulOp V f ∘ₗ C.subtype) ∘ₗ (p ∘ₗ mulOp V g ∘ₗ C.subtype) -
        (p ∘ₗ mulOp V g ∘ₗ C.subtype) ∘ₗ (p ∘ₗ mulOp V f ∘ₗ C.subtype) := by
    refine LinearMap.ext fun c => ?_
    simp [T, F, hqj, hsi, hsj]
  have h1 := hasFiniteRange_commutator hA f g
  have h2 : (q ∘ₗ T ∘ₗ j).HasFiniteRange := (hfr.comp_right j).comp_left q
  have h3 : (s ∘ₗ T ∘ₗ j).HasFiniteRange := (hfr.comp_right j).comp_left s
  rw [residue_congr hB (hF f) (hF g), CurveField.residue, ← hc]
  refine (congrArg finiteRankTrace hT).trans ?_
  rw [finiteRankTrace_add ((h1.comp_right q).comp_left i)
      (((h2.comp_right s).comp_left i).add ((h3.comp_right s).comp_left j)),
    finiteRankTrace_add ((h2.comp_right s).comp_left i) ((h3.comp_right s).comp_left j),
    finiteRankTrace_comp_comm i (h1.comp_right q), finiteRankTrace_comp_comm i (h2.comp_right s),
    finiteRankTrace_comp_comm j (h3.comp_right s), comp_assoc i q, comp_assoc i s, comp_assoc j s,
    show q ∘ₗ i = LinearMap.id from LinearMap.ext hqi, show s ∘ₗ i = 0 from LinearMap.ext hsi,
    show s ∘ₗ j = LinearMap.id from LinearMap.ext hsj, comp_id, comp_id, comp_zero,
    finiteRankTrace_zero, zero_add]

/-- **The residues on the sum and on the intersection add up to the residues on two subspaces.** -/
theorem residue_sup_add_residue_inf {A B : Submodule k V} (hA : IsAlmostStable R A)
    (hB : IsAlmostStable R B) (f g : R) :
    CurveField.residue (A ⊔ B) f g + CurveField.residue (A ⊓ B) f g =
      CurveField.residue A f g + CurveField.residue B f g := by
  obtain ⟨C, hC, hsup⟩ := IsModularLattice.exists_disjoint_and_sup_eq (inf_le_right : A ⊓ B ≤ B)
  have hCB : C ≤ B := hsup ▸ le_sup_right
  have hAC : Disjoint A C := disjoint_iff_inf_le.2 fun v hv => hC.le_bot ⟨⟨hv.1, hCB hv.2⟩, hv.2⟩
  obtain ⟨A', hA', h⟩ := hAC.exists_isCompl
  have hp (a : V) (ha : a ∈ A) : C.projectionOnto A' h.symm a = 0 :=
    Submodule.projectionOnto_apply_of_mem_right h.symm (hA' ha)
  have h1 := residue_eq_add_finiteRankTrace (hA.inf hB) hB hsup (fun a ha => hp a ha.1)
    (Submodule.projectionOnto_apply_left h.symm) f g
  have h2 := residue_eq_add_finiteRankTrace hA (hA.sup hB) (C := C)
    (by rw [← hsup, ← sup_assoc, sup_inf_self]) hp
    (Submodule.projectionOnto_apply_left h.symm) f g
  linear_combination h2 - h1

end Published3
