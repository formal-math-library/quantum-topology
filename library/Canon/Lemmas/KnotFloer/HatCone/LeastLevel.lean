/-
The invariant τ of a knot complex read on the column of the plane.
-/
import Canon.Lemmas.FloerAnalysis.Grid.LeastLevel
import Canon.Lemmas.KnotFloer.HatCone.Column
import Canon.Lemmas.KnotFloer.SurgeryFormula.SphereAxes

/-!
# The least level of the column

The column `i = 0` of the full knot complex is the complex at `U = 0` on the generators, and its
part `j ≤ m` is spanned by the generators of Alexander grading at most `m`.  So the least level
that reaches the column is the least level which defines `τ`.

## Main results

* `KnotFloer.HatCone.reachesColumn_columnPart_iff`
* `KnotFloer.HatCone.isLeast_columnPart_iff_isLeastLevel`
-/

noncomputable section

open Finsupp FloerAnalysis

namespace KnotFloer.HatCone

variable {G : Type*} {C : KnotComplex G}

/-- The basis of the column is the set of generators. -/
def columnEquiv (C : KnotComplex G) : regionBasis C.alexander column ≃ G where
  toFun p := p.1.1
  invFun x := ⟨(x, 0), rfl⟩
  left_inv p := Subtype.ext (Prod.ext rfl (show (0 : ℤ) = p.1.2 from p.2.symm))
  right_inv _ := rfl

/-- The differential of the column is the differential at `U = 0`. -/
theorem domLCongr_columnDifferential (v : regionBasis C.alexander column →₀ ZMod 2) :
    Finsupp.domLCongr (R := ZMod 2) (columnEquiv C) (regionDifferential C column v) =
      constantPart C.differential (Finsupp.domLCongr (R := ZMod 2) (columnEquiv C) v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => simp only [map_add, hu, hw]
  | single p c =>
    rw [← smul_single_one p c]
    simp only [map_smul]
    refine congrArg (c • ·) (Finsupp.ext fun y => ?_)
    rw [Finsupp.domLCongr_apply, Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
      Finsupp.equivMapDomain_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_single,
      ← SurgeryFormula.infinityDifferential_single_zero_apply, regionDifferential,
      projection_apply_single]
    have hp : p.1 = (columnEquiv C p, 0) := Prod.ext rfl p.2
    rw [hp]
    rfl

/-- A projection along the identity forgets the basis elements outside its target. -/
theorem projection_id_apply {P Q : Set (G × ℤ)} (v : P →₀ ZMod 2) (q : Q) :
    projection LinearMap.id P Q v q = mapDomain Subtype.val v q.1 := rfl

/-- **The part `j ≤ m` of the column reaches it exactly when the complex at `U = 0` has a cycle
of Alexander grading at most `m` which is no boundary.** -/
theorem reachesColumn_columnPart_iff (m : ℤ) :
    ReachesColumn C (columnPart m) ↔
      ∃ c ∈ supported (ZMod 2) (ZMod 2) {x | C.alexander x ≤ m},
        constantPart C.differential c = 0 ∧
          c ∉ LinearMap.range (constantPart C.differential) := by
  set E := Finsupp.domLCongr (R := ZMod 2) (M := ZMod 2) (columnEquiv C)
  have hsub : regionBasis C.alexander (columnPart m) ⊆ regionBasis C.alexander column :=
    fun p hp => hp.1
  have hcomm : ∀ p ∈ columnPart m, ∀ r ∈ column, r ≤ p → r ∈ columnPart m ∧ p ∈ column := by
    intro p hp r hr hle
    simp only [columnPart, column, Set.mem_ofPred_eq] at hp hr ⊢
    have := Prod.le_def.1 hle
    omega
  constructor
  · rintro ⟨z, hz, hnb⟩
    refine ⟨E (projection LinearMap.id _ _ z), (mem_supported' _ _).2 fun x hx => ?_, ?_, ?_⟩
    · rw [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply,
        projection_id_apply, mapDomain_of_notMem_range]
      rintro ⟨p, hp⟩
      have h2 := p.2.2
      rw [hp] at h2
      exact hx (by simpa [columnEquiv] using h2)
    · rw [← domLCongr_columnDifferential]
      have := LinearMap.congr_fun (projection_id_comm (C := C) hcomm) z
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hz, map_zero] at this
      rw [← this, map_zero]
    · rintro ⟨b, hb⟩
      refine hnb ⟨E.symm b, E.injective ?_⟩
      rw [domLCongr_columnDifferential, E.apply_symm_apply, hb]
  · rintro ⟨c, hc, hdc, hcr⟩
    set v := E.symm c
    have hproj : projection LinearMap.id (regionBasis C.alexander (columnPart m)) _
        (projection LinearMap.id (regionBasis C.alexander column) _ v) = v := by
      refine Finsupp.ext fun q => ?_
      rw [projection_id_apply]
      by_cases hq : q.1 ∈ regionBasis C.alexander (columnPart m)
      · rw [show q.1 = ((⟨q.1, hq⟩ : regionBasis C.alexander (columnPart m)) : G × ℤ) from rfl,
          mapDomain_apply Subtype.val_injective, projection_id_apply,
          mapDomain_apply Subtype.val_injective]
      · rw [mapDomain_of_notMem_range _ _ (fun ⟨p, hp⟩ => hq (hp ▸ p.2))]
        have : c (columnEquiv C q) = 0 := (mem_supported' _ _).1 hc _ fun hle => hq ⟨q.2, by
          have h0 : q.1.2 = 0 := q.2
          simpa [columnEquiv, h0] using hle⟩
        show (0 : ZMod 2) = v q
        rw [← this]
        simp [v, E, Finsupp.domLCongr_symm, Finsupp.domLCongr_apply]
    refine ⟨projection LinearMap.id _ _ v, ?_, ?_⟩
    · have hv : regionDifferential C column v = 0 := E.injective (by
        rw [domLCongr_columnDifferential, E.apply_symm_apply, hdc, map_zero])
      have := LinearMap.congr_fun (projection_id_comm (C := C) hcomm)
        (projection LinearMap.id _ _ v)
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hproj, hv] at this
      refine Finsupp.ext fun q => ?_
      have e := Finsupp.ext_iff.1 this ⟨q.1, hsub q.2⟩
      rw [projection_id_apply, mapDomain_apply Subtype.val_injective] at e
      exact e
    · rw [hproj]
      rintro ⟨b, hb⟩
      exact hcr ⟨E b, by rw [← domLCongr_columnDifferential, hb, E.apply_symm_apply]⟩

/-- **The least level that reaches the column is the least level of `τ`.** -/
theorem isLeast_columnPart_iff_isLeastLevel {A : G → Fin 1 → ℚ}
    (hA : ∀ x, A x 0 = (C.alexander x : ℚ)) (n : ℤ) :
    IsLeast {m | ReachesColumn C (columnPart m)} n ↔ IsTau.IsLeastLevel C.differential A n := by
  simp only [FloerAnalysis.Grid.isLeastLevel_iff_constantPart, reachesColumn_columnPart_iff, hA,
    Int.cast_le]

end KnotFloer.HatCone

end
