/-
A class of `A⁺ₛ` killed by `U` over the bottom of `B⁺` makes `v̂ₛ` non-zero.
-/
import Canon.Lemmas.KnotFloer.HatCone.Column
import Canon.Lemmas.KnotFloer.SurgeryFormula.SphereFlip

/-!
# `V₀ = 0` gives `ν ≤ 0`

A class of `A⁺ₛ` killed by `U` comes from the hook, the part of `A⁺ₛ` killed by `U`, since `U` is
onto on the chains.  If its image under `vₛ` is not zero, the hook reaches the column.  This is
the square comparing `v⁺ₛ` with `v̂ₛ` in Ni and Wu's proof that `V₀ = 0` gives `ν ≤ 0`.

## Main results

* `KnotFloer.HatCone.reachesColumn_hook_of_killed`
-/

noncomputable section

open Finsupp FloerAnalysis

namespace KnotFloer.HatCone

variable {G : Type*} {C : KnotComplex G}

/-- The value of `U` one level below. -/
theorem projection_shift_apply {R : Set (G × ℤ)} (v : R →₀ ZMod 2) (q q' : R)
    (h : q'.1 = (q.1.1, q.1.2 - 1)) : projection (infinityShift G 1) R R v q' = v q := by
  show mapDomain (fun p : G × ℤ => (p.1, p.2 - 1)) (mapDomain Subtype.val v) q'.1 = v q
  have hinj : Function.Injective fun p : G × ℤ => (p.1, p.2 - 1) := fun a b e => by
    simp only [Prod.mk.injEq, sub_left_inj] at e
    exact Prod.ext e.1 e.2
  rw [h]
  exact (mapDomain_apply hinj _ q.1).trans (mapDomain_apply Subtype.val_injective v q)

/-- A vector that lives on a smaller set of basis elements is the image of its restriction. -/
theorem projection_id_projection_id {P Q : Set (G × ℤ)} (v : P →₀ ZMod 2)
    (hv : ∀ p : P, v p ≠ 0 → p.1 ∈ Q) :
    projection LinearMap.id Q P (projection LinearMap.id P Q v) = v := by
  refine Finsupp.ext fun p => ?_
  show mapDomain Subtype.val (projection LinearMap.id P Q v) p.1 = v p
  by_cases hp : p.1 ∈ Q
  · rw [show p.1 = ((⟨p.1, hp⟩ : Q) : G × ℤ) from rfl, mapDomain_apply Subtype.val_injective]
    show mapDomain Subtype.val v p.1 = v p
    rw [mapDomain_apply Subtype.val_injective]
  · rw [mapDomain_of_notMem_range _ _ fun ⟨q, hq⟩ => hp (hq ▸ q.2)]
    by_contra h
    exact hp (hv p (Ne.symm h))

/-- **`v⁺ₛ` non-zero on a class killed by `U` makes `v̂ₛ` non-zero**: with `s = 0`, `V₀ = 0` gives
`ν ≤ 0`. -/
theorem reachesColumn_hook_of_killed {s : ℤ} {a b : (aComplex C s).Chain}
    (ha : (aComplex C s).differential a = 0)
    (hU : (aComplex C s).U a = (aComplex C s).differential b)
    (hv : (verticalMap C s).1 a ∉ LinearMap.range (bComplex C).differential) :
    ReachesColumn C (hookRegion s) := by
  let T := SurgeryFormula.regionTower C (isUpperSet_aRegion s) fun x =>
    ⟨min (-1) (s - C.alexander x - 1), fun c hc h => by
      have h' : (0 : ℤ) ≤ max c (c + C.alexander x - s) := h
      omega⟩
  set a' := a - T.d (T.S b)
  have hda : T.d a' = 0 := by
    rw [map_sub, T.d_sq, sub_zero]
    exact ha
  have hUa : T.U a' = 0 := by
    rw [map_sub, T.U_d, T.U_S, sub_eq_zero]
    exact hU
  have hhook : regionBasis C.alexander (hookRegion s) ⊆ regionBasis C.alexander (aRegion s) :=
    fun p hp => le_of_eq (Eq.symm (hp : max p.2 (p.2 + C.alexander p.1 - s) = 0))
  have hsupp : ∀ p : (aComplex C s).basis, a' p ≠ 0 →
      p.1 ∈ regionBasis C.alexander (hookRegion s) := fun p hp => by
    by_contra h
    have h0 : (0 : ℤ) ≤ max p.1.2 (p.1.2 + C.alexander p.1.1 - s) := p.2
    have h1 : max p.1.2 (p.1.2 + C.alexander p.1.1 - s) ≠ 0 := h
    refine hp ?_
    rw [← projection_shift_apply a' p
      ⟨(p.1.1, p.1.2 - 1), show (0 : ℤ) ≤ max (p.1.2 - 1) (p.1.2 - 1 + C.alexander p.1.1 - s) by
        omega⟩ rfl]
    exact DFunLike.congr_fun hUa _
  have hincl := projection_id_projection_id a' hsupp
  set z := projection LinearMap.id _ (regionBasis C.alexander (hookRegion s)) a'
  refine ⟨z, ?_, ?_⟩
  · have hc := LinearMap.congr_fun (projection_id_comm (C := C) (S := hookRegion s)
      (T := aRegion s) fun p hp r hr hle => by
        simp only [hookRegion, aRegion, Set.mem_ofPred_eq] at hp hr ⊢
        have := Prod.le_def.1 hle
        omega) z
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hincl,
      show regionDifferential C (aRegion s) a' = 0 from hda] at hc
    refine Finsupp.ext fun q => ?_
    have e := Finsupp.ext_iff.1 hc ⟨q.1, hhook q.2⟩
    change mapDomain Subtype.val (regionDifferential C (hookRegion s) z) q.1 = 0 at e
    rwa [mapDomain_apply Subtype.val_injective] at e
  · rintro ⟨u, hu⟩
    have hc := LinearMap.congr_fun (projection_id_comm (C := C) (S := column)
      (T := bRegion) fun p hp r hr hle => by
        simp only [column, bRegion, Set.mem_ofPred_eq] at hp hr ⊢
        have := Prod.le_def.1 hle
        omega) u
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hu] at hc
    have hB : (verticalMap C s).1 a' = projection LinearMap.id (regionBasis C.alexander column)
        (regionBasis C.alexander bRegion) (projection LinearMap.id _ _ z) := by
      have h1 : projection LinearMap.id (regionBasis C.alexander (aRegion s))
            (regionBasis C.alexander bRegion) ∘ₗ
          projection LinearMap.id (regionBasis C.alexander (hookRegion s)) _ =
          projection LinearMap.id _ _ :=
        (projection_comp _ _ _ _ _ fun p hp q hq r _ =>
          Or.inl (single_eq_of_ne (fun e => hq (by rw [e]; exact hhook hp)))).trans (by rw [LinearMap.id_comp])
      have h2 : projection LinearMap.id (regionBasis C.alexander column)
            (regionBasis C.alexander bRegion) ∘ₗ
          projection LinearMap.id (regionBasis C.alexander (hookRegion s)) _ =
          projection LinearMap.id _ _ := by
        refine (projection_comp _ _ _ _ _ fun p hp q hq r hr => ?_).trans (by rw [LinearMap.id_comp])
        rcases eq_or_ne q p with rfl | hne
        · refine Or.inr (single_eq_of_ne ?_)
          rintro rfl
          exact hq (le_antisymm ((le_max_left _ _).trans_eq hp) hr)
        · exact Or.inl (single_eq_of_ne hne)
      rw [← hincl]
      exact (LinearMap.congr_fun h1 z).trans (LinearMap.congr_fun h2 z).symm
    refine hv ⟨projection LinearMap.id _ _ u + (verticalMap C s).1 (T.S b), ?_⟩
    rw [map_add, show (bComplex C).differential (projection LinearMap.id _ _ u) =
      (verticalMap C s).1 a' from hc.symm.trans hB.symm]
    have hcm : (bComplex C).differential ((verticalMap C s).1 (T.S b)) =
        (verticalMap C s).1 (T.d (T.S b)) :=
      (LinearMap.congr_fun (verticalMap C s).2.1 (T.S b)).symm
    rw [hcm, ← map_add, sub_add_cancel]

end KnotFloer.HatCone

end
