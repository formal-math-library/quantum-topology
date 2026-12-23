/-
The entries at one pigment of a piece in two contexts differ by a power of the value of a sphere.
-/
import Canon.Lemmas.FloerLinks.Locality.Ratio
import Canon.Lemmas.FloerLinks.Locality.ThinWebs
import Canon.Lemmas.FloerLinks.RootValue.PowerPinning

/-!
# Entries at one pigment in two contexts

Where all four webs have thickness one and carry one pigment, the surfaces of twin colourings have
equal Euler characteristics and equally many circles of bindings.  So the entries of a piece, read
in the factors of the webs, differ by the power of the value of a sphere whose double is the
difference of the growths of circles.

## Main results

* `FloerLinks.Locality.IsContext.monochrome_entry`: **the factor at one pigment**.
-/

open GlFoam GlFoam.Triangulation GlFoam.FoamBetween FoamCat FloerLinks.OneLine
open FloerLinks.RootValue LinkPoly.FoamEvaluation

noncomputable section

namespace FloerLinks.Locality

set_option maxSynthPendingDepth 3

variable {N : ℕ} {Γ Γ' Δ Δ' : PlaneWeb} {U : Set (ℝ × ℝ)} {a : Fin N}

/-- The numbers of circles fit a web of thickness one coloured by one pigment. -/
theorem fits_rootLevel (Γ : PlaneWeb) (a : Fin N) :
    (rootLevel a (Γ.circlesOf Finset.univ : ℤ)).Fits (monochrome (Γ := Γ) a) := by
  refine ⟨fun i j hij => ?_, hasParity_rootLevel a⟩
  obtain ⟨hu, hd⟩ := crossings_monochrome (Γ := Γ) (a := a) hij
  rw [hu, hd]
  exact SlabFoam.isLevelReference_empty

open Classical in
/-- Twin surfaces in two monochrome contexts have one Euler characteristic. -/
theorem IsContext.eulerChar_monochrome_eq
    (C : IsContext U (monochrome (Γ := Γ) a) (monochrome (Γ := Γ') a) (monochrome (Γ := Δ) a)
      (monochrome (Γ := Δ') a))
    (hΓ : ∀ e, Γ.thickness e = 1) (hΔ : ∀ e, Δ.thickness e = 1) (P : Finset (Fin N) → Prop)
    {T : LocalTerm N} {W : FoamBetween Γ Γ'} {V : FoamBetween Δ Δ'} (hW : T.IsRealizedBy U W)
    (hV : T.IsRealizedBy U V) {y : Colouring N W.toFoam} {y' : Colouring N V.toFoam}
    (hb : W.bottomPigments y = monochrome a) (hb' : V.bottomPigments y' = monochrome a)
    (htw : IsTwinColouring U y y') :
    eulerChar V.vertex (Finset.univ.filter fun t => P (y'.pigments t)) =
      eulerChar W.vertex (Finset.univ.filter fun t => P (y.pigments t)) := by
  have h := C.eulerChar_add_eq P hW hV hb hb' htw
    (hasEulerValue_wallSurface U Γ (γ := monochrome a) (fun _ => rfl) P)
    (hasEulerValue_wallSurface U Δ (γ := monochrome a) (fun _ => rfl) P)
  obtain ⟨e₁, e₂⟩ := mem_inner_ends C.inner
  rw [eulerOf_leaving hΓ, eulerOf_leaving hΔ, e₁, e₂] at h
  omega

open Classical in
/-- **The factor at one pigment.**  In the factors of the webs the entries of a piece in two
contexts differ by a power of the value of a sphere, twice the power being the difference of the
growths of circles where the entry is not zero. -/
theorem IsContext.monochrome_entry
    (C : IsContext U (monochrome (Γ := Γ) a) (monochrome (Γ := Γ') a) (monochrome (Γ := Δ) a)
      (monochrome (Γ := Δ') a))
    (hthin : ∀ A ∈ [Γ, Γ', Δ, Δ'], ∀ e, A.thickness e = 1) {T : LocalTerm N}
    {W : FoamBetween Γ Γ'} {V : FoamBetween Δ Δ'} (hW : T.IsRealizedBy U W)
    (hV : T.IsRealizedBy U V) {k : ℤ}
    (hk : k = (((Δ'.circlesOf Finset.univ : ℤ) - Δ.circlesOf Finset.univ) -
      ((Γ'.circlesOf Finset.univ : ℤ) - Γ.circlesOf Finset.univ)) / 2) :
    colourMatrix N V (monochrome a) (monochrome a) * (rootGauge Δ a * rootGauge Γ' a) =
        sphereRoot a ^ k *
          (colourMatrix N W (monochrome a) (monochrome a) * (rootGauge Γ a * rootGauge Δ' a)) ∧
      (colourMatrix N W (monochrome a) (monochrome a) ≠ 0 →
        Even (((Δ'.circlesOf Finset.univ : ℤ) - Δ.circlesOf Finset.univ) -
          ((Γ'.circlesOf Finset.univ : ℤ) - Γ.circlesOf Finset.univ))) := by
  obtain ⟨Ψ, hΨ⟩ := C.exists_colouringEquiv hW hV
  set cΓ := (Γ.circlesOf Finset.univ : ℤ) with hcΓ
  set cΓ' := (Γ'.circlesOf Finset.univ : ℤ) with hcΓ'
  set cΔ := (Δ.circlesOf Finset.univ : ℤ) with hcΔ
  set cΔ' := (Δ'.circlesOf Finset.univ : ℤ) with hcΔ'
  have key : ∀ y, transferWeight V (Ψ y).1 * (rootGauge Δ a * rootGauge Γ' a) =
        sphereRoot a ^ k * (transferWeight W y.1 * (rootGauge Γ a * rootGauge Δ' a)) ∧
      Even ((cΔ' - cΔ) - (cΓ' - cΓ)) := by
    rintro ⟨y, hb₀, ht₀⟩
    have htw := (hΨ ⟨y, hb₀, ht₀⟩).1
    obtain ⟨⟨y', hb₁, ht₁⟩, hy'⟩ : ∃ z, z = Ψ ⟨y, hb₀, ht₀⟩ := ⟨_, rfl⟩
    rw [← hy'] at htw ⊢
    have hfit := fun A : PlaneWeb => fits_rootLevel A a
    have eW : transferWeight W y * rootGauge Γ a =
        rootGauge Γ' a * y.openWeight (rootLevel a cΓ) (rootLevel a cΓ') := by
      have e := SlabFoam.transferWeight_mul_levelGauge_of_fits W.toSlab y
        (L₀ := rootLevel a cΓ) (L₁ := rootLevel a cΓ')
        (show IsFillable (W.bottomPigments y) from hb₀.symm ▸ C.fillable)
        (show IsFillable (W.topPigments y) from ht₀.symm ▸ C.fillableTop)
        (show (rootLevel a cΓ).Fits (W.bottomPigments y) from hb₀.symm ▸ hfit Γ)
        (show (rootLevel a cΓ').Fits (W.topPigments y) from ht₀.symm ▸ hfit Γ')
      rw [SlabFoam.transferWeight_toSlab W y (hb₀ ▸ C.fillable) (ht₀ ▸ C.fillableTop),
        SlabFoam.bottomPigments_toSlab, SlabFoam.topPigments_toSlab, hb₀, ht₀] at e
      exact e
    have eV : transferWeight V y' * rootGauge Δ a =
        rootGauge Δ' a * y'.openWeight (rootLevel a cΔ) (rootLevel a cΔ') := by
      have e := SlabFoam.transferWeight_mul_levelGauge_of_fits V.toSlab y'
        (L₀ := rootLevel a cΔ) (L₁ := rootLevel a cΔ')
        (show IsFillable (V.bottomPigments y') from hb₁.symm ▸ C.fillable')
        (show IsFillable (V.topPigments y') from ht₁.symm ▸ C.fillableTop')
        (show (rootLevel a cΔ).Fits (V.bottomPigments y') from hb₁.symm ▸ hfit Δ)
        (show (rootLevel a cΔ').Fits (V.topPigments y') from ht₁.symm ▸ hfit Δ')
      rw [SlabFoam.transferWeight_toSlab V y' (hb₁ ▸ C.fillable') (ht₁ ▸ C.fillableTop'),
        SlabFoam.bottomPigments_toSlab, SlabFoam.topPigments_toSlab, hb₁, ht₁] at e
      exact e
    have ev := SlabFoam.hasEvenSurfaces_of_fillable W.toSlab y (L₀ := rootLevel a cΓ)
      (L₁ := rootLevel a cΓ') (show IsFillable (W.bottomPigments y) from hb₀.symm ▸ C.fillable)
      (show IsFillable (W.topPigments y) from ht₀.symm ▸ C.fillableTop)
      (show (rootLevel a cΓ).HasParity (W.bottomPigments y) from hb₀.symm ▸ (hfit Γ).parity)
      (show (rootLevel a cΓ').HasParity (W.topPigments y) from ht₀.symm ▸ (hfit Γ').parity)
    have ev' := SlabFoam.hasEvenSurfaces_of_fillable V.toSlab y' (L₀ := rootLevel a cΔ)
      (L₁ := rootLevel a cΔ') (show IsFillable (V.bottomPigments y') from hb₁.symm ▸ C.fillable')
      (show IsFillable (V.topPigments y') from ht₁.symm ▸ C.fillableTop')
      (show (rootLevel a cΔ).HasParity (V.bottomPigments y') from hb₁.symm ▸ (hfit Δ).parity)
      (show (rootLevel a cΔ').HasParity (V.topPigments y') from ht₁.symm ▸ (hfit Δ').parity)
    have hχ : ∀ P : Finset (Fin N) → Prop,
        eulerChar V.vertex (Finset.univ.filter fun t => P (y'.pigments t)) =
          eulerChar W.vertex (Finset.univ.filter fun t => P (y.pigments t)) := fun P =>
      C.eulerChar_monochrome_eq (hthin Γ (by simp)) (hthin Δ (by simp)) P hW hV hb₀ hb₁ htw
    have hm : ∀ i, eulerChar V.vertex (y'.monochrome i) = eulerChar W.vertex (y.monochrome i) :=
      fun i => by
        convert hχ (fun s => i ∈ s) using 3 <;> (ext t; simp [Colouring.monochrome])
    have hb2 : ∀ i j, eulerChar V.vertex (y'.bichrome i j) = eulerChar W.vertex (y.bichrome i j) :=
      fun i j => by
        convert hχ (fun s => ¬ (i ∈ s ↔ j ∈ s)) using 3 <;> (ext t; simp [Colouring.bichrome])
    have hpar : Even ((cΔ' - cΔ) - (cΓ' - cΓ)) := by
      obtain ⟨u, hu⟩ := ev.mono a
      obtain ⟨v, hv⟩ := ev'.mono a
      change eulerChar V.vertex (y'.monochrome a) + _ - _ = _ at hv
      change eulerChar W.vertex (y.monochrome a) + _ - _ = _ at hu
      rw [hm a] at hv
      simp only [rootLevel, if_true] at hu hv
      exact ⟨v - u, by omega⟩
    refine ⟨?_, hpar⟩
    obtain ⟨j, hj⟩ := hpar
    have hkj : k = j := by omega
    have hcircle : ∀ p ∈ pigmentPairs N, y'.openCircleCount p.1 p.2 ∅ ∅ =
        y.openCircleCount p.1 p.2 ∅ ∅ := fun p hp => by
      have hlt := (Finset.mem_filter.1 hp).2
      have e₁ := openCircleCount_eq (RootValue.hasWalls_of_isRealizedBy C.strict C.closed hW)
        C.strict C.arcs (fun p _ => not_isVertex_of_thin (hthin Γ (by simp)) p) (fun p _ => not_isVertex_of_thin (hthin Γ' (by simp)) p) y hb₀ ht₀
        C.fillable C.fillableTop (hfit Γ) (hfit Γ') hlt
      have e₂ := openCircleCount_eq (RootValue.hasWalls_of_isRealizedBy C.strict C.closed hV)
        C.strict C.arcs' (fun p _ => not_isVertex_of_thin (hthin Δ (by simp)) p) (fun p _ => not_isVertex_of_thin (hthin Δ' (by simp)) p) y' hb₁ ht₁
        C.fillable' C.fillableTop' (hfit Δ) (hfit Δ') hlt
      simp only [rootLevel] at e₁ e₂
      rw [e₁, e₂, C.innerCircleCount_eq hW hV hb₀ ht₀ hb₁ ht₁ htw]
      simp only [crossings_monochrome hlt]
    have hsign : y'.openSign (rootLevel a cΔ) (rootLevel a cΔ') =
        y.openSign (rootLevel a cΓ) (rootLevel a cΓ') + ((a : ℕ) + 1 : ℤ) * k := by
      have hone : ((a : ℕ) + 1 : ℤ) * k =
          ∑ i : Fin N, ((i : ℕ) + 1 : ℤ) * if i = a then k else 0 := by simp
      unfold Colouring.openSign
      rw [hone, add_right_comm, ← Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_)
        (Finset.sum_congr rfl fun p hp => ?_)
      · rw [← mul_add]
        congr 1
        refine (ediv_two_eq_add (k := if i = a then 2 * k else 0) ?_ (ev.mono i)).trans ?_
        · change eulerChar V.vertex (y'.monochrome i) + _ - _ =
            eulerChar W.vertex (y.monochrome i) + _ - _ + if i = a then 2 * k else 0
          rw [hm i]
          by_cases hi : i = a <;> simp only [rootLevel, hi, if_true, if_false]
          · omega
          · ring
        · congr 1
          split_ifs <;> omega
      · simp only [rootLevel]
        rw [hcircle p hp]
    have hden : y'.openDenominator (rootLevel a cΔ) (rootLevel a cΔ') =
        y.openDenominator (rootLevel a cΓ) (rootLevel a cΓ') *
          ((-1) ^ (a : ℕ) * ∏ j ∈ Finset.univ.erase a, diagonal ℤ a j) ^ k := by
      rw [← FoamCat.prod_pigmentPairs_mem, ← Finset.prod_zpow, Finset.prod_filter,
        Colouring.openDenominator, Colouring.openDenominator, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hne := (Finset.mem_filter.1 hp).2.ne
      have e := ediv_two_eq_add (k := if p.1 = a ∨ p.2 = a then 2 * k else 0)
        (b := eulerChar V.vertex (y'.bichrome p.1 p.2) + (rootLevel a cΔ').bi p.1 p.2 -
          (rootLevel a cΔ).bi p.1 p.2) (by
            change _ = eulerChar W.vertex (y.bichrome p.1 p.2) + _ - _ + _
            rw [hb2]
            by_cases hi : p.1 = a ∨ p.2 = a <;> simp only [rootLevel, hi, if_true, if_false]
            · omega
            · ring) (ev.bi p.1 p.2 (Finset.mem_filter.1 hp).2)
      rw [e]
      split_ifs with hi
      · rw [zpow_add₀ (algebraMap_X_sub_X_ne_zero hne),
          show (2 * k) / 2 = k by omega]
        simp [diagonal]
      · simp
    have how : y'.openWeight (rootLevel a cΔ) (rootLevel a cΔ') =
        sphereRoot a ^ k * y.openWeight (rootLevel a cΓ) (rootLevel a cΓ') := by
      have hs : sphereRoot a ^ k = (-1) ^ (((a : ℕ) + 1 : ℤ) * k) /
          ((-1) ^ (a : ℕ) * ∏ j ∈ Finset.univ.erase a, diagonal ℤ a j) ^ k := by
        rw [zpow_mul, ← div_zpow, sphereRoot]
        congr 1
        rw [show ((a : ℕ) + 1 : ℤ) = (((a : ℕ) + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast,
          pow_succ, mul_div_mul_left _ _ (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)), neg_div,
          one_div]
      rw [Colouring.openWeight, Colouring.openWeight, hsign, hden, hs,
        zpow_add₀ (by norm_num), div_mul_div_comm]
      ring
    linear_combination rootGauge Γ' a * eV - (sphereRoot a ^ k * rootGauge Δ' a) * eW +
      rootGauge Γ' a * rootGauge Δ' a * how
  constructor
  · simp only [colourMatrix, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_subtype
        (p := fun y' => V.bottomPigments y' = monochrome a ∧ V.topPigments y' = monochrome a)
        _ (fun _ => by simp),
      Finset.sum_subtype
        (p := fun y => W.bottomPigments y = monochrome a ∧ W.topPigments y = monochrome a)
        _ (fun _ => by simp), ← Ψ.sum_comp]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [(hΨ y).2]
    linear_combination (algebraMap (MvPolynomial (Fin N) ℤ)
      (FractionRing (MvPolynomial (Fin N) ℤ)) (W.numerator y.1)) * (key y).1
  · intro hne
    obtain ⟨y, hy, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ.filter _) hne
    exact (key ⟨y, (Finset.mem_filter.1 hy).2⟩).2

end FloerLinks.Locality
