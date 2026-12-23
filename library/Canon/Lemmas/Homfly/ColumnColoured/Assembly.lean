/-
The symmetrised cable and the coloured invariant of columns.
-/
import Canon.Lemmas.Homfly.ColumnColoured.CableSum
import Canon.Lemmas.Homfly.ColumnColoured.EulerTrace
import Canon.Lemmas.Homfly.ColumnColoured.Framing
import Canon.Lemmas.Homfly.SymmetricColoured.Transpose

/-!
# The symmetrised cable and the coloured invariant of columns

Let a word close to a link with framings `φ c`, its components coloured by numbers `μ c`, and let
every strand be cabled by its number.  The framed HOMFLY traces of the cable times the positive
braids of the permutations inside the cables, weighted by `q ^ ℓ`, add up to
`∏_a (∑ π, q ^ (2 ℓ(π))) ∏_c (a ^ μ c q ^ (μ c (μ c - 1))) ^ φ c` times the image under
`q ↦ -q⁻¹` of the invariant of the link coloured by columns with `μ c` cells.  The same holds for
Euler characteristics of triply graded homology in a field with injective series.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Homfly.ColumnColoured.sum_skeinTrace_cable_column`: in `ℚ(a, q)`.
* `Homfly.ColumnColoured.sum_braidEuler_cable_column`: with Euler characteristics.
-/

noncomputable section

namespace Homfly.ColumnColoured

open HeckeAlgebraB HeckeAlgebraB.ContentRep Garside.Perm Braid YoungDiagram Soergel
open LMOV.Cable (colouredValue colouredBundled natWord natLab colourAt admissible_q_sq)
open scoped Manifold

/-- **Traces of braids commute with homomorphisms of fields.** -/
theorem map_skeinTrace_ofBraid {K F : Type*} [Field K] [Field F] (f : K →+* F) {v s : Kˣ}
    {v' s' : Fˣ} (hv : f (v : K) = v')
    (hz : f ((s : K) - (s : K)⁻¹) = (s' : F) - (s' : F)⁻¹) (n : ℕ) (β : BraidGroup n) :
    f (skeinTrace 1 v s n (SkeinAlgebra.ofBraid _ _ β)) =
      skeinTrace 1 v' s' n (SkeinAlgebra.ofBraid _ _ β) := by
  let _ : Invertible (1 : K) := invertibleOne
  let _ : Invertible (1 : F) := invertibleOne
  rw [skeinTrace_ofBraid 1 v s (IsOcneanuTrace.mk (Induced.family_one _) (Induced.family_incl _)
      (Induced.family_comm _) (Induced.family_mid _)),
    skeinTrace_ofBraid 1 v' s' (IsOcneanuTrace.mk (Induced.family_one _) (Induced.family_incl _)
      (Induced.family_comm _) (Induced.family_mid _)),
    map_mul, map_mul, map_pow, Induced.map_family_braidHom f _ _ hz
      (show f (((s : K) - (s : K)⁻¹) / (1 - (v : K) ^ 2)) =
        ((s' : F) - (s' : F)⁻¹) / (1 - (v' : F) ^ 2) by
        rw [map_div₀, hz, map_sub f 1, map_one f, map_pow, hv]),
    circleValue, circleValue, map_div₀, hz, map_sub f _ (v : K), map_inv₀, hv]
  simp

variable {k m : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
  {w : List (Fin (m - 1) × Bool)} {e : Fin k → ReshetikhinTuraev.Component w}
  {lab : Fin m → Fin k} {φ : Fin k → ℤ}

/-- The idempotent of a colour that is a column. -/
theorem shapeIdem_of_eq_column {K : Type*} [Field K] {s : Kˣ} (ht : Admissible (s ^ 2))
    {S : YoungDiagram} {r : ℕ} (h : S = (Std.column r).shape) :
    LMOV.Congruence.shapeIdem ht S.card S = signIdem ht S.card := by
  subst h
  have key : ∀ n, n = r → LMOV.Congruence.shapeIdem ht n (Std.column r).shape = signIdem ht n := by
    rintro n rfl
    exact shapeIdem_column ht n
  exact key _ (Std.card_shape _)

/-- The antisymmetrised cable at `q`. -/
theorem sum_skeinTrace_cable_antisymmetrised (hfc : IsFramedClosure w ⟨L.toSphere, φ⟩ e)
    (he : ∀ x, e (lab x) = ReshetikhinTuraev.Component.mk w x)
    {W : (Fin k → YoungDiagram) → AQField} (hW : IsColouredHomfly L W) (μ : Fin k → ℕ)
    {sz : Fin m → ℕ} (hsz : ∀ a, sz a = μ (lab a)) {M : ℕ} (hM : ∑ a, sz a = M) :
    ∑ x ∈ Finset.univ.filter (fun x : Equiv.Perm (Fin M) => ∀ y,
        ((cableSlot sz hM (Equiv.refl _)).symm (x y)).1 =
          ((cableSlot sz hM (Equiv.refl _)).symm y).1),
        (-((AQField.q⁻¹ : AQFieldˣ) : AQField)) ^ invCount x *
          skeinTrace 1 AQField.a⁻¹ AQField.q M (SkeinAlgebra.ofBraid _ _
            (cableBraid sz hM w (Equiv.refl _) * Hecke.positivePermBraid x)) =
      (∏ a, columnFactor AQField.q (sz a)) *
        (((AQField.a ^ (∑ c, φ c * μ c) *
            AQField.q ^ (-∑ c, φ c * ((μ c : ℤ) * ((μ c : ℤ) - 1))) : AQFieldˣ) : AQField) *
          W fun c => (Std.column (μ c)).shape) := by
  classical
  have hinj : Function.Injective e := hfc.bijective.1
  have hlab : ∀ x, lab (strandPerm w x) = lab x := fun x => hinj (by
    rw [he, he, ReshetikhinTuraev.Component.mk_strandPerm])
  have hsurj : ∀ c, ∃ x, lab x = c := fun c => by
    obtain ⟨x, hx⟩ := ReshetikhinTuraev.Component.mk_surjective w (e c)
    exact ⟨x, hinj ((he x).trans hx)⟩
  have hcyc : ∀ x y, lab x = lab y → (strandPerm w).SameCycle x y := fun x y h =>
    (ReshetikhinTuraev.Component.mk_eq_mk_iff w _ _).1 (by rw [← he, ← he, h])
  rw [← colouredValue_column hfc hlab he hsurj hcyc hW μ]
  set A : Fin k → YoungDiagram := fun c => (Std.column (μ c)).shape with hA
  have hcol : ∀ a : Fin m, colourAt A (natLab lab a) = (Std.column (μ (lab a))).shape := fun a => by
    rw [LMOV.Cable.natLab_val, LMOV.Cable.colourAt_val]
  have hB := LMOV.Cable.isValid_colouredBundled hlab hcyc A
  obtain rfl : sz = fun a : Fin m => (colourAt A (natLab lab a)).card := funext fun a => by
    rw [hsz, hcol]
    exact (Std.card_shape _).symm
  choose f hf using hsurj
  obtain rfl : M = (colouredBundled m (natWord w) (natLab lab) A).strands
      (colouredBundled m (natWord w) (natLab lab) A).classes :=
    hM.symm.trans ((LMOV.Cable.sum_eq_offset _ _ fun a : Fin m =>
      LMOV.Configuration.Bundled.sizes_eq_size
        (B := colouredBundled m (natWord w) (natLab lab) A) a.isLt
        (Finset.mem_image_of_mem _ (Finset.mem_range.2 a.isLt))).trans rfl)
  refine sum_skeinTrace_cable_eq_value AQField.a⁻¹ admissible_q_sq hB (w := w) rfl
    (fun a => ?_) f (fun a => ⟨lab a, ?_, fun c h => ?_⟩)
    (fun a => ⟨lab a, hcyc _ _ (hf _)⟩)
    (fun c => LMOV.Congruence.shapeIdem admissible_q_sq ((colourAt A c).card) (colourAt A c))
    (fun c => shapeIdem_of_eq_column _ (hcol (f c))) hM
  · show natLab lab _ = natLab lab _
    rw [LMOV.Cable.natLab_val, LMOV.Cable.natLab_val, hlab]
  · show natLab lab _ = natLab lab _
    rw [LMOV.Cable.natLab_val, LMOV.Cable.natLab_val, hf]
  · have h' : natLab lab (f c) = natLab lab a := h
    rw [LMOV.Cable.natLab_val, LMOV.Cable.natLab_val, hf] at h'
    exact Fin.ext h'

/-- **The symmetrised cable is the coloured invariant of columns at `-q⁻¹`.** -/
theorem sum_skeinTrace_cable_column (hfc : IsFramedClosure w ⟨L.toSphere, φ⟩ e)
    (he : ∀ x, e (lab x) = ReshetikhinTuraev.Component.mk w x)
    {W : (Fin k → YoungDiagram) → AQField} (hW : IsColouredHomfly L W) (μ : Fin k → ℕ)
    {sz : Fin m → ℕ} (hsz : ∀ a, sz a = μ (lab a)) {M : ℕ} (hM : ∑ a, sz a = M) :
    ∑ x ∈ Finset.univ.filter (fun x : Equiv.Perm (Fin M) => ∀ y,
        ((cableSlot sz hM (Equiv.refl _)).symm (x y)).1 =
          ((cableSlot sz hM (Equiv.refl _)).symm y).1),
        (AQField.q : AQField) ^ invCount x *
          skeinTrace 1 AQField.a⁻¹ AQField.q M (SkeinAlgebra.ofBraid _ _
            (cableBraid sz hM w (Equiv.refl _) * Hecke.positivePermBraid x)) =
      (∏ a, ∑ π : Equiv.Perm (Fin (sz a)), ((AQField.q : AQField) ^ 2) ^ invCount π) *
        (((AQField.a ^ (∑ c, φ c * μ c) *
            AQField.q ^ (∑ c, φ c * ((μ c : ℤ) * ((μ c : ℤ) - 1))) : AQFieldˣ) : AQField) *
          SymColour.flipQ (W fun c => (Std.column (μ c)).shape)) := by
  have hq : SymColour.flipQ ((AQField.q⁻¹ : AQFieldˣ) : AQField) = -(AQField.q : AQField) := by
    rw [map_units_inv SymColour.flipQ, SymColour.flipQ_q, Units.val_inv_eq_inv_val, inv_neg,
      inv_inv]
  have hz : SymColour.flipQ ((AQField.q : AQField) - (AQField.q : AQField)⁻¹) =
      (AQField.q : AQField) - (AQField.q : AQField)⁻¹ := by
    rw [map_sub, ← Units.val_inv_eq_inv_val, hq, SymColour.flipQ_q]
    ring
  have hv : SymColour.flipQ ((AQField.a⁻¹ : AQFieldˣ) : AQField) = (AQField.a⁻¹ : AQFieldˣ) := by
    rw [map_units_inv SymColour.flipQ, SymColour.flipQ_a, Units.val_inv_eq_inv_val]
  have h := congrArg SymColour.flipQ (sum_skeinTrace_cable_antisymmetrised hfc he hW μ hsz hM)
  simp only [map_sum, map_mul SymColour.flipQ, map_pow, map_neg, hq, neg_neg, neg_sq, map_prod, columnFactor,
    map_skeinTrace_ofBraid SymColour.flipQ hv hz, Units.val_mul, Units.val_zpow_eq_zpow_val,
    map_zpow₀, SymColour.flipQ_a, SymColour.flipQ_q] at h
  rw [h]
  have heven : Even (∑ c, φ c * ((μ c : ℤ) * ((μ c : ℤ) - 1))) :=
    Finset.even_sum _ fun c _ => (Int.even_mul_pred_self _).mul_left _
  simp only [Units.val_mul, Units.val_zpow_eq_zpow_val]
  rw [Units.val_inv_eq_inv_val, heven.neg.neg_zpow, inv_zpow', neg_neg]

/-- **Euler characteristics of the symmetrised cable.**  Let `ι` carry Laurent series injectively
into a field, `A` and `Q` being the images of `a` and `q`, and let `Ψ` map `ℚ(a, q)` there by
`a ↦ A`, `q ↦ Q`. -/
theorem sum_braidEuler_cable_column {F : Type*} [Field F]
    {ι : LaurentSeries (LaurentPolynomial ℤ) →+* F} (hι : Function.Injective ι) {A Q : Fˣ}
    (hA : (A : F) = ι (HahnSeries.C (LaurentPolynomial.T 1)))
    (hQ : (Q : F) = ι (HahnSeries.single 1 1)) {Ψ : AQField →+* F}
    (hΨa : Ψ AQField.a = A) (hΨq : Ψ AQField.q = Q) (hfc : IsFramedClosure w ⟨L.toSphere, φ⟩ e)
    (he : ∀ x, e (lab x) = ReshetikhinTuraev.Component.mk w x)
    {W : (Fin k → YoungDiagram) → AQField} (hW : IsColouredHomfly L W) (μ : Fin k → ℕ)
    {sz : Fin m → ℕ} (hsz : ∀ a, sz a = μ (lab a)) {M : ℕ} (hM : ∑ a, sz a = M) (hM1 : 1 ≤ M) :
    ∑ x ∈ Finset.univ.filter (fun x : Equiv.Perm (Fin M) => ∀ y,
        ((cableSlot sz hM (Equiv.refl _)).symm (x y)).1 =
          ((cableSlot sz hM (Equiv.refl _)).symm y).1),
        (Q : F) ^ invCount x * ((A : F) ^ SymColour.braidExp
            (cableBraid sz hM w (Equiv.refl _) * Hecke.positivePermBraid x) *
          ι (braidEuler ⟨M, cableBraid sz hM w (Equiv.refl _) * Hecke.positivePermBraid x⟩)) =
      (∏ a, ∑ π : Equiv.Perm (Fin (sz a)), ((Q : F) ^ 2) ^ invCount π) *
        ((A : F) ^ (∑ c, φ c * μ c) *
            (Q : F) ^ (∑ c, φ c * ((μ c : ℤ) * ((μ c : ℤ) - 1))) *
          Ψ (SymColour.flipQ (W fun c => (Std.column (μ c)).shape))) := by
  have hv : Ψ ((AQField.a⁻¹ : AQFieldˣ) : AQField) = (A⁻¹ : Fˣ) := by
    rw [map_units_inv Ψ, hΨa, Units.val_inv_eq_inv_val]
  have hz : Ψ ((AQField.q : AQField) - (AQField.q : AQField)⁻¹) = (Q : F) - (Q : F)⁻¹ := by
    rw [map_sub, map_inv₀, hΨq]
  have h := congrArg Ψ (sum_skeinTrace_cable_column hfc he hW μ hsz hM)
  simp only [map_sum, map_mul Ψ, map_pow, map_prod, Units.val_mul, Units.val_zpow_eq_zpow_val,
    map_zpow₀, hΨa, hΨq, map_skeinTrace_ofBraid Ψ hv hz,
    skeinTrace_ofBraid_eq_braidEuler hι hA hQ hM1] at h
  exact h

end Homfly.ColumnColoured
