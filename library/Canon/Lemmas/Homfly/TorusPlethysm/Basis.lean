/-
The closed idempotents as a basis of the positive part of the skein of the annulus.
-/
import Canon.Lemmas.Hecke.Seminormal.BaseChange
import Canon.Lemmas.Hecke.SkeinDescent
import Canon.Lemmas.Homfly.Annulus.SchurValues
import Canon.Lemmas.Homfly.ClosedSkeinMap
import Canon.Lemmas.Homfly.TorusPlethysm.GradedEndomorphism
import Canon.Lemmas.Homfly.TorusSatelliteValue
import Canon.Lemmas.SymmetricFunction.CompleteFunctions

/-!
# The closed idempotents over a ring inside a field

Let `σ` be an injective homomorphism from a ring `R` to a field in which the image of `s` is
transcendental, `s ^ 2` admissible in `R`, and let `Q μ` be elements of the skein of the annulus
over `R` whose images are the closed idempotents of Aiston and Morton.  The closure of every
braid is a combination of the `Q μ` with coefficients in `R`, read off the seminormal matrix, so
the `Q μ` span the closed braids, and they are the images of the Schur functions under an injective
algebra map, as soon as the polynomial map of Turaev over the field is injective.

## Main results

* `Homfly.TorusPlethysm.closure_heckeToSkein_eq_sum`: closures over the field.
* `Homfly.TorusPlethysm.injOn_map_iSup_closureSpan`: the change of coefficients is injective.
* `Homfly.TorusPlethysm.braidClosure_mem_span`: closed braids are combinations of the `Q μ`.
* `Homfly.TorusPlethysm.exists_algebraMap_schur`: the isomorphism with the symmetric functions.
-/

noncomputable section

namespace Homfly.TorusPlethysm

open HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram MvPolynomial Annulus

/-- A trace has one value at the diagonal matrix units of tableaux of one shape. -/
theorem map_matUnit_self_congr {R : Type*} [CommRing R] {t : Rˣ} (ht : Admissible t) {n : ℕ}
    {C : Type*} [AddCommGroup C] [Module R C] (φ : HeckeAlgebraB R ((t : R) - 1) t n →ₗ[R] C)
    (hφ : ∀ a b, φ (a * b) = φ (b * a)) {P U : Std n} (h : P.shape = U.shape) :
    φ (matUnit ht P P) = φ (matUnit ht U U) := by
  have e1 := matUnit_mul_matUnit ht (U := P) (V := U) (V' := U) (W := P) h h.symm
  have e2 := matUnit_mul_matUnit ht (U := U) (V := P) (V' := P) (W := U) h.symm h
  rw [if_pos rfl] at e1 e2
  rw [← e1, hφ, e2]

section Field

variable {K : Type} [Field K] [CharZero K] {x s : Kˣ} {v : Kˣ} {z : K}
  (hs : Transcendental ℤ (s : K)) (hz : z = (s : K) - ((s⁻¹ : Kˣ) : K))
  {Q : YoungDiagram → ClosedSkein region x v z}
  (hQ : ∀ (ν : YoungDiagram) (α : K),
    braidSkeinClass ((x⁻¹ : Kˣ) : K) z ν.cells.card (aistonMortonSum x s ν) *
        braidSkeinClass ((x⁻¹ : Kˣ) : K) z ν.cells.card (aistonMortonSum x s ν) =
      α • braidSkeinClass ((x⁻¹ : Kˣ) : K) z ν.cells.card (aistonMortonSum x s ν) →
    Q ν = α⁻¹ • closure x v z _
      (braidSkeinClass ((x⁻¹ : Kˣ) : K) z ν.cells.card (aistonMortonSum x s ν)))

include hs hQ in
/-- The closure of a diagonal matrix unit is the closed idempotent of its shape. -/
theorem closure_heckeToSkein_matUnit (ht : Admissible (s * s)) {n : ℕ} (U : Std n) :
    closure x v z n (heckeToSkein x s hz n (matUnit ht U U)) = Q U.shape := by
  have key : ∀ (ν : YoungDiagram) (m : ℕ), ν.cells.card = m → ∀ P : Std m, P.shape = ν →
      closure x v z m (heckeToSkein x s hz m (matUnit ht P P)) = Q ν := by
    rintro ν m rfl P hP
    obtain ⟨-, α, -, hα⟩ := exists_smul_mul_self x s hz hs ν
    have hα' := hα
    rw [← aistonMortonAt_self] at hα'
    obtain ⟨P', q, hP', hq, hφq⟩ :=
      exists_normalised_heckeElt (C := ClosedSkein region x v z) s hz hs ht ν rfl hα'
    let φ := (closure x v z ν.cells.card).comp (heckeToSkein x s hz ν.cells.card).toLinearMap
    have hφ : ∀ a b, φ (a * b) = φ (b * a) := fun a b => by
      show closure x v z _ (heckeToSkein x s hz _ (a * b)) =
        closure x v z _ (heckeToSkein x s hz _ (b * a))
      rw [map_mul (heckeToSkein x s hz _), map_mul (heckeToSkein x s hz _), closure_mul_comm]
    show φ (matUnit ht P P) = _
    rw [map_matUnit_self_congr ht φ hφ (hP.trans hP'.symm), ← hφq φ hφ]
    show closure x v z _ (heckeToSkein x s hz _ q) = _
    rw [hq, map_smul, aistonMortonAt_self, hQ ν α hα]
  exact key _ n U.card_shape U rfl

include hs hQ in
/-- **Closures over the field.**  The closure of an element of the Hecke algebra is the sum of the
closed idempotents of the shapes with the diagonal seminormal entries as coefficients. -/
theorem closure_heckeToSkein_eq_sum (ht : Admissible (s * s)) {n : ℕ}
    (y : HeckeAlgebraB K (((s * s : Kˣ) : K) - 1) ((s * s : Kˣ) : K) n) :
    closure x v z n (heckeToSkein x s hz n y) =
      ∑ U : Std n, seminormalRep ht n y U U • Q U.shape := by
  classical
  conv_lhs => rw [eq_sum_matUnit ht y]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [Fintype.sum_eq_single U fun V hV => ?_, closure_heckeToSkein_matUnit hs hz hQ ht U]
  by_cases h : U.shape = V.shape
  · have e1 := matUnit_mul_matUnit ht (U := U) (V := U) (V' := U) (W := V) rfl h
    have e2 := matUnit_mul_matUnit ht (U := U) (V := V) (V' := U) (W := U) h rfl
    rw [if_pos rfl] at e1
    rw [if_neg hV] at e2
    rw [← e1, map_mul (heckeToSkein x s hz n), closure_mul_comm,
      ← map_mul (heckeToSkein x s hz n), e2, map_zero, map_zero, smul_zero]
  · rw [matUnit_of_shape_ne ht h, map_zero, map_zero, smul_zero]

end Field

/-- The seminormal matrix of a braid commutes with the change of coefficients. -/
theorem seminormalRep_braidHom_map {R K : Type*} [CommRing R] [CommRing K] (σ : R →+* K)
    {t : Rˣ} (ht : Admissible t) {t' : Kˣ} (he : Units.map (σ : R →* K) t = t')
    (ht' : Admissible t') {n : ℕ} (β : Braid.BraidGroup n) :
    seminormalRep ht' n (braidHom ((t' : K) - 1) (t' : K) n β) =
      (seminormalRep ht n (braidHom ((t : R) - 1) (t : R) n β)).map σ := by
  subst he
  have h : (mapUnit σ t n).toMonoidHom.comp (braidHom ((t : R) - 1) (t : R) n) =
      braidHom (((Units.map (σ : R →* K) t : Kˣ) : K) - 1)
        ((Units.map (σ : R →* K) t : Kˣ) : K) n :=
    Braid.BraidGroup.monoidHom_ext fun i => by
      rw [MonoidHom.comp_apply, braidHom_σ, braidHom_σ]
      exact mapUnit_T σ t i
  rw [← h]
  exact seminormalRep_mapUnit σ ht _

/-- The change of coefficients of the Schur functions. -/
theorem map_schur_coeff {R S : Type*} [CommRing R] [CommRing S] (σ : R →+* S) (μ : YoungDiagram) :
    MvPolynomial.map σ (SymmetricFunction.schur R μ) = SymmetricFunction.schur S μ := by
  let h : ℕ → MvPolynomial ℕ S := fun k => if k = 0 then 1 else X (k - 1)
  have e := JacobiTrudi.map_schur (RingHom.id (MvPolynomial ℕ S)) (h := h) (if_pos rfl)
    (fun m => by simp [h]) μ le_rfl
  rw [RingHom.id_apply] at e
  rw [e]
  exact JacobiTrudi.map_schur (MvPolynomial.map σ) (h := h) (if_pos rfl)
    (fun m => by simp [h]) μ le_rfl

variable {R : Type*} [CommRing R] {K : Type} [Field K] {σ : R →+* K} {x v s : Rˣ} {z : R}
  {x' v' s' : Kˣ} {z' : K} (h : ParamMap σ x v z x' v' z')

/-- Turaev's polynomial map: it sends `X j` to the closed cycle of `j + 1` strands. -/
theorem exists_turaevMap (x v : Rˣ) (z : R) :
    ∃ f : MvPolynomial ℕ R →ₗ[R] ClosedSkein region x v z,
      (∀ p q, f (p * q) = mul x v z (f p) (f q)) ∧
      f 1 = ClosedSkein.mk x v z (ClosedLink.empty region) ∧
      (∀ j, f (X j) = braidClosure x v z
        ((List.finRange (j + 1 - 1)).map (Braid.BraidGroup.σ (n := j + 1))).prod) ∧
      (∀ n, (weightedHomogeneousSubmodule R cycleWeight n).map f = closureSpan x v z n) ∧
      LinearMap.range f = ⨆ n, closureSpan x v z n := by
  obtain ⟨f, hmul, hf1, hX⟩ := exists_polynomialMap (mul x v z)
    (ClosedSkein.mk x v z (ClosedLink.empty region))
    (fun j => braidClosure x v z ((List.finRange (j + 1 - 1)).map
      (Braid.BraidGroup.σ (n := j + 1))).prod) mul_assoc' empty_mul mul_comm'
  have hdeg : ∀ n, (weightedHomogeneousSubmodule R cycleWeight n).map f = closureSpan x v z n :=
    fun n => (map_weightedHomogeneousSubmodule_eq_range (closure x v z)
      (by rw [← map_one (SkeinAlgebra.ofBraid ((x⁻¹ : Rˣ) : R) z), closure_ofBraid,
        braidClosure_zero])
      (fun n α β => by rw [closure_ofBraid, closure_ofBraid, braidClosure_mul_comm])
      (fun p m hp β => by
        rw [closure_ofBraid, closure_ofBraid]
        exact braidClosure_cast_mul_cycle x v z p m hp β)
      hmul hf1 hX n).trans (range_closure x v z)
  exact ⟨f, hmul, hf1, hX, hdeg, by rw [range_eq_iSup_map (w := cycleWeight)]; simp only [hdeg]⟩

/-- Two multiplicative maps that agree on the generators agree. -/
theorem eq_of_mul_eq {f g : MvPolynomial ℕ R → ClosedSkein region x' v' z'}
    {μ : ClosedSkein region x' v' z' → ClosedSkein region x' v' z' → ClosedSkein region x' v' z'}
    (hμ : ∀ p q, f (p * q) = μ (f p) (f q)) (hμ' : ∀ p q, g (p * q) = μ (g p) (g q))
    (hadd : ∀ p q, f (p + q) = f p + f q) (hadd' : ∀ p q, g (p + q) = g p + g q)
    (hC : ∀ r, f (C r) = g (C r)) (hX : ∀ j, f (X j) = g (X j)) (P : MvPolynomial ℕ R) :
    f P = g P := by
  induction P using MvPolynomial.induction_on with
  | C r => exact hC r
  | add p q hp hq => rw [hadd, hadd', hp, hq]
  | mul_X p j hp => rw [hμ, hμ', hp, hX]

/-- A multiplicative map commutes with the change of coefficients as soon as it does so on the
generators. -/
theorem map_polynomialMap {f : MvPolynomial ℕ R →ₗ[R] ClosedSkein region x v z}
    {g : MvPolynomial ℕ K →ₗ[K] ClosedSkein region x' v' z'}
    (hf : ∀ p q, f (p * q) = mul x v z (f p) (f q))
    (hf1 : f 1 = ClosedSkein.mk x v z (ClosedLink.empty region))
    (hg : ∀ p q, g (p * q) = mul x' v' z' (g p) (g q))
    (hg1 : g 1 = ClosedSkein.mk x' v' z' (ClosedLink.empty region))
    (hX : ∀ j, ClosedSkein.map h (f (X j)) = g (X j)) (P : MvPolynomial ℕ R) :
    ClosedSkein.map h (f P) = g (MvPolynomial.map σ P) :=
  eq_of_mul_eq (f := fun P => ClosedSkein.map h (f P)) (g := fun P => g (MvPolynomial.map σ P))
    (μ := fun a b => mul x' v' z' a b)
    (fun p q => by rw [hf, map_mul_skein]) (fun p q => by rw [map_mul, hg])
    (fun p q => by rw [map_add, map_add]) (fun p q => by rw [map_add, map_add])
    (fun r => by
      rw [MvPolynomial.map_C, ← mul_one (C r), ← smul_eq_C_mul, ← mul_one (C (σ r)),
        ← smul_eq_C_mul, map_smul, LinearMap.map_smulₛₗ, map_smul, hf1, ClosedSkein.map_mk, hg1])
    (fun j => by rw [MvPolynomial.map_X]; exact hX j) P

variable (hinj : Function.Injective σ)
  (hK : ∀ f : MvPolynomial ℕ K →ₗ[K] ClosedSkein region x' v' z',
    (∀ p q, f (p * q) = mul x' v' z' (f p) (f q)) →
    f 1 = ClosedSkein.mk x' v' z' (ClosedLink.empty region) →
    (∀ j, f (X j) = braidClosure x' v' z'
      ((List.finRange (j + 1 - 1)).map (Braid.BraidGroup.σ (n := j + 1))).prod) →
    Function.Injective f)

include hinj hK in
/-- **The change of coefficients is injective on the closed braids.** -/
theorem injOn_map_iSup_closureSpan :
    Set.InjOn (ClosedSkein.map h)
      ((⨆ n, closureSpan x v z n : Submodule R _) : Set (ClosedSkein region x v z)) := by
  obtain ⟨f, hmul, hf1, hX, -, hrange⟩ := exists_turaevMap x v z
  obtain ⟨g, hgmul, hg1, hgX, -, -⟩ := exists_turaevMap x' v' z'
  intro a ha b hb hab
  rw [← hrange] at ha hb
  obtain ⟨p, rfl⟩ := ha
  obtain ⟨q, rfl⟩ := hb
  rw [map_polynomialMap h hmul hf1 hgmul hg1 (fun j => by rw [hX, hgX, map_braidClosure]),
    map_polynomialMap h hmul hf1 hgmul hg1 (fun j => by rw [hX, hgX, map_braidClosure])] at hab
  rw [MvPolynomial.map_injective σ hinj (hK g hgmul hg1 hgX hab)]

include h hinj hK in
/-- Turaev's polynomial map over the ring is injective. -/
theorem turaevMap_injective {f : MvPolynomial ℕ R →ₗ[R] ClosedSkein region x v z}
    (hmul : ∀ p q, f (p * q) = mul x v z (f p) (f q))
    (hf1 : f 1 = ClosedSkein.mk x v z (ClosedLink.empty region))
    (hX : ∀ j, f (X j) = braidClosure x v z
      ((List.finRange (j + 1 - 1)).map (Braid.BraidGroup.σ (n := j + 1))).prod) :
    Function.Injective f := by
  obtain ⟨g, hgmul, hg1, hgX, -, -⟩ := exists_turaevMap x' v' z'
  intro p q hpq
  have hab := congrArg (ClosedSkein.map h) hpq
  rw [map_polynomialMap h hmul hf1 hgmul hg1 (fun j => by rw [hX, hgX, map_braidClosure]),
    map_polynomialMap h hmul hf1 hgmul hg1 (fun j => by rw [hX, hgX, map_braidClosure])] at hab
  exact MvPolynomial.map_injective σ hinj (hK g hgmul hg1 hgX hab)

variable [CharZero K] (hs' : σ s = s') (hz' : z' = (s' : K) - ((s'⁻¹ : Kˣ) : K))
  (hst : Transcendental ℤ (s' : K)) (htR : Admissible (s * s))
  {Q : YoungDiagram → ClosedSkein region x v z}
  (hQspan : ∀ μ, Q μ ∈ closureSpan x v z μ.cells.card)
  (hQ : ∀ (ν : YoungDiagram) (α : K),
    braidSkeinClass ((x'⁻¹ : Kˣ) : K) z' ν.cells.card (aistonMortonSum x' s' ν) *
        braidSkeinClass ((x'⁻¹ : Kˣ) : K) z' ν.cells.card (aistonMortonSum x' s' ν) =
      α • braidSkeinClass ((x'⁻¹ : Kˣ) : K) z' ν.cells.card (aistonMortonSum x' s' ν) →
    ClosedSkein.map h (Q ν) = α⁻¹ • closure x' v' z' _
      (braidSkeinClass ((x'⁻¹ : Kˣ) : K) z' ν.cells.card (aistonMortonSum x' s' ν)))

include hinj hK hs' hz' hst htR hQspan hQ in
/-- **Closed braids are combinations of the `Q μ`** of their numbers of strands. -/
theorem braidClosure_mem_span {n : ℕ} (β : Braid.BraidGroup n) :
    braidClosure x v z β ∈ Submodule.span R (Set.range fun U : Std n => Q U.shape) := by
  obtain ⟨ht', -⟩ := admissible_and_injective_eval₂ hst
  have he : Units.map (σ : R →* K) (s * s) = s' * s' := Units.ext (by
    simp [hs'])
  set e := Multiplicative.toAdd (Braid.BraidGroup.exponentSum n β)
  have hc : σ (((x⁻¹ * s) ^ (-e) : Rˣ) : R) = (((x'⁻¹ * s') ^ (-e) : Kˣ) : K) := by
    have hu : Units.map (σ : R →* K) (x⁻¹ * s) = x'⁻¹ * s' := Units.ext (by
      simp [hs', h.map_x])
    rw [← hu, ← map_zpow]
    rfl
  let a : Std n → R := fun U => (((x⁻¹ * s) ^ (-e) : Rˣ) : R) *
    seminormalRep htR n (braidHom (((s * s : Rˣ) : R) - 1) ((s * s : Rˣ) : R) n β) U U
  have key : ClosedSkein.map h (braidClosure x v z β) =
      ClosedSkein.map h (∑ U, a U • Q U.shape) := by
    have h1 := closure_heckeToSkein_eq_sum hst hz' hQ ht'
      (braidHom (((s' * s' : Kˣ) : K) - 1) ((s' * s' : Kˣ) : K) n β)
    rw [heckeToSkein_braidHom s' hz', map_smul, closure_ofBraid,
      seminormalRep_braidHom_map σ htR he ht'] at h1
    have h2 := congrArg (fun y => (((x'⁻¹ * s') ^ (-e) : Kˣ) : K) • y) h1
    simp only [smul_smul, ← Units.val_mul, ← zpow_add, e, neg_add_cancel, zpow_zero,
      Units.val_one, one_smul, Finset.smul_sum, Matrix.map_apply] at h2
    rw [map_braidClosure, h2, map_sum]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [LinearMap.map_smulₛₗ, map_mul, hc]
  have hmem : ∀ {m}, ∀ a ∈ closureSpan x v z m, a ∈ ⨆ k, closureSpan x v z k :=
    fun {m} a ha => Submodule.mem_iSup_of_mem m ha
  rw [injOn_map_iSup_closureSpan h hinj hK (hmem _ (Submodule.subset_span ⟨β, rfl⟩ :
      braidClosure x v z β ∈ closureSpan x v z n))
    (Submodule.sum_mem _ fun U _ => Submodule.smul_mem _ _ (hmem _ (hQspan _))) key]
  exact Submodule.sum_mem _ fun U _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨U, rfl⟩)

include hinj hK hs' hz' hst htR hQspan hQ in
/-- The `Q μ` span the closed braids. -/
theorem span_range_eq : Submodule.span R (Set.range Q) = ⨆ n, closureSpan x v z n := by
  refine le_antisymm (Submodule.span_le.2 ?_) (iSup_le fun n => Submodule.span_le.2 ?_)
  · rintro _ ⟨μ, rfl⟩
    exact Submodule.mem_iSup_of_mem μ.cells.card (hQspan μ)
  · rintro _ ⟨β, rfl⟩
    refine Submodule.span_mono ?_
      (braidClosure_mem_span h hinj hK hs' hz' hst htR hQspan hQ β)
    rintro _ ⟨U, rfl⟩
    exact ⟨U.shape, rfl⟩

include hinj hK hs' hz' hst htR hQspan hQ in
/-- **The isomorphism with the symmetric functions.** -/
theorem exists_algebraMap_schur :
    ∃ f : MvPolynomial ℕ R →ₗ[R] ClosedSkein region x v z,
      f 1 = ClosedSkein.mk x v z (ClosedLink.empty region) ∧
      (∀ p q, f (p * q) = mul x v z (f p) (f q)) ∧ Function.Injective f ∧
      LinearMap.range f = ⨆ n, closureSpan x v z n ∧
      ∀ μ, f (SymmetricFunction.schur R μ) = Q μ := by
  subst hz'
  obtain ⟨f, hmul, hf1, hX⟩ := exists_polynomialMap (mul x v z)
    (ClosedSkein.mk x v z (ClosedLink.empty region))
    (fun j => Q (Std.row (j + 1)).shape) mul_assoc' empty_mul mul_comm'
  obtain ⟨T, hTmul, hT1, hTX, hTdeg, hTrange⟩ := exists_turaevMap x v z
  have hTinj := turaevMap_injective h hinj hK hTmul hT1 hTX
  obtain ⟨g, hgmul, hg1, hgX⟩ := exists_map_row v' (x := x') hst rfl
  have hfg : ∀ P, ClosedSkein.map h (f P) = g (MvPolynomial.map σ P) :=
    map_polynomialMap h hmul hf1 hgmul hg1 fun j => by
      obtain ⟨-, α, -, hα⟩ := exists_smul_mul_self x' s' rfl hst (Std.row (j + 1)).shape
      rw [hX, hQ _ α hα, hgX j _ α (Std.rowLen_shape_row (j + 1)) hα]
  -- the substitution that reads `f` through Turaev's map
  have hq : ∀ j, ∃ q, IsWeightedHomogeneous (fun i : ℕ => i + 1) q (j + 1) ∧
      T q = Q (Std.row (j + 1)).shape := fun j => by
    have h1 := hQspan (Std.row (j + 1)).shape
    rw [Std.card_shape, ← hTdeg] at h1
    obtain ⟨q, hq, hTq⟩ := h1
    exact ⟨q, hq, hTq⟩
  choose q hq hTq using hq
  have hfT : ∀ P, f P = T (aeval q P) := fun P => by
    induction P using MvPolynomial.induction_on with
    | C r => rw [aeval_C, algebraMap_eq, ← mul_one (C r), ← smul_eq_C_mul, map_smul, map_smul,
        hf1, hT1]
    | add p p' hp hp' => rw [map_add, map_add, map_add, hp, hp']
    | mul_X p j hp => rw [hmul, map_mul (aeval q), hTmul, hp, hX, aeval_X, hTq]
  have hle : LinearMap.range f ≤ ⨆ n, closureSpan x v z n := by
    rintro _ ⟨P, rfl⟩
    rw [hfT, ← hTrange]
    exact LinearMap.mem_range_self _ _
  have hschur : ∀ μ, f (SymmetricFunction.schur R μ) = Q μ := fun μ => by
    refine injOn_map_iSup_closureSpan h hinj hK (hle (LinearMap.mem_range_self _ _))
      (Submodule.mem_iSup_of_mem μ.cells.card (hQspan μ)) ?_
    obtain ⟨-, α, -, hα⟩ := exists_smul_mul_self x' s' rfl hst μ
    rw [hfg, map_schur_coeff, hQ μ α hα]
    exact map_jacobiTrudi v' hst rfl hgmul hg1 hgX μ hα _ le_rfl
  have hrange : LinearMap.range f = ⨆ n, closureSpan x v z n := by
    refine le_antisymm hle ?_
    rw [← span_range_eq h hinj hK hs' rfl hst htR hQspan hQ]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨μ, rfl⟩
    exact ⟨_, hschur μ⟩
  have hsurj : Function.Surjective (aeval q : _ →ₐ[R] MvPolynomial ℕ R) := fun P => by
    obtain ⟨P', hP'⟩ : T P ∈ LinearMap.range f := hrange ▸ hTrange ▸ LinearMap.mem_range_self T P
    exact ⟨P', hTinj ((hfT P').symm.trans hP')⟩
  refine ⟨f, hf1, hmul, fun p p' hpp => ?_, hrange, hschur⟩
  rw [hfT, hfT] at hpp
  exact aeval_injective_of_surjective hq hsurj (hTinj hpp)

end Homfly.TorusPlethysm
