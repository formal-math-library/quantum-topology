/-
The homogeneous coordinates of the orbits of the multiplicative group.
-/
import Canon.Lemmas.FurtherTheory.EquivariantSheaf.ProjectiveAction.Coordinates
import Canon.Lemmas.FurtherTheory.EquivariantSheaf.ProjectiveAction.UnimodularRow
import Canon.Lemmas.FurtherTheory.EquivariantSheaf.StableCover.Coaction

/-!
# The homogeneous coordinates of the orbits of the multiplicative group

Let the multiplicative group act on a projective scheme.  The orbit of a point with values in a ring
`A` is a point with values in the Laurent polynomials over `A`.  If `A` is an integrally closed
domain and the point lies in a chart, then the orbit has homogeneous coordinates.

## Main definitions and results

* `FurtherTheory.EquivariantSheaf.orbitPoint`: the orbit of a point.
* `FurtherTheory.EquivariantSheaf.exists_hasCoordinates_orbitPoint`: its coordinates.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial
  LaurentCoaction

noncomputable section

namespace FurtherTheory.EquivariantSheaf

variable {A : Type} [CommRing A] [Algebra ℂ A] {R : Type} [CommRing R] [Algebra ℂ R]
  {Y : Over (Spec (.of ℂ))} [ModObj multiplicativeGroup Y]

/-- The orbit of a point, as a point with values in the Laurent polynomials. -/
def orbitPoint (c : (Spec (.of A)).asOver (Spec (.of ℂ)) ⟶ Y) :
    (Spec (.of A[T;T⁻¹])).asOver (Spec (.of ℂ)) ⟶ Y :=
  specOver (unitPoint (unitT A)) • (specOver (constantHom A) ≫ c)

/-- A map from the functions on the orbit gives a member of it. -/
theorem specOver_comp_orbitPoint (f : A[T;T⁻¹] →ₐ[ℂ] R)
    (c : (Spec (.of A)).asOver (Spec (.of ℂ)) ⟶ Y) : specOver f ≫ orbitPoint c =
      specOver (unitPoint (Units.map (f : A[T;T⁻¹] →* R) (unitT A))) •
        (specOver (f.comp (constantHom A)) ≫ c) := by
  rw [orbitPoint, ModObj.comp_smul, ← specOver_comp, comp_unitPoint, ← Category.assoc,
    ← specOver_comp]

/-- The member of the orbit for a unit. -/
theorem specOver_laurentValue_comp_orbitPoint (x : A →ₐ[ℂ] R) (t : Rˣ)
    (c : (Spec (.of A)).asOver (Spec (.of ℂ)) ⟶ Y) : specOver (laurentValue x t) ≫ orbitPoint c =
      specOver (unitPoint t) • (specOver x ≫ c) := by
  rw [specOver_comp_orbitPoint, map_laurentValue_unitT, laurentValue_comp_constantHom]

variable (A) in
/-- The value of a Laurent polynomial at one. -/
abbrev valueOne : A[T;T⁻¹] →ₐ[ℂ] A :=
  laurentValue (AlgHom.id ℂ A) 1

/-- The member of the orbit for the number one is the point. -/
theorem specOver_valueOne_comp_orbitPoint (c : (Spec (.of A)).asOver (Spec (.of ℂ)) ⟶ Y) :
    specOver (valueOne A) ≫ orbitPoint c = c := by
  rw [specOver_laurentValue_comp_orbitPoint, specOver_unitPoint_one, one_smul, specOver_id,
    Category.id_comp]

/-- **The orbits have homogeneous coordinates**, over a normal domain. -/
theorem exists_hasCoordinates_orbitPoint [IsDomain A] [IsIntegrallyClosed A]
    (D : ProjectiveChartData Y.hom) (c : (Spec (.of A)).asOver (Spec (.of ℂ)) ⟶ Y) {j : D.index}
    (hj : ⊤ ≤ c.left ⁻¹ᵁ D.chart j) : ∃ p : D.index → A[T;T⁻¹],
      D.HasCoordinates (R := A[T;T⁻¹]) (orbitPoint c).left p ∧
        ∀ k, valueOne A (p k) = valueAt (R := A) c.left hj (D.ratio j k) := by
  let F := FractionRing A[T;T⁻¹]
  let φ := algebraMap A[T;T⁻¹] F
  let x : Spec (.of A[T;T⁻¹]) ⟶ Y.left := (orbitPoint c).left
  have hφ (P : PrimeSpectrum A[T;T⁻¹]) (a) (ha : a ∉ P.asIdeal) : IsUnit (φ a) :=
    IsUnit.mk0 _ fun h0 => ha ((IsFractionRing.injective A[T;T⁻¹] F (h0.trans (map_zero φ).symm) :
      a = 0) ▸ zero_mem _)
  obtain ⟨i₀, s₀, q₀, -, h0⟩ := D.exists_fraction x ⊥
  obtain ⟨h₀, -⟩ := h0 F φ (hφ ⊥)
  let v (k : D.index) : F := valueAt _ h₀ (D.ratio i₀ k)
  -- near each prime the orbit is a fraction of the generic one
  have key (P : PrimeSpectrum A[T;T⁻¹]) : ∃ (i : D.index) (s : A[T;T⁻¹]) (q : D.index → A[T;T⁻¹]),
      s ∉ P.asIdeal ∧ v i ≠ 0 ∧ (∀ k, φ s * v k = φ (q k) * v i) ∧
        ∀ (S : Type) [CommRing S] (f : A[T;T⁻¹] →+* S), (∀ a ∉ P.asIdeal, IsUnit (f a)) →
          ∃ h : ⊤ ≤ (Spec.map (CommRingCat.ofHom f) ≫ x) ⁻¹ᵁ D.chart i,
            ∀ k, f s * valueAt _ h (D.ratio i k) = f (q k) := by
    obtain ⟨i, s, q, hs, h⟩ := D.exists_fraction x P
    obtain ⟨hi, h1⟩ := h F φ (hφ P)
    refine ⟨i, s, q, hs, fun h2 => ?_, fun k => ?_, h⟩
    · have h3 := D.valueAt_ratio_mul h₀ hi i₀
      rw [D.ratio_self, map_one, show valueAt _ h₀ (D.ratio i₀ i) = 0 from h2, zero_mul] at h3
      exact zero_ne_one h3
    · rw [← h1 k, mul_assoc, mul_comm (valueAt _ hi _)]
      exact congrArg (φ s * ·) (D.valueAt_ratio_mul h₀ hi k).symm
  let w (k : D.index) : A := valueAt (R := A) c.left hj (D.ratio j k)
  have hw : w j = 1 := (congrArg _ (D.ratio_self j)).trans (map_one _)
  obtain ⟨p, e, he, hp, hp1, hpw⟩ := exists_unimodular_row (F := F) v w hw
    (fun P => by
      obtain ⟨i, s, q, hs, -, h, -⟩ := key P
      exact ⟨i, s, hs, q, h⟩) (by
      let K := FractionRing A
      let ψ : A[T;T⁻¹] →+* K := (algebraMap A K).comp (valueOne A).toRingHom
      obtain ⟨i, s, q, hs, hv, h, h1⟩ := key ⟨RingHom.ker ψ, RingHom.ker_isPrime ψ⟩
      have hψ : ψ s ≠ 0 := hs
      obtain ⟨hi, h2⟩ := h1 K ψ fun a ha => IsUnit.mk0 _ ha
      have hx : Spec.map (CommRingCat.ofHom ψ) ≫ x =
          Spec.map (CommRingCat.ofHom (algebraMap A K)) ≫ c.left := by
        rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
        exact congrArg (_ ≫ ·) (congrArg (fun f => f.left) (specOver_valueOne_comp_orbitPoint c))
      have h3 (k) : valueAt _ (hx ▸ top_le_preimage_comp hj (algebraMap A K)) (D.ratio j k) =
          algebraMap A K (w k) :=
        (valueAt_congr hx _ _).trans (valueAt_comp hj _ _)
      refine ⟨i, s, q, hv, fun h0 => hψ ((congrArg (algebraMap A K) h0).trans (map_zero _)),
        fun k => ⟨h k, ?_⟩⟩
      apply IsFractionRing.injective A K
      rw [map_mul, map_mul, ← h3 k, ← h3 i, ← D.valueAt_ratio_mul _ hi k]
      have h4 : algebraMap A K (eval₂ (RingHom.id A) 1 (q k)) = _ := (h2 k).symm
      rw [h4]
      show ψ s * _ = _
      ring)
  refine ⟨p, ⟨hp1, fun κ _ χ i hi => ?_⟩, hpw⟩
  obtain ⟨l, s, q, hs, hv, h, h1⟩ := key ⟨RingHom.ker χ, RingHom.ker_isPrime χ⟩
  have hχ : χ s ≠ 0 := hs
  obtain ⟨hl, h2⟩ := h1 κ χ fun a ha => IsUnit.mk0 _ ha
  have h3 (k) : s * p k = q k * p l := IsFractionRing.injective A[T;T⁻¹] F
    (mul_left_cancel₀ he (by
      have h4 := h k
      rw [hp k, hp l] at h4
      rw [map_mul, map_mul]
      linear_combination h4))
  have h5 (k) : χ (p k) = valueAt _ hl (D.ratio l k) * χ (p l) := mul_left_cancel₀ hχ (by
    rw [← map_mul, h3, map_mul, ← h2, mul_assoc])
  have h6 : valueAt _ hl (D.ratio l i) ≠ 0 := fun h0 => hi (by rw [h5, h0, zero_mul])
  have h7 := (isUnit_valueAt_iff hl _).1 (IsUnit.mk0 _ h6)
  rw [D.basicOpen_ratio] at h7
  have h8 : ⊤ ≤ (Spec.map (CommRingCat.ofHom χ) ≫ x) ⁻¹ᵁ D.chart i := fun y hy => (h7 hy).2
  refine ⟨h8, fun k => ?_⟩
  rw [h5 i, h5 k, ← D.valueAt_ratio_mul hl h8 k]
  ring

end FurtherTheory.EquivariantSheaf
