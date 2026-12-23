/-
The evaluation of the middle projective is a line.
-/
import Canon.Lemmas.KhovanovStudies.WebsterCapValue.Bidegree

/-!
# The evaluation of the middle projective is a line

The part of bidegree `(0, 0)` of the value of a cap with two fundamental ends at the projective
module of the middle position is one-dimensional, as the trace `L_μ ⊗ L_μ → k` is.

## Main results

* `KhovanovStudies.WebsterCapValue.finrank_cohomology_isCap_fundamental`
-/

universe u

open CategoryTheory Limits MulOpposite
open scoped TensorProduct

noncomputable section

namespace KhovanovStudies.WebsterCapValue

open KLR KLR.CupCap QuantumGroup FoamCat.Webster
open FloerLinks.Webster (bimoduleCorner)
open TensorProductAlgebra (idem)

/-- If a class is fixed by an idempotent congruent to `1` whose corner is a line, it is a multiple
of the class of `1`. -/
theorem exists_eq_mkQ_smul {k T : Type*} [Field k] [Ring T] [Algebra k T] (S : Submodule T T)
    {g : T} (hg : 1 - g ∈ S) (hline : ∀ v : T, ∃ r : k, g * v * g = r • g) (z : T) :
    ∃ r : k, g • S.mkQ z = S.mkQ (r • (1 : T)) := by
  obtain ⟨r, hr⟩ := hline z
  refine ⟨r, ?_⟩
  rw [← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  have h1 : g * z * (1 - g) ∈ S := S.smul_mem (g * z) hg
  have h2 : (r • (1 : T)) * (1 - g) ∈ S := S.smul_mem (r • (1 : T)) hg
  have h3 : g • z - r • (1 : T) = g * z * (1 - g) - (r • (1 : T)) * (1 - g) := by
    rw [smul_eq_mul, mul_sub, mul_sub, mul_one, mul_one, hr, smul_mul_assoc, one_mul]
    abel
  rw [h3]
  exact S.sub_mem h1 h2

/-- Scalars on the right factor multiply multiples of `1` as scalars do. -/
theorem tmul_algebraMap_mul {k A B : Type*} [Field k] [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] (r : k) {r₀ : k} (h : r₀ ≠ 0) :
    ((1 : A) ⊗ₜ[k] algebraMap k B (r * r₀⁻¹)) • (r₀ • (1 : A ⊗[k] B)) = r • (1 : A ⊗[k] B) := by
  rw [smul_eq_mul, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
    ← Algebra.TensorProduct.one_def, smul_one_mul, smul_smul, mul_assoc, inv_mul_cancel₀ h, mul_one]

variable {I k : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) (D : ℕ) [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)] (i : I)

omit [Fintype I] in
/-- The value of the evaluation on the middle projective is a line: one-dimensional in bidegree
`(0, 0)`. -/
theorem finrank_cohomology_isCap_fundamental
    {Φ : Cat C Q D (fundamentalEnds (I := I)) ⥤
      Cat C Q D (fundamentalEnds ∘ gapSkip (0 : Fin 1))}
    (h : IsCap C D Q [i] fundamentalEnds (0 : Fin 1) Φ) {X : Cat C Q D (fundamentalEnds (I := I))}
    (hX : X ((0 : Multiset I) + capContent C [i] fundamentalEnds (0 : Fin 1)) =
      middleProjective C D Q i)
    (s : StendhalTriple (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1)) (0 : Multiset I)) :
    Module.finrank k ((cohomology C Q D _ s 0 0).obj ((Φ.obj X) (0 : Multiset I))) = 1 := by
  obtain ⟨K, hK, ⟨e⟩⟩ := h 0
  have : Module.Finite k (RestrictScalars k (TensorProductAlgebra Q (fundamentalEnds (I := I))
      ((0 : Multiset I) + capContent C [i] fundamentalEnds (0 : Fin 1)))
      (capBimodule C Q D [i] fundamentalEnds (0 : Fin 1) 0).carrier) :=
    finite_capBimodule C D Q [i] fundamentalEnds (0 : Fin 1) 0
  have hres : FloerLinks.Webster.HasUpperResolutions C Q D (fundamentalEnds (I := I))
      ((0 : Multiset I) + capContent C [i] fundamentalEnds (0 : Fin 1)) :=
    hasUpperResolutions_fundamentalEnds (C := C) (D := D) Q i
  let f : (Φ.obj X) (0 : Multiset I) ≅ K.obj (middleProjective C D Q i) :=
    e.app X ≪≫ eqToIso (congrArg K.obj hX)
  refine le_antisymm ?_ ?_
  swap
  · have := FloerLinks.Webster.finite_cohomology C Q D _ s 0 0 ((Φ.obj X) (0 : Multiset I))
    by_contra hlt
    exact (cohomology_isCap_fundamental C D Q i h hX s).1 (ModuleCat.isZero_iff_subsingleton.2
      ((Module.finrank_zero_iff (R := k)).1 (by omega)))
  rw [((cohomology C Q D _ s 0 0).mapIso f).toLinearEquiv.finrank_eq,
    WebsterDerived.finrank_cohomology_derivedTensor_projObj hres hK (middleTriple C i) s 0 0
      (scaledComplexes_middle C D Q i)]
  let T := EndsAlgebra C Q i
  let A := TensorProductAlgebra Q (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1)) (0 : Multiset I)
  let S : Submodule T T :=
    Submodule.span T (capKilled C Q D [i] fundamentalEnds (0 : Fin 1) 0 : Set T)
  let g : T := (1 : A) ⊗ₜ[k] idem Q fundamentalEnds (middleTriple C i)
  have hline : ∀ v : T, ∃ r : k, g * v * g = r • g :=
    exists_smul_one_tmul (TensorProductAlgebra.algebraMap_zero_bijective Q
      (fundamentalEnds (I := I) ∘ gapSkip (0 : Fin 1))).2 ((twoStep Q i).exists_smul_e)
  let cls : bimoduleCorner (capBimodule C Q D [i] (fundamentalEnds (I := I)) (0 : Fin 1) 0)
      (middleTriple C i) s 0 → T ⧸ S := fun x => x.1.1
  have hzero : ∀ x, cls x = 0 → x = 0 := fun x hx => Subtype.ext (Subtype.ext hx)
  have hsmul : ∀ (c : k) x, cls (c • x) = ((1 : A) ⊗ₜ[k] algebraMap k
      (TensorProductAlgebra Q (fundamentalEnds (I := I))
        ((0 : Multiset I) + capContent C [i] fundamentalEnds (0 : Fin 1))) c : T) • cls x :=
    fun c x => rfl
  have hform : ∀ x, ∃ r : k, cls x = S.mkQ (r • (1 : T)) := fun x => by
    obtain ⟨z, hz⟩ := S.mkQ_surjective (cls x)
    obtain ⟨r, hr⟩ := exists_eq_mkQ_smul S (one_sub_middle_mem_span C D Q i) hline z
    have hfix : g • cls x = cls x := congrArg Subtype.val x.2.2.1
    exact ⟨r, hfix.symm.trans ((congrArg (fun y : T ⧸ S => g • y) hz.symm).trans hr)⟩
  obtain ⟨x₀, hx₀⟩ := exists_ne_zero_corner C D Q i s
  obtain ⟨r₀, hr₀⟩ := hform x₀
  have hr₀' : r₀ ≠ 0 := fun h0 => hx₀ (hzero x₀ (hr₀.trans (by rw [h0, zero_smul, map_zero])))
  refine finrank_le_one x₀ fun x => ?_
  obtain ⟨r, hr⟩ := hform x
  refine ⟨r * r₀⁻¹, Subtype.ext (Subtype.ext ?_)⟩
  show cls ((r * r₀⁻¹) • x₀) = cls x
  rw [hsmul, hr₀, hr, ← map_smul]
  exact congrArg S.mkQ (tmul_algebraMap_mul r hr₀')

end KhovanovStudies.WebsterCapValue
