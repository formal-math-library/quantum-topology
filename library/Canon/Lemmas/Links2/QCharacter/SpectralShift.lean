/-
The q-characters of modules with a shifted spectral parameter.
-/
import Canon.Lemmas.GarsideBaxter.Prefundamental.Offsets
import Canon.Published2.QCharacter.SpectralShift

/-!
# The shift of the spectral parameter and q-characters

* `Published2.QCharacter.lWeightEigenvalue_translatePoints`: the eigenvalues of a shifted monomial.
* `Published2.QCharacter.map_lWeightSpace`: the ℓ-weight spaces of a shifted module.
* `Published2.QCharacter.qCharacter_eq_spectralShift`: its q-character.
-/

namespace Published2.QCharacter

open QuantumGroup QuantumGroup.QuantumAffine
open _root_.QuantumAffine (invertPoints monomialSeriesInfty)

variable {I : Type} {C : CartanDatum I} {q : ℂˣ}

/-- The equivalence of exponent vectors behind the shift. -/
theorem domCongr_mulRight (t : ℂˣ) (m : I × ℂˣ →₀ ℤ) :
    Finsupp.domCongr ((Equiv.refl I).prodCongr (Equiv.mulRight t)) m = translatePoints t m := by
  suffices (Finsupp.domCongr ((Equiv.refl I).prodCongr (Equiv.mulRight t))).toAddMonoidHom =
    translatePoints t from DFunLike.congr_fun this m
  exact Finsupp.addHom_ext fun ⟨i, a⟩ n => by simp

/-- The shift of a monomial. -/
theorem spectralShift_single (t : ℂˣ) (m : I × ℂˣ →₀ ℤ) (n : ℤ) :
    spectralShift I t (AddMonoidAlgebra.single m n) = AddMonoidAlgebra.single (translatePoints t m) n := by
  rw [spectralShift, AddMonoidAlgebra.mapDomainRingEquiv_single, domCongr_mulRight]

/-- The eigenvalue of `φ^s_{i,sn}` for a shifted monomial is `t ^ (s n)` times the one for the
monomial. -/
theorem lWeightEigenvalue_translatePoints (t : ℂˣ) (m : I × ℂˣ →₀ ℤ) (s : ℤˣ) (i : I) (n : ℕ) :
    lWeightEigenvalue C q (translatePoints t m) s i n =
      ((t ^ ((s : ℤ) * n) : ℂˣ) : ℂ) * lWeightEigenvalue C q m s i n := by
  classical
  have h : invertPoints (translatePoints t m) = translatePoints t⁻¹ (invertPoints m) := by
    suffices (invertPoints (K := ℂ)).comp (translatePoints (I := I) t) =
        (translatePoints t⁻¹).comp invertPoints from DFunLike.congr_fun this m
    refine Finsupp.addHom_ext fun x n => ?_
    simp [invertPoints, Finsupp.mapDomain_single, mul_comm]
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp [lWeightEigenvalue, GarsideBaxter.monomialSeries_translatePoints]
  · simp [lWeightEigenvalue, monomialSeriesInfty, h, GarsideBaxter.monomialSeries_translatePoints]

/-- Equivalent operators up to a factor `c` have corresponding generalised eigenspaces. -/
theorem map_genEigenspace {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (e : V ≃ₗ[ℂ] W) {f : Module.End ℂ V} {g : Module.End ℂ W} {c : ℂ} (hc : c ≠ 0)
    (h : ∀ v, g (e v) = c • e (f v)) (μ : ℂ) (p : ℕ) :
    (f.genEigenspace μ p).map (e : V →ₗ[ℂ] W) = g.genEigenspace (c * μ) p := by
  have hp : ∀ v, ((g - (c * μ) • 1) ^ p) (e v) = c ^ p • e (((f - μ • 1) ^ p) v) := fun v => by
    induction p with
    | zero => simp
    | succ p ih =>
      have h1 : ∀ u, (g - (c * μ) • 1) (e u) = c • e ((f - μ • 1) u) := fun u => by
        simp [h, smul_sub, smul_smul]
      rw [pow_succ' (g - _), pow_succ' (f - _), Module.End.mul_apply, Module.End.mul_apply, ih,
        map_smul, h1, smul_smul, pow_succ]
  ext w
  obtain ⟨v, rfl⟩ := e.surjective w
  rw [Submodule.mem_map_equiv, e.symm_apply_apply, Module.End.mem_genEigenspace_nat,
    Module.End.mem_genEigenspace_nat, LinearMap.mem_ker, LinearMap.mem_ker, hp,
    smul_eq_zero_iff_right (pow_ne_zero p hc), map_eq_zero_iff e e.injective]

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
  [IsScalarTower ℂ (QuantumAffine C q) V] [AddCommGroup W] [Module ℂ W]
  [Module (QuantumAffine C q) W] [IsScalarTower ℂ (QuantumAffine C q) W]
  {t : ℂˣ} (e : V ≃ₗ[ℂ] W)
  (he : ∀ s i n v, phi C q s i n • e v = ((t ^ n : ℂˣ) : ℂ) • e (phi C q s i n • v))

include he

/-- The ℓ-weight spaces of a module whose operators `φ^±_{i,n}` are multiplied by `t ^ n`. -/
theorem map_lWeightSpace (m : I × ℂˣ →₀ ℤ) :
    (lWeightSpace C q V m).map (e : V →ₗ[ℂ] W) = lWeightSpace C q W (translatePoints t m) := by
  have hinf : ∀ {ι : Type} (S : ι → Submodule ℂ V),
      (⨅ j, S j).map (e : V →ₗ[ℂ] W) = ⨅ j, (S j).map (e : V →ₗ[ℂ] W) := fun S => by
    simp only [Submodule.map_equiv_eq_comap_symm, Submodule.comap_iInf]
  rw [lWeightSpace, lWeightSpace, Submodule.map_iSup]
  refine iSup_congr fun p => ?_
  simp only [hinf]
  refine iInf_congr fun s => iInf_congr fun i => iInf_congr fun n => ?_
  rw [lWeightEigenvalue_translatePoints]
  exact map_genEigenspace e (Units.ne_zero _) (he s i _) _ p

/-- **The q-character of a module with a shifted spectral parameter** is the shift of the
q-character. -/
theorem qCharacter_eq_spectralShift : qCharacter C q W = spectralShift I t (qCharacter C q V) := by
  have h : ∀ m, Module.finrank ℂ (lWeightSpace C q W (translatePoints t m)) =
      Module.finrank ℂ (lWeightSpace C q V m) := fun m => by
    rw [← map_lWeightSpace e he]
    exact LinearEquiv.finrank_map_eq e _
  have h' : ∀ m, spectralShift I t (AddMonoidAlgebra.single m
        (Module.finrank ℂ (lWeightSpace C q V m) : ℤ)) = AddMonoidAlgebra.single (translatePoints t m)
      (Module.finrank ℂ (lWeightSpace C q W (translatePoints t m)) : ℤ) := fun m => by
    rw [spectralShift_single, h]
  let σ := Finsupp.domCongr (M := ℤ) ((Equiv.refl I).prodCongr (Equiv.mulRight t))
  rw [qCharacter, ← finsum_comp_equiv σ.toEquiv, qCharacter]
  refine Eq.trans (finsum_congr fun m => ?_) (AddEquiv.map_finsum (spectralShift I t).toAddEquiv _).symm
  refine Eq.trans ?_ (h' m).symm
  rw [← domCongr_mulRight]
  rfl

end Published2.QCharacter
