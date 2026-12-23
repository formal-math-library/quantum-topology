import Canon.Lemmas.VonNeumann.FactorTypes
import Canon.Lemmas.VonNeumann.NormalHom.Factor
import Canon.Lemmas.VonNeumann.NormalHom.Structure
import Canon.Lemmas.VonNeumann.PolarPart
import Canon.Lemmas.VonNeumann.SingularState
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Normal homomorphisms of von Neumann algebras

A unital `*`-homomorphism is normal if and only if its vector functionals are ultraweakly
continuous, that is, sums of vector functionals of a square-summable family. The limit of the
diagonal entries along a free ultrafilter is a homomorphism that is not normal.

In the bicategory of von Neumann algebras two homomorphisms are isomorphic if and only if they are
unitarily equivalent, and two algebras are equivalent if and only if they are `*`-isomorphic.

## Main results

* `FurtherNotions.NormalHomLaws.isNormalMap_iff`: normality by ultraweak continuity.
* `FurtherNotions.NormalHomLaws.exists_normalStarAlgHom_iff`: the same for homomorphisms to an algebra.
* `FurtherNotions.NormalHomLaws.not_isNormalMap_singularCharacter`: a homomorphism that is not normal.
* `FurtherNotions.NormalHomLaws.nonempty_iso_iff`: isomorphic homomorphisms.
* `FurtherNotions.NormalHomLaws.nonempty_equivalence_iff`: equivalent algebras.
-/

universe u

open CategoryTheory Filter Topology VonNeumannAlgebra
open scoped InnerProductSpace Bicategory

noncomputable section

namespace FurtherNotions.NormalHomLaws

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}

/-- Operators converge in the weak operator topology if their diagonal coefficients converge. -/
theorem tendsto_ofCLM_of_inner_self {α : Type*} {l : Filter α} {f : α → K →L[ℂ] K} {T : K →L[ℂ] K}
    (h : ∀ η : K, Tendsto (fun a => ⟪η, f a η⟫_ℂ) l (𝓝 ⟪η, T η⟫_ℂ)) :
    Tendsto (fun a => ContinuousLinearMapWOT.ofCLM (f a)) l
      (𝓝 (ContinuousLinearMapWOT.ofCLM T)) := by
  rw [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto]
  intro v w
  have hswap : ∀ u, Tendsto (fun a => ⟪f a u, u⟫_ℂ) l (𝓝 ⟪T u, u⟫_ℂ) := fun u => by
    have h1 := (Complex.continuous_conj.tendsto _).comp (h u)
    simpa only [Function.comp_def, inner_conj_symm] using h1
  have h4 : Tendsto (fun a => ⟪f a v, w⟫_ℂ) l (𝓝 ⟪T v, w⟫_ℂ) := by
    have pol : ∀ S : K →L[ℂ] K, ⟪S v, w⟫_ℂ = (⟪S (w + v), w + v⟫_ℂ -
        ⟪S (w - v), w - v⟫_ℂ + Complex.I * ⟪S (w + Complex.I • v), w + Complex.I • v⟫_ℂ -
        Complex.I * ⟪S (w - Complex.I • v), w - Complex.I • v⟫_ℂ) / 4 :=
      fun S => inner_map_polarization S.toLinearMap w v
    simp only [pol]
    exact ((((hswap _).sub (hswap _)).add ((hswap _).const_mul _)).sub
      ((hswap _).const_mul _)).div_const _
  have h5 := (Complex.continuous_conj.tendsto _).comp h4
  show Tendsto (fun a => ⟪w, f a v⟫_ℂ) l (𝓝 ⟪w, T v⟫_ℂ)
  simpa only [Function.comp_def, inner_conj_symm] using h5

/-- **Normality is ultraweak continuity.** A representation is normal if and only if each of its
vector functionals is the sum of the vector functionals of a square-summable family. -/
theorem isNormalMap_iff (f : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    IsNormalMap (fun x => f x) ↔ ∀ η : K, ∃ (κ : Type u) (ξ : κ → H),
      Summable (fun i => ‖ξ i‖ ^ 2) ∧ ∀ x : M.toStarSubalgebra,
        HasSum (fun i => ⟪ξ i, (x : H →L[ℂ] H) (ξ i)⟫_ℂ) ⟪η, f x η⟫_ℂ := by
  constructor
  · intro hf η
    obtain ⟨κ, ξ, hξ⟩ := IsNormalMap.exists_vecSum_eq_inner f hf η
    refine ⟨κ, ξ, ?_, fun x => ?_⟩
    · simpa using (lp.memℓp ξ).summable (by norm_num)
    · rw [← hξ x]
      exact lp.hasSum_inner ξ (ampApply ξ (x : H →L[ℂ] H))
  · intro h
    refine ⟨norm_starAlgHom_le f, fun x hx => tendsto_ofCLM_of_inner_self fun η => ?_⟩
    obtain ⟨κ, ξ, hξ, hs⟩ := h η
    simp only [← (hs _).tsum_eq]
    refine tendsto_tsum_of_dominated_convergence hξ (fun i => ?_) ?_
    · exact ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1
        ((isNormalMap_subtype M).2 x hx) (ξ i) (ξ i)
    · filter_upwards [mem_inf_of_right (mem_principal.2 fun y (hy : ‖(y : H →L[ℂ] H)‖ ≤ 1) => hy)]
        with y hy i
      calc ‖⟪ξ i, (y : H →L[ℂ] H) (ξ i)⟫_ℂ‖ ≤ ‖ξ i‖ * ‖(y : H →L[ℂ] H) (ξ i)‖ :=
            norm_inner_le_norm _ _
        _ ≤ ‖ξ i‖ * (1 * ‖ξ i‖) := by
            refine mul_le_mul_of_nonneg_left (((y : H →L[ℂ] H).le_opNorm _).trans ?_)
              (norm_nonneg _)
            exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
        _ = ‖ξ i‖ ^ 2 := by ring

/-- **The normal homomorphisms are the ultraweakly continuous ones.** A unital `*`-homomorphism from
`M` to `N` is one of the structure `VonNeumannAlgebra.NormalStarAlgHom` if and only if each of its
vector functionals is the sum of the vector functionals of a square-summable family. -/
theorem exists_normalStarAlgHom_iff {N : VonNeumannAlgebra K}
    (f : M.toStarSubalgebra →⋆ₐ[ℂ] N.toStarSubalgebra) :
    (∃ ρ : NormalStarAlgHom M N, ρ.toStarAlgHom = f) ↔ ∀ η : K, ∃ (κ : Type u) (ξ : κ → H),
      Summable (fun i => ‖ξ i‖ ^ 2) ∧ ∀ x : M.toStarSubalgebra,
        HasSum (fun i => ⟪ξ i, (x : H →L[ℂ] H) (ξ i)⟫_ℂ) ⟪η, (f x : K →L[ℂ] K) η⟫_ℂ :=
  Iff.trans ⟨fun ⟨ρ, h⟩ => h ▸ ρ.isNormal, fun h => ⟨⟨f, h⟩, rfl⟩⟩
    (isNormalMap_iff (N.toStarSubalgebra.subtype.comp f))

section Singular

open DiagonalOperators

/-- The limit of the entries along a free ultrafilter is multiplicative on diagonal operators. -/
theorem diagLim_mul {x y : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2} (hx : x ∈ diagonal ℕ)
    (hy : y ∈ diagonal ℕ) : diagLim (x * y) = diagLim x * diagLim y := by
  refine tendsto_nhds_unique (tendsto_diagLim (x * y))
    (((tendsto_diagLim x).mul (tendsto_diagLim y)).congr fun n => ?_)
  obtain ⟨f, hf⟩ := mem_diagonal_iff.1 hx
  obtain ⟨g, hg⟩ := mem_diagonal_iff.1 hy
  simp only [diagEntry, mul_apply_eq_comp, hf, hg, map_smul, inner_smul_right,
    inner_self_eq_norm_sq_to_K, norm_single_one]
  simp [mul_comm]

/-- The limit of the entries along a free ultrafilter respects adjoints. -/
theorem diagLim_star (x : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) :
    diagLim (star x) = star (diagLim x) := by
  refine tendsto_nhds_unique (tendsto_diagLim (star x))
    (((tendsto_diagLim x).star).congr fun n => ?_)
  simp only [diagEntry, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]
  exact inner_conj_symm _ _

/-- The character of the diagonal operators on `ℓ²(ℕ)` that takes the limit of the entries along a
free ultrafilter. -/
def singularCharacter : (diagonal ℕ).toStarSubalgebra →⋆ₐ[ℂ] ℂ where
  toFun x := diagLim x
  map_one' := diagLim_one
  map_mul' x y := diagLim_mul x.2 y.2
  map_zero' := by simpa using diagLim_smul 0 1
  map_add' x y := diagLim_add x y
  commutes' c := by
    have h := diagLim_smul c 1
    rw [diagLim_one, mul_one, ← Algebra.algebraMap_eq_smul_one] at h
    exact h
  map_star' x := diagLim_star x

/-- The representation on `ℂ` by this character is not normal. -/
theorem not_isNormalMap_singularCharacter :
    ¬ IsNormalMap fun x => (StarAlgHom.ofId ℂ (ℂ →L[ℂ] ℂ)).comp singularCharacter x := by
  intro h
  have hsup : IsSupProjection (Subtype.val '' Set.range fun k =>
      (⟨coordProj ℕ k, coordProj_mem_diagonal k⟩ : (diagonal ℕ).toStarSubalgebra)) 1 := by
    refine ⟨⟨mul_one _, star_one _⟩, fun p _ => one_mul p, fun v => ?_⟩
    have hs := lp.hasSum_single (p := 2) (by norm_num) v
    refine mem_closure_of_tendsto hs (.of_forall fun s => Submodule.sum_mem _ fun k _ =>
      Submodule.subset_span ⟨coordProj ℕ k, ⟨_, ⟨k, rfl⟩, rfl⟩, v, ?_⟩)
    rw [coordProj_apply, ← lp.single_smul, smul_eq_mul, mul_one]
  obtain ⟨F, hF, hlt⟩ := IsNormalMap.isCompletelyAdditive _ h _ 1
    (by
      rintro _ ⟨k, rfl⟩
      exact ⟨Subtype.ext ((coordProj_mul_coordProj k k).trans (if_pos rfl)),
        Subtype.ext (star_coordProj k)⟩)
    (by
      rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ hjk
      exact Subtype.ext ((coordProj_mul_coordProj j k).trans (if_neg fun h => hjk (by rw [h]))))
    hsup (1 : ℂ) 1 one_pos
  have h0 : ∑ p ∈ F, (StarAlgHom.ofId ℂ (ℂ →L[ℂ] ℂ)).comp singularCharacter p (1 : ℂ) = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    obtain ⟨k, rfl⟩ := hF hp
    show StarAlgHom.ofId ℂ (ℂ →L[ℂ] ℂ) (diagLim (coordProj ℕ k)) 1 = 0
    rw [diagLim_coordProj, map_zero, zero_apply]
  have h1 : (StarAlgHom.ofId ℂ (ℂ →L[ℂ] ℂ)).comp singularCharacter 1 = 1 := map_one _
  rw [h0, sub_zero, h1, one_apply_eq_self, norm_one] at hlt
  exact lt_irrefl _ hlt

end Singular

/-- **Isomorphic homomorphisms are unitarily equivalent**, and conversely. -/
theorem nonempty_iso_iff {ρ σ : NormalStarAlgHom M N} :
    Nonempty (ρ ≅ σ) ↔ ∃ u : N.toStarSubalgebra, star u * u = 1 ∧ u * star u = 1 ∧
      ∀ x, σ x = u * ρ x * star u := by
  constructor
  · rintro ⟨i⟩
    set t : K →L[ℂ] K := (i.hom.1 : K →L[ℂ] K)
    set s : K →L[ℂ] K := (i.inv.1 : K →L[ℂ] K)
    have hst : s * t = 1 := congrArg (fun r : NormalStarAlgHom.intertwiners ρ ρ =>
      ((r : N.toStarSubalgebra) : K →L[ℂ] K)) i.hom_inv_id
    have hts : t * s = 1 := congrArg (fun r : NormalStarAlgHom.intertwiners σ σ =>
      ((r : N.toStarSubalgebra) : K →L[ℂ] K)) i.inv_hom_id
    obtain ⟨v, h1, h2, -, -, h3, h4⟩ := exists_polarPart t
    have hv : star v * v = 1 := ContinuousLinearMap.ext fun x => by
      have h5 : v ((star v * v) x - x) = 0 := by
        rw [map_sub]
        exact sub_eq_zero.2 (congrArg (fun f : K →L[ℂ] K => f x) h1)
      have h6 := congrArg s ((h2 _).1 h5)
      rw [← mul_apply_eq_comp, hst, map_zero] at h6
      exact sub_eq_zero.1 h6
    have hv' : v * star v = 1 := h3 <| Function.Surjective.denseRange fun x =>
      ⟨s x, by rw [← mul_apply_eq_comp, hts]; rfl⟩
    have hvN : v ∈ N := by
      rw [← N.commutant_commutant, mem_commutant_iff]
      intro y hy
      have hy' := mem_commutant_iff.1 hy
      exact (h4 y y (hy' t i.hom.1.2) (mem_commutant_iff.1 (star_mem hy) t i.hom.1.2)).symm
    refine ⟨⟨v, hvN⟩, Subtype.ext hv, Subtype.ext hv', fun x => ?_⟩
    have hx : ∀ x, t * (ρ x : K →L[ℂ] K) = (σ x : K →L[ℂ] K) * t := fun x =>
      congrArg Subtype.val (NormalStarAlgHom.mem_intertwiners.1 i.hom.2 x)
    have h5 : v * (ρ x : K →L[ℂ] K) = (σ x : K →L[ℂ] K) * v := h4 _ _ (hx x) (by
      have h := hx (star x)
      rwa [map_star, map_star] at h)
    refine Subtype.ext ?_
    show (σ x : K →L[ℂ] K) = v * (ρ x : K →L[ℂ] K) * star v
    rw [h5, mul_assoc, hv', mul_one]
  · rintro ⟨u, h1, h2, h⟩
    exact ⟨⟨⟨u, fun x => by rw [h, mul_assoc, h1, mul_one]⟩,
      ⟨star u, fun x => by rw [h, ← mul_assoc, ← mul_assoc, h1, one_mul]⟩,
      Subtype.ext h1, Subtype.ext h2⟩⟩

/-- **Equivalent algebras are isomorphic**, and conversely. The Hilbert spaces play no role. -/
theorem nonempty_equivalence_iff {P Q : VonNeumannAlgCat.{u}} :
    Nonempty (P ≌ Q) ↔ Nonempty (P.alg.toStarSubalgebra ≃⋆ₐ[ℂ] Q.alg.toStarSubalgebra) := by
  constructor
  · rintro ⟨e⟩
    let f : NormalStarAlgHom P.alg Q.alg := e.hom
    let g : NormalStarAlgHom Q.alg P.alg := e.inv
    have i : NormalStarAlgHom.id P.alg ≅ g.comp f := e.unit
    have k : f.comp g ≅ NormalStarAlgHom.id Q.alg := e.counit
    obtain ⟨u, hu, -, hgf⟩ := nonempty_iso_iff.1 ⟨i⟩
    obtain ⟨v, -, hv, hfg⟩ := nonempty_iso_iff.1 ⟨k.symm⟩
    refine ⟨StarAlgEquiv.ofBijective f.toStarAlgHom ⟨fun x y hxy => ?_, fun z => ?_⟩⟩
    · have h := (hgf x).symm.trans ((congrArg g hxy).trans (hgf y))
      calc x = star u * (u * x * star u) * u := by
            rw [mul_assoc u, ← mul_assoc (star u), hu, one_mul, mul_assoc, hu, mul_one]
        _ = star u * (u * y * star u) * u := congrArg (fun w => star u * w * u) h
        _ = y := by
            rw [mul_assoc u, ← mul_assoc (star u), hu, one_mul, mul_assoc, hu, mul_one]
    · exact ⟨g (star v * z * v), (hfg _).trans (by
        show v * (star v * z * v) * star v = z
        rw [mul_assoc, mul_assoc, hv, mul_one, ← mul_assoc, hv, one_mul])⟩
  · rintro ⟨e⟩
    let f : P ⟶ Q := NormalStarAlgHom.ofEquiv e
    let g : Q ⟶ P := NormalStarAlgHom.ofEquiv e.symm
    have h : 𝟙 P = f ≫ g := NormalStarAlgHom.ext fun x => (e.symm_apply_apply x).symm
    have h' : g ≫ f = 𝟙 Q := NormalStarAlgHom.ext fun y => e.apply_symm_apply y
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (eqToIso h) (eqToIso h')⟩

/-- The `*`-algebras of operators that are von Neumann algebras are those that are closed in the
weak operator topology. -/
theorem exists_toStarSubalgebra_eq_iff (S : StarSubalgebra ℂ (H →L[ℂ] H)) :
    (∃ M : VonNeumannAlgebra H, M.toStarSubalgebra = S) ↔
      IsClosed (ContinuousLinearMapWOT.ofCLM '' (S : Set (H →L[ℂ] H)) : Set (H →WOT[ℂ] H)) := by
  constructor
  · rintro ⟨M, rfl⟩
    exact Bicommutant.isClosed_image_ofCLM_vonNeumannAlgebra M
  · intro hS
    have h := Bicommutant.image_ofCLM_centralizer_centralizer S
    rw [hS.closure_eq] at h
    exact ⟨⟨S, Set.image_injective.2 ContinuousLinearMapWOT.ofCLM_injective h⟩, rfl⟩

/-- The operators on `ℓ²(ℕ)` form a factor with an isometry that is not unitary. -/
theorem exists_isFactor_isometry : ∃ P : VonNeumannAlgCat.{0}, P.alg.IsFactor ∧
    ∃ v ∈ P.alg, star v * v = 1 ∧ v * star v ≠ 1 := by
  obtain ⟨v, h1, h2⟩ := exists_isometry_not_unitary not_finiteDimensional_l2
  exact ⟨⟨lp (fun _ : ℕ => ℂ) 2, allOperators _⟩, ⟨inter_commutant_allOperators⟩, v,
    mem_allOperators v, h1, h2⟩

end FurtherNotions.NormalHomLaws
