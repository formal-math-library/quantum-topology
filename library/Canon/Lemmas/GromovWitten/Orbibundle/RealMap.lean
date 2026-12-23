/-
The Euler class of an orbibundle is determined by its underlying real orbibundle.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.AtBasic
import Canon.Lemmas.GromovWitten.Orbibundle.Pi
import Canon.Lemmas.OpenCochains.Thom.RealLinear

/-!
# Real isomorphisms of orbibundles

The constant coefficient of the equivariant Euler class of an orbibundle is the Euler class of the
underlying oriented real orbibundle.  So it does not change, up to a sign, under maps that are real
linear isomorphisms on the fibres.

## Main results

* `OpenCochains.HasThomIso.exists_eq_smul`
* `GromovWitten.Orbibundle.coeff_zero_eulerPolynomial_eq_or`,
  `GromovWitten.Orbibundle.coeff_zero_eulerOfRank_eq_or`
-/

open Set Topology AlgebraicTopology StableMappingClass.Recon StableMappingClass.Moduli OpenCochains
  Polynomial

noncomputable section

namespace OpenCochains

/-- Over a path-connected space every class of the degree of the Thom class is a multiple of it. -/
theorem HasThomIso.exists_eq_smul {R : Type} [CommRing R] {B W : Type} [TopologicalSpace B]
    [TopologicalSpace W] [PathConnectedSpace B] {f : C(W, B)} {D : Set W} {l : ℕ}
    {η : relativeCocycles R W R D (l + 1)} (h : HasThomIso f η)
    (c : relativeCohomology R W R D (l + 1)) : ∃ r : R, c = r • Submodule.Quotient.mk η := by
  obtain ⟨χ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  obtain ⟨a, e, ha, he⟩ := h.exists_of_eq (zero_add l) ⟨χ.1, χ.2.1⟩ χ.2.2
  obtain ⟨b⟩ : Nonempty B := inferInstance
  have h1 : a.1 = fun _ => a.1 (SingularSimplex.vertexAt b) := funext fun s => by
    obtain ⟨x, rfl⟩ := SingularSimplex.exists_vertexAt s
    exact mem_singularCocycles_zero_iff.1 (LinearMap.mem_ker.2 ha) x b
      (PathConnectedSpace.joined x b)
  have h2 : (cupApp f η 0 (l + 1) a).1 = a.1 (SingularSimplex.vertexAt b) • η.1 := by
    refine (congrArg (fun x => cochainCupAux (LinearMap.mul R R) 0 (l + 1) (l + 1) x η.1)
      (congrArg (singularCochainMap R R 0 f) h1)).trans (funext fun s => ?_)
    exact cochainCupAux_one_const _ _ s
  refine ⟨a.1 (SingularSimplex.vertexAt b), ?_⟩
  rw [← Submodule.Quotient.mk_smul]
  exact (relativeCohomology.mk_eq_mk_iff _ _).2 (mem_relativeCoboundaries_succ_iff.2
    ⟨e.1, e.2, eq_sub_of_add_eq' ((congrArg (· + _) h2).symm.trans he.symm)⟩)

end OpenCochains

namespace GromovWitten.Orbibundle

variable {B : Type} [TopologicalSpace B] [CompactSpace B] [PathConnectedSpace B] {D D' m : ℕ}
  {chart : B → OrbifoldChart D B} {chart' : B → OrbifoldChart D' B} {w w' : Fin (m + 1) → ℕ}
  {E : Orbibundle chart w} {F : Orbibundle chart' w'}

/-- **The Euler class depends on the real orbibundle alone**, up to its orientation. -/
theorem coeff_zero_eulerPolynomial_eq_or (H : C(E.Total, F.Total))
    (hzero : H.comp E.zero = F.zero) (h0 : ∀ x, H x ∈ range F.zero → x ∈ range E.zero) (b b' : B)
    (A : (Fin (m + 1) → ℂ) ≃L[ℝ] (Fin (m + 1) → ℂ))
    (hA : ∀ y, H ((E.chartAt b).toFun (0, y)) = (F.chartAt b').toFun (0, A y)) :
    F.eulerPolynomial.coeff 0 = E.eulerPolynomial.coeff 0 ∨
      F.eulerPolynomial.coeff 0 = -E.eulerPolynomial.coeff 0 := by
  have hH : MapsTo H (range E.zero)ᶜ (range F.zero)ᶜ := fun x hx h => hx (h0 x h)
  obtain ⟨c, hc⟩ := E.hasThomIso_thomCocycle.exists_eq_smul
    (relativeCohomology.map ℂ ℂ (2 * m + 1 + 1) H hH (Submodule.Quotient.mk F.thomCocycle))
  have h1 : c = 1 ∨ c = -1 := by
    let x : ↥(E.orbiChart b).source := ⟨0, (E.chartAt b).zero_mem⟩
    let x' : ↥(F.orbiChart b').source := ⟨0, (F.chartAt b').zero_mem⟩
    let j := (E.orbiChart b).fibre x
    let j' := (F.orbiChart b').fibre x'
    let a : C(Fin (m + 1) → ℂ, Fin (m + 1) → ℂ) := ⟨A, A.continuous⟩
    have hj : H.comp j = j'.comp a := ContinuousMap.ext hA
    have h2 : MapsTo (H.comp j) {0}ᶜ (range F.zero)ᶜ := hH.comp ((E.orbiChart b).mapsTo_fibre x)
    have h3 : MapsTo (j'.comp a) {0}ᶜ (range F.zero)ᶜ :=
      ((F.orbiChart b').mapsTo_fibre x').comp A.mapsTo_compl_zero
    have h4 := (congrArg (relativeCohomology.map ℂ ℂ (2 * (m + 1)) j
      ((E.orbiChart b).mapsTo_fibre x)) hc).trans (map_smul _ _ _)
    have h5 : relativeCohomology.map ℂ ℂ (2 * (m + 1)) a A.mapsTo_compl_zero (originClass ℂ m) =
        c • originClass ℂ m :=
      (congrArg (relativeCohomology.map ℂ ℂ (2 * (m + 1)) a A.mapsTo_compl_zero)
        (F.map_fibre_thomCocycle b' x').symm).trans ((relativeCohomology.map_map ℂ ℂ _ j' a _ _ _
          h3).trans ((LinearMap.congr_fun (relativeCohomology.map_congr ℂ ℂ _ h3 h2 hj.symm)
            _).trans ((relativeCohomology.map_map ℂ ℂ _ H j hH _ _ h2).symm.trans (h4.trans
              (congrArg (c • ·) (E.map_fibre_thomCocycle b x))))))
    have φ : (Fin (m + 1) → ℂ) ≃L[ℝ] (Fin (2 * m + 1 + 1) → ℝ) := .ofFinrankEq (by
      rw [Module.finrank_pi_fintype, Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, Complex.finrank_real_complex, smul_eq_mul]
      omega)
    refine (map_eq_or_eq_neg (n := 2 * m + 1) φ A (originClass ℂ m)).imp (fun h => ?_) fun h => ?_
    · refine (sub_eq_zero.1 (eq_zero_of_smul_originClass (m := m) ?_)).symm
      rw [sub_smul, one_smul, sub_eq_zero]
      exact h.symm.trans h5
    · refine eq_neg_of_add_eq_zero_left (eq_zero_of_smul_originClass (m := m) ?_)
      rw [add_smul, one_smul, ← h5]
      exact (congrArg (· + originClass ℂ m) h).trans (neg_add_cancel _)
  rw [coeff_zero_eulerPolynomial, coeff_zero_eulerPolynomial]
  have h2 : eulerClass F.zero F.thomCocycle = c • eulerClass E.zero E.thomCocycle := by
    refine Eq.trans ?_ ((congrArg (fun c => singularCohomologyB.map ℂ ℂ (2 * m + 1 + 1) E.zero
      (relativeCohomology.forget ℂ _ ℂ _ _ c)) hc).trans ?_)
    · exact (congrArg (fun z => singularCohomologyB.map ℂ ℂ (2 * m + 1 + 1) z
        (absoluteClass F.thomCocycle)) hzero).symm.trans (singularCohomologyB.map_map _ _ _ _).symm
    · exact (congrArg _ (map_smul _ _ _)).trans (map_smul _ _ _)
  rw [h2, map_smul]
  refine h1.imp (fun h => by rw [h, one_smul]) fun h => by rw [h, neg_one_smul]

/-- The Euler class depends on the real orbibundle alone, for all ranks. -/
theorem coeff_zero_eulerOfRank_eq_or {r r' : ℕ} {w : Fin r → ℕ} {w' : Fin r' → ℕ}
    {E : Orbibundle chart w} {F : Orbibundle chart' w'} (H : C(E.Total, F.Total))
    (hzero : H.comp E.zero = F.zero) (h0 : ∀ x, H x ∈ range F.zero → x ∈ range E.zero) (b b' : B)
    (A : (Fin r → ℂ) ≃ₗ[ℝ] (Fin r' → ℂ))
    (hA : ∀ y, H ((E.chartAt b).toFun (0, y)) = (F.chartAt b').toFun (0, A y)) :
    F.eulerOfRank.coeff 0 = E.eulerOfRank.coeff 0 ∨
      F.eulerOfRank.coeff 0 = -E.eulerOfRank.coeff 0 := by
  have h := A.finrank_eq
  simp only [finrank_real_of_complex, Module.finrank_fin_fun] at h
  obtain rfl : r = r' := by omega
  cases r with
  | zero => exact .inl rfl
  | succ r => exact coeff_zero_eulerPolynomial_eq_or H hzero h0 b b' A.toContinuousLinearEquiv hA

end GromovWitten.Orbibundle
