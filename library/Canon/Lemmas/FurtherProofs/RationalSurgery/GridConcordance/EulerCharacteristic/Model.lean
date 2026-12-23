/-
The Euler characteristic of a finite model of the hat complex of a grid diagram of a knot.
-/
import Canon.Lemmas.GridConcordance.Algebra.EulerInvariance
import Canon.Lemmas.FurtherProofs.RationalSurgery.GridConcordance.EulerCharacteristic.AssociatedGradedSign

/-!
# The Euler characteristic of the filtered hat complex of a knot

A finitely generated filtered complex that is filtered chain homotopy equivalent to `Ĉ(G)` for a
grid diagram of a knot has the normalised Alexander polynomial of the knot as its graded Euler
characteristic: the associated graded complexes have isomorphic homology, and that of `Ĉ(G)` is
hat grid homology.

## Main results

* `GridConcordance.gradedEulerChar_pieceHomology_eq_eulerCharacteristic`: both sides through a
  filtered homotopy equivalence.
* `GridConcordance.isNormalizedAlexanderPolynomial_eulerCharacteristic`: the models of `Ĉ(G)`.
-/

open scoped Manifold LaurentPolynomial
open Grid

namespace FurtherProofs.RationalSurgery.GridConcordance

open _root_.GridConcordance

section Transfer

variable {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] {P F : ℤ → Submodule (ZMod 2) M}
  {d : M →ₗ[ZMod 2] M} {C : FilteredComplex}

/-- The graded Euler characteristic of the associated graded homology of a graded filtered complex
that is filtered chain homotopy equivalent to a finitely generated one is the signed count of the
generators of the latter. -/
theorem gradedEulerChar_pieceHomology_eq_eulerCharacteristic
    (hd : ∀ m, ∀ x ∈ P m, d x ∈ P (m - 1))
    (h : FilteredHomotopyEquivalent P F d C.grading C.filtration C.d) :
    Module.gradedEulerChar (ZMod 2) (fun m a : ℤ => GradedPieceHomology P F d m a) =
      C.eulerCharacteristic := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fintype C.Generator := Fintype.ofFinite _
  obtain ⟨-, -, f, g, k, k', hfG, hgG, hkG, hkG', hfF, hgF, hkF, hkF', hf, hg, hgf, hfg⟩ := h
  set e := Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) C.Generator
  have hs : ∀ (p : C.Generator → Prop) (v : C.Generator → ZMod 2),
      e.symm v ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | p x} ↔ ∀ x, v x ≠ 0 → p x := by
    intro p v
    rw [Finsupp.mem_supported']
    exact forall_congr' fun x => ⟨fun h hv => by_contra fun hp => hv (h hp),
      fun h hp => by_contra fun hv => hp (h hv)⟩
  let G' : ℤ → Submodule (ZMod 2) (C.Generator → ZMod 2) := fun m =>
    (C.grading m).comap e.symm.toLinearMap
  let F' : ℤ → Submodule (ZMod 2) (C.Generator → ZMod 2) := fun a =>
    (C.filtration a).comap e.symm.toLinearMap
  let d' := e.toLinearMap ∘ₗ C.d ∘ₗ e.symm.toLinearMap
  have hdd : ∀ v, C.d (C.d v) = 0 := LinearMap.congr_fun C.d_comp_d
  have hdC : ∀ (S T : Set C.Generator),
      (∀ x ∈ S, ∀ y ∈ (C.d (Finsupp.single x 1)).support, y ∈ T) →
      ∀ v ∈ Finsupp.supported (ZMod 2) (ZMod 2) S,
        C.d v ∈ Finsupp.supported (ZMod 2) (ZMod 2) T := by
    intro S T hST v hv
    rw [← Finsupp.sum_single v, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun x hx => ?_
    rw [← mul_one (v x), ← smul_eq_mul, ← Finsupp.smul_single, map_smul]
    exact Submodule.smul_mem _ _ ((Finsupp.mem_supported _ _).2 (hST x
      ((Finsupp.mem_supported _ _).1 hv hx)))
  have hd'G : ∀ m, ∀ v ∈ G' m, d' v ∈ G' (m - 1) := fun m v hv => by
    simp only [G', d', Submodule.mem_comap, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply] at hv ⊢
    exact hdC _ _ (fun x hx y hy => by
      rw [Set.mem_ofPred_eq, C.maslov_of_mem_support x y hy, hx]) _ hv
  have hd'F : ∀ a, ∀ v ∈ F' a, d' v ∈ F' a := fun a v hv => by
    simp only [F', d', Submodule.mem_comap, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply] at hv ⊢
    exact hdC _ _ (fun x hx y hy => (C.level_le_of_mem_support x y hy).trans hx) _ hv
  have hf' : ∀ v, f (d v) = C.d (f v) := LinearMap.congr_fun hf
  have hg' : ∀ v, g (C.d v) = d (g v) := LinearMap.congr_fun hg
  have hgf' : ∀ v, d (k v) + k (d v) = g (f v) - v := LinearMap.congr_fun hgf
  have hfg' : ∀ v, C.d (k' v) + k' (C.d v) = f (g v) - v := LinearMap.congr_fun hfg
  have hcompl : (g ∘ₗ e.symm.toLinearMap) ∘ₗ e.toLinearMap ∘ₗ f =
      LinearMap.id - d ∘ₗ (-k) - (-k) ∘ₗ d := LinearMap.ext fun v => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearMap.sub_apply, LinearMap.id_apply, LinearMap.neg_apply, map_neg]
    rw [← sub_add_cancel (g (f v)) v, ← hgf' v]
    abel
  have hcompr : (e.toLinearMap ∘ₗ f) ∘ₗ g ∘ₗ e.symm.toLinearMap = LinearMap.id -
      d' ∘ₗ (-(e.toLinearMap ∘ₗ k' ∘ₗ e.symm.toLinearMap)) -
      (-(e.toLinearMap ∘ₗ k' ∘ₗ e.symm.toLinearMap)) ∘ₗ d' := LinearMap.ext fun v => by
    simp only [d', LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearMap.sub_apply, LinearMap.id_apply, LinearMap.neg_apply, map_neg]
    have h := congrArg e (hfg' (e.symm v))
    rw [map_add, map_sub, LinearEquiv.apply_symm_apply] at h
    rw [← sub_add_cancel (e (f (g (e.symm v)))) v, ← h]
    abel
  rw [gradedEulerChar_eq_of_homotopy (G := P) (F := F) (d := d) (G' := G') (F' := F') (d' := d')
    hd hd'G (e.toLinearMap ∘ₗ f) (g ∘ₗ e.symm.toLinearMap) (-k)
    (-(e.toLinearMap ∘ₗ k' ∘ₗ e.symm.toLinearMap))
    (LinearMap.ext fun v => by simp [d', hf']) (LinearMap.ext fun v => by simp [d', hg'])
    (fun m v hv => by simpa [G'] using hfG m v hv)
    (fun m v hv => hgG m _ hv) (fun a v hv => by simpa [F'] using hfF a v hv)
    (fun a v hv => hgF a _ hv) (fun m v hv => by simpa using hkG m v hv)
    (fun a v hv => by simpa using hkF a v hv)
    (fun m v hv => by simpa [G'] using hkG' m _ hv)
    (fun a v hv => by simpa [F'] using hkF' a _ hv) hcompl hcompr,
    gradedEulerChar_gradedPieceHomology (M := C.maslov) (A := C.level)
      (fun m v => hs (fun x => C.maslov x = m) v) (fun a v => hs (fun x => C.level x ≤ a) v)
      (fun v => by simp [d', hdd]) hd'G hd'F,
    FilteredComplex.eulerCharacteristic, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [LaurentPolynomial.T, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]

end Transfer

variable {n : ℕ} {G : Diagram n} {i : Fin n}
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {C : FilteredComplex}

/-- A finitely generated model of `Ĉ(G)` for a grid diagram of a knot has the normalised Alexander
polynomial of the complement of the knot as its graded Euler characteristic. -/
theorem isNormalizedAlexanderPolynomial_eulerCharacteristic (hG : G.Presents K)
    (h : FilteredHomotopyEquivalent (hatGrading G i) (hatFiltration G i) (hatDifferential G i)
      C.grading C.filtration C.d) :
    Alexander.IsNormalizedAlexanderPolynomial ↥K.complement C.eulerCharacteristic := by
  obtain ⟨Δ, hΔ, -⟩ := Alexander.existsUnique_isNormalizedAlexanderPolynomial_complement K
  have h1 : Module.gradedEulerChar (ZMod 2) (fun m a : ℤ => GradedPieceHomology (hatGrading G i)
      (hatFiltration G i) (hatDifferential G i) m a) = C.eulerCharacteristic :=
    gradedEulerChar_pieceHomology_eq_eulerCharacteristic
      (fun _ _ hx => differential_mem_hatGrading G i hx) h
  exact (h1.symm.trans
    (gradedEulerChar_hatPieceHomology_eq_normalizedAlexander i hG hΔ)) ▸ hΔ

/-- The filtered hat complex of a knot has the normalised Alexander polynomial of the complement
of the knot as its graded Euler characteristic. -/
theorem IsHatKnotComplex.isNormalizedAlexanderPolynomial (h : IsHatKnotComplex K C) :
    Alexander.IsNormalizedAlexanderPolynomial ↥K.complement C.eulerCharacteristic := by
  obtain ⟨⟨n, G, hG⟩, hC⟩ := h
  obtain ⟨start, -⟩ := id hG
  exact isNormalizedAlexanderPolynomial_eulerCharacteristic hG (hC n G hG (start 0))

end FurtherProofs.RationalSurgery.GridConcordance
