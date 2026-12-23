import Canon.Lemmas.Jacobi.Forest.PhiAttachStar
import Canon.Lemmas.Kontsevich.Milnor.AlgebraMain
import Canon.Lemmas.Kontsevich.Milnor.DeframeFeet
import Canon.Lemmas.Kontsevich.Milnor.DegreeOneTerm
import Canon.Lemmas.Kontsevich.Milnor.LogTreeAssembly
import Canon.Lemmas.Jacobi.Forest.DeframeFree
import Canon.Lemmas.Jacobi.Forest.Glue
import Canon.Lemmas.Jacobi.Forest.PhiTop
import Canon.Lemmas.Jacobi.Forest.TreeMapPolar
import Canon.Lemmas.Jacobi.Forest.Xi

/-!
# The tree part of the integral of a string link from the two comparison formulas

Let `Z'_d` be the part of degree `d` of the Kontsevich integral of a tangle `T` on `m` strings
without its framing, and let `a j d`, for every string `j`, be the terms of a noncommutative
power series in `m` variables (the value at the bottom end of the `j`-th string of the solution
of the Wirtinger–Knizhnik–Zamolodchikov system). This file derives the statement on the tree
part of the integral from

* the formula of the Kontsevich side: `Z'_d · τ_j` is the sum over `p + q = d + 1` of the chords
  of `a j p` times `Z'_q`, modulo the diagrams with a cycle or a component with two legs on the
  extra strand;
* the formula of the Milnor side: the series `a j` is `A_j` up to degree `K`, and its term of
  degree `K + 1` is the commutator of `A_j` with a Lie element `ℓ_j`.

It is the instance of `Kontsevich.Milnor.mem_cyclePart_and_treeMap_eq` for the maps of diagrams:
the symmetrization map, the star functional, the polarised tree maps, the gluing maps, the
deframing and the coefficient of the empty diagram.

## Main results

* `Kontsevich.Milnor.unframedTerm_mem_cyclePart_and_treeMap_eq`: `Z'_n` is a combination of
  diagrams with a cycle for `0 < n < K`, and the tree map of the element that the
  symmetrization map carries to `Z'_K` is `∑_j a_j ⊗ ℓ_j`.
-/

noncomputable section

open TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

namespace Kontsevich

namespace Milnor

open Jacobi Jacobi.TangleSpace Jacobi.Forest FreeLieAlgebra SmallDiagram stringLinkIntegral

variable {m : ℕ}

/-- **From the two comparison formulas to the tree part of the integral.** Let `T` be a tangle
on `m` strings, `Z'_d` the part of degree `d` of its Kontsevich integral without the framing,
and `a j d`, for every string `j` and every degree `d`, noncommutative polynomials in `m`
variables such that

* the relation of the Kontsevich side holds: `Z'_d · τ_j` is the sum over `p + q = d + 1` of
  the chords of `a j p` times `Z'_q`, modulo the diagrams with a cycle or a component with two
  legs on the extra strand;
* `a j 0 = 0`, `a j 1 = A_j`, `a j d = 0` for `2 ≤ d ≤ K`, and `a j (K + 1) = A_j ℓ_j - ℓ_j A_j`
  for a Lie element `ℓ_j` in which the coefficient of `A_j` vanishes.

Then `Z'_n` is a combination of diagrams with a cycle for `0 < n < K`, and the tree map of the
element that the symmetrization map carries to `Z'_K` is `∑_j a_j ⊗ ℓ_j`. -/
theorem unframedTerm_mem_cyclePart_and_treeMap_eq {K : ℕ} (hK : 1 ≤ K) (T : TangleB m 0)
    {a : Fin m → ℕ → FreeAlgebra ℂ (Fin m)} {ℓ : Fin m → FreeLieAlgebra ℂ (Fin m)}
    (ha0 : ∀ j, a j 0 = 0) (ha1 : ∀ j, a j 1 = FreeAlgebra.ι ℂ j)
    (ha : ∀ j d, 2 ≤ d → d ≤ K → a j d = 0)
    (haK : ∀ j, a j (K + 1) = FreeAlgebra.ι ℂ j * toFreeAlgebra ℂ (Fin m) (ℓ j) -
      toFreeAlgebra ℂ (Fin m) (ℓ j) * FreeAlgebra.ι ℂ j)
    (hℓ : ∀ j, genCoeff ℂ j (ℓ j) = 0)
    (hKON : ∀ (d : ℕ) (j : Fin m),
      stack ℂ (starKinds m) (starKinds_free m) (emb ℂ m (unframedTerm T d)) (strutClass ℂ m j) -
        ∑ q ∈ Finset.HasAntidiagonal.antidiagonal (d + 1),
          stack ℂ (starKinds m) (starKinds_free m) (top ℂ m (a j q.1))
            (emb ℂ m (unframedTerm T q.2)) ∈ starPart ℂ (starKinds m)) :
    (∀ n, 0 < n → n < K →
        unframedTerm T n ∈ cyclePart ℂ (fun _ : Fin m => SiteKind.interval)) ∧
      ∃ β : TangleSpace ℂ (fun _ : Fin m => SiteKind.asterisk),
        symmetrization ℂ (List.finRange m) (fun _ : Fin m => SiteKind.asterisk)
          (fun _ : Fin m => SiteKind.interval) (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
          (fun t ht => absurd (List.mem_finRange t) ht) β = unframedTerm T K ∧
        treeMap ℂ m β = ∑ j, Finsupp.single j (1 : ℂ) ⊗ₜ[ℂ] ℓ j := by
  have hΦ : ∀ x ∈ starPart ℂ (starMixedKinds m), Phi ℂ m x = 0 :=
    fun x hx => Phi_eq_zero_of_mem_starPart ℂ hx
  have hdeg : ∀ d, (strandSymm ℂ m).symm (unframedTerm T d) ∈
      degreePart ℂ (fun _ : Fin m => SiteKind.asterisk) d := fun d =>
    mem_degreePart_of_map_mem (strandSymm ℂ m).toLinearMap
      (fun n x hx => symmetrization_mem_degreePart (List.nodup_finRange m)
        (fun _ _ => ⟨rfl, rfl⟩) (fun t ht => absurd (List.mem_finRange t) ht) hx)
      (strandSymm ℂ m).injective
      (by
        rw [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
        exact unframedTerm_mem_degreePart T d)
  have key := mem_cyclePart_and_treeMap_eq (k := ℂ) (m := m) (K := K) hK
    (s := (strandSymm ℂ m).toLinearMap) (Ξ := xi (Phi ℂ m)) (dd := polarTreeMap ℂ m)
    (glue := glue ℂ (Fin m)) (P := deframeFree ℂ m)
    (ε := vertexFreeQuot ℂ (fun _ : Fin m => SiteKind.asterisk))
    (one := (cyclePart ℂ (fun _ : Fin m => SiteKind.asterisk)).mkQ
      (of ℂ (fun _ : Fin m => SiteKind.asterisk) (TangleDiagram.empty (Fin m))))
    (SS := fun D => ∃ (j : Fin m) (E : TangleDiagram (Fin m)), D = (strandChord j j).stack E)
    (a := a) (ℓ := ℓ) (β := fun d => (strandSymm ℂ m).symm (unframedTerm T d))
    (fun x hx => xi_eq_zero_of_mem_starPart hΦ hx)
    (fun b j => xi_strut_sub (F := (adGen ℂ j).rTensor _ ∘ₗ polarTreeMap ℂ m j)
      (fun D => Phi_sum_attachStar ℂ D j) b)
    (fun u => xi_top hΦ (f := (TensorProduct.mk ℂ _ _).flip _)
      (fun w => Phi_of_topDiagram ℂ w) u)
    (fun x hx => deframeFree_mem_cyclePart hx)
    (fun D hD => by
      obtain ⟨j, E, rfl⟩ := hD
      exact Submodule.mem_sup_right (deframeFree_of_stack_strandChord j E))
    sum_glue_polarTreeMap
    (fun j y => by
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
      induction x using TangleSpace.induction_on with
      | h0 =>
        rw [map_zero, tmul_zero, map_zero]
        exact Submodule.zero_mem _
      | hof E =>
        rw [glue_of_tmul_mk_of]
        exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨_, ⟨j, E, rfl⟩, rfl⟩)
      | hadd x y hx hy =>
        rw [map_add, tmul_add, map_add]
        exact Submodule.add_mem _ hx hy
      | hsmul r x hx =>
        rw [map_smul, tmul_smul, map_smul]
        exact Submodule.smul_mem _ r hx)
    (vertexFreeQuot_mkQ_of_empty ℂ _) treeMap_eq_sum_polarTreeMap ha0 ha1 ha haK hdeg
    (fun d => deframeFree_eq_self_of_deframe_strandSymm (by
      rw [LinearEquiv.apply_symm_apply]
      exact deframe_unframedTerm T d))
    (by
      rw [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, unframedTerm_zero]
      exact emb_one ℂ m)
    (fun d j => by
      simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      exact hKON d j)
    hℓ
    (fun j => by
      rcases Nat.lt_or_ge K 2 with h2 | h2
      · have h1 : K = 1 := by omega
        subst h1
        exact diagCoeff_treeMap_eq_zero_of_strandSymm_eq_unframedTerm_one T
          (LinearEquiv.apply_symm_apply _ _) j
      · exact diagCoeff_treeMap_eq_zero_of_mem_degreePart j h2 (hdeg K))
  refine ⟨fun n hn hnK => ?_, (strandSymm ℂ m).symm (unframedTerm T K),
    (strandSymm ℂ m).apply_symm_apply _, key.2⟩
  have h1 := symmetrization_mem_cyclePart (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
    (fun t ht => absurd (List.mem_finRange t) ht) (key.1 n hn hnK)
  have e : symmetrization ℂ (List.finRange m) _ _ (List.nodup_finRange m)
      (fun _ _ => ⟨rfl, rfl⟩) (fun t ht => absurd (List.mem_finRange t) ht)
      ((strandSymm ℂ m).symm (unframedTerm T n)) = unframedTerm T n :=
    (strandSymm ℂ m).apply_symm_apply _
  rwa [e] at h1

end Milnor

end Kontsevich

end
