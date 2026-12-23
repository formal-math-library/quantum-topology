/-
Two framings of one linear operator have one index.
-/
import Canon.InstantonFloer.Framing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The index of a framing

For a linear operator on subspaces a framing of level `(m, n)` makes the kernel and the cokernel
finite dimensional, of dimensions whose difference is `n - m`.

## Main results

* `GaugeAnalysis.index_eq_index`: two framings of one linear operator have one index `n - m`.
-/

noncomputable section

namespace GaugeAnalysis

open Module Submodule
open SingularInstanton (Border IsLinearOn)

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {D : U → T} {U0 : Set U} {T0 : Set T} {Q0 : Set (U → ℝ)}

/-- The solutions of the homogeneous equation with the vectors of the border: their space is
that of the values of the added equations, and their parameters are those combinations of the
added vectors that are values of the operator. -/
theorem finrank_ker_add {E : Submodule ℝ U} {F : Submodule ℝ T} (f : E →ₗ[ℝ] T)
    (hf : ∀ u : E, f u = D u) (b : Border U T) (hb : b.IsFraming D (E : Set U) (F : Set T) Q0) :
    ∃ W : Submodule ℝ (Fin b.m → ℝ),
      FiniteDimensional ℝ (LinearMap.ker f) ∧
        b.n = finrank ℝ (LinearMap.ker f) + finrank ℝ W ∧
          Nonempty (((Fin b.m → ℝ) ⧸ W) ≃ₗ[ℝ] (↥F ⧸ (LinearMap.range f).comap F.subtype)) := by
  obtain ⟨hψ, -, hadd, hsmul, hsol⟩ := hb
  let Qm : E →ₗ[ℝ] (Fin b.n → ℝ) :=
    { toFun := fun u => b.Q u
      map_add' := fun u v => hadd u u.2 v v.2
      map_smul' := fun c u => hsmul c u u.2 }
  let Ψ : (Fin b.m → ℝ) →ₗ[ℝ] T := Fintype.linearCombination ℝ b.ψ
  have hΨ : ∀ p, Ψ p = ∑ j, p j • b.ψ j := Fintype.linearCombination_apply ℝ b.ψ
  let S : Submodule ℝ (E × (Fin b.m → ℝ)) :=
    LinearMap.ker (f.comp (LinearMap.fst ℝ _ _) + Ψ.comp (LinearMap.snd ℝ _ _))
  have hS : ∀ x : E × (Fin b.m → ℝ), x ∈ S ↔ D x.1 + ∑ j, x.2 j • b.ψ j = 0 := fun x => by
    simp [S, hf, hΨ]
  let e : S →ₗ[ℝ] (Fin b.n → ℝ) :=
    (Qm.comp (LinearMap.fst ℝ _ _) + b.M.mulVecLin.comp (LinearMap.snd ℝ _ _)).comp S.subtype
  have he : Function.Bijective e := by
    constructor
    · intro x y h
      obtain ⟨z, -, hz⟩ := hsol 0 F.zero_mem (e x)
      have hx : ((x.1.1 : U), x.1.2) = z := hz _ ⟨x.1.1.2, Prod.ext ((hS x.1).1 x.2) rfl⟩
      have hy : ((y.1.1 : U), y.1.2) = z := hz _ ⟨y.1.1.2, Prod.ext ((hS y.1).1 y.2) h.symm⟩
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hx.trans hy.symm)
      exact Subtype.ext (Prod.ext (Subtype.ext h1) h2)
    · intro y
      obtain ⟨z, ⟨hz, hzy⟩, -⟩ := hsol 0 F.zero_mem y
      exact ⟨⟨(⟨z.1, hz⟩, z.2), (hS _).2 (congrArg Prod.fst hzy)⟩, congrArg Prod.snd hzy⟩
  let eS : S ≃ₗ[ℝ] (Fin b.n → ℝ) := LinearEquiv.ofBijective e he
  have : FiniteDimensional ℝ S := eS.symm.finiteDimensional
  let π : S →ₗ[ℝ] (Fin b.m → ℝ) := (LinearMap.snd ℝ _ _).comp S.subtype
  let κ : LinearMap.ker π ≃ₗ[ℝ] LinearMap.ker f :=
    { toFun := fun x => ⟨x.1.1.1, by
        have h0 : x.1.1.2 = 0 := x.2
        simpa [hf, h0] using (hS x.1.1).1 x.1.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun u => ⟨⟨(u.1, 0), (hS _).2 (by rw [← hf, show f u.1 = 0 from u.2]; simp)⟩, rfl⟩
      left_inv := fun x => Subtype.ext (Subtype.ext (Prod.ext rfl (Eq.symm x.2)))
      right_inv := fun _ => rfl }
  refine ⟨LinearMap.range π, Module.Finite.equiv κ, ?_, ?_⟩
  · have h := π.finrank_range_add_finrank_ker
    rw [eS.finrank_eq, κ.finrank_eq, finrank_fin_fun] at h
    omega
  · let L : (Fin b.m → ℝ) →ₗ[ℝ] (↥F ⧸ (LinearMap.range f).comap F.subtype) :=
      (mkQ _).comp (Ψ.codRestrict F fun p => by
        rw [hΨ]
        exact F.sum_mem fun j _ => F.smul_mem _ (hψ j))
    have hker : LinearMap.ker L = LinearMap.range π := by
      ext p
      simp only [L, LinearMap.mem_ker, LinearMap.comp_apply, mkQ_apply, Quotient.mk_eq_zero,
        mem_comap, Submodule.subtype_apply, LinearMap.codRestrict_apply, LinearMap.mem_range]
      constructor
      · rintro ⟨u, hu⟩
        exact ⟨⟨(-u, p), (hS _).2 (by rw [← hf, map_neg, hu, ← hΨ]; exact neg_add_cancel _)⟩, rfl⟩
      · rintro ⟨⟨⟨u, p'⟩, hx⟩, rfl⟩
        refine ⟨-u, ?_⟩
        rw [map_neg, hf, hΨ]
        exact neg_eq_of_add_eq_zero_right ((hS _).1 hx)
    have hsurj : Function.Surjective L := fun q => by
      obtain ⟨⟨t, ht⟩, rfl⟩ := mkQ_surjective _ q
      obtain ⟨z, ⟨hz, hzy⟩, -⟩ := hsol t ht 0
      have h1 : D z.1 + ∑ j, z.2 j • b.ψ j = t := congrArg Prod.fst hzy
      refine ⟨z.2, (Submodule.Quotient.eq _).2 ⟨-⟨z.1, hz⟩, ?_⟩⟩
      rw [map_neg, hf, Submodule.subtype_apply, Submodule.coe_sub, LinearMap.codRestrict_apply,
        hΨ]
      show -D z.1 = _ - t
      rw [← h1]
      abel
    exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (L.quotKerEquivOfSurjective hsurj)⟩

/-- Two framings of one linear operator have one index. -/
theorem index_eq_index (hD : IsLinearOn D U0 T0) {b b' : Border U T}
    (hb : b.IsFraming D U0 T0 Q0) (hb' : b'.IsFraming D U0 T0 Q0) :
    (b.n : ℤ) - b.m = b'.n - b'.m := by
  obtain ⟨⟨E, rfl, hlin⟩, F, rfl⟩ := hD
  obtain ⟨W, hK, hn, ⟨e⟩⟩ := finrank_ker_add (IsLinearMap.mk' _ hlin) (fun _ => rfl) b hb
  obtain ⟨W', -, hn', ⟨e'⟩⟩ := finrank_ker_add (IsLinearMap.mk' _ hlin) (fun _ => rfl) b' hb'
  have h := (e.trans e'.symm).finrank_eq
  have h1 := W.finrank_quotient_add_finrank
  have h2 := W'.finrank_quotient_add_finrank
  rw [finrank_fin_fun] at h1 h2
  omega

end GaugeAnalysis

end
