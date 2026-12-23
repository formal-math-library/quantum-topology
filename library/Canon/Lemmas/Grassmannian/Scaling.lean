/-
The scalings of the complex projective line.
-/
import Canon.Lemmas.Grassmannian.CoframeSection

/-!
# The scalings of the projective line

Taking inverse images under a linear automorphism of `ℂ^n` is a continuous map of its
Grassmannians.  On the projective line, the lines through the origin of the dual of `ℂ²`, the maps
`[x : y] ↦ [x : t y]` are regular.

## Main results

* `Module.Grassmannian.exists_continuous_comap`.
* `Module.Grassmannian.exists_scaling`.
-/

open Set Topology

namespace Module.Grassmannian

attribute [local instance] Grassmannian.classicalTopology

/-- Taking inverse images under a linear automorphism is a continuous map of the Grassmannian. -/
theorem exists_continuous_comap {n c : ℕ} (s : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) :
    ∃ f : Grassmannian ℂ (Fin n → ℂ) c → Grassmannian ℂ (Fin n → ℂ) c, Continuous f ∧
      ∀ W, (f W).toSubmodule = W.toSubmodule.comap s.toLinearMap := by
  choose f hf using fun W : Grassmannian ℂ (Fin n → ℂ) c =>
    exists_toSubmodule_eq (W.toSubmodule.comap s.toLinearMap)
      ((Submodule.Quotient.equiv _ W.toSubmodule s
        (Submodule.map_comap_eq_of_surjective s.surjective _)).rank_eq.trans W.rank_quotient)
  refine ⟨f, continuous_iff_continuousAt.2 fun W => ?_, hf⟩
  obtain ⟨N, σ, hN, hW, hσ, hco⟩ := exists_section_coframe W
  refine (continuousOn_iff_continuous_domRestrict.2 ?_).continuousAt (hN.mem_nhds hW)
  refine continuous_of_isCoframe (A := fun W : N => σ W * LinearMap.toMatrix' s.toLinearMap)
    ((hσ.comp continuous_subtype_val).matrix_mul continuous_const) fun W => ?_
  ext x
  simp only [Set.domRestrict_apply, Submodule.mem_iInf, LinearMap.mem_ker, hf, Submodule.mem_comap,
    (hco W W.2).mem_iff, rowForms_apply, Pi.basisFun_equivFun, LinearEquiv.refl_apply,
    ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]

/-- **The scalings of the projective line**: the non-zero numbers `t` act on it by the regular maps
`[x : y] ↦ [x : t y]`, and the point `[1 : 1]` has a different image under each of them. -/
theorem exists_scaling :
    ∃ σ : ℂˣ → ↥(univ : Set (Grassmannian ℂ (Fin 2 → ℂ) 1 × Grassmannian ℂ (Fin 2 → ℂ) 0)) →
        ↥(univ : Set (Grassmannian ℂ (Fin 2 → ℂ) 1 × Grassmannian ℂ (Fin 2 → ℂ) 0)),
      (∀ t, IsRegularPairMap univ univ (σ t)) ∧ (∀ t, Continuous (σ t)) ∧
        (∀ t u W, σ t (σ u W) = σ (t * u) W) ∧ ∃ W, Function.Injective fun t => σ t W := by
  let s (t : ℂˣ) : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) :=
    LinearEquiv.piCongrRight fun i => LinearEquiv.smulOfUnit (if i = 0 then 1 else t)
  have h0 : ∀ t v, s t v 0 = v 0 := fun t v => one_smul ℂˣ (v 0)
  have h1 : ∀ t v, s t v 1 = t * v 1 := fun t v => rfl
  have hs : ∀ t u v, s u (s t v) = s (t * u) v := fun t u v => funext <| Fin.forall_fin_two.2
    ⟨by rw [h0, h0, h0], by rw [h1, h1, h1, Units.val_mul, mul_assoc, mul_left_comm]⟩
  choose f hf hfs using fun t => exists_continuous_comap (c := 1) (s t)
  choose g hg hgs using fun t => exists_continuous_comap (c := 0) (s t)
  refine ⟨fun t W => ⟨(f t W.1.1, g t W.1.2), mem_univ _⟩,
    fun t => isRegularPairMap_of_comap _ (s t).toLinearMap (fun W => hfs t _) fun W => hgs t _,
    fun t => (((hf t).comp (continuous_fst.comp continuous_subtype_val)).prodMk
      ((hg t).comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _,
    fun t u W => Subtype.ext (Prod.ext ?_ ?_), ?_⟩
  · refine Grassmannian.ext (Submodule.ext fun v => ?_)
    simp [hfs, hs]
  · refine Grassmannian.ext (Submodule.ext fun v => ?_)
    simp [hgs, hs]
  · obtain ⟨W, hW⟩ := exists_isCoframe_rowForms (B := Pi.basisFun ℂ (Fin 2))
      (A := Matrix.of fun _ : Fin 1 => (1 : Fin 2 → ℂ)) (linearIndependent_unique_iff.2 fun h => by
        simpa using LinearMap.congr_fun h (Pi.single 0 1))
    obtain ⟨W', -⟩ := exists_isCoframe_rowForms (B := Pi.basisFun ℂ (Fin 2))
      (A := (0 : Matrix (Fin 0) (Fin 2) ℂ)) linearIndependent_empty_type
    refine ⟨⟨(W, W'), mem_univ _⟩, fun t u h => Units.ext ?_⟩
    have hm : ∀ v, v ∈ W.toSubmodule ↔ v 0 + v 1 = 0 := fun v => by
      simp [hW.mem_iff]
    have h2 : ![-(t : ℂ), 1] ∈ (f t W).toSubmodule := by
      simp [hfs, hm, h0, h1]
    rw [show (f t W).toSubmodule = (f u W).toSubmodule from
      congrArg (fun P => P.1.1.toSubmodule) h, hfs, Submodule.mem_comap, hm] at h2
    simpa [h0, h1, neg_add_eq_zero] using h2

end Module.Grassmannian
