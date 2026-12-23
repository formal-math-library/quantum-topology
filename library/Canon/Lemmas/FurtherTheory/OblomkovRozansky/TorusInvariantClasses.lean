import Canon.Lemmas.OblomkovRozansky.FixedPart
import Canon.Lemmas.OblomkovRozansky.RationalWeights
import Canon.MatrixFactorization.Equivariant.Category
import Canon.MatrixFactorization.Equivariant.Weight

/-!
# The torus-invariant classes of a factorization of zero

The torus `T^ℓ` acts semisimply on the cochains of a weakly equivariant factorization and commutes
with the total operator, so taking its invariants commutes with taking homology: an invariant class
has an invariant cycle in it, and an invariant cycle that bounds is the boundary of an invariant
cochain.

## Main results

* `FurtherTheory.exists_invariant_cycle_of_invariant_class`: every invariant class contains an
  invariant cochain.
* `FurtherTheory.exists_invariant_primitive`: an invariant boundary bounds an invariant cochain.
-/

noncomputable section

open MatrixFactorization OblomkovRozansky

namespace FurtherTheory

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} (X : MixedFactorization S F)

/-- The action of the torus `T^ℓ` on the cochains of a factorization. -/
def torusCochainAction : (Fin ℓ → Fin n → ℂˣ) →* Module.End ℂ (S.cochains X.carrier) :=
  (cochainAction S X.rep).comp (MonoidHom.inl _ (ℂˣ × ℂˣ))

theorem iSup_weightVectors_torusCochainAction :
    ⨆ χ, weightVectors (torusCochainAction X) χ = ⊤ :=
  iSup_weightVectors_comp (iSup_weightVectors_cochainAction X.rational) _

/-- The total operator on cochains, as a linear map. -/
def totalLinear : S.cochains X.carrier →ₗ[ℂ] S.cochains X.carrier where
  toFun m := ⟨X.total m.1, X.total_mem_cochains m.2⟩
  map_add' m m' := Subtype.ext (X.total_add m.2 m'.2)
  map_smul' c m := Subtype.ext (by
    show X.total (c • m.1) = c • X.total m.1
    rw [EquivariantFactorization.total, BorelSpace.totalOp, BorelSpace.totalOp, BorelSpace.ce,
      BorelSpace.ce, BorelSpace.ceOn_smul X.rational _ m.2, BorelSpace.act_smul, smul_add])

/-- The total operator commutes with the torus. -/
theorem totalLinear_torusCochainAction (t : Fin ℓ → Fin n → ℂˣ) (m : S.cochains X.carrier) :
    totalLinear X (torusCochainAction X t m) = torusCochainAction X t (totalLinear X m) := by
  refine Subtype.ext ?_
  show X.total (S.formRep X.rep (1, t, 1) m.1) = S.formRep X.rep (1, t, 1) (X.total m.1)
  have e₁ := BorelSpace.ceOn_formRep (ρ := X.rep) (1, t, 1) X.rational Finset.univ m.2
  have e₂ := BorelSpace.act_formRep (1, t, 1) X.sign_sign X.homogeneous m.1
  rw [zpow_one] at e₂
  rw [EquivariantFactorization.total, BorelSpace.totalOp, BorelSpace.totalOp, BorelSpace.ce,
    BorelSpace.ce, BorelSpace.formRep_add, e₁, e₂]
  simp

/-- The projection of the cochains on the torus invariant ones. -/
def invariantProjection : Module.End ℂ (S.cochains X.carrier) :=
  weightProjection (iSup_weightVectors_torusCochainAction X) 1

theorem formRep_invariantProjection (t : Fin ℓ → Fin n → ℂˣ) (m : S.cochains X.carrier) :
    S.formRep X.rep (1, t, 1) (invariantProjection X m).1 = (invariantProjection X m).1 := by
  have h := weightProjection_mem (iSup_weightVectors_torusCochainAction X) 1 m t
  rw [MonoidHom.one_apply, one_smul] at h
  exact congrArg Subtype.val h

theorem invariantProjection_of_invariant {m : S.cochains X.carrier}
    (hm : ∀ t, S.formRep X.rep (1, t, 1) m.1 = m.1) : invariantProjection X m = m :=
  weightProjection_of_mem _ fun t => Subtype.ext ((hm t).trans (one_smul ℂ m.1).symm)

theorem totalLinear_invariantProjection (m : S.cochains X.carrier) :
    totalLinear X (invariantProjection X m) = invariantProjection X (totalLinear X m) :=
  map_weightProjection _ _ _ (totalLinear_torusCochainAction X) 1 m

/-- A cochain that bounds and is invariant under the torus bounds an invariant cochain. -/
theorem exists_invariant_primitive {g h : Finset (Root n ℓ) → S.Point → X.carrier}
    (hh : h ∈ S.cochains X.carrier) (hg : g = X.total h)
    (hinv : ∀ t, S.formRep X.rep (1, t, 1) g = g) :
    ∃ h' ∈ S.cochains X.carrier, (∀ t, S.formRep X.rep (1, t, 1) h' = h') ∧ X.total h' = g := by
  refine ⟨(invariantProjection X ⟨h, hh⟩).1, (invariantProjection X ⟨h, hh⟩).2,
    fun t => formRep_invariantProjection X t _, ?_⟩
  have e := congrArg Subtype.val ((totalLinear_invariantProjection X ⟨h, hh⟩).trans
    (invariantProjection_of_invariant X (m := totalLinear X ⟨h, hh⟩) fun t => by
      show S.formRep X.rep (1, t, 1) (X.total h) = X.total h
      rw [← hg, hinv t]))
  exact e.trans hg.symm

/-- A cochain whose class modulo boundaries is invariant under the torus differs by a boundary
from an invariant cochain. -/
theorem exists_invariant_cycle_of_invariant_class
    {g : Finset (Root n ℓ) → S.Point → X.carrier} (hg : g ∈ S.cochains X.carrier)
    (hclass : ∀ t, ∃ h ∈ S.cochains X.carrier, S.formRep X.rep (1, t, 1) g - g = X.total h) :
    ∃ g' ∈ S.cochains X.carrier, ∃ h ∈ S.cochains X.carrier,
      (∀ t, S.formRep X.rep (1, t, 1) g' = g') ∧ g - g' = X.total h := by
  classical
  have hs := iSup_weightVectors_torusCochainAction X
  set U := LinearMap.range (totalLinear X)
  have key : ∀ (χ : (Fin ℓ → Fin n → ℂˣ) →* ℂ), χ ≠ 1 →
      weightProjection hs χ ⟨g, hg⟩ ∈ U := by
    intro χ hχ
    obtain ⟨t, ht⟩ : ∃ t, χ t ≠ 1 := not_forall.1 fun h => hχ (MonoidHom.ext h)
    obtain ⟨h, hh, e⟩ := hclass t
    have e' : torusCochainAction X t ⟨g, hg⟩ - ⟨g, hg⟩ = totalLinear X ⟨h, hh⟩ := Subtype.ext e
    have hcomm : ∀ v, torusCochainAction X t (weightProjection hs χ v) =
        weightProjection hs χ (torusCochainAction X t v) :=
      fun v => map_weightProjection hs hs _ (fun s w => by
        rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply]) χ v
    have e'' : (χ t - 1) • weightProjection hs χ ⟨g, hg⟩ =
        totalLinear X (weightProjection hs χ ⟨h, hh⟩) := by
      rw [map_weightProjection hs hs _ (totalLinear_torusCochainAction X), ← e', map_sub, ← hcomm,
        weightProjection_mem hs χ _ t]
      exact (sub_smul (χ t) (1 : ℂ) (weightProjection hs χ ⟨g, hg⟩)).trans
        (congrArg _ (one_smul ℂ (weightProjection hs χ ⟨g, hg⟩)))
    rw [← inv_smul_smul₀ (sub_ne_zero.2 ht) (weightProjection hs χ ⟨g, hg⟩)]
    exact U.smul_mem _ ⟨_, e''.symm⟩
  obtain ⟨t, w, e, hw, -⟩ := exists_sum_weightVectors (ρ := torusCochainAction X)
    (orbit_mem_span_characters hs (⟨g, hg⟩ : S.cochains X.carrier))
  have hdiff : (⟨g, hg⟩ : S.cochains X.carrier) - invariantProjection X ⟨g, hg⟩ ∈ U := by
    have hw' : ∀ χ ∈ t, w χ - invariantProjection X (w χ) ∈ U := by
      intro χ hχ
      rcases eq_or_ne χ 1 with rfl | hne
      · rw [invariantProjection, weightProjection_of_mem hs (hw 1 hχ), sub_self]
        exact U.zero_mem
      · rw [invariantProjection, weightProjection_of_mem_ne hs hne (hw χ hχ), sub_zero]
        have h' : weightProjection hs χ ⟨g, hg⟩ = w χ := by
          rw [e, map_sum, Finset.sum_eq_single χ
            (fun ψ hψ hne' => weightProjection_of_mem_ne hs hne' (hw ψ hψ)) fun h => absurd hχ h,
            weightProjection_of_mem hs (hw χ hχ)]
        exact h' ▸ key χ hne
    rw [e, map_sum, ← Finset.sum_sub_distrib]
    exact Submodule.sum_mem _ hw'
  obtain ⟨h, hh⟩ := hdiff
  exact ⟨(invariantProjection X ⟨g, hg⟩).1, (invariantProjection X ⟨g, hg⟩).2, h.1, h.2,
    fun t => formRep_invariantProjection X t _, (congrArg Subtype.val hh).symm⟩

end FurtherTheory
