/-
Forgetting marked points of stable curves that stay stable.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.AddMarks
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Compact
import Canon.Lemmas.StableMappingClass.Moduli.Maps.ModuliMaps

/-!
# Forgetting marked points of stable curves that stay stable

When a stable curve stays stable without some of its marked points, its class without them depends
continuously on its class with them.

## Main definitions

* `StableMappingClass.Moduli.KeepsMarks`: a curve is another one with fewer marked points.

## Main results

* `StableMappingClass.Moduli.exists_continuous_keepsMarks`: on classes it is a continuous map.
* `StableMappingClass.Moduli.tendsto_mk_of_keepsMarks`: convergent curves converge with fewer marks.
-/

open Function Set Topology Filter

noncomputable section

namespace StableMappingClass.Moduli

variable {g k m n : ℕ}

/-- The stable curve `D` is the stable curve `E` **with only the marked points** of indices `σ i`:
a biholomorphism of the normalisations carries nodes to nodes and the marked point `i` of `D` to
the marked point `σ i` of `E`. -/
def KeepsMarks (E : StableNodalCurve g n) (σ : Fin m → Fin n) (D : StableNodalCurve g m) : Prop :=
  ∃ e : RiemannSurface.Biholomorph D.carrier E.carrier,
    Sym2.map e.toEquiv '' D.nodePairs = E.nodePairs ∧ ∀ i, e.toEquiv (D.mark i) = E.mark (σ i)

variable {E : StableNodalCurve g n}

/-- Another order of the marked points is a relabelling. -/
theorem KeepsMarks.relabelMap_eq {D : StableNodalCurve g n} {π : Equiv.Perm (Fin n)}
    (h : KeepsMarks E π D) : relabelMap g π.symm (.mk E) = .mk D := by
  obtain ⟨e, he, hm⟩ := h
  refine Moduli.relabelMap_eq ⟨fun ⟨_, i⟩ => Or.inl ⟨π.symm i, by simp⟩, fun _ => e.toEquiv.symm,
    fun _ => ⟨e.mdifferentiable_invFun, (biholHomeomorph e).symm.isOpenEmbedding⟩,
    ⟨fun ⟨_, _⟩ ⟨_, _⟩ h => Sigma.ext rfl (heq_of_eq (e.toEquiv.symm.injective h)),
      fun y => ⟨⟨(), e.toEquiv y⟩, e.toEquiv.symm_apply_apply y⟩⟩, ?_,
    fun j => (e.toEquiv.symm_apply_eq.2 (hm j).symm).symm⟩
  rw [iUnion_const, image_empty, union_empty, ← he, ← image_comp]
  exact (image_id _).symm.trans (image_congr' fun z => by induction z; simp)

/-- A curve with fewer marked points gets some of them back. -/
theorem KeepsMarks.exists_append {D : StableNodalCurve g m} {σ : Fin m → Fin n}
    (h : KeepsMarks E σ D) {τ : Fin k → Fin n} (hτ : Injective (Fin.append σ τ)) :
    ∃ D' : StableNodalCurve g (m + k), KeepsMarks E (Fin.append σ τ) D' ∧
      KeepsMarks D' (Fin.castAdd k) D := by
  obtain ⟨e, he, hm⟩ := h
  obtain ⟨-, hτ, hστ⟩ := Fin.append_injective_iff.1 hτ
  have hx : Injective fun j => e.toEquiv.symm (E.mark (τ j)) :=
    e.toEquiv.symm.injective.comp (E.injective_mark.comp hτ)
  have hs (j : Fin k) : e.toEquiv.symm (E.mark (τ j)) ∉ D.branchSet ∪ range D.mark := by
    rintro (hj | ⟨i, hi⟩)
    · refine mark_notMem_branchSet E (τ j) ?_
      rw [branchSet_eq_image he.symm]
      exact ⟨_, hj, e.toEquiv.apply_symm_apply _⟩
    · rw [Equiv.eq_symm_apply, hm] at hi
      exact hστ i j (E.injective_mark hi)
  refine ⟨D.addMarks _ hx hs, ⟨e, he, fun i => ?_⟩, biholRefl _, ?_,
    fun i => (D.mark_addMarks_castAdd _ hx hs i).symm⟩
  · induction i using Fin.addCases with
    | left i => rw [StableNodalCurve.mark_addMarks_castAdd, Fin.append_left, hm]
    | right j => rw [StableNodalCurve.mark_addMarks_natAdd, Fin.append_right,
        Equiv.apply_symm_apply]
  · simp [biholRefl, StableNodalCurve.nodePairs]

/-- Forgetting the last marked points of curves that stay stable is a continuous map. -/
theorem exists_continuous_keepsMarks_castAdd (h : 2 < 2 * g + m) (k : ℕ) :
    ∃ F : StableNodalCurve.Moduli g (m + k) → StableNodalCurve.Moduli g m, Continuous F ∧
      ∀ {E D}, KeepsMarks E (Fin.castAdd k) D → F (.mk E) = .mk D := by
  induction k with
  | zero => exact ⟨id, continuous_id, fun ⟨e, he, hm⟩ =>
      (mk_eq_mk_iff.2 ⟨e, he, fun i => (hm i).symm⟩).symm⟩
  | succ k ih =>
    obtain ⟨F, hF, hFm⟩ := ih
    refine ⟨F ∘ forgetClass (show 2 < 2 * g + (m + k) by omega),
      hF.comp (continuous_forgetClass_moduli _), fun {E D} hD => ?_⟩
    have hc : Fin.append (Fin.castAdd (k + 1)) (fun j => (Fin.natAdd m j).castSucc) =
        (Fin.castSucc : Fin (m + k) → Fin (m + k + 1)) := by
      ext i
      induction i using Fin.addCases <;> simp
    obtain ⟨D', ⟨e, he, hm⟩, hD'⟩ := hD.exists_append (hc ▸ Fin.castSucc_injective (m + k))
    rw [comp_apply, forgetClass_eq _ (C := D') ⟨e.toEquiv, e.mdifferentiable_toFun,
      (biholHomeomorph e).isOpenEmbedding, Or.inl ⟨e.toEquiv.surjective, he.symm,
        fun j => ((hm j).trans (congrArg E.mark (congrFun hc j))).symm⟩⟩]
    exact hFm hD'

/-- **Forgetting marked points** of curves that stay stable is a continuous map. -/
theorem exists_continuous_keepsMarks (h : 2 < 2 * g + m) {σ : Fin m → Fin n} (hσ : Injective σ) :
    ∃ F : StableNodalCurve.Moduli g n → StableNodalCurve.Moduli g m, Continuous F ∧
      ∀ {E D}, KeepsMarks E σ D → F (.mk E) = .mk D := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le
    (show m ≤ n by simpa using Fintype.card_le_of_injective σ hσ)
  obtain ⟨F, hF, hFm⟩ := exists_continuous_keepsMarks_castAdd h k
  let π : Equiv.Perm (Fin (m + k)) := Equiv.extendSubtype
    ((Equiv.ofInjective _ (Fin.castAdd_injective m k)).symm.trans (Equiv.ofInjective σ hσ))
  have hπ (i : Fin m) : π (Fin.castAdd k i) = σ i :=
    (Equiv.extendSubtype_apply_of_mem _ _ (mem_range_self i)).trans
      (congrArg σ (Equiv.ofInjective_symm_apply (Fin.castAdd_injective m k) i))
  refine ⟨F ∘ relabelMap g π.symm, hF.comp (map_continuous _), fun {E D} hD => ?_⟩
  have hc : Fin.append σ (fun j => π (Fin.natAdd m j)) = π := by
    ext i
    induction i using Fin.addCases <;> simp [hπ]
  obtain ⟨D', hE, hD'⟩ := hD.exists_append (hc ▸ π.injective)
  rw [comp_apply, (hc ▸ hE : KeepsMarks E π D').relabelMap_eq, hFm hD']

/-- **Converging stable curves converge with fewer marked points**, if all of them stay stable. -/
theorem tendsto_mk_of_keepsMarks {α : Type*} {l : Filter α} {σ : Fin m → Fin n}
    (hσ : Injective σ) {E : α → StableNodalCurve g n} {D : α → StableNodalCurve g m}
    (h : ∀ᶠ a in l, KeepsMarks (E a) σ (D a)) {E₀ : StableNodalCurve g n}
    {D₀ : StableNodalCurve g m} (h₀ : KeepsMarks E₀ σ D₀)
    (hE : Tendsto (fun a => StableNodalCurve.Moduli.mk (E a)) l (𝓝 (.mk E₀))) :
    Tendsto (fun a => StableNodalCurve.Moduli.mk (D a)) l (𝓝 (.mk D₀)) := by
  obtain ⟨F, hF, hFm⟩ := exists_continuous_keepsMarks (g := g) (by
    by_contra hg
    exact (isEmpty_moduli_of_le_two (not_lt.1 hg)).false (.mk D₀)) hσ
  refine hFm h₀ ▸ ((hF.tendsto _).comp hE).congr' ?_
  filter_upwards [h] with a ha using hFm ha

end StableMappingClass.Moduli
