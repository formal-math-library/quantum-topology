/-
Smooth families of elements of a constant ring satisfy descent.
-/
import Canon.Lemmas.FurtherNotions.CompletedDescent.ConstantForms
import Canon.Lemmas.FurtherNotions.CompletedDescent.SmoothFamilies

/-!
# Smooth families in a constant ring

The constant prefactorization algebra of a commutative real algebra that is a convenient vector
space satisfies descent for Weiss covers on the smooth maps from every manifold.

* `FurtherNotions.PrefactorizationAlgebra.ConstantRing.isQuasiIsoOn_smooth`: descent for smooth maps.
-/

open Set TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherNotions.PrefactorizationAlgebra.ConstantRing

variable {A : Type} [CommRing A] [Algebra ℝ A] {κ : Type*} {φ : κ → A → ℝ} {ι : Type}
  {V : ι → Opens ℕ} {d : ℕ} {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N] [T2Space N]
  [SecondCountableTopology N]

/-- **Descent for smooth maps** to a constant ring. -/
theorem isQuasiIsoOn_smooth (h : IsConvenientOn φ univ) {U : Opens ℕ} (hV : U.IsWeissCover V)
    (k : ℕ) :
    let F := (ringData ℕ A).algebra
    let S := plainFiltration F
    IsQuasiIsoOn
      (fun m => {c : N → CechFamily F V | ((∀ t (p : ℕ) i q, q ≠ m + p → c t p i q = 0) ∧
        (∀ k t₀, ∃ W ∈ 𝓝 t₀,
          {σ : Σ p : ℕ, Fin (p + 1) → ι | ∃ t ∈ W, c t σ.1 σ.2 (m + σ.1) ∉ S k _ _}.Finite) ∧
        ∀ p i q, ∀ ψ ∈ forms φ _ q, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ fun t => ψ (c t p i q)) ∧
        ∀ t p i q, c t p i q ∈ S k _ q})
      (fun m c t => cechDifferential F S V m (c t))
      (fun m => {b : N → ∀ q, (F.obj U).X q | (∀ t q, q ≠ m → b t q = 0) ∧
        (∀ q, ∀ ψ ∈ forms φ U q, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ fun t => ψ (b t q)) ∧
          ∀ t q, b t q ∈ S k U q})
      (fun _ b t q => (F.obj U).d (q - 1) q (b t (q - 1)))
      fun c t => cechAugmentation F S V hV.1 (c t) := by
  intro F S
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) N
  have hS := (satisfiesCompletedWeissDescent A).1
  let l (i : κ) : A →ₗ[ℝ] ℝ :=
    { toFun := φ i
      map_add' := fun x y => h.map_add i x trivial y trivial
      map_smul' := fun c x => h.map_smul i c x trivial }
  refine PrefactorizationAlgebra.isQuasiIsoOn_smooth (F := F) (S := S) ?_ hS ?_ hV.1 k
    fun K hK => ?_
  · rintro U p _ ⟨i, rfl⟩ r x
    exact (l i).map_smul r x.1
  · exact fun {U p x} h0 => Subtype.ext (h.eq_zero _ trivial fun i => h0 _ ⟨i, rfl⟩)
  -- the maps with support in a compact set are constant coefficients too
  let T (q : ℤ) : AddSubgroup (N → A) :=
    { carrier := {x | (∀ t, q ≠ 0 → x t = 0) ∧ ∀ i, (fun t => l i (x t)) ∈ FamilyClass.smooth d K}
      add_mem' := fun hx hy => ⟨fun t hq => by rw [Pi.add_apply, hx.1 t hq, hy.1 t hq, add_zero],
        fun i => ((FamilyClass.smooth d K).comap ((l i).compLeft N)).add_mem (hx.2 i) (hy.2 i)⟩
      zero_mem' := ⟨fun _ _ => rfl, fun i =>
        ((FamilyClass.smooth d K).comap ((l i).compLeft N)).zero_mem⟩
      neg_mem' := fun hx => ⟨fun t hq => by rw [Pi.neg_apply, hx.1 t hq, neg_zero], fun i =>
        ((FamilyClass.smooth d K).comap ((l i).compLeft N)).neg_mem (hx.2 i)⟩ }
  let T' (q : ℤ) : AddSubgroup (N → A) :=
    { carrier := {x | x ∈ T q ∧ ∀ _ : Unit, 0 < k → x = 0}
      add_mem' := fun hx hy =>
        ⟨add_mem hx.1 hy.1, fun a h => by rw [hx.2 a h, hy.2 a h, add_zero]⟩
      zero_mem' := ⟨zero_mem _, fun _ _ => rfl⟩
      neg_mem' := fun hx => ⟨neg_mem hx.1, fun a h => by rw [hx.2 a h, neg_zero]⟩ }
  have h1 := isQuasiIsoOn_families_of_elements (K := FamilyClass.smooth d K) (probe := forms φ)
    (T := fun _ q => {x | x () ∈ T q}) (zero_mem _) ?_ (plainFiltration_eq A ▸ hS)
    (isAlgebraOfElements_single A) (fun _ => toFinite _) (fun U q b => ?_)
    (fun U q x hx t => mem_S_iff.2 (hx.1 t))
    (satisfiesSeriesDescent_constant (S := fun q => ((ringData ℕ A).S ⊥ q).toAddSubgroup)
      ⟨0, fun q hq => (AddSubgroup.eq_bot_iff_forall _).2 fun a ha =>
        (mem_S_iff (A := A)).1 ha hq.ne'⟩)
    (satisfiesSeriesDescent_constant (S := T')
      ⟨0, fun q hq => (AddSubgroup.eq_bot_iff_forall _).2 fun a ha =>
        funext fun t => ha.1.1 t hq.ne'⟩) hV
  · rwa [← plainFiltration_eq] at h1
  · rintro U p _ ⟨i, rfl⟩
    exact map_zero (l i)
  · refine ⟨?_, fun h => ⟨fun t => mem_S_iff.1 (b t).2, fun i => h _ ⟨i, rfl⟩⟩⟩
    rintro h _ ⟨i, rfl⟩
    exact h.2 i

end FurtherNotions.PrefactorizationAlgebra.ConstantRing
