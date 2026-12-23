/-
The class of a multicurve forgets orders and orientations.
-/
import Canon.Lemmas.FurtherTheory.RogerYang.PlaneUnion

/-!
# Multicurves are unoriented and unnumbered

The loops and arcs of a multicurve in another order, some of them run backwards, have the same
class in the classical limit.

## Main definitions and results

* `FurtherTheory.RogerYang.runParam b t`: the parameter `t`, or `1 - t` for a curve run backwards.
* `FurtherTheory.RogerYang.ForgetsHeights.mk_eq_of_perm`: the class stays.
-/

open scoped Manifold ContDiff
open Set Skein Skein.KRel Skein.RogerYang

noncomputable section

namespace FurtherTheory.RogerYang

/-- A parameter of a curve run forwards or backwards. -/
def runParam (b : Bool) (t : ℝ) : ℝ :=
  cond b t (1 - t)

/-- Running backwards twice is running forwards. -/
theorem runParam_runParam (b : Bool) (t : ℝ) : runParam b (runParam b t) = t := by
  cases b <;> simp [runParam]

theorem contDiff_runParam (b : Bool) : ContDiff ℝ ∞ (runParam b) := by
  cases b
  · exact contDiff_const.sub contDiff_id
  · exact contDiff_id

theorem runParam_mem {n m : ℕ} (b : Bool) (κ : Fin n ⊕ Fin m) {t : ℝ}
    (ht : t ∈ coreDom (n := n) (m := m) κ) : runParam b t ∈ coreDom (n := n) (m := m) κ := by
  rcases κ with i | j
  · exact mem_univ _
  · have ht : t ∈ Icc (0 : ℝ) 1 := ht
    cases b
    · exact ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
    · exact ht

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar}

/-- **A multicurve has no numbering and no orientation**: curves in another order, some of them run
backwards, have the same class. -/
theorem ForgetsHeights.mk_eq_of_perm {o : Manifold.Orientation (𝓡 2) Sbar} {R : Type*} [CommRing R]
    {w : V → Rˣ} (hw : ForgetsHeights o R w) (γ γ' : Multicurve V) (σ : Fin γ'.n ≃ Fin γ.n)
    (τ : Fin γ'.m ≃ Fin γ.m) (b : Fin γ'.n ⊕ Fin γ'.m → Bool)
    (h : ∀ κ, ∀ t ∈ coreDom (n := γ'.n) (m := γ'.m) κ,
      γ'.curve κ t = γ.curve (Sum.map σ τ κ) (runParam (b κ) t)) :
    ClassicalLimit.mk o R w γ.link = ClassicalLimit.mk o R w γ'.link := by
  obtain ⟨H, r, hH⟩ := γ.isShadow.exists_isLift γ.finite
  have hinj : Function.Injective (Sum.map σ τ) := σ.injective.sumMap τ.injective
  have h' : IsLift γ'.curve (fun κ t => H (Sum.map σ τ κ) (runParam (b κ) t)) r := by
    refine ⟨hH.pos, fun i => (hH.contDiff (σ i)).comp (contDiff_runParam _), fun i t => ?_,
      fun j => (hH.contDiffOn (τ j)).comp (contDiff_runParam _).contDiffOn fun t ht =>
        runParam_mem (b (.inr j)) (.inr j : Fin γ'.n ⊕ Fin γ'.m) ht,
      fun κ κ' t ht t' ht' e hs => ?_⟩
    · cases hb : b (.inl i)
      · have h1 := hH.periodic (σ i) (1 - (t + 1))
        rw [show 1 - (t + 1) + 1 = 1 - t by ring] at h1
        simpa [runParam, hb] using h1.symm
      · simpa [runParam, hb] using hH.periodic (σ i) t
    · refine hH.separated _ _ _ ((coreDom_map κ).symm ▸ runParam_mem _ κ ht) _
        ((coreDom_map κ').symm ▸ runParam_mem _ κ' ht') (by rw [← h κ t ht, ← h κ' t' ht', e]) ?_
      rintro ⟨h1, h2⟩
      obtain rfl := hinj h1
      refine hs ⟨rfl, ?_⟩
      rcases h2 with h2 | ⟨h2, z, h3⟩
      · exact .inl (by rw [← runParam_runParam (b κ) t, h2, runParam_runParam])
      · refine .inr ⟨by simpa using h2, ?_⟩
        cases hb : b κ
        · exact ⟨-z, by simp only [runParam, hb, cond_false] at h3; push_cast; linarith⟩
        · exact ⟨z, by simpa only [runParam, hb, cond_true] using h3⟩
  rw [← hw.mk_link γ hH, ← hw.mk_link γ' h']
  refine congrArg _ (Subtype.ext (Set.ext fun p => ?_))
  rw [hH.mem_link γ.isShadow, h'.mem_link γ'.isShadow]
  constructor
  · rintro ⟨κ, t, ht, y, hy, rfl⟩
    obtain ⟨κ, rfl⟩ : ∃ κ', Sum.map σ τ κ' = κ := σ.surjective.sumMap τ.surjective κ
    rw [coreDom_map] at ht
    have ht' := runParam_mem (b κ) κ ht
    exact ⟨κ, _, ht', y, hy, by rw [h κ _ ht', runParam_runParam]⟩
  · rintro ⟨κ, t, ht, y, hy, rfl⟩
    exact ⟨_, _, (coreDom_map κ).symm ▸ runParam_mem (b κ) κ ht, y, hy, by rw [h κ t ht]⟩

end FurtherTheory.RogerYang
