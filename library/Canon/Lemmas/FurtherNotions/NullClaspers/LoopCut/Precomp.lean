/-
A diffeomorphism before a surgery realised inside the model space.
-/
import Canon.Lemmas.Clasper.ExchangeChanges
import Canon.Lemmas.Clasper.EdgeTree
import Canon.Lemmas.Manifold.Orientation.CollarTwist

/-!
# A diffeomorphism before a surgery

## Main results

* `FurtherNotions.NullClaspers.LoopCut.exists_precomp`
-/

open Set Function Clasper
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.NullClaspers.LoopCut

/-- A diffeomorphism of the model space which fixes all points off a compact set preserves
orientation. -/
theorem preserves_of_eq_self {θ : (ℝ × ℂ) ≃ₘ⟮𝓘(ℝ, ℝ × ℂ), 𝓘(ℝ, ℝ × ℂ)⟯ (ℝ × ℂ)}
    {C : Set (ℝ × ℂ)} (hC : IsCompact C) (h : ∀ p ∉ C, θ p = p) : stdOr.Preserves stdOr θ := by
  obtain ⟨p, hp⟩ : ∃ p, p ∉ C := (ne_univ_iff_exists_notMem C).1 hC.ne_univ
  exact fun q => Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
    (n := ∞) (by simp) isPreconnected_univ (fun x _ => θ.isLocalDiffeomorph x) (mem_univ p)
    ((stdOr.preservesAt_id p).congr_of_eventuallyEq (by
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hp] with x hx using (h x hx).symm))
    (mem_univ q)

/-- **A diffeomorphism before a surgery.**  If a diffeomorphism fixes thinner solid tori around the
cores, then the surgery is also realised by a map which, off the cores, is the diffeomorphism
followed by the given one. -/
theorem exists_precomp {ι : Type*} {κ ν : ι → ℝ × ℂ → ℝ × ℂ} {f : ℝ × ℂ → ℝ × ℂ}
    {S C : Set (ℝ × ℂ)} (h : IsSupportedExchange stdOr κ ν f S)
    {θ : (ℝ × ℂ) ≃ₘ⟮𝓘(ℝ, ℝ × ℂ), 𝓘(ℝ, ℝ × ℂ)⟯ (ℝ × ℂ)} (hC : IsCompact C)
    (hθ : ∀ p ∉ C, θ p = p) {c : ι → ℝ} (hc : ∀ x, c x ∈ Ioc (0 : ℝ) 1)
    (hκ : ∀ x t (w : ℂ), ‖w‖ < 1 → θ (κ x (t, c x * w)) = κ x (t, c x * w)) :
    ∃ (ν' : ι → ℝ × ℂ → ℝ × ℂ) (f' : ℝ × ℂ → ℝ × ℂ), IsSupportedExchange stdOr κ ν' f' (S ∪ C) ∧
      ∀ p ∉ GraphClasper.tubeCores κ, f' p = f (θ p) := by
  have hθ' : ∀ p ∉ C, θ.symm p = p := fun p hp => by
    conv_lhs => rw [← hθ p hp]
    exact θ.symm_apply_apply p
  have h1 := h.scale hc
  have h2 := (h1.map θ.symm.contMDiff θ.symm.injective (preserves_of_eq_self hC hθ')).congr_tube
    (κ' := fun x q => κ x (q.1, c x * q.2)) fun x t w hw => by
      simp only [comp_apply]
      conv_rhs => rw [← hκ x t w hw]
      exact (θ.symm_apply_apply _).symm
  have h3 := h2.postcomp (Θ := θ) (preserves_of_eq_self hC hθ) hC hθ
  obtain ⟨g, hg⟩ := h1.exchange.exists_diffeomorph h1.isClosed_cores
    (fun x t w h0 hw => h1.tube_notMem_cores x t w hw h0) h3.exchange
  have hcores : GraphClasper.tubeCores (fun x q => κ x (q.1, c x * q.2)) =
      GraphClasper.tubeCores κ :=
    iUnion_congr fun x => congrArg range (funext fun t => by simp)
  have hg' : ∀ p ∉ GraphClasper.tubeCores κ, g (f p) = f (θ p) := fun p hp => by
    rw [hg p (hcores ▸ hp), comp_apply]
    have e : extend θ.symm (θ.symm ∘ f) id p = θ.symm (f (θ p)) := by
      conv_lhs => rw [← θ.symm_apply_apply p]
      exact θ.symm.injective.extend_apply _ _ _
    rw [e, θ.apply_symm_apply]
  have hgS : ∀ p ∉ S ∪ C, g p = p := fun p hp => by
    rw [mem_union, not_or] at hp
    have h4 := hg' p fun hc => hp.1 (h.cores_subset hc)
    rwa [hθ p hp.2, h.apply_of_notMem p hp.1] at h4
  have hSC := h.isCompact.union hC
  refine ⟨fun x => g ∘ ν x, g ∘ f, ?_, hg'⟩
  have h5 := h.postcomp (preserves_of_eq_self hSC hgS) hSC hgS
  rwa [← union_assoc, union_self] at h5

end FurtherNotions.NullClaspers.LoopCut

end
