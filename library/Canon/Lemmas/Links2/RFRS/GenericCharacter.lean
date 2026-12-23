import Canon.Published2.RFRS.Rich
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.MetricSpace.Polish

/-!
# Generic real characters

The real characters of a countable group form a complete metric space. So the characters that do
not vanish at any element of a given set are dense, if for each of these elements there is a
character that does not vanish there.
-/

namespace Published2.RFRS

open Set Topology

attribute [local instance] characterTopology

variable {H : Type*} [Group H]

/-- The values of a character depend continuously on it. -/
theorem continuous_character_apply (h : H) : Continuous fun φ : H →* Multiplicative ℝ => φ h :=
  (continuous_apply h).comp continuous_induced_dom

/-- The real characters of a countable group form a Baire space. -/
theorem baireSpace_character [Countable H] : BaireSpace (H →* Multiplicative ℝ) := by
  have : PolishSpace (Multiplicative ℝ) := inferInstanceAs (PolishSpace ℝ)
  have hc : IsClosedEmbedding fun φ : H →* Multiplicative ℝ => ⇑φ := by
    refine ⟨⟨⟨rfl⟩, DFunLike.coe_injective⟩, ?_⟩
    have h : range (fun φ : H →* Multiplicative ℝ => ⇑φ) =
        ⋂ a, ⋂ b, {f : H → Multiplicative ℝ | f (a * b) = f a * f b} := by
      ext f
      simp only [mem_range, mem_iInter, mem_ofPred_eq]
      exact ⟨fun ⟨φ, hφ⟩ a b => hφ ▸ map_mul φ a b, fun h => ⟨MonoidHom.mk' f h, rfl⟩⟩
    rw [h]
    exact isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_eq (continuous_apply _) ((continuous_apply a).mul (continuous_apply b))
  have := hc.polishSpace
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable (H →* Multiplicative ℝ)
  infer_instance

/-- The characters that do not vanish at an element are dense if there is one. -/
theorem dense_character_ne_one {ψ : H →* Multiplicative ℝ} {h : H} (hψ : ψ h ≠ 1) :
    Dense {φ : H →* Multiplicative ℝ | φ h ≠ 1} := by
  intro φ
  let f (t : ℝ) : H →* Multiplicative ℝ :=
    φ * (AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft t)).comp ψ
  have hf : Continuous f := continuous_induced_rng.2 <| continuous_pi fun k =>
    continuous_const.mul (continuous_ofAdd.comp (continuous_id.mul continuous_const))
  have h0 : f 0 = φ := MonoidHom.ext fun k => Multiplicative.toAdd.injective <| by
    change (φ k).toAdd + 0 * (ψ k).toAdd = _
    rw [zero_mul, add_zero]
  have h1 : (ψ h).toAdd ≠ 0 := hψ
  rw [← h0]
  refine map_mem_closure hf (dense_compl_singleton (-(φ h).toAdd / (ψ h).toAdd) 0)
    fun t ht h2 => ht ?_
  have h3 : (φ h).toAdd + t * (ψ h).toAdd = 0 := h2
  exact (eq_div_iff h1).2 (eq_neg_of_add_eq_zero_right h3)

/-- **Generic characters.** Let `S` be a set of elements of a countable group, each with a character
that does not vanish there. Then the characters that vanish at no element of `S` are dense. -/
theorem dense_character_forall_ne_one [Countable H] {S : Set H}
    (hS : ∀ h ∈ S, ∃ ψ : H →* Multiplicative ℝ, ψ h ≠ 1) :
    Dense {φ : H →* Multiplicative ℝ | ∀ h ∈ S, φ h ≠ 1} := by
  have := baireSpace_character (H := H)
  have h := dense_biInter_of_isOpen (f := fun h => {φ : H →* Multiplicative ℝ | φ h ≠ 1})
    (fun h _ => isOpen_ne.preimage (continuous_character_apply h)) S.to_countable
    fun h hh => dense_character_ne_one (hS h hh).choose_spec
  refine h.mono fun φ hφ k hk => mem_iInter₂.1 hφ k hk

end Published2.RFRS
