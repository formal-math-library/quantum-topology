/-
Families of tame functions.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Ends.Defs
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions

/-!
# Families of tame functions

A family of functions on a manifold with standard ends is tame if each member is, and near each
time one compact set serves: outside it all nearby members increase along the standard field.
Tame families may be reparametrised, and changed on a compact set.

## Main definitions

* `HandleCalculus.Ends.IsTameFamily`: a smooth family of tame functions;
* `HandleCalculus.Ends.AreMorseHomotopic`: two tame Morse functions joined by such a family of
  Morse functions.

## Main results

* `HandleCalculus.Ends.IsTameFamily.comp`: reparametrisation;
* `HandleCalculus.Ends.IsTameFamily.congr`: a change on a compact set.
-/

noncomputable section

open Set Filter Function Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus

namespace Ends

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] (E : Ends n M)

/-- A smooth family of tame functions which, near each time, increase along the standard field
outside one compact set. -/
structure IsTameFamily (F : ℝ → M → ℝ) : Prop where
  /-- The family is smooth. -/
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (uncurry F)
  /-- Every member is tame. -/
  isTame : ∀ t, E.IsTame (F t)
  /-- Nearby members increase along the standard field outside one compact set. -/
  eventually_pos : ∀ t, ∀ᶠ q in 𝓝 t ×ˢ cocompact M,
    0 < differential (𝓡 n) 𝓘(ℝ, ℝ) (F q.1) q.2 (E.field q.2)

/-- A tame family whose members at the times of the unit interval are Morse joins the two
functions. -/
def AreMorseHomotopic (f g : M → ℝ) : Prop :=
  ∃ H : ℝ → M → ℝ, E.IsTameFamily H ∧ (∀ t ∈ Icc (0 : ℝ) 1, IsMorseFunction (𝓡 n) (H t)) ∧
    H 0 = f ∧ H 1 = g

variable {E} {F G : ℝ → M → ℝ} {f g : M → ℝ}

namespace IsTameFamily

/-- The members of a tame family are smooth. -/
theorem contMDiff_apply (hF : E.IsTameFamily F) (t : ℝ) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (F t) :=
  hF.contMDiff.comp ((contMDiff_const (c := t)).prodMk contMDiff_id)

/-- A Morse member of a tame family is a tame Morse function. -/
theorem isMorse (hF : E.IsTameFamily F) {t : ℝ} (h : IsMorseFunction (𝓡 n) (F t)) :
    E.IsMorse (F t) :=
  ⟨h, hF.isTame t⟩

/-- A tame family reparametrised by a smooth function is tame. -/
theorem comp (hF : E.IsTameFamily F) {γ : ℝ → ℝ} (hγ : ContDiff ℝ ∞ γ) :
    E.IsTameFamily fun t => F (γ t) where
  contMDiff := hF.contMDiff.comp ((hγ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  isTame t := hF.isTame _
  eventually_pos t :=
    (((hγ.continuous.tendsto t).comp tendsto_fst).prodMk tendsto_snd).eventually
      (hF.eventually_pos (γ t))

/-- A smooth family which outside one compact set agrees with a tame family is tame. -/
theorem congr [T2Space M] (hF : E.IsTameFamily F)
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (uncurry G)) {K : Set M} (hK : IsCompact K)
    (heq : ∀ t, ∀ x ∉ K, G t x = F t x) : E.IsTameFamily G where
  contMDiff := hG
  isTame t := (hF.isTame t).congr (mem_of_superset hK.compl_mem_cocompact fun x hx => heq t x hx)
  eventually_pos t := by
    filter_upwards [hF.eventually_pos t,
      tendsto_snd.eventually hK.compl_mem_cocompact] with q hq hqK
    have he : G q.1 =ᶠ[𝓝 q.2] F q.1 :=
      eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hqK) fun y hy => heq q.1 y hy
    rw [differential, he.mfderiv_eq]
    exact hq

/-- The degenerate critical points of nearby members lie in one compact set. -/
theorem exists_isCompact_critical (hF : E.IsTameFamily F) (t : ℝ) :
    ∃ K, IsCompact K ∧ ∀ᶠ u in 𝓝 t, ∀ x ∉ K, ¬IsCriticalPoint (𝓡 n) (F u) x := by
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.1 (hF.eventually_pos t)
  obtain ⟨K, hK, hKV⟩ := mem_cocompact.1 hV
  refine ⟨K, hK, mem_of_superset hU fun u hu x hx hc => ?_⟩
  have h : 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) (F u) x (E.field x) :=
    hUV (mk_mem_prod hu (hKV (show x ∈ Kᶜ from hx)))
  simp only [differential, hc.2] at h
  exact lt_irrefl (0 : ℝ) h

end IsTameFamily

namespace AreMorseHomotopic

/-- Reversing a tame path of Morse functions. -/
theorem symm (h : E.AreMorseHomotopic f g) : E.AreMorseHomotopic g f := by
  obtain ⟨H, hH, hm, h0, h1⟩ := h
  exact ⟨fun t => H (1 - t), hH.comp (contDiff_const.sub contDiff_id),
    fun t ht => hm _ ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simpa using h1,
    by simpa using h0⟩

/-- The first end of a tame path of Morse functions is a tame Morse function. -/
theorem isMorse_left (h : E.AreMorseHomotopic f g) : E.IsMorse f := by
  obtain ⟨H, hH, hm, rfl, -⟩ := h
  exact hH.isMorse (hm 0 (left_mem_Icc.2 zero_le_one))

end AreMorseHomotopic

end Ends

end HandleCalculus

end
