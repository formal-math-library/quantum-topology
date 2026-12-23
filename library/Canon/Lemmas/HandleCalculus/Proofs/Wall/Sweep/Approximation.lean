/-
Smooth approximation of families of loops, fixed at the ends.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Sweep.GeneralPosition
import Canon.Lemmas.StableMappingClass.Recon.Structures.CompactRetraction
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Smooth families of loops

A continuous family of closed curves with values in a compact set of a manifold without boundary
which is one smooth embedded curve outside an interval is moved within a larger interval to a
smooth family of embedded curves, when the manifold has dimension at least four: it is
approximated in a Euclidean space, retracted, and put in general position.  Curves lying in an
open set stay in it.

## Main results

* `HandleCalculus.Wall.exists_contMDiff_movedWithin`: smooth approximation rel the ends.
* `HandleCalculus.Wall.exists_isEmbeddedLoop_family_of_isCompact`: embedded families.
* `HandleCalculus.Wall.exists_isEmbeddedLoop_family_of_continuous`: the case of a closed manifold.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

attribute [local instance] finrank_real_complex_fact'

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] {F : ℝ × Circle → M} {a b a' b' : ℝ}

/-- A continuous family of closed curves in a compact set which is smooth outside an interval is
moved within a larger interval to a smooth family, within an open set holding its curves. -/
theorem exists_contMDiff_movedWithin (hF : Continuous F) {K : Set M} (hK : IsCompact K)
    (hFK : ∀ p, F p ∈ K) (ha : a' < a) (hb : b < b')
    (hsm : ContMDiffOn (𝓘(ℝ).prod (𝓡 1)) (𝓡 n) ∞ F ((Icc a b)ᶜ ×ˢ univ))
    {O : Set M} (hO : IsOpen O) (hFO : ∀ p, F p ∈ O) :
    ∃ G, ContMDiff (𝓘(ℝ).prod (𝓡 1)) (𝓡 n) ∞ G ∧ IsMovedWithin (Ioo a' b') F G ∧
      ∀ p, G p ∈ O := by
  obtain ⟨M', hKM, N, ι, U, r', hι, hU, hr', hmem, hinv'⟩ :=
    StableMappingClass.Recon.exists_smooth_retraction_near_compact (n := n) hK ⟨_, hFK (0, 1)⟩
  let F' : ℝ × Circle → M' := fun p => ⟨F p, hKM (hFK p)⟩
  have hF' : Continuous F' := hF.subtype_mk _
  have hsm' : ContMDiffOn (𝓘(ℝ).prod (𝓡 1)) (𝓡 n) ∞ F' ((Icc a b)ᶜ ×ˢ univ) := fun p hp =>
    (ContMDiffWithinAt.subtypeVal_comp_iff _ _ _ _).1 (hsm p hp)
  let r : EuclideanSpace ℝ (Fin N) → M := fun x => r' x
  have hr : ContMDiffOn (𝓡 N) (𝓡 n) ∞ r U := contMDiff_subtype_val.comp_contMDiffOn hr'
  have hinv : ∀ p, r (ι (F' p)) = F p := fun p => congrArg Subtype.val (hinv' (F' p))
  obtain ⟨δ, hδ, hδU⟩ := ((isCompact_Icc (a := a') (b := b')).prod
    (isCompact_univ (X := Circle))).image (hι.continuous.comp hF')
      |>.exists_thickening_subset_open (hr.continuousOn.isOpen_inter_preimage hU hO)
      (image_subset_iff.2 fun p _ => ⟨hmem _, by simpa [hinv] using hFO p⟩)
  have hW : IsOpen ((Icc a b)ᶜ ×ˢ (univ : Set Circle)) := isClosed_Icc.isOpen_compl.prod isOpen_univ
  have hS : IsClosed ((Ioo a' b')ᶜ ×ˢ (univ : Set Circle)) :=
    isOpen_Ioo.isClosed_compl.prod isClosed_univ
  have hSW : (Ioo a' b')ᶜ ×ˢ (univ : Set Circle) ⊆ (Icc a b)ᶜ ×ˢ univ := prod_mono
    (compl_subset_compl.2 (Icc_subset_Ioo ha hb)) Subset.rfl
  obtain ⟨g, hg, hgS, -⟩ := (hι.continuous.comp hF').exists_contMDiff_approx_and_eqOn
    (𝓘(ℝ).prod (𝓡 1)) (⊤ : ℕ∞) continuous_const (fun _ => hδ) hS
    (U := (Icc a b)ᶜ ×ˢ univ) (hW.mem_nhdsSet.2 hSW)
    (hι.comp_contMDiffOn hsm')
  have hseg : ∀ (s : unitInterval) (p : ℝ × Circle),
      (1 - (s : ℝ)) • ι (F' p) + (s : ℝ) • g p ∈ U ∩ r ⁻¹' O := fun s p => by
    by_cases hp : p.1 ∈ Icc a' b'
    · refine hδU (Metric.mem_thickening_iff.2 ⟨ι (F' p), ⟨p, ⟨hp, trivial⟩, rfl⟩, ?_⟩)
      rw [dist_eq_norm, show (1 - (s : ℝ)) • ι (F' p) + (s : ℝ) • g p - ι (F' p) =
        (s : ℝ) • (g p - ι (F' p)) by module, norm_smul, Real.norm_of_nonneg s.2.1, ← dist_eq_norm]
      exact lt_of_le_of_lt (mul_le_of_le_one_left dist_nonneg s.2.2) (hg p)
    · rw [hgS (show p ∈ (Ioo a' b')ᶜ ×ˢ univ from ⟨fun h => hp (Ioo_subset_Icc_self h), trivial⟩),
        comp_apply, ← add_smul, sub_add_cancel, one_smul]
      exact ⟨hmem _, by simpa [hinv] using hFO p⟩
  have hG : ContMDiff (𝓘(ℝ).prod (𝓡 1)) (𝓡 n) ∞ fun p => r (g p) :=
    hr.comp_contMDiff g.contMDiff fun p => by simpa using (hseg 1 p).1
  refine ⟨_, hG, ⟨hF, hG.continuous, ⟨{
    toFun := fun x => r ((1 - (x.1 : ℝ)) • ι (F' x.2) + (x.1 : ℝ) • g x.2)
    continuous_toFun := hr.continuousOn.comp_continuous
      (by have := hι.continuous; have := g.contMDiff.continuous; fun_prop) fun x => (hseg x.1 x.2).1
    map_zero_left := fun p => by simp [hinv]
    map_one_left := fun p => by simp
    prop' := fun s p hp => ?_ }⟩⟩, fun p => by simpa using (hseg 1 p).2⟩
  show r ((1 - (s : ℝ)) • ι (F' p) + (s : ℝ) • g p) = F p
  rw [hgS hp, comp_apply, ← add_smul, sub_add_cancel, one_smul, hinv]

/-- **Embedded families.**  A continuous family of closed curves with values in a compact set of
a manifold of dimension at least four which is smooth and embedded outside an interval is moved
within a larger interval to a smooth family of embedded curves, within an open set holding its
curves. -/
theorem exists_isEmbeddedLoop_family_of_isCompact (hn : 3 < n) (hF : Continuous F) {K : Set M}
    (hK : IsCompact K) (hFK : ∀ p, F p ∈ K)
    (ha : a' < a) (hb : b < b')
    (hsm : ContMDiffOn (𝓘(ℝ).prod (𝓡 1)) (𝓡 n) ∞ F ((Icc a b)ᶜ ×ˢ univ))
    (hout : ∀ t, t ∉ Ioo a b → IsEmbeddedLoop (𝓡 n) fun θ => F (t, θ))
    {O : Set M} (hO : IsOpen O) (hFO : ∀ p, F p ∈ O) :
    ∃ G, ContMDiff (𝓘(ℝ).prod (𝓡 1)) (𝓡 n) ∞ G ∧ IsMovedWithin (Ioo a' b') F G ∧
      (∀ p, G p ∈ O) ∧ ∀ t, IsEmbeddedLoop (𝓡 n) fun θ => G (t, θ) := by
  obtain ⟨G, hG, hFG, hGO⟩ := exists_contMDiff_movedWithin hF hK hFK
    (show (a' + a) / 2 < a by linarith) (show b < (b + b') / 2 by linarith) hsm hO hFO
  have hGout : ∀ t, t ∉ Ioo ((a' + a) / 2) ((b + b') / 2) →
      IsEmbeddedLoop (𝓡 n) fun θ => G (t, θ) := fun t ht => by
    rw [show (fun θ => G (t, θ)) = fun θ => F (t, θ) from funext fun θ => hFG.apply_eq ht]
    exact hout t fun h => ht ⟨by linarith [h.1], by linarith [h.2]⟩
  obtain ⟨G', hG', hGG', hin, hemb⟩ := exists_isEmbeddedLoop_family
    (by rwa [finrank_euclideanSpace_fin]) (show a' < (a' + a) / 2 by linarith)
    (show (b + b') / 2 < b' by linarith) hG hGout
    (isStable_mapsTo ((isCompact_Icc (a := a') (b := b')).prod (isCompact_univ (X := Circle))) hO)
    fun p _ => hGO p
  have hG'O : ∀ p, G' p ∈ O := fun p => by
    by_cases hp : p.1 ∈ Icc a' b'
    · exact hin ⟨hp, trivial⟩
    · exact hGG'.apply_eq (fun h => hp (Ioo_subset_Icc_self h)) ▸ hGO p
  obtain ⟨h₁, h₂, h₁₂⟩ := hFG
  obtain ⟨L⟩ := h₁₂
  refine ⟨G', hG', IsMovedWithin.trans ⟨h₁, h₂, ⟨{ L.toHomotopy with prop' := fun s p hp => ?_ }⟩⟩
    hGG', hG'O, hemb⟩
  exact L.prop' s p ⟨fun h => hp.1 ⟨by linarith [h.1], by linarith [h.2]⟩, trivial⟩

/-- Embedded families in a closed manifold. -/
theorem exists_isEmbeddedLoop_family_of_continuous [CompactSpace M] (hn : 3 < n)
    (hF : Continuous F) (ha : a' < a) (hb : b < b')
    (hsm : ContMDiffOn (𝓘(ℝ).prod (𝓡 1)) (𝓡 n) ∞ F ((Icc a b)ᶜ ×ˢ univ))
    (hout : ∀ t, t ∉ Ioo a b → IsEmbeddedLoop (𝓡 n) fun θ => F (t, θ))
    {O : Set M} (hO : IsOpen O) (hFO : ∀ p, F p ∈ O) :
    ∃ G, ContMDiff (𝓘(ℝ).prod (𝓡 1)) (𝓡 n) ∞ G ∧ IsMovedWithin (Ioo a' b') F G ∧
      (∀ p, G p ∈ O) ∧ ∀ t, IsEmbeddedLoop (𝓡 n) fun θ => G (t, θ) :=
  exists_isEmbeddedLoop_family_of_isCompact hn hF isCompact_univ (fun _ => mem_univ _) ha hb
    hsm hout hO hFO

end HandleCalculus.Wall
