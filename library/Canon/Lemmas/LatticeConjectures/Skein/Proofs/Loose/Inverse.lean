/-
The inverse of a chart of space, and loose data moved by maps that are only injective near them.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Basic
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.RibbonGraph.Cutoff

/-!
# The inverse of a chart, and local moves of loose data

An orientation-preserving embedding of an open set of space has an open image and a smooth
inverse on it. Loose data stay loose under a map of space that is injective with positive
Jacobian at their points, and a map that is smooth near a compact set agrees near it with a map
that is smooth on the whole space.

## Main results

* `LatticeConjectures.Skein.IsSpaceChart.inverse`: the inverse of a chart is smooth.
* `LatticeConjectures.Skein.isLoose_moveOn`: the local move of loose data.
* `LatticeConjectures.Skein.exists_contDiff_eventuallyEq`: the extension of a smooth map.
-/

open CategoryTheory MonoidalCategory Set Function RibbonGraphB RibbonGraphB.Exists
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace LatticeConjectures.Skein

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {ψ : ℝ × ℝ × ℝ → M}
  {N : Set (ℝ × ℝ × ℝ)}

omit [CompleteSpace E] in
/-- The differential of a chart is bijective at the points of its domain. -/
theorem IsSpaceChart.bijective_mfderiv (hψ : IsSpaceChart o ψ N) {p : ℝ × ℝ × ℝ} (hp : p ∈ N) :
    Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ p) := by
  obtain ⟨A, hA, -⟩ := hψ.preservesAt p hp
  have e : ⇑(mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ p) = ⇑A := funext fun v => (hA v).symm
  rw [e]
  exact A.bijective

/-- **The inverse of a chart**: the image is open and the inverse is smooth on it. -/
theorem IsSpaceChart.inverse (hψ : IsSpaceChart o ψ N) :
    IsOpen (ψ '' N) ∧ ContMDiffOn I 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (invFunOn ψ N) (ψ '' N) := by
  have key : ∀ p ∈ N, ψ '' N ∈ 𝓝 (ψ p) ∧
      ContMDiffAt I 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (invFunOn ψ N) (ψ p) := by
    intro p hp
    have hl : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ ψ p :=
      Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint
        (Filter.eventually_of_mem (hψ.isOpen.mem_nhds hp) fun y hy =>
          hψ.contMDiffOn.contMDiffAt (hψ.isOpen.mem_nhds hy))
        (hψ.bijective_mfderiv hp)
    have hinv : hl.localInverse (ψ p) = p :=
      hl.localInverse_left_inv hl.localInverse_mem_target
    have hcont : ContMDiffAt I 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ hl.localInverse (ψ p) :=
      hl.localInverse_isLocalDiffeomorphAt.contMDiffAt
    have hr := hl.localInverse_eventuallyEq_right
    have hmem : ∀ᶠ y in 𝓝 (ψ p), hl.localInverse y ∈ N :=
      hcont.continuousAt.preimage_mem_nhds (hψ.isOpen.mem_nhds (by rw [hinv]; exact hp))
    refine ⟨?_, hcont.congr_of_eventuallyEq ?_⟩
    · filter_upwards [hr, hmem] with y hy hyN
      exact ⟨_, hyN, hy⟩
    · filter_upwards [hr, hmem] with y hy hyN
      have h : y ∈ ψ '' N := ⟨_, hyN, hy⟩
      exact hψ.injOn (invFunOn_mem h) hyN ((invFunOn_eq h).trans hy.symm)
  refine ⟨isOpen_iff_mem_nhds.2 ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (key p hp).1
  · rintro _ ⟨p, hp, rfl⟩
    exact (key p hp).2.contMDiffWithinAt

end

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **Moved loose data are loose**, for a smooth map of space that is injective with positive
Jacobian at their points. -/
theorem isLoose_moveOn {S : Shape C} (h : S.IsLoose) {Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hΘ : ContDiff ℝ ∞ Θ) (hinj : InjOn Θ (shapePoints S))
    (hdet : ∀ x ∈ shapePoints S, 0 < det3 (fderiv ℝ Θ x (1, 0, 0)) (fderiv ℝ Θ x (0, 1, 0))
      (fderiv ℝ Θ x (0, 0, 1))) :
    (S.move Θ).IsLoose where
  closed := h.closed
  strand_contDiff r := hΘ.comp (h.strand_contDiff r)
  framing_contDiff r := contDiff_fderiv_comp_apply hΘ (h.strand_contDiff r) (h.framing_contDiff r)
  plaque_contDiff c := hΘ.comp (h.plaque_contDiff c)
  framing_independent r s hs := by
    change LinearIndependent ℝ ![deriv (fun s => Θ (S.strand r s)) s,
      fderiv ℝ Θ (S.strand r s) (S.framing r s)]
    rw [deriv_comp_space (hΘ.differentiable (by simp) _)
      ((h.strand_contDiff r).differentiable (by simp) _)]
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    rw [← map_smul, ← map_smul, ← map_add] at hab
    exact LinearIndependent.pair_iff.1 (h.framing_independent r s hs) a b
      (injective_of_det3_pos _ (hdet _ (strand_mem_shapePoints (S := S) r hs))
        (hab.trans (map_zero _).symm))
  plaque_immersion c q hq := by
    change Function.Injective (fderiv ℝ (fun q => Θ (S.plaque c q)) q)
    intro v w hvw
    rw [fderiv_comp_space (hΘ.differentiable (by simp) _)
      ((h.plaque_contDiff c).differentiable (by simp) _),
      fderiv_comp_space (hΘ.differentiable (by simp) _)
      ((h.plaque_contDiff c).differentiable (by simp) _)] at hvw
    exact h.plaque_immersion c q hq
      (injective_of_det3_pos _ (hdet _ (plaque_mem_shapePoints (S := S) c hq)) hvw)
  annular_periodic r hr :=
    ⟨fun s => congrArg Θ ((h.annular_periodic r hr).1 s), fun s => by
      change fderiv ℝ Θ (S.strand r (s + 1)) (S.framing r (s + 1)) = _
      rw [(h.annular_periodic r hr).1 s, (h.annular_periodic r hr).2 s]⟩
  strand_injective r r' s hs s' hs' e :=
    h.strand_injective r r' s hs s' hs'
      (hinj (strand_mem_shapePoints (S := S) r hs) (strand_mem_shapePoints (S := S) r' hs') e)
  plaque_injective c c' q hq q' hq' e :=
    h.plaque_injective c c' q hq q' hq'
      (hinj (plaque_mem_shapePoints (S := S) c hq) (plaque_mem_shapePoints (S := S) c' hq') e)
  strand_plaque r c s hs q hq e :=
    h.strand_plaque r c s hs q hq
      (hinj (strand_mem_shapePoints (S := S) r hs) (plaque_mem_shapePoints (S := S) c hq) e)
  legs_attached c top := by
    obtain ⟨xs, h1, h2, h3⟩ := h.legs_attached c top
    refine ⟨xs, h1, h2, ?_⟩
    rw [List.forall₂_iff_zip] at h3 ⊢
    refine ⟨h3.1, fun {b x} hbx => ?_⟩
    have hx := h2 x (List.of_mem_zip hbx).2
    exact (h3.2 hbx).mapSpace (hΘ.differentiable (by simp))
      (hdet _ (plaque_mem_shapePoints (S := S) c (q := (x, level top))
        ⟨Ioo_subset_Icc_self hx, level_mem_Icc top⟩))
      ((h.strand_contDiff b.1).differentiable (by simp))
      ((h.plaque_contDiff c).differentiable (by simp))

/-- A map that is smooth on an open set agrees near a compact subset with a map that is smooth
everywhere. -/
theorem exists_contDiff_eventuallyEq {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {g : X → Y} {W K : Set X}
    (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W) (hg : ContDiffOn ℝ ∞ g W) :
    ∃ G : X → Y, ContDiff ℝ ∞ G ∧ ∀ᶠ x in 𝓝ˢ K, G x = g x := by
  obtain ⟨χ, hχ, -, hone, hzero⟩ := _root_.exists_contDiff_cutoff hK hW.isClosed_compl
    (disjoint_left.2 fun x hx hx' => hx' (hKW hx))
  refine ⟨fun x => χ x • g x, contDiff_iff_contDiffAt.2 fun x => ?_, ?_⟩
  · by_cases hx : x ∈ W
    · exact hχ.contDiffAt.smul (hg.contDiffAt (hW.mem_nhds hx))
    · refine (contDiffAt_const (c := (0 : Y))).congr_of_eventuallyEq ?_
      filter_upwards [hzero.filter_mono (nhds_le_nhdsSet (mem_compl hx))] with y hy
      rw [hy, zero_smul]
  · filter_upwards [hone] with x hx
    rw [hx, one_smul]

end LatticeConjectures.Skein
