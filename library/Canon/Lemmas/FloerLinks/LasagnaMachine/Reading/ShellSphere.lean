/-
The lasagna machine without quantum degrees: values of readings of diagrams
(Reading, ShellSphere).
-/
import Canon.Lemmas.FloerLinks.LasagnaMachine.BallProduct
import Canon.Lemmas.FloerLinks.LasagnaMachine.Evaluation.Single
import Canon.Lemmas.FloerLinks.LasagnaMachine.Reading.Value
import Canon.Lemmas.FloerLinks.LasagnaMachine.SpaceTheory
import Canon.Lemmas.Lasagna.GlTwo.Reading.ShellSphere

/-!
# Without quantum degrees: values of readings of diagrams

The products here are not asked to keep quantum degrees, so that the machine serves theories
whose cobordisms raise the degree by a multiple of the Euler characteristic, as those of
`gl_N` homology do by `(1 - N) χ`.  The declarations have the meanings of their namesakes in
`Canon.Lemmas.Lasagna.GlTwo.Reading.ShellSphere`,
whose other lemmas are used as they are.

## Main definitions and results

* `IsShellOver.exists_sphereValue_eq`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

open Lasagna Lasagna.GlTwo

namespace FloerLinks.LasagnaMachine

open CappedSystem (slabPath slabPath_zero slabPath_one slabPath_eq slabHeight contDiff_slabHeight)

namespace IsShellOver

open Lasagna.GlTwo.IsShellOver

variable {K T : SphereLink} {E : Lasagna.Diagram (fun _ : Unit => K) T} {r : ℝ} {L M : SpaceLink}
  {S : Knot.LinkCobordism L.2 M.2} (h : IsShellOver E r S)
include h

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {k : Type}
  [Field k] {A : SpaceTheory k}

/-- **The value of a shell in the sphere is the map of its cobordism**, up to a sign, and exactly
for a product. -/
theorem exists_sphereValue_eq (hK : IsSkyImage K L) (hT : IsSkyImage T M) (Bs : SphereTheory A)
    (Bp : BallProduct A) (hA : A.SignBlind) :
    ∃ s : k, (s = 1 ∨ s = -1) ∧ (IsProductOver S → s = 1) ∧
      ∀ (p : P) {d : Unit → ℤ} {m : ℤ} (e : ∑ i, d i = m)
        (v : ∀ i, Bs.space (mirrorRound K) (d i)),
        Reading.sphereValue (h.reading P) Bs Bp p e v =
          s • Bs.transport (Diffeomorph.refl (𝓡 3) S3 ∞)
            (Manifold.Orientation.preserves_diffeomorph_refl _) M.round (mirrorRound T)
            (h.isImage_refl_outer hT) m ((Bs.chart M m).symm (A.map S m
              (A.castDeg (by rw [← e, Fintype.sum_unique]) (Bs.chart L (d ())
                ((Bs.transport (Diffeomorph.refl (𝓡 3) S3 ∞)
                  (Manifold.Orientation.preserves_diffeomorph_refl _) L.round (mirrorRound K)
                  (h.isImage_refl_inner hK) (d ())).symm (v ())))))) := by
  have h₀ := h.isLevel_rest (0 : P) (t := -3 / 4) (by norm_num) (Or.inl (by norm_num))
  have h₁ := h.isLevel_rest (0 : P) (t := 1 / 2) (by norm_num) (Or.inr (by norm_num))
  obtain ⟨s, hs, hprod, hmap⟩ := h.exists_sign_pathMap hA hK hT (0 : P) (τ := 1 / 2)
    ⟨by norm_num, le_rfl⟩ (by norm_num) h₀ h₁
  refine ⟨s, hs, hprod, fun p {d m} e v => ?_⟩
  rw [Reading.sphereValue_eq (h.reading P) Bs Bp p 0]
  have ha : ∀ i, ((0 : P), (h.system P).height i 0 + (h.system P).cap i 0 / 2) ∈
      ((h.system P).sect i).dom := fun i => CappedSystem.SphereEnds.mid_mem (X := h.system P) i 0
  have hempty := fun (s : ℝ) (hs : s ≤ (h.system P).height () 0 + (h.system P).cap () 0 / 2) x =>
    h.notMem_family_univ (ha ()) hs x
  have hlev := (h.system P).isLevel_single ha (hempty _ le_rfl)
  have hlink := (h.system P).isLevelLink_single ha (hempty _ le_rfl)
  have hh : (h.system P).height () 0 + (h.system P).cap () 0 / 2 ≤ -3 / 4 := by
    have h8 : 8 * (h.reading P).toConed.capOf (0 : P) ≤ 1 / 8 :=
      ((h.reading P).toConed.capOf_le (0 : P)).1
    show -1 + (h.reading P).toConed.capOf (0 : P) / 2 ≤ -3 / 4
    linarith
  refine (congrArg ((h.reading P).ends.topClass Bs 0 m) (CappedSystem.value_single (h.system P) Bp
      ha hempty
    ((h.reading P).isLevel_empty 0 one_pos) (hh.trans (by norm_num))
    (injective_of_subsingleton orderRank) e fun i =>
      (h.reading P).ends.sectClass Bs (ha i) (d i) (v i))).trans ?_
  have hM := h.isLevelLink_outer hT (0 : P) (t := 1 / 2) (by norm_num)
  have hL := h.isLevelLink_inner hK (0 : P) (t := -3 / 4) ⟨le_rfl, by norm_num⟩
  have hdm : d () = m := by rw [← e, Fintype.sum_unique]
  subst hdm
  simp only [SpaceTheory.castDeg_rfl]
  rw [← LinearMap.congr_fun ((h.system P).pathMap_slab_join A hh (by norm_num) hlev h₀
    ((h.reading P).isLevel_empty 0 one_pos) hlink hL ((h.system P).isLevelLink_link _) (d ())) _,
    LinearMap.comp_apply]
  erw [h.pathMap_sectClass hK Bs (ha ()) hh hlev hlink h₀]
  rw [← LinearMap.congr_fun ((h.system P).pathMap_slab_join A (show (-3 / 4 : ℝ) ≤ 1 /
      2 by norm_num)
    (show (1 / 2 : ℝ) ≤ 1 by norm_num) h₀ h₁ ((h.reading P).isLevel_empty 0 one_pos) hL hM
    ((h.system P).isLevelLink_link _) (d ())) _, LinearMap.comp_apply, hmap, LinearMap.smul_apply,
    map_smul, map_smul]
  exact congrArg (s • ·) (h.topClass_pathMap hT Bs 0 h₁ (by norm_num) (d ()) _)

end IsShellOver

end FloerLinks.LasagnaMachine

end
