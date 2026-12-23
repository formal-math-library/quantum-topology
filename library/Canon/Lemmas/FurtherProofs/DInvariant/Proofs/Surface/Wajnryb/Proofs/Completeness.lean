import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.CoverData
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.GenusTwo
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.ModelTwistFamily
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Push.CurveStep
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Stabiliser.Pair.CutStabiliser
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Stabiliser.Pair.PairStabiliser
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Stabiliser.Separation.TorusPush
import Canon.Surface.Wajnryb.Proofs.Push.GenusThree
import Canon.Surface.Wajnryb.Proofs.Push.HolesBraid
import Canon.Surface.Wajnryb.Proofs.Push.TorusTwist

/-!
# Completeness of the twists of the configuration

In genus two the twists of a chain of five satisfy only the relations of genus two. In genus
`h + 1 ≥ 3` the group of the first curve maps injectively onto the stabiliser of that curve, by
completeness in genus `h` and the point pushes, and so the covering over the complex of cut
systems makes the twists of the configuration complete.

## Main results

* `FurtherProofs.DInvariant.Surface.Wajnryb.isComplete_outerTwist`
-/

open Function Set

open scoped Manifold ContDiff

open Canon.HandlebodyProfile Canon.StandardSurface FurtherProofs.DInvariant.Canon.StandardSurface

noncomputable section

namespace FurtherProofs.DInvariant.Surface.Wajnryb

open _root_.Surface _root_.Surface.Wajnryb

open FurtherProofs.DInvariant

variable {g : ℕ}

/-- In genus two the twists of the configuration are complete. -/
theorem isComplete_outerTwist_two : Wajnryb.IsComplete 2 (outerTwist 2) := by
  obtain ⟨D⟩ := exists_twistPairs (g := 2) le_rfl
  refine (isComplete_model_iff le_rfl D.isLeftDehnTwist).1
    ((closedOriented 2).isComplete_two (c := stdCurve 2) ?_ D.isLeftDehnTwist)
  have hsystem := isHumphriesSystem_stdCurve (g := 2) le_rfl
  have e : ∀ i : Fin 5, ![stdCurve 2 1, stdCurve 2 2, stdCurve 2 3, stdCurve 2 4, stdCurve 2 0] i =
      stdCurve 2 ((i + 1) % 5) := fun i => by fin_cases i <;> rfl
  have hm : ∀ i : Fin 5, ((i : ℕ) + 1) % 5 ∈ humphriesIndices 2 := fun i => by
    simp only [humphriesIndices, le_refl, if_true, Finset.mem_range]; omega
  refine ⟨fun i => ?_, fun i j hij => ?_, fun i j hij => ?_⟩ <;> simp only [e]
  · exact (hsystem.isNonseparatingCurve _ (hm i)).1
  · exact hsystem.crossOnce _ (hm i) _ (hm j) (by unfold humphriesMeets; omega)
  · exact hsystem.disjoint _ (hm i) _ (hm j) (by omega) (by unfold humphriesMeets; omega)

/-- The step of the induction on the genus. -/
theorem isComplete_outerTwist_succ {h : ℕ} (hh : 2 ≤ h) (hlow : Wajnryb.IsComplete h
    (outerTwist h)) :
    Wajnryb.IsComplete (h + 1) (outerTwist (h + 1)) := by
  obtain ⟨D⟩ := exists_twistPairs (g := h + 1) (by omega)
  refine (isComplete_model_iff (by omega) D.isLeftDehnTwist).1
    (isComplete_of_injective (by omega) (D.relations (by omega)) fun G _ x R hgen φ hφ => ?_)
  have := (closedOriented (h + 1)).isOfType.compactSpace
  have hT : ∀ i ≤ 2 * (h + 1), IsLeftDehnTwist (closedOriented (h + 1)).orientation
      (stdCurve (h + 1) i) (φ (x i)) := fun i hi => hφ i hi ▸ D.isLeftDehnTwist i hi
  have hφT : Subgroup.closure (range fun i : Fin (2 * (h + 1) + 1) => φ (x i)) = ⊤ :=
    closure_twists_stdCurve_eq_top (by omega) fun i => hT i (by omega)
  have hsur : Surjective φ := by
    rw [← MonoidHom.range_eq_top, MonoidHom.range_eq_map, ← hgen, MonoidHom.map_closure,
      ← range_comp]
    exact hφT
  have h1c : IsSimpleClosedCurve (stdCurve (h + 1) 1) :=
    isSimpleClosedCurve_stdCurve (by omega) (by omega)
  have hc := isCurveChain_stdCurve (g := h + 1) (by omega)
  obtain ⟨Mk, hloop⟩ := exists_twistMarking_isConj (g := h + 1) (by omega) φ hT h1c
  have hbase : ∀ u ∈ curveGroup (h + 1) x,
      φ u • CurveClass.mk (stdCurve (h + 1) 1) h1c = CurveClass.mk (stdCurve (h + 1) 1) h1c :=
    fun u hu => curveGroup_smul_eq (by omega) hc
      (fun i h1 h4 hi => disjoint_stdCurve_zero (by omega) h1 h4 hi) hT h1c (by
        have := Subgroup.mem_map_of_mem φ hu
        rwa [map_curveGroup] at this)
  have hD : (x 1 * x 2) ^ 6 ∈ pushGroup (h + 1) x ⊔ Subgroup.zpowers (x 1) :=
    R.torusTwist_mem (fun i hi hig => R.commute_holesWord (by omega) hig le_rfl)
      (R.braid_holesWord (by omega) le_rfl)
  obtain ⟨c₀, hc₀, hR⟩ := Mk.exists_commute_flipWord_pushRelator R hD
  have hsq : h + 1 = 3 → hyperWord (h + 1) x ^ 2 = 1 := fun e => by
    obtain rfl : h = 2 := by omega
    exact R.hyperWord_three_sq
  refine R.injective_of_stabiliser (Sg := closedOriented (h + 1)) (c := stdCurve (h + 1)) hgen
    (by omega) hc
    (fun i h1 h4 hi => disjoint_stdCurve_zero (by omega) h1 h4 hi) φ hT hsur h1c ?_ ?_ ?_
  · exact fun u hu h1 => Mk.eq_one_of_curveGroup R hD hsq hlow hc₀ hR hu h1
  · intro a ha
    have hm := mem_curveGroup_of_smul_eq (Sg := closedOriented (h + 1)) (c := stdCurve (h + 1))
      (T := fun i => φ (x i)) (isHumphriesSystem_stdCurve (by omega))
      (fun i hi => exists_isDehnTwist_stdCurve (by omega) (by
        simp only [humphriesIndices, if_pos (show 2 ≤ h + 1 by omega), Finset.mem_range] at hi
        omega))
      hT ((D.relations (by omega)).congr hφ) h1c ha
    exact Subgroup.mem_map.1 ((map_curveGroup (g := h + 1) (x := x) φ).ge hm)
  · intro u hu hfix
    exact Mk.swapWord_conj_mem_of_fixes (c := CurveClass.mk (stdCurve (h + 1) 1) h1c) hloop hbase R
      (fun u hu n hn => R.conj_mem_pushGroup_sup hD hu (Subgroup.mem_sup_left hn)) hD hc₀ hR hsq
      hlow (mk_mem_cutPairGroup hh) hu hfix

/-- **Completeness.** The twists of the configuration satisfy only the relations. -/
theorem isComplete_outerTwist (hg : 2 ≤ g) : Wajnryb.IsComplete g (outerTwist g) := by
  induction g, hg using Nat.le_induction with
  | base => exact isComplete_outerTwist_two
  | succ h hh ih => exact isComplete_outerTwist_succ hh ih

/-- Completeness passes along isomorphisms. -/
theorem IsComplete.of_mulEquiv {M N : Type*} [Group M] [Group N] {a : ℕ → M} (h : Wajnryb.IsComplete
    g a)
    (E : M ≃* N) {b : ℕ → N} (hb : ∀ i ≤ 2 * g, E (a i) = b i) : Wajnryb.IsComplete g b := by
  intro Q _ y hy u hu
  refine h y hy u (E.injective ?_)
  rw [map_one, ← hu]
  exact DFunLike.congr_fun (FreeGroup.ext_hom (E.toMonoidHom.comp _) _ fun i => by
    simp [hb i (by omega)]) u

end FurtherProofs.DInvariant.Surface.Wajnryb
