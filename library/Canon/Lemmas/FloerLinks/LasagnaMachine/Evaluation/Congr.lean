/-
The lasagna machine without quantum degrees: values of capped systems
(Evaluation, Congr).
-/
import Canon.Lemmas.FloerLinks.LasagnaMachine.Evaluation.AgreeAt
import Canon.Lemmas.FloerLinks.LasagnaMachine.SpaceTheory
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.Congr

/-!
# Without quantum degrees: values of capped systems

The products here are not asked to keep quantum degrees, so that the machine serves theories
whose cobordisms raise the degree by a multiple of the Euler characteristic, as those of
`gl_N` homology do by `(1 - N) χ`.  The declarations have the meanings of their namesakes in
`Canon.Lemmas.Lasagna.GlTwo.Evaluation.Congr`,
whose other lemmas are used as they are.

## Main definitions and results

* `CappedSystem.AgreeAt.value_congr`
* `CappedSystem.AgreeAt.value_congr_sectMove`
-/

open Set
open scoped ContDiff

noncomputable section

open Lasagna Lasagna.GlTwo Lasagna.GlTwo.CappedSystem Lasagna.GlTwo.CappedSystem.AgreeAt

namespace FloerLinks.LasagnaMachine.CappedSystem.AgreeAt

variable {P P' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P']
  [NormedSpace ℝ P'] {ι : Type} [DecidableEq ι]

variable {X : CappedSystem P ι} {Y : CappedSystem P' ι} {p : P} {p' : P'} (h : X.AgreeAt Y p p')
  {τ : ℝ}
include h

variable [Fintype ι] [FiniteDimensional ℝ P] [FiniteDimensional ℝ P'] {k : Type} [Field k]
  {A : SpaceTheory k} (B : BallProduct A) {d : ι → ℤ} {r : ι → ℕ} {m : ℤ}

/-- **Systems that agree have one value**, for classes at heights in both caps. -/
theorem value_congr {a : ι → ℝ} (ha : ∀ i, (p, a i) ∈ (X.sect i).dom)
    (hb : ∀ i, (p', a i) ∈ (Y.sect i).dom) (hX : X.IsLevel ∅ (p, τ))
    (hY : Y.IsLevel ∅ (p', τ)) (hr : Function.Injective r) (e : ∑ i, d i = m)
    (v : ∀ i, A.space (X.sectLink (ha i)) (d i)) :
    CappedSystem.value Y B hb hY r e (fun i => h.sectMap A (ha i) (hb i) (d i) (v i)) =
      h.linkMap A hX hY m (CappedSystem.value X B ha hX r e v) := by
  obtain ⟨c, t, l, hcX, hcY, hl, hl'⟩ := h.exists_common_run hX
  rw [CappedSystem.value_eq Y B hb hY hr e hcY hl', CappedSystem.value_eq X B ha hX hr e hcX hl]
  simp only [runValue, MultilinearMap.coe_mk, map_smul]
  congr 1
  have hv : (fun i => Y.sectMove A (hb i) (hcY i) (d i) (h.sectMap A (ha i) (hb i) (d i) (v i))) =
      fun i => h.sectMap A (hcX i) (hcY i) (d i) (X.sectMove A (ha i) (hcX i) (d i) (v i)) :=
    funext fun i =>
      LinearMap.congr_fun (h.sectMove_sectMap A (ha i) (hcX i) (hb i) (hcY i) (d i)) (v i)
  have h1 : h.linkMap A hl.1.start hl'.1.start 0 (B.one _ hl.link_fst_eq_zero) =
      B.one _ hl'.link_fst_eq_zero := by
    unfold linkMap SpaceTheory.relabel
    exact B.pathMap_one _ (fun _ x => hl'.2 t le_rfl x) _ _ _ _
  rw [hv, ← h1]
  exact LinearMap.congr_fun (CappedSystem.AgreeAt.fold_linkMap h B hcX hcY _ hl.1 hl'.1 _) _

/-- **Systems that agree have one value**, for classes at any heights, moved to common ones. -/
theorem value_congr_sectMove {a b c : ι → ℝ} (ha : ∀ i, (p, a i) ∈ (X.sect i).dom)
    (hb : ∀ i, (p', b i) ∈ (Y.sect i).dom) (hcX : ∀ i, (p, c i) ∈ (X.sect i).dom)
    (hcY : ∀ i, (p', c i) ∈ (Y.sect i).dom) (hX : X.IsLevel ∅ (p, τ)) (hY : Y.IsLevel ∅ (p', τ))
    (hr : Function.Injective r) (e : ∑ i, d i = m)
    (v : ∀ i, A.space (X.sectLink (ha i)) (d i)) :
    CappedSystem.value Y B hb hY r e (fun i => Y.sectMove A (hcY i) (hb i) (d i)
        (h.sectMap A (hcX i) (hcY i) (d i) (X.sectMove A (ha i) (hcX i) (d i) (v i)))) =
      h.linkMap A hX hY m (CappedSystem.value X B ha hX r e v) := by
  rw [CappedSystem.value_sectMove Y B hcY hY hr e hb, CappedSystem.AgreeAt.value_congr h B hcX hcY
      hX hY hr e,
    CappedSystem.value_sectMove X B ha hX hr e hcX]

end FloerLinks.LasagnaMachine.CappedSystem.AgreeAt

end
