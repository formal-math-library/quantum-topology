/-
The lasagna machine over a commutative ring: congr (the lasagna machine).
-/
import Canon.Lemmas.FloerLinks.LasagnaMachine.Evaluation.Congr
import Canon.Lemmas.KhovanovStudies.RingMachine.Machine.Evaluation.AgreeAt

/-!
# Over a commutative ring: congr

The statements of
`Canon.Lemmas.FloerLinks.LasagnaMachine.Evaluation.Congr`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `CappedSystem.AgreeAt.value_congr`: **Systems that agree have one value**, for classes at
  heights in both caps.
-/

open Set
open scoped ContDiff

noncomputable section

open Lasagna Lasagna.GlTwo Lasagna.GlTwo.CappedSystem Lasagna.GlTwo.CappedSystem.AgreeAt

namespace KhovanovStudies.RingMachine.CappedSystem.AgreeAt

variable {P P' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P']
  [NormedSpace ℝ P'] {ι : Type} [DecidableEq ι]

variable {X : CappedSystem P ι} {Y : CappedSystem P' ι} {p : P} {p' : P'} (h : X.AgreeAt Y p p')
  {τ : ℝ}
include h

variable [Fintype ι] [FiniteDimensional ℝ P] [FiniteDimensional ℝ P'] {k : Type} [CommRing k]
  {A : SpaceTheory k} (B : BallProduct A) {d : ι → ℤ} {r : ι → ℕ} {m : ℤ}

/-- **Systems that agree have one value**, for classes at heights in both caps. -/
theorem value_congr {a : ι → ℝ} (ha : ∀ i, (p, a i) ∈ (X.sect i).dom)
    (hb : ∀ i, (p', a i) ∈ (Y.sect i).dom) (hX : X.IsLevel ∅ (p, τ))
    (hY : Y.IsLevel ∅ (p', τ)) (hr : Function.Injective r) (e : ∑ i, d i = m)
    (v : ∀ i, A.space (X.sectLink (ha i)) (d i)) :
    CappedSystem.value Y B hb hY r e (fun i => CappedSystem.AgreeAt.sectMap h A (ha i) (hb i) (d i)
        (v i)) =
      CappedSystem.AgreeAt.linkMap h A hX hY m (CappedSystem.value X B ha hX r e v) := by
  obtain ⟨c, t, l, hcX, hcY, hl, hl'⟩ := h.exists_common_run hX
  rw [CappedSystem.value_eq Y B hb hY hr e hcY hl', CappedSystem.value_eq X B ha hX hr e hcX hl]
  simp only [runValue, MultilinearMap.coe_mk, map_smul]
  congr 1
  have hv : (fun i => CappedSystem.sectMove Y A (hb i) (hcY i) (d i)
      (CappedSystem.AgreeAt.sectMap h A (ha i) (hb i) (d i) (v i))) =
      fun i => CappedSystem.AgreeAt.sectMap h A (hcX i) (hcY i) (d i)
          (CappedSystem.sectMove X A (ha i) (hcX i) (d i) (v i)) :=
    funext fun i =>
      LinearMap.congr_fun (CappedSystem.AgreeAt.sectMove_sectMap h A (ha i) (hcX i) (hb i) (hcY i)
          (d i)) (v i)
  have h1 : (CappedSystem.AgreeAt.linkMap h) A hl.1.start hl'.1.start 0
      (B.one _ hl.link_fst_eq_zero) =
      B.one _ hl'.link_fst_eq_zero := by
    unfold linkMap SpaceTheory.relabel
    exact B.pathMap_one _ (fun _ x => hl'.2 t le_rfl x) _ _ _ _
  rw [hv, ← h1]
  exact LinearMap.congr_fun (CappedSystem.AgreeAt.fold_linkMap h B hcX hcY _ hl.1 hl'.1 _) _

end KhovanovStudies.RingMachine.CappedSystem.AgreeAt

end
