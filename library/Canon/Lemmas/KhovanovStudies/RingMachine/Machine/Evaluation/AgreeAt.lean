/-
The lasagna machine over a commutative ring: agree at (the lasagna machine).
-/
import Canon.Lemmas.FloerLinks.LasagnaMachine.Evaluation.AgreeAt
import Canon.Lemmas.KhovanovStudies.RingMachine.Machine.Evaluation.Steps
import Canon.Lemmas.KhovanovStudies.RingMachine.Machine.Evaluation.Value
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.Evaluation.AgreeAt

/-!
# Over a commutative ring: agree at

The statements of
`Canon.Lemmas.FloerLinks.LasagnaMachine.Evaluation.AgreeAt`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `CappedSystem.AgreeAt.ins_linkMap`: **Insertions commute with the comparisons**, whatever the
  balls are.
* `CappedSystem.AgreeAt.fold_linkMap`: **Composites along a common schedule commute with the
  comparisons.**
-/

open Set
open scoped ContDiff

noncomputable section

open Lasagna Lasagna.GlTwo Lasagna.GlTwo.CappedSystem

namespace KhovanovStudies.RingMachine.CappedSystem

variable {P P' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P']
  [NormedSpace ℝ P'] {ι : Type} [DecidableEq ι]

namespace AgreeAt

open Lasagna.GlTwo.CappedSystem.AgreeAt

variable {X : CappedSystem P ι} {Y : CappedSystem P' ι} {p : P} {p' : P'} (h : X.AgreeAt Y p p')
  {J : Finset ι} {i : ι} {t a b τ : ℝ}
include h

variable {k : Type} [CommRing k] (A : SpaceTheory k)

variable {A} (B : BallProduct A)

omit [DecidableEq ι] h in
/-- A product only sees the place of the ball through its value. -/
private theorem mul_place {L K : SpaceLink} {o o' : R3} {ρ : ℝ} (eo : o = o')
    (hs : IsBallSplit L K o ρ) {u w c : ℤ} (e : u + w = c) (x : A.space L u) (y : A.space K w) :
    B.mul (eo ▸ hs : IsBallSplit L K o' ρ) e x y = B.mul hs e x y := by
  subst eo
  rfl

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ P']

/-- **Insertions commute with the comparisons**, whatever the balls are. -/
theorem ins_linkMap (hiJ : i ∈ J) (hX : X.IsLevel J (p, t)) (hY : Y.IsLevel J (p', t))
    (hXi : (p, t) ∈ (X.sect i).dom) (hYi : (p', t) ∈ (Y.sect i).dom) {u w c : ℤ} (e : u + w = c)
    (y : A.space (X.sectLink hXi) w) :
    CappedSystem.ins Y B hiJ hY hYi e (CappedSystem.AgreeAt.sectMap h A hXi hYi w y) ∘ₗ
        CappedSystem.AgreeAt.linkMap h A hX hY u =
      CappedSystem.AgreeAt.linkMap h A (hX.erase hiJ hXi) (hY.erase hiJ hYi) c ∘ₗ
          CappedSystem.ins X B hiJ hX hXi e y := by
  ext x
  have hag := h.family (J.erase i) (fun _ => t) contDiff_const (fun _ => (hX.erase hiJ hXi).mem)
    fun _ => (hY.erase hiJ hYi).mem
  have hI := X.isLevelLink_insert hiJ hX hXi
  have hI' := h.isLevelLink (hX.erase hiJ hXi) (hY.erase hiJ hYi) hI
  have hM' := h.isLevelLink (hX.erase hiJ hXi) (hY.erase hiJ hYi)
    (X.isLevelLink_link (hX.erase hiJ hXi))
  have hr := (hY.erase hiJ hYi).isRegular
  have hs : IsBallSplit (X.link hX) (X.sectLink hXi) (Y.centre i p') (X.radius i (p, t)) :=
    h.centre i ▸ X.isBallSplit hiJ hX hXi
  have key := CappedSystem.ins_relabel Y B hiJ hY hYi (h.isLevelLink hX hY (X.isLevelLink_link hX))
    (h.isLevelLink_sect hXi hYi (X.isLevelLink_sectLink hXi))
    (Y.isLevelLink_link (hY.erase hiJ hYi)) hs hI' e x y
  rw [show A.relabel hr (Y.isLevelLink_link _) (Y.isLevelLink_link _) c = LinearMap.id from
    A.pathMap_const hr _ c] at key
  refine key.trans ?_
  refine (B.levelMul_apply hs hr hI' _ e x y).trans ?_
  rw [show B.mul hs e x y = B.mul (X.isBallSplit hiJ hX hXi) e x y from
    mul_place B (h.centre i) (X.isBallSplit hiJ hX hXi) e x y]
  refine (LinearMap.congr_fun (A.relabel_relabel hr hI' hM' (Y.isLevelLink_link _) c) _).symm.trans
    (congrArg (CappedSystem.AgreeAt.linkMap h A (hX.erase hiJ hXi) (hY.erase hiJ hYi) c) ?_)
  exact LinearMap.congr_fun (LevelFamily.AgreeAlong.pathMap_eq A hag
      (hX.erase hiJ hXi).isRegular.isTransversal_const
    hr.isTransversal_const hI (X.isLevelLink_link _) hI' hM' c) _

variable {a : ι → ℝ} (ha : ∀ i, (p, a i) ∈ (X.sect i).dom)
  (hb : ∀ i, (p', a i) ∈ (Y.sect i).dom) {d : ι → ℤ} (v : ∀ i, A.space (X.sectLink (ha i)) (d i))

/-- **Composites along a common schedule commute with the comparisons.** -/
theorem fold_linkMap : ∀ {J : Finset ι} {t : ℝ} {l : List ι} {τ : ℝ}
    (hs : X.IsSchedule p a J t l τ) (hs' : Y.IsSchedule p' a J t l τ) {n m : ℤ}
    (e : n + (l.map d).sum = m),
    CappedSystem.fold Y B hb (fun i => CappedSystem.AgreeAt.sectMap h A (ha i) (hb i) (d i) (v i)) J
        t l τ hs' e ∘ₗ
        CappedSystem.AgreeAt.linkMap h A hs.start hs'.start n =
      CappedSystem.AgreeAt.linkMap h A hs.finish hs'.finish m ∘ₗ CappedSystem.fold X B ha v J t l τ
          hs e
  | J, t, [], τ, hs, hs', n, m, e => by
    obtain rfl : n = m := by simpa using e
    obtain rfl : J = ∅ := hs.1
    ext x
    exact LinearMap.congr_fun
      (CappedSystem.AgreeAt.slab_linkMap h A hs.2.1 hs.2.2.1 hs.2.2.2 hs'.2.2.1 hs'.2.2.2 n) x
  | J, t, i :: l, τ, hs, hs', n, m, e => by
    have e₂ : n + d i + (l.map d).sum = m := by simpa [add_assoc] using e
    rw [CappedSystem.fold_cons X B ha v hs e rfl e₂, CappedSystem.fold_cons Y B hb _ hs' e rfl e₂,
      LinearMap.comp_assoc, LinearMap.comp_assoc,
      CappedSystem.AgreeAt.slab_linkMap h A hs.2.1 hs.2.2.1 hs.2.2.2.1 hs'.2.2.1 hs'.2.2.2.1,
      ← LinearMap.comp_assoc (CappedSystem.slab X A _ _ _ n)
          (CappedSystem.AgreeAt.linkMap h A _ _ n),
      CappedSystem.AgreeAt.ins_linkMap h B hs.1 hs.2.2.2.1 hs'.2.2.2.1 (ha i) (hb i) rfl (v i)]
    simp only [← LinearMap.comp_assoc]
    rw [fold_linkMap hs.2.2.2.2.2 hs'.2.2.2.2.2 e₂]

end AgreeAt

end KhovanovStudies.RingMachine.CappedSystem

end
