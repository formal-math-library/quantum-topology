/-
The lasagna machine without quantum degrees: values of capped systems
(Evaluation, Moves).
-/
import Canon.Lemmas.FloerLinks.LasagnaMachine.Evaluation.Slide
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.Moves

/-!
# Without quantum degrees: values of capped systems

The products here are not asked to keep quantum degrees, so that the machine serves theories
whose cobordisms raise the degree by a multiple of the Euler characteristic, as those of
`gl_N` homology do by `(1 - N) χ`.  The declarations have the meanings of their namesakes in
`Canon.Lemmas.Lasagna.GlTwo.Evaluation.Moves`,
whose other lemmas are used as they are.

## Main definitions and results

* `CappedSystem.ins_ins_cast`
* `CappedSystem.pathMap_ins_ends`
* `CappedSystem.slab_ins`
-/

open Set
open scoped ContDiff

noncomputable section

open Lasagna Lasagna.GlTwo Lasagna.GlTwo.CappedSystem

namespace FloerLinks.LasagnaMachine.CappedSystem

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type}
  [DecidableEq ι] (X : CappedSystem P ι) {J K : Finset ι} {i j : ι} {p : P} {a b c : ℝ}
  {k : Type} [Field k] (A : SpaceTheory k)

variable [FiniteDimensional ℝ P] {A} (B : BallProduct A)

/-- Insertions commute with paths in a cap, the ends named. -/
theorem pathMap_ins_ends {γ : ℝ → P × ℝ} {q₀ q₁ : P × ℝ} (e₀ : γ 0 = q₀) (e₁ : γ 1 = q₁)
    (hiJ : i ∈ J) (hγ : (X.family J).IsTransversal γ) (hi : ∀ t, γ t ∈ (X.sect i).dom)
    (h₀ : q₀ ∈ (X.sect i).dom) (h₁ : q₁ ∈ (X.sect i).dom) (ha : X.IsLevel J q₀)
    (hb : X.IsLevel J q₁) {m n o : ℤ} (e : m + n = o) (y : A.space (X.sectLink h₀) n) :
    A.pathMap (X.isTransversal_erase hiJ hγ hi)
        (e₀.symm ▸ X.isLevelLink_link (ha.erase hiJ h₀))
        (e₁.symm ▸ X.isLevelLink_link (hb.erase hiJ h₁)) o ∘ₗ CappedSystem.ins X B hiJ ha h₀ e y =
      CappedSystem.ins X B hiJ hb h₁ e (A.pathMap (X.isTransversal_sect hγ.1 hγ.2.1 hi)
        (e₀.symm ▸ X.isLevelLink_sectLink h₀) (e₁.symm ▸ X.isLevelLink_sectLink h₁) n y) ∘ₗ
      A.pathMap hγ (e₀.symm ▸ X.isLevelLink_link ha) (e₁.symm ▸ X.isLevelLink_link hb) m := by
  subst e₀ e₁
  exact CappedSystem.pathMap_ins X B hiJ hγ hi ha hb e y

/-- **Insertions commute with slabs.** -/
theorem slab_ins (hiJ : i ∈ J) (hab : a ≤ b) (ha : X.IsLevel J (p, a)) (hb : X.IsLevel J (p, b))
    (hai : (p, a) ∈ (X.sect i).dom) (hbi : (p, b) ∈ (X.sect i).dom) {m n o : ℤ} (e : m + n = o)
    (y : A.space (X.sectLink hai) n) :
    X.slab A hab (ha.erase hiJ hai) (hb.erase hiJ hbi) o ∘ₗ CappedSystem.ins X B hiJ ha hai e y =
      CappedSystem.ins X B hiJ hb hbi e (X.sectMove A hai hbi n y) ∘ₗ X.slab A hab ha hb m :=
  CappedSystem.pathMap_ins_ends X B (slabPath_zero p a b) (slabPath_one p a b) hiJ
    (X.isTransversal_slabPath hab ha hb) (X.slabPath_mem_sect_dom hai hbi) hai hbi ha hb e y

/-- **Two insertions at one level commute with the Koszul sign.** -/
theorem ins_ins_cast (hij : i ≠ j) (hiJ : i ∈ J) (hjJ : j ∈ J) {q : P × ℝ} (h : X.IsLevel J q)
    (hi : q ∈ (X.sect i).dom) (hj : q ∈ (X.sect j).dom) (hjiJ : j ∈ J.erase i)
    (hijJ : i ∈ J.erase j) {n d d' nd nd' m : ℤ} (e : n + d = nd) (e' : n + d' = nd')
    (e₁ : nd + d' = m) (e₂ : nd' + d = m) (y : A.space (X.sectLink hi) d)
    (z : A.space (X.sectLink hj) d') :
    X.linkCast A (Finset.erase_right_comm (a := i) (b := j) (s := J))
        ((h.erase hiJ hi).erase hjiJ hj) ((h.erase hjJ hj).erase hijJ hi) m ∘ₗ
      CappedSystem.ins X B hjiJ (h.erase hiJ hi) hj e₁ z ∘ₗ CappedSystem.ins X B hiJ h hi e y =
        ((-1 : k) ^ (d * d')) •
          (CappedSystem.ins X B hijJ (h.erase hjJ hj) hi e₂ y ∘ₗ CappedSystem.ins X B hjJ h hj e'
              z) := by
  have aux : ∀ {K : Finset ι} (he : (J.erase i).erase j = K) (hK : X.IsLevel K q)
      (hT : (X.family ((J.erase i).erase j)).IsLevelLink q (X.link hK)),
      A.relabel ((h.erase hiJ hi).erase hjiJ hj).isRegular
          (X.isLevelLink_link ((h.erase hiJ hi).erase hjiJ hj)) hT m =
        X.linkCast A he ((h.erase hiJ hi).erase hjiJ hj) hK m := by
    intro K he hK hT
    subst he
    exact A.pathMap_const hK.isRegular hT m
  have hT : (X.family ((J.erase i).erase j)).IsLevelLink q
      (X.link ((h.erase hjJ hj).erase hijJ hi)) := by
    rw [Finset.erase_right_comm (a := i) (b := j)]
    exact X.isLevelLink_link _
  rw [← aux _ _ hT]
  exact CappedSystem.ins_ins X B hij hiJ hjJ h hi hj hjiJ hijJ Finset.erase_right_comm e e' e₁ e₂ y
      z hT

end FloerLinks.LasagnaMachine.CappedSystem

end
