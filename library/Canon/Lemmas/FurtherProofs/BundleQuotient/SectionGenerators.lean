/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Curve
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Sheaf.TwistGenerators

/-!
# Generators of the determinant of cohomology from bases of sections

A vector bundle on a family of curves without first cohomology has a resolution in degree zero for
each basis of its sections, so a generator of its determinant of cohomology. The sections are given
by their values over two affine opens covering the curve.

## Main definitions

* `AlgebraicGeometry.DetCohomology.IsSectionGenerator`: the generator for a basis of sections.

## Main results

* `AlgebraicGeometry.DetCohomology.exists_isSectionGenerator`: it exists.
* `AlgebraicGeometry.DetCohomology.IsSectionGenerator.eq_det_smul`: changes of bases.
* `AlgebraicGeometry.DetCohomology.IsSectionGenerator.app`: inverse images.
-/

noncomputable section

universe u

open CategoryTheory Matrix

namespace AlgebraicGeometry.DetCohomology

open _root_.DetCohomology

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S S' : Over (Spec (.of k))} {E : (Total f S).Modules} {U₀ U₁ : X.affineOpens} {a : ℕ}

/-- Sections in degree zero and nothing in degree one. -/
abbrev zeroFrame {V : S.left.Opens} (z : Fin a → Cochain₀ E V) : Frame E V :=
  ⟨a, 0, 0, z, Fin.elim0⟩

/-- The generator of the determinant of cohomology at the resolution in degree zero by the sections
`w` over two opens. -/
def IsSectionGenerator {V : S.left.affineOpens}
    (w : Fin a → Γ(E, box f S U₀.1 V.1) × Γ(E, box f S U₁.1 V.1))
    (s : Γ(detCohomology f S E, V.1)) : Prop :=
  ∃ (z : Fin a → Cochain₀ E V.1) (ρ : Resolution E V), ρ.toFrame = zeroFrame z ∧
    (∀ j, (z j U₀, z j U₁) = w j) ∧ lineGen ρ = s

/-- It is a generator. -/
theorem IsSectionGenerator.isGenerator {V : S.left.affineOpens}
    {w : Fin a → Γ(E, box f S U₀.1 V.1) × Γ(E, box f S U₁.1 V.1)}
    {s : Γ(detCohomology f S E, V.1)} (h : IsSectionGenerator w s) :
    Scheme.Modules.IsGenerator _ s := by
  obtain ⟨z, ρ, -, -, rfl⟩ := h
  exact isGenerator_lineGen ρ

/-- A change of bases in degree zero. -/
theorem isTransition_zeroFrame {V : S.left.Opens} {z z' : Fin a → Cochain₀ E V}
    {g : Matrix (Fin a) (Fin a) Γ(S.left, V)} (hg : IsUnit g.det)
    (h : ∀ j, combination₀ z (fun i => g i j) = z' j) :
    IsTransition (zeroFrame z') (zeroFrame z) g.det := by
  refine ⟨g, 0, Fin.elim0, ⟨Subsingleton.elim _ _, fun i => ?_, fun i => i.elim0⟩,
    Subsingleton.elim _ _, rfl, 0, 0, Subsingleton.elim _ _, hg, ?_⟩
  · refine (h i).trans ?_
    funext U
    simp [combination₀]
  · have h' : coneBlock g (0 : Matrix (Fin 0) (Fin a) Γ(S.left, V)) 0 0 rfl =
        (fromBlocks g 0 0 0).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := rfl
    rw [h', det_submatrix_equiv_self, det_fromBlocks_zero₂₁, det_fin_zero (A := 0)]
    simp

variable {V : S.left.affineOpens} {w : Fin a → Γ(E, box f S U₀.1 V.1) × Γ(E, box f S U₁.1 V.1)}
  {s : Γ(detCohomology f S E, V.1)}

/-- The cochains of a resolution in degree zero are sections. -/
theorem differential_eq_zero {z : Fin a → Cochain₀ E V.1} {ρ : Resolution E V}
    (h : ρ.toFrame = zeroFrame z) (j : Fin a) : differential (z j) = 0 := by
  have h' := ρ.isQuasiIso_self.comm
  rw [h] at h'
  refine (h' j).trans ?_
  funext U U'
  simp [combination₁]

/-- Combinations of sections are sections. -/
theorem differential_combination₀ {z : Fin a → Cochain₀ E V.1} (hz : ∀ i, differential (z i) = 0)
    (x : Fin a → Γ(S.left, V.1)) : differential (combination₀ z x) = 0 := by
  have h : combination₀ z x = ∑ i, x i • z i := funext fun U => by
    simp [combination₀, act_eq_smul]
  have hz' (i) : cechDiff E V.1 (z i) = 0 := Subtype.ext (hz i)
  rw [← coe_cechDiff, h, map_sum]
  simp [hz']

variable (hcov : U₀.1 ⊔ U₁.1 = ⊤) [IsSeparated f]

include hcov in
/-- Sections are determined by their values over two opens covering the curve. -/
theorem eq_of_differential_eq_zero [E.IsQuasicoherent] {c c' : Cochain₀ E V.1}
    (h : differential c = 0) (h' : differential c' = 0) (h₀ : c U₀ = c' U₀) (h₁ : c U₁ = c' U₁) :
    c = c' := by
  rw [← sub_eq_zero]
  refine (isQuis_toPair V.2 U₀ U₁ hcov).inj₀ _ ?_ ?_
  · rw [map_sub, sub_eq_zero]
    exact Subtype.ext (h.trans h'.symm)
  · rw [map_sub, sub_eq_zero]
    exact Prod.ext h₀ h₁

include hcov in
/-- **The generators for two bases** differ by the determinant of the change. -/
theorem IsSectionGenerator.eq_det_smul [E.IsQuasicoherent] (h : IsSectionGenerator w s)
    {w' : Fin a → Γ(E, box f S U₀.1 V.1) × Γ(E, box f S U₁.1 V.1)}
    {s' : Γ(detCohomology f S E, V.1)} (h' : IsSectionGenerator w' s')
    {g : Matrix (Fin a) (Fin a) Γ(S.left, V.1)} (hg : IsUnit g.det)
    (hw : ∀ j, ∑ i, g i j • w i = w' j) : s' = g.det • s := by
  obtain ⟨z, ρ, hρ, hz, rfl⟩ := h
  obtain ⟨z', ρ', hρ', hz', rfl⟩ := h'
  have hc (j) : combination₀ z (fun i => g i j) = z' j := by
    have hj := (hw j).trans (hz' j).symm
    simp only [← hz, Prod.smul_mk, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum] at hj
    exact eq_of_differential_eq_zero hcov (differential_combination₀ (differential_eq_zero hρ) _)
      (differential_eq_zero hρ' j) hj.1 hj.2
  have ht : IsTransition ρ'.toFrame ρ.toFrame g.det := by
    rw [hρ, hρ']
    exact isTransition_zeroFrame hg hc
  rw [lineGen_eq_smul ρ' ρ, eq_transition_of_isTransition ρ'.isQuasiIso_self ρ.isQuasiIso_self ht]

include hcov in
/-- There is at most one generator for given sections. -/
theorem IsSectionGenerator.unique [E.IsQuasicoherent] (h : IsSectionGenerator w s)
    {s' : Γ(detCohomology f S E, V.1)} (h' : IsSectionGenerator w s') : s = s' := by
  have := h'.eq_det_smul hcov h (g := 1) (by simp) fun j => by simp [Matrix.one_apply]
  rwa [det_one, one_smul] at this

include hcov in
/-- **A basis of the sections gives a generator**, if there is no first cohomology. -/
theorem exists_isSectionGenerator (hE : E.IsVectorBundle)
    (hsurj : Function.Surjective (pairDiff E V.1 U₀.1 U₁.1))
    (hw : ∀ j, pairDiff E V.1 U₀.1 U₁.1 (w j) = 0)
    (hw' : ∀ p, pairDiff E V.1 U₀.1 U₁.1 p = 0 →
      ∃! x : Fin a → Γ(S.left, V.1), ∑ i, x i • w i = p) :
    ∃ s, IsSectionGenerator w s := by
  have := hE.isQuasicoherent
  have : IsSeparated (Limits.terminal.from X) := by
    rw [Subsingleton.elim (Limits.terminal.from X) (f ≫ Limits.terminal.from _)]
    infer_instance
  have := projective_box_sections hE (U₀.2.inf U₁.2) V.2
  have hq := isQuis_toPair (E := E) V.2 U₀ U₁ hcov
  choose z hz hzw using fun j => hq.surj₀ (w j) (hw j)
  have hz' (j) : differential (z j) = 0 := congrArg Subtype.val (hz j)
  have hsum (x : Fin a → Γ(S.left, V.1)) :
      (combination₀ z x U₀, combination₀ z x U₁) = ∑ i, x i • w i := by
    simp only [← hzw]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
      rfl
    · rw [Prod.snd_sum]
      rfl
  have h : (zeroFrame z).IsQuasiIso := by
    refine ⟨fun j => j.elim0, fun i => ?_, fun x _ hx => ?_, fun c hc => ?_,
      fun y c _ => ⟨0, Subsingleton.elim _ _⟩, fun t ht => ?_⟩
    · refine (hz' i).trans ?_
      funext U U'
      simp [combination₁]
    · exact (hw' 0 (map_zero _)).unique ((hsum x).symm.trans (by rw [hx]; rfl)) (by simp)
    · obtain ⟨x, hx, -⟩ := hw' (c U₀, c U₁) (congrFun (congrFun hc U₀) U₁)
      have hx' := Prod.ext_iff.1 ((hsum x).trans hx)
      exact ⟨x, Subsingleton.elim _ _,
        eq_of_differential_eq_zero hcov (differential_combination₀ hz' x) hc hx'.1 hx'.2⟩
    · obtain ⟨p, hp⟩ := hsurj (t U₀ U₁)
      obtain ⟨c, hc⟩ := hq.inj₁ ⟨t, ht⟩ p hp.symm
      refine ⟨0, c, (congrArg Subtype.val hc).symm.trans ?_⟩
      funext U U'
      simp [combination₁, coe_cechDiff]
  exact ⟨_, z, ⟨zeroFrame z, fun W h' => h.restrict hcov V.2 W.2 h'⟩, rfl, hzw, rfl⟩

omit [IsSeparated f] in
/-- **The inverse image of the generator** is the generator for the inverse images of the
sections. -/
theorem IsSectionGenerator.app [IsAlgClosed k] [IsSmoothProjectiveCurve f]
    (h : IsSectionGenerator w s) (hE : E.IsVectorBundle) {φ : S' ⟶ S} {E' : (Total f S').Modules}
    {u : (Scheme.Modules.pullback (totalMap f φ)).obj E ⟶ E'}
    {β : (Scheme.Modules.pullback φ.left).obj (detCohomology f S E) ⟶ detCohomology f S' E'}
    (hβ : IsDetBaseChangeTo φ E u β) {V' : S'.left.affineOpens} (hV : V'.1 ≤ φ.left ⁻¹ᵁ V.1) :
    IsSectionGenerator (fun j => (u.app (box f S' U₀.1 V'.1) (pullbackSection φ hV (w j).1),
        u.app (box f S' U₁.1 V'.1) (pullbackSection φ hV (w j).2)))
      (β.app V'.1 (Scheme.Modules.pullbackSectionHom φ.left _ hV s)) := by
  obtain ⟨z, ρ, hρ, hz, rfl⟩ := h
  obtain rfl : (fun j => (z j U₀, z j U₁)) = w := funext hz
  obtain ⟨v, β₀, rfl, -, -⟩ := id hβ
  let b := (ρ.pullback φ (isQuasiIso_pullback_curve hE φ V ρ) V' hV).map v
  refine ⟨fun j => mapCochain₀ v.hom fun U => pullbackSection φ hV (z j U), b, ?_, fun j => rfl,
    (app_lineGen_of_isDetBaseChangeTo hβ hV (a := ρ) (b := b) rfl).symm⟩
  show (ρ.toFrame.pullback φ hV).map v.hom = _
  rw [hρ]
  exact Frame.ext rfl rfl (heq_of_eq (funext fun j : Fin 0 => j.elim0)) HEq.rfl
    (heq_of_eq (funext fun j : Fin 0 => j.elim0))

end AlgebraicGeometry.DetCohomology
