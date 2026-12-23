/-
Simple diagrams with parameters and the official smooth multicurves, and their isotopies.
-/
import Canon.Lemmas.Checks.SurfaceCurves.TrivialCurves
import Canon.Lemmas.Links2.Proofs.Surface.SimpleClosedCurve
import Canon.Other.Proofs.Lemmas.Manifold.Link.IsotopyExtension
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveMap
import Canon.Other.Proofs.Lemmas.Skein.DiagramIsotopy
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.InteriorDiagram
import Canon.Published2.SimpleDiagram.Empty

/-!
# Simple diagrams and smooth multicurves

The proofs have families of disjoint simple closed curves with their parameters, and move them
through such families; the curves may touch the boundary of the surface.  The official notions are
for subsets in the interior of the surface, and an isotopy moves the whole surface.

## Main definitions and results

* `isSmoothMulticurve_iff`: the smooth multicurves are the simple diagrams in the interior.
* `smoothIsotopic_iff`, `smoothIsotopic_range_iff`: for diagrams and for curves in the interior the
  two forms of isotopy agree.
* `multicurveEquiv F`: the isotopy classes of the two kinds are in bijection.
* `multicurveEquiv_empty`: the empty diagrams correspond.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.SimpleDiagram

section Extension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]

/-- **Isotopy extension.**  A smooth family of disjoint simple closed curves that starts and ends in
the interior is carried from its start to its end by an isotopy of the manifold, also when it
touches the boundary in between. -/
theorem exists_motion {n : ℕ} {Φ : Fin n → ℝ → Canon.SimpleClosedCurve I F}
    (hΦ : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ fun p : ℝ × ℝ => Φ i p.1 p.2)
    (hd : ∀ s, Pairwise fun i j => Disjoint (Φ i s).range (Φ j s).range)
    (h0 : ∀ i t, I.IsInteriorPoint (Φ i 0 t)) (h1 : ∀ i t, I.IsInteriorPoint (Φ i 1 t)) :
    ∃ T : Canon.LinkMotion I F, ∀ i t, T.toFun 1 (Φ i 0 t) = Φ i 1 t := by
  have hK : IsCompact (⋃ i, (fun p : ℝ × ℝ => Φ i p.1 p.2) '' Icc 0 1 ×ˢ Icc 0 1) :=
    isCompact_iUnion fun i => (isCompact_Icc.prod isCompact_Icc).image (hΦ i).continuous
  obtain ⟨g, hg, hgK⟩ := Canon.exists_inward_family (I := I) hK
  set σ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  let τ : ℝ → ℝ := fun s => σ s * (1 - σ s)
  let Ψ : Fin n → ℝ → Canon.SimpleClosedCurve I F := fun i s =>
    (Φ i (σ s)).map (hg.contMDiff_apply (τ s)) (hg.injective _) (hg.immersed _)
  have hΨ : ∀ i s t, Ψ i s t = g (τ s) (Φ i (σ s) t) := fun _ _ _ => rfl
  have hint : ∀ i s t, I.IsInteriorPoint (Ψ i s t) := by
    intro i s t
    rw [hΨ]
    rcases eq_or_ne (τ s) 0 with h | h
    · rw [h, hg.map_zero]
      rcases mul_eq_zero.1 h with h | h
      · rw [h]; exact h0 i t
      · rw [← sub_eq_zero.1 h]; exact h1 i t
    · refine hgK _ h _ (mem_iUnion.2 ⟨i, (σ s, Int.fract t), ⟨⟨Real.smoothTransition.nonneg s,
        Real.smoothTransition.le_one s⟩, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩)
      have := (Φ i (σ s)).periodic.sub_int_mul_eq ⌊t⌋ (x := t)
      rwa [mul_one] at this
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun p : ℝ × ℝ => Ψ i p.1 p.2 := fun i => by
    have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ fun p : ℝ × ℝ => (σ p.1, p.2) :=
      (hσ.comp contDiff_fst).contMDiff.prodMk contDiff_snd.contMDiff
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => τ p.1 :=
      ((hσ.comp contDiff_fst).mul (contDiff_const.sub (hσ.comp contDiff_fst)))
    exact hg.contMDiff.comp (h2.contMDiff.prodMk ((hΦ i).comp h1))
  have hdis : ∀ s, Pairwise fun i j => Disjoint (Ψ i s).range (Ψ j s).range := fun s i j hij => by
    simp only [Ψ, Canon.SimpleClosedCurve.range_map]
    exact (disjoint_image_iff (hg.injective _)).2 (hd _ hij)
  obtain ⟨T, hT, -⟩ := Canon.ProperLink.exists_motion_of_family (J := I) (a := 0)
    (Φ := fun i p => Ψ i p.1 p.2) (Ψ := Fin.elim0) hsm (fun i => i.elim0) (fun s =>
      { toIsProperImmersionFamily := ⟨fun i => (Ψ i s).contMDiff_toFun, fun i => (Ψ i s).periodic,
          fun i t => (Ψ i s).immersion t, fun i t => hint i s t, fun i => i.elim0, fun i => i.elim0,
          fun i => i.elim0, fun i => i.elim0⟩
        circle_injective := fun i j t t' h => by
          obtain rfl : i = j := by
            by_contra hij
            exact (hdis s hij).ne_of_mem ⟨t, rfl⟩ ⟨t', rfl⟩ h
          exact ⟨rfl, (Ψ i s).injective_mod _ _ h⟩
        arc_injective := fun i => i.elim0
        disjoint := fun i j => j.elim0 }) one_pos (fun i => i.elim0) 0 1
  refine ⟨T, fun i t => ?_⟩
  have := hT i t
  simpa [hΨ, τ, σ, hg.map_zero] using this

end Extension

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- Disjoint simple closed curves in the interior of a surface are carried onto another set in the
interior by an isotopy of the surface exactly when a smooth family of disjoint simple closed curves
leads from them to curves that make up this set. -/
theorem smoothIsotopic_iff_exists_family {n : ℕ} {γ : Fin n → Canon.SimpleClosedCurve (𝓡∂ 2) F}
    (hγ : Pairwise fun i j => Disjoint (γ i).range (γ j).range)
    (hint : ∀ i, (γ i).range ⊆ (𝓡∂ 2).interior F) {D : Set F} (hD : D ⊆ (𝓡∂ 2).interior F) :
    Surface.SmoothIsotopic (⋃ i, (γ i).range) D ↔
      ∃ Φ : Fin n → ℝ → Canon.SimpleClosedCurve (𝓡∂ 2) F,
        (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ fun p : ℝ × ℝ => Φ i p.1 p.2) ∧
        (∀ s, Pairwise fun i j => Disjoint (Φ i s).range (Φ j s).range) ∧
        (∀ i, (Φ i 0).toFun = (γ i).toFun) ∧ ⋃ i, (Φ i 1).range = D := by
  constructor
  · rintro ⟨Θ, hfst, hzero, rfl⟩
    let θ : ℝ → F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F := fun s =>
      { toFun := fun x => (Θ (s, x)).2
        invFun := fun x => (Θ.symm (s, x)).2
        left_inv := fun x => by
          have : (s, (Θ (s, x)).2) = Θ (s, x) := Prod.ext (hfst (s, x)).symm rfl
          simp only [this, Θ.symm_apply_apply]
        right_inv := fun x => by
          have h : (Θ.symm (s, x)).1 = s := by
            rw [← hfst, Θ.apply_symm_apply]
          have : (s, (Θ.symm (s, x)).2) = Θ.symm (s, x) := Prod.ext h.symm rfl
          simp only [this, Θ.apply_symm_apply]
        contMDiff_toFun :=
          contMDiff_snd.comp (Θ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
        contMDiff_invFun :=
          contMDiff_snd.comp (Θ.symm.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)) }
    refine ⟨fun i s => (γ i).mapDiffeomorph (θ s), fun i => ?_, fun s i j hij => ?_,
      fun i => ?_, ?_⟩
    · exact contMDiff_snd.comp (Θ.contMDiff.comp (contMDiff_fst.prodMk
        ((γ i).contMDiff_toFun.comp contMDiff_snd)))
    · simp only [Canon.SimpleClosedCurve.range_mapDiffeomorph]
      exact (disjoint_image_iff (θ s).injective).2 (hγ hij)
    · exact funext fun t => congrArg Prod.snd (hzero _)
    · simp only [Canon.SimpleClosedCurve.range_mapDiffeomorph]
      exact (image_iUnion ..).symm
  · rintro ⟨Φ, hΦ, hd, h0, rfl⟩
    obtain ⟨T, hT⟩ := exists_motion hΦ hd (fun i t => by
      rw [h0]; exact hint i ⟨t, rfl⟩) fun i t => hD (mem_iUnion.2 ⟨i, t, rfl⟩)
    refine ⟨⟨⟨fun p => (p.1, T.toFun p.1 p.2), fun p => (p.1, T.invFun p.1 p.2),
      fun p => Prod.ext rfl (T.left_inv _ _), fun p => Prod.ext rfl (T.right_inv _ _)⟩,
      contMDiff_fst.prodMk T.contMDiff_toFun, contMDiff_fst.prodMk T.contMDiff_invFun⟩,
      fun _ => rfl, fun x => Prod.ext rfl (T.zero x), ?_⟩
    show T.toFun 1 '' _ = _
    rw [image_iUnion]
    refine iUnion_congr fun i => ?_
    rw [Canon.SimpleClosedCurve.range, ← h0, ← range_comp]
    exact congrArg range (funext (hT i))

/-- **Isotopy of simple diagrams.**  For diagrams in the interior of a surface the isotopies of the
proofs, through diagrams, are the official ones, of the surface. -/
theorem smoothIsotopic_iff {D D' : Canon.SimpleDiagram (𝓡∂ 2) F}
    (hD : D.support ⊆ (𝓡∂ 2).interior F) (hD' : D'.support ⊆ (𝓡∂ 2).interior F) :
    D.IsIsotopic D' ↔ Surface.SmoothIsotopic D.support D'.support :=
  (smoothIsotopic_iff_exists_family D.disjoint (iUnion_subset_iff.1 hD) hD').symm

/-- **Isotopy of simple closed curves.**  For curves in the interior of a surface the isotopies of
the proofs, through curves, are the official ones, of the surface. -/
theorem smoothIsotopic_range_iff {γ δ : Canon.SimpleClosedCurve (𝓡∂ 2) F}
    (hγ : γ.range ⊆ (𝓡∂ 2).interior F) (hδ : δ.range ⊆ (𝓡∂ 2).interior F) :
    γ.IsIsotopic δ ↔ Surface.SmoothIsotopic γ.range δ.range := by
  have h := smoothIsotopic_iff_exists_family (γ := fun _ : Fin 1 => γ)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun _ => hγ) hδ
  rw [iUnion_const] at h
  rw [h]
  constructor
  · rintro ⟨Φ, hΦ, h0, h1⟩
    exact ⟨fun _ => Φ, fun _ => hΦ, fun _ i j hij => absurd (Subsingleton.elim i j) hij,
      fun _ => h0, (iUnion_const _).trans h1⟩
  · rintro ⟨Φ, hΦ, -, h0, h1⟩
    refine ⟨Φ 0, hΦ 0, h0 0, ?_⟩
    rw [← h1]
    exact (iSup_unique (f := fun i : Fin 1 => (Φ i 1).range)).symm

/-- **The smooth multicurves are the simple diagrams in the interior.**  A subset of a surface is an
official smooth multicurve exactly when it is the set of points of a simple diagram of the proofs
that runs in the interior. -/
theorem isSmoothMulticurve_iff {C : Set F} : Surface.IsSmoothMulticurve C ↔
    ∃ D : Canon.SimpleDiagram (𝓡∂ 2) F, D.support = C ∧ C ⊆ (𝓡∂ 2).interior F := by
  have key : ∀ {c : Set F}, Surface.IsSmoothSimpleClosedCurve c →
      (Surface.BoundsSmoothDisk c ↔ Surface.BoundsDisk c) := fun hc =>
    (Checks.boundsSmoothDisk_iff_isContractibleCurve hc).trans
      Checks.boundsDisk_iff_isContractibleCurve.symm
  constructor
  · rintro ⟨n, c, hc, hd, rfl⟩
    choose γ hγ hint using fun i => Surface.isSmoothSimpleClosedCurve_iff.1 (hc i).1
    refine ⟨⟨n, γ, fun i j hij => ?_, fun i h => (hc i).2 ((key (hc i).1).2 (hγ i ▸ h))⟩,
      iUnion_congr hγ, iUnion_subset hint⟩
    show Disjoint (γ i).range (γ j).range
    rw [hγ, hγ]
    exact hd hij
  · rintro ⟨D, rfl, hint⟩
    have hs : ∀ i, Surface.IsSmoothSimpleClosedCurve (D.component i).range := fun i =>
      Surface.isSmoothSimpleClosedCurve_iff.2
        ⟨_, rfl, (subset_iUnion (fun i => (D.component i).range) i).trans hint⟩
    exact ⟨D.numComponents, fun i => (D.component i).range,
      fun i => ⟨hs i, fun h => D.not_boundsDisc i ((key (hs i)).1 h)⟩, D.disjoint, rfl⟩

/-- The simple diagram of a smooth multicurve, with some parameters. -/
def diagram (C : {C : Set F // Surface.IsSmoothMulticurve C}) : Canon.SimpleDiagram (𝓡∂ 2) F :=
  (isSmoothMulticurve_iff.1 C.2).choose

/-- The diagram has the points of the multicurve. -/
theorem support_diagram (C : {C : Set F // Surface.IsSmoothMulticurve C}) :
    (diagram C).support = C :=
  (isSmoothMulticurve_iff.1 C.2).choose_spec.1

/-- The diagram of a smooth multicurve runs in the interior. -/
theorem support_diagram_subset (C : {C : Set F // Surface.IsSmoothMulticurve C}) :
    (diagram C).support ⊆ (𝓡∂ 2).interior F :=
  (support_diagram C).trans_subset (isSmoothMulticurve_iff.1 C.2).choose_spec.2

/-- Diagrams of smooth multicurves are isotopic exactly when the multicurves are. -/
theorem diagram_isIsotopic_iff {C C' : {C : Set F // Surface.IsSmoothMulticurve C}} :
    (diagram C).IsIsotopic (diagram C') ↔ Surface.SmoothIsotopic (C : Set F) C' := by
  rw [smoothIsotopic_iff (support_diagram_subset C) (support_diagram_subset C'), support_diagram,
    support_diagram]

variable (F) in
/-- **The isotopy classes of simple diagrams are the official classes of smooth multicurves.**  A
class of smooth multicurves goes to the class of the diagrams with the same points; every class of
diagrams, which may touch the boundary, contains one in the interior. -/
def multicurveEquiv : Surface.SmoothMulticurveClass F ≃ Canon.Multicurve (𝓡∂ 2) F :=
  Equiv.ofBijective (Quot.map diagram fun _ _ => diagram_isIsotopic_iff.2) <| by
    constructor
    · rintro ⟨C⟩ ⟨C'⟩ h
      exact Quot.sound (diagram_isIsotopic_iff.1
        (Canon.SimpleDiagram.isIsotopic_equivalence.quot_mk_eq_iff _ _ |>.1 h))
    · intro q
      obtain ⟨D, rfl, hD⟩ := Canon.Multicurve.exists_interior (by simp) q
      have hD' : D.support ⊆ (𝓡∂ 2).interior F := iUnion_subset fun i => range_subset_iff.2 (hD i)
      refine ⟨Quot.mk _ ⟨D.support, isSmoothMulticurve_iff.2 ⟨D, rfl, hD'⟩⟩, Quot.sound ?_⟩
      rw [smoothIsotopic_iff (support_diagram_subset _) hD', support_diagram]
      exact Surface.SmoothIsotopic.refl _

/-- The class of the points of a diagram in the interior goes to the class of the diagram. -/
theorem multicurveEquiv_mk (D : Canon.SimpleDiagram (𝓡∂ 2) F)
    (hD : D.support ⊆ (𝓡∂ 2).interior F) :
    multicurveEquiv F (.mk D.support (isSmoothMulticurve_iff.2 ⟨D, rfl, hD⟩)) = .mk D := by
  refine Quot.sound ?_
  rw [smoothIsotopic_iff (support_diagram_subset _) hD, support_diagram]
  exact Surface.SmoothIsotopic.refl _

variable (F) in
/-- **The empty simple diagrams correspond.** -/
theorem multicurveEquiv_empty :
    multicurveEquiv F (Published2.SimpleDiagram.empty F) = .mk (.empty (𝓡∂ 2) F) := by
  have h : (Canon.SimpleDiagram.empty (𝓡∂ 2) F).support = ∅ :=
    iUnion_eq_empty.2 fun i => Fin.elim0 i
  rw [← multicurveEquiv_mk _ (h ▸ empty_subset _)]
  congr 1
  simp only [h]
  rfl

end Published2.Links.SimpleDiagram
