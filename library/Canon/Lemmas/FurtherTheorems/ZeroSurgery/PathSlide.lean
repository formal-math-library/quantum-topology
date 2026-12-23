/-
Paths that slide into a subset, and subsets that are onto.
-/
import Canon.Lemmas.FloerApplications.FibredDetection.Slide

/-!
# Paths that slide into a subset

A path that slides in a set into a subset in which its ends stay is homotopic to a path in the
subset.  A subset that is onto in a large set is onto in every set between them that is an
equivalence, and in every part closed under paths.  It is enough to move the paths between some of
its points.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_homotopicIn_of_slide`
* `FurtherTheorems.ZeroSurgery.isGroupoidOnto_of_isGroupoidEquiv`
* `FurtherTheorems.ZeroSurgery.isGroupoidOnto_inter_saturated`
* `FurtherTheorems.ZeroSurgery.isGroupoidOnto_of_ends`
-/

open Set Topology unitInterval VanKampen FarFloer.FibredDetection

namespace FurtherTheorems.ZeroSurgery

/-- **A path that slides into a subset.**  When the ends stay in the subset the path is homotopic to
one in it. -/
theorem exists_homotopicIn_of_slide {X : Type*} [TopologicalSpace X] {W M : Set X} (hWM : W ⊆ M)
    {a b : X} (p : Path a b) {F : ℝ × X → X} (hF : ContinuousOn F (Icc 0 1 ×ˢ range p))
    (h0 : ∀ t, F (0, p t) = p t) (hM : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, F (u, p t) ∈ M)
    (h1 : ∀ t, F (1, p t) ∈ W) (ha : ∀ u ∈ Icc (0 : ℝ) 1, F (u, a) ∈ W)
    (hb : ∀ u ∈ Icc (0 : ℝ) 1, F (u, b) ∈ W) :
    ∃ q : Path a b, (∀ t, q t ∈ W) ∧ p.HomotopicIn M q := by
  have hF' : ∀ {Y : Type} [TopologicalSpace Y] {f : Y → ℝ} {g : Y → I}, Continuous f →
      Continuous g → (∀ y, f y ∈ Icc (0 : ℝ) 1) → Continuous fun y => F (f y, p (g y)) :=
    fun hf hg h => hF.comp_continuous (hf.prodMk (p.continuous.comp hg))
      fun y => ⟨h y, mem_range_self _⟩
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  let α : Path a (F (1, p 0)) :=
    { toFun := fun u => F (u, p 0)
      continuous_toFun := hF' continuous_subtype_val continuous_const fun u => u.2
      source' := (h0 0).trans p.source
      target' := rfl }
  let β : Path b (F (1, p 1)) :=
    { toFun := fun u => F (u, p 1)
      continuous_toFun := hF' continuous_subtype_val continuous_const fun u => u.2
      source' := (h0 1).trans p.target
      target' := rfl }
  let r : Path (F (1, p 0)) (F (1, p 1)) :=
    { toFun := fun t => F (1, p t)
      continuous_toFun := hF' continuous_const continuous_id fun _ => h1I
      source' := rfl
      target' := rfl }
  have hα : ∀ u, α u ∈ W := fun u => by simpa [α] using ha u u.2
  have hβ : ∀ u, β u ∈ W := fun u => by simpa [β] using hb u u.2
  refine ⟨(α.trans r).trans β.symm, Path.trans_mem (Path.trans_mem hα h1) (Path.symm_mem hβ), ?_⟩
  let S : C(I × I, M) := ⟨fun z => ⟨F (z.1, p z.2), hM _ z.1.2 _⟩,
    Continuous.subtype_mk (hF' (by fun_prop) continuous_snd fun z => z.1.2) _⟩
  let e₁ : Path ((0 : I), (0 : I)) (1, 0) := ⟨⟨fun u => (u, 0), by fun_prop⟩, rfl, rfl⟩
  let e₂ : Path ((1 : I), (0 : I)) (1, 1) := ⟨⟨fun t => (1, t), by fun_prop⟩, rfl, rfl⟩
  let e₃ : Path ((0 : I), (0 : I)) (0, 1) := ⟨⟨fun t => (0, t), by fun_prop⟩, rfl, rfl⟩
  let e₄ : Path ((0 : I), (1 : I)) (1, 1) := ⟨⟨fun u => (u, 1), by fun_prop⟩, rfl, rfl⟩
  have := unitInterval.simplyConnectedSpace_prod
  have g := (SimplyConnectedSpace.paths_homotopic e₃ ((e₁.trans e₂).trans e₄.symm)).map S
  refine ⟨fun t => by simpa [h0 t] using hM 0 (left_mem_Icc.2 zero_le_one) t,
    fun t => hWM (Path.trans_mem (Path.trans_mem hα h1) (Path.symm_mem hβ) t),
    Path.Homotopic.of_forall_eq (fun t => Subtype.ext ?_) (fun t => Subtype.ext ?_) g⟩
  · exact (h0 t).symm
  · show ((α.trans r).trans β.symm) t = F (((((e₁.trans e₂).trans e₄.symm) t).1 : ℝ),
      p (((e₁.trans e₂).trans e₄.symm) t).2)
    simp only [Path.trans_apply, Path.symm_apply]
    split_ifs <;> rfl

/-- A subset that is onto in a large set is onto in a set between them that is an equivalence. -/
theorem isGroupoidOnto_of_isGroupoidEquiv {X : Type} [TopologicalSpace X] {A B C : Set X}
    (h : IsGroupoidOnto A C) (hB : IsGroupoidEquiv B C) (hAB : A ⊆ B) : IsGroupoidOnto A B where
  subset := hAB
  joined b hb := by
    obtain ⟨a, ha, η, hη⟩ := h.joined b (hB.subset hb)
    obtain ⟨q, hq, -⟩ := hB.onto hb (hAB ha) η hη
    exact ⟨a, ha, q, hq⟩
  onto ha ha' p hp := by
    obtain ⟨q, hq, hpq⟩ := h.onto ha ha' p fun t => hB.subset (hp t)
    exact ⟨q, hq, hB.homotopicIn hp (fun t => hAB (hq t)) hpq⟩

/-- A subset that is onto is onto in each part that paths do not leave. -/
theorem isGroupoidOnto_inter_saturated {X : Type*} [TopologicalSpace X] {A B W : Set X}
    (h : IsGroupoidOnto A B)
    (hW : ∀ {x y : X} (p : Path x y), (∀ t, p t ∈ B) → x ∈ W → ∀ t, p t ∈ W) :
    IsGroupoidOnto (A ∩ W) (B ∩ W) where
  subset := inter_subset_inter_left _ h.subset
  joined b hb := by
    obtain ⟨a, ha, η, hη⟩ := h.joined b hb.1
    have hw := hW η hη hb.2
    exact ⟨a, ⟨ha, by simpa using hw 1⟩, η, fun t => ⟨hη t, hw t⟩⟩
  onto ha ha' p hp := by
    obtain ⟨q, hq, hpq⟩ := h.onto ha.1 ha'.1 p fun t => (hp t).1
    obtain ⟨F, hF⟩ := Path.HomotopicIn.exists_homotopy hpq
    have hFW : ∀ x, F x ∈ W := fun x => by
      have h0 : p x.2 ∈ W := (hp x.2).2
      exact hW (F.evalAt x.2) (fun u => hF (u, x.2)) h0 x.1
    exact ⟨q, fun t => ⟨hq t, by simpa using hFW (1, t)⟩,
      Path.HomotopicIn.of_homotopy F (S := B ∩ W) fun x => ⟨hF x, hFW x⟩⟩

/-- A path whose ends have been moved is moved back. -/
private theorem homotopicIn_of_moved {X : Type*} [TopologicalSpace X] {B : Set X} {a a' b b' : X}
    {η : Path b a} {η' : Path b' a'} {p : Path b b'} {q : Path a a'} (hη : ∀ t, η t ∈ B)
    (hη' : ∀ t, η' t ∈ B) (hp : ∀ t, p t ∈ B)
    (h : (η.symm.trans (p.trans η')).HomotopicIn B q) :
    p.HomotopicIn B (η.trans (q.trans η'.symm)) := by
  have hs := Path.symm_mem hη
  have hs' := Path.symm_mem hη'
  have hpη := Path.trans_mem hp hη'
  refine Path.HomotopicIn.trans ?_ ((Path.HomotopicIn.refl hη).hcomp (h.hcomp (.refl hs')))
  refine ⟨hp, Path.trans_mem hη (Path.trans_mem (Path.trans_mem hs hpη) hs'), ?_⟩
  rw [Path.subtypeMk_trans _ _ hη (Path.trans_mem (Path.trans_mem hs hpη) hs'),
    Path.subtypeMk_trans _ _ (Path.trans_mem hs hpη) hs', Path.subtypeMk_trans _ _ hs hpη,
    Path.subtypeMk_trans _ _ hp hη', Path.subtypeMk_symm _ hη, Path.subtypeMk_symm _ hη',
    ← Path.Homotopic.Quotient.eq]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl]
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

/-- A subset is onto when the large set is joined to it, the subset is joined to some points in
it and paths between these are homotopic to paths in it. -/
theorem isGroupoidOnto_of_ends {X : Type*} [TopologicalSpace X] {E A B : Set X} (hAB : A ⊆ B)
    (hE : ∀ x ∈ A, ∃ y ∈ E, JoinedIn A x y) (hB : ∀ x ∈ B, ∃ y ∈ A, JoinedIn B x y)
    (h : ∀ {x y : X}, x ∈ E → y ∈ E → ∀ p : Path x y, (∀ t, p t ∈ B) →
      ∃ q : Path x y, (∀ t, q t ∈ A) ∧ p.HomotopicIn B q) : IsGroupoidOnto A B where
  subset := hAB
  joined x hx := by
    obtain ⟨y, hy, hxy⟩ := hB x hx
    exact ⟨y, hy, hxy.somePath, hxy.somePath_mem⟩
  onto {b b'} hb hb' p hp := by
    obtain ⟨a, ha, η, hη⟩ := hE b hb
    obtain ⟨a', ha', η', hη'⟩ := hE b' hb'
    have hη₁ := fun t => hAB (hη t)
    have hη₂ := fun t => hAB (hη' t)
    obtain ⟨q, hq, hpq⟩ := h ha ha' (η.symm.trans (p.trans η'))
      (Path.trans_mem (Path.symm_mem hη₁) (Path.trans_mem hp hη₂))
    exact ⟨η.trans (q.trans η'.symm), Path.trans_mem hη (Path.trans_mem hq (Path.symm_mem hη')),
      homotopicIn_of_moved hη₁ hη₂ hp hpq⟩

end FurtherTheorems.ZeroSurgery
