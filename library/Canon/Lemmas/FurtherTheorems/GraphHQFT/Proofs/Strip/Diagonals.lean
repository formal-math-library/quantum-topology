/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cut.Degrees
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Regular
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.SheetFlip
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.SheetSign

/-!
# State sums do not depend on the diagonals of the sheets

The state sum of the exterior of a ribbon graph with the weight of the graph is the same for all
diagonals of the sheets.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.sum_withDiagonals`
-/

open Set Function CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT.StateSum RibbonGraphB
open FieldTheoryResults.DeltaSurface (sideMiddlePoint)
open FurtherTheorems.GraphHQFT (Region tetraSide)

universe w w' v' v'' v u' u

noncomputable section

namespace FurtherTheorems.GraphHQFT.Region.Fold

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : Region X x} {ι : Type}
  {f : ι → C(stdSimplex ℝ (Fin 3), P.around.W)} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G}

/-- **A side of a new triangle that is one of an old triangle** has the same degree. -/
theorem isSideDegree_of_eq (h : P.Fold f) (hP : P.IsRegular) (hP' : (P.withTriangles f).IsRegular)
    {j : ι} {i : Fin 4} (hi : 0 < h.slant.coord i) (hj : f j = h.flat.comp (tetraSide i))
    {i' : {i // h.slant.coord i < 0}} {l l' : Fin 3} {g : G}
    (hg : P.IsSideDegree φ (h.index i') l' g)
    (he : tetraSide i (sideMiddlePoint l) = tetraSide i' (sideMiddlePoint l')) :
    (P.withTriangles f).IsSideDegree φ j l g := by
  obtain ⟨D⟩ := hP.nonempty_model
  obtain ⟨T, hT⟩ := hP'.exists_system φ
  obtain ⟨g', hg'⟩ := hP'.exists_isSideDegree φ j l
  have h₁ := colourDeg_new (h := h) (D := D) (T := T) (pos := true) hP'.isProper hg' hi hj
  rw [he, colourDeg_old hP hT hg] at h₁
  exact h₁ ▸ hg'

end FurtherTheorems.GraphHQFT.Region.Fold

namespace FurtherTheory.GraphHQFT

namespace RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} {ι : Type} (c : Γ.Flank × Bool → ι)
  (tri : ι → C(stdSimplex ℝ (Fin 3), W.W)) (ρ : Γ.Flank → Bool)

/-- The triangles of the sheets with the diagonals `ρ`, among others. -/
def withDiagonals : ι → C(stdSimplex ℝ (Fin 3), W.W) :=
  extend c (fun x => sheetFace x.1 (ρ x.1) x.2) tri

variable {c tri}

theorem withDiagonals_apply (hc : Injective c) (x : Γ.Flank × Bool) :
    withDiagonals c tri ρ (c x) = sheetFace x.1 (ρ x.1) x.2 :=
  hc.extend_apply ..

theorem withDiagonals_of_notMem {i : ι} (hi : i ∉ range c) : withDiagonals c tri ρ i = tri i :=
  extend_apply' _ _ _ hi

theorem _root_.FurtherTheory.GraphHQFT.StripEdge.exists_opposite_eq (rises : Bool) (E : StripEdge) :
    ∃ near i, StripEdge.opposite rises near i = E := by
  cases rises <;> cases E
  exacts [⟨false, 0, rfl⟩, ⟨true, 2, rfl⟩, ⟨true, 1, rfl⟩, ⟨false, 2, rfl⟩, ⟨true, 0, rfl⟩,
    ⟨true, 0, rfl⟩, ⟨false, 2, rfl⟩, ⟨true, 1, rfl⟩, ⟨false, 0, rfl⟩, ⟨true, 2, rfl⟩]

theorem sheetFace_sideMiddlePoint (a : Γ.Flank) (rises near : Bool) (i : Fin 3) :
    sheetFace a rises near (sideMiddlePoint i) = sheet a (StripEdge.opposite rises near i).mid :=
  congrArg (sheet a) (sum_sideMiddlePoint rises near i)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] {D : Type u'} [Category.{v''} D]
  [MonoidalCategory D] [RightRigidCategory D] [PivotalCategoryB D] (F : D ⥤ C) [F.Monoidal]
  {G : Type w'} [Group G] {γ : Grading G C} {R : Reps k γ} {H : Type} [Fintype H]
  {tip : H → Fin Γ.arcs × Bool} {U : H → D} {V : Fin Γ.arcs → D}
  (κ : ∀ h (A : C), A ⊗ F.obj (signed ((tip h).2 != false) (V (tip h).1)) ⟶
    F.obj (signed ((tip h).2 != false) (U h)) ⊗ A)
  {X : Type v'} [TopologicalSpace X] {x : X} {φ : FundamentalGroup.Concat X x ≃* G}
  {g : C(↥Γ.supportᶜ, X)} {η : ∀ q, Path (g q) x}
  {K : (W.W → R.Label) → (W.W → ℕ) → (Fin Γ.arcs → ℕ) → (H → ℕ) → k}

variable (c tri) in
/-- A function of labels and states does not see the diagonals. -/
def IsBlind {A : Type*} (K : (W.W → R.Label) → (W.W → ℕ) → A) : Prop :=
  ∀ χ χ' s s', (∀ (a : Γ.Flank) (E : StripEdge), E ≠ .diagonal →
      χ (sheet a E.mid) = χ' (sheet a E.mid)) →
    (∀ i ∉ range c, ∀ m, χ (tri i (sideMiddlePoint m)) = χ' (tri i (sideMiddlePoint m))) →
      (∀ i ∉ range c, s (tri i stdSimplex.barycenter) = s' (tri i stdSimplex.barycenter)) →
        K χ s = K χ' s'

open scoped Classical in
theorem IsBlind.update {A : Type*} {K : (W.W → R.Label) → (W.W → ℕ) → A} (hK : IsBlind c tri K)
    (hi : ∀ i ∉ range c, ∀ q (a : Γ.Flank), ∀ p ∈ stripBox, tri i q = sheet a p →
      (∃ e, p.1 = level e) ∨ ∃ z, p.2 = outward z) (a : Γ.Flank) (χ : W.W → R.Label) (s : W.W → ℕ)
    (j : R.Label) (n n' : ℕ) : K (update χ (sheet a StripEdge.diagonal.mid) j)
      (update (update s (sheetFace a false false stdSimplex.barycenter) n)
        (sheetFace a false true stdSimplex.barycenter) n') = K χ s := by
  have hne : ∀ i ∉ range c, ∀ q, ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, tri i q ≠ sheet a p :=
    fun i hi' q p hp e => by
      rcases hi i hi' q a p ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩ e with
        ⟨_ | _, h⟩ | ⟨_ | _, h⟩
      exacts [hp.1.1.ne' h, hp.1.2.ne h, hp.2.1.ne' h, hp.2.2.ne h]
  have hb : ∀ near, ∃ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1,
      sheetFace a false near stdSimplex.barycenter = sheet a p := fun near =>
    ⟨_, by cases near <;> norm_num, congrArg (sheet a) (sum_barycenter false near)⟩
  refine hK _ _ _ _ (fun b E hE => update_sheet (.inr hE))
    (fun i hi' m => update_of_ne (hne i hi' _ _ diagonal_mid_mem) _ _) fun i hi' => ?_
  obtain ⟨p, hp, h⟩ := hb false
  obtain ⟨p', hp', h'⟩ := hb true
  rw [h, h', update_of_ne (hne i hi' _ _ hp'), update_of_ne (hne i hi' _ _ hp)]

/-- **The weight depends on the labels and states of the triangles only.** -/
theorem isWeight_stripSum (hc : Injective c) (hK : IsBlind c tri K) :
    (Γ.region g η (withDiagonals c tri ρ)).IsWeight R fun χ s =>
      stripSum F tip κ ρ (K χ s) χ s := by
  refine fun (χ χ' : W.W → R.Label) (s s' : W.W → ℕ)
    (h : ∀ i m, χ (withDiagonals c tri ρ i (sideMiddlePoint m)) =
      χ' (withDiagonals c tri ρ i (sideMiddlePoint m)))
    (h' : ∀ i, s (withDiagonals c tri ρ i stdSimplex.barycenter) =
      s' (withDiagonals c tri ρ i stdSimplex.barycenter)) => ?_
  have h₁ : ∀ (a : Γ.Flank) (E : StripEdge), χ (sheet a E.mid) = χ' (sheet a E.mid) := fun a E => by
    obtain ⟨near, i, rfl⟩ := StripEdge.exists_opposite_eq (ρ a) E
    have := h (c (a, near)) i
    rwa [withDiagonals_apply ρ hc, sheetFace_sideMiddlePoint] at this
  have h₂ : stripLabel χ = stripLabel χ' := funext₃ fun t o E => h₁ (t, !o) E
  have h₃ : stripState ρ s = stripState ρ s' := funext₃ fun t near o => by
    have := h' (c ((t, !o), near))
    rwa [withDiagonals_apply ρ hc] at this
  have h₄ : K χ s = K χ' s' := hK _ _ _ _ (fun a E _ => h₁ a E) (fun i hi m => by
    have := h i m
    rwa [withDiagonals_of_notMem ρ hi] at this) fun i hi => by
    have := h' i
    rwa [withDiagonals_of_notMem ρ hi] at this
  simp only [stripSum, h₂, h₃, h₄]

variable [Nonempty R.Label] (hc : Injective c)
  (hreg : ∀ ρ, (Γ.region g η (withDiagonals c tri ρ)).IsRegular)
  (hi : ∀ i ∉ range c, ∀ q (a : Γ.Flank), ∀ p ∈ stripBox, tri i q = sheet a p →
    (∃ e, p.1 = level e) ∨ ∃ z, p.2 = outward z)
  (hR : IsStandardReps R) (hγ : γ.IsGFusion k) (hd : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
  (htip : Bijective tip) (hK : IsBlind c tri K)

include hc hreg hi hR hγ hd htip hK

open scoped Classical in
/-- The state sums for the two diagonals of one sheet. -/
theorem sum_update {a : Γ.Flank} (hρ : ρ a = true) :
    (Γ.region g η (withDiagonals c tri (update ρ a false))).sum φ R
        (fun χ s => stripSum F tip κ (update ρ a false) (K χ s) χ s) =
      (Γ.region g η (withDiagonals c tri ρ)).sum φ R
        fun χ s => stripSum F tip κ ρ (K χ s) χ s := by
  have h₁ : ∀ near, withDiagonals c tri ρ (c (a, near)) = sheetFace a true near := fun near => by
    rw [withDiagonals_apply ρ hc, hρ]
  have h₂ : ∀ near, withDiagonals c tri (update ρ a false) (c (a, near)) =
      sheetFace a false near := fun near => by
    rw [withDiagonals_apply _ hc, update_self]
  have h₃ : ∀ i ∉ range fun near => c (a, near),
      withDiagonals c tri (update ρ a false) i = withDiagonals c tri ρ i := fun i hi => by
    by_cases h : i ∈ range c
    · obtain ⟨⟨b, near⟩, rfl⟩ := h
      rw [withDiagonals_apply _ hc, withDiagonals_apply _ hc, update_of_ne]
      rintro rfl
      exact hi ⟨near, rfl⟩
    · rw [withDiagonals_of_notMem _ h, withDiagonals_of_notMem _ h]
  have h₄ : ∀ i ∉ range fun near => c (a, near), ∀ q, ∀ p ∈ stripBox,
      withDiagonals c tri ρ i q = sheet a p → (∃ e, p.1 = level e) ∨ ∃ z, p.2 = outward z :=
    fun i hi' q p hp e => by
      by_cases h : i ∈ range c
      · obtain ⟨⟨b, near⟩, rfl⟩ := h
        rw [withDiagonals_apply _ hc] at e
        by_contra! hne
        have hm : ∑ i, q i • corner (ρ b) near i ∈ stripBox :=
          ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)).sum_mem (fun i _ => q.2.1 i) q.2.2
            fun i _ => corner_mem _ near i
        obtain ⟨rfl, -⟩ := eq_of_sheet_eq ⟨⟨hp.1.1.lt_of_ne (hne.1 false).symm,
          hp.1.2.lt_of_ne (hne.1 true)⟩, hp.2.1.lt_of_ne (hne.2 false).symm,
            hp.2.2.lt_of_ne (hne.2 true)⟩ hm e.symm
        exact hi' ⟨near, rfl⟩
      · rw [withDiagonals_of_notMem _ h] at e
        exact hi i h q a p hp e
  let h := sheetFold g η a (fun near => c (a, near)) h₁ h₂ h₃ h₄
  have hf : h.IsFlip 1 3 0 2 := isFlip_sheetFold ..
  obtain ⟨S, -⟩ := (hreg ρ).exists_system φ
  obtain ⟨e, he, hei⟩ := S.exists_faceMapping_eq (hreg ρ).isProper (c (a, false))
  choose δ hδ using (hreg ρ).exists_isSideDegree φ
  have ho : S.system.outgoing e = a.2 := outgoing_sheetFace S a true false he fun q =>
    (hei q).trans (DFunLike.congr_fun (h₁ false) q)
  have hs : ∀ near, withDiagonals c tri (update ρ a false) (c (a, near)) =
      h.flat.comp (tetraSide (missing false near)) := fun near =>
    (h₂ near).trans (flatSheet_tetraSide a false near).symm
  have hg₀ := h.isSideDegree_of_eq (hreg ρ) (hreg _) (i := 0)
    (i' := ⟨1, by simp [h, sheetFold, across]⟩) (by simp [h, sheetFold, across]) (hs false)
      (l := 0) (hδ (c (a, true)) 0)
      ((tetraSide_sideMiddlePoint 0 0).trans (tetraSide_sideMiddlePoint 1 0).symm)
  have hg₂ := h.isSideDegree_of_eq (hreg ρ) (hreg _) (i := 0)
    (i' := ⟨3, by simp [h, sheetFold, across]⟩) (by simp [h, sheetFold, across]) (hs false)
      (l := 2) (hδ (c (a, false)) 0)
      ((tetraSide_sideMiddlePoint 0 2).trans (tetraSide_sideMiddlePoint 3 0).symm)
  have hg := (hreg _).isProper.isSideDegree_mul hg₀ hg₂
  refine (hf.sum_eq (hreg ρ) (hreg _) hγ hd S he (i := ⟨3, by simp [h, sheetFold, across]⟩) hei
    (pos := !a.2) ?_ (hs false) (m := 1) rfl hg (isWeight_stripSum _ F κ hc hK)).trans ?_
  · rw [ho]
    cases a.2 <;> rfl
  · refine (hreg ρ).isProper.sum_congr hδ fun χ s hχ _ => ?_
    obtain ⟨h₀, hh⟩ := htip.2 a.1
    have hdeg : ∀ near, (χ (sheetFace a true near (sideMiddlePoint 0))).1 = δ (c (a, near)) 0 :=
      fun near => (congrArg (fun w => (χ w).1) (DFunLike.congr_fun (h₁ near) _).symm).trans
        (R.mem_labelsOfDegree.1 (hχ (c (a, near)) 0))
    refine flipWeight_stripSum F tip κ ρ h₁ h₂ h₃ h₄ hR htip.1 ?_ h₀ (!a.2) ?_ hρ ?_ χ s ?_
    · exact fun r => (htip.2 (r, true)).imp fun _ h => congrArg Prod.fst h
    · rw [Bool.not_not, hh]
    · exact hK.update hi a
    · rw [← hdeg, ← hdeg, sheetFace_sideMiddlePoint, sheetFace_sideMiddlePoint]
      rfl

/-- **The state sum does not depend on the diagonals of the sheets.** -/
theorem sum_withDiagonals (ρ' : Γ.Flank → Bool) :
    (Γ.region g η (withDiagonals c tri ρ)).sum φ R (fun χ s => stripSum F tip κ ρ (K χ s) χ s) =
      (Γ.region g η (withDiagonals c tri ρ')).sum φ R
        fun χ s => stripSum F tip κ ρ' (K χ s) χ s := by
  classical
  suffices h : ∀ t : Finset Γ.Flank, (Γ.region g η (withDiagonals c tri fun a => a ∈ t)).sum φ R
      (fun χ s => stripSum F tip κ (fun a => a ∈ t) (K χ s) χ s) =
        (Γ.region g η (withDiagonals c tri fun _ => false)).sum φ R
          fun χ s => stripSum F tip κ (fun _ => false) (K χ s) χ s by
    have key : ∀ ρ : Γ.Flank → Bool, ρ = fun a => decide (a ∈ Finset.univ.filter fun a => ρ a) :=
      fun ρ => funext fun a => by simp
    rw [key ρ, key ρ', h, h]
  intro t
  induction t using Finset.induction_on with
  | empty =>
    have e : (fun a : Γ.Flank => decide (a ∈ (∅ : Finset Γ.Flank))) = fun _ => false :=
      funext fun a => by simp
    rw [e]
  | insert a t ha ih =>
    rw [← ih, ← sum_update (fun b => decide (b ∈ insert a t)) F κ hc hreg hi hR hγ hd htip hK
      (a := a) (by simp)]
    have e : update (fun b => decide (b ∈ insert a t)) a false = fun b => decide (b ∈ t) :=
      funext fun b => by
        by_cases hb : b = a
        · subst hb
          simp [ha]
        · simp [hb]
    rw [e]

end RibbonGraph

end FurtherTheory.GraphHQFT

end
