/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.ArcFlip
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.FlankFold

/-!
# The weight of a graph with another diagonal

The labels and states of the exterior of a ribbon graph give a sum over the states of the arcs, with
the weights of the strips.  Where a diagonal of a sheet rises, it is a sum over the labels and
states of the sheet with the falling diagonal, times the weight of the tetrahedron between both.

## Main definitions

* `FurtherTheory.GraphHQFT.stripSum`: the sum over the states of the arcs.

## Main results

* `FurtherTheory.GraphHQFT.flipWeight_stripSum`: the sum with another diagonal.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.TetraSystem
  DefectTQFT.SurgeryHQFT HQFT.StateSum RibbonGraphB
open FieldTheoryResults.DeltaSurface (sideMiddlePoint sideMiddlePoint_apply)
open FurtherTheorems.GraphHQFT (Region tetraWeight sideRank tetraSide)

universe w w' v' v'' v u' u

noncomputable section

namespace FurtherTheory.GraphHQFT

section

variable {H T k ι : Type*} [Fintype H] [CommSemiring k] {tip : H → T} (ht : Surjective tip)

include ht

/-- A sum over states is finite if there are finitely many for every factor. -/
theorem finsum_finsum_prod_eq_sum [Fintype T] [DecidableEq H] [DecidableEq T] {F : H → ℕ → ℕ → k}
    {N : ℕ} (hF : ∀ h a b, N ≤ a ∨ N ≤ b → F h a b = 0) (K : (T → ℕ) → (H → ℕ) → k) :
    ∑ᶠ (m : T → ℕ) (n : H → ℕ), (∏ h, F h (m (tip h)) (n h)) * K m n =
      ∑ m ∈ Fintype.piFinset fun _ => Finset.range N,
        ∑ n ∈ Fintype.piFinset fun _ => Finset.range N, (∏ h, F h (m (tip h)) (n h)) * K m n := by
  have hz : ∀ (m : T → ℕ) (n : H → ℕ) h, N ≤ m (tip h) ∨ N ≤ n h →
      (∏ h, F h (m (tip h)) (n h)) * K m n = 0 := fun m n h hN => by
    rw [Finset.prod_eq_zero (Finset.mem_univ h) (hF h _ _ hN), zero_mul]
  rw [finsum_eq_sum_of_support_subset]
  · refine Finset.sum_congr rfl fun m _ => finsum_eq_sum_of_support_subset _ fun n hn => ?_
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    exact fun h => Finset.mem_range.2 (not_le.1 fun hN => hn (hz m n h (.inr hN)))
  · intro m hm
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    refine fun t => Finset.mem_range.2 (not_le.1 fun hN => hm ?_)
    obtain ⟨h, rfl⟩ := ht t
    exact finsum_eq_zero_of_forall_eq_zero fun n => hz m n h (.inl hN)

/-- **A sum over states with a combination in one factor.** -/
theorem finsum_finsum_prod_combination [Finite T] {F : H → ℕ → ℕ → k} {G : ι → H → ℕ → ℕ → k}
    (hF : ∀ h, ∃ N, ∀ a b, N ≤ a ∨ N ≤ b → F h a b = 0)
    (hG : ∀ i h, ∃ N, ∀ a b, N ≤ a ∨ N ≤ b → G i h a b = 0) (h₀ : H) {S : Finset ι} {c : ι → k}
    (h₁ : ∀ i ∈ S, ∀ h ≠ h₀, G i h = F h) (h₂ : ∀ a b, F h₀ a b = ∑ i ∈ S, c i * G i h₀ a b)
    {K : (T → ℕ) → (H → ℕ) → k} {K' : ι → (T → ℕ) → (H → ℕ) → k} (hK : ∀ i ∈ S, K' i = K) :
    ∑ᶠ (m : T → ℕ) (n : H → ℕ), (∏ h, F h (m (tip h)) (n h)) * K m n =
      ∑ i ∈ S, c i *
        ∑ᶠ (m : T → ℕ) (n : H → ℕ), (∏ h, G i h (m (tip h)) (n h)) * K' i m n := by
  classical
  have := Fintype.ofFinite T
  choose N hN using hF
  choose N' hN' using hG
  let M := Finset.univ.sup N ⊔ S.sup fun i => Finset.univ.sup (N' i)
  have hM : ∀ h a b, M ≤ a ∨ M ≤ b → F h a b = 0 := fun h a b hab => by
    have : N h ≤ M := (Finset.le_sup (Finset.mem_univ h)).trans le_sup_left
    exact hN h a b (hab.imp this.trans this.trans)
  have hM' : ∀ i ∈ S, ∀ h a b, M ≤ a ∨ M ≤ b → G i h a b = 0 := fun i hi h a b hab => by
    have : N' i h ≤ M := (Finset.le_sup (f := N' i) (Finset.mem_univ h)).trans
      ((Finset.le_sup (f := fun i => Finset.univ.sup (N' i)) hi).trans le_sup_right)
    exact hN' i h a b (hab.imp this.trans this.trans)
  rw [finsum_finsum_prod_eq_sum ht hM]
  calc _ = ∑ m ∈ Fintype.piFinset fun _ => Finset.range M,
        ∑ n ∈ Fintype.piFinset fun _ => Finset.range M,
          ∑ i ∈ S, c i * ((∏ h, G i h (m (tip h)) (n h)) * K' i m n) := by
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ h₀), h₂, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        have e : ∏ h ∈ Finset.univ.erase h₀, G i h (m (tip h)) (n h) =
            ∏ h ∈ Finset.univ.erase h₀, F h (m (tip h)) (n h) :=
          Finset.prod_congr rfl fun h hh => by rw [h₁ i hi h (Finset.ne_of_mem_erase hh)]
        rw [hK i hi, ← Finset.mul_prod_erase _ (fun h => G i h (m (tip h)) (n h))
          (Finset.mem_univ h₀), e]
        ring
    _ = _ := by
        rw [Finset.sum_congr rfl fun m _ => Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [finsum_finsum_prod_eq_sum ht (hM' i hi), Finset.mul_sum]

end

open RibbonGraph

/-- The middle of an edge in the coordinates of the strip. -/
def StripEdge.mid : StripEdge → ℝ × ℝ
  | front => (1 / 2, 1)
  | back => (1 / 2, -1)
  | coupon => (1, 0)
  | middle => (0, 0)
  | diagonal => (1 / 2, 0)

theorem StripEdge.mid_mem (E : StripEdge) : E.mid ∈ stripBox := by
  cases E <;> norm_num [mid, stripBox]

theorem sum_sideMiddlePoint (rises near : Bool) (i : Fin 3) :
    ∑ j, sideMiddlePoint i j • corner rises near j = (StripEdge.opposite rises near i).mid := by
  cases rises <;> cases near <;> fin_cases i <;>
    simp [Fin.sum_univ_three, sideMiddlePoint_apply, corner, cornerBit, level, outward,
      StripEdge.opposite, StripEdge.mid] <;> norm_num

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W}

/-- Inner points of a sheet are on no other sheet. -/
theorem eq_of_sheet_eq {a b : Γ.Flank} {p q : ℝ × ℝ} (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1)
    (hq : q ∈ stripBox) (h : sheet a p = sheet b q) : b = a ∧ q = p := by
  have hp' : p ∈ stripBox := ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
  have he : (FieldTheoryResults.CutOpen.edge p.2).1 ≠ 0 :=
    (lt_min one_pos (by linarith [abs_lt.2 hp.2])).ne'
  have hb : b = a := by
    rcases block_eq_cases (p := (p.1, FieldTheoryResults.CutOpen.edge p.2))
      (q := (q.1, FieldTheoryResults.CutOpen.edge q.2))
      ⟨hp'.1, FieldTheoryResults.CutOpen.edge_mem hp'.2⟩ ⟨hq.1, FieldTheoryResults.CutOpen.edge_mem hq.2⟩ h with
      ⟨h₁, h₂⟩ | ⟨h₁, -⟩ | ⟨h₁, -⟩
    · exact Prod.ext h₁ (h₂.resolve_right he)
    · exact (hp.1.1.ne' h₁).elim
    · exact (hp.1.2.ne h₁).elim
  subst hb
  exact ⟨rfl, injOn_sheet _ hq hp' h.symm⟩

/-- The sheets on both sides of a strip have the same front and back. -/
theorem sheet_outward_half (h : Fin Γ.arcs × Bool) (z : Bool) :
    sheet (h, false) (1 / 2, outward z) = sheet (h, true) (1 / 2, outward z) := by
  rw [sheet_outward, sheet_outward]
  exact block_zero_eq h false true (p := (1 / 2, outward z)) ⟨by norm_num, outward_mem z⟩

/-- The edge of the tetrahedron over an edge of the strip. -/
def StripEdge.ends : StripEdge → Fin 4 × Fin 4
  | front => (2, 3)
  | back => (0, 1)
  | coupon => (0, 3)
  | middle => (1, 2)
  | diagonal => (0, 2)

theorem flatSheet_ends (a : Γ.Flank) (E : StripEdge) :
    flatSheet a (edgeMiddle E.ends.1 E.ends.2) = sheet a E.mid := by
  refine congrArg (sheet a) ?_
  rw [boxCorner_sum]
  cases E <;> simp [StripEdge.ends, StripEdge.mid, edgeMiddle_apply] <;> norm_num

theorem flatSheet_diagonal (a : Γ.Flank) :
    flatSheet a (edgeMiddle 1 3) = sheet a StripEdge.diagonal.mid := by
  refine congrArg (sheet a) ?_
  rw [boxCorner_sum]
  simp [StripEdge.mid, edgeMiddle_apply]

theorem edgeMiddle_ends_ne (E : StripEdge) : edgeMiddle E.ends.1 E.ends.2 ≠ edgeMiddle 1 3 := by
  intro h
  have h₁ := congrArg (fun y : stdSimplex ℝ (Fin 4) => y 1) h
  have h₃ := congrArg (fun y : stdSimplex ℝ (Fin 4) => y 3) h
  revert h₁ h₃
  cases E <;> simp [StripEdge.ends, edgeMiddle_apply]

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] {D : Type u'} [Category.{v''} D]
  [MonoidalCategory D] [RightRigidCategory D] [PivotalCategoryB D] (F : D ⥤ C) [F.Monoidal]
  {G : Type w'} [Group G] {γ : Grading G C} {R : Reps k γ}
  {H : Type} [Fintype H] (tip : H → Fin Γ.arcs × Bool) {U : H → D} {V : Fin Γ.arcs → D}
  (κ : ∀ h (A : C), A ⊗ F.obj (signed ((tip h).2 != false) (V (tip h).1)) ⟶
    F.obj (signed ((tip h).2 != false) (U h)) ⊗ A)
  (ρ : Γ.Flank → Bool) (K : (Fin Γ.arcs → ℕ) → (H → ℕ) → k)

section

open scoped Classical

variable (a : Γ.Flank) (χ : W.W → R.Label) (j : R.Label)

theorem update_flatSheet (E : StripEdge) : update (χ ∘ flatSheet a) (edgeMiddle 1 3) j
    (edgeMiddle E.ends.1 E.ends.2) = χ (sheet a E.mid) := by
  rw [update_of_ne (edgeMiddle_ends_ne E), comp_apply, flatSheet_ends]

omit [Field k] in
theorem tetraSide_sideMiddlePoint (i : Fin 4) (m : Fin 3) : tetraSide i (sideMiddlePoint m) =
    edgeMiddle (i.succAbove (m.succAbove 0)) (i.succAbove (m.succAbove 1)) :=
  (congrArg (tetraSide i) (FieldTheoryResults.DeltaSurface.edgeMiddle_succAbove m).symm).trans
    (map_edgeMiddle ..)

theorem sideRank_zero : sideRank R (update (χ ∘ flatSheet a) (edgeMiddle 1 3) j) 0 =
    R.rank (χ (sheet a StripEdge.front.mid)) j (χ (sheet a StripEdge.middle.mid)) := by
  rw [sideRank, tetraSide_sideMiddlePoint, tetraSide_sideMiddlePoint, tetraSide_sideMiddlePoint]
  exact congr (congrArg₂ R.rank (update_flatSheet a χ j .front) (update_self ..))
    (update_flatSheet a χ j .middle)

theorem sideRank_two : sideRank R (update (χ ∘ flatSheet a) (edgeMiddle 1 3) j) 2 =
    R.rank j (χ (sheet a StripEdge.coupon.mid)) (χ (sheet a StripEdge.back.mid)) := by
  rw [sideRank, tetraSide_sideMiddlePoint, tetraSide_sideMiddlePoint, tetraSide_sideMiddlePoint]
  exact congr (congrArg₂ R.rank (update_self ..) (update_flatSheet a χ j .coupon))
    (update_flatSheet a χ j .back)

theorem flatSheet_faceMiddle (rises near : Bool) : flatSheet a (faceMiddle (missing rises near)) =
    sheetFace a rises near stdSimplex.barycenter :=
  DFunLike.congr_fun (flatSheet_tetraSide a rises near) _

theorem tetraWeight_flatSheet (pos : Bool) (s : W.W → ℕ) (n n' : ℕ) :
    tetraWeight R pos (update (χ ∘ flatSheet a) (edgeMiddle 1 3) j)
        (update (update (s ∘ flatSheet a) (faceMiddle 0) n) (faceMiddle 2) n') =
      (if pos then R.gp else R.gn) (χ (sheet a StripEdge.back.mid))
        (χ (sheet a StripEdge.diagonal.mid)) (χ (sheet a StripEdge.middle.mid))
        (χ (sheet a StripEdge.front.mid)) j (χ (sheet a StripEdge.coupon.mid)) n
        (s (sheetFace a true true stdSimplex.barycenter)) n'
        (s (sheetFace a true false stdSimplex.barycenter)) := by
  have hne : ∀ i i' : Fin 4, i ≠ i' → faceMiddle i ≠ faceMiddle i' := fun i i' h e =>
    h ((faceMiddle_eq_zero_iff i' i).1 (e ▸ (faceMiddle_eq_zero_iff i i).2 rfl))
  have h₀₁ := update_flatSheet a χ j .back
  have h₀₂ := update_flatSheet a χ j .diagonal
  have h₁₂ := update_flatSheet a χ j .middle
  have h₂₃ := update_flatSheet a χ j .front
  have h₀₃ := update_flatSheet a χ j .coupon
  simp only [StripEdge.ends] at h₀₁ h₀₂ h₁₂ h₂₃ h₀₃
  rw [tetraWeight, h₀₁, h₀₂, h₁₂, h₂₃, h₀₃, update_self, update_self,
    update_of_ne (hne 0 2 (by decide)), update_self,
    update_of_ne (hne 1 2 (by decide)), update_of_ne (hne 1 0 (by decide)),
    update_of_ne (hne 3 2 (by decide)), update_of_ne (hne 3 0 (by decide)), comp_apply, comp_apply,
    ← flatSheet_faceMiddle a true true, ← flatSheet_faceMiddle a true false]
  rfl

theorem diagonal_mid_mem : StripEdge.diagonal.mid ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := by
  norm_num [StripEdge.mid]

theorem update_sheet {χ : W.W → R.Label} {j : R.Label} {a b : Γ.Flank} {E : StripEdge}
    (h : b ≠ a ∨ E ≠ .diagonal) :
    update χ (sheet a StripEdge.diagonal.mid) j (sheet b E.mid) = χ (sheet b E.mid) :=
  update_of_ne (fun e => by
    obtain ⟨h₁, h₂⟩ := eq_of_sheet_eq diagonal_mid_mem E.mid_mem e.symm
    refine h.elim (fun h => h h₁) fun h => ?_
    revert h h₂
    cases E <;> simp [StripEdge.mid]) _ _

/-- The middle of a triangle in the coordinates of the strip. -/
theorem sum_barycenter (rises near : Bool) :
    ∑ i, (stdSimplex.barycenter : stdSimplex ℝ (Fin 3)) i • corner rises near i =
      (bif near then 2 / 3 else 1 / 3, bif rises == near then 1 / 3 else -(1 / 3)) := by
  have h : ∀ i, (stdSimplex.barycenter : stdSimplex ℝ (Fin 3)) i = 1 / 3 := fun i =>
    show ((Fintype.card (Fin 3) : ℕ) : ℝ)⁻¹ = 1 / 3 by simp
  simp only [h, Fin.sum_univ_three]
  cases rises <;> cases near <;> simp [corner, cornerBit, level, outward] <;> norm_num

/-- Triangles of sheets have different middles. -/
theorem sheetFace_barycenter_ne {a b : Γ.Flank} {r r' near near' : Bool}
    (h : b ≠ a ∨ r = r' ∧ near ≠ near') : sheetFace b r near stdSimplex.barycenter ≠
      sheetFace a r' near' stdSimplex.barycenter := fun e => by
  have hm : ∀ r near : Bool, ((bif near then 2 / 3 else 1 / 3,
      bif r == near then 1 / 3 else -(1 / 3)) : ℝ × ℝ) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := by
    rintro (_ | _) (_ | _) <;> norm_num
  have e' := (congrArg (sheet b) (sum_barycenter r near)).symm.trans
    (e.trans (congrArg (sheet a) (sum_barycenter r' near')))
  obtain ⟨h₁, h₂⟩ := eq_of_sheet_eq (hm r near)
    ⟨Ioo_subset_Icc_self (hm r' near').1, Ioo_subset_Icc_self (hm r' near').2⟩ e'
  refine h.elim (fun h => h h₁.symm) fun h => ?_
  have h₃ := congrArg Prod.fst h₂
  revert h₃
  cases near <;> cases near' <;> first | exact (h.2 rfl).elim | norm_num

end

/-- The labels of the edges on both sides of a strip. -/
def stripLabel (χ : W.W → R.Label) (h : Fin Γ.arcs × Bool) (o : Bool) (E : StripEdge) : R.Label :=
  χ (sheet (h, !o) E.mid)

/-- The states of the triangles on both sides of a strip. -/
def stripState (s : W.W → ℕ) (h : Fin Γ.arcs × Bool) (near o : Bool) : ℕ :=
  s (sheetFace (h, !o) (ρ (h, !o)) near stdSimplex.barycenter)

/-- A sum over the states of arcs with the weights of their strips and another factor. -/
def stripSum (χ : W.W → R.Label) (s : W.W → ℕ) : k :=
  ∑ᶠ (m : Fin Γ.arcs → ℕ) (n : H → ℕ), (∏ h, halfArc F (fun o => ρ (tip h, !o)) (tip h).2 (κ h)
    (edgeObj (fun o => ρ (tip h, !o)) (stripLabel χ (tip h))) (stripState ρ s (tip h))
      (m (tip h).1) (n h)) * K m n

variable {X : Type v'} [TopologicalSpace X] {x : X} {g : C(↥Γ.supportᶜ, X)} {η : ∀ q, Path (g q) x}
  {ι : Type} {tri f : ι → C(stdSimplex ℝ (Fin 3), W.W)} {a : Γ.Flank} {c : Bool → ι}
  (h₁ : ∀ near, tri (c near) = sheetFace a true near)
  (h₂ : ∀ near, f (c near) = sheetFace a false near) (h₃ : ∀ i ∉ range c, f i = tri i)
  (h₄ : ∀ i ∉ range c, ∀ q, ∀ p ∈ stripBox, tri i q = sheet a p →
    (∃ e, p.1 = level e) ∨ ∃ z, p.2 = outward z)

open scoped Classical in
/-- **The weight of a graph with another diagonal.** -/
theorem flipWeight_stripSum (hR : IsStandardReps R) (htip : Function.Injective tip)
    (hsurj : ∀ r, ∃ h, (tip h).1 = r) (h₀ : H) (o : Bool) (ha : a = (tip h₀, !o)) (hρ : ρ a = true)
    {K : (W.W → R.Label) → (W.W → ℕ) → (Fin Γ.arcs → ℕ) → (H → ℕ) → k}
    (hK : ∀ χ s j n n', K (update χ (sheet a StripEdge.diagonal.mid) j)
      (update (update s (sheetFace a false false stdSimplex.barycenter) n)
        (sheetFace a false true stdSimplex.barycenter) n') = K χ s) {g₀ : G}
    (χ : W.W → R.Label) (s : W.W → ℕ)
    (hg : g₀ = (χ (sheet a StripEdge.front.mid)).1 * (χ (sheet a StripEdge.middle.mid)).1) :
    (sheetFold g η a c h₁ h₂ h₃ h₄).flipWeight 1 3 0 2 o g₀
        (fun χ s => stripSum F tip κ (update ρ a false) (K χ s) χ s) χ s =
      stripSum F tip κ ρ (K χ s) χ s := by
  set S : Finset (Σ _ : R.Label, ℕ × ℕ) := (R.labelsOfDegree g₀).sigma fun j =>
    Finset.range (R.rank (χ (sheet a StripEdge.front.mid)) j (χ (sheet a StripEdge.middle.mid))) ×ˢ
      Finset.range (R.rank j (χ (sheet a StripEdge.coupon.mid)) (χ (sheet a StripEdge.back.mid)))
  let χ' (i : Σ _ : R.Label, ℕ × ℕ) : W.W → R.Label :=
    update χ (sheet a StripEdge.diagonal.mid) i.1
  let s' (i : Σ _ : R.Label, ℕ × ℕ) : W.W → ℕ :=
    update (update s (sheetFace a false false stdSimplex.barycenter) i.2.1)
      (sheetFace a false true stdSimplex.barycenter) i.2.2
  let w (i : Σ _ : R.Label, ℕ × ℕ) : k := R.weight i.1 * (if o then R.gp else R.gn)
    (χ (sheet a StripEdge.back.mid)) (χ (sheet a StripEdge.diagonal.mid))
    (χ (sheet a StripEdge.middle.mid)) (χ (sheet a StripEdge.front.mid)) i.1
    (χ (sheet a StripEdge.coupon.mid)) i.2.1 (s (sheetFace a true true stdSimplex.barycenter)) i.2.2
    (s (sheetFace a true false stdSimplex.barycenter))
  have key := finsum_finsum_prod_combination (k := k) (tip := fun h => (tip h).1) hsurj
    (F := fun h => halfArc F (fun o => ρ (tip h, !o)) (tip h).2 (κ h)
      (edgeObj (fun o => ρ (tip h, !o)) (stripLabel χ (tip h))) (stripState ρ s (tip h)))
    (G := fun i h => halfArc F (fun o => update ρ a false (tip h, !o)) (tip h).2 (κ h)
      (edgeObj (fun o => update ρ a false (tip h, !o)) (stripLabel (χ' i) (tip h)))
      (stripState (update ρ a false) (s' i) (tip h)))
    (fun h => exists_halfArc_eq_zero ..) (fun i h => exists_halfArc_eq_zero ..) h₀ (S := S) (c := w)
    ?_ ?_ (K := K χ s) (K' := fun i => K (χ' i) (s' i)) fun i _ => hK χ s i.1 i.2.1 i.2.2
  · refine Eq.trans ?_ key.symm
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_product]
    change R.weight j * ∑ n ∈ Finset.range
      (sideRank R (update (χ ∘ flatSheet a) (edgeMiddle 1 3) j) 0), ∑ n' ∈ Finset.range
        (sideRank R (update (χ ∘ flatSheet a) (edgeMiddle 1 3) j) 2), tetraWeight R o
          (update (χ ∘ flatSheet a) (edgeMiddle 1 3) j)
          (update (update (s ∘ flatSheet a) (faceMiddle 0) n) (faceMiddle 2) n') * _ = _
    rw [sideRank_zero, sideRank_two, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n' _ => ?_
    rw [tetraWeight_flatSheet, ← mul_assoc]
    refine congrArg (w ⟨j, n, n'⟩ * ·) ?_
    have e : update χ (flatSheet a (edgeMiddle 1 3)) j = χ' ⟨j, n, n'⟩ :=
      congrArg (fun p => update χ p j) (flatSheet_diagonal a)
    have e' : update (update s (flatSheet a (faceMiddle 0)) n) (flatSheet a (faceMiddle 2)) n' =
        s' ⟨j, n, n'⟩ := congrArg₂ (fun p q => update (update s p n) q n')
      (flatSheet_faceMiddle a false false) (flatSheet_faceMiddle a false true)
    change stripSum F tip κ _ (K (update χ (flatSheet a (edgeMiddle 1 3)) j)
        (update (update s (flatSheet a (faceMiddle 0)) n) (flatSheet a (faceMiddle 2)) n'))
      (update χ (flatSheet a (edgeMiddle 1 3)) j)
      (update (update s (flatSheet a (faceMiddle 0)) n) (flatSheet a (faceMiddle 2)) n') = _
    rw [e, e']
    rfl
  · intro i _ h hh
    have hne : ∀ o', (tip h, !o') ≠ a := fun o' e =>
      hh (htip (congrArg Prod.fst (e.trans ha)))
    have e₁ : (fun o' => update ρ a false (tip h, !o')) = fun o' => ρ (tip h, !o') :=
      funext fun o' => update_of_ne (hne o') _ _
    have e₂ : stripLabel (χ' i) (tip h) = stripLabel χ (tip h) :=
      funext fun o' => funext fun E => update_sheet (.inl (hne o'))
    have e₃ : stripState (update ρ a false) (s' i) (tip h) = stripState ρ s (tip h) :=
      funext fun near => funext fun o' => by
        rw [stripState, update_of_ne (hne o'), stripState]
        exact (update_of_ne (sheetFace_barycenter_ne (.inl (hne o'))) _ _).trans
          (update_of_ne (sheetFace_barycenter_ne (.inl (hne o'))) _ _)
    rw [e₁, e₂, e₃]
  · intro m n
    subst ha
    have e₁ : (fun o' => update ρ (tip h₀, !o) false (tip h₀, !o')) =
        update (fun o' => ρ (tip h₀, !o')) o false := funext fun o' => by
      by_cases h : o' = o
      · subst h
        rw [update_self, update_self]
      · rw [update_of_ne h, update_of_ne fun e => h (Bool.not_inj (congrArg Prod.snd e))]
    have e₂ : ∀ i, stripLabel (χ' i) (tip h₀) = flipLabel (stripLabel χ (tip h₀)) o i.1 := fun i =>
      funext fun o' => funext fun E => by
        by_cases h : o' = o ∧ E = .diagonal
        · obtain ⟨rfl, rfl⟩ := h
          rw [flipLabel, beq_self_eq_true, cond_true]
          exact update_self (sheet (tip h₀, !o') StripEdge.diagonal.mid) i.1 χ
        · refine (update_sheet ?_).trans ?_
          · by_contra hc
            push Not at hc
            exact h ⟨Bool.not_inj (congrArg Prod.snd hc.1), hc.2⟩
          · cases E <;> try rfl
            rw [flipLabel, beq_eq_false_iff_ne.2 fun h' => h ⟨h', rfl⟩]
            rfl
    have e₃ : ∀ i, stripState (update ρ (tip h₀, !o) false) (s' i) (tip h₀) =
        flipState (stripState ρ s (tip h₀)) o i.2.1 i.2.2 := fun i =>
      funext fun near => funext fun o' => by
        by_cases h : o' = o
        · subst h
          rw [stripState, update_self, flipState, beq_self_eq_true, cond_true]
          cases near
          · exact (update_of_ne (sheetFace_barycenter_ne (.inr ⟨rfl, by decide⟩)) _ _).trans
              (update_self ..)
          · exact update_self ..
        · have hne : (tip h₀, !o') ≠ (tip h₀, !o) := fun e =>
            h (Bool.not_inj (congrArg Prod.snd e))
          rw [stripState, update_of_ne hne, flipState, beq_eq_false_iff_ne.2 h, cond_false]
          exact (update_of_ne (sheetFace_barycenter_ne (.inl hne)) _ _).trans
            (update_of_ne (sheetFace_barycenter_ne (.inl hne)) _ _)
    have hs : ∀ near, stripState ρ s (tip h₀) near o =
        s (sheetFace (tip h₀, !o) true near stdSimplex.barycenter) := fun near => by
      rw [stripState, hρ]
    simp only [e₁, e₂, e₃]
    rw [Finset.sum_sigma]
    cases o
    · rw [halfArc_right F _ _ _ _ _ hR hρ hg]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_product, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n' _ => ?_
        rw [← mul_assoc, hs, hs]
        rfl
      · exact congrArg χ (sheet_outward_half _ true)
      · exact congrArg χ (sheet_outward_half _ false)
    · rw [halfArc_left F _ _ _ _ _ hR hρ hg]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_product, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n' _ => ?_
      rw [← mul_assoc, hs, hs]
      rfl

end FurtherTheory.GraphHQFT

end
