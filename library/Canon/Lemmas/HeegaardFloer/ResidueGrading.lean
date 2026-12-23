/-
The grading of Heegaard Floer homology modulo the indeterminacy.
-/
import Canon.Lemmas.HeegaardFloer.PolynomialHomology
import Mathlib.Data.ZMod.Basic

/-!
# Floer homology is graded modulo the indeterminacy

The homology of a differential that is homogeneous for a grading of the basis is the direct sum of
the classes of the homogeneous cycles.  In particular the Floer homology of a diagram is graded by
the integers modulo the indeterminacy `d` of its relative grading.

## Main results

* `HeegaardFloer.PolynomialHomology.iSupIndep_and_iSup_eq_top`: the direct sum decomposition of the
  homology.
* `HeegaardFloer.AnalyticDiagram.iSupIndep_homologyDegree_and_iSup_eq_top`: the grading of Floer
  homology by `ℤ/d`.
-/

noncomputable section

namespace HeegaardFloer

namespace PolynomialHomology

variable {R : Type*} [CommRing R] {B A : Type*} [AddGroup A] {U δ : Module.End R (B →₀ R)}
  {p : B → A} {c : A}

open Classical in
/-- An endomorphism of degree `c` carries the part of degree `κ` to the part of degree `κ + c`. -/
theorem apply_filter (hδ : ∀ b, δ (Finsupp.single b 1) ∈
      Finsupp.supported R R {b' | p b' = p b + c}) (κ : A) (v : B →₀ R) :
    δ (v.filter fun b => p b = κ) = (δ v).filter fun b => p b = κ + c := by
  induction v using Finsupp.induction_linear with
  | zero => rw [Finsupp.filter_zero, map_zero, Finsupp.filter_zero]
  | add v w hv hw => simp only [Finsupp.filter_add, map_add, hv, hw]
  | single b r =>
    have hb : δ (Finsupp.single b r) ∈ Finsupp.supported R R {b' | p b' = p b + c} := by
      rw [← Finsupp.smul_single_one, map_smul]
      exact Submodule.smul_mem _ r (hδ b)
    rw [Finsupp.mem_supported'] at hb
    by_cases h : p b = κ
    · rw [Finsupp.filter_single_of_pos (fun b => p b = κ) h, eq_comm, Finsupp.filter_eq_self_iff]
      exact fun x hx => by_contra fun hne => hx (hb x fun e => hne (h ▸ e))
    · rw [Finsupp.filter_single_of_neg (fun b => p b = κ) h, map_zero, eq_comm,
        Finsupp.filter_eq_zero_iff]
      exact fun x hx => hb x fun e => h (add_right_cancel (e.symm.trans hx))

open Classical in
/-- **The homology of a homogeneous differential is graded**: it is the direct sum of the classes of
the cycles of the degrees `κ`. -/
theorem iSupIndep_and_iSup_eq_top (h : Commute U δ)
    (hδ : ∀ b, δ (Finsupp.single b 1) ∈ Finsupp.supported R R {b' | p b' = p b + c}) {gr : B → ℤ}
    {q : A → ℤ} (hq : ∀ b κ, gr b = q κ ↔ p b = κ) :
    iSupIndep (fun κ => homologyPiece U δ gr (q κ)) ∧ ⨆ κ, homologyPiece U δ gr (q κ) = ⊤ := by
  refine ⟨fun κ => AddSubgroup.disjoint_def.2 fun {x} hx hx' => ?_, eq_top_iff.2 fun x _ => ?_⟩
  · obtain ⟨v, hv, hvs, rfl⟩ := exists_of_mem_piece h hx
    have hle : (⨆ (j) (_ : j ≠ κ), homologyPiece U δ gr (q j)) ≤
        homologyPiece U δ (fun b => if p b = κ then 0 else 1) 1 :=
      iSup₂_le fun j hj => AddSubgroup.closure_mono fun _ ⟨w, hw, e⟩ =>
        ⟨w, Finsupp.supported_mono (fun b hb => if_neg fun e' =>
          hj (((hq b j).1 hb).symm.trans e')) hw, e⟩
    obtain ⟨w, hw, hws, hwv⟩ := exists_of_mem_piece h (hle hx')
    have hvw : δ (v - w) = 0 := by rw [map_sub, hv, hw, sub_zero]
    obtain ⟨u, hu⟩ := (cycleClass_eq_zero h (hv := hvw)).1
      (show cycleClass h v hv - cycleClass h w hw = 0 from sub_eq_zero.2 hwv.symm)
    refine (cycleClass_eq_zero h).2 ⟨u.filter fun b => p b = κ - c, ?_⟩
    rw [apply_filter hδ, sub_add_cancel, hu]
    rw [Finsupp.mem_supported'] at hvs hws
    ext b
    by_cases hb : p b = κ
    · rw [Finsupp.filter_apply_pos (fun b => p b = κ) _ hb, Finsupp.sub_apply,
        hws b (by simp [hb]), sub_zero]
    · rw [Finsupp.filter_apply_neg (fun b => p b = κ) _ hb,
        hvs b fun e => hb ((hq b κ).1 e)]
  · obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq h x
    suffices ∀ (s : Finset A) (v : B →₀ R) (hv : δ v = 0), (∀ b, v b ≠ 0 → p b ∈ s) →
        cycleClass h v hv ∈ ⨆ κ, homologyPiece U δ gr (q κ) from
      this (v.support.image p) v hv fun b hb =>
        Finset.mem_image_of_mem p (Finsupp.mem_support_iff.2 hb)
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro v hv hs
      rw [(cycleClass_eq_zero h).2]
      · exact zero_mem _
      · rw [show v = 0 from Finsupp.ext fun b => by_contra fun hb => by simpa using hs b hb]
        exact zero_mem _
    | insert κ s _ ih =>
      intro v hv hs
      have h1 : δ (v.filter fun b => p b = κ) = 0 := by
        rw [apply_filter hδ, hv, Finsupp.filter_zero]
      have e := Finsupp.filter_add_filter_not v fun b => p b = κ
      have h2 : δ (v.filter fun b => ¬ p b = κ) = 0 := by
        rwa [← e, map_add, h1, zero_add] at hv
      have h3 : δ ((v.filter fun b => p b = κ) + v.filter fun b => ¬ p b = κ) = 0 := by rwa [e]
      rw [cycleClass_eq h (hw := h3) (by rw [e, sub_self]; exact zero_mem _)]
      refine add_mem (a := cycleClass h _ h1) (b := cycleClass h _ h2)
        (AddSubgroup.mem_iSup_of_mem κ (cycleClass_mem_piece h ?_)) (ih _ h2 fun b hb => ?_)
      · rw [Finsupp.mem_supported']
        exact fun b hb => Finsupp.filter_apply_neg (fun b => p b = κ) v fun e' =>
          hb ((hq b κ).2 e')
      · have hbκ : ¬ p b = κ := fun e' =>
          hb (Finsupp.filter_apply_neg (fun b => ¬ p b = κ) v (not_not.2 e'))
        rw [Finsupp.filter_apply_pos (fun b => ¬ p b = κ) v hbκ] at hb
        exact (Finset.mem_insert.1 (hs b hb)).resolve_left hbκ

end PolynomialHomology

namespace AnalyticDiagram

open scoped Manifold ContDiff

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o)

/-- **Floer homology is graded modulo the indeterminacy** `d` of the relative grading: where the
differential commutes with `U`, the homology is the direct sum of its parts of the degrees in
`ℤ/d`. -/
theorem iSupIndep_homologyDegree_and_iSup_eq_top {G : Set D.Generator}
    (M : {M : D.Generator → ℤ // D.IsRelativeGrading G M}) (J : D.StructurePath) (f : Flavour)
    (h : Commute (lowerLevel (ZMod 2) G f.levels)
      (levelDifferential (fun x y : G => levelCount SymmetricProductSpace.mk (Set.range ∘ D.lower)
        (Set.range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct) (y.1 : D.SymProduct)) f.levels)) :
    iSupIndep (fun κ : ZMod (D.gradingIndeterminacy G) => D.homologyDegree J f G M κ.cast) ∧
      ⨆ κ : ZMod (D.gradingIndeterminacy G), D.homologyDegree J f G M κ.cast = ⊤ := by
  refine PolynomialHomology.iSupIndep_and_iSup_eq_top (c := -1)
    (p := fun p => ((levelDegree (fun x : G => M.1 x) p : ℤ) : ZMod (D.gradingIndeterminacy G)))
    h (fun p => ?_) fun p κ => ?_
  · simp only [levelDifferential, Finsupp.linearCombination_single, one_smul]
    refine finsum_induction _ (zero_mem _) (fun _ _ => add_mem) fun p' => ?_
    by_cases hd : ((levelDegree (fun x : G => M.1 x) p' : ℤ) : ZMod (D.gradingIndeterminacy G)) =
        (levelDegree (fun x : G => M.1 x) p : ℤ) + -1
    · exact Finsupp.single_mem_supported _ _ hd
    · suffices h0 : levelCount SymmetricProductSpace.mk (Set.range ∘ D.lower)
          (Set.range ∘ D.upper) D.basepoint J (p.1.1 : D.SymProduct) (p'.1.1 : D.SymProduct)
          ((p.2 : ℤ) - p'.2) = 0 by
        rw [h0, Finsupp.single_zero]
        exact zero_mem _
      unfold levelCount
      split_ifs with hn
      · rfl
      refine finsum_eq_zero_of_forall_eq_zero fun φ => if_neg ?_
      rintro ⟨hμ, -, hk⟩
      have := (ZMod.intCast_eq_intCast_iff _ _ (D.gradingIndeterminacy G)).2
        (M.2 _ p.1.2 _ p'.1.2 φ 1 _ hμ ((hk _).2 rfl))
      refine hd ?_
      simp only [levelDegree]
      push_cast at this ⊢
      linear_combination -this
  · rw [levelResidue]
    exact (ZMod.intCast_eq_intCast_iff _ _ _).symm.trans (by rw [ZMod.intCast_zmod_cast])

end AnalyticDiagram

end HeegaardFloer
