import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.FlagMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.LevelSteps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.MiddleSupports

/-!
# Maps to the pieces of neighbouring levels on a stratum, for all twists

Let all letters of a coloured diagram have the sign `-1`, and let the square block of one of them
have constant rank `r` on a locally closed substack. Consider the maps from a shift of a sheaf on it
to the pieces of the weight filtration for the levels `n + 1` and `n` of this letter. Their inverse
images where all strands are divided satisfy two equations. The coefficients are powers of the Chern
class of the column that is moved.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_pullMaps_flagsToLevel_eq`: the maps for the level `n + 1` are
  sums of products of those for the level `n`. The large powers determine them.
* `FurtherNotions.WebsterWilliamson.exists_mulMaps_pullMaps_flagsToLevel_eq`: the products of the maps
  for the level `n` are sums of products of those for the level `n + 1`, up to powers below `r`.
-/

universe w

open CategoryTheory DerivedCategory WebsterWilliamson QuotientStack Web
open StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

open ClosedOver

variable {N : ℕ} {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) [IsAlgClosed F] {W : Web N}
  {ι : Type} {m : ι → ℕ} {κ : ∀ t, W.Corner (m t)}
  (hκ : Function.Injective fun t ↦ W.right (κ t).vertex) {A B : ι → ℕ} {t : ι} {n : Fin (m t)}

section Middle

variable (hs : ∀ i j, W.edge (W.right (κ t).vertex) ((κ t).col i) =
    W.edge (W.right (κ t).vertex) ((κ t).col j)) (h : IsStep (-1) t n A B)
  {U V : OpenPart (W.stack k)} {r : ℕ}
  (hr : ∀ (L : Type) [Field L] [Algebra k L] (x : (W.stack k).Points L), x ∈ V.1 L → x ∉ U.1 L →
    (matrixStack.points L (((κ t).map k).onPoints x)).rank = r)
  {X : Sheaf (etaleTopology (W.stack k) F) (ModuleCat.{0} ℤ_[ℓ])}
  (hX : stratumSheaves F ℤ_[ℓ] U V X) {i : ℤ}

include hs hr hX

/-- The maps to the direct image over both levels are sums of products of inverse images with powers
of the Chern class. For the smaller level, the powers below the rank are enough. -/
theorem exists_sum_pullMaps_eq (v : Maps F ℓ (((Plus.singleFunctor _ 0).obj X)⟦i⟧)
      (levelCorrespondence (k := k) hκ h).middle) :
    ∃ (w : Fin (n + 1) → Maps F ℓ (((Plus.singleFunctor _ 0).obj X)⟦i⟧) (kernelOver k hκ (-1) A))
      (w' : Fin r → Maps F ℓ (((Plus.singleFunctor _ 0).obj X)⟦i⟧) (kernelOver k hκ (-1) B)),
      v = ∑ e : Fin (n + 1), mulMaps c (levelCorrespondence hκ h).character e
            ((levelCorrespondence hκ h).left.pullMaps (w e)) +
          ∑ e : Fin r, mulMaps c (levelCorrespondence hκ h).character e
            ((levelCorrespondence hκ h).right.pullMaps (w' e)) := by
  obtain ⟨w, hw⟩ := exists_hom_family (X := ((Plus.singleFunctor _ 0).obj X)⟦i⟧)
    (Y := Sum.elim (fun _ : Fin (n + 1) ↦ (kernelOver k hκ (-1) A).image F ℓ)
      fun _ : Fin r ↦ (kernelOver k hκ (-1) B).image F ℓ)
    (Sum.elim (fun e ↦ ((e : ℕ) : ℤ)) fun e ↦ ((e : ℕ) : ℤ))
    (p := fun b w ↦ v b = ∑ e, (w (.inl e) ≫ (levelCorrespondence (k := k) hκ h).left.pull F ℓ _) ≫
          mulPow c (levelCorrespondence hκ h).character (sub_add_cancel b ((e : ℕ) : ℤ)) +
        ∑ e, (w (.inr e) ≫ (levelCorrespondence (k := k) hκ h).right.pull F ℓ _) ≫
          mulPow c (levelCorrespondence hκ h).character (sub_add_cancel b ((e : ℕ) : ℤ)))
    fun b ↦ by
      obtain ⟨x, hx⟩ := (bijective_levelCorrespondence c hκ hs h hr hX
        (s := fun e ↦ b - ((e : ℕ) : ℤ)) (fun e ↦ sub_add_cancel b _)
        (s' := fun e ↦ b - ((e : ℕ) : ℤ)) (fun e ↦ sub_add_cancel b _) i).2 (v b)
      exact ⟨Sum.rec x.1 x.2, hx.symm.trans <| congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun e _ ↦ (Category.assoc _ _ _).symm)
        (Finset.sum_congr rfl fun e _ ↦ (Category.assoc _ _ _).symm)⟩
  refine ⟨fun e ↦ w (.inl e), fun e ↦ w (.inr e), funext fun b ↦ (hw b).trans ?_⟩
  rw [Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
  rfl

/-- The maps to the piece of the larger level are zero, if their inverse images have only powers
below the rank over the smaller level. -/
theorem eq_zero_of_left_pullMaps_eq_sum {d : ℕ}
    {a : Fin d → Maps F ℓ (((Plus.singleFunctor _ 0).obj X)⟦i⟧) (kernelOver k hκ (-1) B)}
    (ha : ∀ e : Fin d, r ≤ e → a e = 0)
    {u : Maps F ℓ (((Plus.singleFunctor _ 0).obj X)⟦i⟧) (kernelOver k hκ (-1) A)}
    (hu : (levelCorrespondence hκ h).left.pullMaps u =
      ∑ e : Fin d, mulMaps c (levelCorrespondence hκ h).character e
        ((levelCorrespondence hκ h).right.pullMaps (a e))) : u = 0 := funext fun b ↦
  eq_zero_of_left_pull_eq_sum c hκ hs h hr hX (s := fun e ↦ b - ((e : ℕ) : ℤ))
    (fun _ ↦ sub_add_cancel b _) (a := fun e ↦ a e _) (fun e he ↦ congrFun (ha e he) _)
    ((congrFun hu b).trans ((Finset.sum_apply _ _ _).trans
      (Finset.sum_congr rfl fun _ _ ↦ (mulMaps_apply c _ _ (sub_add_cancel b _)).trans
        (Category.assoc _ _ _))))

end Middle

variable [DecidableEq ι] [Finite W.Vertex] [Finite W.Edge]
  (hs : ∀ t i j, W.edge (W.right (κ t).vertex) ((κ t).col i) =
    W.edge (W.right (κ t).vertex) ((κ t).col j))
  {U V : OpenPart (W.stack k)} {r : ℕ}
  (hr : ∀ (L : Type) [Field L] [Algebra k L] (x : (W.stack k).Points L), x ∈ V.1 L → x ∉ U.1 L →
    (matrixStack.points L (((κ t).map k).onPoints x)).rank = r)
  {X : Sheaf (etaleTopology (W.stack k) F) (ModuleCat.{0} ℤ_[ℓ])}
  (hX : stratumSheaves F ℤ_[ℓ] U V X) {i : ℤ}

include hs hr hX

omit [Finite W.Vertex] [Finite W.Edge] in
/-- The products of the maps for the level `n` are sums of products of maps for the level `n + 1`,
up to powers below the rank. -/
theorem exists_mulMaps_pullMaps_flagsToLevel_eq (d : ℕ)
    (y : Maps F ℓ (((Plus.singleFunctor _ 0).obj X)⟦i⟧)
      (kernelOver k hκ (-1) (Function.update A t n))) :
    ∃ (w : Fin (n + 1) → Maps F ℓ (((Plus.singleFunctor _ 0).obj X)⟦i⟧)
        (kernelOver k hκ (-1) (Function.update A t (n + 1))))
      (v : Fin r → Maps F ℓ (((Plus.singleFunctor _ 0).obj X)⟦i⟧)
        (kernelOver k hκ (-1) (Function.update A t n))),
      mulMaps c (P := flagsOver W k) (columnCharacter κ n k) d
          ((flagsToLevel hκ fun _ ↦ rfl).pullMaps y) =
        ∑ e : Fin (n + 1), mulMaps c (P := flagsOver W k) (columnCharacter κ n k) e
            ((flagsToLevel hκ fun _ ↦ rfl).pullMaps (w e)) +
          ∑ e : Fin r, mulMaps c (P := flagsOver W k) (columnCharacter κ n k) e
            ((flagsToLevel hκ fun _ ↦ rfl).pullMaps (v e)) := by
  have h := isStep_update (σ := -1) rfl A n
  obtain ⟨w, v, hw⟩ := exists_sum_pullMaps_eq c hκ (hs t) h hr hX
    (mulMaps c (levelCorrespondence hκ h).character d ((levelCorrespondence hκ h).right.pullMaps y))
  refine ⟨w, v, ?_⟩
  have hl := left_comp_flagsToCorrespondence (k := k) hκ (fun _ ↦ rfl) h
  have hr := right_comp_flagsToCorrespondence (k := k) hκ (fun _ ↦ rfl) h
  replace hw := congrArg (flagsToCorrespondence hκ (fun _ ↦ rfl) h).pullMaps hw
  rw [map_add, map_sum, map_sum, pullMaps_mulMaps_pullMaps hr rfl] at hw
  refine hw.trans (congrArg₂ (· + ·) ?_ ?_)
  · exact Finset.sum_congr rfl fun e _ ↦ pullMaps_mulMaps_pullMaps hl rfl _ _
  · exact Finset.sum_congr rfl fun e _ ↦ pullMaps_mulMaps_pullMaps hr rfl _ _

/-- The maps for the level `n + 1` are sums of products of maps for the level `n`. The last
coefficient is the composite with the map of the letter. The map is zero, if there are only powers
below the rank. -/
theorem exists_pullMaps_flagsToLevel_eq (hN : ClosedBaseChange N k F ℓ)
    (u : Maps F ℓ (((Plus.singleFunctor _ 0).obj X)⟦i⟧)
      (kernelOver k hκ (-1) (Function.update A t (n + 1)))) :
    ∃ a : Fin (m t - n) → Maps F ℓ (((Plus.singleFunctor _ 0).obj X)⟦i⟧)
        (kernelOver k hκ (-1) (Function.update A t n)),
      (flagsToLevel hκ fun _ ↦ rfl).pullMaps u =
        ∑ e : Fin (m t - n), mulMaps c (P := flagsOver W k) (columnCharacter κ n k) e
          ((flagsToLevel hκ fun _ ↦ rfl).pullMaps (a e)) ∧
      (∀ e : Fin (m t - n), (e : ℕ) + n + 1 = m t → a e = levelStep c hκ hs hN rfl _ A n u) ∧
        ((∀ e : Fin (m t - n), r ≤ e → a e = 0) → u = 0) := by
  have h := isStep_update (σ := -1) rfl A n
  obtain ⟨a, ha, ha'⟩ := Correspondence.exists_coefficients
    (isSplit_right_levelCorrespondence c hκ (stepDegree_eq n) (hs t) hN h) u
  have hl := left_comp_flagsToCorrespondence (k := k) hκ (fun _ ↦ rfl) h
  have hr' := right_comp_flagsToCorrespondence (k := k) hκ (fun _ ↦ rfl) h
  have hn := ((stepDegree_eq (σ := -1) n).resolve_left fun h ↦ by simp at h).2
  rw [show m t - n = stepDegree (-1) n + 1 by lia]
  refine ⟨a, ?_, fun e he ↦ funext fun b ↦ ?_, fun h₀ ↦
    eq_zero_of_left_pullMaps_eq_sum c hκ (hs t) h hr hX h₀ ha⟩
  · rw [← Hom.pullMaps_pullMaps _ _ hl, ha, map_sum]
    exact Finset.sum_congr rfl fun e _ ↦ pullMaps_mulMaps_pullMaps hr' rfl _ _
  · rw [levelStep_apply c hκ hs hN rfl rfl u, show e = Fin.last _ from Fin.ext (by simp; lia)]
    exact ha' rfl

end FurtherNotions.WebsterWilliamson
