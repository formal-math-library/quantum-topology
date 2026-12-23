/-
The operator of a label in the lines of a cut of the torus.
-/
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.Cancel
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.Circles
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.DoubleLabels
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.MeridianRank
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.ParallelCut
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.ZigzagEntry

/-!
# The zigzag

Two points are made in a disc of the sphere with a point of the unit label.  The sphere is cut at
the equator, its halves change places, and the two points are read in the same disc.

## Main result

* `LevelVacua.exists_shift_eq_smul`: up to factors of the labels the result is the dimension of the
  space of one half.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface BordismB.SphereTorus
open FarTopology.ConformalBlocks
open ModularFunctor (LabelSet)
open scoped TensorProduct

namespace LevelVacua

/-- A cut of a marked sphere along a disc, onto the sphere with two points of the disc. -/
theorem exists_isDiscCut (κ : CapModel) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    {M M₁ M₂ : Finset ℝ} (hM : ∀ t ∈ M, 0 ≤ t ∧ t ≤ 1 ∧ t ∉ Set.Ioo a b)
    (h₁ : M₁ = insert ((a + b) / 2) M) (h₂ : M₂ = M ∪ {(3 * a + b) / 4, (a + 3 * b) / 4}) :
    ∃ (p : (meridianSphere M₁).points) (k : _)
      (H : ((meridianSphere M₁).union (κ.sphere innerPair)).Glueing (sumInl _ _ p)
        (sumInr _ _ (κ.point innerPair)) k (meridianSphere M₂)), IsDiscCut κ a b 1 H := by
  obtain ⟨φ, hφ⟩ := exists_meridianDisc (L := 1) ha hab hb one_pos hM
  have hp : sphPt !₂[(a + b) / 2, 1 / 2] ∈ (meridianSphere M₁).points :=
    mem_points_meridianSphere.2 (Or.inr ⟨_, h₁ ▸ Finset.mem_insert_self _ _, rfl⟩)
  obtain ⟨k, H, hH, hs⟩ := exists_meridianSphereGlueing κ ha hab hb one_pos hφ
    (fun _ => norm_lt_of_mem_innerPair) h₁ (h₂.trans (by rw [image_innerPair])) (p := ⟨_, hp⟩) rfl
  exact ⟨⟨_, hp⟩, k, H, rfl, M, φ, hφ, hH, hs⟩

variable {Λ : Type} [LabelSet Λ] [Finite Λ] (V : BordismB.ModularFunctor Λ)

/-- (ZIG) **The operator of a label in the lines of the cut.** -/
theorem exists_shift_eq_smul (hV : HasSymmetricUnion V) (κ : CapModel)
    {p : (meridianSphere {1 / 2}).points} (hp : p.1 = sphPt !₂[1 / 2, 1 / 2]) {c : _}
    {G : ((meridianSphere {1 / 2}).union (meridianSphere {1 / 2})).Glueing
      (sumInl _ _ (northPoint 0 _ _)) (sumInr _ _ (southPoint 0 _ _)) c
      (meridianSphere {1 / 4, 3 / 4})}
    (hG : IsParallelCut (1 / 2) G) {d : _}
    {H : ((meridianSphere {1 / 2}).union (κ.sphere innerPair)).Glueing (sumInl _ _ p)
      (sumInr _ _ (κ.point innerPair)) d (meridianSphere {1 / 4, 3 / 4})}
    (hH : IsDiscCut κ 0 1 1 H)
    {b : ∀ x, V.obj (meridianLabeled {1 / 2} x (fun _ => LabelSet.one) (LabelSet.dual x))}
    (hb : ∀ x, b x ≠ 0) {l l' : Λ → (κ.sphere innerPair).points → Λ}
    (t : ∀ a, V.obj (Labeled.mk _ (l a))) (τ : ∀ a, Module.Dual ℂ (V.obj (Labeled.mk _ (l' a)))) :
    ∃ f g h : Λ → ℂ, (∀ x, g x ≠ 0) ∧ (∀ x, h x ≠ 0) ∧
      ∀ (a x y : Λ) (m m' : (meridianSphere {1 / 4, 3 / 4}).points → Λ)
        (h₁ : IsPairLabelling
          (A := meridianLabeled {1 / 2} x (fun _ => LabelSet.one) (LabelSet.dual x))
          (B := Labeled.mk _ (l a)) (Z := Labeled.mk _ m) H)
        (h₂ : IsPairLabelling (A := meridianLabeled {1 / 2} y (fun _ => a) (LabelSet.dual x))
          (B := meridianLabeled {1 / 2} x (fun _ => LabelSet.dual a) (LabelSet.dual y))
          (Z := Labeled.mk _ m) G)
        (h₃ : IsPairLabelling
          (A := meridianLabeled {1 / 2} x (fun _ => LabelSet.dual a) (LabelSet.dual y))
          (B := meridianLabeled {1 / 2} y (fun _ => a) (LabelSet.dual x))
          (Z := Labeled.mk _ m') G)
        (h₄ : IsPairLabelling
          (A := meridianLabeled {1 / 2} y (fun _ => LabelSet.one) (LabelSet.dual y))
          (B := Labeled.mk _ (l' a)) (Z := Labeled.mk _ m') H),
        TensorProduct.rid ℂ _ ((τ a).lTensor _ (pairComponent V h₄ (pairEmbedding V h₃
          (TensorProduct.comm ℂ _ _ (pairComponent V h₂ (pairEmbedding V h₁ (b x ⊗ₜ t a))))))) =
          (f a * h y * g x * Module.finrank ℂ
            (V.obj (meridianLabeled {1 / 2} y (fun _ => a) (LabelSet.dual x)))) • b y := by
  -- the cuts of the sphere with three points between the poles
  have hM (t : ℝ) (ht : t ∈ ({1 / 2} : Finset ℝ)) : 0 < t ∧ t < 1 := by
    rw [Finset.mem_singleton.1 ht]
    norm_num
  have hM' (t : ℝ) (ht : t ∈ ({1 / 4, 3 / 4} : Finset ℝ)) : 0 < t ∧ t < 1 := by
    rcases Finset.mem_insert.1 ht with rfl | ht
    · norm_num
    · rw [Finset.mem_singleton.1 ht]
      norm_num
  obtain ⟨k₁, G₁, hG₁⟩ := exists_isParallelCut (c := 1 / 3) (M := {1 / 6, 2 / 3}) (by norm_num)
    (by norm_num) hM hM fun t => by norm_num [or_comm]
  obtain ⟨k₂, G₂, hG₂⟩ := exists_isParallelCut (c := 2 / 3) (M := {1 / 3, 5 / 6}) (by norm_num)
    (by norm_num) hM hM fun t => by norm_num [or_comm]
  obtain ⟨k₃, K₁, hK₁⟩ := exists_isParallelCut (c := 1 / 3) (M := {1 / 6, 1 / 2, 5 / 6})
    (by norm_num) (by norm_num) hM' hM fun t => by norm_num; tauto
  obtain ⟨k₄, K₂, hK₂⟩ := exists_isParallelCut (c := 2 / 3) (M := {1 / 6, 1 / 2, 5 / 6})
    (by norm_num) (by norm_num) hM hM' fun t => by norm_num; tauto
  obtain ⟨q₁, d₁, H₁, hH₁⟩ := exists_isDiscCut κ (a := 1 / 3) (b := 1) (M := {1 / 6})
    (M₁ := {1 / 6, 2 / 3}) (M₂ := {1 / 6, 1 / 2, 5 / 6}) (by norm_num) (by norm_num) le_rfl
    (by simp; norm_num) (by norm_num [Finset.pair_comm]) (by ext t; norm_num; tauto)
  obtain ⟨q₂, d₂, H₂, hH₂⟩ := exists_isDiscCut κ (a := 0) (b := 2 / 3) (M := {5 / 6})
    (M₁ := {1 / 3, 5 / 6}) (M₂ := {1 / 6, 1 / 2, 5 / 6}) le_rfl (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by ext t; norm_num; tauto)
  obtain ⟨f, g, h, hg, hh, key⟩ := exists_cancel_eq_smul V hV hG₁ hH₁ hH₂ hG₂ hb t τ
  refine ⟨f, g, h, hg, hh, fun a x y m m' h₁ h₂ h₃ h₄ => ?_⟩
  -- the collapses commute
  have hHN : H.collapse north = Sum.inl north := by
    have e := hH.collapse_eq (t := 0) (s := 0) le_rfl one_pos le_rfl le_rfl zero_le_one (by simp)
    rwa [sphPt_of_fst_eq_zero (z := !₂[0, 0]) rfl] at e
  have hHS : H.collapse south = Sum.inl south := by
    have e := hH.collapse_eq (t := 1) (s := 0) le_rfl one_pos le_rfl zero_le_one le_rfl (by simp)
    rwa [sphPt_of_fst_eq_one (z := !₂[1, 0]) rfl] at e
  have hGN := hG.collapse_north (by norm_num)
  have hGS := hG.collapse_south (by norm_num)
  have hq₁ : G₁.collapse q₁ = Sum.inl p.1 := by
    have e := hG₁.1 ((1 / 3 + 1) / 2) (1 / 2) (by norm_num) (by norm_num)
    rw [show ((1 / 3 + 1) / 2 - 1 / 3) / (1 - 1 / 3) = (1 / 2 : ℝ) by norm_num] at e
    exact (congrArg G₁.collapse hH₁.1).trans (e.trans (congrArg Sum.inl hp).symm)
  have hq₂ : G₂.collapse q₂ = Sum.inr p.1 := by
    have e := hG₂.2.1 ((0 + 2 / 3) / 2) (1 / 2) (by norm_num) (by norm_num)
    rw [show (0 + 2 / 3) / 2 / (2 / 3) = (1 / 2 : ℝ) by norm_num] at e
    exact (congrArg G₂.collapse hH₂.1).trans (e.trans (congrArg Sum.inr hp).symm)
  have hc₁ := IsDiscCut.collapse_beyond (H' := H₁) hH (by convert hH₁ using 1 <;> norm_num) hG₁ hK₁
    (by norm_num) (by norm_num) le_rfl one_pos le_rfl
  have hc₂ := IsDiscCut.collapse_before (H' := H₂) hH (by convert hH₂ using 1 <;> norm_num) hG₂ hK₂
    (by norm_num) (by norm_num) le_rfl one_pos le_rfl
  have hc₃ := IsParallelCut.collapse_comm (G := G) (H := G) (c := 1 / 3) (c' := 2 / 3) (by norm_num)
    (by norm_num) (by norm_num) (by convert hG using 1; norm_num) (by convert hG using 1; norm_num)
    hK₂ hK₁
  -- the labels
  obtain ⟨m₁, g₁⟩ := exists_isPairLabelling_of_glueing
    (A := meridianLabeled {1 / 2} x (fun _ => LabelSet.one) (LabelSet.dual x))
    (B := meridianLabeled {1 / 2} y (fun _ => a) (LabelSet.dual x)) G₁
    (h₃.label_right.trans (congrArg LabelSet.dual
      ((h₂.label_eq (northPoint 0 _ _) (sumInr _ _ (northPoint 0 _ _)) hGN).symm.trans
        (h₁.label_eq (northPoint 0 _ _) (sumInl _ _ (northPoint 0 _ _)) hHN))))
  obtain ⟨n, k⟩ := exists_isPairLabelling_of_glueing (A := Labeled.mk _ m₁)
    (B := Labeled.mk _ (l a)) H₁ (h₁.label_right.trans (congrArg LabelSet.dual
      (g₁.label_eq q₁ (sumInl _ _ p) hq₁).symm))
  have hs₁ (y : (meridianSphere {1 / 6, 1 / 2, 5 / 6}).points) :
      H₁.collapse y ∉ Sum.inl '' Set.range G₁.seam := fun ⟨w, hw, he⟩ =>
    ((G₁.mem_points_iff w).1 (Finset.inl_mem_disjSum.1
      (he ▸ ((H₁.mem_points_iff y).1 y.2).2))).1 hw
  have hs₂ (y : (meridianSphere {1 / 6, 1 / 2, 5 / 6}).points) := ((K₂.mem_points_iff y).1 y.2).1
  have k₁ : IsPairLabelling (A := Labeled.mk _ m)
      (B := meridianLabeled {1 / 2} y (fun _ => a) (LabelSet.dual x)) (Z := Labeled.mk _ n) K₁ :=
    g₁.rightComm h₁ k hHN fun y => hc₁ y.1 (hs₁ y)
  have k₂ : IsPairLabelling (A := meridianLabeled {1 / 2} y (fun _ => a) (LabelSet.dual x))
      (B := Labeled.mk _ m') (Z := Labeled.mk _ n) K₂ :=
    h₂.assoc h₃ k₁ hGS fun y => hc₃ y.1 ((K₁.mem_points_iff y.1).1 y.2).1 (hs₂ y)
  obtain ⟨m₂, g₂⟩ := exists_isPairLabelling_of_glueing
    (A := meridianLabeled {1 / 2} y (fun _ => a) (LabelSet.dual x))
    (B := meridianLabeled {1 / 2} y (fun _ => LabelSet.one) (LabelSet.dual y)) G₂
    ((h₄.label_eq (southPoint 0 _ _) (sumInl _ _ (southPoint 0 _ _)) hHS).symm.trans k₂.label_right)
  have k' : IsPairLabelling (A := Labeled.mk _ m₂) (B := Labeled.mk _ (l' a))
      (Z := Labeled.mk _ n) H₂ :=
    g₂.assoc_symm h₄ k₂ hq₂ fun y => hc₂ y.1 (hs₂ y)
  -- the space of the result is a line
  have hline (w : V.obj (meridianLabeled {1 / 2} y (fun _ => LabelSet.one) (LabelSet.dual y))) :
      ∃ z : ℂ, w = z • b y := by
    classical
    cases nonempty_fintype Λ
    exact ((finrank_eq_one_iff_of_nonzero' (b y) (hb y)).1 ((finrank_meridianLabeled V _ _ _).trans
      ((sphereRank_three_unit V _ 2 rfl).trans (if_pos (LabelSet.dual_dual y).symm))) w).imp
        fun _ => Eq.symm
  refine TensorProduct.apply_comm_eq_smul (pairComponent V h₂ (pairEmbedding V h₁ (b x ⊗ₜ t a)))
    (((TensorProduct.rid ℂ _).toLinearMap ∘ₗ (τ a).lTensor _) ∘ₗ pairComponent V h₄ ∘ₗ
      pairEmbedding V h₃) hline (hb y) fun u => ?_
  have hcoh (x a y : Λ) : Subsingleton (AlgebraicTopology.singularCohomologyB ℤ
      (meridianLabeled {1 / 2} x (fun _ => a) y).toMarkedSurface.surface.carrier ℤ 1) :=
    subsingleton_cohomology_meridianSphere _ (meridianLabeled {1 / 2} x (fun _ => a) y).label
  have : Subsingleton (AlgebraicTopology.singularCohomologyB ℤ
      (Labeled.mk (κ.sphere innerPair) (l a)).toMarkedSurface.surface.carrier ℤ 1) :=
    AlgebraicTopology.subsingleton_singularCohomology_one_sphere ℤ ℤ le_rfl
  have e₁ := pairComponent_pairEmbedding_assoc_symm h₂ h₃ k₂ k₁ hGN hGS hc₃ V
    (pairEmbedding V h₁ (b x ⊗ₜ t a)) u
  have e₂ := pairComponent_assoc_of_collapse g₂ h₄ k₂ k' hq₂ hHS (fun y _ => hc₂ y) V
    (pairEmbedding V k₁ (pairEmbedding V h₁ (b x ⊗ₜ t a) ⊗ₜ u))
  have e₃ := pairEmbedding_rightComm g₁ h₁ k₁ k hq₁ hHN (fun y _ => hc₁ y) V hV (b x) u (t a)
  have e₄ := key a x y m₁ n m₂ g₁ k k' g₂ u
  have e₅ := TensorProduct.lTensor_rid_assoc (τ a) (pairComponent V g₂)
    (pairComponent V k' (pairEmbedding V k₁ (pairEmbedding V h₁ (b x ⊗ₜ t a) ⊗ₜ u)))
  have e₆ : pairComponent V g₂ (TensorProduct.rid ℂ _ ((τ a).lTensor _
      (pairComponent V k' (pairEmbedding V k₁ (pairEmbedding V h₁ (b x ⊗ₜ t a) ⊗ₜ u))))) =
      (f a * h y * g x) • u ⊗ₜ b y := by
    rw [← e₃]
    exact (congrArg (pairComponent V g₂) e₄).trans ((map_smul _ _ _).trans
      (congrArg _ (pairComponent_pairEmbedding g₂ _)))
  refine Eq.trans ?_ (e₅.trans e₆)
  refine (LinearMap.lTensor_comp_apply _ _ _ _).trans (congrArg _ ?_)
  exact (LinearMap.lTensor_comp_apply _ _ _ _).trans ((congrArg _ e₁.symm).trans e₂.symm)

end LevelVacua
