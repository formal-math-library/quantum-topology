/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.PairSpheres
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.Halves
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.MeridianRank
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.OperatorLines
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.ParallelCut
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.Zigzag

/-!
# The matrices of the operators of the torus

The torus with one point of the unit label, cut along the circle `x₀ = 0`, has one line for each
label.  Up to factors of the labels the operators of the half translation have the fusion matrices
in these lines.

## Main results

* `LevelVacua.exists_basis_of_lines`: a basis of a direct sum of lines.
* `LevelVacua.label_circleGlueing`: the labels of the sphere which is glued onto the torus.
* `LevelVacua.exists_basis_toMatrix_shiftOperator`: **the matrices of the operators.**
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface BordismB.SphereTorus
open FarTopology.ConformalBlocks Manifold
open ModularFunctor (LabelSet)
open scoped TensorProduct DirectSum

namespace LevelVacua

/-- A direct sum of lines has a basis of vectors of the lines. -/
theorem exists_basis_of_lines {ι : Type*} [DecidableEq ι] {W : ι → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)] {E : Type*} [AddCommGroup E] [Module ℂ E]
    (e : E ≃ₗ[ℂ] ⨁ i, W i) (h : ∀ i, Module.finrank ℂ (W i) = 1) {c : ∀ i, W i}
    (hc : ∀ i, c i ≠ 0) : ∃ b : Module.Basis ι ℂ E, ∀ z x, e z x = b.repr z x • c x := by
  let β : ∀ i, Module.Basis Unit ℂ (W i) := fun i =>
    FiniteDimensional.basisSingleton Unit (h i) (c i) (hc i)
  refine ⟨((DFinsupp.basis β).map e.symm).reindex (Equiv.sigmaPUnit ι), fun z x => ?_⟩
  refine ((β x).sum_repr (e z x)).symm.trans ?_
  rw [Fintype.sum_unique, FiniteDimensional.basisSingleton_apply]
  rfl

/-- The labels of the sphere which is glued onto the torus with one point. -/
theorem label_circleGlueing {Λ : Type} [LabelSet Λ] (i) (x a : Λ) :
    (circleGlueing {1 / 2} i).label (fun _ => a) x =
      (meridianLabeled {1 / 2} x (fun _ => a) (LabelSet.dual x)).label := by
  refine funext fun q => label_eq_of_collapse _
    (L := (meridianLabeled {1 / 2} x (fun _ => a) (LabelSet.dual x)).label)
    (meridianLabeled_north _ _ _ _) (meridianLabeled_south _ _ _ _) (fun y z hyz => ?_) q
  have hz := (circleGlueing {1 / 2} i).bijOn_collapse.mapsTo
    (((circleGlueing {1 / 2} i).mem_points_iff y).1 y.2).1
  rw [hyz] at hz
  exact (meridianLabeled_of_ne _ x a _ (fun h => hz (Or.inl (congrArg Subtype.val h)))
    fun h => hz (Or.inr (congrArg Subtype.val h))).symm

variable {Λ : Type} [LabelSet Λ] [Fintype Λ] [DecidableEq Λ] (V : BordismB.ModularFunctor Λ)

/-- **The operators of the torus in the lines of the cut**: up to factors of the labels the
entries are the dimensions for three points. -/
theorem exists_basis_toMatrix_shiftOperator (hV : HasSymmetricUnion V) {κ : CapModel}
    {φ : CapChart (circleTorus ∅)} (hφ : ∀ x, φ.toFun x = FlatTorus.proj (squareChart 0 1 1 x))
    {m : (circleTorus {1 / 2}).points} {c : _}
    {G : ((circleTorus {1 / 2}).union (κ.sphere innerPair)).Glueing (sumInl _ _ m)
      (sumInr _ _ (κ.point innerPair)) c (circleTorus {1 / 4, 3 / 4})}
    (hG : G.collapse = φ.collapse κ) {l l' : Λ → (κ.sphere innerPair).points → Λ}
    {f f' : Λ → ℝ → Λ} (h₁ : ∀ a, f a (1 / 4) = LabelSet.dual a) (h₂ : ∀ a, f a (3 / 4) = a)
    (h₁' : ∀ a, f' a (1 / 4) = a) (h₂' : ∀ a, f' a (3 / 4) = LabelSet.dual a)
    (h : ∀ a, IsPairLabelling (A := circleLabeled {1 / 2} fun _ => LabelSet.one)
      (B := Labeled.mk _ (l a)) (Z := circleLabeled _ (f a)) G)
    (h' : ∀ a, IsPairLabelling (A := circleLabeled {1 / 2} fun _ => LabelSet.one)
      (B := Labeled.mk _ (l' a)) (Z := circleLabeled _ (f' a)) G)
    (t : ∀ a, V.obj (Labeled.mk _ (l a))) (τ : ∀ a, Module.Dual ℂ (V.obj (Labeled.mk _ (l' a)))) :
    ∃ (b : Module.Basis Λ ℂ (V.obj (circleLabeled {1 / 2} fun _ => LabelSet.one)))
      (u v w : Λ → ℂ), (∀ x, v x ≠ 0) ∧ (∀ x, w x ≠ 0) ∧
      (∀ h₀ x ν, ν ≠ x → V.glueIso (circleGlueing {1 / 2} h₀) (fun _ => LabelSet.one) (b x) ν = 0) ∧
      ∀ a x y, LinearMap.toMatrix b b (shiftOperator V (h a) (h' a) ((h₁' a).trans (h₂ a).symm)
        ((h₂' a).trans (h₁ a).symm) (t a) (τ a)) x y = u a * w x * v y * fusionMatrix V a x y := by
  have i : ∀ t ∈ ({1 / 2} : Finset ℝ), 0 < t ∧ t < 1 := by norm_num
  have j : ∀ t ∈ ({1 / 4, 3 / 4} : Finset ℝ), 0 < t ∧ t < 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro t (rfl | rfl) <;> norm_num
  -- the cuts of the sphere along the equator and along the disc
  obtain ⟨k, K, hK⟩ := exists_isParallelCut (c := 1 / 2) (M := {1 / 4, 3 / 4}) (by norm_num)
    (by norm_num) i i fun t => by norm_num [or_comm]
  obtain ⟨ψ, hψ⟩ := exists_meridianDisc (M := ∅) le_rfl one_pos le_rfl one_pos (by simp)
  let p : (meridianSphere {1 / 2}).points := ⟨sphPt !₂[1 / 2, 1 / 2],
    mem_points_meridianSphere.2 (Or.inr ⟨_, Finset.mem_singleton_self _, rfl⟩)⟩
  have hp : p.1 = sphPt !₂[(0 + 1) / 2, 1 / 2] :=
    congrArg (fun t : ℝ => sphPt !₂[t, 1 / 2]) (by norm_num)
  obtain ⟨d, H, hHc, hHs⟩ := exists_meridianSphereGlueing κ (M := ∅) (M₁ := {1 / 2})
    (M₂ := {1 / 4, 3 / 4}) le_rfl one_pos le_rfl one_pos hψ
    (fun x hx => norm_lt_of_mem_innerPair hx) (by norm_num)
    (by rw [image_innerPair]; norm_num) hp
  have hH : IsDiscCut κ 0 1 1 H := ⟨hp, ∅, ψ, hψ, hHc, hHs⟩
  -- the lines of the torus
  let K₁ := circleGlueing {1 / 2} i
  let K₂ := circleGlueing {1 / 4, 3 / 4} j
  have hL (x : Λ) := label_circleGlueing i x LabelSet.one
  have hr (a x y : Λ) : Module.finrank ℂ (V.obj
      (meridianLabeled {1 / 2} x (fun _ => a) (LabelSet.dual y))) = fusionMatrix V a x y := by
    refine (finrank_meridianLabeled V x a _).trans ((sphereRank_comp_perm V _
      (Equiv.addRight 2)).symm.trans (congrArg (sphereRank V) (funext fun j => ?_)))
    fin_cases j <;> rfl
  have hW (x : Λ) : Module.finrank ℂ
      (V.obj (Labeled.mk _ (K₁.label (fun _ => LabelSet.one) x))) = 1 := by
    rw [hL]
    exact (hr LabelSet.one x x).trans (by rw [fusionMatrix_one, Matrix.one_apply_eq])
  have hW' (x : Λ) : ∃ w : V.obj (Labeled.mk _ (K₁.label (fun _ => LabelSet.one) x)), w ≠ 0 := by
    have : Nontrivial (V.obj (Labeled.mk _ (K₁.label (fun _ => LabelSet.one) x))) :=
      Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [hW]; exact one_pos)
    exact exists_ne 0
  choose w hw using hW'
  obtain ⟨b, hb⟩ := exists_basis_of_lines (V.glueIso K₁ fun _ => LabelSet.one) hW hw
  -- the operators in the lines
  have hZ : ∀ (L : Λ → (meridianSphere {1 / 2}).points → Λ) (w : ∀ x, V.obj (Labeled.mk _ (L x)))
      (_ : L = fun x => (meridianLabeled {1 / 2} x (fun _ => LabelSet.one) (LabelSet.dual x)).label)
      (_ : ∀ x, w x ≠ 0), ∃ f g h : Λ → ℂ, (∀ x, g x ≠ 0) ∧ (∀ x, h x ≠ 0) ∧
      ∀ (a x y : Λ) (m m' : (meridianSphere {1 / 4, 3 / 4}).points → Λ)
        (h₁ : IsPairLabelling (A := Labeled.mk _ (L x)) (B := Labeled.mk _ (l a))
          (Z := Labeled.mk _ m) H)
        (h₂ : IsPairLabelling (A := meridianLabeled {1 / 2} y (fun _ => a) (LabelSet.dual x))
          (B := meridianLabeled {1 / 2} x (fun _ => LabelSet.dual a) (LabelSet.dual y))
          (Z := Labeled.mk _ m) K)
        (h₃ : IsPairLabelling
          (A := meridianLabeled {1 / 2} x (fun _ => LabelSet.dual a) (LabelSet.dual y))
          (B := meridianLabeled {1 / 2} y (fun _ => a) (LabelSet.dual x))
          (Z := Labeled.mk _ m') K)
        (h₄ : IsPairLabelling (A := Labeled.mk _ (L y)) (B := Labeled.mk _ (l' a))
          (Z := Labeled.mk _ m') H),
        TensorProduct.rid ℂ _ ((τ a).lTensor _ (pairComponent V h₄ (pairEmbedding V h₃
          (TensorProduct.comm ℂ _ _ (pairComponent V h₂ (pairEmbedding V h₁ (w x ⊗ₜ t a))))))) =
          (f a * h y * g x * fusionMatrix V a y x) • w y := by
    rintro _ w rfl hw
    obtain ⟨f, g, h, hg, hh, H⟩ := exists_shift_eq_smul V hV κ rfl hK hH hw t τ
    exact ⟨f, g, h, hg, hh, fun a x y m m' h₁ h₂ h₃ h₄ => (H a x y m m' h₁ h₂ h₃ h₄).trans
      (congrArg (fun n : ℕ => (f a * h y * g x * (n : ℂ)) • w y) (hr a y x))⟩
  obtain ⟨u, v, w', hv, hw', hZ⟩ := hZ _ w (funext hL) hw
  have hb' (x ν : Λ) (hν : ν ≠ x) : V.glueIso K₁ (fun _ => LabelSet.one) (b x) ν = 0 := by
    rw [hb, b.repr_self, Finsupp.single_eq_of_ne hν, zero_smul]
  refine ⟨b, u, v, w', hv, hw', fun _ => hb', fun a x y => ?_⟩
  have hm : K₁.collapse m = p.1 := by
    obtain ⟨t, ht, hm⟩ := mem_points_circleTorus.1 m.2
    rw [Finset.mem_singleton.1 ht] at hm
    exact (congrArg collapse hm.symm).trans (collapse_proj_of_mem_Ioo (by norm_num)).2
  have hpole (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hz : z = north ∨ z = south) :
      H.collapse z = Sum.inl z := by
    refine (congrFun hHc z).trans (ψ.collapse_of_notMem κ ?_)
    rintro ⟨x, -, h⟩
    have hx := (squareChart_mem one_pos 1 x).1
    have h := (hψ x).symm.trans h
    rcases hz with rfl | rfl
    exacts [sphPt_ne_north hx.1 hx.2 h, sphPt_ne_south hx.1 hx.2 h]
  have hcomm : ∀ y ∉ Set.range G.seam, G.collapse y ∉ Sum.inl '' Set.range K₁.seam →
      Sum.map K₁.collapse id (G.collapse y) = H.collapse (K₂.collapse y) := fun y _ hy => by
    rw [hG] at hy ⊢
    refine ((congrFun hHc _).trans (collapse_circleDisc κ hφ hψ fun hs => hy ⟨y, hs, ?_⟩)).symm
    refine (φ.collapse_of_notMem κ ?_).symm
    rintro ⟨x, -, rfl⟩
    exact (collapse_proj_of_mem_Ioo (squareChart_mem one_pos 1 x).1).1 (hφ x ▸ hs)
  have hK₁ : ∀ t s, 1 / 2 < t → t ≤ 1 →
      K.collapse (sphPt !₂[t, s]) = Sum.inl (sphPt !₂[2 * t - 1, s]) := fun t s h h' => by
    rw [hK.1 t s h h', show (t - 1 / 2) / (1 - 1 / 2) = 2 * t - 1 by ring]
  have hK₂ : ∀ t s, 0 ≤ t → t < 1 / 2 →
      K.collapse (sphPt !₂[t, s]) = Sum.inr (sphPt !₂[2 * t, s]) := fun t s h h' => by
    rw [hK.2.1 t s h h', show t / (1 / 2) = 2 * t by ring]
  have hN := hpole north (Or.inl rfl)
  have hS := hpole south (Or.inr rfl)
  have h₀ := glueIso_shiftOperator V hV hφ hG hH hK (h₁ a) (h₂ a) (h₁' a) (h₂' a) (h a) (h' a) i j
    ((h a).cut hm hN hS hcomm y) (isPairLabelling_halves hK₁ hK₂ (h₁ a) (h₂ a) y x)
    (isPairLabelling_halves hK₁ hK₂ (h₁' a) (h₂' a) x y) ((h' a).cut hm hN hS hcomm x) (t a) (τ a)
    (hb' y)
  have hy : V.glueIso K₁ (fun _ => LabelSet.one) (b y) y = w y := by
    rw [hb, b.repr_self, Finsupp.single_eq_same, one_smul]
  refine (LinearMap.toMatrix_apply b b _ x y).trans ?_
  refine smul_left_injective ℂ (hw x) ((hb _ x).symm.trans (h₀.trans ?_))
  rw [hy]
  exact hZ a y x _ _ _ _ _ _

end LevelVacua

end
