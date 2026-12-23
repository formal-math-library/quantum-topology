/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.Cuts
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.Embeddings
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.Halves
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.Operator

/-!
# The operators of the torus in the lines of the cut

The operator of the torus with one marked point that makes two points in a disc, moves them by the
half translation and reads them in the disc is found on the sphere, from which the torus is glued:
there the half translation exchanges the two halves.

## Main results

* `LevelVacua.glueIso_shiftOperator`: the components of the operator.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface BordismB.SphereTorus
open FarTopology.ConformalBlocks Manifold
open ModularFunctor (LabelSet)
open scoped TensorProduct

/-- A linear form on the second factor commutes with a linear map of the first. -/
theorem TensorProduct.apply_rid_lTensor {K M N P : Type*} [CommSemiring K] [AddCommMonoid M]
    [Module K M] [AddCommMonoid N] [Module K N] [AddCommMonoid P] [Module K P] (F : M →ₗ[K] N)
    (τ : P →ₗ[K] K) (v : M ⊗[K] P) : F (TensorProduct.rid K M (τ.lTensor M v)) =
      TensorProduct.rid K N (τ.lTensor N (TensorProduct.map F LinearMap.id v)) := by
  induction v with
  | zero => simp
  | tmul m p => simp
  | add v w hv hw => simp only [map_add, hv, hw]

namespace FarTopology.ConformalBlocks

variable {Λ : Type} [LabelSet Λ] [Finite Λ] {V : BordismB.ModularFunctor Λ} {A B Z : Labeled Λ}
  {a : A.toMarkedSurface.points} {b : B.toMarkedSurface.points} {c : _}
  {G : (A.toMarkedSurface.union B.toMarkedSurface).Glueing (sumInl _ _ a) (sumInr _ _ b) c
    Z.toMarkedSurface}

/-- A vector with one component is an embedded tensor. -/
theorem eq_pairEmbedding (h : IsPairLabelling G) {w : V.obj Z}
    (hw : ∀ κ, κ ≠ A.label a → V.glueIso G Z.label w κ = 0) :
    w = pairEmbedding V h (pairComponent V h w) := by
  refine eq_of_pairComponent h (pairComponent_pairEmbedding h _).symm fun κ hκ => ?_
  rw [pairComponent_relabel_pairEmbedding h hκ]
  exact (pairComponent_apply V (h.relabel κ) _).trans ((map_pairHom_eq_zero_iff (h.relabel κ) _).2
    (hw _ (by rwa [relabel_label_self])))

/-- A summand is zero if the component is. -/
theorem glueIso_eq_zero (h : IsPairLabelling G) {w : V.obj Z} {ν : Λ} (hν : A.label a = ν)
    (hw : pairComponent V h w = 0) : V.glueIso G Z.label w ν = 0 := by
  subst hν
  exact (map_pairHom_eq_zero_iff h _).1 ((pairComponent_apply V h _).symm.trans hw)

end FarTopology.ConformalBlocks

namespace LevelVacua

section Disc

variable {κ : CapModel} {M M₁ : Finset ℝ} {P : Finset (EuclideanSpace ℝ (Fin 2))}
  {p : (meridianSphere M₁).points} {k : _}
  {H : ((meridianSphere M₁).union (κ.sphere P)).Glueing (sumInl _ _ p) (sumInr _ _ (κ.point P)) k
    (meridianSphere M)}

/-- The cut along a disc keeps the poles. -/
theorem IsDiscCut.collapse_pole (hH : IsDiscCut κ 0 1 1 H)
    {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hy : y = north ∨ y = south) :
    H.collapse y = Sum.inl y := by
  obtain ⟨-, N, ψ, hψ, hc, -⟩ := hH
  refine (congrFun hc y).trans (ψ.collapse_of_notMem κ ?_)
  rintro ⟨x, -, he⟩
  have hx := (squareChart_mem one_pos 1 x).1
  have he' := (hψ x).symm.trans he
  rcases hy with rfl | rfl
  exacts [sphPt_ne_north hx.1 hx.2 he', sphPt_ne_south hx.1 hx.2 he']

/-- The cut of the sphere along a disc is that of the torus. -/
theorem IsDiscCut.collapse_collapse (hH : IsDiscCut κ 0 1 1 H) {φ : CapChart (circleTorus ∅)}
    (hφ : ∀ x, φ.toFun x = FlatTorus.proj (squareChart 0 1 1 x)) {y : FlatTorus 2}
    (hy : φ.collapse κ y ∉ Sum.inl '' Set.range seam) :
    Sum.map collapse id (φ.collapse κ y) = H.collapse (collapse y) := by
  obtain ⟨-, N, ψ, hψ, hc, -⟩ := hH
  have h : ∀ x, φ.toFun x ∉ Set.range seam := fun x =>
    hφ x ▸ (collapse_proj_of_mem_Ioo (squareChart_mem one_pos 1 x).1).1
  refine ((congrFun hc _).trans (φ.collapse_carry κ (ψ := ψ) (g := collapse) (funext fun x => ?_) ?_
    bijOn_collapse_compl_range_seam.injOn fun hs => hy ?_)).symm
  · exact (hψ x).trans ((congrArg collapse (hφ x)).trans
      (collapse_proj_of_mem_Ioo (squareChart_mem one_pos 1 x).1).2).symm
  · rintro _ ⟨x, -, rfl⟩
    exact h x
  · refine ⟨y, hs, (φ.collapse_of_notMem κ ?_).symm⟩
    rintro ⟨x, -, rfl⟩
    exact h x hs

end Disc

variable {Λ : Type} [LabelSet Λ] [Finite Λ] (V : BordismB.ModularFunctor Λ)

/-- **The operator of the torus in the lines of the cut**: two points are made in a disc of
the sphere, the halves of the sphere are exchanged, and the points are read in the disc. -/
theorem glueIso_shiftOperator (hV : HasSymmetricUnion V) {κ : CapModel}
    {φ : CapChart (circleTorus ∅)} (hφ : ∀ x, φ.toFun x = FlatTorus.proj (squareChart 0 1 1 x))
    {m : (circleTorus {1 / 2}).points} {c : _}
    {G : ((circleTorus {1 / 2}).union (κ.sphere innerPair)).Glueing (sumInl _ _ m)
      (sumInr _ _ (κ.point innerPair)) c (circleTorus {1 / 4, 3 / 4})}
    (hG : G.collapse = φ.collapse κ) {p : (meridianSphere {1 / 2}).points} {d : _}
    {H : ((meridianSphere {1 / 2}).union (κ.sphere innerPair)).Glueing (sumInl _ _ p)
      (sumInr _ _ (κ.point innerPair)) d (meridianSphere {1 / 4, 3 / 4})}
    (hH : IsDiscCut κ 0 1 1 H) {k : _}
    {K : ((meridianSphere {1 / 2}).union (meridianSphere {1 / 2})).Glueing
      (sumInl _ _ (northPoint 0 _ _)) (sumInr _ _ (southPoint 0 _ _)) k
      (meridianSphere {1 / 4, 3 / 4})}
    (hK : IsParallelCut (1 / 2) K) {l l' : (κ.sphere innerPair).points → Λ} {f g : ℝ → Λ}
    {a b x y : Λ} (h₁ : f (1 / 4) = a) (h₂ : f (3 / 4) = b) (h₁' : g (1 / 4) = b)
    (h₂' : g (3 / 4) = a)
    (h : IsPairLabelling (A := circleLabeled {1 / 2} fun _ => LabelSet.one)
      (B := Labeled.mk _ l) (Z := circleLabeled _ f) G)
    (h' : IsPairLabelling (A := circleLabeled {1 / 2} fun _ => LabelSet.one)
      (B := Labeled.mk _ l') (Z := circleLabeled _ g) G) (i j)
    (hx : IsPairLabelling
      (A := Labeled.mk _ ((circleGlueing {1 / 2} i).label (fun _ => LabelSet.one) x))
      (B := Labeled.mk _ l)
      (Z := Labeled.mk _ ((circleGlueing {1 / 4, 3 / 4} j).label (circleLabeled _ f).label x)) H)
    (hxy : IsPairLabelling (A := meridianLabeled {1 / 2} y (fun _ => b) (LabelSet.dual x))
      (B := meridianLabeled {1 / 2} x (fun _ => a) (LabelSet.dual y))
      (Z := Labeled.mk _ ((circleGlueing {1 / 4, 3 / 4} j).label (circleLabeled _ f).label x)) K)
    (hyx : IsPairLabelling (A := meridianLabeled {1 / 2} x (fun _ => a) (LabelSet.dual y))
      (B := meridianLabeled {1 / 2} y (fun _ => b) (LabelSet.dual x))
      (Z := Labeled.mk _ ((circleGlueing {1 / 4, 3 / 4} j).label (circleLabeled _ g).label y)) K)
    (hy : IsPairLabelling
      (A := Labeled.mk _ ((circleGlueing {1 / 2} i).label (fun _ => LabelSet.one) y))
      (B := Labeled.mk _ l')
      (Z := Labeled.mk _ ((circleGlueing {1 / 4, 3 / 4} j).label (circleLabeled _ g).label y)) H)
    (t : V.obj (Labeled.mk _ l)) (τ : Module.Dual ℂ (V.obj (Labeled.mk _ l')))
    {z : V.obj (circleLabeled {1 / 2} fun _ => LabelSet.one)}
    (hz : ∀ ν, ν ≠ x → V.glueIso (circleGlueing {1 / 2} i) (fun _ => LabelSet.one) z ν = 0) :
    V.glueIso (circleGlueing {1 / 2} i) (fun _ => LabelSet.one)
        (shiftOperator V h h' (h₁'.trans h₂.symm) (h₂'.trans h₁.symm) t τ z) y =
      TensorProduct.rid ℂ _ (τ.lTensor _ (pairComponent V hy (pairEmbedding V hyx
        (TensorProduct.comm ℂ _ _ (pairComponent V hxy (pairEmbedding V hx
          (V.glueIso (circleGlueing {1 / 2} i) (fun _ => LabelSet.one) z x ⊗ₜ t))))))) := by
  have hr : (circleGlueing {1 / 2} i).collapse m = p := by
    obtain ⟨s, hs, hm⟩ := mem_points_circleTorus.1 m.2
    obtain rfl := Finset.mem_singleton.1 hs
    refine (congrArg collapse hm.symm).trans ((collapse_proj_of_mem_Ioo (by norm_num)).2.trans ?_)
    exact (hH.1.trans (congrArg sphPt (by rw [zero_add]))).symm
  have hp := hH.collapse_pole (Or.inl rfl)
  have hq := hH.collapse_pole (Or.inr rfl)
  have hcomm : ∀ y ∉ Set.range G.seam,
      G.collapse y ∉ Sum.inl '' Set.range (circleGlueing _ i).seam →
        Sum.map (circleGlueing _ i).collapse id (G.collapse y) =
          H.collapse ((circleGlueing _ j).collapse y) := fun y _ hy => by
    rw [hG] at hy ⊢
    exact hH.collapse_collapse hφ hy
  have e₁ ν := glueIso_pairEmbedding V h hr hp hq hcomm ν z t
  have hK₁ : ∀ t s, 1 / 2 < t → t ≤ 1 →
      K.collapse (sphPt !₂[t, s]) = Sum.inl (sphPt !₂[2 * t - 1, s]) := fun t s ht ht' =>
    (hK.1 t s ht ht').trans (congrArg (fun r => Sum.inl (sphPt !₂[r, s])) (by ring))
  have hK₂ : ∀ t s, 0 ≤ t → t < 1 / 2 →
      K.collapse (sphPt !₂[t, s]) = Sum.inr (sphPt !₂[2 * t, s]) := fun t s ht ht' =>
    (hK.2.1 t s ht ht').trans (congrArg (fun r => Sum.inr (sphPt !₂[r, s])) (by ring))
  have e₂ ν := pairComponent_halfShift V hV hK₁ hK₂ h₁ h₂ h₂' h₁' ν y (pairEmbedding V h (z ⊗ₜ t))
  have e₃ ν (hν : ν ≠ x) := (congrArg (fun v => TensorProduct.comm ℂ _ _ (pairComponent V
    (isPairLabelling_halves hK₁ hK₂ h₁ h₂ ν y) v)) ((e₁ ν).trans
      ((congrArg (fun v => pairEmbedding V _ (v ⊗ₜ t)) (hz ν hν)).trans
        ((congrArg _ (TensorProduct.zero_tmul _ t)).trans (map_zero _))))).trans
          ((congrArg _ (map_zero _)).trans (map_zero _))
  have hl ν : (meridianLabeled {1 / 2} ν (fun _ => a) (LabelSet.dual y)).label (northPoint 0 _ _) =
    ν := if_pos rfl
  have e₄ ν (hν : ν ≠ x) := glueIso_eq_zero (isPairLabelling_halves hK₁ hK₂ h₁' h₂' y ν) (hl ν)
    ((e₂ ν).trans (e₃ ν hν))
  have e₅ := (eq_pairEmbedding hyx fun ν hν => e₄ ν fun he => hν (he.trans (hl x).symm)).trans
    (congrArg (pairEmbedding V hyx) ((e₂ x).trans
      (congrArg (fun v => TensorProduct.comm ℂ _ _ (pairComponent V hxy v)) (e₁ x))))
  have e₆ := (pairComponent_glueIso V h' hr hp hq hcomm y _).symm.trans
    (congrArg (pairComponent V hy) e₅)
  exact (TensorProduct.apply_rid_lTensor _ τ _).trans
    (congrArg (fun v => TensorProduct.rid ℂ _ (τ.lTensor _ v)) e₆)

end LevelVacua
