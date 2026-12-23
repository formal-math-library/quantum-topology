/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.OffCut
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.QuarterDisc
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.SelfGlueing
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.TurnedCut

/-!
# A point of the torus with the unit label

The space of the closed torus is that of the torus with one marked point with the unit label: the
sphere which caps a disc round the point has a space of dimension one.

## Main results

* `FarTopology.ConformalBlocks.bijective_pairEmbedding`: a surface whose space is a line does not
  count when it is glued to another one.
* `LevelVacua.exists_pointEquiv`: the isomorphism for the torus, with the components along circles.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface BordismB.SphereTorus
open FarTopology.ConformalBlocks Manifold
open ModularFunctor (LabelSet)
open scoped TensorProduct DirectSum Manifold ContDiff

namespace FarTopology.ConformalBlocks

variable {Λ : Type} [LabelSet Λ] [Finite Λ] (V : BordismB.ModularFunctor Λ)

section Glued

variable {S S' T T' : MarkedSurface} {p q : S.points} {p₂ q₂ : T.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {c₂ : Module.RaySpace (TangentSpace (𝓡 2) (p₂ : T.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q₂ : T.surface.carrier))}

/-- A glued morphism keeps the vanishing of a component. -/
theorem glueIso_map_eq_zero_iff (G : S.Glueing p q c S') (G₂ : T.Glueing p₂ q₂ c₂ T')
    {l : S'.points → Λ} {l₂ : T'.points → Λ} (f' : Labeled.mk S' l ⟶ Labeled.mk T' l₂)
    {f : Morphism S T} (hf : G.IsGluedMorphism G₂ f f'.toMorphism)
    (x : V.obj (Labeled.mk S' l)) (μ : Λ) :
    V.glueIso G₂ l₂ (V.map f' x) μ = 0 ↔ V.glueIso G l x μ = 0 := by
  let F : ∀ μ, Labeled.mk S (G.label l μ) ⟶ Labeled.mk T (G₂.label l₂ μ) := fun μ =>
    ⟨f, preservesLabels_of_isGluedMorphism hf f'.preservesLabels μ⟩
  rw [V.glueIso_map G G₂ l l₂ f' F (fun _ => hf) x μ]
  exact map_eq_zero_iff _ (bijective_map V (F μ)).injective

end Glued

/-- The space of the sphere that caps a disc without marked points. -/
theorem finrank_capSphere (κ : CapModel) (l : (κ.sphere ∅).points → Λ) :
    (l (κ.point ∅) = LabelSet.one → Module.finrank ℂ (V.obj (Labeled.mk (κ.sphere ∅) l)) = 1) ∧
      (l (κ.point ∅) ≠ LabelSet.one →
        Module.finrank ℂ (V.obj (Labeled.mk (κ.sphere ∅) l)) = 0) :=
  V.finrank_sphere_one (κ.sphere ∅).points (κ.sphere ∅).ray l (κ.point ∅) fun z => by
    rcases κ.mem_points_sphere.1 z.2 with h | ⟨x, hx, -⟩
    · exact Subtype.ext h
    · exact absurd hx (Finset.notMem_empty x)

/-- There are no vectors for the other labels. -/
theorem subsingleton_capSphere (κ : CapModel) {l : (κ.sphere ∅).points → Λ}
    (h : l (κ.point ∅) ≠ LabelSet.one) : Subsingleton (V.obj (Labeled.mk (κ.sphere ∅) l)) :=
  Module.finrank_zero_iff.1 ((finrank_capSphere V κ l).2 h)

section Pair

variable {A B Z : Labeled Λ} {a : A.toMarkedSurface.points} {b : B.toMarkedSurface.points} {c : _}
  {G : (A.toMarkedSurface.union B.toMarkedSurface).Glueing (sumInl _ _ a) (sumInr _ _ b) c
    Z.toMarkedSurface}

omit [Finite Λ] in
/-- The labels correspond when all are the unit. -/
theorem isPairLabelling_one (hA : ∀ x, A.label x = LabelSet.one)
    (hB : ∀ x, B.label x = LabelSet.one) (hZ : ∀ x, Z.label x = LabelSet.one) :
    IsPairLabelling G := fun x => by
  have h : (A.sum B).label x = LabelSet.one := by
    rcases x with ⟨x | x, h⟩
    exacts [hA _, hB _]
  rw [h, hA]
  by_cases hp : x = sumInl _ _ a
  · exact (congrArg _ hp).trans (G.label_left _ _)
  by_cases hq : x = sumInr _ _ b
  · exact (congrArg _ hq).trans ((G.label_right _ _).trans LabelSet.dual_one)
  obtain ⟨y, hy, -⟩ := G.existsUnique_collapse_eq x hp hq
  exact (G.label_collapse _ _ y x hy).trans (hZ y)

variable {V}

/-- When the second surface has no vectors for the other labels, one component decides. -/
theorem eq_zero_of_pairComponent_eq_zero (h : IsPairLabelling G)
    (hB : ∀ μ ≠ A.label a, Subsingleton (V.obj (relabel B b (LabelSet.dual μ)))) {x : V.obj Z}
    (hx : pairComponent V h x = 0) : x = 0 := by
  refine eq_zero_of_pairComponent h fun μ => ?_
  by_cases hμ : μ = A.label a
  · have key : ∀ ν, ν = A.label a → V.glueIso G Z.label x ν = 0 := by
      rintro _ rfl
      exact (map_pairHom_eq_zero_iff h _).1 ((pairComponent_apply V h x).symm.trans hx)
    exact (pairComponent_apply V (h.relabel μ) x).trans
      ((map_pairHom_eq_zero_iff (h.relabel μ) _).2 (key _ ((relabel_label_self A a μ).trans hμ)))
  · have := hB μ hμ
    exact Subsingleton.elim _ _

/-- **A surface whose space is a line does not count** when it is glued to another one. -/
theorem bijective_pairEmbedding (h : IsPairLabelling G)
    (hB : ∀ μ ≠ A.label a, Subsingleton (V.obj (relabel B b (LabelSet.dual μ)))) {t : V.obj B}
    {f : V.obj B →ₗ[ℂ] ℂ} (ht : f t = 1) (hf : ∀ w, w = f w • t) :
    Function.Bijective fun y => pairEmbedding V h (y ⊗ₜ[ℂ] t) := by
  have hr : ∀ w : V.obj A ⊗[ℂ] V.obj B,
      (TensorProduct.rid ℂ (V.obj A) (f.lTensor (V.obj A) w)) ⊗ₜ[ℂ] t = w := fun w => by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul r s =>
      rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, TensorProduct.smul_tmul, ← hf s]
    | add r s hr hs => rw [map_add, map_add, TensorProduct.add_tmul, hr, hs]
  refine ⟨fun y y' he => ?_, fun x => ⟨_, (congrArg (pairEmbedding V h)
    (hr (pairComponent V h x))).trans ?_⟩⟩
  · have he' := (pairComponent_pairEmbedding h _).symm.trans
      ((congrArg (pairComponent V h) he).trans (pairComponent_pairEmbedding h _))
    have := congrArg (fun w => TensorProduct.rid ℂ (V.obj A) (f.lTensor (V.obj A) w)) he'
    simpa [ht] using this
  · refine sub_eq_zero.1 (eq_zero_of_pairComponent_eq_zero h hB ?_)
    rw [map_sub, pairComponent_pairEmbedding, sub_self]

end Pair

end FarTopology.ConformalBlocks

namespace LevelVacua

variable {Λ : Type} [LabelSet Λ] [Finite Λ] (V : BordismB.ModularFunctor Λ)

omit [LabelSet Λ] [Finite Λ] in
/-- The identity, between two spheres marked at their poles alone. -/
theorem isMarkedDiffeo_refl_markedPoleSphere
    {X X₂ : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)} (hX : X = ∅) (hX₂ : X₂ = ∅)
    (r r₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      Module.RaySpace (EuclideanSpace ℝ (Fin 2))) :
    Morphism.IsMarkedDiffeo (markedPoleSphere 0 X r) (markedPoleSphere 0 X₂ r₂)
      (Diffeomorph.refl (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞) := by
  subst hX hX₂
  have h := Morphism.isMarkedDiffeo_refl (markedPoleSphere 0 ∅ r)
  refine ⟨h.1, h.2.1, fun p hp => Eq.trans ?_ (h.2.2 p hp)⟩
  obtain ⟨p, hp'⟩ := p
  rcases mem_poles.1 (((mem_points_markedPoleSphere 0 ∅ r).1 hp').resolve_right
    (Finset.notMem_empty _)) with rfl | rfl
  · exact (ray_northPoint 0 ∅ r₂).trans (ray_northPoint 0 ∅ r).symm
  · exact (ray_southPoint 0 ∅ r₂).trans (ray_southPoint 0 ∅ r).symm

/-- The component along the circle `x₀ = 0` of a tensor embedded along a disc off it. -/
theorem glueIso_circleGlueing_pairEmbedding_eq_zero_iff {L : ℝ} (hL : 0 < L) {κ : CapModel}
    {φ : CapChart (circleTorus ∅)} (hφ : ∀ x, φ.toFun x = FlatTorus.proj (squareChart 0 1 L x))
    {p : (circleTorus {1 / 2}).points} {c : _}
    {H : ((circleTorus {1 / 2}).union (κ.sphere ∅)).Glueing (sumInl _ _ p)
      (sumInr _ _ (κ.point ∅)) c (circleTorus ∅)} (hH : H.collapse = φ.collapse κ)
    {l : (circleTorus {1 / 2}).points → Λ} {m : (κ.sphere ∅).points → Λ}
    {l' : (circleTorus ∅).points → Λ}
    (h : IsPairLabelling (A := Labeled.mk (circleTorus {1 / 2}) l)
      (B := Labeled.mk (κ.sphere ∅) m) (Z := Labeled.mk (circleTorus ∅) l') H)
    (h₁ h₂) (μ : Λ) (y : V.obj (Labeled.mk (circleTorus {1 / 2}) l))
    {t : V.obj (Labeled.mk (κ.sphere ∅) m)} (ht : t ≠ 0) :
    V.glueIso (circleGlueing ∅ h₂) l' (pairEmbedding V h (y ⊗ₜ t)) μ = 0 ↔
      V.glueIso (circleGlueing {1 / 2} h₁) l y μ = 0 := by
  obtain ⟨ψ, hψ⟩ := exists_meridianDisc (M := ∅) (a := 0) (b := 1) le_rfl one_pos le_rfl hL
    (by simp)
  have hm : sphPt !₂[1 / 2, 1 / 2] ∈ (meridianSphere {1 / 2}).points :=
    (mem_points_markedPoleSphere _ _ _).2 (Or.inr (by simp))
  obtain ⟨c', H', hH', -⟩ := exists_meridianSphereGlueing κ (M := ∅) (M₁ := {1 / 2}) (M₂ := ∅)
    le_rfl one_pos le_rfl hL hψ (P := ∅) (by simp) (by norm_num) (by simp) (p := ⟨_, hm⟩)
    (by rw [zero_add])
  have hr : (circleGlueing {1 / 2} h₁).collapse p =
      (⟨_, hm⟩ : (meridianSphere {1 / 2}).points) := by
    classical
    obtain ⟨p, hp⟩ := p
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hp
    obtain rfl := Finset.mem_singleton.1 ht
    exact (collapse_proj_of_mem_Ioo (by norm_num)).2
  have hpole : ∀ q : (meridianSphere ∅).points, H'.collapse q = Sum.inl q.1 := fun q => by
    rw [hH']
    refine ψ.collapse_of_notMem κ ?_
    rintro ⟨x, hx, hxq⟩
    exact ψ.notMem_points x hx (hxq ▸ q.2)
  have hcomm : ∀ y ∉ Set.range H.seam,
      H.collapse y ∉ Sum.inl '' Set.range (circleGlueing {1 / 2} h₁).seam →
      Sum.map (circleGlueing {1 / 2} h₁).collapse id (H.collapse y) =
        H'.collapse ((circleGlueing ∅ h₂).collapse y) := fun y _ hy => by
    rw [hH] at hy ⊢
    rw [hH']
    refine (collapse_circleDisc κ hφ hψ fun hs => hy ⟨y, hs, Eq.symm ?_⟩).symm
    refine φ.collapse_of_notMem κ ?_
    rintro ⟨x, -, rfl⟩
    exact (collapse_proj_of_mem_Ioo (squareChart_mem one_pos L x).1).1 (hφ x ▸ hs)
  have key := glueIso_pairEmbedding V (A := Labeled.mk (circleTorus {1 / 2}) l)
    (K := Labeled.mk (κ.sphere ∅) m) (Z := Labeled.mk (circleTorus ∅) l')
    (G := circleGlueing {1 / 2} h₁) (G' := circleGlueing ∅ h₂) h hr (hpole _) (hpole _) hcomm μ y t
  exact (iff_of_eq (congrArg (· = 0) key)).trans (pairEmbedding_tmul_eq_zero_iff _ _ ht)

/-- The identity of the torus without marked points, between its two descriptions. -/
def plainDiffeo : Morphism.MarkedDiffeo plainTorusOne (circleTorus ∅) :=
  ⟨Diffeomorph.refl (𝓡 2) (FlatTorus 2) ∞, (Morphism.isMarkedDiffeo_refl plainTorusOne).1,
    (Morphism.isMarkedDiffeo_refl plainTorusOne).2.1, fun p => absurd p.2 (Finset.notMem_empty _)⟩

variable (Λ) in
/-- The identity as a morphism. -/
def plainHom : torus Λ ⟶ circleLabeled ∅ fun _ => LabelSet.one :=
  ⟨⟨Quot.mk _ plainDiffeo, 0⟩, Morphism.preservesLabels_of_mk plainDiffeo rfl fun _ => rfl⟩

/-- The components of the closed torus are those of the glueing. -/
theorem torusComponent_eq_zero_iff (x : V.obj (torus Λ)) (ν : Λ) :
    torusComponent V ν x = 0 ↔
      V.glueIso torusCut.glueing (fun _ => LabelSet.one) x ν = 0 := by
  have h : V.map (pushHom (idDiffeo plainTorusOne) (fun _ => (LabelSet.one : Λ)) 0) x = x :=
    congrArg (fun f => f x) (V.map_id (torus Λ))
  exact iff_of_eq (congrArg
    (fun w => V.glueIso torusCut.glueing (fun _ => LabelSet.one) w ν = 0) h)

/-- The components of the closed torus along the circle `x₀ = 0`. -/
theorem glueIso_map_plainHom_eq_zero_iff (h) (x : V.obj (torus Λ)) (ν : Λ) :
    V.glueIso (circleGlueing ∅ h) (fun _ => LabelSet.one) (V.map (plainHom Λ) x) ν = 0 ↔
      torusComponent V ν x = 0 := by
  have hS : Morphism.IsMarkedDiffeo poleSphere (meridianSphere ∅)
      (Diffeomorph.refl (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞) :=
    isMarkedDiffeo_refl_markedPoleSphere rfl rfl _ _
  exact (glueIso_map_eq_zero_iff V torusCut.glueing (circleGlueing ∅ h) (plainHom Λ)
    (f := ⟨Quot.mk _ ⟨_, hS⟩, 0⟩) ⟨rfl, ⟨_, hS⟩, plainDiffeo, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
      x ν).trans (torusComponent_eq_zero_iff V x ν).symm

/-- The components of the closed torus along an image of the circle `x₀ = 0`. -/
theorem cutComponent_map_torusHom_eq_zero_iff (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (h)
    (x : V.obj (torus Λ)) (ν : Λ) :
    cutComponent V (turnedCut A ∅ h) (fun _ => LabelSet.one) ν
        (V.map (plainHom Λ) (V.map (torusHom Λ A) x)) = 0 ↔ torusComponent V ν x = 0 := by
  let f := (torusHom Λ A ≫ plainHom Λ) ≫ pushHom (turnedCut A ∅ h).diffeo (fun _ => LabelSet.one) 0
  have hf : V.map f x = V.map (pushHom (turnedCut A ∅ h).diffeo (fun _ => LabelSet.one) 0)
      (V.map (plainHom Λ) (V.map (torusHom Λ A) x)) :=
    (map_comp_apply V _ _ x).trans (congrArg _ (map_comp_apply V _ _ x))
  have hS : Morphism.IsMarkedDiffeo poleSphere (turnedCut A ∅ h).source
      (Diffeomorph.refl (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞) := by
    unfold turnedCut
    exact isMarkedDiffeo_refl_markedPoleSphere rfl (by simp) _ _
  refine (iff_of_eq (congrArg (fun w => V.glueIso (turnedCut A ∅ h).glueing _ w ν = 0)
    hf.symm)).trans ((glueIso_map_eq_zero_iff V torusCut.glueing (turnedCut A ∅ h).glueing f
      (f := ⟨Quot.mk _ ⟨_, hS⟩, f.toMorphism.weight⟩) ⟨rfl, ⟨_, hS⟩,
        ((plainTorusMatrix _ _ A).trans plainDiffeo).trans (turnedCut A ∅ h).diffeo, rfl, rfl, rfl,
          rfl, fun y _ => congrArg collapse ?_⟩ x ν).trans (torusComponent_eq_zero_iff V x ν).symm)
  refine (FlatTorus.matrixMap_mul _ _ y).symm.trans ?_
  rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  exact FlatTorus.matrixMap_one _

/-- **The closed torus is the torus with one more point** with the unit label: the
components along the circle `x₀ = 0` and along its images under the quarter turns correspond. -/
theorem exists_pointEquiv :
    ∃ κ : V.obj (torus Λ) ≃ₗ[ℂ] V.obj (circleLabeled {1 / 2} fun _ => LabelSet.one),
      (∀ h x ν, torusComponent V ν x = 0 ↔
        V.glueIso (circleGlueing {1 / 2} h) (fun _ => LabelSet.one) (κ x) ν = 0) ∧
      ∀ A, A = quarterTurn ∨ A = quarterTurn⁻¹ → ∀ h x ν, torusComponent V ν x = 0 →
        cutComponent V (turnedCut A {1 / 2} h) (fun _ => LabelSet.one) ν
          (κ (V.map (torusHom Λ A) x)) = 0 := by
  classical
  obtain ⟨κ⟩ := nonempty_capModel
  obtain ⟨φ, hφ⟩ := exists_circleDisc one_pos
  obtain ⟨c, H, hH, -⟩ := exists_circleTorusGlueing κ one_pos hφ (P := ∅) (M := ∅) (by simp)
    (by simp) (p := ⟨_, Finset.mem_image.2 ⟨_, Finset.mem_singleton_self _, rfl⟩⟩)
  have h : IsPairLabelling (Λ := Λ) (A := circleLabeled {1 / 2} fun _ => LabelSet.one)
      (B := Labeled.mk (κ.sphere ∅) fun _ => LabelSet.one)
      (Z := circleLabeled ∅ fun _ => LabelSet.one) H :=
    isPairLabelling_one (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  obtain ⟨t, f, ht, hf⟩ := exists_line ((finrank_capSphere V κ fun _ => (LabelSet.one : Λ)).1 rfl)
  have ht0 : t ≠ 0 := fun h0 => by simp [h0] at ht
  let k := LinearEquiv.ofBijective (pairEmbedding V h ∘ₗ (TensorProduct.mk ℂ _ _).flip t)
    (bijective_pairEmbedding h (fun μ hμ => subsingleton_capSphere V κ fun he =>
      hμ (eq_one_of_dual_eq_one ((relabel_label_self
        (Labeled.mk (κ.sphere ∅) fun _ => LabelSet.one) (κ.point ∅) _).symm.trans he))) ht hf)
  let j := LinearEquiv.ofBijective (V.map (plainHom Λ)).hom.hom (bijective_map V (plainHom Λ))
  have hk : ∀ x, pairEmbedding V h ((j.trans k.symm) x ⊗ₜ t) = V.map (plainHom Λ) x := fun x =>
    k.apply_symm_apply (j x)
  refine ⟨j.trans k.symm, fun h₁ x ν => ?_, fun A hA h₁ x ν hx => ?_⟩
  · refine Iff.trans ?_ (glueIso_circleGlueing_pairEmbedding_eq_zero_iff V one_pos hφ hH h h₁
      (by simp) ν _ ht0)
    exact (glueIso_map_plainHom_eq_zero_iff V (by simp) x ν).symm.trans (iff_of_eq (congrArg
      (fun w => V.glueIso (circleGlueing ∅ (by simp)) (fun _ => LabelSet.one) w ν = 0) (hk x))).symm
  · refine (cutComponent_pairEmbedding_eq_zero_iff V one_pos hφ (A := A) (fun y => ?_) hH (by simp)
      (fun y => iff_of_false (Finset.notMem_empty y) (by simp)) h h₁ (by simp) ν _ ht0).1 ?_
    · rw [hφ]
      refine matrixDiffeo_squareChart_notMem (hA.symm.imp (fun h => ?_) fun h => ?_) 1 y <;>
        simp [h]
    · exact (congrArg (cutComponent V (turnedCut A ∅ (by simp)) (fun _ => LabelSet.one) ν)
        (hk _)).trans ((cutComponent_map_torusHom_eq_zero_iff V A (by simp) x ν).2 hx)

end LevelVacua

end
