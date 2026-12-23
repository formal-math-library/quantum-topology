/-
The operator of the torus with one marked point, which does not vanish.
-/
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.Embeddings
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.OffCut
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.Operator
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.QuarterDisc
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.TurnedShift

/-!
# The operator of the torus does not vanish

A torus with one marked point of the unit label is given two points in a disc, which the half
translation exchanges and which are read in the same disc.  This operator does not vanish on the
line of the unit label of the circle `x₁ = 0`, whose image under it has the same component only.

## Main results

* `LevelVacua.finrank_obj_three_unit`: spheres with three points, one of them with the unit label.
* `LevelVacua.shiftOperator_apply_ne_zero`: **the operator does not vanish.**
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface BordismB.SphereTorus
open FarTopology.ConformalBlocks Manifold
open ModularFunctor (LabelSet)
open scoped TensorProduct

namespace LevelVacua

variable {Λ : Type} [LabelSet Λ] [Finite Λ] (V : BordismB.ModularFunctor Λ)

/-- **The space of a sphere with three points**, one of them with the unit label. -/
theorem finrank_obj_three_unit {X : MarkedSurface}
    (hX : Surface.IsOfType X.surface.carrier 0 0 0) (e : Fin 3 ≃ X.points) {l : X.points → Λ}
    (h₀ : l (e 0) = LabelSet.one) :
    (l (e 1) = LabelSet.dual (l (e 2)) → Module.finrank ℂ (V.obj (Labeled.mk X l)) = 1) ∧
      (l (e 1) ≠ LabelSet.dual (l (e 2)) → Module.finrank ℂ (V.obj (Labeled.mk X l)) = 0) := by
  classical
  cases nonempty_fintype Λ
  have := hX.pathConnectedSpace
  rw [finrank_obj_of_isOfType V hX e, pow_zero, one_mul, ← sphereRank_eq_prod,
    sphereRank_three_unit V _ 0 h₀]
  exact ⟨fun h => if_pos h, fun h => if_neg h⟩

/-- The torus with one point whose label is not the unit has no component of the unit. -/
theorem finrank_source_turnedCut_eq_zero (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (h)
    {l : (circleTorus {1 / 2}).points → Λ} (hl : ∀ p, l p ≠ LabelSet.one) :
    Module.finrank ℂ (V.obj (Labeled.mk (turnedCut A {1 / 2} h).source
      ((turnedCut A {1 / 2} h).glueing.label
        (pushLabel (turnedCut A {1 / 2} h).diffeo l) LabelSet.one))) = 0 := by
  classical
  set D := turnedCut A {1 / 2} h
  have hS : Surface.IsOfType D.source.surface.carrier 0 0 0 :=
    Surface.isOfType_of_homeomorph_standard
      (Homeomorph.setCongr Surface.standard_zero_eq_sphere.symm)
  have hc : D.target.points.card = 1 :=
    (congrArg Finset.card (Finset.image_singleton
      (fun t : ℝ => FlatTorus.matrixDiffeo A⁻¹ (FlatTorus.proj !₂[t, 1 / 2])) _)).trans
        (Finset.card_singleton _)
  obtain ⟨e, h₀, h₁, h₂⟩ :=
    exists_numbering_of_glueing D.glueing (D.target.points.equivFinOfCardEq hc).symm
  refine (finrank_obj_three_unit V hS e ((congrArg _ h₀).trans (D.glueing.label_left _ _))).2
    fun h => ?_
  rw [h₁, D.glueing.label_right, LabelSet.dual_one] at h
  exact hl _ ((D.glueing.label_collapse _ _ _ _ (h₂ 0)).symm.trans (eq_one_of_dual_eq_one h.symm))

variable {κ : CapModel} {φ : CapChart (circleTorus ∅)} {m : (circleTorus {1 / 2}).points}
  {c : _} {G : ((circleTorus {1 / 2}).union (κ.sphere innerPair)).Glueing (sumInl _ _ m)
    (sumInr _ _ (κ.point innerPair)) c (circleTorus {1 / 4, 3 / 4})}
  {l l' : (κ.sphere innerPair).points → Λ} {f g : ℝ → Λ}

/-- **The operator of the torus does not vanish** on the line of the unit label of the circle
`x₁ = 0`. -/
theorem shiftOperator_apply_ne_zero
    (hφ : ∀ x, φ.toFun x = FlatTorus.proj (squareChart 0 1 1 x)) (hG : G.collapse = φ.collapse κ)
    (h : IsPairLabelling (A := circleLabeled {1 / 2} fun _ => LabelSet.one)
      (B := Labeled.mk _ l) (Z := circleLabeled _ f) G)
    (h' : IsPairLabelling (A := circleLabeled {1 / 2} fun _ => LabelSet.one)
      (B := Labeled.mk _ l') (Z := circleLabeled _ g) G)
    (h₁ : g (1 / 4) = f (3 / 4)) (h₂ : g (3 / 4) = f (1 / 4)) {t : V.obj (Labeled.mk _ l)}
    (ht : t ≠ 0) {τ : Module.Dual ℂ (V.obj (Labeled.mk _ l'))} (hτ : τ ≠ 0)
    {A : Matrix.SpecialLinearGroup (Fin 2) ℤ} (hA : A = quarterTurn ∨ A = quarterTurn⁻¹) (hM)
    {y : V.obj (circleLabeled {1 / 2} fun _ => LabelSet.one)} (hy : y ≠ 0)
    (hν : ∀ ν, ν ≠ LabelSet.one →
      cutComponent V (turnedCut A {1 / 2} hM) (fun _ => LabelSet.one) ν y = 0) :
    shiftOperator V h h' h₁ h₂ t τ y ≠ 0 := by
  -- the disc lies off the circle
  have hA' : A⁻¹ = quarterTurn ∨ A⁻¹ = quarterTurn⁻¹ :=
    hA.elim (fun e => Or.inr (congrArg _ e)) fun e => Or.inl ((congrArg _ e).trans (inv_inv _))
  have hoff (x) : FlatTorus.matrixDiffeo A⁻¹ (φ.toFun x) ∉ Set.range seam :=
    (hφ x).symm ▸ matrixDiffeo_squareChart_notMem hA' 1 x
  have hP (x) (hx : x ∈ innerPair) : ‖x‖ < 1 := (norm_lt_of_mem_innerPair hx).1
  have hpts (y) : y ∈ (circleTorus {1 / 4, 3 / 4}).points ↔ ∃ x ∈ innerPair, φ.toFun x = y := by
    have e (x) (hx : x ∈ innerPair) :
        φ.toFun x = FlatTorus.proj !₂[squareChart 0 1 1 x 0, 1 / 2] := (hφ x).trans
      (congrArg _ (squareChart_of_mem_axis 0 1 1 (norm_lt_of_mem_innerPair hx).2))
    have him : innerPair.image (fun x => squareChart 0 1 1 x 0) = {1 / 4, 3 / 4} :=
      (image_innerPair 0 1).trans (by norm_num)
    refine mem_points_circleTorus.trans ⟨fun ⟨t, ht, hy⟩ => ?_, fun ⟨x, hx, hy⟩ =>
      ⟨_, him ▸ Finset.mem_image_of_mem _ hx, (e x hx).symm.trans hy⟩⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (him ▸ ht)
    exact ⟨x, hx, (e x hx).trans hy⟩
  have hM' : ∀ t ∈ ({1 / 4, 3 / 4} : Finset ℝ),
      FlatTorus.matrixDiffeo A⁻¹ (FlatTorus.proj !₂[t, 1 / 2]) ∉ Set.range seam := fun t ht => by
    obtain ⟨x, -, hx⟩ := (hpts _).1 (mem_points_circleTorus.2 ⟨t, ht, rfl⟩)
    exact hx ▸ hoff x
  -- the turned vector, which has the component of the unit only
  let z := V.map (halfShiftHom f g h₁ h₂) (pairEmbedding V h (y ⊗ₜ t))
  have hz0 : z ≠ 0 := fun e => by
    have h0 : y ⊗ₜ[ℂ] t = 0 := (pairComponent_pairEmbedding h _).symm.trans ((congrArg
      (pairComponent V h) ((bijective_map V _).injective (e.trans (map_zero _).symm))).trans
        (map_zero _))
    refine ht ((Module.forall_dual_apply_eq_zero_iff ℂ t).1 fun ξ => ?_)
    simpa [hy] using congrArg (TensorProduct.rid ℂ _ ∘ ξ.lTensor _) h0
  have hzν (ν : Λ) (hν' : ν ≠ LabelSet.one) : cutComponent V (turnedCut A {1 / 4, 3 / 4} hM')
      (circleLabeled {1 / 4, 3 / 4} g).label ν z = 0 :=
    cutComponent_halfShiftHom V hA hM' h₁ h₂ ((cutComponent_pairEmbedding_eq_zero_iff V one_pos hφ
      hoff hG hP hpts h hM hM' ν y ht).2 (hν ν hν'))
  -- its component in the disc is not zero
  have hw : pairComponent V h' z ≠ 0 := fun e => by
    refine hz0 (eq_of_pairComponent h' (e.trans (map_zero _).symm) fun x hx => ?_)
    let A₀ : Labeled Λ := circleLabeled {1 / 2} fun _ => LabelSet.one
    let A₁ := relabel A₀ m x
    refine TensorProduct.eq_of_forall_map_eq
      (fun ν => cutComponent V (turnedCut A {1 / 2} hM) A₁.label ν)
      (fun n hn => cutComponent_ext fun μ => (hn μ).trans (map_zero _).symm) fun ν => ?_
    refine Eq.trans ?_ ((congrArg _ (map_zero _)).trans (map_zero _)).symm
    by_cases hν' : ν = LabelSet.one
    · subst hν'
      have hp (p : (circleTorus {1 / 2}).points) : p = m := by
        obtain ⟨s, hs, hp⟩ := mem_points_circleTorus.1 p.2
        obtain ⟨s', hs', hm⟩ := mem_points_circleTorus.1 m.2
        rw [Finset.mem_singleton.1 hs] at hp
        rw [Finset.mem_singleton.1 hs'] at hm
        exact Subtype.ext (hp.symm.trans hm)
      have := (Module.finrank_zero_iff (R := ℂ)).1 (finrank_source_turnedCut_eq_zero V A hM
        (l := A₁.label) fun p h => by
          obtain rfl := hp p
          exact hx ((relabel_label_self A₀ p x).symm.trans h))
      have h0 : cutComponent V (turnedCut A {1 / 2} hM) A₁.label LabelSet.one = 0 :=
        LinearMap.ext fun _ => Subsingleton.elim _ _
      rw [h0, LinearMap.rTensor_zero]
      rfl
    · exact cutComponent_rTensor_pairComponent V one_pos hφ hoff hG hP hpts (h'.relabel x) hM hM'
        (hzν ν hν')
  -- the linear form is injective
  have hτ' : Function.Injective τ := by
    obtain ⟨e, he, -⟩ := exists_numbering_innerPair κ
    have hS : Surface.IsOfType (κ.sphere innerPair).surface.carrier 0 0 0 :=
      Surface.isOfType_of_homeomorph_standard
        (Homeomorph.setCongr Surface.standard_zero_eq_sphere.symm)
    obtain ⟨h₃, h₄⟩ := finrank_obj_three_unit V hS e
      ((congrArg l' he).trans (h'.label_right.trans LabelSet.dual_one))
    obtain ⟨v, hv⟩ := finrank_le_one_iff.1 ((em _).elim (fun h => (h₃ h).le)
      fun h => (h₄ h).trans_le zero_le_one)
    refine (injective_iff_map_eq_zero τ).2 fun w hw => ?_
    obtain ⟨d, rfl⟩ := hv w
    have hv0 : τ v ≠ 0 := fun hv0 => hτ (LinearMap.ext fun u => by
      obtain ⟨d, rfl⟩ := hv u
      rw [map_smul, hv0, smul_zero, LinearMap.zero_apply])
    rw [map_smul, smul_eq_mul] at hw
    rw [(mul_eq_zero.1 hw).resolve_right hv0, zero_smul]
  exact fun e => hw (Module.Flat.lTensor_preserves_injective_linearMap τ hτ'
    (((TensorProduct.rid ℂ _).map_eq_zero_iff.1 e).trans (map_zero _).symm))

end LevelVacua
