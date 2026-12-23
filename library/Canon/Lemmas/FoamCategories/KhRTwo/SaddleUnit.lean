/-
The foam of a flat saddle is no proper multiple, for two pigments at zero.
-/
import Canon.Lemmas.FloerLinks.FlatMap.Maps
import Canon.Lemmas.FoamCategories.KhRTwo.SaddleSquare
import Canon.Lemmas.FoamCategories.KhRTwo.StepMaps

/-!
# Saddles are no proper multiples

Let two diagrams differ by a flat saddle.  For two pigments, in the resolution along the
orientations and where the variables are zero, its foam is no proper multiple of a map: on the side
where the two segments along the square are on two circles, there and back squares to twice the
product of their variables, up to a sign.

## Main results

* `FloerLinks.IsFlatStep.isUnit_of_saddle`.
-/

open GlFoam GlFoam.PlaneWeb FloerLinks.Window

noncomputable section

namespace FoamCat.KhRTwo

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

open Sl2

/-- The segments of the resolution along the orientations have thickness one. -/
theorem thickness_eq_one {D : DrawnDiagram} (hD : D.IsUncoloured) {r : D.State}
    (hr : ∀ c, (r c : ℕ) = 0) (e : Fin (D.resolution r).numEdges) :
    (D.resolution r).thickness e = 1 := by
  have hne := D.pieceThickness_pieceAt r e
  show D.pieceThickness r (D.pieceAt r e) = 1
  generalize D.pieceAt r e = x at hne ⊢
  rcases x with e | ⟨c, k⟩
  · simp [DrawnDiagram.pieceThickness, D.isPlain_of_present r hne, hD e]
  · rw [hD.pieceThickness_inr, hr] at hne ⊢
    revert hne
    revert k
    decide

/-- Every web has the circles of its segments. -/
theorem isCircleMap_mk (Γ : PlaneWeb) : IsCircleMap (Quot.mk (Touches (Γ := Γ))) :=
  ⟨Quot.mk_surjective, fun _ _ => Quot.eq⟩

/-- One pigment colours a web of thickness one. -/
theorem isColouring_const {Γ : PlaneWeb} (h : ∀ e, Γ.thickness e = 1) {N : ℕ} (a : Fin N) :
    Γ.IsColouring fun _ => {a} := by
  obtain ⟨π, hπ, ht, hh⟩ := exists_next h
  refine ⟨fun e => (Finset.card_singleton a).trans (h e).symm,
    fun e e' hne he => absurd (hh he) hne, fun e e' hne he => absurd (ht he) hne,
    fun p i => ⟨?_, ?_⟩⟩
  · rintro ⟨e, rfl, hi⟩
    exact ⟨π e, hπ e, hi⟩
  · rintro ⟨e, rfl, hi⟩
    exact ⟨π.symm e, by rw [← hπ, π.apply_symm_apply], hi⟩

/-- The sum of the variables is zero at zero. -/
theorem varSum_mem : varSum ∈ DrawnDiagram.augmentationIdeal 2 ℤ := by
  show MvPolynomial.constantCoeff (MvPolynomial.psum (Fin 2) ℤ 1) = 0
  simp [MvPolynomial.psum]

variable {D : DrawnDiagram} {r : D.State} {C : Type*} [Fintype C] [DecidableEq C]
  {c : {e : Fin (D.resolution r).numEdges // (D.resolution r).thickness e = 1} → C}
  {γ₀ : Fin (D.resolution r).numEdges → Finset (Fin 2)}
  {κ : StateSpace 2 ℤ (D.resolution r) →+ ((C → Bool) → ℤ)}

/-- **A round trip between two circles is no proper multiple** at zero. -/
theorem IsReduction.isUnit_of_sq (h : IsReduction c γ₀ κ)
    {e f : {e : Fin (D.resolution r).numEdges // (D.resolution r).thickness e = 1}}
    (hef : c e ≠ c f) {B : Module.End (SymPoly 2 ℤ) (StateSpace 2 ℤ (D.resolution r))}
    (hB : B ^ 2 = (dotMap (D.isDualWeb_resolution 2 r).separate e.1 +
      dotMap (D.isDualWeb_resolution 2 r).separate f.1 - varSum • (1 : Module.End (SymPoly 2 ℤ)
        (StateSpace 2 ℤ (D.resolution r)))) ^ 2) {n : ℤ}
    (hn : ∀ x, ∃ z, B x - n • z ∈ nullPart 2 (D.resolution r)) : IsUnit n := by
  obtain ⟨x, hx⟩ := h.surjective (unit C)
  have sign : ∀ e, ∃ s : ℤˣ, pigmentSign γ₀ e = s := fun e => by
    unfold pigmentSign
    split_ifs
    exacts [⟨1, rfl⟩, ⟨-1, rfl⟩]
  obtain ⟨s, hs⟩ := sign e
  obtain ⟨s', hs'⟩ := sign f
  have e₁ : κ ((B ^ 2) x) = ((s : ℤ) * s' * 2) • labelVar (c e) (labelVar (c f) (unit C)) := by
    have null : ∀ y : StateSpace 2 ℤ (D.resolution r), κ (varSum • y) = 0 := fun y =>
      (h.apply_eq_zero_iff _).2 (Submodule.smul_mem_smul varSum_mem trivial)
    rw [hB, pow_two, Module.End.mul_apply]
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
      map_sub, map_add, null, h.dot, hs, hs', hx, sub_zero, map_smul, labelVar_labelVar_self,
      smul_zero, labelVar_comm (c f) (c e)]
    module
  obtain ⟨z, hz⟩ := hn x
  obtain ⟨z', hz'⟩ := hn z
  have e₂ : κ ((B ^ 2) x) = (n * n) • κ z' := by
    have h₁ := add_mem (map_mem_nullPart B hz) (Submodule.smul_of_tower_mem _ n hz')
    rw [← h.apply_eq_zero_iff] at h₁
    rw [pow_two, Module.End.mul_apply, ← sub_eq_zero, ← h₁]
    simp only [map_sub, map_add, map_zsmul]
    module
  rw [e₁] at e₂
  set ℓ := Function.update (Function.update (fun _ => false) (c f) true) (c e) true with hℓ
  have e₃ := congrFun e₂ ℓ
  have e₄ : labelVar (c e) (labelVar (c f) (unit C)) ℓ = 1 := by
    have h₁ : Function.update ℓ (c e) false = Function.update (fun _ => false) (c f) true := by
      rw [hℓ, Function.update_idem]
      exact Function.update_eq_self_iff.2 (by rw [Function.update_of_ne hef])
    have h₂ : Function.update (Function.update (fun _ => false) (c f) true) (c f) false =
        fun _ => false := by
      rw [Function.update_idem]
      exact Function.update_eq_self _ _
    rw [labelVar_apply, labelVar_apply, h₁, h₂]
    simp [hℓ, unit]
  rw [Pi.smul_apply, Pi.smul_apply, e₄, smul_eq_mul, smul_eq_mul, mul_one] at e₃
  have hu : IsUnit ((s : ℤ) * s') := s.isUnit.mul s'.isUnit
  have hdvd : n * n ∣ 2 := (hu.dvd_mul_left).1 ⟨_, e₃⟩
  have hle := Int.le_of_dvd two_pos hdvd
  have h0 : n ≠ 0 := by
    rintro rfl
    simp at hdvd
  have h₁ : n < 2 := by nlinarith
  have h₂ : -2 < n := by nlinarith
  interval_cases n <;> simp_all

end FoamCat.KhRTwo

namespace FloerLinks.IsFlatStep

open FoamCat FoamCat.KhRTwo

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {D D' : DrawnDiagram} {U : Set (ℝ × ℝ)} {P : Fin 4 → ℝ × ℝ} {C : ℝ × ℝ}

/-- **The foam of a flat saddle is no proper multiple**, for two pigments at zero and in the
resolution along the orientations. -/
theorem isUnit_of_saddle (h : IsFlatStep D D' U P C) (k : Fin 4)
    (hflow : ∀ j, edgeFlow D (P (k + j)) (P (k + j + 1)) = ![-1, 0, -1, 0] j) {r : D.State}
    (hr : ∀ c, (r c : ℕ) = 0) {n : ℤ}
    (hn : ∀ x : StateSpace 2 ℤ (D.resolution r), ∃ z : StateSpace 2 ℤ (D'.resolution (h.state r)),
      StateSpace.foamMap 2 ℤ (h.stepBetween r) x - n • z ∈ nullPart 2 (D'.resolution (h.state r))) :
    IsUnit n := by
  classical
  obtain ⟨-, -, -, -, hDu, hDu'⟩ := h.disc
  obtain ⟨left, hc⟩ := h.exists_isCycleStep (h.sameOuter_state r)
  have ex := h.hasExits (h.sameOuter_state r)
  have hΓ := D.isDualWeb_resolution 2 r
  have hΓ' := D'.isDualWeb_resolution 2 (h.state r)
  rw [foamMap_polygonStep (h.isPolygonStep (h.sameOuter_state r)) hc 1 ex hΓ hΓ'] at hn
  have thin := thickness_eq_one hDu hr
  have thin' : ∀ e, (D'.resolution (h.state r)).thickness e = 1 :=
    thickness_eq_one hDu' fun c => hr _
  obtain ⟨e, f, s⟩ := exists_isSaddle (Γ := D.resolution r) (P := P) (k := k) fun j => by
    rw [h.netFlow_side r (h.corner_mem _), hflow]
  obtain ⟨e', f', s'⟩ := s.exists_back hc
  set T := (hc.slab 1).map hΓ hΓ'
  set T' := (hc.symm.slab 1).map hΓ' hΓ
  let := Fintype.ofFinite (Quot (Touches (Γ := D.resolution r)))
  let := Fintype.ofFinite (Quot (Touches (Γ := D'.resolution (h.state r))))
  by_cases hef : Quot.mk Touches e = Quot.mk Touches f
  · obtain ⟨κ, hκ⟩ := exists_isReduction (isCircleMap_mk (D'.resolution (h.state r)))
      (isColouring_const thin' 0)
    have key : ∀ (Q : Fin 4 → ℝ × ℝ) (b : Bool)
        (k : IsCycleStep (D.resolution r) (D'.resolution (h.state r)) 1 Q b), Q = P → b = left →
          (k.slab 1).map hΓ hΓ' = T := by
      rintro _ _ k rfl rfl
      rfl
    have hsq := s'.comp_sq hc.symm hΓ' hΓ
    rw [key _ _ hc.symm.symm (by simp [Function.comp_def, Fin.rev_rev]) (Bool.not_not left)] at hsq
    exact hκ.isUnit_of_sq (s.ne_of_eq hc thin thin' s' (isCircleMap_mk _) (isCircleMap_mk _) hef)
      hsq fun x => hn (T' x)
  · obtain ⟨κ, hκ⟩ := exists_isReduction (isCircleMap_mk (D.resolution r))
      (isColouring_const thin 0)
    refine hκ.isUnit_of_sq hef (s.comp_sq hc hΓ hΓ') fun x => ?_
    obtain ⟨z, hz⟩ := hn x
    refine ⟨T' z, ?_⟩
    have := map_mem_nullPart T' hz
    rwa [map_sub, map_zsmul] at this

end FloerLinks.IsFlatStep

end
