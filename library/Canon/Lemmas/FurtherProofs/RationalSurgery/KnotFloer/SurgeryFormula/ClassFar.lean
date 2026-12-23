/-
The far labels of a cyclic cone from maps over `F₂[U]` on their classes.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.ClassComparison

/-!
# The far labels from the maps of the classes

When `s` is at least every Alexander grading `vₛ` is an isomorphism of complexes, and when it is
at most every one so is `U ^ s` onto `C{j ≥ 0}`, followed in `hₛ` by a homotopy equivalence.  So
on a far label with a class map one of the two maps to the copies, read with its coefficients at
`w` or, up to homotopy, through the flip at `z`, is bijective on the plus homology.

## Main results

* `KnotFloer.SurgeryFormula.bijective_projection_shift`: a shift between regions that match.
* `KnotFloer.SurgeryFormula.isPlusQuasiIso_first`: on the labels to the right.
* `KnotFloer.SurgeryFormula.isPlusQuasiIso_second`: on the labels to the left.
-/

noncomputable section

open Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer _root_.KnotFloer.SurgeryFormula

variable {G G₀ X : Type*}

/-- The coefficient ring, polynomials in one variable over the field with two elements. -/
@[reducible] private def FU : Type := MvPolynomial (Fin 1) (ZMod 2)

/-- A translation that matches two sets of basis elements induces a bijection of their spans. -/
theorem bijective_projection_shift (r : ℤ) (P Q : Set (G × ℤ))
    (h : ∀ v a, (v, a) ∈ P ↔ (v, a - r) ∈ Q) :
    Function.Bijective (projection (infinityShift G r) P Q) := by
  let e : P ≃ Q :=
    { toFun := fun p => ⟨(p.1.1, p.1.2 - r), (h _ _).1 p.2⟩
      invFun := fun q => ⟨(q.1.1, q.1.2 + r), (h _ _).2 (by simp)⟩
      left_inv := fun p => by simp
      right_inv := fun q => by simp }
  rw [show projection (infinityShift G r) P Q = (Finsupp.domLCongr e).toLinearMap from
    lhom_ext_one fun p => (projection_shift_single r P Q p ((h _ _).1 p.2)).trans
      (Finsupp.domLCongr_single e p 1).symm]
  exact (Finsupp.domLCongr e).bijective

/-- A map homotopic to a bijective chain map followed by a homotopy equivalence is a chain map
bijective on homology. -/
theorem quasiIso_of_homotopic {V W W' : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] [AddCommGroup W'] [Module (ZMod 2) W']
    {d : Module.End (ZMod 2) V} {dW : Module.End (ZMod 2) W} {dW' : Module.End (ZMod 2) W'}
    (hd : ∀ v, d (d v) = 0) (hdW : ∀ w, dW (dW w) = 0) {q : V →ₗ[ZMod 2] W'}
    (hq : Function.Bijective q) (hqd : ∀ v, q (d v) = dW' (q v)) {e : W' →ₗ[ZMod 2] W}
    {e' : W →ₗ[ZMod 2] W'} (he : ∀ v, e (dW' v) = dW (e v)) (he' : ∀ w, e' (dW w) = dW' (e' w))
    {K : W →ₗ[ZMod 2] W} (hK : ∀ w, e (e' w) + w = K (dW w) + dW (K w))
    {K' : W' →ₗ[ZMod 2] W'} (hK' : ∀ v, e' (e v) + v = K' (dW' v) + dW' (K' v))
    {L H : V →ₗ[ZMod 2] W} (hL : ∀ v, e (q v) + L v = H (d v) + dW (H v)) :
    (∀ v, L (d v) = dW (L v)) ∧
      (∀ v, d v = 0 → L v ∈ LinearMap.range dW → v ∈ LinearMap.range d) ∧
      ∀ w, dW w = 0 → ∃ v, d v = 0 ∧ L v - w ∈ LinearMap.range dW := by
  have hL' : ∀ v, L v = e (q v) + (H (d v) + dW (H v)) := fun v => by
    rw [← hL v, ← add_assoc, ZModModule.add_self, zero_add]
  refine ⟨fun v => ?_, fun v hv hLv => ?_, fun w hw => ?_⟩
  · rw [hL' (d v), hL' v, hqd, he, hd, map_zero, zero_add, map_add dW, map_add dW, hdW, add_zero]
  · obtain ⟨w, hw⟩ := hLv
    have h₀ : dW' (q v) = 0 := by rw [← hqd, hv, map_zero]
    have h₁ : e (q v) = dW (w + H v) := by
      rw [map_add, hw, hL' v, hv, map_zero, zero_add, add_assoc, ZModModule.add_self, add_zero]
    have h₂ : q v = dW' (e' (w + H v) + K' (q v)) := by
      rw [map_add dW', ← he', ← h₁,
        show dW' (K' (q v)) = e' (e (q v)) + q v by rw [hK', h₀, map_zero, zero_add],
        ← add_assoc, ZModModule.add_self, zero_add]
    obtain ⟨z, hz⟩ := hq.2 (e' (w + H v) + K' (q v))
    exact ⟨z, hq.1 (by rw [hqd, hz, ← h₂])⟩
  · obtain ⟨v, hv⟩ := hq.2 (e' w)
    have hdv : d v = 0 := hq.1 (by rw [hqd, hv, ← he', hw, map_zero, map_zero])
    refine ⟨v, hdv, K w + H v, ?_⟩
    have hKw : e (e' w) + w = dW (K w) := by rw [hK, hw, map_zero, zero_add]
    rw [map_add, hL' v, hdv, map_zero, zero_add, hv, ← hKw, ZModModule.sub_eq_add]
    abel

variable [Finite G₀] {C : KnotComplex G} {s : ℤ} {e₀ : G₀ ≃ G}
  {f : (X →₀ FU) →ₗ[FU] (G →₀ FU)} {δ : (X →₀ FU) →ₗ[FU] (X →₀ FU)}
  {c : X → X → ℤ → ZMod 2} {c₀ : G₀ → G₀ → ℤ → ZMod 2}

/-- A map to a copy that is a quasi-isomorphism in the model is one. -/
theorem isPlusQuasiIso_of_model
    (hneg₀ : ∀ x y j, j < 0 → c₀ x y j = 0)
    (hc₀ : ∀ x y (j : ℕ), c₀ x y j = (C.differential (single (e₀ x) 1) (e₀ y)).coeff (single 0 j))
    {g : X → G₀ → ℤ → ZMod 2} {L : (X × plusLevels →₀ ZMod 2) →ₗ[ZMod 2] (bComplex C).Chain}
    (hL : ∀ v, L v =
      copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander) (levelMap g plusLevels v))
    (h : (∀ v, L (levelDifferential c plusLevels v) = (bComplex C).differential (L v)) ∧
      (∀ v, levelDifferential c plusLevels v = 0 →
        L v ∈ LinearMap.range (bComplex C).differential →
        v ∈ LinearMap.range (levelDifferential c plusLevels)) ∧
      ∀ w, (bComplex C).differential w = 0 → ∃ v, levelDifferential c plusLevels v = 0 ∧
        L v - w ∈ LinearMap.range (bComplex C).differential) :
    IsPlusQuasiIso c c₀ g := by
  obtain ⟨hd, hi, hs⟩ := h
  set Φ₀ := copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander) with hΦ₀
  have hΦd := copyModel_levelDifferential (C := C) e₀ hneg₀ hc₀
  refine ⟨fun v => Φ₀.injective ?_, fun v hv ⟨z, hz⟩ => hi v hv ⟨Φ₀ z, ?_⟩, fun w hw => ?_⟩
  · exact (hL _).symm.trans ((hd v).trans
      ((congrArg (bComplex C).differential (hL v)).trans (hΦd _).symm))
  · exact (hΦd z).symm.trans ((congrArg Φ₀ hz).trans (hL v).symm)
  · obtain ⟨v, hv, z, hz⟩ := hs (Φ₀ w) ((hΦd w).symm.trans
      ((congrArg Φ₀ hw).trans (map_zero _)))
    refine ⟨v, hv, Φ₀.symm z, Φ₀.injective ?_⟩
    exact (hΦd _).trans ((congrArg (bComplex C).differential (Φ₀.apply_symm_apply z)).trans
      (hz.trans ((congrArg (· - Φ₀ w) (hL v)).trans (map_sub Φ₀ _ _).symm)))

variable [Finite X] (hneg : ∀ x y j, j < 0 → c x y j = 0)
  (hneg₀ : ∀ x y j, j < 0 → c₀ x y j = 0)
  (hc₀ : ∀ x y (j : ℕ), c₀ x y j = (C.differential (single (e₀ x) 1) (e₀ y)).coeff (single 0 j))
  (hf : HasLevelLE f C.alexander s) (hhook : Function.Bijective (hookPart f C.alexander s))
  (hδ : ∀ x y (j : ℕ), c x y j = (δ (single x 1) y).coeff (single 0 j))
  (hfd : f ∘ₗ δ = C.differential ∘ₗ f)

include hneg hf hδ hfd in
/-- The map onto `A⁺ₛ` of a class map is a chain map. -/
theorem regionMap_levelDifferential (u : X × plusLevels →₀ ZMod 2) :
    regionMap f C.alexander (aRegion s) (levelDifferential c plusLevels u) =
      (aComplex C s).differential (regionMap f C.alexander (aRegion s) u) :=
  LinearMap.congr_fun (regionMap_comp_levelDifferential (isUpperSet_aRegion s).ordConnected
    mem_aRegion_diagonal hf hδ hneg hfd) u

include hneg hf hhook hδ hfd in
/-- The complex of a label with a class map is a complex. -/
theorem levelDifferential_sq_of_classMap (u : X × plusLevels →₀ ZMod 2) :
    levelDifferential c plusLevels (levelDifferential c plusLevels u) = 0 := by
  have hd := regionMap_levelDifferential hneg hf hδ hfd
  have hsq := LinearMap.congr_fun (aComplex C s).differential_sq
    (regionMap f C.alexander (aRegion s) u)
  rw [LinearMap.comp_apply, LinearMap.zero_apply] at hsq
  refine (bijective_regionMap_aRegion hf hhook).1 ?_
  rw [map_zero, hd, hd]
  exact hsq

include hneg hneg₀ hc₀ hf hhook hδ hfd

/-- **To the right the first map is a quasi-isomorphism.** -/
theorem isPlusQuasiIso_first (hA : ∀ v, C.alexander v ≤ s) {fv : X → G₀ → ℤ → ZMod 2}
    (hfv : ∀ x y j, fv x y j = coeffCounts f e₀ (fun _ => 0) x y j) :
    IsPlusQuasiIso c c₀ fv := by
  have hv : Function.Bijective (verticalMap C s).1 := by
    have hid : infinityShift G 0 = LinearMap.id := lhom_ext_one fun p => by simp [infinityShift]
    show Function.Bijective (projection LinearMap.id _ _)
    rw [← hid]
    refine bijective_projection_shift 0 _ _ fun v a => ?_
    have := hA v
    simp only [regionBasis, aRegion, bRegion, Set.mem_ofPred_eq, sub_zero]
    omega
  have hd : ∀ u, (verticalMap C s).1
      (regionMap f C.alexander (aRegion s) (levelDifferential c plusLevels u)) =
      (bComplex C).differential
        ((verticalMap C s).1 (regionMap f C.alexander (aRegion s) u)) := fun u =>
    (congrArg (verticalMap C s).1 (regionMap_levelDifferential hneg hf hδ hfd u)).trans
      (LinearMap.congr_fun (verticalMap C s).2.1 (regionMap f C.alexander (aRegion s) u))
  refine isPlusQuasiIso_of_model hneg₀ hc₀
    (L := (verticalMap C s).1 ∘ₗ regionMap f C.alexander (aRegion s)) (fun u => ?_) ?_
  · rw [show fv = coeffCounts f e₀ fun _ => 0 from funext₃ hfv]
    exact verticalMap_regionMap_eq e₀ u
  refine quasiIso_of_homotopic (e := LinearMap.id) (e' := LinearMap.id) (K := 0) (K' := 0)
    (H := 0) (levelDifferential_sq_of_classMap hneg hf hhook hδ hfd)
    (LinearMap.congr_fun (bComplex C).differential_sq)
    (q := (verticalMap C s).1 ∘ₗ regionMap f C.alexander (aRegion s))
    (hv.comp (bijective_regionMap_aRegion hf hhook)) hd
    (fun _ => rfl) (fun _ => rfl) (fun w => ?_) (fun w => ?_) fun w => ?_
  all_goals simp only [LinearMap.id_apply, LinearMap.zero_apply, map_zero, add_zero]
  all_goals exact ZModModule.add_self _

/-- **To the left the second map is a quasi-isomorphism**, given the homotopy with the flip. -/
theorem isPlusQuasiIso_second (hC : HasFlipEquivalence C) (hA : ∀ v, s ≤ C.alexander v)
    {fh : X → G₀ → ℤ → ZMod 2} {H : (X × plusLevels →₀ ZMod 2) →ₗ[ZMod 2] (bComplex C).Chain}
    (hH : ∀ u, (flipEquivalence C hC).1 (copyModel e₀ (fun v => -C.alexander v)
        (mem_bRegion'_iff C.alexander)
          (levelMap (coeffCounts f e₀ fun v => C.alexander v - s) plusLevels u)) +
        copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander) (levelMap fh plusLevels u) =
      H (levelDifferential c plusLevels u) + (bComplex C).differential (H u)) :
    IsPlusQuasiIso c c₀ fh := by
  have hp : Function.Bijective (projection (infinityShift G s)
      (regionBasis C.alexander (aRegion s)) (regionBasis C.alexander bRegion')) := by
    refine bijective_projection_shift s _ _ fun v a => ?_
    have := hA v
    simp only [regionBasis, aRegion, bRegion', Set.mem_ofPred_eq]
    omega
  have hd : ∀ u, projection (infinityShift G s) (regionBasis C.alexander (aRegion s))
      (regionBasis C.alexander bRegion')
        (regionMap f C.alexander (aRegion s) (levelDifferential c plusLevels u)) =
      (bComplex' C).differential (projection (infinityShift G s) _ _
        (regionMap f C.alexander (aRegion s) u)) := fun u =>
    (congrArg (projection (infinityShift G s) (regionBasis C.alexander (aRegion s))
      (regionBasis C.alexander bRegion')) (regionMap_levelDifferential hneg hf hδ hfd u)).trans
      (LinearMap.congr_fun (isGradedChainMap_projection_shift C s).1
        (regionMap f C.alexander (aRegion s) u))
  obtain ⟨⟨hed, -, -⟩, e', ⟨hed', -, -⟩, ⟨K, -, -, hK⟩, ⟨K', -, -, hK'⟩⟩ :=
    (flipEquivalence C hC).2.1
  refine isPlusQuasiIso_of_model hneg₀ hc₀
    (L := (copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander)).toLinearMap ∘ₗ
      levelMap fh plusLevels) (fun _ => rfl) ?_
  refine quasiIso_of_homotopic (e := (flipEquivalence C hC).1) (H := H)
    (levelDifferential_sq_of_classMap hneg hf hhook hδ hfd)
    (LinearMap.congr_fun (bComplex C).differential_sq)
    (q := projection (infinityShift G s) _ (regionBasis C.alexander bRegion') ∘ₗ
      regionMap f C.alexander (aRegion s))
    (hp.comp (bijective_regionMap_aRegion hf hhook)) hd (LinearMap.congr_fun hed)
    (LinearMap.congr_fun hed') (LinearMap.congr_fun hK) (LinearMap.congr_fun hK') fun u => ?_
  rw [LinearMap.comp_apply, shift_regionMap_eq hf e₀]
  exact hH u

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
