/-
Domains along isomorphisms of maps.
-/
import Canon.Bridge.Proofs.Sutured.Nice.BandSum.Site
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.Domains

/-!
# Domains along isomorphisms of maps

An isomorphism of maps that keeps the parity and the curves carries generators to generators and
domains to domains.

## Main definitions

* `FurtherProofs.BorderedSlides.KeepsCurves`: such an isomorphism.
* `FurtherProofs.BorderedSlides.Curves.map`: the curves carried along an isomorphism.

## Main results

* `FurtherProofs.BorderedSlides.KeepsCurves.isTuple_image_iff`: generators.
* `FurtherProofs.BorderedSlides.KeepsCurves.ncard_rigid`: numbers of domains.
-/

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap

noncomputable section

namespace FurtherProofs.BorderedSlides

variable {M N : SquareMap} {ι κ : Type}

/-- An isomorphism of maps keeps the parity and the curves. -/
structure KeepsCurves (φ : M.Iso N) (C : Curves M ι κ) (C' : Curves N ι κ) : Prop where
  /-- The parities agree. -/
  parity : ∀ d, N.parity (φ.toEquiv d) = M.parity d
  /-- The alpha curves agree. -/
  alpha : ∀ d, C'.alpha (φ.toEquiv d) = C.alpha d
  /-- The beta curves agree. -/
  beta : ∀ d, C'.beta (φ.toEquiv d) = C.beta d
  /-- The free crossings agree. -/
  free : ∀ d, φ.toEquiv d ∈ C'.free ↔ d ∈ C.free
  /-- The full alpha curves agree. -/
  fullA : C'.fullA = C.fullA
  /-- The full beta curves agree. -/
  fullB : C'.fullB = C.fullB

/-- The curves carried along an isomorphism of maps. -/
def Curves.map (C : Curves M ι κ) (φ : M.Iso N) : Curves N ι κ where
  alpha d := C.alpha (φ.symm.toEquiv d)
  beta d := C.beta (φ.symm.toEquiv d)
  free := φ.symm.toEquiv ⁻¹' C.free
  fullA := C.fullA
  fullB := C.fullB
  alpha_sA d := by simp [C.alpha_sA]
  alpha_fA d := by simp [C.alpha_fA]
  alpha_fB d := by simp [C.alpha_fB]
  beta_sB d := by simp [C.beta_sB]
  beta_fA d := by simp [C.beta_fA]
  beta_fB d := by simp [C.beta_fB]
  free_fA d := by simp [C.free_fA]
  free_fB d := by simp [C.free_fB]

/-- An isomorphism keeps the curves that it carries along. -/
theorem keepsCurves_map {φ : M.Iso N} (h : ∀ d, N.parity (φ.toEquiv d) = M.parity d)
    (C : Curves M ι κ) : KeepsCurves φ C (C.map φ) where
  parity := h
  alpha _ := congrArg C.alpha (φ.toEquiv.symm_apply_apply _)
  beta _ := congrArg C.beta (φ.toEquiv.symm_apply_apply _)
  free _ := iff_of_eq (congrArg (· ∈ C.free) (φ.toEquiv.symm_apply_apply _))
  fullA := rfl
  fullB := rfl

namespace KeepsCurves

variable {φ : M.Iso N} {C : Curves M ι κ} {C' : Curves N ι κ}

/-- The inverse keeps the curves. -/
theorem symm (h : KeepsCurves φ C C') : KeepsCurves φ.symm C' C where
  parity := φ.toEquiv.surjective.forall.2 fun d => by simp [SquareMap.Iso.symm, h.parity]
  alpha := φ.toEquiv.surjective.forall.2 fun d => by simp [SquareMap.Iso.symm, h.alpha]
  beta := φ.toEquiv.surjective.forall.2 fun d => by simp [SquareMap.Iso.symm, h.beta]
  free := φ.toEquiv.surjective.forall.2 fun d => by simp [SquareMap.Iso.symm, h.free]
  fullA := h.fullA.symm
  fullB := h.fullB.symm

/-- Crossings go to crossings. -/
theorem atCrossing_iff (φ : M.Iso N) {x y : M.Dart} :
    AtCrossing (φ.toEquiv x) (φ.toEquiv y) ↔ AtCrossing x y := by
  simp only [AtCrossing, ← φ.map_fA, ← φ.map_fB, φ.toEquiv.injective.eq_iff]

variable (h : KeepsCurves φ C C')
include h

/-- **Generators go to generators.** -/
theorem isTuple_image_iff {X : Set M.Dart} : IsTuple C' (φ.toEquiv '' X) ↔ IsTuple C X := by
  have hmem : ∀ {x}, φ.toEquiv x ∈ φ.toEquiv '' X ↔ x ∈ X := φ.toEquiv.injective.mem_set_image
  constructor
  · intro hX
    refine ⟨fun x hx => (h.free x).1 (hX.free (hmem.2 hx)), fun x hx => ?_, fun x hx => ?_,
      fun x hx y hy e => ?_, fun x hx y hy e => ?_, fun i hi => ?_, fun j hj => ?_⟩
    · exact hmem.1 (φ.map_fA x ▸ hX.fA_mem _ (hmem.2 hx))
    · exact hmem.1 (φ.map_fB x ▸ hX.fB_mem _ (hmem.2 hx))
    · exact (atCrossing_iff φ).1 (hX.alpha_unique _ (hmem.2 hx) _ (hmem.2 hy) (by simpa [h.alpha]))
    · exact (atCrossing_iff φ).1 (hX.beta_unique _ (hmem.2 hx) _ (hmem.2 hy) (by simpa [h.beta]))
    · obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := hX.alpha_exists i (h.fullA ▸ hi)
      exact ⟨x, hx, h.alpha x ▸ e⟩
    · obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := hX.beta_exists j (h.fullB ▸ hj)
      exact ⟨x, hx, h.beta x ▸ e⟩
  · intro hX
    refine ⟨?_, ?_, ?_, ?_, ?_, fun i hi => ?_, fun j hj => ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact (h.free x).2 (hX.free hx)
    · rintro _ ⟨x, hx, rfl⟩
      exact φ.map_fA x ▸ hmem.2 (hX.fA_mem x hx)
    · rintro _ ⟨x, hx, rfl⟩
      exact φ.map_fB x ▸ hmem.2 (hX.fB_mem x hx)
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
      exact (atCrossing_iff φ).2 (hX.alpha_unique x hx y hy (by simpa [h.alpha] using e))
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
      exact (atCrossing_iff φ).2 (hX.beta_unique x hx y hy (by simpa [h.beta] using e))
    · obtain ⟨x, hx, e⟩ := hX.alpha_exists i (h.fullA ▸ hi)
      exact ⟨_, hmem.2 hx, (h.alpha x).trans e⟩
    · obtain ⟨x, hx, e⟩ := hX.beta_exists j (h.fullB ▸ hj)
      exact ⟨_, hmem.2 hx, (h.beta x).trans e⟩

/-- Generators correspond. -/
def tupleEquiv : {X // IsTuple C X} ≃ {X // IsTuple C' X} :=
  (Equiv.Set.congr φ.toEquiv).subtypeEquiv fun _ => h.isTuple_image_iff.symm

/-- Domains correspond. -/
theorem isDomain_comp_iff {X Y : Set M.Dart} {v : N.Dart → ℤ} :
    IsDomain C.free X Y (v ∘ φ.toEquiv) ↔
      IsDomain C'.free (φ.toEquiv '' X) (φ.toEquiv '' Y) v := by
  classical
  have hcorner : ∀ d, cornerSum (v ∘ φ.toEquiv) d = cornerSum v (φ.toEquiv d) := fun d => by
    simp only [cornerSum, comp_apply, φ.map_fA, φ.map_fB]
  have hsign : ∀ d, dartSign (φ.toEquiv d) = dartSign d := fun d => by
    simp only [dartSign, h.parity]
  have hind : ∀ (X : Set M.Dart) d, ((φ.toEquiv '' X).indicator 1 (φ.toEquiv d) : ℤ) =
      X.indicator 1 d := fun X d => by
    simp only [Set.indicator_apply, φ.toEquiv.injective.mem_set_image]
    rfl
  constructor
  · intro hv
    have key : ∀ {p : N.Dart → Prop}, (∀ d, p (φ.toEquiv d)) → ∀ d, p d := fun hp d => by
      simpa using hp (φ.toEquiv.symm d)
    refine ⟨key fun d => ?_, key fun d => ?_, key fun d hd => ?_, key hv.nonneg, key fun d hd => ?_⟩
    · exact φ.map_sA d ▸ hv.sA d
    · exact φ.map_sB d ▸ hv.sB d
    · exact hv.marked d ((φ.map_marked d).1 hd)
    · rw [← hcorner, hsign, hind, hind]
      exact hv.corner d ((h.free d).1 hd)
  · intro hv
    refine ⟨fun d => ?_, fun d => ?_, fun d hd => ?_, fun d => hv.nonneg _, fun d hd => ?_⟩
    · exact (congrArg v (φ.map_sA d)).trans (hv.sA _)
    · exact (congrArg v (φ.map_sB d)).trans (hv.sB _)
    · exact hv.marked _ ((φ.map_marked d).2 hd)
    · rw [hcorner, ← hsign, ← hind X, ← hind Y]
      exact hv.corner _ ((h.free d).2 hd)

omit h in
/-- The weights agree. -/
theorem weight_comp (φ : M.Iso N) (X Y : Set M.Dart) (v : N.Dart → ℤ) :
    weight X Y (v ∘ φ.toEquiv) = weight (φ.toEquiv '' X) (φ.toEquiv '' Y) v := by
  have hsum : ∀ X : Set M.Dart, dartSum X (v ∘ φ.toEquiv) = dartSum (φ.toEquiv '' X) v := fun X =>
    (finsum_mem_image φ.toEquiv.injective.injOn).symm
  have hb : φ.toEquiv '' bigonDarts M = bigonDarts N := by
    ext d
    obtain ⟨d, rfl⟩ := φ.toEquiv.surjective d
    rw [φ.toEquiv.injective.mem_set_image]
    simp only [bigonDarts, Set.mem_ofPred_eq, ← φ.map_sA, ← φ.map_sB, φ.toEquiv.injective.eq_iff]
  rw [weight, weight, hsum, hsum, hsum, hb]

/-- **The numbers of domains agree.** -/
theorem ncard_rigid {σ : Type} (z : σ → M.Dart) (f : σ → ℤ) (c : ℤ) (X Y : Set M.Dart) :
    (rigid C'.free (φ.toEquiv ∘ z) f c (φ.toEquiv '' X) (φ.toEquiv '' Y)).ncard =
      (rigid C.free z f c X Y).ncard := by
  refine Set.ncard_congr (fun v _ => v ∘ φ.toEquiv) ?_ ?_ ?_
  · rintro v ⟨hv, hz, hw⟩
    exact ⟨h.isDomain_comp_iff.2 hv, hz, (weight_comp φ X Y v).trans hw⟩
  · exact fun v w _ _ e => φ.toEquiv.surjective.injective_comp_right e
  · rintro v ⟨hv, hz, hw⟩
    have e : (v ∘ φ.toEquiv.symm) ∘ φ.toEquiv = v := funext fun d => by simp
    exact ⟨v ∘ φ.toEquiv.symm, ⟨h.isDomain_comp_iff.1 (e.symm ▸ hv), fun j => by simpa using hz j,
      (weight_comp φ X Y _).symm.trans (e.symm ▸ hw)⟩, e⟩

end KeepsCurves

end FurtherProofs.BorderedSlides
