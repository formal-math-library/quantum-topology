/-
Maps of tori and homeomorphisms that keep the heights of foliations.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.GluedFoliation
import Canon.Lemmas.FurtherProofs.GraphManifold.TorusHeights

/-!
# Maps that keep heights

The heights on the torus can be compared on the plane, and taut foliations go along homeomorphisms.

## Main results

* `GraphManifold.IsTorusFunction.sameOrder_torusHeights`: maps of the torus that come from the
  plane.
* `GraphManifold.IsTautFoliation.homeomorph`, `GraphManifold.IsProductNear.homeomorph`: taut
  foliations and their products near the boundary go along homeomorphisms.
-/

open Topology Set Real

noncomputable section

namespace FurtherProofs.GraphManifold

/-- The order of functions on a quotient is that on the covering space. -/
theorem SameOrder.of_comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {q : X → Y}
    (hq : IsOpenMap q) {x : X} {f g : Y → ℝ} (h : SameOrder x (f ∘ q) (g ∘ q)) :
    SameOrder (q x) f g :=
  (hq.prodMap hq).nhds_le (x, x) h

variable {ρ ρ' : Lattice →* (ℝ ≃o ℝ)} {v v' : Fin 2 → ℤ} {f f' : (Fin 2 → ℝ) → ℝ}

/-- On the plane the heights of a torus function have its order. -/
theorem IsTorusFunction.sameOrder_torusOfAngles (hf : IsTorusFunction ρ v f) (z : Fin 2 → ℝ) :
    SameOrder z (torusHeights f (torusOfAngles z) ∘ torusOfAngles) f := by
  obtain ⟨n, hn⟩ := exists_anglesNear_torusOfAngles z
  refine .trans (.of_eventuallyEq ?_) (.of_strictMono (ρ (.ofAdd n)).strictMono z f)
  filter_upwards [hn] with w hw
  exact (congrArg f hw).trans (hf.map_add w n)

/-- Maps of the torus that come from the plane keep the order if their lifts do. -/
theorem IsTorusFunction.sameOrder_torusHeights (hf : IsTorusFunction ρ v f)
    (hf' : IsTorusFunction ρ' v' f') {κ : (Fin 2 → ℝ) → Fin 2 → ℝ} (hκ : Continuous κ)
    {k : Circle × Circle → Circle × Circle} (hk : ∀ w, k (torusOfAngles w) = torusOfAngles (κ w))
    {z : Fin 2 → ℝ} (h : SameOrder z f (f' ∘ κ)) :
    SameOrder (torusOfAngles z) (torusHeights f (torusOfAngles z))
      (torusHeights f' (k (torusOfAngles z)) ∘ k) := by
  refine .of_comp isLocalHomeomorph_torusOfAngles.isOpenMap ?_
  refine (hf.sameOrder_torusOfAngles z).trans (h.trans ?_)
  have h1 := (hf'.sameOrder_torusOfAngles (κ z)).symm.comp hκ.continuousAt
  rwa [Function.comp_assoc, show torusOfAngles ∘ κ = k ∘ torusOfAngles from
    funext fun w => (hk w).symm, ← hk] at h1

/-- Where a torus function increases with the second angle, up to the sign `ε`. -/
theorem IsTorusFunction.sameOrder_angleNear (hf : IsTorusFunction ρ v f) {ε : ℝ} {z : Fin 2 → ℝ}
    (h : SameOrder z f fun w => ε * w 1) :
    SameOrder (torusOfAngles z) (torusHeights f (torusOfAngles z)) fun y =>
      ε * angleNear (torusOfAngles z).2 y.2 := by
  refine .of_comp isLocalHomeomorph_torusOfAngles.isOpenMap ?_
  refine (hf.sameOrder_torusOfAngles z).trans (h.trans ?_)
  obtain ⟨n, hn⟩ := exists_angleNear_exp (z 1)
  refine (SameOrder.of_strictMono (u := fun t => t + ε * n) (fun _ _ h => by simpa using h) z
    fun w : Fin 2 → ℝ => ε * w 1).symm.trans (.of_eventuallyEq ?_)
  filter_upwards [(continuous_apply 1).continuousAt.eventually hn] with w hw
  exact (mul_add ε (w 1) n).symm.trans (congrArg (ε * ·) hw.symm)

section Homeomorph

variable {X Y N : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace N]
  {H : X → X → ℝ} {E : Set X}

/-- **Taut foliations go along homeomorphisms.** -/
theorem IsTautFoliation.homeomorph (h : IsTautFoliation H E) (e : X ≃ₜ Y) :
    IsTautFoliation (fun x y => H (e.symm x) (e.symm y)) (e '' E) := fun y hy => by
  obtain ⟨x, rfl⟩ := e.surjective y
  have hE : ∀ x ∉ E, e x ∉ e '' E := fun x hx => by simpa using hx
  have h1 : ∀ x, SameOrder x ((fun y => H (e.symm (e x)) (e.symm y)) ∘ e) (H x) := fun x => by
    simpa [Function.comp_def] using SameOrder.refl x (H x)
  obtain ⟨h2, h3⟩ := h x fun hx => hy ⟨x, hx, rfl⟩
  exact ⟨(isFoliatedAt_iff_of_isOpenEmbedding e.isOpenEmbedding h1).2 h2,
    h3.map e.isEmbedding hE fun x _ => h1 x⟩

/-- Products near the boundary go along homeomorphisms. -/
theorem IsProductNear.homeomorph {a : N → X} {k : N → N → ℝ} (h : IsProductNear H a k E)
    (e : X ≃ₜ Y) : IsProductNear (fun x y => H (e.symm x) (e.symm y)) (e ∘ a) k (e '' E) := by
  obtain ⟨c, hc, hca, hcE, hcH⟩ := h
  refine ⟨e ∘ c, e.isOpenEmbedding.comp hc, fun y => congrArg e (hca y), ?_, fun y r hr => ?_⟩
  · rw [range_comp]
    exact (disjoint_image_iff e.injective).2 hcE
  · simpa [Function.comp_def] using hcH y r hr

end Homeomorph

end FurtherProofs.GraphManifold
