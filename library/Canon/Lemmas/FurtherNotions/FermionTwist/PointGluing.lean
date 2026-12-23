import Canon.Lemmas.FurtherNotions.FermionTwist.PointFermion

/-!
# Gluing vacua of bordisms over a point

## Main results

* `FurtherNotions.glue_fockVacuum`: the product of two vacua with spinors inserted between them.
-/

open TopologicalSpace Set Supermanifold Module

noncomputable section

namespace FurtherNotions

open LineBordism EndValues

variable {S : Supermanifold.{0}} (hS : S.IsPoint) (s : S.space) {Y₀ Y₁ Y₂ : LineObject S}

/-- The vacuum of a bordism without closed components. -/
theorem fockVacuum_zero (B : LineBordism Y₀ Y₁) (h : Module.rank ℝ B.closedSpinors = (0 : ℕ)) :
    fockVacuum hS s B h (.constOfIsEmpty ℝ _ _ 1) = fockGlobal hS s B (Fock.mk _ 1) := by
  have := finite_closedSpinors hS s B
  refine congrArg (fockGlobal hS s B) ((Fock.vacuum_eq (isKernel_closedCoefficients hS s B)
    (finrank_eq_of_rank_eq h) (f := Fin.elim0) fun a => ?_).trans ?_)
  · exact (Matrix.det_fin_zero).symm
  · exact congrArg _ (ExteriorAlgebra.ιMulti_zero_apply _)

/-- Spinors on the outgoing object act one after the other. -/
theorem foldr_fockSpinor {B : LineBordism Y₀ Y₁} {g₁ : Germ B.core B.core}
    {g₂ : Germ Y₁.refl.core B.core} (g : IsGluing g₁ g₂) (h : g₁ = .id _) {k : ℕ}
    (b : Fin k → Y₁.Spinor) (z : Fock (endValues B s).filling) :
    (List.ofFn b).foldr (fun x y => (fockGlue g).bilinear.app ⊤ (fockSpinor hS s Y₁ x) y)
        (fockGlobal hS s B z) = fockGlobal hS s B
          ((List.ofFn fun i => (objectSpinors hS s Y₁ (b i), 0)).foldr (fun v x => Fock.act _ v x)
            z) := by
  have key (x : List Y₁.Spinor) :
      x.foldr (fun x y => (fockGlue g).bilinear.app ⊤ (fockSpinor hS s Y₁ x) y)
        (fockGlobal hS s B z) = fockGlobal hS s B
          ((x.map fun a => (objectSpinors hS s Y₁ a, 0)).foldr (fun v x => Fock.act _ v x) z) := by
    induction x with
    | nil => rfl
    | cons a x ih =>
      exact (congrArg ((fockGlue g).bilinear.app ⊤ (fockSpinor hS s Y₁ a)) ih).trans
        (glue_fockSpinor hS s g h a _)
  exact (key _).trans (congrArg (fun x : List _ => fockGlobal hS s B (x.foldr _ z))
    List.map_ofFn)

/-- The values of the spinors on the closed components at a cut. -/
theorem outgoingValue_closedCoefficients {B₁ : LineBordism Y₀ Y₁} {B : LineBordism Y₀ Y₂}
    {g : Germ B₁.core B.core} (h : LineFamily.IsIsometricGerm (.id S) B₁.family B.family g)
    {a : B.closedSpinors} {a' : Y₁.Spinor}
    (ha : (g.comp (B₁.outgoing.comp Y₁.inclGerm)).IsPullback a.1 a'.1) :
    outgoingValue B₁ s (pullSpinors h s (closedCoefficients hS s B a)) =
      objectSpinors hS s Y₁ a' := by
  have h' : LineFamily.IsIsometricGerm (.id S) Y₁.toLineFamily B.family (g.comp B₁.outgoing) :=
    h.comp B₁.isIsometricGerm_outgoing
  refine (pullSpinors_comp h B₁.isIsometricGerm_outgoing h' rfl s _).trans ?_
  rw [← Germ.comp_assoc] at ha
  exact pullSpinors_coefficients hS s h' (subset_univ _) ⟨a.1, a.2.1⟩ ha

/-- Gluing two vacua with spinors inserted where the bordisms are glued. -/
theorem glue_fockVacuum {B₁ : LineBordism Y₀ Y₁} {B₂ : LineBordism Y₁ Y₂} {B : LineBordism Y₀ Y₂}
    {g₁ : Germ B₁.core B.core} {g₂ : Germ B₂.core B.core} (g : IsGluing g₁ g₂)
    {l₁ : Germ B₁.core B₁.core} {l₂ : Germ Y₁.refl.core B₁.core} (l : IsGluing l₁ l₂)
    (hl : l₁ = .id _) {k : ℕ} (h₁ h₂ hk) (b : Fin k → Y₁.Spinor)
    {d : B.closedSpinors [⋀^Fin k]→ₗ[ℝ] ℝ}
    (hd : ∀ (a : Fin k → B.closedSpinors) (a' : Fin k → Y₁.Spinor),
      (∀ i, (g₁.comp (B₁.outgoing.comp Y₁.inclGerm)).IsPullback (a i).1 (a' i).1) →
        d a = (Matrix.of fun i j => 2 * pairing Y₁ s (objectSpinors hS s Y₁ (b i))
          (objectSpinors hS s Y₁ (a' j))).det) :
    (fockGlue g).bilinear.app ⊤ (fockVacuum hS s B₂ (k := 0) h₂ (.constOfIsEmpty ℝ _ _ 1))
      ((List.ofFn b).foldr (fun x y => (fockGlue l).bilinear.app ⊤ (fockSpinor hS s Y₁ x) y)
        (fockVacuum hS s B₁ (k := 0) h₁ (.constOfIsEmpty ℝ _ _ 1))) = fockVacuum hS s B hk d := by
  have := finite_closedSpinors hS s B
  refine (congrArg₂ (fun x y => (fockGlue g).bilinear.app ⊤ x ((List.ofFn b).foldr _ y))
    (fockVacuum_zero hS s B₂ h₂) (fockVacuum_zero hS s B₁ h₁)).trans ?_
  refine (congrArg ((fockGlue g).bilinear.app ⊤ _) (foldr_fockSpinor hS s l hl b _)).trans
    ((glue_fockGlobal hS s g _ _).trans (congrArg (fockGlobal hS s B) ?_))
  refine Reduction.map_wedge_foldr (isKernel_closedCoefficients hS s B)
    (isGlued g s).isComposite.reduction (finrank_eq_of_rank_eq hk) _ fun a => ?_
  choose a' ha' h' using fun i => exists_isPullback (g₁.comp (B₁.outgoing.comp Y₁.inclGerm))
    (subset_univ _ : B.core ⊆ (⊤ : Opens B.family.total.space)) (a i).2.1.1
  refine (hd a (fun i => ⟨a' i, ha' i⟩) h').trans ((Matrix.det_transpose _).symm.trans
    (congrArg Matrix.det (Matrix.ext fun i j => ?_)))
  have e := (endValues B₁ s).pair_filling (objectSpinors hS s Y₁ (b j), 0)
    (pullSpinors g.1.1 s (closedCoefficients hS s B (a i)))
  rw [map_zero, LinearMap.zero_apply, sub_zero] at e
  refine Eq.trans ?_ (e.symm.trans (zero_add _).symm)
  exact congrArg (fun x => 2 * pairing Y₁ s (objectSpinors hS s Y₁ (b j)) x)
    (outgoingValue_closedCoefficients hS s g.1.1 (a' := ⟨a' i, ha' i⟩) (h' i)).symm

end FurtherNotions

end
