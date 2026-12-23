import Canon.Lemmas.FurtherNotions.FermionTwist.CliffordAlgebras
import Canon.Lemmas.FurtherNotions.FermionTwist.Fibre.GluedVacuum
import Canon.Lemmas.FurtherNotions.FermionTwist.Fibre.Spinor
import Canon.Lemmas.FurtherNotions.FermionTwist.FockModules
import Canon.Lemmas.FurtherNotions.FermionTwist.FockTwist
import Canon.Lemmas.FurtherNotions.FermionTwist.PointSections
import Canon.Lemmas.FurtherNotions.FermionTwist.PointSpinors

/-!
# Fock spaces of bordisms over a point

## Main definitions

* `FurtherNotions.fockGlobal hS s B`: the sections over a point of the Fock spaces of a bordism.
* `FurtherNotions.fockSpinor hS s Y`: the spinors on an object as elements of its algebra.
* `FurtherNotions.fockVacuum hS s B hk`: the vacua of a bordism.

## Main results

* `FurtherNotions.isCliffordAlgebra_fockSpinor`: the algebra of an object is the Clifford algebra of its
  spinors.
-/

open TopologicalSpace Supermanifold Module

noncomputable section

namespace FurtherNotions

open LineBordism EndValues

/-- Pullback along the identity. -/
theorem pullSpinors_eq_id {S : Supermanifold.{0}} {Y : LineFamily S} {A : Set Y.total.space}
    {φ : Germ A A} (h : LineFamily.IsIsometricGerm (.id S) Y Y φ) (e : φ = .id A) (s : S.space) :
    pullSpinors h s = LinearMap.id := by
  subst e
  exact LinearMap.ext (pullSpinors_id h s)

variable {S S' : Supermanifold.{0}} (hS : S.IsPoint) (s : S.space) {Y Y₀ Y₁ Y₂ : LineObject S}

/-- The elements of the Fock space of a bordism over a point as sections. -/
def fockGlobal (B : LineBordism Y₀ Y₁) :
    Fock (endValues B s).filling ≃ₗ[ℝ] (fockSystem B).sheaf.sections ⊤ :=
  (fockSystem B).global hS s

/-- The spinors on an object as elements of its algebra. -/
def fockSpinor (Y : LineObject S) : Y.Spinor →ₗ[ℝ] (fockSystem Y.refl).sheaf.sections ⊤ :=
  (fockGlobal hS s Y.refl).toLinearMap ∘ₗ (endValues Y.refl s).spinor ∘ₗ
    (objectSpinors hS s Y).toLinearMap

theorem fockSpinor_apply (a : Y.Spinor) : fockSpinor hS s Y a =
    fockGlobal hS s Y.refl ((endValues Y.refl s).spinor (objectSpinors hS s Y a)) :=
  rfl

include hS s in
theorem finite_closedSpinors (B : LineBordism Y₀ Y₁) : Module.Finite ℝ B.closedSpinors :=
  .of_injective _ (injective_closedCoefficients hS s B)

/-- The spinors on the closed components are those without boundary values. -/
theorem isKernel_closedCoefficients (B : LineBordism Y₀ Y₁) : (endValues B s).filling.IsKernel
    (Dual.eval ℝ (BordismSpinors B s) ∘ₗ closedCoefficients hS s B) :=
  isKernel (injective_closedCoefficients hS s B) (range_closedCoefficients hS s B)

/-- The vacua of a bordism. -/
def fockVacuum (B : LineBordism Y₀ Y₁) {k : ℕ} (hk : Module.rank ℝ B.closedSpinors = k) :
    (B.closedSpinors [⋀^Fin k]→ₗ[ℝ] ℝ) →ₗ[ℝ] (fockSystem B).sheaf.sections ⊤ :=
  have := finite_closedSpinors hS s B
  (fockGlobal hS s B).toLinearMap ∘ₗ
    Fock.vacuum (isKernel_closedCoefficients hS s B) (finrank_eq_of_rank_eq hk)

/-- Gluing sections. -/
theorem glue_fockGlobal {B₁ : LineBordism Y₀ Y₁} {B₂ : LineBordism Y₁ Y₂} {B : LineBordism Y₀ Y₂}
    {g₁ : Germ B₁.core B.core} {g₂ : Germ B₂.core B.core} (g : IsGluing g₁ g₂)
    (x : Fock (endValues B₂ s).filling) (y : Fock (endValues B₁ s).filling) :
    (fockGlue g).bilinear.app ⊤ (fockGlobal hS s B₂ x) (fockGlobal hS s B₁ y) =
      fockGlobal hS s B ((isGlued g s).mul x y) :=
  LocalSystem.bilinear_global hS s (fockGlue g) x y

/-- Sections over a disjoint union. -/
theorem union_fockGlobal {Z₀ Z₁ W₀ W₁ : LineObject S} {B : LineBordism Y₀ Y₁}
    {C : LineBordism Z₀ Z₁} {D : LineBordism W₀ W₁} {φ : LineBordism.Map (.id S) B D}
    {ψ : LineBordism.Map (.id S) C D} (w : φ.IsUnion ψ) (x : Fock (endValues B s).filling)
    (y : Fock (endValues C s).filling) :
    (fockUnion w).bilinear.app ⊤ (fockGlobal hS s B x) (fockGlobal hS s C y) =
      fockGlobal hS s D ((isUnion_pullHom w s).mul x y) :=
  LocalSystem.bilinear_global hS s (fockUnion w) x y

/-- The pullback of sections along a map of bordisms. -/
theorem map_fockGlobal {f : Supermanifold.Hom S' S} (hS' : S'.IsPoint) (s' : S'.space)
    {Y₀' Y₁' : LineObject S'} {B' : LineBordism Y₀' Y₁'} {B : LineBordism Y₀ Y₁}
    {φ : LineBordism.Map f B' B} (h : φ.IsFibrewise) (x : Fock (endValues B (f s')).filling) :
    (fockMap h).pullback.app ⊤ (fockGlobal hS (f s') B x) =
      fockGlobal hS' s' B' ((pullHom φ s').move x) :=
  LocalSystem.pullback_global hS (fockMap h) hS' s' x

theorem parity_fockGlobal (B : LineBordism Y₀ Y₁) (x : Fock (endValues B s).filling) :
    (fockSystem B).sheaf.parity ⊤ (fockGlobal hS s B x) = fockGlobal hS s B (Fock.parity _ x) :=
  LocalSystem.parity_global (L := fockSystem B) hS s x

theorem flat_one_eq_fockGlobal (Y : LineObject S) : (fockSystem Y.refl).flat (fockTwist.one Y) =
    fockGlobal hS s Y.refl (Fock.one _) :=
  LocalSystem.flat_eq_global (L := fockSystem Y.refl) hS s (fockTwist.one Y)

section Glue

variable {B : LineBordism Y₀ Y₁}

/-- The product with a spinor on the outgoing object. -/
theorem glue_fockSpinor {g₁ : Germ B.core B.core} {g₂ : Germ Y₁.refl.core B.core}
    (g : IsGluing g₁ g₂) (h : g₁ = .id _) (a : Y₁.Spinor) (x : Fock (endValues B s).filling) :
    (fockGlue g).bilinear.app ⊤ (fockSpinor hS s Y₁ a) (fockGlobal hS s B x) =
      fockGlobal hS s B (Fock.act _ (objectSpinors hS s Y₁ a, 0) x) :=
  (glue_fockGlobal hS s g _ x).trans (congrArg _
    ((isGlued g s).spinor_mul rfl (pullSpinors_eq_id _ h s) _ x))

/-- The product with a spinor on the incoming object. -/
theorem glue_fockSpinor' {g₁ : Germ Y₀.refl.core B.core} {g₂ : Germ B.core B.core}
    (g : IsGluing g₁ g₂) (h : g₂ = .id _) (a : Y₀.Spinor) (x : Fock (endValues B s).filling) :
    (fockGlue g).bilinear.app ⊤ (fockGlobal hS s B x) (fockSpinor hS s Y₀ a) =
      fockGlobal hS s B (-Fock.act _ (0, objectSpinors hS s Y₀ a) (Fock.parity _ x)) :=
  (glue_fockGlobal hS s g x _).trans (congrArg _
    ((isGlued g s).mul_spinor rfl (pullSpinors_eq_id _ h s) _ x))

end Glue

/-- The algebra of an object is the Clifford algebra of its spinors. -/
theorem isCliffordAlgebra_fockSpinor {g₁ g₂ : Germ Y.refl.core Y.refl.core} (g : IsGluing g₁ g₂)
    (h₁ : g₁ = .id _) (h₂ : g₂ = .id _) : Y.IsCliffordAlgebra ((fockGlue g).bilinear.app ⊤)
      (fockGlobal hS s Y.refl (Fock.one _)) (fockSpinor hS s Y) := by
  obtain ⟨Q, hQ, -⟩ := Y.existsUnique_isGreenForm hS
  have := (objectSpinors hS s Y).symm.finiteDimensional
  have := (fockGlobal hS s Y.refl).finiteDimensional
  have hi := (isGlued g s).injective_outgoing (pullSpinors_eq_id _ h₂ s)
  refine (exists_cliffordAlgebra_equiv (Q := Q) (fun x => ?_) (fun x => ?_) (fun a x y => ?_)
    (fun a x => ?_) (fun U h₀ hl hr => ?_) ?_).elim fun φ hφ => ⟨Q, φ, hQ, hφ⟩
  · obtain ⟨x, rfl⟩ := (fockGlobal hS s Y.refl).surjective x
    exact (glue_fockGlobal hS s g _ _).trans
      (congrArg _ ((isGlued g s).one_mul rfl (pullSpinors_eq_id _ h₁ s) x))
  · obtain ⟨x, rfl⟩ := (fockGlobal hS s Y.refl).surjective x
    exact (glue_fockGlobal hS s g _ _).trans
      (congrArg _ ((isGlued g s).mul_one rfl (pullSpinors_eq_id _ h₂ s) x))
  · obtain ⟨x, rfl⟩ := (fockGlobal hS s Y.refl).surjective x
    obtain ⟨y, rfl⟩ := (fockGlobal hS s Y.refl).surjective y
    refine (congrArg (fun z => (fockGlue g).bilinear.app ⊤ z (fockGlobal hS s Y.refl y))
      (glue_fockSpinor hS s g h₁ a x)).trans ((glue_fockGlobal hS s g _ y).trans ?_)
    refine (congrArg _ ((isGlued g s).act_mul_left _ x y)).trans ?_
    exact (glue_fockSpinor hS s g h₁ a _).symm.trans
      (congrArg ((fockGlue g).bilinear.app ⊤ (fockSpinor hS s Y a))
        (glue_fockGlobal hS s g x y).symm)
  · obtain ⟨x, rfl⟩ := (fockGlobal hS s Y.refl).surjective x
    refine (congrArg ((fockGlue g).bilinear.app ⊤ (fockSpinor hS s Y a))
      (glue_fockSpinor hS s g h₁ a x)).trans ((glue_fockSpinor hS s g h₁ a _).trans ?_)
    refine (congrArg _ (Fock.act_act _ _ x)).trans
      ((map_smul (fockGlobal hS s Y.refl) _ x).trans ?_)
    exact congrArg (· • fockGlobal hS s Y.refl x)
      ((endsForm_left _).trans ((isGreenForm_iff hS s).1 hQ a).symm)
  · have hU : U.comap (fockGlobal hS s Y.refl).toLinearMap = ⊤ := eq_top_of_one_mem rfl hi h₀
      (fun a x hx => ?_) fun a x hx => ?_
    · exact top_unique fun x _ => by
        obtain ⟨x, rfl⟩ := (fockGlobal hS s Y.refl).surjective x
        exact hU.ge (Submodule.mem_top (x := x))
    · obtain ⟨a, rfl⟩ := (objectSpinors hS s Y).surjective a
      exact (congrArg (· ∈ U) (glue_fockSpinor hS s g h₁ a x)).mp (hl a _ hx)
    · obtain ⟨a, rfl⟩ := (objectSpinors hS s Y).surjective a
      exact neg_mem_iff.1 ((congrArg (· ∈ U) (glue_fockSpinor' hS s g h₂ a x)).mp (hr a _ hx))
  · rw [(objectSpinors hS s Y).finrank_eq, ← (fockGlobal hS s Y.refl).finrank_eq]
    exact two_pow_le_finrank rfl

end FurtherNotions

end
