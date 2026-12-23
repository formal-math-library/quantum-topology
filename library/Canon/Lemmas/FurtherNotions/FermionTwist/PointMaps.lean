import Canon.Lemmas.FurtherNotions.FermionTwist.PointFermion

/-!
# Spinors and vacua under maps and disjoint unions

## Main results

* `FurtherNotions.map_fockSpinor`, `FurtherNotions.map_fockVacuum`: pullbacks along maps of bordisms.
* `FurtherNotions.union_fockSpinor`, `FurtherNotions.union_fockVacuum`: disjoint unions.
-/

open TopologicalSpace Supermanifold Module

noncomputable section

namespace FurtherNotions

open LineBordism EndValues

variable {S S' : Supermanifold.{0}} {f : Supermanifold.Hom S' S} (hS' : S'.IsPoint) (hS : S.IsPoint)
  (s' : S'.space) (s : S.space) {Y' Y₀' Y₁' : LineObject S'}
  {Y Z W Y₀ Y₁ Z₀ Z₁ W₀ W₁ : LineObject S}

/-- The pullback of a spinor on an object. -/
theorem map_fockSpinor {φ : LineBordism.Map f Y'.refl Y.refl} (h : φ.IsFibrewise)
    {U : Opens Y.total.space} {b : Y.total.functions U} {a : Y.Spinor} {a' : Y'.Spinor}
    (ha : Y.inclGerm.IsPullback b a.1)
    (ha' : (φ.onSource.germ.comp Y'.inclGerm).IsPullback b a'.1) :
    (fockMap h).pullback.app ⊤ (fockSpinor hS (f s') Y a) = fockSpinor hS' s' Y' a' := by
  refine (map_fockGlobal hS hS' s' h _).trans (congrArg _ ?_)
  refine ((isIso_pullHom h s').move_spinor _).trans (congrArg _ ?_)
  exact (congrArg (fun φ => pullObject φ s' (objectSpinors hS (f s') Y a)) φ.onTarget_eq).trans
    (pullObject_objectSpinors hS φ.onSource hS' s' ha ha')

/-- A spinor on a disjoint union of objects is the sum of its restrictions. -/
theorem union_fockSpinor {φ : LineBordism.Map (.id S) Y.refl W.refl}
    {ψ : LineBordism.Map (.id S) Z.refl W.refl} (w : φ.IsUnion ψ) {U : Opens W.total.space}
    {b : W.total.functions U} {a : Y.Spinor} {a' : Z.Spinor} {a'' : W.Spinor}
    (h : W.inclGerm.IsPullback b a''.1) (ha : (φ.onSource.germ.comp Y.inclGerm).IsPullback b a.1)
    (ha' : (ψ.onSource.germ.comp Z.inclGerm).IsPullback b a'.1) : fockSpinor hS s W a'' =
      (fockUnion w).bilinear.app ⊤ (fockSpinor hS s Y a) (fockGlobal hS s Z.refl (Fock.one _)) +
        (fockUnion w).bilinear.app ⊤ (fockGlobal hS s Y.refl (Fock.one _))
          (fockSpinor hS s Z a') := by
  have e := (isUnion_pullHom w s).spinor_eq
    (pullObject_objectSpinors hS φ.onTarget hS s h (φ.onTarget_eq ▸ ha))
    (pullObject_objectSpinors hS ψ.onTarget hS s h (ψ.onTarget_eq ▸ ha'))
  refine (congrArg (fockGlobal hS s W.refl) e).trans ((map_add _ _ _).trans ?_)
  exact congrArg₂ (· + ·) (union_fockGlobal hS s w _ _).symm (union_fockGlobal hS s w _ _).symm

/-- The pullback of a vacuum. -/
theorem map_fockVacuum {B' : LineBordism Y₀' Y₁'} {B : LineBordism Y₀ Y₁}
    {φ : LineBordism.Map f B' B} (h : φ.IsFibrewise) {k : ℕ} (hk' hk)
    {p : B.closedSpinors →ₗ[ℝ] B'.closedSpinors} (hp : ∀ a, φ.onFamily.IsPullback a.1 (p a).1)
    (d : B'.closedSpinors [⋀^Fin k]→ₗ[ℝ] ℝ) :
    (fockMap h).pullback.app ⊤ (fockVacuum hS (f s') B hk (d.compLinearMap p)) =
      fockVacuum hS' s' B' hk' d := by
  have := finite_closedSpinors hS (f s') B
  have := finite_closedSpinors hS' s' B'
  refine (map_fockGlobal hS hS' s' h _).trans (congrArg _ ?_)
  refine (LinearMap.congr_fun (Fock.move_eq (isIso_pullHom h s').isIso) _).trans ?_
  refine (isIso_pullHom h s').isIso.reduction.map_vacuum _ _ _ _ (fun n g => ?_) d
  exact (congrArg _ (pullBordism_closedCoefficients hS hS' s' φ (hp n)).symm).trans
    ((isIso_pullHom h s').isIso.restrict_apply g _)

/-- The product of vacua is a vacuum of the disjoint union. -/
theorem union_fockVacuum {B : LineBordism Y₀ Y₁} {C : LineBordism Z₀ Z₁} {D : LineBordism W₀ W₁}
    {φ : LineBordism.Map (.id S) B D} {ψ : LineBordism.Map (.id S) C D} (w : φ.IsUnion ψ) {k l : ℕ}
    (hB hC hD) {p : D.closedSpinors →ₗ[ℝ] B.closedSpinors}
    {q : D.closedSpinors →ₗ[ℝ] C.closedSpinors}
    (hpq : ∀ a, φ.onFamily.IsPullback a.1 (p a).1 ∧ ψ.onFamily.IsPullback a.1 (q a).1)
    {d₁ : B.closedSpinors [⋀^Fin k]→ₗ[ℝ] ℝ} {d₂ : C.closedSpinors [⋀^Fin l]→ₗ[ℝ] ℝ}
    {d : D.closedSpinors [⋀^Fin (k + l)]→ₗ[ℝ] ℝ}
    (hd : ∀ (a : Fin k → D.closedSpinors) (b : Fin l → D.closedSpinors), (∀ i, q (a i) = 0) →
      (∀ i, p (b i) = 0) → d (Fin.append a b) = d₁ (p ∘ a) * d₂ (q ∘ b)) :
    (fockUnion w).bilinear.app ⊤ (fockVacuum hS s B hB d₁) (fockVacuum hS s C hC d₂) =
      fockVacuum hS s D hD d := by
  have := finite_closedSpinors hS s B
  have := finite_closedSpinors hS s C
  have := finite_closedSpinors hS s D
  have u := isUnion_pullHom w s
  have hp (n) := pullBordism_closedCoefficients hS hS s φ (hpq n).1
  have hq (n) := pullBordism_closedCoefficients hS hS s ψ (hpq n).2
  refine (union_fockGlobal hS s w _ _).trans (congrArg _ ?_)
  refine u.isComposite.reduction.map_wedge_vacuum (hκ := isKernel_closedCoefficients hS s B)
    (hκ' := isKernel_closedCoefficients hS s D) (hκ'' := isKernel_closedCoefficients hS s C)
    _ _ _ (p := p) (q := q) (fun n g => ?_) (fun n g => ?_) (fun a b => ?_) hd
  · exact (congrArg₂ (· + ·) (congrArg g (hp n)) rfl).trans (add_zero _)
  · exact (congrArg₂ (· + ·) rfl (congrArg g (hq n))).trans (zero_add _)
  · obtain ⟨x, ⟨hx, hx'⟩, -⟩ := u.existsUnique (closedCoefficients hS s B a)
      (closedCoefficients hS s C b)
    have ha := hx ▸ (range_closedCoefficients hS s B).le ⟨a, rfl⟩
    have hb := hx' ▸ (range_closedCoefficients hS s C).le ⟨b, rfl⟩
    obtain ⟨n, rfl⟩ := (range_closedCoefficients hS s D).ge
      ⟨(u.existsUnique_outgoing 0 0).unique ⟨(u.outgoing_left x).symm.trans ha.1,
        (u.outgoing_right x).symm.trans hb.1⟩ ⟨map_zero _, map_zero _⟩,
        (u.existsUnique_incoming 0 0).unique ⟨(u.incoming_left x).symm.trans ha.2,
        (u.incoming_right x).symm.trans hb.2⟩ ⟨map_zero _, map_zero _⟩⟩
    exact ⟨n, injective_closedCoefficients hS s B ((hp n).symm.trans hx),
      injective_closedCoefficients hS s C ((hq n).symm.trans hx')⟩

end FurtherNotions

end
