/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.Witness
import Canon.Lemmas.QuantisationTheory.SurfaceCorrespondence.TubularEmbedding

/-!
# The maps of a tubular embedding of a surface

A tubular embedding of the flat connections of a surface is given by a projection of the matrices
on the Lie algebra and by injective radial maps of the matrices and of the Lie algebra.

## Main definitions

* `KTheory.ConjugationTwisting.surfacePoint`: the point for given images of the normal vector.

## Main results

* `KTheory.ConjugationTwisting.IsSurfaceTube.exists_isRadialPair`: the two maps.
-/

noncomputable section

open Topology Module Set NormedSpace
open scoped Matrix.Norms.L2Operator

namespace KTheory.ConjugationTwisting

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {g p m d : ℕ}

variable (G) in
/-- Continuous injective maps of the matrices and of the Lie algebra that commute with the group and
keep the open rays. -/
structure IsRadialPair (Φ : Matrix n n ℂ → Matrix n n ℂ) (φ : lieSubmodule G → lieSubmodule G) :
    Prop where
  continuous_left : Continuous Φ
  isRadial_left : IsRadial Φ
  injective_left : Function.Injective Φ
  smul_left (u : G) (A : MatrixConj G) :
    (MatrixConj.mk (Φ (u • A).out) : MatrixConj G) = u • MatrixConj.mk (Φ A.out)
  continuous_right : Continuous φ
  isRadial_right : IsRadial φ
  injective_right : Function.Injective φ
  smul_right (u : G) (B : AdjointSpace G) :
    adjointPoint (φ (liePoint (u • B))) = u • adjointPoint (φ (liePoint B))

/-- The gauge action on the source of a tubular embedding, found at once. -/
local instance : SMul (Fin (m + 1) → G) (SuspendedConnection G g p m d × SourceNormal G g p m d) :=
  inferInstance

set_option synthInstance.maxHeartbeats 100000 in
/-- The gauge action on the target of a tubular embedding, found at once. -/
local instance : SMul (Fin (m + 1) → G) (CirclePower G d (m + 1) × TargetNormal G g p m d) :=
  inferInstance

/-- The point that a tubular embedding gives for a connection with a normal vector, if it moves the
matrices to `W` and the first holonomy by `w`. -/
def surfacePoint (π : MatrixConj G → AdjointSpace G) (W : SurfaceSlot g p m → MatrixConj G) (w : G)
    (y : SuspendedConnection G g p m d × SourceNormal G g p m d) :
    CirclePower G d (m + 1) × TargetNormal G g p m d :=
  (fun i => ((Fin.cons (Conjugation.mk (y.1.1.headHolonomy * w))
        (fun k => Conjugation.mk (y.1.1.tailHolonomy k)) : Fin (m + 1) → Conjugation G) i,
      WithTrivialAction.mk (y.2.out.2.2.out (.inr (.inl i)))),
    fun s => MatrixConj.mk
      ((1 + ((W s).out - (π (W s)).out.out)) * toMatrix G (y.1.1.transport s)),
    Along.mk _ (fun s => π (W s),
      WithTrivialAction.mk fun s => Sum.elim (fun h => y.2.out.2.2.out (.inl h))
        (Sum.elim (fun i => y.1.2.out i) fun k => y.2.out.2.2.out (.inr (.inr k))) s))

/-- A tubular embedding in this form. -/
theorem IsSurfaceTube.exists_eq_surfacePoint [CompactSpace G]
    {π : MatrixConj G →ₗ[ℝ] AdjointSpace G}
    {j : EquivariantMap (Fin (m + 1) → G)
      (SuspendedConnection G g p m d × SourceNormal G g p m d)
      (CirclePower G d (m + 1) × TargetNormal G g p m d)}
    {hj : IsOpenEmbedding j.1} (h : IsSurfaceTube π j hj) :
    ∃ (f : MatrixConj G → ℝ) (f₀ : AdjointSpace G → ℝ), (∀ A, 0 < f A) ∧ (∀ B, 0 < f₀ B) ∧
      Continuous f₀ ∧ ∀ y, j.1 y = surfacePoint π (fun s => f (y.2.out.1 s) • y.2.out.1 s)
        (expGroup (liePoint (f₀ y.2.out.2.1 • y.2.out.2.1))) y := by
  obtain ⟨-, -, f, f₀, hf, hf₀, hc, h⟩ := h
  refine ⟨f, f₀, hf, hf₀, hc, fun y => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h y
  refine Prod.ext (funext fun i => Prod.ext ?_ (h3 i))
    (Prod.ext (funext fun s => ?_) (Prod.ext (funext fun s => ?_) (funext fun s => (h4 s).2.2)))
  · induction i using Fin.cases with
    | zero =>
      refine injective_toMatrix (h1.trans (Eq.symm ?_))
      exact (toMatrix_mul y.1.1.headHolonomy _).trans
        (congrArg (toMatrix G y.1.1.headHolonomy * ·) (toMatrix_expGroup _))
    | succ k => exact h2 k
  · refine (h4 s).1.trans ?_
    show _ = (1 + (_ - (π (f (y.2.out.1 s) • y.2.out.1 s)).out.out)) * _
    rw [map_smul, smul_sub]
    rfl
  · exact (h4 s).2.1.trans (map_smul π _ _).symm

variable (g p m d) in
/-- A matrix and a vector of the Lie algebra over the trivial connection. -/
def trivialNormal (A : Matrix n n ℂ) (B : AdjointSpace G) :
    SuspendedConnection G g p m d × SourceNormal G g p m d :=
  (((fun _ => 1, fun _ => 1), WithTrivialAction.mk 0),
    Along.mk _ (fun _ => MatrixConj.mk A, B, WithTrivialAction.mk 0))

/-- The gauge action of a constant. -/
theorem const_smul_trivialNormal (u : G) (A : MatrixConj G) (B : AdjointSpace G) :
    (fun _ => u : Fin (m + 1) → G) • trivialNormal g p m d A.out B =
      trivialNormal g p m d (u • A).out (u • B) := by
  refine Prod.ext (Prod.ext (Prod.ext (funext fun _ => ?_) (funext fun _ => ?_)) rfl) rfl
  · show u * 1 * u⁻¹ = 1
    group
  · show u * 1 * u⁻¹ = 1
    group

/-- The first holonomy of the trivial connection. -/
theorem headHolonomy_trivialNormal (A : Matrix n n ℂ) (B : AdjointSpace G) :
    (trivialNormal g p m d A B).1.1.headHolonomy = 1 := by
  simp [trivialNormal, SurfaceConnection.headHolonomy, SurfaceConnection.transport,
    SurfaceConnection.tailHolonomy]

variable {π : MatrixConj G →ₗ[ℝ] AdjointSpace G}
  {j : EquivariantMap (Fin (m + 1) → G) (SuspendedConnection G g p m d × SourceNormal G g p m d)
    (CirclePower G d (m + 1) × TargetNormal G g p m d)}
  {f : MatrixConj G → ℝ} {f₀ : AdjointSpace G → ℝ}

/-- The matrices and the vector of the Lie algebra enter only through `W` and `w`. -/
theorem surfacePoint_trivialNormal (W : SurfaceSlot g p m → MatrixConj G) (w : G)
    (A : Matrix n n ℂ) (B : AdjointSpace G) :
    surfacePoint π W w (trivialNormal g p m d A B) =
      surfacePoint π W w (trivialNormal g p m d 0 0) :=
  rfl

/-- The vectors of the Lie algebra are moved by an injective radial equivariant map. -/
theorem exists_radial_lie [CompactSpace G] (hj : IsOpenEmbedding j.1) (hf₀ : ∀ B, 0 < f₀ B)
    (hc : Continuous f₀)
    (hjy : ∀ y, j.1 y = surfacePoint π (fun s => f (y.2.out.1 s) • y.2.out.1 s)
      (expGroup (liePoint (f₀ y.2.out.2.1 • y.2.out.2.1))) y) :
    ∃ φ : lieSubmodule G → lieSubmodule G, Continuous φ ∧ IsRadial φ ∧ Function.Injective φ ∧
      (∀ (u : G) (B : AdjointSpace G),
        adjointPoint (φ (liePoint (u • B))) = u • adjointPoint (φ (liePoint B))) ∧
      ∀ B : AdjointSpace G, expGroup (φ (liePoint B)) = expGroup (liePoint (f₀ B • B)) := by
  have h0 : ∀ A B, ((j.1 (trivialNormal g p m d A B)).1 0).1 =
      Conjugation.mk (expGroup (liePoint (f₀ B • B))) := fun A B => by
    rw [hjy]
    exact congrArg (fun x => Conjugation.mk (x * expGroup (liePoint (f₀ B • B))))
      (headHolonomy_trivialNormal A B) |>.trans (congrArg Conjugation.mk (one_mul _))
  let e : FixedPoint G × ThomSpace G 0 → Suspended G (Conjugation G) 0 := fun y =>
    (Conjugation.mk (expGroup (liePoint (f₀ y.2.1 • y.2.1))), y.2.2)
  have hB : Continuous fun y : FixedPoint G × ThomSpace G 0 => y.2.1 :=
    continuous_fst.comp continuous_snd
  have hec : Continuous e := (continuous_expGroup.comp (show Continuous
    fun y : FixedPoint G × ThomSpace G 0 => f₀ y.2.1 • liePoint y.2.1 from
      (hc.comp hB).smul hB)).prodMk (continuous_snd.comp continuous_snd)
  have hei : Function.Injective e := fun y y' hy => by
    have h1 : j.1 (trivialNormal g p m d 0 y.2.1) = j.1 (trivialNormal g p m d 0 y'.2.1) := by
      rw [hjy, hjy]
      exact congrArg (fun w => surfacePoint π _ (Conjugation.out w) _) (congrArg Prod.fst hy)
    exact Prod.ext (Subsingleton.elim _ _) (Prod.ext
      (congrArg (fun q => q.2.out.2.1) (hj.injective h1) :) (congrArg Prod.snd hy :))
  have hes : ∀ (u : G) y, e (u • y) = u • e y := fun u y => by
    refine Prod.ext ((h0 (u • (0 : MatrixConj G)).out (u • y.2.1)).symm.trans ?_) rfl
    rw [← const_smul_trivialNormal, j.2]
    exact congrArg (u • ·) (h0 _ _)
  have heo : IsOpenEmbedding e :=
    (isOpenEmbedding_family hasModel_fixedPoint_thomSpace (hasModel_suspended 0) rfl
      (fun _ => e) (hec.comp continuous_fst) fun _ _ => hei).2 ⟨0, left_mem_Icc.2 zero_le_one⟩
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ := exists_radial_of_expWitness (j := ⟨⟨e, hec⟩, hes⟩) heo
    ⟨f₀, hc, fun y => ⟨hf₀ _, rfl, toMatrix_expGroup _⟩⟩
  exact ⟨φ, h1, h2, h3, h4, fun B => congrArg (fun q => q.1.out)
    (h5 (WithTrivialAction.mk PUnit.unit, (B, WithTrivialAction.mk 0))).symm⟩

/-- The sum of the two matrices at a transport. -/
def slotSum (s : SurfaceSlot g p m) (q : CirclePower G d (m + 1) × TargetNormal G g p m d) :
    Matrix n n ℂ :=
  q.2.1.out s + (q.2.2.out.1 s).out.out

/-- It depends continuously on the point. -/
theorem continuous_slotSum (s : SurfaceSlot g p m) :
    Continuous (slotSum (G := G) (d := d) s) :=
  Continuous.add ((continuous_apply s).comp (continuous_fst.comp continuous_snd))
    (continuous_out_out.comp
      ((continuous_apply s).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))))

set_option synthInstance.maxHeartbeats 100000 in
/-- The gauge action of a constant on it. -/
theorem slotSum_const_smul (s : SurfaceSlot g p m) (u : G)
    (q : CirclePower G d (m + 1) × TargetNormal G g p m d) :
    slotSum s ((fun _ => u : Fin (m + 1) → G) • q) =
      toMatrix G u * slotSum s q * star (toMatrix G u) := by
  rw [slotSum, slotSum, mul_add, add_mul]
  rfl

/-- Its value over the trivial connection. -/
theorem slotSum_surfacePoint (s : SurfaceSlot g p m) (W : SurfaceSlot g p m → MatrixConj G) (w : G)
    (A : Matrix n n ℂ) (B : AdjointSpace G) :
    slotSum s (surfacePoint π W w (trivialNormal g p m d A B)) = 1 + (W s).out := by
  show (1 + ((W s).out - (π (W s)).out.out)) * (1 : Matrix n n ℂ) + (π (W s)).out.out =
    1 + (W s).out
  rw [mul_one]
  abel

/-- The matrices are moved by an injective radial equivariant map. -/
theorem exists_radial_matrix {w : AdjointSpace G → G} (hj : IsOpenEmbedding j.1)
    (hf : ∀ A, 0 < f A)
    (hjy : ∀ y, j.1 y = surfacePoint π (fun s => f (y.2.out.1 s) • y.2.out.1 s)
      (w y.2.out.2.1) y) :
    ∃ Φ : Matrix n n ℂ → Matrix n n ℂ, Continuous Φ ∧ IsRadial Φ ∧ Function.Injective Φ ∧
      (∀ (u : G) (A : MatrixConj G),
        (MatrixConj.mk (Φ (u • A).out) : MatrixConj G) = u • MatrixConj.mk (Φ A.out)) ∧
      ∀ (_ : SurfaceSlot g p m) (A : MatrixConj G), MatrixConj.mk (Φ A.out) = f A • A := by
  rcases isEmpty_or_nonempty (SurfaceSlot g p m) with hs | ⟨⟨s⟩⟩
  · exact ⟨id, continuous_id, isRadial_id, Function.injective_id, fun _ _ => rfl,
      fun s => isEmptyElim s⟩
  let Φ : Matrix n n ℂ → Matrix n n ℂ := fun A => f (MatrixConj.mk A) • A
  have h0 : ∀ A B, Φ A = slotSum s (j.1 (trivialNormal g p m d A B)) - 1 := fun A B => by
    rw [hjy, slotSum_surfacePoint, add_sub_cancel_left]
    rfl
  have hc : Continuous fun A : Matrix n n ℂ => trivialNormal (G := G) g p m d A 0 :=
    continuous_const.prodMk ((continuous_pi fun _ => continuous_id).prodMk continuous_const)
  refine ⟨Φ, ?_, fun A => ⟨_, hf _, rfl⟩, fun A A' hA => ?_, fun u A => ?_, fun _ _ => rfl⟩
  · exact (((continuous_slotSum s).comp (j.1.continuous.comp hc)).sub continuous_const).congr
      fun A => (h0 A 0).symm
  · have h1 : ∀ A, j.1 (trivialNormal g p m d A 0) =
        surfacePoint π (fun _ => MatrixConj.mk (Φ A)) (w 0) (trivialNormal g p m d 0 0) :=
      fun A => (hjy _).trans (surfacePoint_trivialNormal _ _ _ _)
    have h2 := hj.injective ((h1 A).trans ((congrArg (fun W => surfacePoint π
      (fun _ => MatrixConj.mk W) (w 0) (trivialNormal g p m d 0 0)) hA).trans (h1 A').symm))
    exact congrArg (fun q : SuspendedConnection G g p m d × SourceNormal G g p m d =>
      (q.2.out.1 s).out) h2
  · have h1 : slotSum s (j.1 (trivialNormal g p m d (u • A).out (u • 0))) =
        toMatrix G u * slotSum s (j.1 (trivialNormal g p m d A.out 0)) * star (toMatrix G u) := by
      rw [← const_smul_trivialNormal, j.2, slotSum_const_smul]
    show Φ (u • A).out = toMatrix G u * Φ A.out * star (toMatrix G u)
    rw [h0 _ (u • 0), h1, h0 A.out 0, mul_sub, sub_mul, mul_one, toMatrix_mul_star]

/-- A tubular embedding is given by two radial maps. -/
theorem IsSurfaceTube.exists_isRadialPair [CompactSpace G] {hj : IsOpenEmbedding j.1}
    (h : IsSurfaceTube π j hj) :
    ∃ (Φ : Matrix n n ℂ → Matrix n n ℂ) (φ : lieSubmodule G → lieSubmodule G), IsRadialPair G Φ φ ∧
      ∀ y, j.1 y = surfacePoint π (fun s => MatrixConj.mk (Φ (y.2.out.1 s).out))
        (expGroup (φ (liePoint y.2.out.2.1))) y := by
  obtain ⟨f, f₀, hf, hf₀, hc, hjy⟩ := h.exists_eq_surfacePoint
  obtain ⟨φ, hφc, hφr, hφi, hφe, hφ⟩ := exists_radial_lie hj hf₀ hc hjy
  obtain ⟨Φ, hΦc, hΦr, hΦi, hΦe, hΦ⟩ := exists_radial_matrix
    (w := fun B => expGroup (liePoint (f₀ B • B))) hj hf hjy
  refine ⟨Φ, φ, ⟨hΦc, hΦr, hΦi, hΦe, hφc, hφr, hφi, hφe⟩, fun y => ?_⟩
  rw [hjy, hφ]
  exact congrArg (fun W => surfacePoint π W _ y) (funext fun s => (hΦ s _).symm)

end KTheory.ConjugationTwisting
