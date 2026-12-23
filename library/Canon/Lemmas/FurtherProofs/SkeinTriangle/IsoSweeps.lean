/-
Sweeps which are isomorphisms of the homology.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Homology
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.CopiedSweeps
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.InnerParts
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.SweepNumbers
import Canon.Lemmas.FurtherProofs.SingularCube.Triangle

/-!
# Sweeps which are isomorphisms of the homology

A sweep of a part between two equal slices begins and ends with long necks at two inner walls.  The
numbers of its solutions form a matrix.  Whether this is an isomorphism of the homology does not
depend on the sweep, but only on the data inside of the two walls.  It is the same for two orbifolds
which are different outside of these walls only.

## Main definition

* `FurtherProofs.SkeinTriangle.IsIsoSweep`: some sweep is an isomorphism of the homology.

## Main results

* `FurtherProofs.SkeinTriangle.IsIsoSweep.isHomologyIso`: then all sweeps are isomorphisms.
* `FurtherProofs.SkeinTriangle.isIsoSweep_of_isReplica`: sweeps in other orbifolds.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function
open FurtherProofs.InstantonKnot (Slab)

noncomputable section

namespace FurtherProofs.SkeinTriangle

open Orbifold OrbifoldSpace Bordism SingularCube

/-- A change of signs and homotopies do not matter. -/
theorem isHomologyIso_of_sign {A : Type*} [AddCommGroup A] {d e ψ φ : A →+ A} {s : ℤˣ}
    (he : ∀ a, e (e a) = a) (hd : ∀ a, d (e a) = (s : ℤ) • e (d a))
    (hφ : ∀ a, d a = 0 → ∃ b, φ a = e (ψ a) + d b) (h : IsHomologyIso d d ψ) :
    IsHomologyIso d d φ := by
  have hd' (a : A) : d ((s : ℤ) • e a) = e (d a) := by
    rw [map_zsmul, hd, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
  refine ⟨fun a b ha hb => ?_, fun b hb => ?_⟩
  · obtain ⟨c, hc⟩ := hφ a ha
    refine h.1 a ((s : ℤ) • e (b - c)) ha ?_
    rw [hd', map_sub, hb, hc, add_sub_cancel_right, he]
  · obtain ⟨a, c, ha, hc⟩ := h.2 (e b) (by rw [hd, hb, map_zero, smul_zero])
    obtain ⟨c', hc'⟩ := hφ a ha
    refine ⟨a, (s : ℤ) • e c - c', ha, ?_⟩
    rw [hc', map_sub, hd', ← he b, ← hc, map_add]
    abel

open FloerSlice Matrix in
/-- Two matrices which are the same up to homotopy and signs. -/
theorem isHomologyIso_iff {N : FloerSlice} {A B m : Matrix N.Generator N.Generator ℤ}
    {σ : N.Generator → ℤ} {s : ℤˣ} (hσ : ∀ x, σ x * σ x = 1)
    (hd : ∀ x y, N.differential x y ≠ 0 → σ x = s * σ y)
    (h : ∀ x y, A x y - σ y * B x y =
      ∑ z, N.differential x z * m z y - ∑ z, m x z * N.differential z y) :
    IsHomologyIso N.boundary N.boundary (ofMatrix A) ↔
      IsHomologyIso N.boundary N.boundary (ofMatrix B) := by
  let E : Matrix N.Generator N.Generator ℤ := .diagonal σ
  have hE : E * E = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg _ (funext hσ)
  have hE' : E * N.differential = (s : ℤ) • (N.differential * E) := by
    ext x y
    rw [Matrix.smul_apply, diagonal_mul, mul_diagonal]
    by_cases h0 : N.differential x y = 0
    · simp [h0]
    · rw [hd x y h0, smul_eq_mul]
      ring
  have hA : A = B * E + (N.differential * m - m * N.differential) := by
    ext x y
    rw [Matrix.add_apply, mul_diagonal, Matrix.sub_apply, mul_apply, mul_apply, ← h x y]
    ring
  have h1 (a : N.Chain) : ofMatrix E (ofMatrix E a) = a := DFunLike.coe_injective <| by
    rw [coe_ofMatrix, coe_ofMatrix, vecMul_vecMul, hE, vecMul_one]
  have h2 (a : N.Chain) : N.boundary (ofMatrix E a) = (s : ℤ) • ofMatrix E (N.boundary a) :=
    DFunLike.coe_injective <| by
      rw [Finsupp.coe_smul, boundary, coe_ofMatrix, coe_ofMatrix, coe_ofMatrix, coe_ofMatrix,
        vecMul_vecMul, hE', vecMul_smul, vecMul_vecMul]
  have h3 (a : N.Chain) (ha : N.boundary a = 0) :
      ofMatrix A a = ofMatrix E (ofMatrix B a) + N.boundary (-ofMatrix m a) :=
    DFunLike.coe_injective <| by
      have ha' : ⇑a ᵥ* N.differential = 0 := (coe_ofMatrix _ _).symm.trans (congrArg _ ha)
      rw [map_neg, Finsupp.coe_add, Finsupp.coe_neg, boundary, coe_ofMatrix, coe_ofMatrix,
        coe_ofMatrix, coe_ofMatrix, coe_ofMatrix, hA, vecMul_add, vecMul_sub, ← vecMul_vecMul,
        ← vecMul_vecMul, ha', zero_vecMul, zero_sub, vecMul_vecMul, vecMul_vecMul]
  refine ⟨isHomologyIso_of_sign h1 h2 fun a ha => ⟨(s : ℤ) • ofMatrix E (ofMatrix m a), ?_⟩,
    isHomologyIso_of_sign h1 h2 fun a ha => ⟨_, h3 a ha⟩⟩
  have h4 : N.boundary ((s : ℤ) • ofMatrix E (ofMatrix m a)) =
      ofMatrix E (N.boundary (ofMatrix m a)) := by
    rw [map_zsmul, h2, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
  rw [h3 a ha, map_add, h1, h4, map_neg, map_neg]
  abel

variable {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r c : ℝ} {S : Slab r} {N J H H' : FloerSlice}
  {K K' : Wall F N.datum r} {w : Wall F J.datum r} {v : Wall F H.datum r} {v' : Wall F H'.datum r}
  {p : Passage K K'} {L : WallPart (fun _ : Unit => w) fun _ => 1}
  {I : WallPart (fun _ : Unit => v) fun _ => 1} {I' : WallPart (fun _ : Unit => v') fun _ => 1}
  {V : Family I.bundle Unit} {V' : Family I'.bundle Unit} {P : Family p.bundle ℝ}
  {Q : Family L.bundle ℝ} {a : p.toWallPart.Inner I} {a' : p.toWallPart.Inner I'}
  {b : L.Inner I} {b' : L.Inner I'}

theorem _root_.FurtherProofs.Orbifold.WallPart.IsSweep.mono
    (h : p.IsSweep a.neck a'.neck S V V' P c) {c' : ℝ} (hc : c ≤ c') :
    p.IsSweep a.neck a'.neck S V V' P c' :=
  ⟨h.1.mono hc, h.2.imp fun _ h => h.imp_left fun h => h.mono hc,
    h.3.imp fun _ h => h.imp_left fun h => h.mono hc⟩

/-- **Some sweep is an isomorphism** of the homology. -/
def IsIsoSweep (a : p.toWallPart.Inner I) (a' : p.toWallPart.Inner I') (S : Slab r)
    (V : Family I.bundle Unit) (V' : Family I'.bundle Unit) (c : ℝ) : Prop :=
  ∃ (P : Family p.bundle ℝ) (hP : p.IsSweep a.neck a'.neck S V V' P c),
    IsHomologyIso N.boundary N.boundary (ofMatrix fun x y =>
      p.signs.number hP.isAlmostComplete.isIn.toIsOver univ (limits (fun _ => x) fun _ => y))

/-- **Then all sweeps are isomorphisms.** -/
theorem IsIsoSweep.isHomologyIso (h : IsIsoSweep a a' S V V' c)
    (hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M) (hc : 2 ≤ c) (hr : c + 4 ≤ r)
    (hS : c + 2 ≤ S.lower) (hS' : S.upper + (c + 2) ≤ 2 * r) (hV : I.IsComplete V c)
    (hVd : V.HasDimensionsAlong I.ends ⊤ 1) (hV' : I'.IsComplete V' c)
    (hVd' : V'.HasDimensionsAlong I'.ends ⊤ 1) (hP : p.IsSweep a.neck a'.neck S V V' P c) :
    IsHomologyIso N.boundary N.boundary (ofMatrix fun x y =>
      p.signs.number hP.isAlmostComplete.isIn.toIsOver univ (limits (fun _ => x) fun _ => y)) := by
  obtain ⟨P', hP', h⟩ := h
  obtain ⟨m, hm⟩ := Passage.exists_sub_eq_of_isSweep hM H.isMorse H'.isMorse
    (Sum.rec (fun _ => H.isMorse) (Sum.rec (fun _ => N.isMorse) fun _ => N.isMorse))
    (Sum.rec (fun _ => H'.isMorse) (Sum.rec (fun _ => N.isMorse) fun _ => N.isMorse))
    (Sum.rec (fun _ => H.exists_detects)
      (Sum.rec (fun _ => N.exists_detects) fun _ => N.exists_detects))
    (Sum.rec (fun _ => H'.exists_detects)
      (Sum.rec (fun _ => N.exists_detects) fun _ => N.exists_detects)) hc hr hS hS' hV hVd hV' hVd'
      (P := fun b => cond b P P') (Bool.rec hP' hP)
  exact (isHomologyIso_iff (σ := fun _ => 1) (s := 1) (fun _ => rfl) (fun _ _ _ => rfl)
    fun x y => (congrArg _ (one_mul _)).trans (hm x y)).2 h

section Copies

variable {M₁ : Type} [TopologicalSpace M₁] [T2Space M₁] [MeasurableSpace M₁] [BorelSpace M₁]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M₁] {T₁ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M₁ 4}
  {F₁ : QuaternionBundle T₁} {v₁ : Wall F₁ H.datum r} {v₁' : Wall F₁ H'.datum r}
  {I₁ : WallPart (fun _ : Unit => v₁) fun _ => 1} {I₁' : WallPart (fun _ : Unit => v₁') fun _ => 1}
  {V₁ : Family I₁.bundle Unit} {V₁' : Family I₁'.bundle Unit}
  {i : OpenPartialHomeomorph M₁ M} {U : M₁ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {C : Set M₁} {G : T₁.Stretch}

/-- **Sweeps of corresponding parts** are isomorphisms for both of them. -/
theorem isIsoSweep_of_isReplica {K₁ K₁' : Wall F₁ N.datum r} {p₁ : Passage K₁ K₁'}
    {a₁ : p₁.toWallPart.Inner I₁} {a₁' : p₁.toWallPart.Inner I₁'}
    (hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M) (hM₁ : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M₁)
    (hp : p₁.toWallPart.IsReplica p.toWallPart i C) (hF : F₁.IsReplica F i U C G)
    (hv : v₁.IsReplica v i C) (hv' : v₁'.IsReplica v' i C) (hCI : ∀ x ∈ C, x ∉ I₁.part)
    (hCI' : ∀ x ∈ C, x ∉ I₁'.part) (hc : 4 ≤ c) (hr : c + 2 ≤ r) (hS : c ≤ S.lower)
    (hS' : S.upper + c ≤ 2 * r) (hV : I.IsComplete V c) (hV' : I'.IsComplete V' c)
    (hV₁ : I₁.IsComplete V₁ c) (hV₁' : I₁'.IsComplete V₁' c) (h : WallPart.IsCopy i V₁ V)
    (h' : WallPart.IsCopy i V₁' V')
    (hiso : ∀ {P} (hP : p.IsSweep a.neck a'.neck S V V' P (c + 7)),
      IsHomologyIso N.boundary N.boundary (ofMatrix fun x y =>
        p.signs.number hP.isAlmostComplete.isIn.toIsOver univ (limits (fun _ => x) fun _ => y))) :
    IsIsoSweep a₁ a₁' S V₁ V₁' (c + 7) := by
  obtain ⟨P, hP, P₁, hP₁, hPP⟩ := WallPart.exists_isSweep_number_eq a.neck a₁.neck a'.neck a₁'.neck
    hp hF hv hv' hM hM₁ (S := S) (c := c) (Sum.rec (fun _ => N.isMorse) fun _ => N.isMorse)
    H.isMorse H'.isMorse (Sum.rec (fun _ => N.exists_detects) fun _ => N.exists_detects)
    H.exists_detects H'.exists_detects hc hr hS hS' hCI hCI' hV hV₁ h hV' hV₁' h'
  obtain ⟨e, he⟩ := hPP p.signs p₁.signs
  refine ⟨P₁, hP₁, (isHomologyIso_iff (σ := fun _ => e) (s := 1) (m := 0) (fun _ => by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]) (fun _ _ _ => (one_mul _).symm)
    fun x y => ?_).2 (hiso hP)⟩
  rw [he]
  simp

end Copies

end FurtherProofs.SkeinTriangle
