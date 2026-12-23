/-
Maximal categories of boundary conditions over a semisimple closed algebra.
-/
import Canon.Lemmas.Frobenius.OpenClosed.BoundaryKaroubi
import Canon.Lemmas.OpenClosedTFT.SemisimpleClassification
import Canon.Lemmas.OpenClosedTFT.SpectrumPoints
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Maximality is checked at the points of space-time

Let the closed algebra of an open-closed theory be semisimple over `ℂ`. Its category of boundary
conditions is maximal exactly when it has finite direct sums, idempotents split and every point of
space-time supports a boundary condition (Moore–Segal, §3). One direction adjoins a boundary
condition at a point that supports none. For the other one a simple boundary condition is chosen
at each point; every boundary condition of an enlargement is a sum of copies of these.

## Main statements

* `FurtherNotions.BoundaryMaximal.isMaximal_iff_forall_points`: the criterion.
-/

open CategoryTheory Limits Module OpenClosed OpenClosedTFT

universe u v w

namespace FurtherNotions.BoundaryMaximal

variable {C : CommFrobeniusAlgebra.{0, w} ℂ} {B : Type u} [Category.{v} B] [Preadditive B]
  [Linear ℂ B]

/-- A semisimple commutative Frobenius algebra is the functions on its points. -/
theorem exists_algEquiv_points [IsSemisimpleRing C] [DecidableEq C.Points] :
    ∃ φ : C ≃ₐ[ℂ] (C.Points → ℂ), ∀ x : C.Points, φ.symm (Pi.single x 1) = (x : C) := by
  have := C.isFrobeniusForm.finite
  obtain ⟨N, ⟨φ₀⟩⟩ := exists_algEquiv_pi (k := ℂ) (C := C)
  obtain ⟨p, hp⟩ := exists_pointsEquiv φ₀
  refine ⟨φ₀.trans (AlgEquiv.piCongrLeft' ℂ (fun _ => ℂ) p), fun x => ?_⟩
  obtain ⟨i, rfl⟩ := p.surjective x
  rw [hp i]
  refine congrArg φ₀.symm (funext fun j => ?_)
  simp [AlgEquiv.piCongrLeft'_symm_apply, Pi.single_apply]

/-- Over a semisimple closed algebra a category of boundary conditions is maximal exactly when it
is additive with split idempotents and every point of space-time supports one of its objects. -/
theorem isMaximal_iff_forall_points [IsSemisimpleRing C] (T : BoundaryTheory C B) :
    T.IsMaximal ↔ HasFiniteBiproducts B ∧ IsIdempotentComplete B ∧
      ∀ x : C.Points, ∃ b : B, T.toEnd b (x : C) ≠ 0 := by
  classical
  have : Fintype C.Points := Fintype.ofFinite _
  obtain ⟨φ, hφ⟩ := exists_algEquiv_points (C := C)
  have H := T.boundaryHyp
  refine ⟨fun hT => ⟨hT.hasFiniteBiproducts, hT.isIdempotentComplete, fun x => ?_⟩,
    fun ⟨_, _, hsupp⟩ => ⟨hasZeroObject_of_hasFiniteBiproducts B, inferInstance, inferInstance,
      fun B' _ _ _ T' F _ _ _ _ hres => ⟨fun b => ?_⟩⟩⟩
  · by_contra hx
    push Not at hx
    obtain ⟨t, e, H'⟩ := H.exists_extension φ (i := x) fun b => (hφ x).symm ▸ hx b
    have := hT.essSurj_of_isRestriction (AdjoinPoint ℂ B)
      { finite := H'.finite
        boundaryTrace := _
        boundaryTrace_comm := H'.cyclic
        nondegenerate := H'.nondegenerate
        toEnd a := AlgHom.ofLinearMap _ (H'.map_one a) fun c d => by
          rw [End.mul_def, mul_comm c d]
          exact H'.map_mul a d c
        central := H'.central
        adjoint := _
        adjoint_spec := H'.adjoint
        cardy a b n e e' h ψ := H'.cardy a b n e e' (fun ν μ => h μ ν) ψ }
      (AdjoinPoint.inclusion ℂ B) ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    obtain ⟨b, ⟨i⟩⟩ := this.mem_essImage (⟨none⟩ : AdjoinPoint ℂ B)
    exact (AdjoinPoint.isEmpty_iso (k := ℂ) b).false i.symm
  · obtain ⟨S, hS⟩ := H.exists_simple_family φ fun x =>
      (hsupp x).imp fun b hb => (hφ x).symm ▸ hb
    obtain ⟨D⟩ := T'.boundaryHyp.nonempty_decomposition φ (fun x => F.obj (S x))
      (fun x => (hres.2 (S x) _).trans ((congrArg F.map (hS x).1).trans (F.map_id _)))
      (fun x h => (hS x).2.1 (F.map_injective (by rw [F.map_id, h, F.map_zero])))
      (fun x f => by
        obtain ⟨g, rfl⟩ := F.map_surjective f
        obtain ⟨c, hc⟩ := (hS x).2.2 g
        exact ⟨c, by rw [hc, F.map_smul, F.map_id]⟩) b
    let Y : Fin D.n → B := fun j => S (D.idx j)
    refine ⟨⨁ Y, ⟨⟨∑ j, F.map (biproduct.π Y j) ≫ D.ι j, ∑ j, D.π j ≫ F.map (biproduct.ι Y j),
      ?_, ?_⟩⟩⟩
    · have h : ∀ i j, (F.map (biproduct.π Y i) ≫ D.ι i) ≫ D.π j ≫ F.map (biproduct.ι Y j) =
          if i = j then F.map (biproduct.π Y j ≫ biproduct.ι Y j) else 0 := fun i j => by
        split_ifs with hij
        · subst hij
          simp only [Category.assoc, F.map_comp]
          rw [← Category.assoc (D.ι i), D.ι_π, Category.id_comp]
        · simp only [Category.assoc]
          rw [← Category.assoc (D.ι i), D.ι_π_ne i j hij, zero_comp, comp_zero]
      simp only [Preadditive.sum_comp, Preadditive.comp_sum, h, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      rw [← F.map_sum, biproduct.total, F.map_id]
    · have h : ∀ i j, (D.π i ≫ F.map (biproduct.ι Y i)) ≫ F.map (biproduct.π Y j) ≫ D.ι j =
          if i = j then D.π j ≫ D.ι j else 0 := fun i j => by
        simp only [Category.assoc]
        rw [← Category.assoc (F.map _) (F.map _), ← F.map_comp]
        split_ifs with hij
        · subst hij
          rw [biproduct.ι_π_self, F.map_id, Category.id_comp]
        · rw [biproduct.ι_π_ne _ hij, F.map_zero, zero_comp, comp_zero]
      simp only [Preadditive.sum_comp, Preadditive.comp_sum, h, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      exact D.total

end FurtherNotions.BoundaryMaximal
