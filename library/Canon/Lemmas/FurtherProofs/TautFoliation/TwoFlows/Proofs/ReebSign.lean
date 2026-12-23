/-
The sign of the differential of a contact form across its Reeb field.
-/
import Canon.Lemmas.Manifold.Orientation.SphereFrame
import Canon.Lemmas.FurtherProofs.TautFoliation.ContactPair
import Canon.Lemmas.FurtherProofs.TautFoliation.Discs.Proofs.SmallDiscs
import Canon.Lemmas.FurtherProofs.TautFoliation.Freeze.CommonField
import Canon.Lemmas.FurtherProofs.TautFoliation.Freeze.Proofs.ReebField

/-!
# The sign of a contact form across its Reeb field

The differential of a contact form of an oriented three-manifold is positive across the Reeb field,
and that of a contact form of the opposite orientation is negative.

## Main results

* `FurtherProofs.TautFoliation.IsReebField.forall_extDeriv_pos`,
  `FurtherProofs.TautFoliation.IsReebField.forall_extDeriv_neg_pos`: the signs on discs across the
  field.
-/

noncomputable section

open Module Canon GaugeAnalysis.ContactExistence
open FurtherProofs.TautFoliation.RimField (FlowDiscs)
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {o : Manifold.Orientation (𝓡 3) M} {f : M → Space}
  {x : M} {u v w : Space}

/-- A positive three-form is positive on the frame of a positive chart. -/
theorem pos_of_preservesAt {Ω : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ}
    (h : IsPositiveAt o Ω x) (hf : o.PreservesAt (Manifold.Orientation.euclidean 3) f x)
    (hu : differential (𝓡 3) (𝓡 3) f x u = EuclideanSpace.single 0 1)
    (hv : differential (𝓡 3) (𝓡 3) f x v = EuclideanSpace.single 1 1)
    (hw : differential (𝓡 3) (𝓡 3) f x w = EuclideanSpace.single 2 1) : 0 < Ω x ![u, v, w] := by
  obtain ⟨b, hb⟩ := exists_positive_basis o x
  have hdet := (Manifold.Orientation.preservesAt_euclidean_iff_det_pos finrank_euclideanSpace_fin b
    hb).1 hf
  obtain ⟨A, hA, -⟩ := hf
  let B : Space ≃ₗ[ℝ] Space := A
  let η : Space [⋀^Fin 3]→L[ℝ] ℝ := Ω x
  have hsymm {y z : Space} (h : differential (𝓡 3) (𝓡 3) f x y = z) : B.symm z = y :=
    B.symm_apply_eq.2 (((hA y).trans h).symm)
  let e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let b' : Fin 3 → Space := frame b
  have h1 := DFunLike.congr_fun ((η.toAlternatingMap.compLinearMap
    (B.symm : Space →ₗ[ℝ] Space)).eq_smul_basis_det e) (fun j => B (b' j))
  have h2 : (fun i => B.symm (B (b' i))) = b' := funext fun i => B.symm_apply_apply _
  have h3 : (fun i => B.symm (e i)) = ![u, v, w] := by
    ext1 i
    fin_cases i
    · exact (congrArg B.symm (by simp [e])).trans (hsymm hu)
    · exact (congrArg B.symm (by simp [e])).trans (hsymm hv)
    · exact (congrArg B.symm (by simp [e])).trans (hsymm hw)
  have h4 : η (fun i => B.symm (B (b' i))) =
    η (fun i => B.symm (e i)) * e.det fun j => B (b' j) := h1
  rw [h2, h3] at h4
  have h5 : 0 < e.det fun j => B (b' j) := by
    refine hdet.trans_eq (congrArg e.det (funext fun j => ?_))
    exact (hA _).symm
  have h6 : 0 < η b' := h b hb
  rw [h4] at h6
  exact (pos_iff_pos_of_mul_pos h6).2 h5

/-- A three-form that is positive for the opposite orientation is negative on the frame of a
positive chart. -/
theorem neg_of_preservesAt {Ω : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ}
    (h : IsPositiveAt (-o) Ω x) (hf : o.PreservesAt (Manifold.Orientation.euclidean 3) f x)
    (hu : differential (𝓡 3) (𝓡 3) f x u = EuclideanSpace.single 0 1)
    (hv : differential (𝓡 3) (𝓡 3) f x v = EuclideanSpace.single 1 1)
    (hw : differential (𝓡 3) (𝓡 3) f x w = EuclideanSpace.single 2 1) : Ω x ![u, v, w] < 0 := by
  refine neg_pos.1 (pos_of_preservesAt (Ω := -Ω) (fun b hb => ?_) hf hu hv hw)
  obtain ⟨b₀, h₀⟩ := exists_positive_basis (-o) x
  have hdet : b₀.det b < 0 := by
    refine lt_of_le_of_ne (not_lt.1 fun h1 => ?_) (b₀.isUnit_det b).ne_zero
    rw [← Basis.orientation_eq_iff_det_pos, h₀, hb] at h1
    exact Module.Ray.ne_neg_self _ h1.symm
  change 0 < -Ω x (frame b)
  rw [apply_frame_eq _ b b₀]
  nlinarith [h b₀ h₀]

variable {e : M → E} {k K : ℝ} {X : M → Space}
  {l : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- The contact volume on a frame that ends with the Reeb vector. -/
theorem IsReebField.contactVolume_eq (h : IsReebField o e k K X l) (u v : Space) :
    contactVolume l x ![u, v, X x] = l x ![X x] * Manifold.extDeriv (𝓡 3) l x ![u, v] := by
  have h0 (y : Space) : Manifold.extDeriv (𝓡 3) l x ![y, X x] = 0 :=
    (twoForm_swap _ _ _).trans (neg_eq_zero.2 (h.extDeriv_eq_zero x y))
  have h1 {a b c d s t : ℝ} (hb : b = 0) (hd : d = 0) : a * b - c * d + s * t = s * t := by
    simp [hb, hd]
  exact (Manifold.wedgeOne_apply_two _ l _ x u v (X x)).trans (h1 (h0 v) (h0 u))

/-- Across a positive chart in which the Reeb field is vertical the differential of the contact form
is positive. -/
theorem IsReebField.extDeriv_pos (h : IsReebField o e k K X l)
    (hf : o.PreservesAt (Manifold.Orientation.euclidean 3) f x)
    (hX : differential (𝓡 3) (𝓡 3) f x (X x) = EuclideanSpace.single 2 1)
    (hu : differential (𝓡 3) (𝓡 3) f x u = EuclideanSpace.single 0 1)
    (hv : differential (𝓡 3) (𝓡 3) f x v = EuclideanSpace.single 1 1) :
    0 < Manifold.extDeriv (𝓡 3) l x ![u, v] := by
  have h1 := pos_of_preservesAt ((isContactForm_iff.1 h.isContactForm).2 x) hf hu hv hX
  rw [h.contactVolume_eq] at h1
  exact (pos_iff_pos_of_mul_pos h1).1 (h.pos x)

/-- For a contact form of the opposite orientation it is negative. -/
theorem IsReebField.extDeriv_neg (h : IsReebField (-o) e k K X l)
    (hf : o.PreservesAt (Manifold.Orientation.euclidean 3) f x)
    (hX : differential (𝓡 3) (𝓡 3) f x (X x) = EuclideanSpace.single 2 1)
    (hu : differential (𝓡 3) (𝓡 3) f x u = EuclideanSpace.single 0 1)
    (hv : differential (𝓡 3) (𝓡 3) f x v = EuclideanSpace.single 1 1) :
    Manifold.extDeriv (𝓡 3) l x ![u, v] < 0 := by
  have h1 := neg_of_preservesAt ((isContactForm_iff.1 h.isContactForm).2 x) hf hu hv hX
  rw [h.contactVolume_eq] at h1
  exact neg_of_mul_neg_right h1 (h.pos x).le

variable {N : ℕ} {D F : FlowDiscs M N} {L τ r : ℝ}

/-- The differential is positive on positive discs across the Reeb field. -/
theorem IsReebField.forall_extDeriv_pos (h : IsReebField o e k K F.field l)
    (hD : IsSmallDiscs o e L τ r D) (hF : F.chart = D.chart) : ∀ i, ∀ x ∈ (F.chart i).source,
      ∀ v w : Space, differential (𝓡 3) (𝓡 3) (F.chart i) x v = EuclideanSpace.single 0 1 →
        differential (𝓡 3) (𝓡 3) (F.chart i) x w = EuclideanSpace.single 1 1 →
          0 < Manifold.extDeriv (𝓡 3) l x ![v, w] := fun i x hx _ _ hv hw =>
  h.extDeriv_pos (hF ▸ hD.positive i x (hF ▸ hx)) (F.vertical i x hx) hv hw

/-- For a contact form of the opposite orientation that of the opposite form is positive. -/
theorem IsReebField.forall_extDeriv_neg_pos (h : IsReebField (-o) e k K F.field l)
    (hD : IsSmallDiscs o e L τ r D) (hF : F.chart = D.chart) : ∀ i, ∀ x ∈ (F.chart i).source,
      ∀ v w : Space, differential (𝓡 3) (𝓡 3) (F.chart i) x v = EuclideanSpace.single 0 1 →
        differential (𝓡 3) (𝓡 3) (F.chart i) x w = EuclideanSpace.single 1 1 →
          0 < Manifold.extDeriv (𝓡 3) (-l) x ![v, w] := fun i x hx v w hv hw => by
  have h1 := h.extDeriv_neg (hF ▸ hD.positive i x (hF ▸ hx)) (F.vertical i x hx) hv hw
  rw [← neg_one_smul ℝ l, Manifold.extDeriv_smul]
  exact (neg_pos.2 h1).trans_eq (neg_one_mul _).symm

end FurtherProofs.TautFoliation

end
