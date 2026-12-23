/-
A common regular projection of two links which is prescribed on a plane.
-/
import Canon.Diagram.Projection
import Canon.Lemmas.Diagram.ExistsRegular
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Knot.AmbientEquivalence

/-!
# Projecting two links along one direction

Two links in `ℝ³` have regular projections along one and the same direction, which may be taken
as close as we like to a given direction.  Moreover the linear automorphism of space which makes
this direction vertical can be chosen so that its vertical projection restricts to a prescribed
linear isomorphism on a given plane transverse to the direction: a flat piece of surface in this
plane is then seen in the diagrams in prescribed coordinates.

## Main results

* `Knot.Link.exists_isProjectionOf_mapEquiv_pair`: the common projection of two links.
-/

open Set
open scoped ContDiff Manifold

noncomputable section

namespace Knot

open RegularProjection

/-- A linear automorphism of `ℝ³` of positive determinant that is prescribed on a plane: it
carries the plane `range A` to the horizontal plane, by a given linear isomorphism `B` in the
first two coordinates, and a given vector `v₀` outside the plane to a vector which is not
horizontal. -/
theorem exists_continuousLinearEquiv_plane {A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hA : Function.Injective A) {B : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hB : Function.Injective B) {v₀ : EuclideanSpace ℝ (Fin 3)} (hv₀ : v₀ ∉ range A) :
    ∃ Φ : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      0 < (Φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).det ∧
      (∀ w, Φ (A w) = !₂[(B w) 0, (B w) 1, 0]) ∧ Φ v₀ 2 ≠ 0 := by
  -- the coordinates `(w, l) ↦ A w + l • v₀` of space
  let P : (ℝ × ℝ) × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (A : ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).coprod (LinearMap.toSpanSingleton ℝ _ v₀)
  have hPapp : ∀ w l, P (w, l) = A w + l • v₀ := fun w l => by
    simp [P]
  have hP : Function.Injective P := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨w, l⟩ h
    rw [hPapp] at h
    by_cases hl : l = 0
    · subst hl
      rw [zero_smul, add_zero] at h
      have hw : w = 0 := hA (by rw [h, map_zero])
      rw [hw]
      rfl
    · exfalso
      apply hv₀
      refine ⟨-(l⁻¹ • w), ?_⟩
      rw [map_neg, map_smul, eq_neg_of_add_eq_zero_left h, smul_neg, neg_neg, smul_smul,
        inv_mul_cancel₀ hl, one_smul]
  have hdim : Module.finrank ℝ ((ℝ × ℝ) × ℝ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    simp
  let Pe := LinearEquiv.ofInjectiveOfFinrankEq P hP hdim
  have hPe : ∀ m, Pe m = P m := fun m => rfl
  -- the coordinates `(w, l) ↦ (B w, l)` of space
  let Q : (ℝ × ℝ) × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun m => !₂[(B m.1) 0, (B m.1) 1, m.2]
      map_add' := fun m m' => by
        ext i
        fin_cases i <;> simp
      map_smul' := fun c m => by
        ext i
        fin_cases i <;> simp }
  have hQapp : ∀ w l, Q (w, l) = !₂[(B w) 0, (B w) 1, l] := fun w l => rfl
  have hQ : Function.Injective Q := by
    rintro ⟨w, l⟩ ⟨w', l'⟩ h
    rw [hQapp, hQapp] at h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
    have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
    simp at h0 h1 h2
    have hw : w = w' := hB (by
      ext i
      fin_cases i
      · exact h0
      · exact h1)
    rw [hw, h2]
  let Qe := LinearEquiv.ofInjectiveOfFinrankEq Q hQ hdim
  have hQe : ∀ m, Qe m = Q m := fun m => rfl
  let Ψ : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := Pe.symm.trans Qe
  have hΨA : ∀ w, Ψ (A w) = !₂[(B w) 0, (B w) 1, 0] := fun w => by
    have h1 : Pe.symm (A w) = (w, 0) := by
      rw [LinearEquiv.symm_apply_eq, hPe, hPapp, zero_smul, add_zero]
    show Qe (Pe.symm (A w)) = _
    rw [h1, hQe, hQapp]
  have hΨv : Ψ v₀ = !₂[0, 0, 1] := by
    have h1 : Pe.symm v₀ = (0, 1) := by
      rw [LinearEquiv.symm_apply_eq, hPe, hPapp, map_zero, zero_add, one_smul]
    show Qe (Pe.symm v₀) = _
    rw [h1, hQe, hQapp, map_zero]
    rfl
  -- a reflection in the horizontal plane makes the determinant positive
  have hc : LinearMap.det (Ψ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ≠ 0 :=
    (LinearEquiv.isUnit_det' Ψ).ne_zero
  obtain ⟨s, hs, hsc⟩ : ∃ s : ℝ, s ≠ 0 ∧
      0 < s * LinearMap.det (Ψ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := by
    rcases lt_or_gt_of_ne hc with h | h
    · exact ⟨-1, by norm_num, by linarith⟩
    · exact ⟨1, one_ne_zero, by linarith⟩
  let R : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    Matrix.toLpLin 2 2 (Matrix.diagonal ![1, 1, s])
  have hR : ∀ (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3), R x i = ![1, 1, s] i * x i :=
    fun x i => by
      show (Matrix.diagonal ![1, 1, s]).mulVec x.ofLp i = _
      rw [Matrix.mulVec_diagonal]
  have hdetR : LinearMap.det R = s := by
    show LinearMap.det (Matrix.toLpLin 2 2 (Matrix.diagonal ![1, 1, s])) = s
    rw [LinearMap.det_toLpLin, Matrix.det_diagonal, Fin.prod_univ_three]
    simp
  let Φl : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    R ∘ₗ (Ψ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
  have hdet : 0 < LinearMap.det Φl := by
    rw [LinearMap.det_comp, hdetR]
    exact hsc
  have hdet' : 0 < (LinearMap.toContinuousLinearMap Φl).det := hdet
  refine ⟨(LinearMap.toContinuousLinearMap Φl).toContinuousLinearEquivOfDetNeZero hdet'.ne',
    ?_, fun w => ?_, ?_⟩
  · rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact hdet'
  · show R (Ψ (A w)) = _
    rw [hΨA]
    ext i
    rw [hR]
    fin_cases i <;> simp
  · show R (Ψ v₀) 2 ≠ 0
    rw [hΨv, hR]
    simpa using hs

/-- A shear of ratio one along a horizontal vector, as a linear automorphism of `ℝ³`. -/
theorem exists_continuousLinearEquiv_shear {w : EuclideanSpace ℝ (Fin 3)} (hw : w 2 = 0) :
    ∃ S : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3), ∀ p, S p = shear w 1 p := by
  have h : ∀ u p, shear w (-u) (shear w u p) = p := by
    intro u p
    simp only [shear_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hw, mul_zero, sub_zero]
    simp
  exact ⟨ContinuousLinearEquiv.equivOfInverse (shear w 1) (shear w (-1)) (h 1)
    (fun p => by simpa using h (-1) p), fun p => rfl⟩

/-- Two links have regular projections along one direction `v`, chosen as close as we like
to a given direction `v₀` outside the plane `range A`, after a linear automorphism `Φ` of space
which makes `v` vertical and whose vertical projection restricts on the plane `range A` to a
prescribed linear isomorphism `B` onto the plane of the diagrams. -/
theorem Link.exists_isProjectionOf_mapEquiv_pair {n₁ n₂ : ℕ}
    (L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁)
    (L₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₂)
    (A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (hA : Function.Injective A)
    (B : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) (hB : Function.Injective B)
    {v₀ : EuclideanSpace ℝ (Fin 3)} (hv₀ : v₀ ∉ range A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (v : EuclideanSpace ℝ (Fin 3))
      (Φ : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
      (D₁ : Diagram.PlaneDiagram n₁) (D₂ : Diagram.PlaneDiagram n₂),
      ‖v - v₀‖ < δ ∧ v ∉ range A ∧
      (∀ w, Diagram.vertProj (Φ (A w)) = B w) ∧
      (∀ p q : EuclideanSpace ℝ (Fin 3),
        Diagram.vertProj (Φ p) = Diagram.vertProj (Φ q) ↔ ∃ τ : ℝ, p - q = τ • v) ∧
      L₁.IsotopicB (L₁.mapEquiv Φ) ∧ L₂.IsotopicB (L₂.mapEquiv Φ) ∧
      D₁.IsProjectionOf (L₁.mapEquiv Φ) ∧ D₂.IsProjectionOf (L₂.mapEquiv Φ) := by
  obtain ⟨Φ₀, hdet, hΦA, hΦv⟩ := exists_continuousLinearEquiv_plane hA hB hv₀
  -- a direction near `Φ₀ v₀` which is regular for the images of both links
  set γ : Fin (n₁ + n₂) → ℝ → EuclideanSpace ℝ (Fin 3) :=
    Fin.addCases (fun i => (L₁.mapEquiv Φ₀) i) (fun j => (L₂.mapEquiv Φ₀) j) with hγdef
  have hγ₁ : ∀ i, γ (Fin.castAdd n₂ i) = (L₁.mapEquiv Φ₀) i := fun i => by
    simp only [hγdef, Fin.addCases_left]
  have hγ₂ : ∀ j, γ (Fin.natAdd n₁ j) = (L₂.mapEquiv Φ₀) j := fun j => by
    simp only [hγdef, Fin.addCases_right]
  have hγ : ∀ i, ContDiff ℝ 2 (γ i) := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [hγ₁]
      exact ((L₁.mapEquiv Φ₀).contDiff i).of_le (WithTop.coe_le_coe.2 le_top)
    · rw [hγ₂]
      exact ((L₂.mapEquiv Φ₀).contDiff j).of_le (WithTop.coe_le_coe.2 le_top)
  have hopen : IsOpen {v' : EuclideanSpace ℝ (Fin 3) | ‖Φ₀.symm v' - v₀‖ < δ ∧ v' 2 ≠ 0} :=
    (isOpen_lt (Φ₀.symm.continuous.sub continuous_const).norm continuous_const).inter
      (isOpen_ne_fun (coord 2).continuous continuous_const)
  have hne : {v' : EuclideanSpace ℝ (Fin 3) | ‖Φ₀.symm v' - v₀‖ < δ ∧ v' 2 ≠ 0}.Nonempty :=
    ⟨Φ₀ v₀, by simpa using hδ, hΦv⟩
  obtain ⟨v', ⟨hv'δ, hv'2⟩, hv1, hv2, hv3⟩ :=
    (dense_regular_directions hγ).inter_open_nonempty _ hopen hne
  have hv'2 : v' 2 ≠ 0 := hv'2
  -- the shear which makes this direction vertical
  set w : EuclideanSpace ℝ (Fin 3) := !₂[v' 0 / v' 2, v' 1 / v' 2, 0] with hw
  have hw2 : w 2 = 0 := by simp [hw]
  obtain ⟨S, hS⟩ := exists_continuousLinearEquiv_shear hw2
  -- each of the two links is moved to a link with a regular vertical projection
  have key : ∀ {n : ℕ} (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (ι : Fin n → Fin (n₁ + n₂)), (∀ i, γ (ι i) = (L.mapEquiv Φ₀) i) →
      ∃ D : Diagram.PlaneDiagram n, L.IsotopicB (L.mapEquiv (Φ₀.trans S)) ∧
        D.IsProjectionOf (L.mapEquiv (Φ₀.trans S)) := by
    intro n L ι hι
    obtain ⟨L', hiso, happ, h1, h2, h3⟩ := exists_isotopic_shear_regular (L.mapEquiv Φ₀) hv'2
      (fun i t => by rw [← hι i]; exact hv1 (ι i) t)
      (fun i j s t r hr => by rw [← hι i, ← hι j]; exact hv2 (ι i) (ι j) s t r hr)
      (fun i j k s t u a b ha hb hab => by
        rw [← hι i, ← hι j, ← hι k]; exact hv3 (ι i) (ι j) (ι k) s t u a b ha hb hab)
    have hL' : L.mapEquiv (Φ₀.trans S) = L' := Link.ext fun i t => by
      rw [happ i t]
      exact hS _
    rw [hL']
    exact ⟨Diagram.PlaneDiagram.ofLink L' h1 h2 h3,
      (L.isotopic_mapEquiv_of_det_pos Φ₀ hdet).symm.trans hiso,
      Diagram.PlaneDiagram.isProjectionOf_ofLink L' h1 h2 h3⟩
  obtain ⟨D₁, hiso₁, hD₁⟩ := key L₁ (Fin.castAdd n₂) hγ₁
  obtain ⟨D₂, hiso₂, hD₂⟩ := key L₂ (Fin.natAdd n₁) hγ₂
  refine ⟨Φ₀.symm v', Φ₀.trans S, D₁, D₂, hv'δ, ?_, fun w₀ => ?_, fun p q => ?_,
    hiso₁, hiso₂, hD₁, hD₂⟩
  · rintro ⟨w₀, hw₀⟩
    apply hv'2
    have h1 : v' = Φ₀ (A w₀) := by rw [hw₀, Φ₀.apply_symm_apply]
    rw [h1, hΦA]
    simp
  · show Diagram.vertProj (S (Φ₀ (A w₀))) = B w₀
    rw [hS, hΦA, shear_apply]
    ext i
    fin_cases i <;> simp [Diagram.vertProj]
  · show Diagram.vertProj (S (Φ₀ p)) = Diagram.vertProj (S (Φ₀ q)) ↔ _
    rw [hS, hS]
    constructor
    · intro h
      refine ⟨(Φ₀ p 2 - Φ₀ q 2) / v' 2, Φ₀.injective ?_⟩
      rw [map_sub, map_smul, Φ₀.apply_symm_apply]
      exact sub_eq_smul_of_vertProj_shear_eq hv'2 h
    · rintro ⟨τ, hτ⟩
      have h1 : Φ₀ p = Φ₀ q + τ • v' := by
        have h2 := congrArg Φ₀ hτ
        rw [map_sub, map_smul, Φ₀.apply_symm_apply] at h2
        rw [← h2]
        abel
      have h0 : Diagram.vertProj (shear w 1 v') = 0 := by
        rw [shear_apply]
        ext i
        fin_cases i <;> simp [Diagram.vertProj, hw] <;> field_simp <;> ring
      rw [h1, map_add, map_smul, ← Diagram.vertProjL_apply, ← Diagram.vertProjL_apply, map_add,
        map_smul, Diagram.vertProjL_apply (shear w 1 v'), h0, smul_zero, add_zero]

end Knot
