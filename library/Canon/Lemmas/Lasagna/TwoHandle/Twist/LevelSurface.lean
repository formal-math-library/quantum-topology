/-
Framed surfaces cut out in a slice of `ℂ × ℂ` by one regular equation.
-/
import Canon.Lasagna.Filling
import Canon.Lemmas.Manifold.Orientation.OfForm
import Canon.Lemmas.Manifold.RegularLevelSet
import Canon.Lemmas.Manifold.RegularSuperlevelSubdomain
import Mathlib.LinearAlgebra.Determinant

/-!
# Level surfaces in a slice

The slice `Im z = 0` of `ℂ × ℂ` is the space `ℂ × ℝ`.  A regular zero set of a function `G` on it,
cut off by a transversal inequality `0 ≤ H`, is a surface of `ℂ × ℂ` framed by the constant
vector `(0, I)`, which leaves the slice.  A basis `(u, v)` of its tangent plane is positive when
every vector along which `G` increases makes a positive triple with `u` and `v`.

## Main definitions

* `Lasagna.LevelSheet.Slice`, `Lasagna.LevelSheet.lift`: the slice and its inclusion.
* `Lasagna.LevelSheet.sliceDet`: the determinant of three vectors of the slice.
* `Lasagna.LevelSheet.levelFrames`: the positive bases.

## Main results

* `Lasagna.LevelSheet.exists_levelSurface`: the surface.
-/

open scoped Manifold ContDiff Topology
open Module Set Function Filter

noncomputable section

namespace Lasagna.LevelSheet

/-- The slice `Im z = 0` of `ℂ × ℂ`. -/
abbrev Slice : Type := ℂ × ℝ

/-- The inclusion of the slice. -/
def lift : Slice →L[ℝ] ℂ × ℂ :=
  (ContinuousLinearMap.id ℝ ℂ).prodMap Complex.ofRealCLM

theorem lift_apply (q : Slice) : lift q = (q.1, (q.2 : ℂ)) := rfl

theorem lift_injective : Injective lift := fun _ _ h =>
  Prod.ext (congrArg Prod.fst h :) (Complex.ofReal_injective (congrArg Prod.snd h :))

/-- The standard basis of the slice: `(1, 0)`, `(I, 0)`, `(0, 1)`. -/
def sliceBasis : Basis (Fin 3) ℝ Slice :=
  (Complex.basisOneI.prod (Basis.singleton (Fin 1) ℝ)).reindex finSumFinEquiv

/-- The determinant of three vectors of the slice. -/
def sliceDet (a b c : Slice) : ℝ := sliceBasis.det ![a, b, c]

/-- The determinant in coordinates. -/
theorem sliceDet_apply (a b c : Slice) :
    sliceDet a b c = a.1.re * (b.1.im * c.2 - b.2 * c.1.im) -
      a.1.im * (b.1.re * c.2 - b.2 * c.1.re) + a.2 * (b.1.re * c.1.im - b.1.im * c.1.re) := by
  have h : ∀ x : Slice, sliceBasis.repr x 0 = x.1.re ∧ sliceBasis.repr x 1 = x.1.im ∧
      sliceBasis.repr x 2 = x.2 := fun x => by
    have e : finSumFinEquiv.symm (2 : Fin 3) = (Sum.inr 0 : Fin 2 ⊕ Fin 1) := rfl
    exact ⟨rfl, rfl, by simp [sliceBasis, e]⟩
  rw [sliceDet, Basis.det_apply, Matrix.det_fin_three]
  simp only [Basis.toMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, (h _).1, (h _).2.1, (h _).2.2]
  ring

/-- The tangent vector `v` of `ℂ × ℂ` at the point `q` of the slice. -/
def liftVec (q v : Slice) : TangentBundle 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) := ⟨lift q, lift v⟩

/-- The framing vector at a point of the slice. -/
def fieldVec (q : Slice) : TangentBundle 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) := ⟨lift q, ((0 : ℂ), Complex.I)⟩

/-- The positive bases of the tangent planes of the zero set of `G` at its points in `C`. -/
def levelFrames (G : Slice → ℝ) (C : Set Slice) :
    Set (TangentBundle 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) × TangentBundle 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ)) :=
  {p | ∃ q u v : Slice, q ∈ C ∧ G q = 0 ∧ fderiv ℝ G q u = 0 ∧ fderiv ℝ G q v = 0 ∧
    (∀ n, 0 < fderiv ℝ G q n → 0 < sliceDet n u v) ∧ p = (liftVec q u, liftVec q v)}

/-- The vector whose coordinates are the partial derivatives. -/
def gradient (G : Slice → ℝ) (q : Slice) : Slice :=
  (⟨fderiv ℝ G q (1, 0), fderiv ℝ G q (Complex.I, 0)⟩, fderiv ℝ G q (0, 1))

theorem fderiv_gradient_pos {G : Slice → ℝ} {q : Slice} (h : fderiv ℝ G q ≠ 0) :
    0 < fderiv ℝ G q (gradient G q) := by
  set A := fderiv ℝ G q (1, 0) with hA
  set B := fderiv ℝ G q (Complex.I, 0) with hB
  set C := fderiv ℝ G q (0, 1) with hC
  have key : ∀ v : Slice, fderiv ℝ G q v = v.1.re * A + v.1.im * B + v.2 * C := fun v => by
    have e : v = v.1.re • ((1, 0) : Slice) + v.1.im • ((Complex.I, 0) : Slice) +
        v.2 • ((0, 1) : Slice) := by
      ext <;> simp
    conv_lhs => rw [e]
    simp only [map_add, map_smul, smul_eq_mul, hA, hB, hC]
  rw [key, gradient]
  simp only [← hA, ← hB, ← hC]
  rcases eq_or_ne A 0 with hA0 | hA0
  · rcases eq_or_ne B 0 with hB0 | hB0
    · rcases eq_or_ne C 0 with hC0 | hC0
      · exact absurd (ContinuousLinearMap.ext fun v => by simp [key, hA0, hB0, hC0]) h
      · nlinarith [mul_self_pos.2 hC0]
    · nlinarith [mul_self_pos.2 hB0, mul_self_nonneg C]
  · nlinarith [mul_self_pos.2 hA0, mul_self_nonneg B, mul_self_nonneg C]

/-- **The sign does not depend on the increasing vector.** -/
theorem sliceDet_pos_iff {G : Slice → ℝ} {q n u v : Slice} (hn : 0 < fderiv ℝ G q n)
    (hu : fderiv ℝ G q u = 0) (hv : fderiv ℝ G q v = 0) :
    (∀ n', 0 < fderiv ℝ G q n' → 0 < sliceDet n' u v) ↔ 0 < sliceDet n u v := by
  refine ⟨fun h => h n hn, fun h n' hn' => ?_⟩
  have hli : LinearIndependent ℝ ![n, u, v] :=
    (sliceBasis.is_basis_iff_det.2 (Ne.isUnit h.ne')).1
  let b : Basis (Fin 3) ℝ Slice :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [finrank_eq_card_basis sliceBasis])
  have hb : ∀ i, b i = ![n, u, v] i := fun i => by
    simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
  have e := b.sum_repr n'
  simp only [Fin.sum_univ_three, hb, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at e
  set a := b.repr n' 0
  have h1 : fderiv ℝ G q n' = a * fderiv ℝ G q n := by
    rw [← e]
    simp [hu, hv]
  have ha : 0 < a := pos_of_mul_pos_left (h1 ▸ hn') hn.le
  have h2 : sliceDet n' u v = a * sliceDet n u v := by
    rw [← e]
    simp only [sliceDet_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  rw [h2]
  exact mul_pos ha h

/-- An increasing vector and two independent vectors of the kernel make a basis. -/
theorem sliceDet_ne_zero {G : Slice → ℝ} {q n u v : Slice} (hn : 0 < fderiv ℝ G q n)
    (hu : fderiv ℝ G q u = 0) (hv : fderiv ℝ G q v = 0)
    (huv : ∀ a b : ℝ, a • u + b • v = 0 → a = 0 ∧ b = 0) : sliceDet n u v ≠ 0 := by
  have hli : LinearIndependent ℝ (![n, u, v] : Fin 3 → Slice) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hc
    have h0 : c 0 = 0 := by
      have h := congrArg (fderiv ℝ G q) hc
      simpa [hu, hv, hn.ne'] using h
    rw [h0, zero_smul, zero_add] at hc
    intro i
    fin_cases i
    exacts [h0, (huv _ _ hc).1, (huv _ _ hc).2]
  exact ((sliceBasis.is_basis_iff_det).1
    ⟨hli, hli.span_eq_top_of_card_eq_finrank (by simp [finrank_eq_card_basis sliceBasis])⟩).ne_zero

/-- The determinant depends continuously on the three vectors. -/
theorem continuous_sliceDet : Continuous fun q : Slice × Slice × Slice =>
    sliceDet q.1 q.2.1 q.2.2 := by
  simp only [sliceDet_apply]
  fun_prop

/-- The model space of a surface. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The area form of a linear map of the plane into the slice, seen from the vector `n`. -/
def areaForm (n : Slice) (D : Plane →L[ℝ] Slice) :
    Plane [⋀^Fin (finrank ℝ Plane)]→ₗ[ℝ] ℝ :=
  ((sliceBasis.det.curryLeft n).compLinearMap D.toLinearMap).domDomCongr
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)

/-- The value of an area form. -/
theorem areaForm_apply (n : Slice) (D : Plane →L[ℝ] Slice) (v : Fin (finrank ℝ Plane) → Plane) :
    areaForm n D v =
      sliceDet n (D (v (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm 0)))
        (D (v (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm 1))) := by
  show sliceBasis.det _ = sliceBasis.det _
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The area form of an injective map into the kernel is not zero. -/
theorem areaForm_ne_zero {G : Slice → ℝ} {q n : Slice} {D : Plane →L[ℝ] Slice}
    (hn : 0 < fderiv ℝ G q n) (hD : Injective D) (hk : ∀ w, fderiv ℝ G q (D w) = 0) :
    areaForm n D ≠ 0 := fun h0 => by
  let b : Basis (Fin 2) ℝ Plane := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  refine sliceDet_ne_zero hn (hk (b 0)) (hk (b 1)) (fun a c h => ?_) ?_
  · have h' : D (a • b 0 + c • b 1) = D 0 := by rw [map_add, map_smul, map_smul, D.map_zero]; exact h
    have h3 := Fintype.linearIndependent_iff.1 b.linearIndependent ![a, c]
      (by simpa [Fin.sum_univ_two] using hD h')
    exact ⟨by simpa using h3 0, by simpa using h3 1⟩
  · have h4 := areaForm_apply n D fun i =>
      b (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) i)
    rw [h0, AlternatingMap.zero_apply] at h4
    simpa [finCongr] using h4.symm

section Immersed

variable {G : Slice → ℝ} {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X] {p : X → Slice}

/-- The differential of a map into the slice, as a linear map to the slice. -/
def sliceDiff (p : X → Slice) (s : X) : Plane →L[ℝ] Slice :=
  mvfderiv (𝓡∂ 2) p s

omit [IsManifold (𝓡∂ 2) ∞ X] in
/-- The kernel of the derivative is the image of an immersion into the zero set. -/
theorem exists_sliceDiff_eq (hreg : ∀ s, fderiv ℝ G (p s) ≠ 0)
    (hinj : ∀ s, Injective (sliceDiff p s))
    (hker : ∀ s w, fderiv ℝ G (p s) (sliceDiff p s w) = 0) (s : X) {v : Slice}
    (hv : fderiv ℝ G (p s) v = 0) : ∃ w, sliceDiff p s w = v := by
  have hle : LinearMap.range (sliceDiff p s).toLinearMap ≤
      LinearMap.ker (fderiv ℝ G (p s)).toLinearMap := by
    rintro _ ⟨w, rfl⟩
    exact LinearMap.mem_ker.2 (hker s w)
  have hr : finrank ℝ (LinearMap.range (sliceDiff p s).toLinearMap) = 2 := by
    rw [LinearMap.finrank_range_of_inj (f := (sliceDiff p s).toLinearMap) (hinj s)]
    simp
  have hk : finrank ℝ (LinearMap.ker (fderiv ℝ G (p s)).toLinearMap) = 2 := by
    have h1 := (fderiv ℝ G (p s)).toLinearMap.finrank_range_add_finrank_ker
    have h2 : LinearMap.range (fderiv ℝ G (p s)).toLinearMap = ⊤ :=
      LinearMap.range_eq_top.2 (LinearMap.surjective (f := (fderiv ℝ G (p s)).toLinearMap)
        fun e => hreg s (ContinuousLinearMap.coe_injective e))
    rw [h2, finrank_top, finrank_self, finrank_eq_card_basis sliceBasis, Fintype.card_fin] at h1
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hle (hr.trans hk.symm)).ge hv

/-- Area forms of an immersion seen from a continuous family of vectors are continuous. -/
theorem continuousAt_areaForm {n : X → Slice} (hp : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Slice) ∞ p)
    (hn : Continuous n) (s₀ : X) (v : Fin (finrank ℝ Plane) → Plane) :
    ContinuousAt (fun s => areaForm (n s) (sliceDiff p s)
      fun i => tangentCoordChange (𝓡∂ 2) s₀ s s (v i)) s₀ := by
  have hL : ContinuousAt
      (fun s => (sliceDiff p s).comp (tangentCoordChange (𝓡∂ 2) s₀ s s)) s₀ :=
    Manifold.continuousAt_mvfderiv_comp_tangentCoordChange ((hp s₀).of_le (m := 1) (by simp))
  have h := continuous_sliceDet.continuousAt.comp (hn.continuousAt.prodMk
    ((hL.clm_apply (continuousAt_const
      (y := v (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm 0)))).prodMk
    (hL.clm_apply (continuousAt_const
      (y := v (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm 1))))))
  simp only [areaForm_apply]
  exact h

/-- The area forms of an immersion into the zero set, seen from an increasing vector. -/
theorem exists_orientation_slice (hG : ContDiff ℝ ∞ G) (hp : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Slice) ∞ p)
    (hreg : ∀ s, fderiv ℝ G (p s) ≠ 0) (hinj : ∀ s, Injective (sliceDiff p s))
    (hker : ∀ s w, fderiv ℝ G (p s) (sliceDiff p s w) = 0) :
    ∃ o : Manifold.Orientation (𝓡∂ 2) X, ∀ (s : X) (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s)),
      b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (o.toFun s) ↔
        0 < sliceDet (gradient G (p s)) (sliceDiff p s (b 0)) (sliceDiff p s (b 1)) := by
  let n : X → Slice := fun s => gradient G (p s)
  have hn : ∀ s, 0 < fderiv ℝ G (p s) (n s) := fun s => fderiv_gradient_pos (hreg s)
  have hnc : Continuous n := by
    have hd : ∀ v, Continuous fun s => fderiv ℝ G (p s) v := fun v =>
      ((hG.continuous_fderiv (by simp)).comp hp.continuous).clm_apply continuous_const
    refine Continuous.prodMk ?_ (hd _)
    exact Complex.equivRealProdCLM.symm.continuous.comp ((hd _).prodMk (hd _))
  let area : ∀ s : X, TangentSpace (𝓡∂ 2) s [⋀^Fin (finrank ℝ Plane)]→ₗ[ℝ] ℝ :=
    fun s => areaForm (n s) (sliceDiff p s)
  have hne : ∀ s, area s ≠ 0 := fun s => areaForm_ne_zero (hn s) (hinj s) (hker s)
  have hcont : ∀ (s₀ : X) (v : Fin (finrank ℝ Plane) → Plane),
      ContinuousAt (fun s => area s fun i => tangentCoordChange (𝓡∂ 2) s₀ s s (v i)) s₀ :=
    continuousAt_areaForm hp hnc
  refine ⟨{ toFun := fun s => rayOfNeZero ℝ (area s) (hne s)
            locally_const := Manifold.eventually_map_tangentCoordChange_rayOfNeZero area hne hcont },
    fun s b => ?_⟩
  have e : ((AlternatingMap.domDomCongr
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (area s)) b) =
      area s fun i => b (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) i) := rfl
  rw [Basis.orientation, _root_.Orientation.reindex_apply,
    AlternatingMap.rayOfNeZero_eq_iff_mul_pos b, b.det_self, one_mul, e]
  rw [show (area s fun i => b (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) i)) = _
    from areaForm_apply (n s) (sliceDiff p s) _]
  rfl

/-- **Immersed pieces of a level surface.**  A compact manifold immersed injectively in the zero
set of `G` is a surface in the slice, oriented by `levelFrames` and framed by `(0, I)`. -/
theorem exists_surface_of_immersion [T2Space X] [CompactSpace X] (hG : ContDiff ℝ ∞ G)
    (hp : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Slice) ∞ p) (hpi : Injective p) (hp0 : ∀ s, G (p s) = 0)
    (hreg : ∀ s, fderiv ℝ G (p s) ≠ 0) (hinj : ∀ s, Injective (sliceDiff p s))
    (hker : ∀ s w, fderiv ℝ G (p s) (sliceDiff p s w) = 0) :
    ∃ S : Surface 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ), S.carrier = lift '' range p ∧
      S.boundary = lift '' (p '' (𝓡∂ 2).boundary X) ∧ S.frames = levelFrames G (range p) ∧
      S.normal = fieldVec '' range p := by
  obtain ⟨o, hpos⟩ := exists_orientation_slice hG hp hreg hinj hker
  have hi : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ) ∞ (lift ∘ p) := lift.contMDiff.comp hp
  have hid : ∀ (s : X) (w : EuclideanSpace ℝ (Fin 2)),
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ × ℂ) (lift ∘ p) s w : ℂ × ℂ) = lift (sliceDiff p s w) := by
    intro s w
    have h := mfderiv_comp s (lift.differentiableAt.mdifferentiableAt)
      ((hp s).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv, lift.fderiv] at h
    exact (DFunLike.congr_fun h w).trans rfl
  refine ⟨{
    carrier := lift '' range p
    boundary := lift '' (p '' (𝓡∂ 2).boundary X)
    frames := levelFrames G (range p)
    normal := fieldVec '' range p
    exists_parametrization' := ⟨X, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, o, lift ∘ p, fieldVec ∘ p, hi, lift_injective.comp hpi,
      fun s a b h => ?_, ?_, fun s => rfl, fun s w h => ?_, (range_comp _ _).symm,
      (image_comp _ _ _).symm, ?_, (range_comp _ _).symm⟩ }, rfl, rfl, rfl, rfl⟩
  · exact hinj s (lift_injective ((hid s a).symm.trans (h.trans (hid s b))))
  · intro s
    rw [Bundle.contMDiffAt_totalSpace]
    refine ⟨hi s, ?_⟩
    simp only [comp_apply, fieldVec]
    exact (contMDiffAt_const (c := ((0 : ℂ), Complex.I))).congr_of_eventuallyEq
      (Eventually.of_forall fun x => by simp)
  · have h' : ((0 : ℂ), Complex.I) = lift (sliceDiff p s w) :=
      (eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp h).2).trans (hid s w)
    exact absurd (congrArg (fun x : ℂ × ℂ => x.2.im) h') (by simp [lift_apply])
  · ext x
    constructor
    · rintro ⟨q, u, v, ⟨s, rfl⟩, -, hu, hv, hdet, rfl⟩
      obtain ⟨a, ha⟩ := exists_sliceDiff_eq hreg hinj hker s hu
      obtain ⟨b, hb⟩ := exists_sliceDiff_eq hreg hinj hker s hv
      have hd := hdet _ (fderiv_gradient_pos (hreg s))
      have hli : LinearIndependent ℝ (![a, b] : Fin 2 → EuclideanSpace ℝ (Fin 2)) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
        have hc' : c 0 • u + c 1 • v = (0 : Slice) := by
          rw [← ha, ← hb, ← map_smul, ← map_smul, ← map_add, hc, map_zero]
        have hl := (sliceBasis.is_basis_iff_det.2 (Ne.isUnit hd.ne')).1
        have h3 := Fintype.linearIndependent_iff.1 hl ![0, c 0, c 1]
          (by simpa [Fin.sum_univ_three] using hc')
        intro i
        fin_cases i
        exacts [by simpa using h3 1, by simpa using h3 2]
      let bas : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s) :=
        basisOfLinearIndependentOfCardEqFinrank hli (by
          rw [Fintype.card_fin]; exact (finrank_euclideanSpace_fin).symm)
      have h0 : bas 0 = a := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli _) 0
      have h1 : bas 1 = b := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli _) 1
      refine ⟨s, bas, (hpos s bas).2 ?_, ?_⟩
      · rw [h0, h1, ha, hb]; exact hd
      · rw [h0, h1]
        exact Prod.ext
          (Bundle.TotalSpace.ext rfl (heq_of_eq ((hid s a).trans (congrArg lift ha)).symm))
          (Bundle.TotalSpace.ext rfl (heq_of_eq ((hid s b).trans (congrArg lift hb)).symm))
    · rintro ⟨s, b, hb, rfl⟩
      refine ⟨p s, sliceDiff p s (b 0), sliceDiff p s (b 1), mem_range_self s, hp0 s, hker s _,
        hker s _, (sliceDet_pos_iff (fderiv_gradient_pos (hreg s)) (hker s _) (hker s _)).2
          ((hpos s b).1 hb), ?_⟩
      exact Prod.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (hid s (b 0))))
        (Bundle.TotalSpace.ext rfl (heq_of_eq (hid s (b 1))))

end Immersed

/-- **The level surface.**  If the derivative of `G` vanishes nowhere on its zero set, that part
of it where `0 ≤ H` is compact and `H` is regular on it at its zeros, this part is a surface of
`ℂ × ℂ` in the slice, with boundary the zeros of `H`, oriented by `levelFrames` and framed by
`(0, I)`. -/
theorem exists_levelSurface {G H : Slice → ℝ} (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H)
    (hreg : ∀ q, G q = 0 → fderiv ℝ G q ≠ 0) (hK : IsCompact {q | G q = 0 ∧ 0 ≤ H q})
    (hcut : ∀ q, G q = 0 → H q = 0 → ∃ v, fderiv ℝ G q v = 0 ∧ fderiv ℝ H q v ≠ 0) :
    ∃ S : Surface 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ), S.carrier = lift '' {q | G q = 0 ∧ 0 ≤ H q} ∧
      S.boundary = lift '' {q | G q = 0 ∧ H q = 0} ∧
      S.frames = levelFrames G {q | G q = 0 ∧ 0 ≤ H q} ∧
      S.normal = fieldVec '' {q | G q = 0 ∧ 0 ≤ H q} := by
  set Z := {q : Slice | G q = 0} with hZdef
  have hZ : Manifold.IsRegularLevelSet Z G := ⟨fun _ => Iff.rfl, hG, hreg⟩
  have hE : finrank ℝ Slice = (1 + 1) + 1 := by simp [finrank_eq_card_basis sliceBasis]
  let := hZ.chartedSpace hE
  have := hZ.isManifold hE
  have hval := hZ.contMDiff_val hE
  let Hz : Z → ℝ := fun z => H z
  have hHz : ContMDiff (𝓡 (1 + 1)) 𝓘(ℝ, ℝ) ∞ Hz := hH.contMDiff.comp hval
  set K := {z : Z | 0 ≤ Hz z}
  have hHd : ∀ (z : Z) (w : EuclideanSpace ℝ (Fin (1 + 1))),
      (mfderiv (𝓡 (1 + 1)) 𝓘(ℝ, ℝ) Hz z w : ℝ) = fderiv ℝ H z
        (mfderiv (𝓡 (1 + 1)) 𝓘(ℝ, Slice) (Subtype.val : Z → Slice) z w) := fun z w => by
    have h := mfderiv_comp z ((hH.differentiable (by simp) (z : Slice)).mdifferentiableAt)
      ((hval z).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h
    exact (DFunLike.congr_fun h w).trans rfl
  obtain ⟨_, _, hKval, hKbij, hKbd, -⟩ :=
    Manifold.exists_manifold_superlevel (m := 1) (K := K) hHz (fun z => Iff.rfl) fun z hz => by
      obtain ⟨v, hv, hv'⟩ := hcut z z.2 hz
      let P : EuclideanSpace ℝ (Fin (1 + 1)) →ₗ[ℝ] Slice :=
        (mfderiv (𝓡 (1 + 1)) 𝓘(ℝ, Slice) (Subtype.val : Z → Slice) z).toLinearMap
      have hPi : Injective P := hZ.injective_mfderiv_val hE z
      have hle : LinearMap.range P ≤ LinearMap.ker (fderiv ℝ G z).toLinearMap := by
        rintro _ ⟨w, rfl⟩
        exact LinearMap.mem_ker.2 (hZ.fderiv_mfderiv_val hE z w)
      have hk : finrank ℝ (LinearMap.ker (fderiv ℝ G z).toLinearMap) = 2 := by
        have h1 := (fderiv ℝ G z).toLinearMap.finrank_range_add_finrank_ker
        have h2 : LinearMap.range (fderiv ℝ G z).toLinearMap = ⊤ :=
          LinearMap.range_eq_top.2 (LinearMap.surjective (f := (fderiv ℝ G z).toLinearMap)
            fun e => hreg z z.2 (ContinuousLinearMap.coe_injective e))
        rw [h2, finrank_top, finrank_self, hE] at h1
        omega
      obtain ⟨w, hw⟩ : v ∈ LinearMap.range P :=
        (Submodule.eq_of_le_of_finrank_eq hle (by
          rw [LinearMap.finrank_range_of_inj hPi, hk]
          simp)).ge hv
      let D : EuclideanSpace ℝ (Fin (1 + 1)) →ₗ[ℝ] ℝ :=
        (mfderiv (𝓡 (1 + 1)) 𝓘(ℝ, ℝ) Hz z).toLinearMap
      refine LinearMap.surjective (f := D) fun e => hv' ?_
      rw [← hw]
      exact (hHd z w).symm.trans (LinearMap.congr_fun e w)
  have : CompactSpace K := by
    rw [← isCompact_iff_compactSpace, Topology.IsEmbedding.subtypeVal.isCompact_iff]
    convert hK using 1
    ext q
    exact ⟨fun ⟨z, hz, hzq⟩ => hzq ▸ ⟨z.2, hz⟩, fun hq => ⟨⟨q, hq.1⟩, hq.2, rfl⟩⟩
  let p : K → Slice := fun s => (s.1 : Slice)
  have hp : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Slice) ∞ p := hval.comp hKval
  have hder : ∀ (s : K) (w : EuclideanSpace ℝ (Fin 2)), sliceDiff p s w =
      (mfderiv (𝓡 (1 + 1)) 𝓘(ℝ, Slice) (Subtype.val : Z → Slice) s.1
        (mfderiv (𝓡∂ 2) (𝓡 (1 + 1)) (Subtype.val : K → Z) s w) : Slice) := fun s w =>
    mfderiv_comp_apply s ((hval _).mdifferentiableAt (by simp))
      ((hKval s).mdifferentiableAt (by simp)) w
  obtain ⟨S, hc, hb, hf, hn⟩ := exists_surface_of_immersion (p := p) hG hp
    (Subtype.val_injective.comp Subtype.val_injective) (fun s => s.1.2)
    (fun s => hreg _ s.1.2)
    (fun s a b h => by
      rw [hder, hder] at h
      exact (hKbij s).1 (hZ.injective_mfderiv_val hE _ h))
    (fun s w => by rw [hder]; exact hZ.fderiv_mfderiv_val hE _ _)
  have hr : range p = {q | G q = 0 ∧ 0 ≤ H q} := by
    ext q
    exact ⟨fun ⟨s, hs⟩ => hs ▸ ⟨s.1.2, s.2⟩, fun hq => ⟨⟨⟨q, hq.1⟩, hq.2⟩, rfl⟩⟩
  refine ⟨S, hr ▸ hc, hb.trans ?_, hr ▸ hf, hr ▸ hn⟩
  congr 1
  ext q
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [hKbd] at hs
    exact ⟨s.1.2, hs⟩
  · intro hq
    exact ⟨⟨⟨q, hq.1⟩, hq.2.ge⟩, by rw [hKbd]; exact hq.2, rfl⟩

end Lasagna.LevelSheet

end
