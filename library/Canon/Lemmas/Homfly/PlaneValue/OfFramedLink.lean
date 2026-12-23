/-
Framed links of three-space as elements of the skein of the plane.
-/
import Canon.Lemmas.Homfly.Annulus.Closure
import Canon.Lemmas.Homfly.Satellite.UprightCompanion
import Canon.Lemmas.Homfly.Writhe.Loops

/-!
# Framed links of three-space over the plane

A framed parametrised link of three-space, run through with period `1`, is a framed link over the
plane, and an isotopy of framed links is an isotopy over the plane.  Conversely every framed link
over the plane is of this form, and a closed braid with the vertical field gives the class of the
closure of its braid.

## Main definitions

* `Homfly.ofFramedLink K`: the framed link over the plane.

## Main results

* `Homfly.mk_ofFramedLink_eq_of_isotopicB`: isotopic framed links give one class.
* `Homfly.exists_ofFramedLink_eq`: every class comes from a framed link.
* `Homfly.mk_ofFramedLink_upright`: closed braids give closures of braids.
-/

noncomputable section

namespace Homfly

open Set Function AnnulusLoop
open Braid (BraidGroup strandPerm IsClosedBraidFrom)
open Braid.ClosedBraid (cyl strandPos strandLink isConfLoop_strandPos)
open scoped ContDiff Manifold

variable {m : ℕ}

/-- The whole plane contains every annulus. -/
theorem mem_interior_univ : ∀ w : ℂ, 1 < ‖w‖ → ‖w‖ < 2 → w ∈ interior (univ : Set ℂ) :=
  fun _ _ _ => by simp

/-- A framed link of three-space, run through with period `1`, as curves with fields. -/
def framedCurvesOf (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m) : FramedCurves :=
  ⟨0, m, fun i => (fun _ => i.elim0, fun _ => i.elim0),
    fun i => (fun t => K.toFun i (2 * Real.pi * t), fun t => K.framing i (2 * Real.pi * t))⟩

/-- They form a framed link over the plane. -/
theorem isSurfaceTangle_framedCurvesOf (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m) :
    IsSurfaceTangle univ ∅ ∅ (framedCurvesOf K) := by
  have hlin : ContDiff ℝ ∞ fun t : ℝ => 2 * Real.pi * t := contDiff_const.mul contDiff_id
  have hd : ∀ i t, deriv (fun t => K.toFun i (2 * Real.pi * t)) t =
      (2 * Real.pi) • deriv (K.toFun i) (2 * Real.pi * t) := fun i t => by rw [deriv_comp_mul_left]
  refine ⟨fun i => i.elim0, fun j => ⟨(K.toLink.contDiff j).comp hlin,
    (K.contDiff_framing j).comp hlin, fun t => ?_, fun t => ?_, fun t => ⟨?_, fun a h => ?_⟩⟩,
    fun i => i.elim0, fun j j' t ht t' ht' h => ?_, fun i => i.elim0, fun i => i.elim0,
    fun j t => by simp [thickening], by simp [framedCurvesOf], by simp [framedCurvesOf],
    fun i => i.elim0⟩
  · show K.toFun j _ = K.toFun j _
    rw [mul_add, mul_one]
    exact K.toLink.periodic j _
  · show K.framing j _ = K.framing j _
    rw [mul_add, mul_one]
    exact K.periodic_framing j _
  · exact fun h => smul_ne_zero Real.two_pi_pos.ne' (K.toLink.deriv_ne_zero j _)
      ((hd j t).symm.trans h)
  · exact K.not_tangent j _ (a * (2 * Real.pi)) ((h.trans (congrArg (a • ·) (hd j t))).trans
      (smul_smul _ _ _))
  · obtain ⟨rfl, k, hk⟩ := K.toLink.injective h
    have h1 : t - t' = k := by
      have := Real.two_pi_pos
      nlinarith
    have hlt : |(k : ℝ)| < 1 := by
      rw [← h1, abs_lt]; constructor <;> linarith [ht.1, ht.2, ht'.1, ht'.2]
    obtain rfl : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
    exact ⟨rfl, by simpa [sub_eq_zero] using h1⟩

/-- A framed link of three-space as a framed link over the plane. -/
def ofFramedLink (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m) : ClosedLink univ :=
  ⟨framedCurvesOf K, isSurfaceTangle_framedCurvesOf K⟩

/-- Its framed points are those of the components. -/
theorem points_ofFramedLink (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m) :
    (ofFramedLink K).1.points = ⋃ i, framedPointsOn (K.toFun i) (K.framing i) univ := by
  have h0 : (⋃ i : Fin 0, framedPointsOn ((framedCurvesOf K).2.2.1 i).1
      ((framedCurvesOf K).2.2.1 i).2 (Icc 0 1)) = ∅ := by simp
  show (framedCurvesOf K).points = _
  show (⋃ i : Fin 0, _) ∪ (⋃ j : Fin m, _) = _
  rw [h0, empty_union]
  exact iUnion_congr fun i => framedPointsOn_comp_mul _ _ Real.two_pi_pos

/-- **Isotopic framed links give one class.** -/
theorem mk_ofFramedLink_eq_of_isotopicB {K K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m}
    (h : K.IsotopicB K') :
    Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle univ ∅ ∅)) (ofFramedLink K) =
      Quot.mk _ (ofFramedLink K') := by
  obtain ⟨G, hG, hGf, rfl, rfl⟩ := h
  have hlin : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, 2 * Real.pi * p.2) :=
    contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
  exact Quot.sound ⟨0, m, fun (_ : ℝ) (i : Fin 0) (_ : ℝ) => i.elim0,
    fun (_ : ℝ) (i : Fin 0) (_ : ℝ) => i.elim0,
    fun u j t => (G u).toFun j (2 * Real.pi * t), fun u j t => (G u).framing j (2 * Real.pi * t),
    fun i => i.elim0, fun j => ⟨(hG j).comp hlin, (hGf j).comp hlin⟩,
    fun u _ => isSurfaceTangle_framedCurvesOf (G u), rfl, rfl⟩

/-- **Every framed link over the plane is a framed link of three-space**, up to isotopy. -/
theorem exists_ofFramedLink_eq (L : ClosedLink (univ : Set ℂ)) :
    ∃ (m : ℕ) (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m),
      Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle univ ∅ ∅)) L = Quot.mk _ (ofFramedLink K) := by
  obtain ⟨⟨a, m, A, C⟩, hL⟩ := L
  obtain rfl : a = 0 := IsEmbeddingFamily.arcs_eq_zero hL
  obtain ⟨-, hc, -, hi, -⟩ := hL
  have hinj : ∀ i j s t, (C i).1 s = (C j).1 t → i = j ∧ ∃ k : ℤ, s - t = k := fun i j s t h => by
    have e : ∀ (i : Fin m) (s : ℝ), (C i).1 (Int.fract s) = (C i).1 s := fun i s => by
      have hp : Periodic (C i).1 1 := (hc i).2.2.1
      have h := hp.sub_int_mul_eq (x := s) ⌊s⌋
      rw [mul_one] at h
      exact h
    obtain ⟨hij, hst⟩ := hi i j _ ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩ _
      ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ ((e i s).trans (h.trans (e j t).symm))
    exact ⟨hij, Int.fract_eq_fract.1 hst⟩
  let Λ := Writhe.loopLink (fun i => (C i).1) (fun i => (hc i).1) (fun i => (hc i).2.2.1)
    (fun i t => ((hc i).2.2.2.2 t).1) hinj
  have hπ := Real.two_pi_pos
  let K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m :=
    { toLink := Λ
      framing := fun i s => (C i).2 (s / (2 * Real.pi))
      contDiff_framing' := fun i => (hc i).2.1.comp (contDiff_id.div_const _)
      periodic_framing' := fun i s => by
        show (C i).2 ((s + 2 * Real.pi) / (2 * Real.pi)) = (C i).2 (s / (2 * Real.pi))
        rw [add_div, div_self hπ.ne', (hc i).2.2.2.1]
      not_tangent' := fun i s a h => by
        refine ((hc i).2.2.2.2 (s / (2 * Real.pi))).2 (a * (2 * Real.pi)⁻¹) ?_
        rw [← smul_smul, ← Writhe.deriv_comp_div ((hc i).1.differentiable (by simp))]
        exact h }
  refine ⟨m, K, IsSurfaceTangle.mk_eq_of_points_eq _ _ ?_⟩
  rw [points_ofFramedLink]
  have h0 : (⋃ i : Fin 0, framedPointsOn (A i).1 (A i).2 (Icc 0 1)) = ∅ := by simp
  show (⋃ i : Fin 0, _) ∪ (⋃ j : Fin m, _) = _
  rw [h0, empty_union]
  refine iUnion_congr fun i => ?_
  have := framedPointsOn_comp_mul (K.toFun i) (K.framing i) hπ
  have e : ∀ t : ℝ, 2 * Real.pi * t / (2 * Real.pi) = t := fun t => by field_simp
  simpa [K, Λ, Writhe.loopLink, e] using this

/-- **A closed braid with the vertical field gives the closure of its braid.** -/
theorem mk_ofFramedLink_upright {n : ℕ} {w : List (Fin (n - 1) × Bool)} {f : Fin m → Fin n}
    {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h₀ : IsClosedBraidFrom w f L₀) (hb : Braid.IsBraided L₀) :
    Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle univ ∅ ∅))
        (ofFramedLink (Braid.upright L₀ hb)) =
      braidClass mem_interior_univ (BraidGroup.mk n (FreeGroup.mk w)) := by
  have hc := isConfLoop_strandPos w
  let r : Fin n → ℝ → ℝ := fun a θ => (strandPos w a θ).1
  let z : Fin n → ℝ → ℝ := fun a θ => (strandPos w a θ).2
  let L₁ := strandLink (strandPerm w) (squashPos r z) f h₀.1 (contDiff_squashPos hc)
    (squashPos_add_two_pi hc) (squashPos_injective hc) (squashPos_pos hc)
  have hb₁ : Braid.IsBraided L₁ := Braid.ClosedBraid.isBraided_of_strands _ (squashPos r z)
    (contDiff_squashPos hc) (squashPos_pos hc) f L₁ fun _ _ => rfl
  have hiso : (Braid.upright L₁ hb₁).IsotopicB (Braid.upright L₀ hb) :=
    Braid.ClosedBraid.upright_isotopic_of_confHomotopic (confHomotopic_squash hc).symm f h₀.1 L₁ L₀
      hb₁ hb (fun _ _ => rfl) h₀.2
  rw [← mk_ofFramedLink_eq_of_isotopicB hiso, braidClass_mk]
  refine mk_eq_loopClass hc ?_
  rw [points_ofFramedLink, ← points_curves hc h₀.1]
  have h0 : (⋃ i : Fin 0, framedPointsOn ((curves (strandPerm w) r z f).2.2.1 i).1
      ((curves (strandPerm w) r z f).2.2.1 i).2 (Icc 0 1)) = ∅ := by simp
  show _ = (⋃ i : Fin 0, _) ∪ (⋃ j : Fin m, _)
  rw [h0, empty_union]
  refine iUnion_congr fun i => ?_
  have hper : (0 : ℝ) < minimalPeriod (strandPerm w) (f i) := by
    exact_mod_cast Braid.ClosedBraid.minimalPeriod_pos _ _
  refine Eq.trans ?_ ((framedPointsOn_comp_mul (fun θ => cyl (squashPos r z (f i) θ) θ)
    (fun _ => vertical) (turnSpeed_pos (strandPerm w) (f i))).symm)
  refine Eq.trans ?_ (framedPointsOn_comp_mul (fun θ => cyl (squashPos r z (f i) θ) θ)
    (fun _ => vertical) hper)
  congr 1
  funext t
  ext j
  fin_cases j <;> simp [vertical, Braid.upright]

end Homfly
