/-
Classes of disks in the torus of two angles between straight circles of different slopes.
-/
import Canon.Lemmas.FurtherTheory.LensDegree.StraightDiagram
import Canon.Lemmas.FloerAnalysis.CLS.MaslovSplice
import Canon.Lemmas.StatementNotions.LensInvolution.SlopedDisks

/-!
# Disks between straight circles

A disk in the torus of two angles between two straight circles of different slopes lifts to the
plane with its boundary on two lines through one point, and shrinks to that point.  So its ends are
equal, its class is that of the constant disk, and its Maslov index is zero.

## Main results

* `FloerTheory.HatBoundary.eq_of_whitneyClass`: the ends of a class are equal.
* `FloerTheory.HatBoundary.subsingleton_whitneyClass`: there is at most one class.
* `FloerTheory.HatBoundary.isMaslovIndex_iff_eq_zero`: its Maslov index is zero.
-/

open Set Function Metric HeegaardFloer FloerAnalysis.LensDiagram StatementNotions.LensInvolution
open scoped Manifold ContDiff Real

namespace FloerTheory.HatBoundary

/-- A straight circle has an integral velocity and lies on a circle with a linear equation. -/
theorem exists_range_subset_slopedCircle {γ : Circle → AngleTorus} {u : ℂ} (h : IsStraight γ u) :
    ∃ (m n : ℤ) (s : Circle), u = ⟨m, n⟩ ∧ range γ ⊆ slopedCircle (-n) m s := by
  obtain ⟨w, hw⟩ := h
  have h1 : AngleTorus.proj (w + (2 * π) • u) = AngleTorus.proj (w + (0 : ℝ) • u) := by
    rw [← hw, ← hw, Circle.exp_two_pi, Circle.exp_zero]
  have h2 : ∀ {b : ℝ}, Circle.exp (2 * π * b) = 1 → ∃ m : ℤ, b = m := fun {b} e => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 e
    exact ⟨m, mul_left_cancel₀ Real.two_pi_pos.ne' (hm.trans (mul_comm _ _))⟩
  obtain ⟨m, hm⟩ := h2 (b := u.re)
    (by simpa [AngleTorus.proj, AngleTorus.mk, Circle.exp_add] using congrArg Prod.fst h1)
  obtain ⟨n, hn⟩ := h2 (b := u.im)
    (by simpa [AngleTorus.proj, AngleTorus.mk, Circle.exp_add] using congrArg Prod.snd h1)
  refine ⟨m, n, Circle.exp (-n * w.re + m * w.im), Complex.ext hm hn, ?_⟩
  rintro _ ⟨z, rfl⟩
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  rw [hw]
  show Circle.exp _ ^ (-n) * Circle.exp _ ^ m = _
  rw [← Circle.exp_zsmul, ← Circle.exp_zsmul, ← Circle.exp_add]
  congr 1
  simp [hm, hn]
  ring

/-- The end of a disk lies on both tori. -/
theorem mem_inter_of_isWhitneyDisk {X : Type*} [TopologicalSpace X] {A B : Set X} {x y : X}
    {D : C(closedBall (0 : ℂ) 1, X)} (hD : IsWhitneyDisk A B x y D) : y ∈ A ∩ B := by
  have hn := ModelDisk.norm_circlePt (π / 2)
  have hre : (ModelDisk.circlePt (π / 2) : ℂ).re = 0 := by
    rw [ModelDisk.coe_circlePt_pi_div_two, Complex.I_re]
  rw [← hD.2.1 _ ModelDisk.coe_circlePt_pi_div_two]
  exact ⟨hD.2.2.1 _ hn hre.ge, hD.2.2.2 _ hn hre.le⟩

variable {α β : Fin 1 → Circle → AngleTorus} {u v : ℂ} {x y : SymmetricProductSpace AngleTorus 1}

/-- A segment along a straight circle lies over the circle if one end does. -/
theorem mk_proj_mem_torus {m n : ℤ} (hα : ∀ i, IsStraight (α i) ⟨m, n⟩) (h0 : (⟨m, n⟩ : ℂ) ≠ 0)
    {p w : ℂ} (hp : SymmetricProductSpace.mk (fun _ => AngleTorus.proj p) ∈ torus (range ∘ α))
    (hw : ((-n : ℤ) : ℝ) * (w - p).re + m * (w - p).im = 0) (r : ℝ) :
    SymmetricProductSpace.mk (fun _ => AngleTorus.proj (w + r • (p - w))) ∈
      torus (range ∘ α) := by
  have h : (m ^ 2 + n ^ 2 : ℝ) ≠ 0 := fun e => h0 <| by
    rw [← Complex.normSq_eq_zero, Complex.normSq_mk, ← sq, ← sq, e]
  obtain ⟨q, hq, e⟩ := hp
  obtain ⟨s, hs⟩ := hq 0
  replace e := congrArg coordinate e
  rw [coordinate_mk, coordinate_mk] at e
  refine ⟨_, fun i => ⟨s * Circle.exp ((1 - r) * ((m * (w - p).re + n * (w - p).im) /
    (m ^ 2 + n ^ 2))), Subsingleton.elim 0 i ▸ ((hα 0).apply_mul_exp (hs.trans e) _).trans
      (congrArg AngleTorus.proj (Complex.ext ?_ ?_))⟩, rfl⟩
  · simp only [Complex.add_re, Complex.smul_re, Complex.sub_re, Complex.sub_im, smul_eq_mul,
      Int.cast_neg] at hw ⊢
    field_simp
    linear_combination n * (1 - r) * hw
  · simp only [Complex.add_im, Complex.smul_im, Complex.sub_re, Complex.sub_im, smul_eq_mul,
      Int.cast_neg] at hw ⊢
    field_simp
    linear_combination -m * (1 - r) * hw

/-- **A disk between straight circles of different slopes shrinks to its end.** -/
theorem homotopicWith_const (hα : ∀ i, IsStraight (α i) u) (hβ : ∀ i, IsStraight (β i) v)
    (huv : u.re * v.im - u.im * v.re ≠ 0)
    {D : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1)}
    (hD : IsWhitneyDisk (torus (range ∘ α)) (torus (range ∘ β)) x y D) :
    x = y ∧ D.HomotopicWith (.const _ x)
      (IsWhitneyDisk (torus (range ∘ α)) (torus (range ∘ β)) x y) := by
  obtain ⟨m, n, s, rfl, hs⟩ := exists_range_subset_slopedCircle (hα 0)
  obtain ⟨m', n', s', rfl, hs'⟩ := exists_range_subset_slopedCircle (hβ 0)
  have hdet : -n * m' - m * -n' ≠ 0 := fun e => huv <| by
    have : ((-n * m' - m * -n' : ℤ) : ℝ) = 0 := by rw [e, Int.cast_zero]
    push_cast at this
    linear_combination this
  obtain rfl := eq_of_isWhitneyDisk_symmetric hdet hs hs' hD
  obtain ⟨f, p, hf, hp, h1, h2⟩ := exists_lift_of_slopedCircle (isWhitneyDisk_coordinate hs hs' hD)
  have hx : SymmetricProductSpace.mk (fun _ => AngleTorus.proj p) = x := by
    rw [hp, mk_coordinate]
  have hxT := mem_inter_of_isWhitneyDisk hD
  have hend : ∀ (r : unitInterval) (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 → (z : ℂ).re = 0 →
      SymmetricProductSpace.mk (fun _ => AngleTorus.proj (f z + (r : ℝ) • (p - f z))) = x := by
    intro r z hz hr
    rw [eq_of_lines hdet (h1 z hz hr.ge) (h2 z hz hr.le), sub_self, smul_zero, add_zero, hx]
  refine ⟨rfl, ⟨⟨⟨⟨fun q => SymmetricProductSpace.mk fun _ =>
    AngleTorus.proj (f q.2 + (q.1 : ℝ) • (p - f q.2)), ?_⟩, fun z => ?_, fun z => ?_⟩,
    fun r => ⟨fun z hz => ?_, fun z hz => ?_, fun z hz hr => ?_, fun z hz hr => ?_⟩⟩⟩⟩
  · exact SymmetricProductSpace.isQuotientMap_mk.continuous.comp
      (continuous_pi fun _ => AngleTorus.continuous_proj.comp (by fun_prop))
  · simp [hf, mk_coordinate]
  · simp [hx]
  · exact hend r z (by simp [hz]) (by simp [hz])
  · exact hend r z (by simp [hz]) (by simp [hz])
  · exact mk_proj_mem_torus hα (fun e => huv (by rw [e]; simp)) (hx ▸ hxT.1) (h1 z hz hr) r
  · exact mk_proj_mem_torus hβ (fun e => huv (by rw [e]; simp)) (hx ▸ hxT.2) (h2 z hz hr) r

/-- The ends of a class between straight circles of different slopes are equal. -/
theorem eq_of_whitneyClass (hα : ∀ i, IsStraight (α i) u) (hβ : ∀ i, IsStraight (β i) v)
    (huv : u.re * v.im - u.im * v.re ≠ 0)
    (φ : WhitneyClass (torus (range ∘ α)) (torus (range ∘ β)) x y) : x = y := by
  obtain ⟨D, -⟩ := Quot.exists_rep φ
  exact (homotopicWith_const hα hβ huv D.2).1

/-- Between straight circles of different slopes there is at most one class. -/
theorem subsingleton_whitneyClass (hα : ∀ i, IsStraight (α i) u) (hβ : ∀ i, IsStraight (β i) v)
    (huv : u.re * v.im - u.im * v.re ≠ 0) :
    Subsingleton (WhitneyClass (torus (range ∘ α)) (torus (range ∘ β)) x y) := by
  refine ⟨fun φ ψ => ?_⟩
  obtain ⟨D, rfl⟩ := Quot.exists_rep φ
  obtain ⟨E, rfl⟩ := Quot.exists_rep ψ
  exact Quot.sound ((homotopicWith_const hα hβ huv D.2).2.trans
    (homotopicWith_const hα hβ huv E.2).2.symm)

/-- **The Maslov index of a class between straight circles of different slopes is zero.** -/
theorem isMaslovIndex_iff_eq_zero (hα : ∀ i, IsStraight (α i) u) (hβ : ∀ i, IsStraight (β i) v)
    (hαi : ∀ i, Injective (α i)) (hβi : ∀ i, Injective (β i))
    (huv : u.re * v.im - u.im * v.re ≠ 0)
    (φ : WhitneyClass (torus (range ∘ α)) (torus (range ∘ β)) x y) {μ : ℤ} :
    IsMaslovIndex (range ∘ α) (range ∘ β) φ μ ↔ μ = 0 := by
  have ha := IsStraight.isCurveFamily hα hαi fun hu => huv (by simp [hu])
  have hb := IsStraight.isCurveFamily hβ hβi fun hv => huv (by simp [hv])
  have hab := IsStraight.crosses hα hβ huv
  obtain rfl := eq_of_whitneyClass hα hβ huv φ
  obtain ⟨D, -⟩ := Quot.exists_rep φ
  have h0 : IsMaslovIndex (range ∘ α) (range ∘ β) φ 0 :=
    (subsingleton_whitneyClass hα hβ huv).elim _ φ ▸
      FloerAnalysis.MaslovSplice.maslovIndex_refl ha hb hab (mem_inter_of_isWhitneyDisk D.2)
  exact ⟨fun h => (DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab φ).unique h h0,
    fun h => h ▸ h0⟩

end FloerTheory.HatBoundary
