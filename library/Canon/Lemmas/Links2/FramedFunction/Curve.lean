import Canon.Lemmas.Links2.FramedFunction.Family
import Canon.Lemmas.Links2.FramedFunction.Line

/-!
# Families of framed functions on curves

On the members of a family of curves the conditions on a typical framed function are conditions on
the first derivatives of a function of one variable.
-/

open Filter HigherBord
open scoped ContDiff Manifold Topology

namespace Published2.FramedFunction

variable {r d l : ℕ} {k : ℤ}

/-- Typical framed functions on curves, for a parametrisation with the tangent vector `τ`. -/
theorem isTypicalPoint_curve_iff {M : Set (Total r d l)} {f : Total r d l → ℝ}
    {v : Total r d l → ℕ → (Fin r → ℝ) × (Fin d → ℝ)} {x : Total r d l}
    {c : EuclideanSpace ℝ (Fin 1) → (Fin r → ℝ) × (Fin d → ℝ)} {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (hf : ∀ y, inMember f x c y = h (lineCoordinate y))
    {τ : (Fin r → ℝ) × (Fin d → ℝ)} (hτ : ∀ u, fderiv ℝ c 0 u = lineCoordinate u • τ) :
    IsTypicalPoint k M f v x c ↔
      (deriv h 0 ≠ 0 ∧ v x = 0) ∨
      (deriv h 0 = 0 ∧ 0 < deriv (deriv h) 0 ∧ 0 ≤ k ∧ v x = 0) ∨
      (deriv h 0 = 0 ∧ deriv (deriv h) 0 < 0 ∧ 1 ≤ k ∧
        ∃ a : ℝ, a ^ 2 * deriv (deriv h) 0 = -2 ∧ v x = Pi.single 0 (a • τ)) ∨
      (deriv h 0 = 0 ∧ deriv (deriv h) 0 = 0 ∧ 1 ≤ k ∧ v x = 0 ∧
        ∃ w : ℝ, 0 < w * deriv (deriv (deriv h)) 0 ∧
          Tendsto (fun y => ‖v y 0‖⁻¹ • v y 0) (𝓝[{y ∈ M | v y 0 ≠ 0}] x)
            (𝓝 (‖w • τ‖⁻¹ • w • τ))) := by
  have hd := fderiv_eq_zero_iff_lineCoordinate hh hf
  have hM {j : ℕ} (u : Fin j → EuclideanSpace ℝ (Fin 1)) :=
    isFramedMorsePoint_lineCoordinate_iff hh hf u
  constructor
  · rintro ⟨j, u, hu, h0, ⟨hj, rfl⟩ | ⟨hj, hjk⟩ | ⟨w, hj, hjk, hw⟩⟩
    · exact .inl ⟨fun h1 => hj (hd.2 h1), funext fun i => h0 i i.zero_le⟩
    · obtain ⟨h1, ⟨h2, rfl⟩ | ⟨h2, rfl, h3⟩⟩ := (hM u).1 hj
      · exact .inr (.inl ⟨h1, h2, hjk, funext fun i => h0 i i.zero_le⟩)
      · refine .inr (.inr (.inl ⟨h1, h2, hjk, lineCoordinate (u 0), h3 0, funext fun i => ?_⟩))
        rcases i with _ | i
        · simpa [hτ] using hu 0
        · simpa using h0 (i + 1) (by omega)
    · obtain ⟨rfl, h1, h2, h3⟩ := (isFramedBirthDeathPoint_lineCoordinate_iff hh hf _).1 hj
      rw [hτ] at hw
      exact .inr (.inr (.inr ⟨h1, h2, by omega, funext fun i => h0 i i.zero_le, lineCoordinate w,
        h3, hw⟩))
  · rintro (⟨h1, h2⟩ | ⟨h1, h2, hk, h3⟩ | ⟨h1, h2, hk, a, h3, h4⟩ | ⟨h1, h2, hk, h3, w, h4, h5⟩)
    · exact ⟨0, Fin.elim0, fun i => i.elim0, fun i _ => congrFun h2 i,
        .inl ⟨fun h3 => h1 (hd.1 h3), rfl⟩⟩
    · exact ⟨0, Fin.elim0, fun i => i.elim0, fun i _ => congrFun h3 i,
        .inr (.inl ⟨(hM _).2 ⟨h1, .inl ⟨h2, rfl⟩⟩, hk⟩)⟩
    · refine ⟨1, fun _ => lineCoordinate.symm a, fun i => ?_, fun i hi => ?_,
        .inr (.inl ⟨(hM _).2 ⟨h1, .inr ⟨h2, rfl, fun i => by simpa using h3⟩⟩, hk⟩)⟩
      · rw [h4, hτ, Fin.fin_one_eq_zero i]
        simp
      · rw [h4, Pi.single_eq_of_ne (by omega)]
    · refine ⟨0, Fin.elim0, fun i => i.elim0, fun i _ => congrFun h3 i, .inr (.inr
        ⟨lineCoordinate.symm w, (isFramedBirthDeathPoint_lineCoordinate_iff hh hf _).2
          ⟨rfl, h1, h2, ?_⟩, by omega, by simpa [hτ] using h5⟩)⟩
      exact h4.trans_eq (congrArg (· * _) (lineCoordinate.apply_symm_apply w).symm)

/-- The chart of the line is a parametrisation. -/
theorem isParametrization_lineChart (x : Total 0 1 l) :
    IsParametrization Set.univ x (lineChart x) :=
  ⟨.of_forall fun _ => (contDiff_lineChart x).contDiffAt, lineChart_zero x,
    injective_fderiv_lineChart x, .of_forall fun _ => trivial⟩

/-- Families of typical framed functions on the line, for a function `f` with the derivatives `f'`,
`f''` and `f'''` in the direction of the line. -/
theorem isTypicalFamily_line_iff {f f' f'' f''' : Total 0 1 l → ℝ}
    {v : Total 0 1 l → ℕ → (Fin 0 → ℝ) × (Fin 1 → ℝ)} {g : Ambient 0 1 l → ℝ}
    (hg : ContDiff ℝ ∞ g) (hf : ∀ x, f x = g x.toAmbient)
    (hf' : ∀ (q : ExtSimplex l) (t : ℝ),
      HasDerivAt (fun t => f (0, fun _ => t, q)) (f' (0, fun _ => t, q)) t)
    (hf'' : ∀ (q : ExtSimplex l) (t : ℝ),
      HasDerivAt (fun t => f' (0, fun _ => t, q)) (f'' (0, fun _ => t, q)) t)
    (hf''' : ∀ (q : ExtSimplex l) (t : ℝ),
      HasDerivAt (fun t => f'' (0, fun _ => t, q)) (f''' (0, fun _ => t, q)) t) :
    IsTypicalFamily 1 k Set.univ f v ↔
      (∀ x, (f' x ≠ 0 ∧ v x = 0) ∨ (f' x = 0 ∧ 0 < f'' x ∧ 0 ≤ k ∧ v x = 0) ∨
        (f' x = 0 ∧ f'' x < 0 ∧ 1 ≤ k ∧
          ∃ a : ℝ, a ^ 2 * f'' x = -2 ∧ v x = Pi.single 0 (a • (0, fun _ => 1))) ∨
        (f' x = 0 ∧ f'' x = 0 ∧ 1 ≤ k ∧ v x = 0 ∧ ∃ w : ℝ, 0 < w * f''' x ∧
          Tendsto (fun y => ‖v y 0‖⁻¹ • v y 0) (𝓝[{y | v y 0 ≠ 0}] x)
            (𝓝 (‖w • ((0, fun _ => 1) : (Fin 0 → ℝ) × (Fin 1 → ℝ))‖⁻¹ • w • (0, fun _ => 1))))) ∧
        ∀ i, ContinuousOn (fun x => v x i) {x | v x i ≠ 0} := by
  have h1 (x : Total 0 1 l) : IsTypicalPoint k Set.univ f v x (lineChart x) ↔ _ :=
    isTypicalPoint_curve_iff (h := fun s => f (0, fun _ => x.2.1 0 + s, x.2.2))
      (by simp only [hf, Total.toAmbient]; fun_prop) (fun s => rfl) (fderiv_lineChart x)
  have hx (x : Total 0 1 l) : (0, fun _ => x.2.1 0, x.2.2) = x :=
    Prod.ext (Subsingleton.elim _ _) (Prod.ext (funext fun i => by rw [Fin.fin_one_eq_zero i]) rfl)
  have hd {f f' : Total 0 1 l → ℝ} (hf : ∀ (q : ExtSimplex l) (t : ℝ),
      HasDerivAt (fun t => f (0, fun _ => t, q)) (f' (0, fun _ => t, q)) t) (x : Total 0 1 l) :
      (deriv fun s => f (0, fun _ => x.2.1 0 + s, x.2.2)) =
        fun s => f' (0, fun _ => x.2.1 0 + s, x.2.2) :=
    funext fun s => ((hf x.2.2 _).comp_const_add (x.2.1 0) s).deriv
  simp only [hd hf', hd hf'', hd hf''', add_zero, hx, Set.mem_univ, true_and] at h1
  simp only [← h1]
  constructor
  · exact fun h => ⟨fun x => h.isTypicalPoint_of (isParametrization_lineChart x),
      fun i => by simpa using h.continuousOn i⟩
  · exact fun h => ⟨fun x _ => isSubmersiveOnAt_univ x, fun x _ => ⟨g, hg, .of_forall hf⟩,
      fun x _ => ⟨lineChart x, isParametrization_lineChart x, h.1 x⟩, fun i => by simpa using h.2 i⟩

end Published2.FramedFunction
