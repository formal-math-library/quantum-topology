/-
Germs of vanishing cycles where a function is a sum of squares.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.Boxes
import Canon.Lemmas.FurtherTheory.LagrangianFloer.ReducedGerms

/-!
# Sums of squares

Let `f` be a sum of `d + 1` squares of coordinates near `x`.  Then the germs at `x` of the cone of
the constants in the cochains of the logarithms of `f` have cohomology of rank one, in degree `d`.
-/

open CategoryTheory Limits TopologicalSpace AlgebraicTopology FarTopology.SkeinFloer Metric Set
  Topology

noncomputable section

namespace FurtherTheory.LagrangianFloer

variable (k : Type) [CommRing k] {U : TopCat.{0}} (f : U → ℂ)

/-- The part over an open set of the cover by logarithms. -/
def overHomeomorph (V : Opens U) : (Opens.map (expProjection f)).obj V ≃ₜ logLocus f V where
  toFun q := ⟨q.1.1, q.2, q.1.2⟩
  invFun p := ⟨⟨p.1, p.2.2⟩, p.2.1⟩

/-- The same as a continuous map. -/
abbrev overMap (V : Opens U) : C((Opens.map (expProjection f)).obj V, logLocus f V) :=
  overHomeomorph f V

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {d : ℕ}
  {e : OpenPartialHomeomorph (Y × SplitCoord d) U} {x₀ : Y}
  (h₀ : (x₀, (0 : SplitCoord d)) ∈ e.source) {f} (hf : ∀ p ∈ e.source, f (e p) = splitSquare p.2)
include h₀ hf

/-- The vanishing class of the coordinates generates the reduced cohomology over all small boxes. -/
theorem exists_coneGenerator : ∃ (V : Opens U) (_ : e (x₀, 0) ∈ V)
    (γ : singularCohomologyB k ((Opens.map (expProjection f)).obj V) k d),
    ∀ W : Opens U, e (x₀, 0) ∈ W → ∃ (W' : Opens U) (h : W' ≤ V), W' ≤ W ∧ e (x₀, 0) ∈ W' ∧
      Nonempty ((Opens.map (expProjection f)).obj W') ∧ IsReducedGenerator k (classRes h γ) ∧
        ∀ j ≠ d, pointClasses k ((Opens.map (expProjection f)).obj W') j = ⊤ := by
  obtain ⟨δ, hδ, h, -, ho, hx⟩ := exists_coordinateBox_subset h₀ Filter.univ_mem
  have hf' {δ : ℝ} (h : germDomain (ball x₀ δ) (EuclideanSpace ℝ (Fin (d + 1))) δ ⊆ e.source) :
      ∀ p ∈ germDomain (ball x₀ δ) (EuclideanSpace ℝ (Fin (d + 1))) δ, f (e p) = splitSquare p.2 :=
    fun p hp => hf p (h hp)
  let V : Opens U := ⟨_, ho⟩
  refine ⟨V, hx, singularCohomologyB.map k k d (overMap f V)
    (vanishingClass k (boxCoordinate h) (splitSquare_boxCoordinate h (hf' h))), fun W hW => ?_⟩
  obtain ⟨δ', hδ', h', hW', ho', hx'⟩ := exists_coordinateBox_subset h₀
    ((W ⊓ V).isOpen.mem_nhds ⟨hW, hx⟩)
  let V' : Opens U := ⟨_, ho'⟩
  have hV : V' ≤ V := fun u hu => (hW' hu).2
  have hb (n : ℕ) := bijective_map_homeomorph k (overHomeomorph f V') n
  refine ⟨V', hV, fun u hu => (hW' hu).1, hx', ?_, ?_, fun j hj => ?_⟩
  · exact (nonempty_logLocus_coordinateBox h' (hf' h') (mem_ball_self hδ') hδ').map
      (overHomeomorph f V').symm
  · have key : classRes hV (singularCohomologyB.map k k d (overMap f V)
        (vanishingClass k (boxCoordinate h) (splitSquare_boxCoordinate h (hf' h)))) =
        singularCohomologyB.map k k d (overMap f V')
          (vanishingClass k (boxCoordinate h') (splitSquare_boxCoordinate h' (hf' h'))) := by
      rw [← map_vanishingClass (ContinuousMap.id U) (fun u hu => hV hu) (fun _ _ => rfl)
        (boxCoordinate h) (splitSquare_boxCoordinate h (hf' h)) (boxCoordinate h')
        (splitSquare_boxCoordinate h' (hf' h')) fun _ => rfl]
      rw [singularCohomologyB.map_map, singularCohomologyB.map_map]
      rfl
    rw [key]
    exact (isReducedGenerator_vanishingClass h' (hf' h') (convex_ball _ _) (mem_ball_self hδ')
      hδ').map (hb d)
  · refine eq_top_iff.2 fun c _ => ?_
    obtain ⟨c, rfl⟩ := (hb j).2 c
    exact map_mem_pointClasses _ (pointClasses_logLocus_eq_top (R := k) h' (hf' h')
      (convex_ball _ _) (mem_ball_self hδ') hδ' hj ▸ Submodule.mem_top)

omit [NormedSpace ℝ Y] h₀ hf in
/-- **The germs of vanishing cycles where a function is a sum of `m` squares** have rank one, in
degree `m - 1`. -/
theorem homology_constantsCone_of_squares [NormedSpace ℝ Y] [T2Space (expCover f)]
    (hX : ∀ V : Opens (expCover f), ParacompactSpace V) {m : ℕ}
    {e : OpenPartialHomeomorph (Y × (Fin m → ℂ)) U} (h₀ : (x₀, (0 : Fin m → ℂ)) ∈ e.source)
    (hf : ∀ p ∈ e.source, f (e p) = ∑ i, p.2 i ^ 2) :
    Nonempty ((constantsCone k (expProjection f) (e (x₀, 0))).homology ((m : ℤ) - 1) ≃ₗ[k] k) ∧
      ∀ i ≠ (m : ℤ) - 1, IsZero ((constantsCone k (expProjection f) (e (x₀, 0))).homology i) := by
  cases m with
  | zero =>
    have hV : IsEmpty ((Opens.map (expProjection f)).obj ⟨e.target, e.open_target⟩) := by
      refine ⟨fun q => Complex.exp_ne_zero q.1.1.2 (q.1.2.trans ?_)⟩
      exact (congrArg f (e.right_inv q.2)).symm.trans
        ((hf _ (e.map_target q.2)).trans (Fin.sum_univ_zero _))
    simpa using homology_constantsCone_of_isEmpty (k := k) hX (e.map_source h₀) hV
  | succ d =>
    let a := ((Homeomorph.refl Y).prodCongr (splitComplexHomeomorph d)).toOpenPartialHomeomorph
    have ha : a (x₀, (0 : SplitCoord d)) = (x₀, 0) := Prod.ext rfl (funext fun i => rfl)
    have h₀' : (x₀, (0 : SplitCoord d)) ∈ (a.trans e).source := by
      rw [a.trans_source e]
      exact ⟨trivial, (congrArg (· ∈ e.source) ha).mpr h₀⟩
    obtain ⟨V, hV, γ, H⟩ := exists_coneGenerator k (f := f) h₀' fun p hp => by
      rw [a.trans_source e] at hp
      refine (hf _ hp.2).trans ((splitSquare_splitOfComplex _).symm.trans (congrArg splitSquare ?_))
      exact (splitComplexHomeomorph d).left_inv p.2
    have h : (a.trans e) (x₀, 0) = e (x₀, 0) := congrArg e ha
    rw [h] at hV H
    rw [show ((d + 1 : ℕ) : ℤ) - 1 = (d : ℕ) by simp]
    exact ⟨⟨(LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ _)
      (bijective_smul_coneClass hV hX H)).symm⟩,
        fun i hi => isZero_homology_constantsCone hX H hi⟩

end FurtherTheory.LagrangianFloer

end
