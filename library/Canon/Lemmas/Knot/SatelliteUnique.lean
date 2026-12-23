/-
Links carried by two tubes of a knot from one family of curves.
-/
import Canon.Lemmas.Knot.TubeCone

/-!
# Moving links inside tubes

* `Knot.Tube.exists_isSmoothFamily_of_isCoreFamily_family`: a link carried by a tube from a family
  of curves moves along a core family.
* `Knot.Tube.isotopicB_of_family`: two zero-framed orientation-preserving tubes of a link in the
  3-sphere carry isotopic links from one family of curves.
-/

open scoped Manifold ContDiff
open Metric (sphere)
open Real

noncomputable section

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n m : ℕ} {L : Link (𝓡 3) M n}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A link carried by a tube from a family of smooth curves moved by one member of a core family
is carried along by all members, through a smooth family of links. -/
theorem exists_isSmoothFamily_of_isCoreFamily_family (T : Tube L) (i : Fin n)
    {Γ : ℝ → ℝ × ℂ → ℝ × ℂ} (hΓ : IsCoreFamily Γ) {c : Fin m → ℝ → ℝ × ℂ}
    (hc : ∀ j, ContDiff ℝ ∞ (c j)) (u₀ : ℝ) {D : Link (𝓡 3) M m}
    (hD : ∀ j t, D j t = T i (Γ u₀ (c j t))) :
    ∃ F : ℝ → Link (𝓡 3) M m, Link.IsSmoothFamily F ∧ ∀ u j t, F u j t = T i (Γ u (c j t)) := by
  have key : ∀ j, ∃ F : ℝ → Link (𝓡 3) M 1, Link.IsSmoothFamily F ∧
      ∀ u t, F u 0 t = T i (Γ u (c j t)) := fun j =>
    T.exists_isSmoothFamily_of_isCoreFamily i hΓ (hc j) u₀ (D := D.component j) fun t => hD j t
  choose F hF hFv using key
  refine ⟨fun u =>
    { isManifold := D.isManifold
      t2Space := D.t2Space
      toFun := fun j t => T i (Γ u (c j t))
      contMDiff' := fun j => by
        have h := (F j u).contMDiff 0
        rwa [funext (hFv j u)] at h
      periodic' := fun j => by
        have h := (F j u).periodic 0
        rwa [funext (hFv j u)] at h
      mfderiv_ne_zero' := fun j t => by
        have h := (F j u).mfderiv_ne_zero 0 t
        rwa [funext (hFv j u)] at h
      injective' := fun j j' s t h => by
        obtain ⟨-, h2, h1⟩ := T.injective (s := (Γ u (c j s)).1) (w := (Γ u (c j s)).2)
          (t := (Γ u (c j' t)).1) (w' := (Γ u (c j' t)).2) h
        obtain ⟨g2, g1⟩ := hΓ.inj u _ _ h2 h1
        obtain ⟨e2, e1⟩ := hΓ.apply_congr u₀ g2 g1
        refine D.injective ?_
        rw [hD, hD]
        exact (T.apply_eq_iff (s := (Γ u₀ (c j s)).1) (w := (Γ u₀ (c j s)).2)
          (t := (Γ u₀ (c j' t)).1) (w' := (Γ u₀ (c j' t)).2)).2 ⟨rfl, e2, e1⟩ },
    fun j => ?_, fun u j t => rfl⟩
  refine (hF j 0).congr fun p => ?_
  exact (hFv j p.1 p.2).symm

omit [IsManifold (𝓡 3) ∞ M] in
/-- The ends of the family that moves a link inside a tube are isotopic. -/
theorem exists_isotopicB_of_isCoreFamily_family (T : Tube L) (i : Fin n)
    {Γ : ℝ → ℝ × ℂ → ℝ × ℂ} (hΓ : IsCoreFamily Γ) {c : Fin m → ℝ → ℝ × ℂ}
    (hc : ∀ j, ContDiff ℝ ∞ (c j)) (u₀ u₁ : ℝ) {D : Link (𝓡 3) M m}
    (hD : ∀ j t, D j t = T i (Γ u₀ (c j t))) :
    ∃ D' : Link (𝓡 3) M m, (∀ j t, D' j t = T i (Γ u₁ (c j t))) ∧ D.IsotopicB D' := by
  obtain ⟨F, hF, hFv⟩ := T.exists_isSmoothFamily_of_isCoreFamily_family i hΓ hc u₀ hD
  have e : F u₀ = D := Link.ext fun j t => by rw [hFv, hD]
  refine ⟨F u₁, fun j t => hFv u₁ j t, ?_⟩
  rw [← e]
  exact Link.isotopic_of_isSmoothFamily hF u₀ u₁

/-- Two tubes of a link in the 3-sphere that preserve orientation and are zero-framed at a
component carry isotopic links from every family of smooth curves of the solid torus. -/
theorem isotopicB_of_family {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (A B : Tube K) (i : Fin n) (hA : A.parallelHomology i = 1) (hB : B.parallelHomology i = 1)
    {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hoA : A.PreservesOrientation o) (hoB : B.PreservesOrientation o) {c : Fin m → ℝ → ℝ × ℂ}
    (hc : ∀ j, ContDiff ℝ ∞ (c j))
    {D D' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (hD : ∀ j t, D j t = B i (c j t)) (hD' : ∀ j t, D' j t = A i (c j t)) : D.IsotopicB D' := by
  obtain ⟨S, G, hS, hG, hAG⟩ := A.exists_isCoreFamily_lift B i
  obtain ⟨Γ₃, a, b, hΓ₃, hΓ₃1, ha, hb, hpa, hpb, hdet, hne, hΓ₃0⟩ :=
    exists_isCoreFamily_straighten hG
  obtain ⟨Γ₄, k, ε, hΓ₄, hΓ₄0, hΓ₄1, hε⟩ := exists_isCoreFamily_frame_twist_sign ha hb hpa hpb
    (fun t => by rw [hdet]; exact hne t)
  obtain rfl : ε = true :=
    hε.2 fun t => by
      rw [hdet]
      exact coreDet_pos_of_preservesOrientation hoA hoB i hG hAG t
  have hΓ₁ := isCoreFamily_radialShrink hS
  -- the parallel moves off the component, so the twist is trivial
  have hk : k = 0 := by
    obtain ⟨D₁, hD₁, h1⟩ := B.exists_isotopicOff_of_isCoreFamily i hΓ₁
      (c := fun t => (t, (1 : ℂ))) (contDiff_id.prodMk contDiff_const) 0 1
      (D := B.longKnot i 0 1)
      (fun t => by simp [Real.smoothTransition.zero, radialShrink_zero_left])
    obtain ⟨D₂, hD₂, h2⟩ := A.exists_isotopicOff_of_isCoreFamily i hΓ₃
      (c := fun t => (t, (1 : ℂ))) (contDiff_id.prodMk contDiff_const) 1 0 (D := D₁)
      (fun t => by
        rw [hD₁, hΓ₃1, hAG]
        simp [Real.smoothTransition.one])
    obtain ⟨D₃, hD₃, h3⟩ := A.exists_isotopicOff_of_isCoreFamily i hΓ₄
      (c := fun t => (t, (1 : ℂ))) (contDiff_id.prodMk contDiff_const) 0 1 (D := D₂)
      (fun t => by rw [hD₂, hΓ₃0, hΓ₄0])
    obtain ⟨F, hF, hF0, hF1, hoff⟩ := (h1.trans h2).trans h3
    have h := B.parallelHomology_eq_one_iff_of_isSmoothFamily (A.twist fun _ => k) i F hF
      (fun u t hx => hoff u 0 t ⟨hx, fun t' h0 => absurd h0 one_ne_zero⟩)
      (fun t => by rw [hF0]; simp) (fun t => by rw [hF1, hD₃, hΓ₄1, twist_apply]; simp)
    have g1 : (A.twist fun _ => k).HasFraming i (-k + k) := by
      unfold HasFraming
      rw [neg_add_cancel, zpow_zero]
      exact h.1 hB
    have g2 : A.HasFraming i (-k) := (A.hasFraming_twist_iff (fun _ => k) i (-k)).1 g1
    have g3 : A.HasFraming i 0 := by
      unfold HasFraming
      rw [zpow_zero]
      exact hA
    exact neg_eq_zero.1 (g2.unique_sphere g3)
  subst hk
  obtain ⟨D₁, hD₁, h1⟩ := B.exists_isotopicB_of_isCoreFamily_family i hΓ₁ hc 0 1 (D := D)
    (fun j t => by
      rw [hD]
      simp [Real.smoothTransition.zero, radialShrink_zero_left])
  obtain ⟨D₂, hD₂, h2⟩ := A.exists_isotopicB_of_isCoreFamily_family i hΓ₃ hc 1 0 (D := D₁)
    (fun j t => by
      rw [hD₁, hΓ₃1, hAG]
      simp [Real.smoothTransition.one])
  obtain ⟨D₃, hD₃, h3⟩ := A.exists_isotopicB_of_isCoreFamily_family i hΓ₄ hc 0 1 (D := D₂)
    (fun j t => by rw [hD₂, hΓ₃0, hΓ₄0])
  have e : D₃ = D' := Link.ext fun j t => by
    rw [hD₃, hΓ₄1, hD']
    simp
  rw [← e]
  exact (h1.trans h2).trans h3

end Knot.Tube
