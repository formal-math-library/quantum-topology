/-
Links carried by two tubes of a framed link from one family of curves.
-/
import Canon.Lemmas.Knot.SatelliteUnique

/-!
# Moving links inside the solid tori of a tube

* `Knot.Tube.exists_isotopicB_of_isCoreFamily_families`: a link carried by a tube from curves in
  several of its solid tori moves along core families, one in each solid torus.
* `Knot.Tube.exists_coreFamilies_of_hasFraming`: two orientation-preserving tubes with a common
  framing on a component differ there by core families.
* `Knot.Tube.isotopicB_of_families`: two orientation-preserving tubes of a link in the 3-sphere
  with the same framings carry isotopic links from one family of curves in their solid tori.
-/

open scoped Manifold ContDiff
open Metric (sphere)
open Real

noncomputable section

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n m : ℕ} {L : Link (𝓡 3) M n}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A link carried by a tube from curves in several of its solid tori, moved by one member of a
core family in each, is carried along by all members, through a smooth family of links. -/
theorem exists_isSmoothFamily_of_isCoreFamily_families (T : Tube L) (cmp : Fin m → Fin n)
    {Γ : Fin n → ℝ → ℝ × ℂ → ℝ × ℂ} (hΓ : ∀ j, IsCoreFamily (Γ (cmp j))) {c : Fin m → ℝ → ℝ × ℂ}
    (hc : ∀ j, ContDiff ℝ ∞ (c j)) (u₀ : ℝ) {D : Link (𝓡 3) M m}
    (hD : ∀ j t, D j t = T (cmp j) (Γ (cmp j) u₀ (c j t))) :
    ∃ F : ℝ → Link (𝓡 3) M m, Link.IsSmoothFamily F ∧
      ∀ u j t, F u j t = T (cmp j) (Γ (cmp j) u (c j t)) := by
  have key : ∀ j, ∃ F : ℝ → Link (𝓡 3) M 1, Link.IsSmoothFamily F ∧
      ∀ u t, F u 0 t = T (cmp j) (Γ (cmp j) u (c j t)) := fun j =>
    T.exists_isSmoothFamily_of_isCoreFamily (cmp j) (hΓ j) (hc j) u₀ (D := D.component j)
      fun t => hD j t
  choose F hF hFv using key
  refine ⟨fun u =>
    { isManifold := D.isManifold
      t2Space := D.t2Space
      toFun := fun j t => T (cmp j) (Γ (cmp j) u (c j t))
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
        obtain ⟨hi, h2, h1⟩ := T.injective (s := (Γ (cmp j) u (c j s)).1)
          (w := (Γ (cmp j) u (c j s)).2) (t := (Γ (cmp j') u (c j' t)).1)
          (w' := (Γ (cmp j') u (c j' t)).2) h
        rw [← hi] at h2 h1
        obtain ⟨g2, g1⟩ := (hΓ j).inj u _ _ h2 h1
        obtain ⟨e2, e1⟩ := (hΓ j).apply_congr u₀ g2 g1
        refine D.injective ?_
        rw [hD, hD, ← hi]
        exact (T.apply_eq_iff (s := (Γ (cmp j) u₀ (c j s)).1) (w := (Γ (cmp j) u₀ (c j s)).2)
          (t := (Γ (cmp j) u₀ (c j' t)).1) (w' := (Γ (cmp j) u₀ (c j' t)).2)).2 ⟨rfl, e2, e1⟩ },
    fun j => ?_, fun u j t => rfl⟩
  refine (hF j 0).congr fun p => ?_
  exact (hFv j p.1 p.2).symm

omit [IsManifold (𝓡 3) ∞ M] in
/-- The ends of a family that moves a link inside several solid tori of a tube are isotopic. -/
theorem exists_isotopicB_of_isCoreFamily_families (T : Tube L) (cmp : Fin m → Fin n)
    {Γ : Fin n → ℝ → ℝ × ℂ → ℝ × ℂ} (hΓ : ∀ j, IsCoreFamily (Γ (cmp j))) {c : Fin m → ℝ → ℝ × ℂ}
    (hc : ∀ j, ContDiff ℝ ∞ (c j)) (u₀ u₁ : ℝ) {D : Link (𝓡 3) M m}
    (hD : ∀ j t, D j t = T (cmp j) (Γ (cmp j) u₀ (c j t))) :
    ∃ D' : Link (𝓡 3) M m, (∀ j t, D' j t = T (cmp j) (Γ (cmp j) u₁ (c j t))) ∧
      D.IsotopicB D' := by
  obtain ⟨F, hF, hFv⟩ := T.exists_isSmoothFamily_of_isCoreFamily_families cmp hΓ hc u₀ hD
  have e : F u₀ = D := Link.ext fun j t => by rw [hFv, hD]
  refine ⟨F u₁, fun j t => hFv u₁ j t, ?_⟩
  rw [← e]
  exact Link.isotopic_of_isSmoothFamily hF u₀ u₁

/-- Two tubes of a link in the 3-sphere that preserve orientation and have a common framing on a
component differ there by core families: a copy of the second shrunk to some radius is the first
moved by a core family that joins it to the identity. -/
theorem exists_coreFamilies_of_hasFraming
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (A B : Tube K) (i : Fin n)
    {f : ℤ} (hA : A.HasFraming i f) (hB : B.HasFraming i f)
    {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hoA : A.PreservesOrientation o) (hoB : B.PreservesOrientation o) :
    ∃ (S : ℝ) (Γ₁ Γ₂ : ℝ → ℝ × ℂ → ℝ × ℂ), 0 ≤ S ∧ IsCoreFamily Γ₁ ∧ IsCoreFamily Γ₂ ∧
      (∀ p, A i (Γ₁ 1 p) = B i (p.1, radialShrink S p.2)) ∧
      (∀ p, Γ₁ 0 p = Γ₂ 0 p) ∧ ∀ p, Γ₂ 1 p = p := by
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
  -- the zero-framed push-off moves off the component, so the twist is trivial
  have hk : k = 0 := by
    let c : ℝ → ℝ × ℂ := fun t => twistMap (-f) (t, 1)
    have hcd : ContDiff ℝ ∞ c :=
      contDiff_id.prodMk (((contDiff_const.mul Complex.ofRealCLM.contDiff).mul
        contDiff_const).cexp.mul contDiff_const)
    have hc0 : ∀ t, (c t).2 ≠ 0 := fun t => mul_ne_zero (Complex.exp_ne_zero _) one_ne_zero
    obtain ⟨D₁, hD₁, h1⟩ := B.exists_isotopicOff_of_isCoreFamily i hΓ₁ (c := c) hcd 0 1
      (D := (B.twist fun _ => -f).longKnot i 0 1)
      (fun t => by
        simp [c, twistMap, twist_apply, Real.smoothTransition.zero, radialShrink_zero_left])
    obtain ⟨D₂, hD₂, h2⟩ := A.exists_isotopicOff_of_isCoreFamily i hΓ₃ (c := c) hcd 1 0 (D := D₁)
      (fun t => by
        rw [hD₁, hΓ₃1, hAG]
        simp [Real.smoothTransition.one])
    obtain ⟨D₃, hD₃, h3⟩ := A.exists_isotopicOff_of_isCoreFamily i hΓ₄ (c := c) hcd 0 1 (D := D₂)
      (fun t => by rw [hD₂, hΓ₃0, hΓ₄0])
    obtain ⟨F, hF, hF0, hF1, hoff⟩ := (h1.trans h2).trans h3
    have h := (B.twist fun _ => -f).parallelHomology_eq_one_iff_of_isSmoothFamily
      (A.twist fun _ => -f + k) i F hF
      (fun u t hx => hoff u 0 t ⟨hx, fun t' h0 => absurd h0 (hc0 t')⟩)
      (fun t => by rw [hF0]; simp)
      (fun t => by
        rw [hF1, hD₃, hΓ₄1]
        simp only [twist_apply, if_true, c, twistMap, mul_one, ← Complex.exp_add]
        push_cast
        ring_nf)
    have hB0 : (B.twist fun _ => -f).HasFraming i (f + -f) :=
      (B.hasFraming_twist_iff (fun _ => -f) i f).2 hB
    simp only [HasFraming, add_neg_cancel, zpow_zero] at hB0
    have g1 : (A.twist fun _ => -f + k).HasFraming i (f - k + (-f + k)) := by
      simp only [HasFraming, show f - k + (-f + k) = 0 by ring, zpow_zero]
      exact h.1 hB0
    have g2 : A.HasFraming i (f - k) := (A.hasFraming_twist_iff (fun _ => -f + k) i (f - k)).1 g1
    have := g2.unique_sphere hA
    omega
  subst hk
  refine ⟨S, Γ₃, Γ₄, hS, hΓ₃, hΓ₄, fun p => ?_, fun p => ?_, fun p => ?_⟩
  · rw [hΓ₃1, hAG]
  · rw [hΓ₃0, hΓ₄0]
  · rw [hΓ₄1]
    simp

/-- Two tubes of a link in the 3-sphere that preserve orientation and have the same framings
carry isotopic links from every family of smooth curves in their solid tori. -/
theorem isotopicB_of_families {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (A B : Tube K) (cmp : Fin m → Fin n) (f : Fin n → ℤ)
    (hA : ∀ j, A.HasFraming (cmp j) (f (cmp j))) (hB : ∀ j, B.HasFraming (cmp j) (f (cmp j)))
    {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hoA : A.PreservesOrientation o) (hoB : B.PreservesOrientation o) {c : Fin m → ℝ → ℝ × ℂ}
    (hc : ∀ j, ContDiff ℝ ∞ (c j))
    {D D' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (hD : ∀ j t, D j t = B (cmp j) (c j t)) (hD' : ∀ j t, D' j t = A (cmp j) (c j t)) :
    D.IsotopicB D' := by
  have key : ∀ i, ∃ (S : ℝ) (Γ₁ Γ₂ : ℝ → ℝ × ℂ → ℝ × ℂ), i ∈ Set.range cmp →
      0 ≤ S ∧ IsCoreFamily Γ₁ ∧ IsCoreFamily Γ₂ ∧
      (∀ p, A i (Γ₁ 1 p) = B i (p.1, radialShrink S p.2)) ∧
      (∀ p, Γ₁ 0 p = Γ₂ 0 p) ∧ ∀ p, Γ₂ 1 p = p := by
    intro i
    by_cases h : i ∈ Set.range cmp
    · obtain ⟨j, rfl⟩ := h
      obtain ⟨S, Γ₁, Γ₂, h'⟩ := A.exists_coreFamilies_of_hasFraming B _ (hA j) (hB j) hoA hoB
      exact ⟨S, Γ₁, Γ₂, fun _ => h'⟩
    · exact ⟨0, fun _ p => p, fun _ p => p, fun h' => absurd h' h⟩
  choose S Γ₁ Γ₂ h using key
  have hj := fun j => h (cmp j) ⟨j, rfl⟩
  obtain ⟨D₁, hD₁, h1⟩ := B.exists_isotopicB_of_isCoreFamily_families cmp
    (Γ := fun i u p => (p.1, radialShrink (S i * Real.smoothTransition u) p.2))
    (fun j => isCoreFamily_radialShrink (hj j).1) hc 0 1 (D := D)
    (fun j t => by
      rw [hD]
      simp [Real.smoothTransition.zero, radialShrink_zero_left])
  obtain ⟨D₂, hD₂, h2⟩ := A.exists_isotopicB_of_isCoreFamily_families cmp (Γ := Γ₁)
    (fun j => (hj j).2.1) hc 1 0 (D := D₁)
    (fun j t => by
      rw [hD₁, (hj j).2.2.2.1]
      simp [Real.smoothTransition.one])
  obtain ⟨D₃, hD₃, h3⟩ := A.exists_isotopicB_of_isCoreFamily_families cmp (Γ := Γ₂)
    (fun j => (hj j).2.2.1) hc 0 1 (D := D₂) (fun j t => by rw [hD₂, (hj j).2.2.2.2.1])
  have e : D₃ = D' := Link.ext fun j t => by rw [hD₃, (hj j).2.2.2.2.2, hD']
  rw [← e]
  exact (h1.trans h2).trans h3

end Knot.Tube
