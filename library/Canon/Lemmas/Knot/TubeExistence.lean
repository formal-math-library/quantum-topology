import Canon.Knot.Tube
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Analysis.ThinTube

/-!
# Existence of tubular neighbourhoods of links in `ℝ³`

Every link in `ℝ³` has a tubular neighbourhood (`Knot.Tube.nonempty`), and the closed tubular
neighbourhood can be taken inside any given neighbourhood of the link
(`Knot.Tube.exists_closedTube_subset`).  More precisely, any smooth family of discs that is
transverse to the link is a tubular neighbourhood once the discs are small
(`Knot.Tube.exists_eq_comp_univBall`).

The tube around a component `γ` is built from the disc bundle map
`(t, z) ↦ γ t + (re z) v + (im z) (γ' t × v)` (`NormalFrame.discMap`), where `v` is a
direction parallel to no tangent of `γ`; by the compactness arguments of
`Canon.Lemmas.Analysis.ThinTube` its restriction to discs of a small radius `ε` is an embedding,
and the discs are reparametrized by `ℂ` (`Knot.Tube.ofThin`).
-/

open scoped Manifold ContDiff

namespace Knot

namespace Tube

variable {n : ℕ}

/-- For `ψ` the standard diffeomorphism of `ℂ` onto the disc of radius `ε`, the differential of
`(t, w) ↦ Φ (t, ψ w)` is injective wherever the differential of `Φ` is invertible. -/
theorem mfderiv_comp_univBall_injective {Φ : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    (hΦ : ContDiff ℝ ∞ Φ) {ε : ℝ} (hε : 0 < ε) (p : ℝ × ℂ)
    (hinv : ∃ e : (ℝ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      (e : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) =
        fderiv ℝ Φ (p.1, OpenPartialHomeomorph.univBall (0 : ℂ) ε p.2)) :
    Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3)
      (fun q : ℝ × ℂ => Φ (q.1, OpenPartialHomeomorph.univBall (0 : ℂ) ε q.2)) p) := by
  set ψ := OpenPartialHomeomorph.univBall (0 : ℂ) ε with hψ
  have hm : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (fun q : ℝ × ℂ => Φ (q.1, ψ q.2)) p =
      fderiv ℝ (fun q : ℝ × ℂ => Φ (q.1, ψ q.2)) p := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact mfderiv_eq_fderiv
  rw [hm]
  obtain ⟨e, he⟩ := hinv
  have hψd : HasFDerivAt ψ (fderiv ℝ ψ p.2) p.2 :=
    ((OpenPartialHomeomorph.contDiff_univBall (n := 1)).differentiable (by norm_num)
      p.2).hasFDerivAt
  have hG : HasFDerivAt (fun q : ℝ × ℂ => (q.1, ψ q.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        ((fderiv ℝ ψ p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) p :=
    hasFDerivAt_fst.prodMk (hψd.comp p hasFDerivAt_snd)
  have hΦd : HasFDerivAt Φ (e : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (p.1, ψ p.2) := by
    rw [he]
    exact ((hΦ.differentiable (by simp)) _).hasFDerivAt
  have hc : fderiv ℝ (fun q : ℝ × ℂ => Φ (q.1, ψ q.2)) p =
      (e : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
        ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
          ((fderiv ℝ ψ p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) :=
    (hΦd.comp p hG).fderiv
  rw [hc]
  intro a b hab
  have h1 : ((a.1, fderiv ℝ ψ p.2 a.2) : ℝ × ℂ) = (b.1, fderiv ℝ ψ p.2 b.2) := e.injective hab
  have h2 : a.1 = b.1 := (Prod.mk.injEq _ _ _ _ ▸ h1).1
  have h3 : fderiv ℝ ψ p.2 a.2 = fderiv ℝ ψ p.2 b.2 := (Prod.mk.injEq _ _ _ _ ▸ h1).2
  exact Prod.ext h2 (ThinTube.injective_fderiv_univBall hε p.2 h3)

/-- The tubular neighbourhood of a link `L` of `ℝ³` obtained from a thin tube: if the smooth maps
`Φ i : ℝ × ℂ → ℝ³`, periodic in the first variable and restricting to the components of `L` on
`ℝ × {0}`, are jointly injective modulo the period and have invertible differentials on the discs
of radius `ε`, then reparametrizing these discs by `ℂ` gives a tubular neighbourhood of `L`. -/
noncomputable def ofThin (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (Φ : Fin n → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) (hΦ : ∀ i, ContDiff ℝ ∞ (Φ i))
    (hper : ∀ i t z, Φ i (t + 2 * Real.pi, z) = Φ i (t, z)) (hcore : ∀ i t, Φ i (t, 0) = L i t)
    {ε : ℝ} (hε : 0 < ε)
    (hinv : ∀ i t z, ‖z‖ < ε → ∃ e : (ℝ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      (e : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) = fderiv ℝ (Φ i) (t, z))
    (hinj : ∀ i j s t z z', ‖z‖ < ε → ‖z'‖ < ε → Φ i (s, z) = Φ j (t, z') →
      i = j ∧ z = z' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) : Tube L where
  toFun i p := Φ i (p.1, OpenPartialHomeomorph.univBall (0 : ℂ) ε p.2)
  contMDiff' i := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact contMDiff_iff_contDiff.2 ((hΦ i).comp
      (contDiff_fst.prodMk (OpenPartialHomeomorph.contDiff_univBall.comp contDiff_snd)))
  periodic' i t w := hper i t _
  mfderiv_injective' i p :=
    mfderiv_comp_univBall_injective (hΦ i) hε p
      (hinv i p.1 _ (mem_ball_zero_iff.1 (ThinTube.univBall_mem_ball hε p.2)))
  injective' i j s t w w' h := by
    obtain ⟨hij, hz, hk⟩ := hinj i j s t _ _
      (mem_ball_zero_iff.1 (ThinTube.univBall_mem_ball hε w))
      (mem_ball_zero_iff.1 (ThinTube.univBall_mem_ball hε w')) h
    exact ⟨hij, ThinTube.injective_univBall hz, hk⟩
  core' i t := by
    simp only [OpenPartialHomeomorph.univBall_apply_zero]
    exact hcore i t

/-- The points of the tube `Knot.Tube.ofThin` are the values of the maps `Φ i` on the discs of
radius `ε`. -/
theorem ofThin_apply (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (Φ : Fin n → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) (hΦ : ∀ i, ContDiff ℝ ∞ (Φ i))
    (hper : ∀ i t z, Φ i (t + 2 * Real.pi, z) = Φ i (t, z)) (hcore : ∀ i t, Φ i (t, 0) = L i t)
    {ε : ℝ} (hε : 0 < ε)
    (hinv : ∀ i t z, ‖z‖ < ε → ∃ e : (ℝ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      (e : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) = fderiv ℝ (Φ i) (t, z))
    (hinj : ∀ i j s t z z', ‖z‖ < ε → ‖z'‖ < ε → Φ i (s, z) = Φ j (t, z') →
      i = j ∧ z = z' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) (i : Fin n) (p : ℝ × ℂ) :
    ofThin L Φ hΦ hper hcore hε hinv hinj i p =
      Φ i (p.1, OpenPartialHomeomorph.univBall (0 : ℂ) ε p.2) :=
  rfl

/-- **Thin tubes with prescribed discs.**  Let the smooth maps `Φ i : ℝ × ℂ → ℝ³` be periodic in
the first variable, restrict to the components of the link `L` on `ℝ × {0}` and have invertible
differentials along `ℝ × {0}`.  Then for some radius `ε`, which can be taken below any given
positive bound, the restrictions of the maps `Φ i` to the discs of radius `ε`, reparametrized by
`ℂ`, form a tubular neighbourhood of `L`. -/
theorem exists_eq_comp_univBall (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (Φ : Fin n → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) (hΦ : ∀ i, ContDiff ℝ ∞ (Φ i))
    (hper : ∀ i t z, Φ i (t + 2 * Real.pi, z) = Φ i (t, z)) (hcore : ∀ i t, Φ i (t, 0) = L i t)
    (hinv0 : ∀ i t, ∃ e : (ℝ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      (e : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) = fderiv ℝ (Φ i) (t, 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧ ∃ T : Tube L, ∀ i p,
      T i p = Φ i (p.1, OpenPartialHomeomorph.univBall (0 : ℂ) ε p.2) := by
  have hΦ1 : ∀ i, ContDiff ℝ 1 (Φ i) := fun i => (hΦ i).of_le (by norm_cast)
  -- thin tubes: embedded, immersed, pairwise disjoint
  have h1 : ∀ i, ∃ ε > 0, ∀ s t x y, ‖x‖ < ε → ‖y‖ < ε → Φ i (s, x) = Φ i (t, y) →
      x = y ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := fun i =>
    ThinTube.exists_pos_forall_eq_imp (hΦ1 i) (hper i) (hinv0 i) fun s t h =>
      (L.injective (by rw [← hcore, ← hcore]; exact h)).2
  have h2 : ∀ i, ∃ ε > 0, ∀ t x, ‖x‖ < ε → ∃ e : (ℝ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      (e : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) = fderiv ℝ (Φ i) (t, x) := fun i =>
    ThinTube.exists_pos_forall_fderiv_invertible (hΦ1 i) (hper i) (hinv0 i)
  have h3 : ∀ p : Fin n × Fin n, ∃ ε > 0, p.1 ≠ p.2 → ∀ s t x y, ‖x‖ < ε → ‖y‖ < ε →
      Φ p.1 (s, x) ≠ Φ p.2 (t, y) := by
    rintro ⟨i, j⟩
    by_cases hij : i = j
    · exact ⟨1, one_pos, fun h => absurd hij h⟩
    · obtain ⟨ε, hε, h⟩ := ThinTube.exists_pos_forall_ne (hΦ i).continuous (hΦ j).continuous
        (hper i) (hper j) fun s t h =>
          hij (L.injective (by rw [← hcore, ← hcore]; exact h)).1
      exact ⟨ε, hε, fun _ => h⟩
  choose ε₁ hε₁ H1 using h1
  choose ε₂ hε₂ H2 using h2
  choose ε₃ hε₃ H3 using h3
  -- a common radius
  obtain ⟨ε, hε, hεδ, hle⟩ : ∃ ε > 0, ε ≤ δ ∧ ∀ p : Fin n × Fin n,
      ε ≤ min (min (ε₁ p.1) (ε₂ p.1)) (ε₃ p) := by
    have hpos : ∀ p : Fin n × Fin n, 0 < min (min (ε₁ p.1) (ε₂ p.1)) (ε₃ p) :=
      fun p => lt_min (lt_min (hε₁ _) (hε₂ _)) (hε₃ _)
    rcases isEmpty_or_nonempty (Fin n × Fin n) with h | h
    · exact ⟨δ, hδ, le_rfl, fun p => isEmptyElim p⟩
    · obtain ⟨p₀, hp₀⟩ := Finite.exists_min
        fun p : Fin n × Fin n => min (min (ε₁ p.1) (ε₂ p.1)) (ε₃ p)
      exact ⟨min δ _, lt_min hδ (hpos p₀), min_le_left _ _,
        fun p => (min_le_right _ _).trans (hp₀ p)⟩
  have hle₁ : ∀ i, ε ≤ ε₁ i := fun i =>
    (hle (i, i)).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hle₂ : ∀ i, ε ≤ ε₂ i := fun i =>
    (hle (i, i)).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hle₃ : ∀ i j, ε ≤ ε₃ (i, j) := fun i j => (hle (i, j)).trans (min_le_right _ _)
  have hinv : ∀ i t z, ‖z‖ < ε → ∃ e : (ℝ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      (e : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) = fderiv ℝ (Φ i) (t, z) := fun i t z hz =>
    H2 i t z (hz.trans_le (hle₂ i))
  have hinj : ∀ i j s t z z', ‖z‖ < ε → ‖z'‖ < ε → Φ i (s, z) = Φ j (t, z') →
      i = j ∧ z = z' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    intro i j s t z z' hz hz' h
    by_cases hij : i = j
    · subst hij
      exact ⟨rfl, H1 i s t z z' (hz.trans_le (hle₁ i)) (hz'.trans_le (hle₁ i)) h⟩
    · exact absurd h (H3 (i, j) hij s t z z' (hz.trans_le (hle₃ i j)) (hz'.trans_le (hle₃ i j)))
  exact ⟨ε, hε, hεδ, ofThin L Φ hΦ hper hcore hε hinv hinj, fun i p => rfl⟩

/-- **Tubular neighbourhood theorem** for links in `ℝ³`, with control of the size: every
neighbourhood `U` of a link `L` contains the closed tubular neighbourhood of some tube of `L`. -/
theorem exists_closedTube_subset (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (hLU : L.carrier ⊆ U) :
    ∃ T : Tube L, T.closedTube ⊆ U := by
  -- a direction parallel to no tangent, for each component
  choose v hv using fun i => NormalFrame.exists_forall_ne_smul_deriv (L.contDiff i)
  set Φ : Fin n → ℝ × ℂ → EuclideanSpace ℝ (Fin 3) :=
    fun i => NormalFrame.discMap (L i) (v i) with hΦdef
  have hΦ : ∀ i, ContDiff ℝ ∞ (Φ i) := fun i => NormalFrame.contDiff_discMap (L.contDiff i) (v i)
  have hper : ∀ i t z, Φ i (t + 2 * Real.pi, z) = Φ i (t, z) := fun i =>
    NormalFrame.discMap_add_two_pi (L.periodic i) (v i)
  have hcore : ∀ i t, Φ i (t, 0) = L i t := fun i t => NormalFrame.discMap_zero (L i) (v i) t
  have hinv0 : ∀ i t, ∃ e : (ℝ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      (e : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) = fderiv ℝ (Φ i) (t, 0) := fun i t =>
    NormalFrame.exists_equiv_fderiv_discMap (L.contDiff i) (L.deriv_ne_zero i t)
      (fun r => hv i r t)
  -- thin tubes lie inside `U`
  have h4 : ∀ i, ∃ ε > 0, ∀ t x, ‖x‖ < ε → Φ i (t, x) ∈ U := fun i =>
    ThinTube.exists_pos_forall_mem (hΦ i).continuous (hper i) hU fun t => by
      rw [hcore]
      exact hLU (L.apply_mem_carrier i t)
  choose ε₄ hε₄ H4 using h4
  obtain ⟨δ, hδ, hle⟩ : ∃ δ > 0, ∀ i : Fin n, δ ≤ ε₄ i := by
    rcases isEmpty_or_nonempty (Fin n) with h | h
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_min ε₄
      exact ⟨_, hε₄ i₀, hi₀⟩
  obtain ⟨ε, hε, hεδ, T, hT⟩ := exists_eq_comp_univBall L Φ hΦ hper hcore hinv0 hδ
  refine ⟨T, ?_⟩
  intro x hx
  obtain ⟨i, p, -, rfl⟩ : ∃ i, ∃ p ∈ (Set.univ ×ˢ Metric.closedBall (0 : ℂ) 1 : Set (ℝ × ℂ)),
      T i p = x := by
    simpa [closedTube] using hx
  rw [hT]
  exact H4 i _ _ ((mem_ball_zero_iff.1 (ThinTube.univBall_mem_ball hε p.2)).trans_le
    (hεδ.trans (hle i)))

/-- **Tubular neighbourhood theorem** for links in `ℝ³`: every link in `ℝ³` has a tubular
neighbourhood. -/
theorem nonempty (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) : Nonempty (Tube L) := by
  obtain ⟨T, -⟩ := exists_closedTube_subset L isOpen_univ (Set.subset_univ _)
  exact ⟨T⟩

end Tube

end Knot
