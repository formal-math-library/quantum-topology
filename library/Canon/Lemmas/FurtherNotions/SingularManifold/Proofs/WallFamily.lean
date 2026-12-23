import Canon.Lemmas.FurtherNotions.SingularManifold.Proofs.LinkFamily
import Canon.Lemmas.FurtherNotions.SingularManifold.Proofs.SmoothFamilies
import Canon.Lemmas.FurtherNotions.SingularManifold.WallHeights

/-!
# The walls along the links

Over the points of a deeper stratum the points of a wall are a smooth family of maps in finitely
many coordinates of the links, and the vectors over the zero vectors are its differentials.

## Main results

* `ConeMaps.CollarSystem.IsBody.exists_isSmoothFamily_cut`: this family.
-/

open Bundle HigherBord Set Function Filter

open scoped ContDiff Manifold Topology

namespace CobordismSingularities

variable {n k : ℕ} {X : StructuredSingularityDatum n k} {M : Type} [TopologicalSpace M]
  {S : ConeMaps X M}

namespace ConeMaps.CollarSystem

variable {C : S.CollarSystem} {i : Fin k} {j : Fin (k + 1)}
  {β : ∀ c : Fin (k + 1), S.Stratum c → ℕ → ℝ} {r : ℕ}

/-- The coordinates of a vector of the cut-open stratum are differentials. -/
theorem IsBody.snd_cut_apply (B : C.IsBody r β) (w : TangentBundle (𝓡 (n - (j : ℕ))) (S.Stratum j))
    (p : ℕ) : (C.cut β r j w).2 p =
      mfderiv (𝓡 (n - (j : ℕ))) 𝓘(ℝ) (fun y => C.profile β j y p) w.1 w.2 := by
  show extendZero r _ p = _
  unfold extendZero
  split_ifs with hr
  · exact mfderiv_coord (((B.isProfile j).smooth w.1).mdifferentiableAt (by simp)) w.2 ⟨p, hr⟩
  · rw [funext fun y => B.profile_eq_zero_of_le (y := y) (not_lt.1 hr), mfderiv_const]
    rfl

/-- Along the links every coordinate of the points and vectors of a wall is a smooth family. -/
theorem IsBody.exists_isSmoothFamily_cut_apply [CompactSpace M] [T2Space M]
    (hS : S.IsSingularManifold) (B : C.IsBody r β) (h : (j : ℕ) ≤ i) (s₀ : S.Stratum i.succ)
    (p : ℕ) :
    ∃ (U : Set (S.Stratum i.succ)) (N : ℕ) (Ψ : S.Stratum i.succ → (Fin N → ℝ) → (Fin 1 → ℝ)),
      IsOpen U ∧ s₀ ∈ U ∧ IsSmoothFamily U Ψ ∧ ∀ v q w, v.1 ∈ U → v.2 = 0 →
        (S.label v.1, q) ∈ X.toStructuredShape.linkVectors i (linkIdx h) → C.IsWallVector h v q w →
        ∃ e u : Fin N → ℝ, q = (extendZero N e, extendZero N u) ∧
          (C.cut β r j w).1 p = Ψ v.1 e 0 ∧ (C.cut β r j w).2 p = fderiv ℝ (Ψ v.1) e u 0 := by
  classical
  have ha := C.pos
  obtain ⟨U, N, Ψ₀, hU, hs, -, H⟩ := C.exists_isSmoothFamily hS h (g := fun _ => 0) contMDiff_const
    (fun _ _ _ _ _ _ _ _ => rfl) s₀
  by_cases hp : p ∈ stratumCoords k j
  swap
  · refine ⟨U, N, fun _ _ => 0, hU, hs, .of_contDiff contDiff_const, fun v q w hv h0 hq hw => ?_⟩
    obtain ⟨e, u, he, -⟩ := H v q w hv h0 hq hw
    refine ⟨e, u, he, (B.cut_eq_zero hp w).1, ?_⟩
    rw [fderiv_fun_const]
    exact (B.cut_eq_zero hp w).2
  rcases hp with hp | hp
  · obtain ⟨i', hi', rfl⟩ : ∃ i' : Fin k, (j : ℕ) ≤ i' ∧ radialCoord k i' = p :=
      ⟨⟨k - 1 - p, by omega⟩, by simp only; omega, by simp only [radialCoord]; omega⟩
    rcases lt_trichotomy i' i with hi | rfl | hi
    · obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : (Fin N → ℝ) →L[ℝ] ℝ, ∀ e, ℓ e = extendZero N e (radialCoord i i') := by
        by_cases hN : radialCoord i i' < N
        · exact ⟨.proj ⟨_, hN⟩, fun e => by rw [extendZero, dif_pos hN]; rfl⟩
        · exact ⟨0, fun e => by rw [extendZero, dif_neg hN]; rfl⟩
      refine ⟨U, N, fun _ e _ => levelOff C.a (ℓ e), hU, hs,
        .of_contDiff (contDiff_pi.2 fun _ => contDiff_levelOff.comp ℓ.contDiff),
        fun v q w hv h0 hq hw => ?_⟩
      obtain ⟨e, u, rfl, -⟩ := H v q w hv h0 hq hw
      obtain ⟨h1, h2⟩ := hw.levelOff_height hS hq hi' hi
      refine ⟨e, u, rfl, ?_, ?_⟩
      · exact (B.cut_fst_radialCoord hi' w).trans (h1.trans (congrArg _ (hℓ e).symm))
      · rw [B.snd_cut_apply, funext fun y => B.profile_radial (y := y) hi']
        refine h2.trans ?_
        have h3 := (contDiff_levelOff (a := C.a)).differentiable (by simp) (ℓ e)
        have h4 : HasFDerivAt (fun (e : Fin N → ℝ) (_ : Fin 1) => levelOff C.a (ℓ e)) _ e :=
          hasFDerivAt_pi.2 fun _ => h3.hasDerivAt.comp_hasFDerivAt e ℓ.hasFDerivAt
        rw [h4.fderiv]
        exact congrArg₂ (fun s t => deriv (levelOff C.a) s * t) (hℓ e).symm (hℓ u).symm
    · refine ⟨U, N, fun _ _ => 0, hU, hs, .of_contDiff contDiff_const,
        fun v q w hv h0 hq hw => ?_⟩
      obtain ⟨e, u, he, -⟩ := H v q w hv h0 hq hw
      obtain ⟨h1, h2, -⟩ := hw.tangentMap_foot hq
      refine ⟨e, u, he, ?_, ?_⟩
      · rw [B.cut_fst_radialCoord h, h1, levelOff_of_le ha (by linarith), stretch,
          min_eq_right (by linarith)]
        exact sub_eq_zero.2 (by ring)
      · rw [fderiv_fun_const]
        exact (B.cut_snd_radialCoord h (by linarith)).trans h2
    · refine ⟨U, N, fun s _ => mapFirst (stretch C.a) (k - i.succ) (C.profile β i.succ s)
        (radialCoord k i') • 1, hU, hs, (IsSmoothFamily.of_contDiff contDiff_const).smul
          ((continuous_apply _).comp (B.continuous_fst_cut i.succ)).continuousOn,
        fun v q w hv h0 hq hw => ?_⟩
      obtain ⟨e, u, he, -⟩ := H v q w hv h0 hq hw
      obtain ⟨h1, -, h2⟩ := hw.tangentMap_foot hq
      obtain ⟨h3, h4⟩ := B.indicator_cut h ⟨v.1⟩ (w := w) (by linarith)
      rw [h2] at h3 h4
      have hp' : radialCoord k i' ∈ stratumCoords k ((i : ℕ) + 1) :=
        (ConeSpace.radialCoord_mem_stratumCoords_iff i' (i.succ : ℕ)).2 hi
      have h3 := congrFun h3 (radialCoord k i')
      have h4 := congrFun h4 (radialCoord k i')
      rw [indicator_of_mem hp'] at h3 h4
      refine ⟨e, u, he, h3.trans (mul_one _).symm, h4.trans ?_⟩
      rw [B.snd_cut_apply, h0, map_zero, fderiv_fun_const]
      rfl
  · obtain ⟨V, N', Ψ, hV, hsV, hΨ, H'⟩ := C.exists_isSmoothFamily hS h
      (g := fun y => C.profile β j y p) (B.contMDiff_profile p)
      (fun i' hi' hi y t hy h0 ht => B.profile_slide hi' hy h0 ht fun e => by
        have := radialCoord_lt (i := i')
        omega) s₀
    refine ⟨V, N', Ψ, hV, hsV, hΨ, fun v q w hv h0 hq hw => ?_⟩
    obtain ⟨e, u, he, h1, h2⟩ := H' v q w hv h0 hq hw
    refine ⟨e, u, he, (if_neg (by omega)).trans h1, ?_⟩
    rw [B.snd_cut_apply]
    exact h2

/-- Along the links the points and vectors of a wall are a smooth family. -/
theorem IsBody.exists_isSmoothFamily_cut [CompactSpace M] [T2Space M] (hS : S.IsSingularManifold)
    (B : C.IsBody r β) (h : (j : ℕ) ≤ i) (s₀ : S.Stratum i.succ) :
    ∃ (U : Set (S.Stratum i.succ)) (N : ℕ) (Ψ : S.Stratum i.succ → (Fin N → ℝ) → (Fin r → ℝ)),
      IsOpen U ∧ s₀ ∈ U ∧ IsSmoothFamily U Ψ ∧ ∀ v q w, v.1 ∈ U → v.2 = 0 →
        (S.label v.1, q) ∈ X.toStructuredShape.linkVectors i (linkIdx h) → C.IsWallVector h v q w →
        ∃ e u : Fin N → ℝ, q = (extendZero N e, extendZero N u) ∧
          C.cut β r j w = (extendZero r (Ψ v.1 e), extendZero r (fderiv ℝ (Ψ v.1) e u)) := by
  obtain ⟨U₀, N₀, Ψ₀, hU₀, hs₀, -, H₀⟩ := C.exists_isSmoothFamily hS h (g := fun _ => 0)
    contMDiff_const (fun _ _ _ _ _ _ _ _ => rfl) s₀
  choose U N Ψ hU hs hΨ H using fun p : Fin r => B.exists_isSmoothFamily_cut_apply hS h s₀ p
  let N' := N₀ + ∑ p, N p
  have hN : ∀ p, N p ≤ N' := fun p =>
    (Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)).trans
      (Nat.le_add_left _ _)
  let res : ∀ p, (Fin N' → ℝ) →L[ℝ] (Fin (N p) → ℝ) := fun p =>
    .pi fun t => .proj (Fin.castLE (hN p) t)
  refine ⟨U₀ ∩ ⋂ p, U p, N', fun s e p => Ψ p s (res p e) 0,
    hU₀.inter (isOpen_iInter_of_finite hU), ⟨hs₀, mem_iInter.2 hs⟩,
    .of_forall_apply fun p => ?_, fun v q w hv h0 hq hw => ?_⟩
  · have e : (fun s (e : Fin N' → ℝ) (_ : Fin 1) => Ψ p s (res p e) 0) =
        fun s e => Ψ p s (res p e) :=
      funext₂ fun s e => funext fun t => congrArg _ (Subsingleton.elim _ _)
    rw [e]
    exact ((hΨ p).mono fun s hs => mem_iInter.1 hs.2 p).comp (.of_contDiff (res p).contDiff)
  · have hres : ∀ p (e : Fin (N p) → ℝ), res p (fun t => extendZero (N p) e t) = e :=
      fun p e => funext fun t => dif_pos t.2
    have hext : ∀ e : Fin N₀ → ℝ, extendZero N' (fun t => extendZero N₀ e t) = extendZero N₀ e :=
        fun e => funext fun p => by
      have hN₀ : N₀ ≤ N' := Nat.le_add_right _ _
      simp only [extendZero]
      split_ifs <;> first | rfl | omega
    have hr : ∀ {f : ℕ → ℝ} {g : Fin r → ℝ}, (∀ p ≥ r, f p = 0) → (∀ p : Fin r, f p = g p) →
        f = extendZero r g := fun {f g} h1 h2 => funext fun p => by
      rcases lt_or_ge p r with hp | hp
      · rw [extendZero, dif_pos hp]
        exact h2 ⟨p, hp⟩
      · rw [extendZero, dif_neg hp.not_gt, h1 p hp]
    obtain ⟨e₀, u₀, he₀, -⟩ := H₀ v q w hv.1 h0 hq hw
    have hc : ∀ p : Fin r, (C.cut β r j w).1 p = Ψ p v.1 (res p fun t => q.1 t) 0 ∧
        (C.cut β r j w).2 p =
          fderiv ℝ (Ψ p v.1) (res p fun t => q.1 t) (res p fun t => q.2 t) 0 := fun p => by
      obtain ⟨e, u, rfl, h1⟩ := H p v q w (mem_iInter.1 hv.2 p) h0 hq hw
      rwa [hres, hres]
    refine ⟨fun t => q.1 t, fun t => q.2 t, ?_, Prod.ext (hr (fun p hp => ?_) fun p => (hc p).1)
      (hr (fun p hp => dif_neg hp.not_gt) fun p => (hc p).2.trans ?_)⟩
    · rw [he₀]
      exact Prod.ext (hext e₀).symm (hext u₀).symm
    · have := B.le
      exact (if_neg (by omega)).trans (B.profile_eq_zero_of_le hp)
    · have h1 : HasFDerivAt (fun (e : Fin N' → ℝ) (p : Fin r) => Ψ p v.1 (res p e) 0) _
          (fun t => q.1 t) := hasFDerivAt_pi.2 fun p => (hasFDerivAt_pi'.1
        ((((hΨ p).1 v.1 (mem_iInter.1 hv.2 p)).differentiable (by simp) _).hasFDerivAt.comp _
          (res p).hasFDerivAt)) 0
      rw [h1.fderiv]
      rfl

end ConeMaps.CollarSystem

end CobordismSingularities
