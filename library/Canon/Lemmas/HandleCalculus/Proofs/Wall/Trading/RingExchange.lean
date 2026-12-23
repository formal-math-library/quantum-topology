/-
An exchange along a ring lowers the number of saddles of index one.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.LowPart.OneMinimum
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Trading.Related
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Trading.Ring
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Trading.RingSurgery
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.MiddleField
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.MorseExistence

/-!
# Exchanges along rings

A handle order on a closed four-manifold and a saddle of index one give a circle tube, the ring,
such that every manifold exchanged with it along a thinning of the tube has a Morse function with
fewer saddles of index one.

## Main results

* `HandleCalculus.Wall.exists_ringExchange`.
-/

open Set Filter Function Metric Topology Canon
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- The closed four-manifold charted over four-space. -/
private abbrev OE (X : ClosedFour) : Type := Manifold.OverEuclidean 4 X.carrier

/-- The profile of a tube, thinned. -/
private theorem thin_profile {r : ℝ} (hr : 0 < r) (C : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    C * (‖squash r x‖ ^ 2 / (1 + ‖squash r x‖ ^ 2)) =
      C * r ^ 2 * (‖x‖ ^ 2 / (1 + (1 + r ^ 2) * ‖x‖ ^ 2)) := by
  have h1 : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have h2 : 1 + (1 + r ^ 2) * ‖x‖ ^ 2 ≠ 0 := by positivity
  have h3 : 1 + ‖x‖ ^ 2 + r ^ 2 * ‖x‖ ^ 2 ≠ 0 := by positivity
  rw [norm_squash hr, mul_pow, div_pow, Real.sq_sqrt h1.le]
  field_simp
  ring

/-- A handle order and a saddle of index one give a circle tube along whose thinnings every
exchange leads to a manifold with a Morse function with fewer saddles of index one. -/
theorem exists_ringExchange {Z : ClosedFour}
    {f : Manifold.OverEuclidean 4 Z.carrier → ℝ}
    {X : Manifold.OverEuclidean 4 Z.carrier → EuclideanSpace ℝ (Fin 4)}
    {φ : ℝ → Manifold.OverEuclidean 4 Z.carrier → Manifold.OverEuclidean 4 Z.carrier} {a b : ℝ}
    {q : Manifold.OverEuclidean 4 Z.carrier} (h : IsHandleOrder f X φ a b)
    (hq : IsLinearZero X q 1) :
    ∃ T : CircleModel → Z.carrier, IsCircleTube Z T ∧
      ∀ r : ℝ, 0 < r → ∀ (M : ClosedFour) (S : SphereModel → M.carrier)
        (k : Z.carrier → M.carrier), IsExchange Z M (thinCircle r T) S k →
      ∃ g : Manifold.OverEuclidean 4 M.carrier → ℝ, IsMorseFunction (𝓡 4) g ∧
        InjOn g {p | IsCriticalPoint (𝓡 4) g p} ∧
        (∀ p, IsCriticalPoint (𝓡 4) g p → ∃ i, HasMorseIndex 4 g p i) ∧
        {p | IsCriticalPoint (𝓡 4) g p ∧ HasMorseIndex 4 g p 1}.ncard <
          {p | IsLinearZero X p 1}.ncard := by
  classical
  have : CompactSpace (OE Z) := inferInstanceAs (CompactSpace Z.carrier)
  have : T2Space (OE Z) := inferInstanceAs (T2Space Z.carrier)
  obtain ⟨p₀, F, T₁, b₀, C, hp₀, hF, hT₁, hT₁i, hT₁o, hC, hFT, hlow, hcrit, -⟩ :=
    exists_ringFunction h hq (Manifold.OverEuclidean.orientation 4 Z.orientation)
  set δ := Manifold.OverEuclidean.diffeomorph 4 Z.carrier ∞
  set T : CircleModel → Z.carrier := fun y => δ.symm (T₁ y)
  have hT : IsCircleTube Z T := by
    refine ⟨fun y => IsLocalDiffeomorphAt.comp (f := T₁) _ _ (hT₁ y)
      (δ.symm.isLocalDiffeomorph _), fun y y' he => hT₁i (δ.symm.injective he), fun y => ?_⟩
    exact Manifold.Orientation.PreservesAt.comp (f := T₁)
      (Manifold.ModelChange.preserves_equiv_symm _ _ _ _) (hT₁o y)
      (δ.symm.contMDiff.mdifferentiableAt (by simp))
      ((hT₁ y).mdifferentiableAt (by simp))
  refine ⟨T, hT, fun r hr M S k e => ?_⟩
  have : CompactSpace (OE M) := inferInstanceAs (CompactSpace M.carrier)
  have : T2Space (OE M) := inferInstanceAs (T2Space M.carrier)
  set ε := Manifold.OverEuclidean.diffeomorph 4 M.carrier ∞
  set Tr : CircleModel → OE Z := fun y => δ (thinCircle r T y)
  set S₁ : SphereModel → OE M := fun y => ε (S y)
  set k₁ : OE Z → OE M := fun z => ε (k (δ.symm z))
  have hTr : ∀ y, Tr y = T₁ (squash r y.1, y.2) := fun y => δ.apply_symm_apply _
  have hcore : ∀ z, z ∈ Tr '' {y | y.1 = 0} ↔ δ.symm z ∈ circleCore (thinCircle r T) :=
    fun z => ⟨fun ⟨y, hy, he⟩ => ⟨y, hy, by rw [← he]; exact (δ.symm_apply_apply _).symm⟩,
      fun ⟨y, hy, he⟩ => ⟨y, hy, by simp only [Tr, he, δ.apply_symm_apply]⟩⟩
  have hcore₁ : Tr '' {y | y.1 = 0} = T₁ '' {y | y.1 = 0} := by
    ext z
    constructor
    · rintro ⟨⟨x, θ⟩, rfl : x = 0, rfl⟩
      exact ⟨(0, θ), rfl, by rw [hTr]; simp [squash_zero]⟩
    · rintro ⟨⟨x, θ⟩, rfl : x = 0, rfl⟩
      exact ⟨(0, θ), rfl, by rw [hTr]; simp [squash_zero]⟩
  obtain ⟨g, n₀, n₂, hg, hi₀, hi₂, hv₀, hv₂, -, -, hpoles, hoff⟩ :=
    exists_surgeryFunction hF (T := Tr) (S := S₁) (h := k₁)
      (fun y => IsLocalDiffeomorphAt.comp (f := thinCircle r T) _ _
        (e.circleTube.isLocalDiffeomorph y) (δ.isLocalDiffeomorph _))
      (δ.injective.comp e.circleTube.injective)
      (fun y => IsLocalDiffeomorphAt.comp (f := S) _ _
        (e.sphereTube.isLocalDiffeomorph y) (ε.isLocalDiffeomorph _))
      (ε.injective.comp e.sphereTube.injective)
      (fun z hz => IsLocalDiffeomorphAt.comp (f := fun w => k (δ.symm w)) _ _
        (IsLocalDiffeomorphAt.comp (f := δ.symm) _ _ (δ.symm.isLocalDiffeomorph z)
          (e.isLocalDiffeomorphAt _ (mt (hcore z).2 hz))) (ε.isLocalDiffeomorph _))
      (fun x hx y hy he => δ.symm.injective (e.injOn (mt (hcore x).2 hx) (mt (hcore y).2 hy)
        (ε.injective he)))
      (by
        ext w
        constructor
        · rintro ⟨z, hz, rfl⟩ ⟨y, hy, he⟩
          exact e.apply_notMem (mt (hcore z).2 hz) ⟨y, hy, ε.injective he⟩
        · intro hw
          obtain ⟨z, hz, he⟩ := e.exists_apply_eq (y := ε.symm w) fun ⟨y, hy, he⟩ =>
            hw ⟨y, hy, by simp only [S₁, he, ε.apply_symm_apply]⟩
          refine ⟨δ z, fun H => hz (by simpa using (hcore _).1 H), ?_⟩
          simp only [k₁, δ.symm_apply_apply, he, ε.apply_symm_apply])
      (fun x hx θ => by simp only [k₁, Tr, S₁, δ.symm_apply_apply, e.map_tube x hx θ])
      (b := b₀) (C := C * r ^ 2) (A := 1 + r ^ 2) (mul_pos hC (pow_pos hr 2)) (by positivity)
      (fun y => by rw [hTr, hFT, thin_profile hr])
  -- the critical points off the sphere are those of the order
  have hof : ∀ n, IsCriticalPoint (𝓡 4) g n → n = n₀ ∨ n = n₂ ∨
      ∃ z, k₁ z = n ∧ z ≠ q ∧ IsCriticalPoint (𝓡 4) f z ∧ g n = f z ∧
        ∀ i, HasMorseIndex 4 f z i → HasMorseIndex 4 g n i := by
    intro n hn
    by_cases hs : n ∈ S₁ '' {y | y.2 = 0}
    · exact (hpoles n hs hn).imp id .inl
    obtain ⟨z, hz, he⟩ := e.exists_apply_eq (y := ε.symm n) fun ⟨y, hy, he⟩ =>
      hs ⟨y, hy, by simp only [S₁, he, ε.apply_symm_apply]⟩
    have hzc : δ z ∉ Tr '' {y | y.1 = 0} := fun H => hz (by simpa using (hcore _).1 H)
    have hkz : k₁ (δ z) = n := by
      simp only [k₁, δ.symm_apply_apply, he, ε.apply_symm_apply]
    have hzF := (hoff (δ z) hzc).1.1 (by rwa [hkz])
    obtain ⟨-, hzq, hev⟩ := hcrit (δ z) (hcore₁ ▸ hzc) hzF
    obtain ⟨hval, hind⟩ := (hoff (δ z) hzc).2 hzF
    rw [hkz] at hval hind
    refine .inr (.inr ⟨δ z, hkz, hzq, ?_, hval.trans hev.self_of_nhds, fun i hi =>
      hind i ((Cerf.hasMorseIndex_congr hev).2 hi)⟩)
    refine ⟨h.isMorse.1.mdifferentiableAt (by simp), ?_⟩
    rw [← hev.mfderiv_eq]
    exact hzF.2
  have hidx : ∀ n, IsCriticalPoint (𝓡 4) g n → ∃ i, HasMorseIndex 4 g n i := fun n hn => by
    rcases hof n hn with rfl | rfl | ⟨z, -, -, hz, -, hi⟩
    · exact ⟨0, hi₀⟩
    · exact ⟨2, hi₂⟩
    · obtain ⟨i, hzi⟩ := h.isCriticalPoint_iff.1 hz
      exact ⟨i, hi i ((h.isGradientLike.hasMorseIndex_iff hz).2 hzi)⟩
  have hfin : {p | IsLinearZero X p 1}.Finite := by
    exact Set.finite_coe_iff.1 h.finite_saddles
  refine ⟨g, ⟨hg, fun n hn => ?_⟩, fun x hx y hy he => ?_, hidx, ?_⟩
  · obtain ⟨i, -, ψ, hψ⟩ := hidx n hn
    exact hψ.isNondegenerateCriticalPoint ((hg n).of_le (WithTop.coe_le_coe.2 le_top))
  · rcases hof x hx with rfl | rfl | ⟨z, rfl, -, hz, hgz, -⟩ <;>
      rcases hof y hy with rfl | rfl | ⟨w, rfl, -, hw, hgw, -⟩ <;>
      first
        | rfl
        | linarith
        | linarith [hlow z]
        | linarith [hlow w]
        | exact congrArg k₁ (h.injOn_criticalPoints hz hw (hgz.symm.trans (he.trans hgw)))
  · refine lt_of_le_of_lt ?_ (Set.ncard_sdiff_singleton_lt_of_mem hq hfin)
    refine le_trans (Set.ncard_le_ncard ?_ ((hfin.sdiff).image k₁))
      (Set.ncard_image_le hfin.sdiff)
    rintro n ⟨hn, hn1⟩
    rcases hof n hn with rfl | rfl | ⟨z, rfl, hzq, hz, -, hi⟩
    · exact absurd (hn1.unique hi₀) one_ne_zero
    · exact absurd (hn1.unique hi₂) (by norm_num)
    · obtain ⟨i, hzi⟩ := h.isCriticalPoint_iff.1 hz
      obtain rfl := hn1.unique (hi i ((h.isGradientLike.hasMorseIndex_iff hz).2 hzi))
      exact ⟨z, ⟨hzi, hzq⟩, rfl⟩

end HandleCalculus.Wall

end
