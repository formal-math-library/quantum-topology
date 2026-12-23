/-
Odd surfaces that are multiples of one another up to a torus are joined by moves.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.SliceIso
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.CommonManifold
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.CurvePush
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.Detecting
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.JoinedRegluing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.OddSurface
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.UnionLoop

/-!
# Multiples of an odd surface

A surface that has the class of an even number of copies of an odd surface and a torus is joined to
it, for some curve that is odd on it.  So closures of different genus of a sutured manifold are
joined.

## Main results

* `InstantonKnot.exists_diffeomorph_isOddSurface`: a fibre becomes odd after an isotopy.
* `InstantonKnot.IsOddSurface.exists_joined_of_sameClassOn`: another surface of one class.
* `InstantonKnot.IsOddSurface.exists_joined_multiple`: multiples of a surface.
* `InstantonKnot.exists_joined_closure`: closures of different genus.
-/

open scoped Manifold ContDiff
open Set Topology Filter Sutured
open InstantonFloer.Admissible
open FurtherProofs.PropertyP (IsCircleMap HasDegree)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Parity

variable {Y : Type*} [TopologicalSpace Y] {θ : Y → ℂ} {δ : PathTransport Y ℤˣ}

/-- The value of the double cover of a map to the circle on a loop is the parity of the degree. -/
theorem toFun_circleLoop_of_hasDegree
    (hδ : ∀ (x y : Y) (p : Path x y) (φ : ℝ → ℝ), Continuous φ →
      (∀ t : unitInterval, θ (p t) = Complex.exp (2 * Real.pi * φ t * .I)) →
        δ.toFun p = (-1) ^ (⌊φ 1⌋ - ⌊φ 0⌋)) {c : C(Circle, Y)} {m : ℤ}
    (h : HasDegree θ (fun t => c (Circle.exp (2 * Real.pi * t))) m) :
    δ.toFun (FundamentalGroup.circleLoop c) = (-1) ^ m := by
  obtain ⟨φ, hφ, h1, h2⟩ := h
  rw [hδ _ _ _ φ hφ fun t => h2 t, ← zero_add (1 : ℝ), h1, Int.floor_add_intCast,
    add_sub_cancel_left]

end Parity

variable {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]

/-- An even number of copies of a map to the circle does not change the values of the double cover
on loops. -/
theorem toFun_circleLoop_eq_of_even {η η' τ : Z → ℂ} (hη : IsCircleMap η) (hτ : IsCircleMap τ)
    {k : ℕ} (hk : Even k) (h : SameClassOn univ (fun z => η z ^ k * τ z) η')
    {δ δ' : PathTransport Z ℤˣ}
    (hδ : ∀ (x y : Z) (p : Path x y) (φ : ℝ → ℝ), Continuous φ →
      (∀ t : unitInterval, τ (p t) = Complex.exp (2 * Real.pi * φ t * .I)) →
        δ.toFun p = (-1) ^ (⌊φ 1⌋ - ⌊φ 0⌋))
    (hδ' : ∀ (x y : Z) (p : Path x y) (φ : ℝ → ℝ), Continuous φ →
      (∀ t : unitInterval, η' (p t) = Complex.exp (2 * Real.pi * φ t * .I)) →
        δ'.toFun p = (-1) ^ (⌊φ 1⌋ - ⌊φ 0⌋)) (c : C(Circle, Z)) :
    δ.toFun (FundamentalGroup.circleLoop c) = δ'.toFun (FundamentalGroup.circleLoop c) := by
  obtain ⟨r, rfl⟩ := hk
  have h1 := ((hη.pow r).mul (hη.pow r)).mul hτ
  obtain ⟨δ₁, -, hδ₁⟩ := exists_pathTransport_of_isCircleMap h1
  rw [← toFun_circleLoop_eq h1.contMDiff.continuous h1.norm_eq_one
    (h.congr (fun z _ => by simp only [pow_add]) fun _ _ => rfl) hδ₁ hδ' c]
  have hc : Continuous fun t : ℝ => c (Circle.exp (2 * Real.pi * t)) := by fun_prop
  have hp : Function.Periodic (fun t : ℝ => c (Circle.exp (2 * Real.pi * t))) 1 := fun t => by
    simp only [mul_add, mul_one, Circle.periodic_exp _]
  obtain ⟨a, ha⟩ := PropertyP.exists_hasDegree (f := fun z => η z ^ r)
    ((hη.pow r).contMDiff.continuous.comp hc) (fun _ => (hη.pow r).norm_eq_one _) hp
  obtain ⟨b, hb⟩ := PropertyP.exists_hasDegree (f := τ) (hτ.contMDiff.continuous.comp hc)
    (fun _ => hτ.norm_eq_one _) hp
  rw [toFun_circleLoop_of_hasDegree hδ hb, toFun_circleLoop_of_hasDegree hδ₁ ((ha.mul ha).mul hb),
    zpow_add, zpow_add, Int.units_mul_self, one_mul]

variable [IsManifold (𝓡 3) ∞ Z] [T2Space Z] [CompactSpace Z]

/-- **A fibre becomes odd after an isotopy**, if the double cover of the map to the circle has the
value `-1` on the curve. -/
theorem exists_diffeomorph_isOddSurface (o : Manifold.Orientation (𝓡 3) Z) {E θ : Z → ℂ} {g : ℕ}
    (hE : IsCircleMap E) (hreg : ∀ z, E z = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E z ≠ 0)
    (ht : Surface.IsOfType {z | E z = 1} g 0 0) {κ : Set Z} (hκ : IsTransverseCurve (𝓡 3) θ κ)
    {δ : PathTransport Z ℤˣ} (hδ : ∀ v, IsTransverseCurve (𝓡 3) E v →
      HasSign δ v ((-1) ^ (v ∩ {z | E z = 1}).ncard)) (h : HasSign δ κ (-1)) {K : Set Z}
    (hK : IsClosed K) (hKE : ∀ z ∈ K, E z ≠ 1) :
    ∃ F : Z ≃ₘ⟮𝓡 3, 𝓡 3⟯ Z, o.Preserves o F ∧ (F.toHomeomorph : C(Z, Z)).Homotopic (.id Z) ∧
      (∀ z ∈ K, F z = z) ∧ IsOddSurface (F '' κ) E g ∧ IsOddSurface κ (E ∘ F) g := by
  obtain ⟨F, hF, hFid, hFK, h1, h2⟩ := exists_diffeomorph_isTransverseCurve o hE hreg
    (isConnected_iff_connectedSpace.2 ht.connectedSpace) hκ hK hKE
  have hc : IsCompact κ := by
    obtain ⟨n, c, h1, h2, h3, h4⟩ := hκ
    exact (IsCircles.mk h1 h2 h3 fun k t => (h4 k t).1).isCompact
  have h3 : Odd (F '' κ ∩ {z | E z = 1}).ncard := by
    by_contra h4
    have h5 := (hδ _ h1).unique (HasSign.image_of_homotopic (g := (F.toHomeomorph : C(Z, Z)))
      hFid.symm hc (injOn_id _) F.injective.injOn (by simpa using h))
    rw [(Nat.not_odd_iff_even.1 h4).neg_one_pow] at h5
    exact absurd h5 (by decide)
  refine ⟨F, hF, hFid, hFK, ⟨⟨hE, hreg, ht, h1, h3⟩, ⟨hE.contMDiff.comp F.contMDiff,
    fun z => hE.norm_eq_one _⟩, fun z hz h4 => hreg _ hz ?_, ?_, h2, ?_⟩⟩
  · rw [mfderiv_comp z (hE.contMDiff.mdifferentiable (by simp) _) (F.mdifferentiable (by simp) z)]
      at h4
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨v, rfl⟩ := (F.mfderivToContinuousLinearEquiv (by simp) z).surjective v
    exact DFunLike.congr_fun h4 v
  · exact ht.of_homeomorph (F.toHomeomorph.sets rfl).symm
  · rw [← ncard_image_of_injective _ F.injective]
    exact (image_inter_preimage F κ {z | E z = 1}).symm ▸ h3

variable [ConnectedSpace Z]

/-- **Another surface of the same class and genus** is odd with some curve. -/
theorem IsOddSurface.exists_joined_of_sameClassOn (o : Manifold.Orientation (𝓡 3) Z) {E θ : Z → ℂ}
    {g : ℕ} {κ : Set Z} (h : IsOddSurface κ θ g) (hE : IsCircleMap E)
    (hreg : ∀ z, E z = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E z ≠ 0)
    (ht : Surface.IsOfType {z | E z = 1} g 0 0) (hs : SameClassOn univ E θ) :
    ∃ (κ' : Set Z) (h' : IsOddSurface κ' E g), (h.ungraded o).Joined (h'.ungraded o) := by
  obtain ⟨δ, hδ, hδ'⟩ := exists_pathTransport_of_isCircleMap hE
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := exists_pathTransport_of_isCircleMap h.toIsCircleMap
  have hκ := hδ₁ κ h.isTransverseCurve
  rw [h.odd_ncard.neg_one_pow] at hκ
  obtain ⟨F, hF, hFid, -, h', -⟩ := exists_diffeomorph_isOddSurface o hE hreg ht h.isTransverseCurve
    hδ (hκ.congr fun c => (toFun_circleLoop_eq hE.contMDiff.continuous hE.norm_eq_one hs hδ' hδ₁'
      c).symm) isClosed_empty fun _ h => h.elim
  refine ⟨F '' κ, h', .rel _ _ (.inl (Marked.isMultiple_of_boundsModTwo (A := h.ungraded o)
    (B := h'.ungraded o) F hF rfl (hs.symm.trans (SameClassOn.of_homotopic hFid
      hE.contMDiff.continuous hE.norm_eq_one).symm) (.refl _ _) ?_))⟩
  have h2 : BoundsModTwo (symmDiff (F '' κ) (F '' κ)) := by
    rw [symmDiff_self]
    exact boundsModTwo_empty
  exact h2

/-- **Multiples of an odd surface.**  Let a surface have the class of an even number of copies of an
odd one and a torus, which a loop of the odd surface crosses once.  With some curve it is odd and
joined to the odd one.  The curves agree on a given closed set off the
surfaces. -/
theorem IsOddSurface.exists_joined_multiple (o : Manifold.Orientation (𝓡 3) Z)
    {η η' τ : Z → ℂ} {g g' k : ℕ} {κ : Set Z} (hg : 0 < g) (h : IsOddSurface κ η g)
    (hη' : IsCircleMap η') (hreg' : ∀ z, η' z = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) η' z ≠ 0)
    (ht' : Surface.IsOfType {z | η' z = 1} g' 0 0) (hτ : IsCircleMap τ)
    (hreg : ∀ z, τ z = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) τ z ≠ 0)
    (ht : Surface.IsOfType {z | τ z = 1} 1 0 0) (hk : Even k) (hk0 : 0 < k)
    (hgk : (g' : ℤ) - 1 = k * (g - 1)) (hs : SameClassOn univ (fun z => η z ^ k * τ z) η')
    {c c' : C(Circle, Z)} (hc : ∀ z, η (c z) = 1) (hcc' : c.Homotopic c') {b : ℝ → ℝ}
    (hb : Continuous b) (hb1 : b 1 = b 0 + 1) (hbτ : ∀ t : unitInterval,
      τ (c' (Circle.exp (2 * Real.pi * t))) = Complex.exp (2 * Real.pi * b t * .I)) {K : Set Z}
    (hK : IsClosed K) (hKη : ∀ z ∈ K, η z ≠ 1 ∧ η' z ≠ 1) :
    ∃ (κ' : Set Z) (h' : IsOddSurface κ' η' g'), (∀ z ∈ K, z ∈ κ' ↔ z ∈ κ) ∧
      (h.ungraded o).Joined (h'.ungraded o) := by
  obtain ⟨δ, hδ, hδ'⟩ := exists_pathTransport_of_isCircleMap hτ
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := exists_pathTransport_of_isCircleMap hη'
  -- the torus becomes odd
  obtain ⟨κ₁, h₁, hκ₁, hδκ, hj⟩ : ∃ (κ₁ : Set Z) (h₁ : IsOddSurface κ₁ η g),
      (∀ z ∈ K, z ∈ κ₁ ↔ z ∈ κ) ∧ HasSign δ κ₁ (-1) ∧ (h.ungraded o).Joined (h₁.ungraded o) := by
    obtain ⟨ε, hε⟩ := exists_hasSign h.isTransverseCurve δ
    rcases Int.units_eq_one_or ε with rfl | rfl
    · obtain ⟨κ₁, h₁, h2, h3⟩ := h.exists_union_loop o c hc hK fun z hz => (hKη z hz).1
      refine ⟨κ₁, h₁, h2, ?_, h.joined hg h₁ (.refl _ _) fun ρ hρ ε hε => ?_⟩
      · obtain ⟨H⟩ := hcc'
        have h4 := h3 δ 1 hε
        rwa [δ.toFun_circleLoop_eq_of_homotopic H, hδ' _ _ _ b hb fun t => hbτ t, hb1,
          Int.floor_add_one, add_sub_cancel_left, zpow_one, one_mul] at h4
      · have h4 := h3 ρ ε hε
        rwa [hρ c hc, mul_one] at h4
    · exact ⟨κ, h, fun _ _ => .rfl, hε, .refl _⟩
  obtain ⟨F, -, hFid, -, -, hF⟩ := exists_diffeomorph_isOddSurface o hτ hreg ht h₁.isTransverseCurve
    hδ hδκ isClosed_empty fun _ h => h.elim
  obtain ⟨F', hFo', hFid', hFK', h', -⟩ := exists_diffeomorph_isOddSurface o hη' hreg' ht'
    h₁.isTransverseCurve hδ₁ (hδκ.congr (toFun_circleLoop_eq_of_even h.toIsCircleMap hτ hk hs hδ'
      hδ₁')) hK fun z hz => (hKη z hz).2
  refine ⟨F' '' κ₁, h', fun z hz => ?_, hj.trans _ _ _ (.rel _ _ (.inl ⟨F', k, τ ∘ F, hFo', ?_, hk0,
    ⟨hF.toIsCircleMap, .inr hF⟩, hgk, ?_, .refl _ _⟩))⟩
  · rw [← hκ₁ z hz]
    conv_lhs => rw [← hFK' z hz]
    exact F'.injective.mem_set_image
  · have h2 : BoundsModTwo (symmDiff (F' '' κ₁) (F' '' κ₁)) := by
      rw [symmDiff_self]
      exact boundsModTwo_empty
    exact h2
  · obtain ⟨f, hf, hf'⟩ := SameClassOn.of_homotopic hFid hτ.contMDiff.continuous hτ.norm_eq_one
    have h2 : SameClassOn univ (fun z => η z ^ k * (τ ∘ F) z) fun z => η z ^ k * τ z :=
      ⟨f, hf, fun z hz => (congrArg (η z ^ k * ·) (hf' z hz)).trans (mul_assoc _ _ _).symm⟩
    exact (h2.trans hs).trans
      (SameClassOn.of_homotopic hFid' hη'.contMDiff.continuous hη'.norm_eq_one).symm

section Closures

variable {M Y : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {oY : Manifold.Orientation (𝓡 3) Y}
  {oZ : Manifold.Orientation (𝓡 3) Z}

/-- **Closures of different genus are joined** for some curve and some surface isotopic to the given
one in the second closure.  The curves agree on a compact part of the interior of the sutured
manifold. -/
theorem exists_joined_closure [ConnectedSpace Y] (hγ : γ.IsBalanced)
    (i : Fin γ.numAnnuli) (C : γ.Closure oY) (hC : C.HasNonseparatingCurve) (hgC : 2 ≤ C.genus)
    {m : ℕ} (hm : Odd m) (D : γ.Closure oZ) (hD : (D.genusT : ℤ) = C.genusT + m * (C.genus - 1))
    {w : Set Y} (hw : MeetsOddly C.fibreSurface w) {K : Set M} (hK : IsCompact K)
    (hKM : K ⊆ (𝓡∂ 3).interior M) :
    ∃ (g : ℕ) (θ : Z → ℂ) (κ : Set Z) (hκ : IsOddSurface κ θ g) (G : Z ≃ₜ Z), (g : ℤ) = D.genus ∧
      SameClassOn univ D.dual θ ∧ (G : C(Z, Z)).Homotopic (.id Z) ∧
        (∀ z, D.dual z = 1 → θ (G z) = 1) ∧ (∀ x ∈ K, D.inclM x ∈ κ ↔ C.inclM x ∈ w) ∧
          (Marked.ofClosure C hw isCircleMap_neg_one).Joined (hκ.ungraded oZ) := by
  obtain ⟨X, _, _, _, oX, g, g', η, η', τ, Ψ, Ψ', c, b, _, _, _, hgC', hgD, h1, h2, hagree, hη, hη',
    hη'r, hτ, hT, hτr, hs, hc, hb, hb1, hbτ⟩ :=
    exists_areReglued_multiple hγ i C hC hm.pos D hD hK hKM
  obtain ⟨hw', he⟩ := exists_isOddSurface_closure C hw hgC' h1.symm.isOfType
  have hKC : ∀ y ∈ C.inclM '' K, C.dual y ≠ 1 := by
    rintro _ ⟨x, hx, rfl⟩
    exact dual_inclM_ne_one C (hKM hx)
  have hKX : IsClosed (Ψ '' (C.inclM '' K)) := ((hK.image C.inclM.continuous).image_of_continuousOn
    fun y hy => (h1.continuousAt (hKC y hy)).continuousWithinAt).isClosed
  have hKη' : ∀ z ∈ Ψ '' (C.inclM '' K), η' z ≠ 1 := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [← hagree x hx, ne_eq, h2.apply_eq_one_iff]
    exact dual_inclM_ne_one D (hKM hx)
  have hg : 1 ≤ g := by omega
  obtain ⟨η₁, κ₁, h₁, G, ⟨f, hf, hηη₁⟩, hG, hGη, hK₁, hj₁⟩ := h1.exists_joined hg hw'
    (hK.image C.inclM.continuous).isClosed hKC
  have hgg : (g' : ℤ) - 1 = (m + 1 : ℕ) * (g - 1) := by
    have h3 := C.genus_eq
    have h4 := D.genus_eq
    rw [← hgC'] at h3 hD
    push_cast
    linarith
  have hg' : 0 < g' := by
    have h3 : 0 ≤ ((m + 1 : ℕ) : ℤ) * (g - 1) := mul_nonneg (by positivity) (by omega)
    omega
  have hs₁ : SameClassOn univ (fun z => η z ^ (m + 1) * τ z) fun z => η₁ z ^ (m + 1) * τ z :=
    ⟨fun z => (m + 1 : ℕ) * f z, continuousOn_const.mul hf, fun z hz => by
      beta_reduce
      rw [hηη₁ z hz, mul_pow, ← Complex.exp_nat_mul, mul_right_comm, Complex.ofReal_mul,
        Complex.ofReal_natCast, mul_assoc _ (f z : ℂ)]⟩
  obtain ⟨κ₂, h₂, hK₂, hj₂⟩ := h₁.exists_joined_multiple oX hg hη' hη'r h2.isOfType hτ hτr
    hT hm.add_one m.succ_pos hgg (hs₁.symm.trans hs) (c := (G : C(X, X)).comp c)
    (fun z => hGη _ (hc z)) (hG.comp (.refl c)) hb hb1 hbτ hKX (by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨(hK₁ y hy).1, hKη' _ (mem_image_of_mem _ hy)⟩)
  obtain ⟨θ, κ, h₃, G', hθ, hG', hGθ, hK₃, hj₃⟩ := h2.symm.exists_joined hg' h₂ hKX hKη'
  refine ⟨g', θ, κ, h₃, G', hgD, hθ, hG', hGθ, fun x hx => ?_,
    he ▸ (hj₁.trans _ _ _ hj₂).trans _ _ _ hj₃⟩
  have h3 : Ψ (C.inclM x) ∈ Ψ '' (C.inclM '' K) := ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  rw [← (hK₁ _ ⟨x, hx, rfl⟩).2, ← hK₂ _ h3, ← (hK₃ _ h3).2, ← hagree x hx, Ψ'.symm_apply_apply]

end Closures

end FurtherProofs.InstantonKnot
