/-
Triangle blocks of scaled products.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.ScaledFamily
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.Swap

/-!
# Triangle blocks from scaled products

On one surface let `U` and `W` be disjoint open sets, the places of thin triangles and of a piece,
and let a family over the triangle on the tuples of the piece be the complex structure at tuples
with a point outside a compact core in `W`.  If its scaled products switch only in a closed set of
left tuples, and are not scaled at the times where the thin triangles pass through it, then
renumbered they make a triple of tori that is a product on the block into a block of triangles,
as soon as every point outside both open sets misses a family and its neighbours off the curves
lie in the regions of the test points.

## Main results

* `FloerTheory.BorderedUniqueness.isTriangleBlock_blockMap`: the block.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric SymmetricProductSpace HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d m : ℕ} {U W : Set S}

/-- A family that is `i` at the tuples with a point outside a compact set is standard near every
point outside it. -/
theorem isFamilyStandardNear_of_notMem {n : ℕ} {K : Set S} (hK : IsCompact K)
    {KR : ℂ → ∀ x : SymmetricProductSpace S n,
      TangentSpace 𝓘(ℝ, Fin n → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℂ) x}
    (hKRK : ∀ z ∈ puncturedTriangle, ∀ y : SymmetricProductSpace S n,
      (∃ p ∈ points y, p ∉ K) → ∀ v : Fin n → ℂ, KR z y v = Complex.I • v) {p : S} (hp : p ∉ K) :
    Stab.IsFamilyStandardNear KR p :=
  ⟨{y | ∀ q ∈ points y, q ∈ K}ᶜ, (isCompact_setOf_forall_mem_points hK).isClosed.isOpen_compl,
    fun _ hy h => hp (h p hy), fun z hz y hy v => hKRK z (ball_subset_puncturedTriangle hz) y
      (by simpa using hy) v⟩

/-- **A block of triangles from scaled products.** -/
theorem isTriangleBlock_blockMap (hU : IsOpen U) (hW : IsOpen W) (hd : Disjoint U W)
    {a b c : Fin d → Circle → S} {k' : ℕ} {wR : Fin k' → S}
    {A B Γ : Fin (d + m) → Circle → S} {k : ℕ} {w : Fin k → S}
    {α β γ : Fin m → Circle → S} {xL yL vL : Fin m → S}
    {Ψ : Fin m → C(closedBall (0 : ℂ) 1, S)}
    (hfamR : CurveFamily.IsCurveFamily a ∧ CurveFamily.IsCurveFamily b ∧
      CurveFamily.IsCurveFamily c ∧ CurveFamily.Crosses a b ∧ CurveFamily.Crosses b c ∧
        CurveFamily.Crosses a c)
    (hfam : CurveFamily.IsCurveFamily A ∧ CurveFamily.IsCurveFamily B ∧
      CurveFamily.IsCurveFamily Γ ∧ CurveFamily.Crosses A B ∧ CurveFamily.Crosses B Γ ∧
        CurveFamily.Crosses A Γ)
    (hthin : IsThinTriangles U (range w) α β γ xL yL vL Ψ)
    (hlower : ∃ Z, IsTorusBlock (OpenPartialHomeomorph.ofSet W hW) U (range ∘ a) (range ∘ α)
      (range ∘ A) Z)
    (hmiddle : ∃ Z, IsTorusBlock (OpenPartialHomeomorph.ofSet W hW) U (range ∘ b) (range ∘ β)
      (range ∘ B) Z)
    (hupper : ∃ Z, IsTorusBlock (OpenPartialHomeomorph.ofSet W hW) U (range ∘ c) (range ∘ γ)
      (range ∘ Γ) Z)
    (hwR : ∀ i, wR i ∉ W ∧ ∀ j, wR i ∉ range (a j) ∧ wR i ∉ range (b j) ∧ wR i ∉ range (c j))
    (hmissR : ∀ p ∉ W, (∀ j, p ∉ range (a j)) ∨ (∀ j, p ∉ range (b j)) ∨ ∀ j, p ∉ range (c j))
    (hregR : ∀ p ∉ W, ∀ᶠ q in 𝓝 p, q ∈ (⋃ j, range (a j) ∪ range (b j) ∪ range (c j))ᶜ →
      ∃ i, q ∈ connectedComponentIn (⋃ j, range (a j) ∪ range (b j) ∪ range (c j))ᶜ (wR i))
    (hw : ∀ i, w i ∉ W ∧ ∀ j, w i ∉ range (A j) ∧ w i ∉ range (B j) ∧ w i ∉ range (Γ j))
    (hmiss : ∀ p ∉ W ∪ U,
      (∀ j, p ∉ range (A j)) ∨ (∀ j, p ∉ range (B j)) ∨ ∀ j, p ∉ range (Γ j))
    (hreg : ∀ p ∉ W ∪ U, ∀ᶠ q in 𝓝 p, q ∈ (⋃ j, range (A j) ∪ range (B j) ∪ range (Γ j))ᶜ →
      ∃ i, q ∈ connectedComponentIn (⋃ j, range (A j) ∪ range (B j) ∪ range (Γ j))ᶜ (w i))
    {CL K : Set S} (hC : IsCompact CL) (hCU : CL ⊆ U) (hK : IsCompact K) (hKW : K ⊆ W)
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    (hg : ∀ (p : S) (v w : ℂ), g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)
    {V : Set (SymmetricProductSpace S d)} (hVo : IsOpen V)
    (hV : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Function.Injective p} ⊆ V)
    {KR : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hKR : ∀ z ∈ puncturedTriangle,
      IsNearlySymmetricPathFor SymmetricProductSpace.mk V g fun _ => KR z)
    (hKRK : ∀ z ∈ puncturedTriangle, ∀ y : SymmetricProductSpace S d,
      (∃ p ∈ points y, p ∉ K) → ∀ v : Fin d → ℂ, KR z y v = Complex.I • v)
    {χ : SymmetricProductSpace S m → ℝ} (hχ : ContMDiff 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, ℝ) ∞ χ)
    (hχI : ∀ x, χ x ∈ Icc (0 : ℝ) 1) {V₁ : Set (SymmetricProductSpace S m)} (hV₁o : IsOpen V₁)
    (hV₁ : SymmetricProductSpace.mk '' {p : Fin m → S | ¬ Function.Injective p} ⊆ V₁)
    (hχ0 : ∀ x ∈ V₁, χ x = 0) (hV₁C : ∀ x, (∃ p ∈ points x, p ∉ CL) → x ∈ V₁)
    (hV₁w : ∀ i, ∀ x, w i ∈ points x → x ∈ V₁)
    {N : Set (SymmetricProductSpace S m)} (hN : IsClosed N) (hχ1 : ∀ x ∉ N, χ x = 1) {T : Set ℂ}
    (hT : IsOpen T) (hKRT : ∀ z ∈ T ∩ puncturedTriangle, ∀ y (v : Fin d → ℂ),
      KR z y v = Complex.I • v)
    (hthinN : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∉ T → thinPart Ψ z ∉ N) :
    IsTriangleBlock (OpenPartialHomeomorph.ofSet W hW) U a b c wR A B Γ w α β γ xL yL vL Ψ KR
      fun z => castStructure (Nat.add_comm m d) (blockMap hU hW hd χ (KR z)) := by
  have hχC : ∀ x, (∃ p ∈ points x, p ∉ CL) → χ x = 0 := fun x hx => hχ0 x (hV₁C x hx)
  have hstd : ∀ {p : S}, p ∉ K → (∀ x : SymmetricProductSpace S m, p ∈ points x → x ∈ V₁) →
      Stab.IsFamilyStandardNear
        (fun z => castStructure (Nat.add_comm m d) (blockMap hU hW hd χ (KR z))) p :=
    fun hp hp₁ => isFamilyStandardNear_castStructure _ (isFamilyStandardNear_blockMap hU hW hd hC
      hCU hK hKW hg hV hKR hKRK hχ hχI hχC hV₁ hχ0 hV₁o hVo hp hp₁)
  exact
    { contMDiffOn := contMDiffOn_id
      contMDiffOn_symm := contMDiffOn_id
      isOpen := hU
      disjointU := by simpa using hd.symm
      familiesR := hfamR
      families := hfam
      thin := hthin
      exists_lower := hlower
      exists_middle := hmiddle
      exists_upper := hupper
      confining :=
        { isOpen := by simpa using hW.union hU
          standard := fun p hp => by
            simp only [OpenPartialHomeomorph.ofSet_target, mem_union, not_or] at hp
            exact hstd (fun h => hp.1 (hKW h))
              fun x hx => hV₁C x ⟨p, hx, fun h => hp.2 (hCU h)⟩
          standard_w := fun i => hstd (fun h => (hw i).1 (hKW h)) (hV₁w i)
          w_off := fun i => (hw i).2
          misses := fun p hp => hmiss p (by simpa using hp)
          region := fun p hp => hreg p (by simpa using hp) }
      confiningR :=
        { isOpen := by simpa using hW
          standard := fun p hp => isFamilyStandardNear_of_notMem hK hKRK
            fun h => hp (by simpa using hKW h)
          standard_w := fun i => isFamilyStandardNear_of_notMem hK hKRK
            fun h => (hwR i).1 (hKW h)
          w_off := fun i => (hwR i).2
          misses := fun p hp => hmissR p (by simpa using hp)
          region := fun p hp => hregR p (by simpa using hp) }
      w_source := fun i hi => absurd (by simpa using hi) (hwR i).1
      w_target := fun j hj => absurd (by simpa using hj) (hw j).1
      triangular := fun z _ q hq => exists_isProductOn_blockMap hU hW hd hq
      product := by
        refine ⟨univ ×ˢ Nᶜ ∪ T ×ˢ univ,
          (isOpen_univ.prod hN.isOpen_compl).union (hT.prod isOpen_univ), fun z => ?_,
          fun z hz => isProductOn_blockMap hU hW hd (fun q hq => hq.2) fun q hq x => ?_⟩
        · by_cases hzT : (z : ℂ) ∈ T
          exacts [Or.inr ⟨hzT, trivial⟩, Or.inl ⟨trivial, hthinN z hzT⟩]
        · rcases hq.1 with ⟨-, hqN⟩ | ⟨hzT, -⟩
          · rw [hχ1 q hqN]
            exact Scaling.scaleToI_one (J := Scaling.modelMap (KR z x))
              (ContinuousLinearMap.ext fun v => (hKR z hz).1.1 0 (left_mem_Icc.2 zero_le_one) x v)
              (Stab.isUnit_scaling hV hg (hKR z hz) (left_mem_Icc.2 zero_le_one)
                (right_mem_Icc.2 zero_le_one) x).1
          · rw [show Scaling.modelMap (KR z x) = Scaling.mulI (Fin d → ℂ) from
              ContinuousLinearMap.ext (hKRT z ⟨hzT, hz⟩ x), Scaling.scaleToI_mulI] }

end FloerTheory.BorderedUniqueness

end
