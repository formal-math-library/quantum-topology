/-
Generic families with products zero in the twisted surgery triangle.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Plus.Proofs.GenericEnds
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedProductZero

/-!
# Generic families give the product zero

If along families tending to the complex structure the triangles of every reference class are
eventually oddly many, then near the complex structure every generic set holds a family with the
products of the corners zero, at all bounds at once.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.exists_nhds_meetsGeneric_product`: the families.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Weighted HeegaardFloer
  HeegaardFloer.CurveFamily
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K₀ : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K₀} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {ι : S → Y} {F : WindingFrame S (t + 1)}
  {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}
  {e : ℕ} {cs : Fin e → Circle → S} {Qs K' C : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {qf : S → ZMod 4 → S} {z : Finset S} {p : S}
  {Rf : Set ℝ}

/-- **The products of the corners are zero for generic families**, from the eventual odd counts
at the reference classes. -/
theorem IsTwistedSystem.exists_nhds_meetsGeneric_product
    (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)
    (Pf : IsFarPicture F cs Qs K' C circ lo hi ch qf z p Rf)
    (G : IsFarGap T φT ι F σ (K' ∪ C) Rf η) (hη : b + ε * q ≤ F.s₀ + η / 2)
    (hι : Topology.IsEmbedding ι) (Δ : MultiAnalyticData (D.quadruple p (D.base_notMem Pf G)))
    (θ' : Fin q → Gen (fractionalFamily F δ) F.core)
    (hθ' : ∀ k, (θ' k).1 = SymmetricProductSpace.mk fun j =>
      fractionalFamily F δ j (spiralCorner F.μ a₀ δ₀ q (n + q * m) k j))
    (hcount : ∀ (k : Fin q) (w v : ℤ), v = w ∨ v = w - 1 →
      strandParam a₀ δ₀ q n (k : ℕ) 0 = Circle.exp ((a₀ + v * (2 * π)) / q) →
      strandParam a₀ δ₀ q (n + q * m) (k : ℕ) 0 = Circle.exp ((a₀ + v * (2 * π)) / q) →
      ∃ ψ₀ f₀, D.IsCornerReference p k w v ψ₀ f₀ ∧
        ∀ J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin (D.quadruple p (D.base_notMem Pf G)).d → ℂ)
            (SymmetricProductSpace (D.quadruple p (D.base_notMem Pf G)).Surface
            (D.quadruple p (D.base_notMem Pf G)).d),
          (∀ i j, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
            (J i j)) →
          (∀ j, Tendsto (fun i => J i j) atTop
            (𝓝 (complexStructurePath
              (SymmetricProductSpace (D.quadruple p (D.base_notMem Pf G)).Surface
            (D.quadruple p (D.base_notMem Pf G)).d)))) →
          ∀ L : ℕ → EndomorphismFamily 𝓘(ℝ, Fin (D.quadruple p (D.base_notMem Pf G)).d → ℂ)
            (SymmetricProductSpace (D.quadruple p (D.base_notMem Pf G)).Surface
            (D.quadruple p (D.base_notMem Pf G)).d),
            (∀ i, IsTriangleFamily (range ∘ (D.quadruple p (D.base_notMem Pf G)).curve 1)
              (range ∘ (D.quadruple p (D.base_notMem Pf G)).curve 2)
              (range ∘ (D.quadruple p (D.base_notMem Pf G)).curve 3)
              Δ.marked Δ.nearDiagonal Δ.metric (J i 0) (J i 1) (J i 2) 1 (L i)) →
            Tendsto L atTop (𝓝 fun _ => complexStructure
              (SymmetricProductSpace (D.quadruple p (D.base_notMem Pf G)).Surface
            (D.quadruple p (D.base_notMem Pf G)).d)) →
            ∀ᶠ i in atTop, Odd (Nat.card {s : Triangle (shiftedFamily F φ γ) (fractionalFamily F δ)
                F.core
                (show ℂ → ∀ x : SymmetricProductSpace S (t + 1),
                  TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x
                  from L i)
                (D.firstCorner (n * w)) (D.secondCorner k) (D.thirdCorner k) //
              ∀ u ∉ circleSet (shiftedFamily F φ γ) ∪ circleSet (fractionalFamily F δ) ∪
                circleSet F.core, f₀ u = 0 → IsTriangleMultiplicity u s.1.1 0})) :
    ∃ O ∈ 𝓝 (complexStructurePath
      (SymmetricProductSpace (D.quadruple p (D.base_notMem Pf G)).Surface
            (D.quadruple p (D.base_notMem Pf G)).d)),
      ∀ N : ℕ, 0 < N → N ≤ a → N + a + 1 ≤ m →
        Plus.MeetsGeneric Δ O 1 2 3 (by decide) (by decide) (by decide) fun _ _ _
          (L' : ℂ → ∀ x : SymmetricProductSpace S (t + 1),
          TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x) =>
          ∀ k v, ∑ i : Fin q, triangleSum (twistedValue N m) (shiftedFamily F φ γ)
            (fractionalFamily F δ) F.core (twistedPoints F p) L'
            (D.firstCorner ((i : ℕ) : ℤ)) (θ' k) v = 0 := by
  have : T2Space S := F.isOfType.t2Space
  have hwin := fun k : Fin q =>
    (D.first.strands.isAngleStrands D.first.frame D.first.injective).exists_window ((k : ℕ) : ℤ)
  choose V l hl using hwin
  have hk : ∀ k : Fin q, strandParam a₀ δ₀ q n (k : ℕ) 0 =
      Circle.exp ((a₀ + V k * (2 * π)) / q) := fun k => by
    have := D.first.exp_window_eq (n := V k) (l := l k) (hl k) a₀
    simp only [strandParam, mul_zero, sub_zero]
    exact this.symm
  have hk' : ∀ k : Fin q, strandParam a₀ δ₀ q (n + q * m) (k : ℕ) 0 =
      Circle.exp ((a₀ + V k * (2 * π)) / q) := fun k => by
    have := D.second.exp_window_eq (n := V k) (l := l k - m * V k) (j := ((k : ℕ) : ℤ))
      (by linear_combination hl k) a₀
    simp only [strandParam, mul_zero, sub_zero]
    exact this.symm
  choose ψ₀ f₀ h₀ o₀ using fun k => hcount k (V k) (V k) (Or.inl rfl) (hk k) (hk' k)
  choose ψ₁ f₁ h₁ o₁ using fun k =>
    hcount k (V k + 1) (V k) (Or.inr (by ring)) (hk k) (hk' k)
  obtain ⟨_, hJ₀⟩ := Δ.exists_isNearlySymmetric
  obtain ⟨O, hO, hgen⟩ := exists_nhds_forall_generic (hJ₀ 1 2).1 (hJ₀ 2 3).1
    (Q := fun L => ∀ k : Fin q,
      Odd (Nat.card {s : Triangle (shiftedFamily F φ γ) (fractionalFamily F δ)
          F.core (show ℂ → ∀ x : SymmetricProductSpace S (t + 1),
                  TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x
                  from L)
          (D.firstCorner (n * V k)) (D.secondCorner k) (D.thirdCorner k) //
        ∀ u ∉ circleSet (shiftedFamily F φ γ) ∪ circleSet (fractionalFamily F δ) ∪
          circleSet F.core, f₀ k u = 0 → IsTriangleMultiplicity u s.1.1 0}) ∧
      Odd (Nat.card {s : Triangle (shiftedFamily F φ γ) (fractionalFamily F δ)
          F.core (show ℂ → ∀ x : SymmetricProductSpace S (t + 1),
                  TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x
                  from L)
          (D.firstCorner (n * (V k + 1))) (D.secondCorner k) (D.thirdCorner k) //
        ∀ u ∉ circleSet (shiftedFamily F φ γ) ∪ circleSet (fractionalFamily F δ) ∪
          circleSet F.core, f₁ k u = 0 → IsTriangleMultiplicity u s.1.1 0}))
    fun J hJ hlim L hL hLlim => eventually_all.2 fun k =>
      (o₀ k J hJ hlim L hL hLlim).and (o₁ k J hJ hlim L hL hLlim)
  refine ⟨O, hO, fun N hN hNa hNm J₁ m₁ J₂ m₂ J₃ m₃ p₁ p₂ p₃ Pr hPr => ?_⟩
  obtain ⟨L, ⟨hPL, τ, hfam⟩, hodd⟩ := hgen J₁ m₁ J₂ m₂ J₃ m₃ p₁ p₂ p₃
    (fun L => Pr L ∧ ∃ τ, IsTriangleFamily (range ∘ (D.quadruple p (D.base_notMem Pf G)).curve 1)
      (range ∘ (D.quadruple p (D.base_notMem Pf G)).curve 2)
      (range ∘ (D.quadruple p (D.base_notMem Pf G)).curve 3)
      Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ τ L) fun τ hτ => by
    obtain ⟨hne, G', hG, hGd, hGP⟩ := hPr τ hτ
    exact ⟨hne, G', hG, hGd, fun J hJ => ⟨hGP J hJ, τ, J.2⟩⟩
  refine ⟨L, hPL, fun k v => ?_⟩
  rw [show θ' k = D.secondCorner k from Subtype.ext (hθ' k)]
  refine D.product_sum_eq_zero Pf G hη hι hN hNa hNm (fun x y v s u hu r hr => ?_)
    (fun k w v hv hk hk' => ?_) (fun k => ⟨V k, ⟨l k, by linear_combination hl k⟩,
      ⟨ψ₀ k, f₀ k, h₀ k, (hodd k).1⟩, ψ₁ k, f₁ k, h₁ k, (hodd k).2⟩) k v
  · obtain ⟨g, -, hnn, hg⟩ := HS.exists_nonneg_domain_of_mem_triangleModuli Δ hfam s.2.2
    obtain ⟨⟨e₁, e₂⟩, e₃⟩ : (u ∉ circleSet (shiftedFamily F φ γ) ∧
        u ∉ circleSet (fractionalFamily F δ)) ∧ u ∉ circleSet F.core := by
      simpa only [mem_union, not_or] using hu
    rw [(hg u e₁ e₂ e₃ r).1 hr]
    exact hnn u ⟨⟨trivial, fun h => h.elim e₁ e₂⟩, e₃⟩
  · obtain ⟨ψ, f, h, -⟩ := hcount k w v hv hk hk'
    exact ⟨ψ, f, h⟩

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
