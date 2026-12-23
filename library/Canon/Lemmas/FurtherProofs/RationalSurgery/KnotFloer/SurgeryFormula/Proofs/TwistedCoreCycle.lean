/-
The discs of the translates and the cores at the basepoint beside the meridian.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedProductCycles

/-!
# The top corners at the basepoint beside the meridian

The pair of the translates and the cores of a twisted system is flat, so each of its classes has
one multiplicity at the two basepoints beside the meridian and at the far one.  The index then
bounds the multiplicity of a disc of index one by the lower crossings of its start, so at lens
paths these discs are finitely many, and those from a top have multiplicity zero and cancel in
pairs: a spiral corner is a cycle of the minus differential at the basepoint beside the meridian.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.second_core_basepoints`: one multiplicity.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.minus_cycle_second_core`: finiteness and the cycles.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Weighted HeegaardFloer
  HeegaardFloer.CurveFamily
open FloerAnalysis.Isotopy (topPoint wave)
open FurtherProofs.RationalSurgery.FloerAnalysis.Isotopy.LensTable
  (lowerCount maslovIndex_eq_lowerCount)
open FloerAnalysis.Degeneration (Gen Disc exponent exponent_apply)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.IsTwistedSystem

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {ι : S → Y} {F : WindingFrame S (t + 1)}
  {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}
  {e : ℕ} {cs : Fin e → Circle → S} {Qs K' C : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {qf : S → ZMod 4 → S} {z : Finset S} {p : S}
  {Rf : Set ℝ}
  (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)
  (Pf : IsFarPicture F cs Qs K' C circ lo hi ch qf z p Rf)
  (G : IsFarGap T φT ι F σ (K' ∪ C) Rf η) (hη : b + ε * q ≤ F.s₀ + η / 2)
  (hι : Topology.IsEmbedding ι)

include D Pf G hη hι

/-- **One multiplicity at the two basepoints** for every class of the translates and the cores. -/
theorem second_core_basepoints {y y' : SymmetricProductSpace S (t + 1)}
    (ψ : WhitneyClass (torus (range ∘ fractionalFamily F δ)) (torus (range ∘ F.core)) y y')
    {k l : ℤ}
    (hk : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ fractionalFamily F δ)
      (range ∘ F.core) F.wPoint ψ k)
    (hl : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ fractionalFamily F δ)
      (range ∘ F.core) F.zPoint ψ l) : l = k := by
  obtain ⟨g, hg⟩ := exists_isDomain ψ
  have hw := D.twistedPoints_mem_tunnelOutside Pf G (i := 2) (j := 3) (by decide) (by decide) 1
  have hz := D.twistedPoints_mem_tunnelOutside Pf G (i := 2) (j := 3) (by decide) (by decide) 2
  rw [(hg F.zPoint hz.1 l).1 hl, (hg F.wPoint hw.1 k).1 hk]
  exact D.second_core_flat hη hι hg hz hw

/-- **Finitely many discs and the cycles.**  At generic paths the discs of index one of the
translates and the cores are finitely many and every spiral corner is a cycle at the basepoint
beside the meridian. -/
theorem minus_cycle_second_core [Fact (1 ≤ (3 : ℝ≥0∞))]
    (Δ : MultiAnalyticData (D.quadruple p (D.base_notMem Pf G))) (I : MinusParity.SystemInputs) :
    (Δ.pairData 2 3 (by decide)).HoldsForGenericPath fun (J' : ℝ →
        ∀ x : SymmetricProductSpace S (t + 1),
        TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x) =>
      (∀ y y' : Gen (fractionalFamily F δ) F.core, Finite (MinusDifferential.IndexOneDiscs
        SymmetricProductSpace.mk (range ∘ fractionalFamily F δ) (range ∘ F.core) J' y.1 y'.1)) ∧
      ∀ (k : Fin q) (θ : Gen (fractionalFamily F δ) F.core),
        θ.1 = SymmetricProductSpace.mk (fun i =>
          fractionalFamily F δ i (spiralCorner F.μ a₀ δ₀ q (n + q * m) k i)) →
        minusDifferential (range ∘ fractionalFamily F δ) (range ∘ F.core)
          (fun _ : Fin 1 => F.wPoint) J' (Finsupp.single θ 1) = 0 := by
  classical
  have hmem := D.twistedPoints_mem_tunnelOutside Pf G (i := 2) (j := 3) (by decide) (by decide)
  obtain ⟨U, hU, hd, hP⟩ := D.holdsForGenericPath_isLensPair (D.base_notMem Pf G) Δ I
    (D.isAdmissible_quadruple Pf G _) (i := 2) (j := 3) (by decide) D.isWavePair_second_core hmem
    fun hg _ _ hu hu' => D.second_core_flat hη hι hg hu hu'
  refine ⟨U, hU, hd, fun J hJ => ?_⟩
  let J₀ : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x := J.1
  obtain ⟨Tb, hT, h⟩ := hP J hJ 1
  set L := fun x : SymmetricProductSpace S (t + 1) => lowerCount Tb Sum.inl x
  -- a disc of index one is flat and its multiplicity is fixed by the lower crossings
  have key : ∀ (x y : Gen (fractionalFamily F δ) F.core)
      (u : Disc (fractionalFamily F δ) F.core J₀ x y),
      ∃ g : S → ℤ, IsDomain (range ∘ fractionalFamily F δ) (range ∘ F.core) u.1.1 g ∧
        0 ≤ g (twistedPoints F p 0) ∧
        (1 : ℤ) = (L y.1 : ℤ) - L x.1 + 2 * g (twistedPoints F p 0) := by
    intro x y u
    obtain ⟨g, hg⟩ := exists_isDomain u.1.1
    exact ⟨g, hg, h.nonneg x y u g hg _ (h.off 0), maslovIndex_eq_lowerCount h.injective h.quarter
      h.quarter_other h.k_eq (h.choice x) (h.choice y) u.1.2 hg (h.flat x y _ g hg)⟩
  have hweight : ∀ N (x : Fin 3 →₀ ℕ), weight (baseValue N) x = baseValue N 0 ^ x 0 :=
    fun N x => by simp [weight, Fin.prod_univ_three, baseValue]
  have hoff : ∀ k, twistedPoints F p k ∈
      offCurves (range ∘ fractionalFamily F δ) (range ∘ F.core) := fun k => (hmem k).1
  have hfin : ∀ x y : Gen (fractionalFamily F δ) F.core,
      Finite (Disc (fractionalFamily F δ) F.core J₀ x y) := by
    intro x y
    obtain ⟨Tb', -, h'⟩ := hP J hJ (L x.1 + 2)
    refine Set.finite_univ_iff.1 ((h'.finite x y).subset
      fun (u : Disc (fractionalFamily F δ) F.core J₀ x y) _ hu => ?_)
    obtain ⟨g, hg, hnn, he⟩ := key x y u
    replace hu : weight (baseValue (L x.1 + 2))
      (exponent (fractionalFamily F δ) F.core (twistedPoints F p) u.1.1) = 0 := hu
    rw [hweight, exponent_apply hoff ((hg _ (hoff 0) _).2 rfl)] at hu
    rw [show baseValue (L x.1 + 2) 0 = AdjoinRoot.root _ from rfl, ← AdjoinRoot.mk_X, ← map_pow,
      AdjoinRoot.mk_eq_zero] at hu
    have := (pow_dvd_pow_iff Polynomial.X_ne_zero Polynomial.not_isUnit_X).1 hu
    omega
  refine ⟨hfin, fun k θ hθ => ?_⟩
  -- from a top the multiplicity is zero
  have htop : L θ.1 = 0 := by
    rw [hθ]
    exact hT.lowerCount_top D.isWavePair_second_core.family (fun r => mem_range_self _)
      fun r hr => by
        show fractionalFamily F δ r _ = _
        rw [spiralCorner, update_of_ne hr, (families_eq_wave (φ := φ) (γ := γ) hr π).2.1]
        exact tunnelBand_eq_top (by simp [wave, secondWave])
          (by simp [wave, secondWave])
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ fractionalFamily F δ) ∩
      torus.model SymmetricProductSpace.mk (range ∘ F.core)) :=
    finite_generators (D.isCurveFamily 2) F.isCurveFamily_core
      (D.crosses 2 3 (by decide))
  refine Finsupp.ext fun y => MvPolynomial.ext _ _ fun j => ?_
  rw [Finsupp.zero_apply, MvPolynomial.coeff_zero]
  refine (MinusDifferential.coeff_single_apply (q := SymmetricProductSpace.mk)
    (w := fun _ : Fin 1 => F.wPoint) (hfin θ y) j).trans ?_
  have hzero : ∀ u : Disc (fractionalFamily F δ) F.core J₀ θ y,
      exponent (fractionalFamily F δ) F.core (twistedPoints F p) u.1.1 0 = 0 ∧
        ∀ v, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ fractionalFamily F δ)
          (range ∘ F.core) F.wPoint u.1.1 v ↔ v = 0 := by
    intro u
    obtain ⟨g, hg, hnn, he⟩ := key θ y u
    have h0 : g (twistedPoints F p 0) = 0 := by omega
    refine ⟨by rw [exponent_apply hoff ((hg _ (hoff 0) _).2 rfl), h0]; rfl, fun v => ?_⟩
    rw [← h0, ← D.second_core_flat hη hι hg (hmem 1) (hmem 0)]
    exact hg F.wPoint (hmem 1).1 v
  rcases eq_or_ne j 0 with rfl | hj
  · have hsum := h.discSum_eq_zero (top := θ) htop y
    have := Fintype.ofFinite (Disc (fractionalFamily F δ) F.core J₀ θ y)
    change ∑ᶠ u : Disc (fractionalFamily F δ) F.core J₀ θ y,
      discWeight (baseValue 1) _ _ (twistedPoints F p) J₀ u = 0 at hsum
    rw [finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun u _ => show
        discWeight (baseValue 1) _ _ _ _ u = 1 by
          show weight _ _ = 1
          rw [hweight, (hzero u).1, pow_zero],
      Finset.sum_const, nsmul_one, Finset.card_univ, ← Nat.card_eq_fintype_card,
      ← map_natCast (algebraMap (ZMod 2) (TruncatedPolynomial 1))] at hsum
    have : Nontrivial (TruncatedPolynomial 1) :=
      AdjoinRoot.nontrivial _ (by simp)
    refine Eq.trans (congrArg Nat.cast (Nat.card_congr ?_))
      ((algebraMap (ZMod 2) (TruncatedPolynomial 1)).injective (hsum.trans (map_zero _).symm))
    exact
      { toFun := fun u => ⟨⟨u.1.1, u.1.2.1⟩, u.2⟩
        invFun := fun u => ⟨⟨u.1.1, u.1.2, fun _ hμ => isMaslovIndex_unique
          (D := (D.quadruple p (D.base_notMem Pf G)).pair 2 3 (by decide)) hμ u.1.2,
          fun _ v => ((hzero u).2 v).trans Iff.rfl⟩, u.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  · have : IsEmpty (MinusDifferential.Discs SymmetricProductSpace.mk
        (range ∘ fractionalFamily F δ) (range ∘ F.core) (fun _ : Fin 1 => F.wPoint) J₀ j θ.1 y.1) :=
      ⟨fun u => hj (Finsupp.ext fun i => by
        have := ((hzero ⟨⟨u.1.1, u.1.2.1⟩, u.2⟩).2 _).1 ((u.1.2.2.2 i _).2 rfl)
        exact_mod_cast this)⟩
    rw [Nat.card_of_isEmpty]
    rfl

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.IsTwistedSystem

end
