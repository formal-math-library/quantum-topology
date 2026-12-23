import Canon.Lemmas.FloerTheory.NegativeDefinite.Attain.Proofs.Triangular
import Canon.Lemmas.NegativeDefiniteFilling.HatBijective
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.NullDomains

/-!
# The selected triangles are bijective at multiplicity zero

In a pointed triple let every generator of a first pair have a triangle to a partner in the third
pair, of one Chern value, without multiplicity at the basepoint and at test points.  Where a
triangle of that value and the given one can only differ by a domain of pairing zero, and such
domains vanish when they are non-negative at the test points, the triangles of the value at
multiplicity zero from a generator to its partner are those that vanish where the given one does;
with odd numbers of these and no cycle of the others the map of the selected triangles is
bijective at multiplicity zero.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.hasTriangleChernPairing_of_sides`: one
  value for joined vertices.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.bijective_levelMap_selected`: bijectivity.
-/

open scoped Manifold Topology

open Set Filter Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerAnalysis.BasepointChange FloerAnalysis.GradedTower FloerAnalysis.FlavourLevels

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory _root_.FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {z : S} {P : S → ℤ}

variable {x x' θ v v' : SymmetricProductSpace S d}

/-- The multiplicities of a translate of a class, both without multiplicity at the basepoint. -/
theorem isTriangleMultiplicity_add_of_translated (hT : IsPointedTriple a b c z) {R : S → ℤ}
    {ψ ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v}
    (ht : IsTranslatedBy ψ ψ' R) (hR : IsTriplyPeriodicDomain a b c z R)
    (hψ : IsTriangleMultiplicity z ψ 0) (hψ' : IsTriangleMultiplicity z ψ' 0) {p : S}
    (hp : p ∈ offTriple a b c) {n : ℤ} (hn : IsTriangleMultiplicity p ψ n) :
    IsTriangleMultiplicity p ψ' (n + R p) := by
  have hz := mem_offTriple_of_isPointedTriple hT
  have huniq : ∀ {w : S} (χ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b))
      (torus (range ∘ c)) x θ v) {i j : ℤ}, w ∈ offTriple a b c →
      IsTriangleMultiplicity w χ i → IsTriangleMultiplicity w χ j → i = j :=
    fun χ i j hw h₁ h₂ => (existsUnique_isTriangleMultiplicity (notMem_of_mem_offTriple hw).1
      (notMem_of_mem_offTriple hw).2.1 (notMem_of_mem_offTriple hw).2.2 χ).unique h₁ h₂
  obtain ⟨_, _, _, -, hRz, -⟩ := id hR
  obtain ⟨k, hk⟩ := ht
  obtain ⟨m, hm, hm'⟩ := hk z hz
  obtain rfl := huniq _ hz hm hψ
  obtain rfl : k = 0 := by simpa [hRz] using huniq _ hz hm' hψ'
  obtain ⟨j, hj, hj'⟩ := hk p hp
  obtain rfl := huniq _ hp hj hn
  rwa [add_zero] at hj'

/-- A translate by a null domain has the same value. -/
theorem hasTriangleChernPairing_of_null (hT : IsPointedTriple a b c z) (hd : 2 ≤ d)
    (hP : IsTriplyPeriodicDomain a b c z P) {R : S → ℤ}
    {ψ ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v}
    (ht : IsTranslatedBy ψ ψ' R) (hR : IsTriplyPeriodicDomain a b c z R)
        (hnull : (∃ q q' : ℤ, HasIntersectionPairing a b c z P R q ∧ HasIntersectionPairing a b c z
        R P q' ∧ q + q' = 0))
    {l : ℤ} (hl : HasTriangleChernPairing z ψ P l) : HasTriangleChernPairing z ψ' P l := by
  have hQ := hT.hasQuadraticIndex hd (x := x) (y := θ) (v := v)
  obtain ⟨q, q', hq, hq', hsum⟩ := hnull
  obtain ⟨L, -, -, hL⟩ := hQ.exists_pairing ψ'
  have e := hQ.pairing_translate (AbsoluteGrading.hasFreeSides_of_isPointedTriple hT) ht hR hP hq
    hq' hl ((hL P hP _).2 rfl)
  exact (hL P hP l).2 (by linarith)

/-- Translates of one value differ by a null domain. -/
theorem null_of_hasTriangleChernPairing (hT : IsPointedTriple a b c z) (hd : 2 ≤ d)
    (hP : IsTriplyPeriodicDomain a b c z P) {R : S → ℤ}
    {ψ ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v}
    (ht : IsTranslatedBy ψ ψ' R) (hR : IsTriplyPeriodicDomain a b c z R) {l : ℤ}
    (hl : HasTriangleChernPairing z ψ P l) (hl' : HasTriangleChernPairing z ψ' P l) :
        (∃ q q' : ℤ, HasIntersectionPairing a b c z P R q ∧ HasIntersectionPairing a b c z R P q' ∧
        q + q' = 0) := by
  obtain ⟨q, hq⟩ := hP.exists_intersectionPairing hR
  obtain ⟨q', hq'⟩ := hR.exists_intersectionPairing hP
  have e := (hT.hasQuadraticIndex hd (x := x) (y := θ) (v := v)).pairing_translate
    (AbsoluteGrading.hasFreeSides_of_isPointedTriple hT) ht hR hP hq hq' hl hl'
  exact ⟨q, q', hq, hq', by linarith⟩

/-- **One value for joined vertices.**  Let domains without jump across one circle of the third
family at an angle be null.  Two triangles without multiplicity at the basepoint and beside that
angle, with joined first vertices and third vertices joined without a jump there, have one
value. -/
theorem hasTriangleChernPairing_of_sides (hT : IsPointedTriple a b c z) (hd : 2 ≤ d)
    (hP : IsTriplyPeriodicDomain a b c z P) {k₀ : Fin d} {s₀ : ℝ}
    (hw : c k₀ (Circle.exp s₀) ∉ circleSet a ∪ circleSet b)
    (hside : ∀ R, IsTriplyPeriodicDomain a b c z R →
      (∀ᶠ r : ℝ in 𝓝[>] 0, R (sidePoint (c k₀) s₀ r) = R (sidePoint (c k₀) s₀ (-r))) →
          (∃ q q' : ℤ, HasIntersectionPairing a b c z P R q ∧ HasIntersectionPairing a b c z R P q'
          ∧ q + q' = 0))
    (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x')
    (χ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) v' v)
    {ψ₀ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x' θ v'}
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v}
    (hoff : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ p ∈ ({sidePoint (c k₀) s₀ r, sidePoint (c k₀) s₀ (-r)} : Set S),
      p ∈ offTriple a b c ∧ IsTriangleMultiplicity p ψ₀ 0 ∧ IsTriangleMultiplicity p ψ 0)
    (hχ : ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ n,
      IsClassMultiplicity (range ∘ a) (range ∘ c) (sidePoint (c k₀) s₀ r) χ n ∧
      IsClassMultiplicity (range ∘ a) (range ∘ c) (sidePoint (c k₀) s₀ (-r)) χ n) {l : ℤ}
    (hl : HasTriangleChernPairing z ψ₀ P l) : HasTriangleChernPairing z ψ P l := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have ha := hT.2.1.isCurveFamily
  have hb := hT.2.2.1.isCurveFamily
  have hc := hT.2.2.2.1.isCurveFamily
  have hab := hT.2.2.2.2.1.crosses
  have hac := hT.2.2.2.2.2.1.crosses
  have hbc := hT.2.2.2.2.2.2.1.crosses
  have hz := mem_offTriple_of_isPointedTriple hT
  have h₁ := hasTriangleChernPairing_spliceThird ha hb hc hab hbc hac hz χ
    (hasTriangleChernPairing_spliceFirst ha hb hc hab hbc hac hz φ hl)
  obtain ⟨R, hR, ht⟩ := exists_isTranslatedBy_of_vertices ha hb hc z
    (spliceThird (spliceFirst φ ψ₀) χ) ψ
  refine hasTriangleChernPairing_of_null hT hd hP ht hR (hside R hR ?_) h₁
  obtain ⟨f, hf⟩ := exists_isDomain φ
  have hca : ∀ k, IsClosed ((range ∘ a) k) := fun k => (isCompact_range (ha.continuous k)).isClosed
  have hcb : ∀ k, IsClosed ((range ∘ b) k) := fun k => (isCompact_range (hb.continuous k)).isClosed
  have hU : IsOpen (offCurves (range ∘ a) (range ∘ b)) := by
    rw [offCurves_eq]
    exact (isClosed_iUnion_of_finite fun k => (hca k).union (hcb k)).isOpen_compl
  have hw' : c k₀ (Circle.exp s₀) ∈ offCurves (range ∘ a) (range ∘ b) := by
    rw [offCurves_eq, mem_compl_iff, mem_iUnion]
    rintro ⟨k, hk | hk⟩
    exacts [hw (Or.inl (mem_iUnion.2 ⟨k, hk⟩)), hw (Or.inr (mem_iUnion.2 ⟨k, hk⟩))]
  have hcomp := hU.connectedComponentIn.mem_nhds (mem_connectedComponentIn hw')
  obtain ⟨k, hk⟩ := ht
  filter_upwards [hoff, hχ,
    ((tendsto_sidePoint (c k₀) s₀).mono_left nhdsWithin_le_nhds).eventually hcomp,
    ((tendsto_sidePoint (c k₀) s₀).comp ((continuous_neg.tendsto' 0 0 neg_zero).mono_left
      nhdsWithin_le_nhds)).eventually hcomp] with r hr ⟨n, hn, hn'⟩ hr₁ hr₂
  have key : ∀ p ∈ ({sidePoint (c k₀) s₀ r, sidePoint (c k₀) s₀ (-r)} : Set S),
      p ∈ connectedComponentIn (offCurves (range ∘ a) (range ∘ b)) (c k₀ (Circle.exp s₀)) →
      IsClassMultiplicity (range ∘ a) (range ∘ c) p χ n →
      R p = -(f (c k₀ (Circle.exp s₀)) + n) - k := fun p hp hpc hpn => by
    obtain ⟨hpo, h0, h0'⟩ := hr p hp
    obtain ⟨hpa, hpb, hpc'⟩ := notMem_of_mem_offTriple hpo
    have hfp : IsClassMultiplicity (range ∘ a) (range ∘ b) p φ (f (c k₀ (Circle.exp s₀))) :=
      (hf p (connectedComponentIn_subset _ _ hpc) _).2
        (hf.eq_of_mem_connectedComponentIn hca hcb hw' hpc).symm
    have e := isTriangleMultiplicity_spliceThird hpa hpb hpc'
      (isTriangleMultiplicity_spliceFirst hpa hpb hpc' hfp h0) hpn
    obtain ⟨m, hm, hm'⟩ := hk p hpo
    have e₁ := (existsUnique_isTriangleMultiplicity hpa hpb hpc' _).unique hm e
    have e₂ := (existsUnique_isTriangleMultiplicity hpa hpb hpc' _).unique hm' h0'
    linarith
  rw [key _ (Or.inl rfl) hr₁ hn, key _ (Or.inr rfl) hr₂ hn']

variable [CompactSpace S]

/-- **Bijective at multiplicity zero.**  With triangles of one value to the partners, null
domains that vanish at separating test points and vanish altogether when non-negative at further
ones, potentials, and odd numbers of the triangles that vanish where the given ones do, the
selected triangles are bijective at multiplicity zero. -/
theorem bijective_levelMap_selected (hT : IsPointedTriple a b c z) (hd : 2 ≤ d)
    (hP : IsTriplyPeriodicDomain a b c z P) {l : ℤ}
    {Sel : ∀ x v : SymmetricProductSpace S d,
      TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v → Prop}
    (hSel : ∀ x v ψ, Sel x v ψ ↔ HasTriangleChernPairing z ψ P l)
    {K : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hpos : ∀ (x v : SymmetricProductSpace S d)
      (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v),
      ∀ u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ, ∀ p ∈ offTriple a b c, ∀ n,
        IsTriangleMultiplicity p ψ n → 0 ≤ n)
    {G G' : Type*} [Finite G] {gx : G → SymmetricProductSpace S d} (hgx : Injective gx)
    (hmem : ∀ g, gx g ∈ torus (range ∘ b)) {gv : G' → SymmetricProductSpace S d} (e : G ≃ G')
    (ψ₀ : ∀ g, TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
      (gx g) θ (gv (e g)))
    (hval : ∀ g, HasTriangleChernPairing z (ψ₀ g) P l)
    (hψz : ∀ g, IsTriangleMultiplicity z (ψ₀ g) 0)
    {Dsep : Set S} (hDsep : Dsep ⊆ offTriple a b c)
    (hψsep : ∀ g, ∀ p ∈ Dsep, IsTriangleMultiplicity p (ψ₀ g) 0)
    (hzero : ∀ R, IsTriplyPeriodicDomain a b c z R → (∃ q q' : ℤ, HasIntersectionPairing a b c z P R
        q ∧ HasIntersectionPairing a b c z R P q' ∧ q + q' = 0) → ∀ p ∈ Dsep, R p = 0)
    (W : Fin d → Set ℝ)
    (hW : ∀ k, ∀ w ∈ W k, a k (Circle.exp w) ∉ circleSet b ∪ circleSet c ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0, sidePoint (a k) w r ∈ Dsep ∧ sidePoint (a k) w (-r) ∈ Dsep)
    (hsep : ∀ k s s', a k (Circle.exp s) ∈ circleSet b → a k (Circle.exp s') ∈ circleSet b →
      (∀ w ∈ W k, crossCount w s s' = 0) → Circle.exp s = Circle.exp s')
    (f : S → G → ℤ)
    (hf : ∀ g g', ∃ φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) (gx g) (gx g'),
      ∀ p ∈ Dsep, ∀ n₁ m₁, IsClassMultiplicity (range ∘ a) (range ∘ b) p φ n₁ →
        IsClassMultiplicity (range ∘ a) (range ∘ b) z φ m₁ → n₁ - m₁ = f p g - f p g')
    {Dpos : Set S} (hDpos : Dpos ⊆ offTriple a b c)
    (hψpos : ∀ g, ∀ p ∈ Dpos, IsTriangleMultiplicity p (ψ₀ g) 0)
    (hrigid : ∀ R, IsTriplyPeriodicDomain a b c z R → (∃ q q' : ℤ, HasIntersectionPairing a b c z P
        R q ∧ HasIntersectionPairing a b c z R P q' ∧ q + q' = 0) → (∀ p ∈ Dpos, 0 ≤ R p) →
      ∀ p ∈ offTriple a b c, R p = 0)
    {Dodd : G → Set S} (hDodd : ∀ g, Dodd g ⊆ offTriple a b c)
    (hzD : ∀ g, z ∈ Dodd g) (hψodd : ∀ g, ∀ p ∈ Dodd g, IsTriangleMultiplicity p (ψ₀ g) 0)
    (hback : ∀ g R, IsTriplyPeriodicDomain a b c z R → (∀ p ∈ Dodd g, R p = 0) →
        (∃ q q' : ℤ, HasIntersectionPairing a b c z P R q ∧ HasIntersectionPairing a b c z R P q' ∧
        q + q' = 0))
    (hodd : ∀ g, Odd ({u | ∃ ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b))
        (torus (range ∘ c)) (gx g) θ (gv (e g)), (∀ p ∈ Dodd g, IsTriangleMultiplicity p ψ 0) ∧
      (∀ μ, IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ μ ↔ μ = 0) ∧
      u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ} :
        Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)).ncard)
    {φ₀ : G → G' → ℤ → ZMod 2}
    (hφ₀ : ∀ g g', φ₀ g g' 0 = selectedLevelCount (range ∘ a) (range ∘ b) (range ∘ c) z (θ := θ)
      Sel K (gx g) (gv g') 0)
    (hneg : ∀ g g' n, n < 0 → φ₀ g g' n = 0) :
    Bijective (levelMap φ₀ Flavour.hat.levels) := by
  have ha := hT.2.1.isCurveFamily
  have hb := hT.2.2.1.isCurveFamily
  have hc := hT.2.2.2.1.isCurveFamily
  have := hT.1.connectedSpace
  have hz := mem_offTriple_of_isPointedTriple hT
  obtain ⟨hza, hzb, hzc⟩ := notMem_of_mem_offTriple hz
  have := Finite.of_equiv G e
  refine bijective_levelMap_hat_of_acyclic hneg e (fun g => ?_) fun g => ?_
  · rw [hφ₀, selectedLevelCount, ZMod.natCast_eq_one_iff_odd]
    convert hodd g using 3
    ext u
    refine ⟨?_, ?_⟩
    · rintro ⟨ψ, hs, hμ, hn, hu⟩
      obtain ⟨R, hR, ht⟩ := exists_isTranslatedBy_of_vertices ha hb hc z (ψ₀ g) ψ
      have hψ0 : IsTriangleMultiplicity z ψ 0 := (hn 0).2 rfl
      have hR0 : ∀ p ∈ offTriple a b c, R p = 0 := hrigid R hR
        (null_of_hasTriangleChernPairing hT hd hP ht hR (hval g) ((hSel _ _ _).1 hs)) fun p hp => by
          simpa using hpos _ _ ψ u hu p (hDpos hp) _ (isTriangleMultiplicity_add_of_translated hT ht
            hR (hψz g) hψ0 (hDpos hp) (hψpos g p hp))
      refine ⟨ψ, fun p hp => ?_, hμ, hu⟩
      have h := isTriangleMultiplicity_add_of_translated hT ht hR (hψz g) hψ0 (hDodd g hp)
        (hψodd g p hp)
      rwa [hR0 p (hDodd g hp), add_zero] at h
    · rintro ⟨ψ, hD, hμ, hu⟩
      obtain ⟨R, hR, ht⟩ := exists_isTranslatedBy_of_vertices ha hb hc z (ψ₀ g) ψ
      have hnull : (∃ q q' : ℤ, HasIntersectionPairing a b c z P R q ∧ HasIntersectionPairing a b c
          z R P q' ∧ q + q' = 0) := hback g R hR fun p hp => by
        have h := isTriangleMultiplicity_add_of_translated hT ht hR (hψz g) (hD z (hzD g))
          (hDodd g hp) (hψodd g p hp)
        obtain ⟨hpa, hpb, hpc⟩ := notMem_of_mem_offTriple (hDodd g hp)
        linarith [(existsUnique_isTriangleMultiplicity hpa hpb hpc ψ).unique h (hD p hp)]
      refine ⟨ψ, (hSel _ _ _).2 (hasTriangleChernPairing_of_null hT hd hP ht hR hnull (hval g)),
        hμ, fun m => ⟨fun hm => ?_, fun hm => hm ▸ hD z (hzD g)⟩, hu⟩
      exact (existsUnique_isTriangleMultiplicity hza hzb hzc ψ).unique hm (hD z (hzD g))
  · refine not_transGen_of_spirals ha hb hc (fun p hp => by
      simpa [offTriple, not_or, and_assoc] using hDsep hp) W hW hsep e gx hgx hmem gv ψ₀ hψsep f
      (fun g g' h => ?_) g
    rw [hφ₀] at h
    obtain ⟨u, ψ, hs, -, hn, hu⟩ : ({u | ∃ ψ : TriangleClass (torus (range ∘ a))
        (torus (range ∘ b)) (torus (range ∘ c)) (gx g) θ (gv (e g')), Sel _ _ ψ ∧
        (∀ μ, IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ μ ↔ μ = 0) ∧
        (∀ m, IsTriangleMultiplicity z ψ m ↔ m = (0 : ℤ)) ∧
        u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ} :
          Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)).Nonempty := by
      by_contra he
      rw [not_nonempty_iff_eq_empty] at he
      exact h (by rw [selectedLevelCount, he, ncard_empty, Nat.cast_zero])
    obtain ⟨φ, hφ⟩ := hf g g'
    refine ⟨ψ, fun p hp => ?_⟩
    obtain ⟨hpa, hpb, -⟩ := notMem_of_mem_offTriple (hDsep hp)
    obtain ⟨n₁, hn₁⟩ := CLS.exists_hasClassMultiplicity hpa hpb φ
    obtain ⟨m₁, hm₁⟩ := CLS.exists_hasClassMultiplicity hza hzb φ
    have hab := hT.2.2.2.2.1.crosses
    have hm := isTriangleMultiplicity_of_pairing hT hDsep
      (hT.hasQuadraticIndex hd) hP
      (fun R hR q q' hq hq' hsum p hp => hzero R hR ⟨q, q', hq, hq', hsum⟩ p hp) φ
      (hasTriangleChernPairing_spliceFirst ha hb hc hab hT.2.2.2.2.2.2.1.crosses
        hT.2.2.2.2.2.1.crosses hz φ (hval g')) ((hSel _ _ _).1 hs) ((hn 0).2 rfl) (hψz g') hp
      (hψsep g' p hp) hn₁ hm₁
    rw [add_zero, hφ p hp n₁ m₁ hn₁ hm₁] at hm
    exact ⟨hpos _ _ ψ u hu p (hDsep hp) _ hm, hm⟩

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
