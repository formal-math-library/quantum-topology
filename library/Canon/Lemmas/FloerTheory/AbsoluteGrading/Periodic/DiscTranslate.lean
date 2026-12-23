/-
Triples whose last two systems bound periodic discs with all jumps at the second corner.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.DegreeBoundary
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.Discs
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.DualClass
import Canon.Lemmas.FloerAnalysis.CLS.DomainDetermines.BoundaryConstant
import Canon.Lemmas.FloerAnalysis.HS.TriangleDifference
import Canon.Lemmas.FloerAnalysis.TRI.TriangleClassIndex

/-!
# Periodic discs with all jumps at the second corner

Let the second corner `θ` of a pointed triple carry, for every vector of jumps along the third
system, a periodic disc of index zero that vanishes at the basepoint, as the top of two waves in
common bands and the top of a model of a handleslide do.  Such discs move the boundary of a class
of triangles along the third system freely, without changing its index or its multiplicity at the
basepoint.  So, when the periodic discs at the first corner have index twice their multiplicity at
the basepoint, all classes of triangles with the same corners have the same shifted index, the
third corner has the same property and all Chern values vanish.  The discs also make each circle
of the third system a combination of the second in homology, so the two systems have no algebraic
intersection, and the square of the first Chern class and the signature are zero.

## Main results

* `FloerTheory.AbsoluteGrading.exists_jumps_of_isDomain`: the jumps of a periodic disc.
* `FloerTheory.AbsoluteGrading.shiftedIndex_eq_of_periodicDiscs`: one shifted index.
* `FloerTheory.AbsoluteGrading.eq_two_mul_of_periodicDiscs`: the third corner.
* `FloerTheory.AbsoluteGrading.algebraicIntersection_eq_zero_of_periodicDiscs`: the intersection
  numbers.
* `FloerTheory.AbsoluteGrading.hasTriangleChernPairing_zero_of_periodicDiscs`,
  `FloerTheory.AbsoluteGrading.hasTriangleChernSquare_zero_of_periodicDiscs`: the Chern class.
* `FloerTheory.AbsoluteGrading.isTripleSignature_zero_of_periodicDiscs`: the signature.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {z : S} {x θ y : SymmetricProductSpace S d}

omit [Nonempty S] in
/-- A family of attaching circles is a family of curves. -/
private theorem isCurveFamily_of_isAttachingFamily {g : Fin d → Circle → S} {z : S}
    (h : IsAttachingFamily g z) : IsCurveFamily g :=
  Diag.isCurveFamily_of_isSmoothEmbedding h.1 h.2.1

omit [RiemannSurface S] [Nonempty S] in
/-- Transverse families cross. -/
private theorem crosses_of_isTransversePair {g g' : Fin d → Circle → S}
    (h : IsTransversePair g g') : Crosses g g' :=
  fun i j s t e h0 => h i j s t e (by simp [crossingSign, h0])

/-- **The jumps of a periodic disc**: its domain has one jump along each circle. -/
theorem exists_jumps_of_isDomain (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    {φ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) θ θ} {f : S → ℤ}
    (hf : IsDomain (range ∘ b) (range ∘ c) φ f) :
    ∃ nb : Fin d → ℤ, ∀ k t, (∀ j, b k (Circle.exp t) ∉ range (c j)) →
      HasJump f (b k) t (nb k) := by
  obtain ⟨s, t, -, -, hs, ht, -, -, hj, -⟩ := exists_boundary_jumps hb hc hf
  have hinj : (fun k => Circle.exp (t k)) = fun k => Circle.exp (s k) :=
    (isClosedEmbedding_mk_curves hb).injective (ht.trans hs.symm)
  choose m hm using fun k => Circle.exp_eq_exp.1 (congrFun hinj k)
  refine ⟨m, fun k u hu => ?_⟩
  have h := hj k u hu
  rwa [hm k, DomainDetermines.crossCount_add_int_mul] at h

variable (hT : IsPointedTriple a b c z)
  (hdisc : ∀ n : Fin d → ℤ, ∃ (φT : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) θ θ)
    (fT : S → ℤ), IsDomain (range ∘ b) (range ∘ c) φT fT ∧
      IsMaslovIndex (range ∘ b) (range ∘ c) φT 0 ∧ fT z = 0 ∧
      ∀ k t, (∀ j, c k (Circle.exp t) ∉ range (b j)) → HasJump fT (c k) t (n k))

include hT

omit [Nonempty S] in
/-- The basepoint is off the circles of each of the systems. -/
theorem notMem_range_of_isPointedTriple :
    (∀ k, z ∉ (range ∘ a) k) ∧ (∀ k, z ∉ (range ∘ b) k) ∧ ∀ k, z ∉ (range ∘ c) k :=
  ⟨fun k h => hT.2.1.2.2.2 (mem_iUnion.2 ⟨k, h⟩), fun k h => hT.2.2.1.2.2.2 (mem_iUnion.2 ⟨k, h⟩),
    fun k h => hT.2.2.2.1.2.2.2 (mem_iUnion.2 ⟨k, h⟩)⟩

include hdisc

/-- **One shifted index**: with periodic discs of index twice their multiplicity at the first
corner, two classes of triangles with the same corners have equal shifted index. -/
theorem shiftedIndex_eq_of_periodicDiscs (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hθ : θ ∈ torus (range ∘ b) ∩ torus (range ∘ c))
    (hy : y ∈ torus (range ∘ a) ∩ torus (range ∘ c))
    (h0 : ∀ (γ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x) (μ n : ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ b) γ μ →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ b) z γ n → μ = 2 * n)
    {ψ ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ y}
    {F F' : ℤ} (hF : HasShiftedIndex z ψ F) (hF' : HasShiftedIndex z ψ' F') : F = F' := by
  obtain ⟨-, ha₀, hb₀, hc₀, hab, hac, hbc, -⟩ := id hT
  have hA := isCurveFamily_of_isAttachingFamily ha₀
  have hB := isCurveFamily_of_isAttachingFamily hb₀
  have hC := isCurveFamily_of_isAttachingFamily hc₀
  have hab := crosses_of_isTransversePair hab
  have hac := crosses_of_isTransversePair hac
  have hbc := crosses_of_isTransversePair hbc
  obtain ⟨μ, n, hμ, hn, rfl⟩ := hF
  obtain ⟨μ', n', hμ', hn', rfl⟩ := hF'
  obtain ⟨f, hf⟩ := HS.exists_isTriangleMultiplicities ψ
  obtain ⟨f', hf'⟩ := HS.exists_isTriangleMultiplicities ψ'
  -- the jumps of the two functions along the last system
  have hcb : Crosses c b := Isotopy.crosses_swap hbc
  have hca : Crosses c a := Isotopy.crosses_swap hac
  choose t hta htb using fun k => HS.exists_angle_notMem_two hA hC hB hca hcb k
  choose j hj using fun k => HS.exists_hasJump_third hA hB hC hf (hta k) (htb k)
  choose j' hj' using fun k => HS.exists_hasJump_third hA hB hC hf' (hta k) (htb k)
  -- a disc of index zero that makes up the difference
  obtain ⟨φT, fT, hfT, hμT, hzT, hjT⟩ := hdisc fun k => j' k - j k
  have hm : HS.IsTriangleMultiplicities a b c (spliceSecond φT ψ) (fT + f) :=
    fun p h₁ h₂ h₃ => isTriangleMultiplicity_spliceSecond h₁ h₂ h₃
      ((hfT p (fun h => h.elim (fun h => by obtain ⟨k, hk⟩ := mem_iUnion.1 h; exact h₂ k hk)
        fun h => by obtain ⟨k, hk⟩ := mem_iUnion.1 h; exact h₃ k hk) _).2 rfl) (hf p h₁ h₂ h₃)
  obtain ⟨γ, hγ, hγm⟩ := HS.exists_class_difference_third hA hB hC hab hbc
    hac hx.1 hx.2 hx.1 hx.2 hθ.1 hθ.2 hy.1 hy.2
    (Polygon.isTriangleIndex_spliceSecond hA hB hC hab hbc hac hμT hμ) hμ'
    hm hf' fun k => ⟨t k, j' k, hta k, htb k, hj' k, by
      simpa using (hjT k (t k) (htb k)).add (hj k)⟩
  -- its multiplicity at the basepoint
  obtain ⟨hza, hzb, hzc⟩ := notMem_range_of_isPointedTriple hT
  have hu := existsUnique_isTriangleMultiplicity (a := range ∘ a) (b := range ∘ b)
    (c := range ∘ c) (x := x) (y := θ) (v := y) hza hzb hzc
  have e : f z = n := (hu ψ).unique (hf z hza hzb hzc) hn
  have e' : f' z = n' := (hu ψ').unique (hf' z hza hzb hzc) hn'
  have := h0 γ _ _ hγ (hγm z hza hzb hzc)
  rw [Pi.add_apply, hzT, e, e'] at this
  linarith

/-- **The third corner**: the periodic discs there have index twice their multiplicity. -/
theorem eq_two_mul_of_periodicDiscs (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hθ : θ ∈ torus (range ∘ b) ∩ torus (range ∘ c))
    (hy : y ∈ torus (range ∘ a) ∩ torus (range ∘ c))
    (h0 : ∀ (γ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x) (μ n : ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ b) γ μ →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ b) z γ n → μ = 2 * n)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ y)
    {γ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) y y} {μ n : ℤ}
    (hμ : IsMaslovIndex (range ∘ a) (range ∘ c) γ μ)
    (hn : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ c) z γ n) :
    μ = 2 * n := by
  obtain ⟨-, ha₀, hb₀, hc₀, hab, hac, hbc, -⟩ := id hT
  have hA := isCurveFamily_of_isAttachingFamily ha₀
  have hB := isCurveFamily_of_isAttachingFamily hb₀
  have hC := isCurveFamily_of_isAttachingFamily hc₀
  have hab := crosses_of_isTransversePair hab
  have hac := crosses_of_isTransversePair hac
  have hbc := crosses_of_isTransversePair hbc
  obtain ⟨hza, hzb, hzc⟩ := notMem_range_of_isPointedTriple hT
  obtain ⟨ν, hν, -⟩ := Polygon.existsUnique_isTriangleIndex hA hB hC hab hbc hac ψ
  obtain ⟨m, hm⟩ := exists_isTriangleMultiplicity hza hzb hzc ψ
  have := shiftedIndex_eq_of_periodicDiscs hT hdisc hx hθ hy h0
    (ψ := ψ) (ψ' := spliceThird ψ γ) ⟨ν, m, hν, hm, rfl⟩
    ⟨_, _, Polygon.isTriangleIndex_spliceThird hA hB hC hab hbc hac hν hμ,
      isTriangleMultiplicity_spliceThird hza hzb hzc hm hn, rfl⟩
  linarith

/-- **No intersection numbers**: the disc with one jump makes a circle of the third system a
combination of the second in homology, and the circles of that system do not meet. -/
theorem algebraicIntersection_eq_zero_of_periodicDiscs (i k : Fin d) :
    algebraicIntersection (b i) (c k) = 0 := by
  classical
  obtain ⟨-, ha₀, hb₀, hc₀, -, -, hbc, -⟩ := id hT
  have hB := isCurveFamily_of_isAttachingFamily hb₀
  have hC := isCurveFamily_of_isAttachingFamily hc₀
  have := hT.1.compactSpace
  obtain ⟨u, hu, hself⟩ := exists_isDualClass (hb₀.1 i)
  obtain ⟨φT, fT, hfT, -, hz, hjc⟩ := hdisc fun l => if l = k then 1 else 0
  obtain ⟨nb, hjb⟩ := exists_jumps_of_isDomain hB hC hfT
  have hP : HasPeriodicBoundary a b c z fT 0 nb (fun l => if l = k then 1 else 0) :=
    hasPeriodicBoundary_of_isDomain hB hC hfT hz hjb hjc
  have h := LinearMap.congr_fun (sum_smul_degree_eq_zero hT hP) u
  have hb0 : ∀ j, Bruschlinsky.degree ⟨b j, (hb₀.1 j).isEmbedding.continuous⟩ u = 0 := fun j => by
    rcases eq_or_ne j i with rfl | hne
    · exact hself
    · have hdis := hB.disjoint hne.symm
      refine (hu _ (hb₀.1 j) fun s t e => ?_).trans ?_
      · exact (disjoint_left.1 hdis (mem_range_self s) ⟨t, e.symm⟩).elim
      · rw [algebraicIntersection, show {p : Circle × Circle | b i p.1 = b j p.2} = ∅ from
          eq_empty_of_forall_notMem fun p e =>
            disjoint_left.1 hdis (mem_range_self p.1) ⟨p.2, Eq.symm e⟩, finsum_mem_empty]
  rw [← hu _ (hc₀.1 k) fun s t e => hbc i k s t e]
  simpa [circleSum, hb0, smul_eq_mul] using h

omit hdisc in
/-- Without circles all Chern values vanish. -/
theorem hasTriangleChernPairing_zero_of_isEmpty [IsEmpty (Fin d)]
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ y)
    {P : S → ℤ} (hP : IsTriplyPeriodicDomain a b c z P) : HasTriangleChernPairing z ψ P 0 := by
  obtain ⟨ja, jb, jc, hP⟩ := hP
  rw [Subsingleton.elim ja 0, Subsingleton.elim jb 0, Subsingleton.elim jc 0] at hP
  obtain ⟨hza, hzb, hzc⟩ := notMem_range_of_isPointedTriple hT
  obtain ⟨μ, hμ, -⟩ := Polygon.existsUnique_isTriangleIndex
    (isCurveFamily_of_isAttachingFamily hT.2.1) (isCurveFamily_of_isAttachingFamily hT.2.2.1)
    (isCurveFamily_of_isAttachingFamily hT.2.2.2.1) (crosses_of_isTransversePair hT.2.2.2.2.1)
    (crosses_of_isTransversePair hT.2.2.2.2.2.2.1) (crosses_of_isTransversePair hT.2.2.2.2.2.1) ψ
  obtain ⟨n, hn⟩ := exists_isTriangleMultiplicity hza hzb hzc ψ
  have hzero : ∀ Q : S → ℤ, (∀ p ∈ offTriple a b c, Q p = 0) → IsTranslatedBy ψ ψ Q :=
    fun Q hQ => ⟨0, fun p hp => by
      obtain ⟨m, hm⟩ := exists_isTriangleMultiplicity (a := range ∘ a) (b := range ∘ b)
        (c := range ∘ c) (fun k => isEmptyElim k) (fun k => isEmptyElim k) (fun k => isEmptyElim k)
        (p := p) ψ
      exact ⟨m, hm, by rwa [hQ p hp, add_zero, add_zero]⟩⟩
  exact ⟨ψ, ψ, _, _, hzero P (hT.eq_zero_of_boundary_zero hP),
    hzero (-P) (fun p hp => by simp [hT.eq_zero_of_boundary_zero hP p hp]),
    ⟨μ, n, hμ, hn, rfl⟩, ⟨μ, n, hμ, hn, rfl⟩, by ring⟩

/-- **No Chern values.** -/
theorem hasTriangleChernPairing_zero_of_periodicDiscs
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (h0 : ∀ (γ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x) (μ n : ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ b) γ μ →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ b) z γ n → μ = 2 * n)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ y)
    {P : S → ℤ} (hP : IsTriplyPeriodicDomain a b c z P) : HasTriangleChernPairing z ψ P 0 := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · have : IsEmpty (Fin d) := by subst hd; exact Fin.isEmpty'
    exact hasTriangleChernPairing_zero_of_isEmpty hT ψ hP
  obtain ⟨ja, jb, jc, hP⟩ := hP
  refine hasTriangleChernPairing_zero_of_discs hT hd hx h0 ψ hP fun m _ => ?_
  obtain ⟨φT, fT, hfT, hμT, hz, hjc⟩ := hdisc m
  obtain ⟨nb, hjb⟩ := exists_jumps_of_isDomain (isCurveFamily_of_isAttachingFamily hT.2.2.1)
    (isCurveFamily_of_isAttachingFamily hT.2.2.2.1) hfT
  exact ⟨φT, fT, nb, hfT, hμT, hz, hjb, hjc⟩

/-- **The square of the first Chern class** is zero. -/
theorem hasTriangleChernSquare_zero_of_periodicDiscs
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (h0 : ∀ (γ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x) (μ n : ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ b) γ μ →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ b) z γ n → μ = 2 * n)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ y) :
    HasTriangleChernSquare z ψ 0 := by
  have hzero : HasPeriodicBoundary a b c z 0 0 0 0 :=
    ⟨fun _ _ _ _ => rfl, rfl, fun _ _ _ => Eventually.of_forall fun _ => sub_self _,
      fun _ _ _ => Eventually.of_forall fun _ => sub_self _,
      fun _ _ _ => Eventually.of_forall fun _ => sub_self _⟩
  refine ⟨0, 1, 0, one_pos, ⟨_, _, _, _, _, _, hzero, hzero, by simp⟩, fun P hP =>
    ⟨0, hasTriangleChernPairing_zero_of_periodicDiscs hT hdisc hx h0 ψ hP, ?_⟩, by simp⟩
  obtain ⟨ja, jb, jc, hP⟩ := hP
  exact ⟨_, _, _, _, _, _, hzero, hP, by simp⟩

/-- **The signature** is zero. -/
theorem isTripleSignature_zero_of_periodicDiscs : IsTripleSignature a b c z 0 :=
  isTripleSignature_zero_of_pairing hT fun _ _ _ _ _ _ _ _ _ _ => by
    simp [algebraicIntersection_eq_zero_of_periodicDiscs hT hdisc]

end FloerTheory.AbsoluteGrading

end
