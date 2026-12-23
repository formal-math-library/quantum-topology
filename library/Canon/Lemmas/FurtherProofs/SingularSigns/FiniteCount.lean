/-
The chain map of a cobordism of links is a finite sum over the isolated solutions.
-/
import Canon.Lemmas.InstantonFloer.DifferentialSum
import Canon.Lemmas.FurtherProofs.SingularSigns.ChainMap

/-!
# The chain map of a cobordism is a finite sum

The chain map of a cobordism between links with an arc is the sum of the isomorphisms of the
isolated solutions.  If the perturbations are tame and the surface has no closed component, there
are finitely many of them up to gauge, so that no default value enters.  Each has one sign, by
`SingularInstanton.CobordismData.existsUnique_isCobordismSign_of_isTame`.

## Main results

* `SingularInstanton.CobordismData.finite_solutionOrbits`: **compactness**.
* `SingularInstanton.CobordismData.exists_cobordismChainMap_eq_sum`: **the chain map** is a finite
  sum.
-/

open scoped Quaternion Topology
open Metric (sphere)

noncomputable section

namespace SingularInstanton

section Count

variable {P Q X : Type} {R₁ : AddSubgroup (P →₀ ℤ)} {R₀ : AddSubgroup (Q →₀ ℤ)}
  {N : P → Q → X → ℤ → Prop}

/-- A signed count of finitely many points with their images is the sum of the images. -/
theorem exists_signedSum_eq_sum {c : (P →₀ ℤ) ⧸ R₁}
    (hN : {y : X × ((Q →₀ ℤ) ⧸ R₀) | ∃ (ε : ℤˣ) (p : P) (q : Q) (σ : ℤ), N p q y.1 σ ∧
      c = (ε : ℤ) • (QuotientAddGroup.mk (Finsupp.single p 1) : (P →₀ ℤ) ⧸ R₁) ∧
      y.2 = ((ε : ℤ) * σ) • (QuotientAddGroup.mk (Finsupp.single q 1) : (Q →₀ ℤ) ⧸ R₀)}.Finite) :
    ∃ s : Finset (X × ((Q →₀ ℤ) ⧸ R₀)), signedSum N c = ∑ y ∈ s, y.2 ∧
      ∀ x z, (x, z) ∈ s ↔ ∃ (ε : ℤˣ) (p : P) (q : Q) (σ : ℤ), N p q x σ ∧
        c = (ε : ℤ) • (QuotientAddGroup.mk (Finsupp.single p 1) : (P →₀ ℤ) ⧸ R₁) ∧
        z = ((ε : ℤ) * σ) • (QuotientAddGroup.mk (Finsupp.single q 1) : (Q →₀ ℤ) ⧸ R₀) := by
  obtain ⟨s, hs⟩ : ∃ s : Finset (X × ((Q →₀ ℤ) ⧸ R₀)), ∀ x z, (x, z) ∈ s ↔
      ∃ (ε : ℤˣ) (p : P) (q : Q) (σ : ℤ), N p q x σ ∧
        c = (ε : ℤ) • (QuotientAddGroup.mk (Finsupp.single p 1) : (P →₀ ℤ) ⧸ R₁) ∧
        z = ((ε : ℤ) * σ) • (QuotientAddGroup.mk (Finsupp.single q 1) : (Q →₀ ℤ) ⧸ R₀) :=
    ⟨hN.toFinset, fun x z => hN.mem_toFinset⟩
  refine ⟨s, ?_, hs⟩
  classical
  have h (z : (Q →₀ ℤ) ⧸ R₀) : signedCount N c z = (s.filter fun y => y.2 = z).card := by
    have h1 : {x | ∃ (ε : ℤˣ) (p : P) (q : Q) (σ : ℤ), N p q x σ ∧
        c = (ε : ℤ) • (QuotientAddGroup.mk (Finsupp.single p 1) : (P →₀ ℤ) ⧸ R₁) ∧
        z = ((ε : ℤ) * σ) • (QuotientAddGroup.mk (Finsupp.single q 1) : (Q →₀ ℤ) ⧸ R₀)} =
        Prod.fst '' (↑(s.filter fun y => y.2 = z) : Set (X × ((Q →₀ ℤ) ⧸ R₀))) := by
      ext x
      simp [← hs]
    refine (congrArg Set.ncard h1).trans ((Set.InjOn.ncard_image ?_).trans
      (Set.ncard_coe_finset _))
    rintro ⟨x, z⟩ hx ⟨x', z'⟩ hx' (rfl : x = x')
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hx'
    rw [hx.2, hx'.2]
  rw [signedSum, finsum_eq_sum_of_support_subset (s := s.image Prod.snd)]
  · refine (Finset.sum_congr rfl fun z _ => ?_).trans (Finset.sum_comp id Prod.snd).symm
    rw [h, id]
  · intro z hz
    by_contra hz'
    rw [Function.mem_support, h, Finset.card_eq_zero.2, zero_nsmul] at hz
    · exact hz rfl
    · exact Finset.filter_eq_empty_iff.2 fun y hy e => hz' (Finset.mem_image.2 ⟨y, hy, e⟩)

end Count

/-- The chains of the critical points are finitely many. -/
theorem finite_generatorChains {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {A₀ : Form} (a : AuxData Γ A₀) (J : TangentField Γ.link) :
    {z : FloerChain a J | ∃ (s : ℤˣ) (q : Generator _ _ _ _ _ _),
      z = (s : ℤ) • QuotientAddGroup.mk (Finsupp.single q 1)}.Finite := by
  classical
  rcases (criticalSet Γ.complement a.tame.metric A₀ a.tame.perturbation).eq_empty_or_nonempty with
    h0 | h0
  · refine Set.finite_empty.subset ?_
    rintro z ⟨s, q, -⟩
    exact h0.subset q.mem_criticalSet
  obtain ⟨C, _, cls, σ₀, σ, ε, k, h, hn⟩ :=
    (FurtherNotions.InstantonSigns.isTame_tame a).exists_isCountedBy h0 J
  obtain ⟨e, he⟩ := h.exists_equiv
  refine (Set.finite_range fun y : C × ℤˣ => e.symm (Finsupp.single y.1 (y.2 : ℤ))).subset ?_
  rintro z ⟨s, q, rfl⟩
  obtain ⟨u, hu⟩ := h.isUnit_sign q
  refine ⟨(cls q.1.1, s * u), e.injective ?_⟩
  rw [AddEquiv.apply_symm_apply, map_zsmul, he, Finsupp.smul_single, smul_eq_mul, ← hu,
    Units.val_mul]

variable {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ : Form} {a₁ : AuxData Γ₁ M₁}
  {a₀ : AuxData Γ₀ M₀} {J₁ : TangentField Γ₁.link} {J₀ : TangentField Γ₀.link}
  {S : Set (ℝ × ℍ[ℝ])}

namespace CobordismData

variable (c : CobordismData S a₁ a₀) (hs₁ : IsTame Γ₁.complement a₁.metric M₁ c.secondary₁)
  (hs₀ : IsTame Γ₀.complement a₀.metric M₀ c.secondary₀)
  (ha₁ : IsTame Γ₁.complement a₁.metric M₁ a₁.perturbation)
  (ha₀ : IsTame Γ₀.complement a₀.metric M₀ a₀.perturbation)
  (j : AlmostComplexStructure S J₁ J₀) (hT : IsClosedPart S ∅)
  (hreg : ∀ c' ∈ c.bundles ∅, c'.IsTransverse)
include hs₁ hs₀ ha₁ ha₀ j hT hreg

/-- **Compactness**: up to gauge there are finitely many isolated solutions over a cobordism between
links, if the perturbations are tame and the surface has no closed component. -/
theorem finite_solutionOrbits : {O | ∃ β₁ β₀, IsSolutionOrbit c β₁ β₀ O}.Finite := by
  by_cases h : {O | ∃ β₁ β₀, IsSolutionOrbit c β₁ β₀ O}.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.1 h]
    exact Set.finite_empty
  obtain ⟨O, β₁, β₀, A, hβ₁, hβ₀, -⟩ := h
  obtain ⟨C₁, C₀, _, _, cls₁, cls₀, _, _, _, _, _, _, _, -, -, -, hn, -⟩ :=
    c.exists_hasSolutionSigns_of_isTame hs₁ hs₀ ha₁ ha₀ j hT hreg ⟨_, hβ₁⟩ ⟨_, hβ₀⟩
  refine (Set.finite_iUnion fun s => Set.finite_iUnion fun t => hn.finite s t).subset ?_
  rintro O ⟨β₁, β₀, h⟩
  exact Set.mem_iUnion₂.2 ⟨_, _, β₁, β₀, h, rfl, rfl⟩

/-- **The chain map of a cobordism is a finite sum** `∑ ε[A]` over the points `[A]` of the moduli
spaces `M₀(W, S, P; β₁, β₀)`: the chain of the critical point `p` goes to the sum of the chains `z`
to which the points carry it.  Here `[A]` carries `± p'` to `± σ q` if `A` has the sign `σ` for the
orientations of `p'` and `q`. -/
theorem exists_cobordismChainMap_eq_sum (τ₁ : baseFramings a₁ J₁) (τ₀ : baseFramings a₀ J₀)
    (p : Generator Γ₁.complement a₁.tame.metric M₁ a₁.tame.perturbation
      (unitField a₁.tame.metric J₁.toFun) a₁.tame.basepoint) :
    ∃ s : Finset (Set PairPath × FloerChain a₀ J₀),
      cobordismChainMap c j hT hreg τ₁ τ₀ (QuotientAddGroup.mk (Finsupp.single p 1)) =
        ∑ y ∈ s, y.2 ∧
      ∀ O z, (O, z) ∈ s ↔ ∃ (δ : ℤˣ) (p' : Generator _ _ _ _ _ _) (q : Generator _ _ _ _ _ _)
        (σ : ℤ), (p'.1.2.1 = τ₁ ∧ q.1.2.1 = τ₀ ∧ O ∈ c.moduliSpace p'.1.1 q.1.1 0 ∧ ∃ A o₁ o₀,
          O = cobordismGaugeOrbit c.complement A ∧ p'.1.2 ∈ o₁.1 ×ˢ o₁.2 ∧ q.1.2 ∈ o₀.1 ×ˢ o₀.2 ∧
            IsCobordismSign c j (c.complexOrientation j c.baseConnection τ₁ τ₀) p'.1.1 q.1.1 o₁ o₀ A
              σ) ∧
        (QuotientAddGroup.mk (Finsupp.single p 1) : FloerChain a₁ J₁) =
          (δ : ℤ) • QuotientAddGroup.mk (Finsupp.single p' 1) ∧
        z = ((δ : ℤ) * σ) • QuotientAddGroup.mk (Finsupp.single q 1) := by
  unfold cobordismChainMap
  rw [countHom_single, one_zsmul]
  refine (exists_signedSum_eq_sum ?_).imp fun s hs => ⟨hs.1, fun O z => (hs.2 O z).trans ?_⟩
  · refine ((c.finite_solutionOrbits hs₁ hs₀ ha₁ ha₀ j hT hreg).prod
      (finite_generatorChains a₀ J₀)).subset ?_
    rintro ⟨O, z⟩ ⟨δ, p', q, σ, ⟨-, -, -, c', hc', A, o₁, o₀, hO, -, -, h⟩, -, hz⟩
    rw [c.bundles_empty] at hc'
    obtain rfl := Set.mem_singleton_iff.1 hc'
    refine ⟨⟨_, _, A, h.1.1, h.1.2, h.2.1.1.1, h.2.1.2, hO⟩, ?_⟩
    obtain ⟨-, -, -, -, -, κ₁, κ₀, -, -, rfl | rfl, -⟩ := h
    · exact ⟨δ, q, by rw [hz, mul_one]⟩
    · exact ⟨-δ, q, by rw [hz, mul_neg_one, Units.val_neg]⟩
  · simp only [fullModuliSpace, c.bundles_empty, Set.mem_singleton_iff, Set.iUnion_iUnion_eq_left,
      exists_eq_left]

end CobordismData

end SingularInstanton

end
