import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Normal.BalancedDimension
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Normal.BalancedSeparation
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Normal.Symplectic

/-!
# The variety of balanced functions is generically symplectic

Let `S` be an affine subspace of dimension `r` of the dual of the Lie algebra of a semisimple group
such that all centralisers of the members of `S` have dimension `r` and some member is regular.  For
a Poisson bracket on the balanced functions on `G^α × S` whose comoment maps are
`ξ ↦ ((g, s) ↦ s (Ad (g a)⁻¹ ξ))` the variety of these functions is normal and generically
symplectic, if it is of finite type, and its dimension is `|α| dim G - (|α| - 2) r`.

## Main results

* `FurtherTheory.GinzburgKazhdan.det_bracket_ne_zero`: functions with invertible brackets.
* `FurtherTheory.GinzburgKazhdan.isGenericallySymplecticNormalVariety_balancedFunctions`: the
  statement above.
-/

noncomputable section

open HopfAlgebra LieAlgebra Matrix Module TensorProduct WithConv

namespace FurtherTheory.GinzburgKazhdan

variable {G : ComplexAlgebraicGroup}

/-- On a complement of the centraliser of `s` the form `s ⁅·, ·⁆` is nondegenerate. -/
theorem eq_zero_of_isCompl {s : Module.Dual ℂ G.LieAlg} {K : Submodule ℂ G.LieAlg}
    (hK : IsCompl (centraliser s) K) {ι : Type*} (y : Basis ι ℂ K) {u : K}
    (hu : ∀ j, s ⁅(y j).1, u.1⁆ = 0) : u = 0 := by
  have h : s ∘ₗ ad ℂ G.LieAlg u.1 ∘ₗ K.subtype = 0 := y.ext fun j ↦ by
    change s ⁅u.1, (y j).1⁆ = 0
    rw [← lie_skew, map_neg, hu, neg_zero]
  refine Subtype.ext ((Submodule.disjoint_def.1 hK.disjoint) u.1 (fun w ↦ ?_) u.2)
  obtain ⟨z, hz, v, hv, rfl⟩ := Submodule.mem_sup.1 (hK.sup_eq_top ▸ Submodule.mem_top : w ∈ _)
  rw [lie_add, map_add, ← lie_skew, map_neg, hz, neg_zero, zero_add]
  exact LinearMap.congr_fun h ⟨v, hv⟩

variable {S : Set (Module.Dual ℂ G.LieAlg)} {r : ℕ} {α : Type} [DecidableEq α]
  [Algebra.Smooth ℂ G.functions] {s : S} {ι : Type*} [DecidableEq ι]

/-- If balanced functions separate the centraliser of a point, there are functions dual to a
basis. -/
theorem exists_forall_legDerivative_eq_ite [Nonempty α] [FiniteDimensional ℂ (centraliser s.1)]
    (hs : ∀ x ∈ centraliser s.1, x ≠ 0 → ∃ F ∈ balancedFunctions S α,
      ∀ a, legDerivative x a F 1 s ≠ 0) (x : Basis ι ℂ (centraliser s.1)) :
    ∃ f : ι → balancedFunctions S α, ∀ i j a,
      legDerivative (x i).1 a (f j).1 1 s = if i = j then 1 else 0 := by
  obtain ⟨c⟩ := ‹Nonempty α›
  let B : centraliser s.1 →ₗ[ℂ] balancedFunctions S α →ₗ[ℂ] ℂ :=
    LinearMap.mk₂ ℂ (fun z F ↦ (legDerivation S c z.1 (balancedInclusion α S F)).1 1 s)
      (fun z z' F ↦ by simp only [Submodule.coe_add, map_add]; rfl)
      (fun k z F ↦ by simp only [Submodule.coe_smul, map_smul]; rfl)
      (fun z F F' ↦ by simp only [map_add]; rfl)
      (fun k z F ↦ by simp only [map_smul, Derivation.map_smul]; rfl)
  have hB : Function.Surjective B.flip :=
    LinearMap.flip_surjective_iff₁.2 ((injective_iff_map_eq_zero B).2 fun z hz ↦ by
      by_contra hz0
      obtain ⟨F, hF, h⟩ := hs z z.2 fun h ↦ hz0 (Subtype.ext h)
      exact h c (LinearMap.congr_fun hz ⟨F, hF⟩))
  choose f hf using fun j ↦ hB (x.coord j)
  refine ⟨f, fun i j a ↦ ?_⟩
  rw [(f j).2.2 s _ (x i).2 1 a c]
  refine (LinearMap.congr_fun (hf j) (x i)).trans ?_
  rw [x.coord_apply, x.repr_self, Finsupp.single_apply]

variable [Fintype α] [Fintype ι] {P : PoissonAlgebra ℂ (balancedFunctions S α)}
  {μ : α → G.LieAlg →ₗ[ℂ] balancedFunctions S α}
  (hμ : ∀ a ξ g s, (μ a ξ).1 g s = s.1 (lieAdjointRepresentation ℂ G.functions (g a)⁻¹ ξ))
  (hlie : ∀ a ξ η, μ a ⁅ξ, η⁆ = P.bracket (μ a ξ) (μ a η))
  (hbracket : ∀ a ξ F s, (P.bracket (μ a ξ) F).1 1 s = -legDerivative ξ a F.1 1 s)

include hμ hlie hbracket in
/-- The moment functions of a complement of the centraliser along all factors, those of the
centraliser along one factor and functions dual to the centraliser have invertible brackets. -/
theorem det_bracket_ne_zero {K : Submodule ℂ G.LieAlg} (hK : IsCompl (centraliser s.1) K)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (y : Basis κ ℂ K) (x : Basis ι ℂ (centraliser s.1))
    {f : ι → balancedFunctions S α}
    (hf : ∀ i j a, legDerivative (x i).1 a (f j).1 1 s = if i = j then 1 else 0) (c : α)
    {t : (α × κ) ⊕ ι ⊕ ι → balancedFunctions S α}
    (ht : t = Sum.elim (fun q ↦ μ q.1 (y q.2)) (Sum.elim (fun i ↦ μ c (x i)) f)) :
    (Matrix.of fun i j ↦ P.bracket (t i) (t j)).det ≠ 0 := fun h0 ↦ by
  let ev : balancedFunctions S α →ₐ[ℂ] ℂ :=
    (Pi.evalAlgHom ℂ _ s).comp ((Pi.evalAlgHom ℂ _ 1).comp (balancedFunctions S α).val)
  have h1 : (Matrix.of fun i j ↦ ev (P.bracket (t i) (t j))).det = 0 := by
    have h := congrArg ev h0
    rwa [map_zero, AlgHom.map_det] at h
  obtain ⟨k, hk0, hk⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h1
  refine hk0 ?_
  have hμf : ∀ a ξ F, ev (P.bracket (μ a ξ) F) = -legDerivative ξ a F.1 1 s :=
    fun a ξ F ↦ hbracket a ξ F s
  have hμμ : ∀ a ξ b η, ev (P.bracket (μ a ξ) (μ b η)) = if a = b then s.1 ⁅ξ, η⁆ else 0 := by
    intro a ξ b η
    split_ifs with h
    · subst h
      rw [← hlie]
      exact (hμ a _ 1 s).trans (by simp)
    · rw [hμf, legDerivative_eq_zero fun g ↦ ?_, neg_zero]
      rw [hμ, hμ]
      simp [Pi.mulSingle_eq_of_ne (Ne.symm h)]
  have hsum : ∀ i, (∑ q : α × κ, ev (P.bracket (t i) (μ q.1 (y q.2))) * k (.inl q)) +
      ((∑ l, ev (P.bracket (t i) (μ c (x l))) * k (.inr (.inl l))) +
        ∑ l, ev (P.bracket (t i) (f l)) * k (.inr (.inr l))) = 0 := fun i ↦ by
    have h := congrFun hk i
    rw [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type] at h
    subst ht
    exact h
  have hx : ∀ i η, s.1 ⁅(x i).1, η⁆ = 0 := fun i ↦ (x i).2
  have hx' : ∀ i η, s.1 ⁅η, (x i).1⁆ = 0 := fun i η ↦ by rw [← lie_skew, map_neg, hx, neg_zero]
  -- the coefficients of the dual functions
  have h2 : ∀ i, k (.inr (.inr i)) = 0 := fun i ↦ by
    simpa [ht, hμμ, hμf, hf, hx] using hsum (.inr (.inl i))
  -- the coefficients of the moment functions of the complement
  have h3 : ∀ a l, k (.inl (a, l)) = 0 := fun a ↦ by
    let u := ∑ l, k (.inl (a, l)) • y l
    have hu : ∀ j, s.1 ⁅(y j).1, u.1⁆ = 0 := fun j ↦ by
      rw [AddSubmonoidClass.coe_finsetSum, lie_sum, map_sum]
      simpa [ht, hμμ, h2, hx', Fintype.sum_prod_type, mul_comm] using hsum (.inl (a, j))
    exact Fintype.linearIndependent_iff.1 y.linearIndependent _ (eq_zero_of_isCompl hK y hu)
  -- the coefficients of the moment functions of the centraliser
  have h4 : ∀ i, k (.inr (.inl i)) = 0 := fun i ↦ by
    simpa [ht, h2, h3, bracket_skew P (f i), hμf, hf] using hsum (.inr (.inr i))
  funext i
  rcases i with ⟨a, l⟩ | i | i
  exacts [h3 a l, h4 i, h2 i]

variable [ConnectedSpace (PrimeSpectrum G.functions)] [IsSemisimple ℂ G.LieAlg] [Nonempty α]
  [Algebra.FiniteType ℂ (balancedFunctions S α)]

include hμ hlie hbracket in
/-- **The variety of balanced functions** is normal and generically symplectic, of the expected
dimension. -/
theorem isGenericallySymplecticNormalVariety_balancedFunctions (C : SliceCoordinates S r)
    (hd : ∀ s ∈ S, finrank ℂ (centraliser s) = r) {p : G.LieAlg} (hp : IsRegular ℂ p)
    (hpS : killingForm ℂ G.LieAlg p ∈ S) :
    P.IsGenericallySymplecticNormalVariety ∧
      ringKrullDim (balancedFunctions S α) + (Fintype.card α * r : ℕ) =
        (Fintype.card α * finrank ℂ G.LieAlg + 2 * r : ℕ) := by
  have := isDomain_balancedFunctions (α := α) C
  have := isIntegrallyClosed_balancedFunctions (α := α) C hd
  obtain ⟨s, hs⟩ := exists_forall_exists_legDerivative_ne_zero (α := α) C hd hp hpS
  let x : Basis (Fin r) ℂ (centraliser s.1) := finBasisOfFinrankEq ℂ _ (hd s.1 s.2)
  obtain ⟨K, hK⟩ := (centraliser s.1).exists_isCompl
  obtain ⟨f, hf⟩ := exists_forall_legDerivative_eq_ite hs x
  have hdet := det_bracket_ne_zero hμ hlie hbracket hK (finBasis ℂ K) x hf
    (Classical.arbitrary α) rfl
  have hcard : finrank ℂ K + r = finrank ℂ G.LieAlg := by
    rw [← hd s.1 s.2, add_comm, Submodule.finrank_add_eq_of_isCompl hK]
  have hdim : Fintype.card ((α × Fin (finrank ℂ K)) ⊕ Fin r ⊕ Fin r) + Fintype.card α * r =
      Fintype.card α * finrank ℂ G.LieAlg + 2 * r := by
    rw [← hcard]
    simp
    ring
  obtain ⟨q, -, hq⟩ := Algebra.FiniteType.exists_natCast_eq_trdeg_and_ringKrullDim ℂ
    (A := balancedFunctions S α)
  have hle : q ≤ Fintype.card ((α × Fin (finrank ℂ K)) ⊕ Fin r ⊕ Fin r) := by
    have h := ringKrullDim_balancedFunctions_add_le (α := α) C hd
    obtain ⟨m, hm⟩ : ∃ m, Fintype.card α = m + 1 := ⟨_, (Nat.succ_pred Fintype.card_ne_zero).symm⟩
    rw [hq, Nat.card_eq_fintype_card, hm, Nat.add_sub_cancel] at h
    have h' : q + m * r ≤ (m + 1) * finrank ℂ G.LieAlg + r := by exact_mod_cast h
    rw [hm, add_mul m 1 r] at hdim
    omega
  obtain ⟨h1, h2⟩ := isGenericallySymplecticNormalVariety_of_det_ne_zero P
    (hq.le.trans (by exact_mod_cast hle)) _ hdet
  refine ⟨h1, ?_⟩
  rw [h2, ← hdim]
  push_cast
  rfl

end FurtherTheory.GinzburgKazhdan
