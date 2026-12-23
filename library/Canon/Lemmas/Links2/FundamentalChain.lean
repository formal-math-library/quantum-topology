/-
Chains that represent an orientation along a compact subset of a manifold.
-/
import Canon.Lemmas.CWComplex.CellularComparison
import Canon.Lemmas.Duality.CupPairing
import Canon.Lemmas.RelativeCohomology.Basic
import Canon.Lemmas.RelativeCohomology.TriadCup
import Canon.Lemmas.SingularHomology.ClassAlongCompact
import Canon.Lemmas.SingularHomology.Detection
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.OrientationTransport
import Canon.TopManifold.ROrientation
import Canon.Topology.Manifold.NManifold

/-!
# Fundamental chains of compact subsets

Let `M` be an `n`-manifold with an orientation `μ` and let `K` be a compact subset of `M`.  There
is an integral singular `n`-chain of `M` whose boundary misses `K` and whose class in
`H_n(M, M ∖ {x}; ℤ)` is `μ_x` at every point `x` of `K`, and any two such chains are homologous
relative to `M ∖ K`.  In positive dimension this is Lemma 3.27 of Hatcher's *Algebraic Topology*;
a manifold of dimension `0` is discrete.

## Main results

* `Published2.FundamentalChain.exists_chain`: the chains exist.
* `Published2.FundamentalChain.homologousRel`: they are homologous relative to `M ∖ K`.
-/

open AlgebraicTopology Set Topology

universe u v w

namespace Published2.FundamentalChain

variable {n : ℕ} {M : Type u} [TopologicalSpace M]

/-- Two cycles modulo a subset with the same class are homologous relative to it, in all
degrees. -/
theorem homologousRel_of_relChainClass_eq {S : Set M} {z z' : singularChain M n}
    (hz : singularChainBoundary M n z ∈ singularChainsIn M S (n - 1))
    (hz' : singularChainBoundary M n z' ∈ singularChainsIn M S (n - 1))
    (h : relChainClass S n z = relChainClass S n z') : HomologousRel S z z' := by
  obtain ⟨w, hw⟩ := (cycleClass_eq_cycleClass_iff ℤ n _ _
    (isCycle_toRelativeChain hz) (isCycle_toRelativeChain hz')).1 h
  obtain ⟨v, rfl⟩ := toRelativeChain_surjective S (n + 1) w
  rw [← toRelativeChain_singularChainBoundary, ← map_sub, ← sub_eq_zero, ← map_sub,
    toRelativeChain_eq_zero_iff] at hw
  have key : ∀ a b c : singularChain M n, -a = c - b - (a - (b - c)) := fun a b c => by abel
  exact ⟨-v, _, hw, (map_neg _ v).trans (key _ z z')⟩

/-- Every class of relative homology is the class of a finite chain, in all degrees. -/
theorem exists_relChainClass_eq (S : Set M) (n : ℕ)
    (κ : relativeHomology ℤ (univ : Set M) S (subset_univ S) n) :
    ∃ z : singularChain M n, singularChainBoundary M n z ∈ singularChainsIn M S (n - 1) ∧
      relChainClass S n z = κ := by
  cases n with
  | zero =>
    obtain ⟨x, -, rfl⟩ := exists_cycleClass ℤ 0 κ
    obtain ⟨z, rfl⟩ := toRelativeChain_surjective S 0 x
    exact ⟨z, Submodule.zero_mem _, rfl⟩
  | succ d => exact AlgebraicTopology.exists_relChainClass_eq S d κ

/-! ### Dimension zero -/

/-- A manifold of dimension `0` is discrete. -/
theorem discreteTopology (hM : IsNManifold 0 M) : DiscreteTopology M := by
  refine discreteTopology_iff_isOpen_singleton.2 fun x => ?_
  obtain ⟨U, hU, hx, ⟨e⟩⟩ := hM.exists_homeomorph x
  have : U = {x} := Subset.antisymm
    (fun y hy => congrArg Subtype.val (e.injective (Subsingleton.elim (e ⟨y, hy⟩) (e ⟨x, hx⟩))))
    (singleton_subset_iff.2 hx)
  exact this ▸ hU

/-- In a discrete space the two faces of a singular simplex of degree `1` are equal. -/
private theorem face_eq_face [DiscreteTopology M]
    (σ : (TopCat.toSSet.obj (TopCat.of M)).obj (Opposite.op (SimplexCategory.mk 1)))
    (i j : Fin 2) :
    (TopCat.toSSet.obj (TopCat.of M)).δ i σ = (TopCat.toSSet.obj (TopCat.of M)).δ j σ := by
  have hp : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin 2)).isPreconnected
  let f : C(stdSimplex ℝ (Fin 2), M) :=
    TopCat.toSSetObjEquiv (TopCat.of M) (Opposite.op (SimplexCategory.mk 1)) σ
  have hf : ∀ x y, f x = f y := fun x y => PreconnectedSpace.constant hp f.continuous
  refine (TopCat.toSSetObjEquiv (TopCat.of M) _).injective (ContinuousMap.ext fun t => ?_)
  first
    | exact hf (stdSimplex.map (⇑(SimplexCategory.δ i).toOrderHom) t)
        (stdSimplex.map (⇑(SimplexCategory.δ j).toOrderHom) t)
    | exact hf _ _

/-- In a discrete space the boundary of a chain of degree `1` is zero. -/
theorem singularChainBoundary_one_eq_zero [DiscreteTopology M] (w : singularChain M 1) :
    singularChainBoundary M 1 w = 0 := by
  rw [← Finsupp.sum_single w, Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [singularChainBoundary_single_succ]
  first
    | (refine (Finset.sum_congr rfl fun i _ => congrArg
        (fun τ => (-1 : ℤ) ^ (i : ℕ) • (Finsupp.single τ (w σ) : singularChain M 0))
        (face_eq_face σ i 0)).trans ?_
       simp only [← Finset.sum_smul, Fin.sum_neg_one_pow ℤ 2, even_two, if_true, zero_smul])
    | (rw [Fin.sum_univ_two]
       simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul]
       exact add_neg_eq_zero.2 (congrArg (fun τ => Finsupp.single τ (w σ)) (face_eq_face σ 0 1)))

/-- In a discrete space, a chain of degree `0` whose classes at the points of a set `K` are zero
is carried by the complement of `K`. -/
theorem mem_singularChainsIn_compl [DiscreteTopology M] {K : Set M} {z : singularChain M 0}
    (h : ∀ x ∈ K, relChainClass {x}ᶜ 0 z = 0) : z ∈ singularChainsIn M Kᶜ 0 := by
  refine (mem_singularChainsIn_iff z).2 fun σ hσ t hK => ?_
  obtain ⟨w, u, hu, hw⟩ := homologousRel_of_relChainClass_eq
    (S := {SingularSimplex.toMap σ t}ᶜ) (Submodule.zero_mem _) (Submodule.zero_mem _)
    ((h _ hK).trans relChainClass_zero.symm)
  rw [singularChainBoundary_one_eq_zero, zero_sub, eq_comm, sub_eq_zero] at hw
  have hz : z ∈ singularChainsIn M {SingularSimplex.toMap σ t}ᶜ 0 := by
    rw [← neg_neg z, hw]
    exact Submodule.neg_mem _ hu
  exact (mem_singularChainsIn_iff z).1 hz σ hσ t rfl

/-- A chain carried by `S` has the class zero modulo `S`. -/
theorem relChainClass_eq_zero_of_mem {S : Set M} {z : singularChain M n}
    (hz : z ∈ singularChainsIn M S n) : relChainClass S n z = 0 :=
  (relChainClass_eq_of_homologousRel (singularChainBoundary_mem_singularChainsIn hz)
    (HomologousRel.of_mem hz)).trans relChainClass_zero

/-- In a discrete space, every finite set carries a chain of degree `0` with given classes at its
points. -/
theorem exists_chain_zero [DiscreteTopology M]
    (μ : ∀ x : M, homologyAlong ℤ ({x} : Set M) 0) (K : Finset M) :
    ∃ z ∈ singularChainsIn M (K : Set M) 0, ∀ x ∈ K, relChainClass {x}ᶜ 0 z = μ x := by
  classical
  induction K using Finset.induction_on with
  | empty => exact ⟨0, Submodule.zero_mem _, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a K ha ih =>
    obtain ⟨z, hz, hzK⟩ := ih
    obtain ⟨c, -, hc⟩ := exists_relChainClass_eq {a}ᶜ 0 (μ a)
    obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := exists_add_of_mem_singularChainsIn_union_of_disjoint
      (isOpen_discrete {a}) (isOpen_discrete {a}ᶜ) disjoint_compl_right (c := c)
      ((mem_singularChainsIn_iff c).2 fun _ _ _ => by simp)
    have hadd : ∀ (y : M) (b b' : singularChain M 0),
        relChainClass {y}ᶜ 0 (b + b') = relChainClass {y}ᶜ 0 b + relChainClass {y}ᶜ 0 b' :=
      fun y b b' => relChainClass_add (Submodule.zero_mem _) (Submodule.zero_mem _)
    refine ⟨c₁ + z, Submodule.add_mem _ (singularChainsIn_mono (by simp) 0 hc₁)
      (singularChainsIn_mono (by simp) 0 hz), fun y hy => ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    · rw [hadd, relChainClass_eq_zero_of_mem (singularChainsIn_mono
        (subset_compl_singleton_iff.2 (by simpa using ha)) 0 hz), add_zero, ← hc, hadd,
        relChainClass_eq_zero_of_mem hc₂, add_zero]
    · rw [hadd, hzK y hy, relChainClass_eq_zero_of_mem (singularChainsIn_mono
        (singleton_subset_iff.2 (show a ∈ ({y}ᶜ : Set M) from fun h => ha (h ▸ hy))) 0 hc₁),
        zero_add]

/-! ### Existence and uniqueness -/

/-- **Detection.**  A class of positive degree `n` along a compact subset of an `n`-manifold whose
restrictions to all the points of the subset vanish is zero. -/
theorem isDetectedAlong [NeZero n] (R : Type v) [CommRing R] (hM : IsNManifold n M) {K : Set M}
    (hK : IsCompact K) : IsDetectedAlong R n K := by
  have := hM.t2Space
  refine (vanishesAlongAbove_and_isDetectedAlong_of_isCompact_of_charts R (fun y => ?_) hK).2
  obtain ⟨U, hU, hy, ⟨e⟩⟩ := hM.exists_homeomorph y
  exact ⟨U, fun p => EuclideanHalfSpace.expChart n (e p), hU, hy,
    ((EuclideanHalfSpace.expChart n).isOpenEmbedding rfl).comp e.isOpenEmbedding⟩

/-- A manifold is locally compact. -/
theorem locallyCompactSpace (hM : IsNManifold n M) : LocallyCompactSpace M := by
  have := hM.t2Space
  have : WeaklyLocallyCompactSpace M := ⟨fun x => by
    obtain ⟨U, hU, hx, ⟨e⟩⟩ := hM.exists_homeomorph x
    have : LocallyCompactSpace U := e.isClosedEmbedding.locallyCompactSpace
    obtain ⟨s, hs, hxs⟩ := exists_compact_mem_nhds (⟨x, hx⟩ : U)
    exact ⟨Subtype.val '' s, hs.image continuous_subtype_val,
      hU.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hxs⟩⟩
  infer_instance

/-- **Existence.**  Along a compact subset `K` of an `n`-manifold an orientation is represented by
a chain whose boundary misses `K`. -/
theorem exists_chain (hM : IsNManifold n M) (μ : TopManifold.ROrientation ℤ n M) {K : Set M}
    (hK : IsCompact K) :
    ∃ z : singularChain M n, singularChainBoundary M n z ∈ singularChainsIn M Kᶜ (n - 1) ∧
      ∀ x ∈ K, relChainClass {x}ᶜ n z = (μ.toFun x).val := by
  cases n with
  | zero =>
    have := discreteTopology hM
    obtain ⟨z, -, hz⟩ := exists_chain_zero (fun x => (μ.toFun x).val) hK.finite_of_discrete.toFinset
    exact ⟨z, Submodule.zero_mem _, fun x hx => hz x (by simpa using hx)⟩
  | succ d =>
    have := hM.t2Space
    have := locallyCompactSpace hM
    obtain ⟨α, hα⟩ := homologyAlong.exists_restrict_eq_of_isCompact
      (fun A hA => isDetectedAlong ℤ hM hA) hK (fun x _ => (μ.toFun x).val) fun x _ => by
        obtain ⟨U, hU, hxU, z, -, hz⟩ := μ.locally_consistent x
        obtain ⟨A, hA, hAc, hAU⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds hxU)
        refine ⟨A, hA, hAc, (homologyAlong.restrict ℤ hAU (d + 1)).hom z, fun y hy _ => ?_⟩
        rw [homologyAlong.restrict_restrict, hz y (hAU hy)]
    obtain ⟨z, hz, rfl⟩ := exists_relChainClass_eq Kᶜ (d + 1) α
    refine ⟨z, hz, fun x hx => ?_⟩
    rw [← restrict_relChainClass (n := d + 1) (A := K) (singleton_subset_iff.2 hx) hz, hα x hx]

/-- **Uniqueness.**  Two chains whose boundaries miss the compact subset `K` of an `n`-manifold,
and which have the same classes at the points of `K`, are homologous relative to the complement
of `K`. -/
theorem homologousRel (hM : IsNManifold n M) {K : Set M} (hK : IsCompact K)
    {z z' : singularChain M n}
    (hz : singularChainBoundary M n z ∈ singularChainsIn M Kᶜ (n - 1))
    (hz' : singularChainBoundary M n z' ∈ singularChainsIn M Kᶜ (n - 1))
    (h : ∀ x ∈ K, relChainClass {x}ᶜ n z = relChainClass {x}ᶜ n z') : HomologousRel Kᶜ z z' := by
  cases n with
  | zero =>
    have := discreteTopology hM
    refine HomologousRel.of_sub (HomologousRel.of_mem (mem_singularChainsIn_compl fun x hx => ?_))
    have hadd := relChainClass_add (S := {x}ᶜ) (z := z' - z) (z' := z) (Submodule.zero_mem _)
      (Submodule.zero_mem _)
    rw [sub_add_cancel, h x hx, right_eq_add] at hadd
    exact hadd
  | succ d =>
    refine homologousRel_of_relChainClass_eq hz hz' (sub_eq_zero.1
      (isDetectedAlong ℤ hM hK _ fun x hx => ?_))
    rw [map_sub, restrict_relChainClass _ hz, restrict_relChainClass _ hz', h x hx, sub_self]

/-! ### Values of relative cocycles -/

section Values

variable {R : Type w} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A] {S : Set M}

/-- A relative cocycle of `(M, S)` takes the same value on chains which are homologous relative
to `S`. -/
theorem linearCombination_eq_of_homologousRel {χ : singularCochain M A n}
    (hχ : χ ∈ relativeCocycles R M A S n) {z z' : singularChain M n} (h : HomologousRel S z z') :
    Finsupp.linearCombination ℤ χ z = Finsupp.linearCombination ℤ χ z' := by
  obtain ⟨w, u, hu, hw⟩ := h
  have h₁ := linearCombination_singularCoboundary_eq (R := R) n χ w
  rw [show singularCoboundary R M A n χ = 0 from hχ.2, hw, map_sub, map_sub,
    linearCombination_eq_zero_of_mem_relativeCochains hχ.1 hu, sub_zero] at h₁
  have h₀ : Finsupp.linearCombination ℤ (0 : singularCochain M A (n + 1)) w = 0 := by
    simp
  exact (sub_eq_zero.1 (h₁.symm.trans h₀)).symm

/-- A relative coboundary of `(M, S)` vanishes on the chains whose boundary is carried by `S`. -/
theorem linearCombination_eq_zero_of_mem_relativeCoboundaries {χ : singularCochain M A n}
    (hχ : χ ∈ relativeCoboundaries R M A S n) {z : singularChain M n}
    (hz : singularChainBoundary M n z ∈ singularChainsIn M S (n - 1)) :
    Finsupp.linearCombination ℤ χ z = 0 := by
  cases n with
  | zero =>
    rw [mem_relativeCoboundaries_zero_iff.1 hχ]
    simp
  | succ m =>
    obtain ⟨η, hη, rfl⟩ := mem_relativeCoboundaries_succ_iff.1 hχ
    rw [linearCombination_singularCoboundary_eq]
    exact linearCombination_eq_zero_of_mem_relativeCochains hη hz

/-- An absolute coboundary is a coboundary relative to the empty set. -/
theorem mem_relativeCoboundaries_empty {χ : singularCochain M A n}
    (hχ : χ ∈ singularCoboundariesB R M A n) : χ ∈ relativeCoboundaries R M A ∅ n := by
  cases n with
  | zero => exact hχ
  | succ m =>
    obtain ⟨η, rfl⟩ := hχ
    exact mem_relativeCoboundaries_succ_iff.2
      ⟨η, mem_relativeCochains_iff_forall.2 fun _ h => (h (stdSimplex.vertex 0)).elim, rfl⟩

/-- **Products of cohomologous cocycles.**  Let `φ'` and `ψ` be cocycles that vanish on `S`.  If the
cocycles `φ` and `φ'` are cohomologous on `M`, and the cocycles `ψ` and `ψ'` too, then the products
`φ ∪ ψ` and `φ' ∪ ψ'` differ by the coboundary of a cochain that vanishes on `S`. -/
theorem cochainCup_sub_mem_relativeCoboundaries (m : A →ₗ[R] A →ₗ[R] A) {p q : ℕ}
    {φ φ' : singularCochain M A p} {ψ ψ' : singularCochain M A q}
    (hφ' : φ' ∈ relativeCocycles R M A S p) (hψ : ψ ∈ relativeCocycles R M A S q)
    (hφ : φ - φ' ∈ singularCoboundariesB R M A p) (hψ' : ψ - ψ' ∈ singularCoboundariesB R M A q) :
    cochainCup m p q φ ψ - cochainCup m p q φ' ψ' ∈ relativeCoboundaries R M A S (p + q) := by
  have h₁ : cochainCup m p q (φ - φ') ψ ∈ relativeCoboundaries R M A S (p + q) := by
    obtain ⟨θ, hθ, h⟩ := exists_coboundaryTo_eq_cochainCup_left m
      (mem_relativeCoboundaries_empty hφ) hψ
    rw [← h]
    replace hθ : θ ∈ relativeCochains R M A S (p + q - 1) := hθ.2
    clear h
    revert θ
    generalize p + q = k
    cases k <;> intro θ hθ <;> first
      | exact mem_relativeCoboundaries_iff.2 ⟨θ, hθ, rfl⟩
      | exact mem_relativeCoboundaries_succ_iff.2 ⟨θ, hθ, rfl⟩
      | exact mem_relativeCoboundaries_zero_iff.2 rfl
  have h₂ : cochainCup m p q φ' (ψ - ψ') ∈ relativeCoboundaries R M A S (p + q) := by
    obtain ⟨θ, hθ, h⟩ := exists_coboundaryTo_eq_cochainCup_right m hφ'
      (mem_relativeCoboundaries_empty hψ')
    rw [← h]
    replace hθ : θ ∈ relativeCochains R M A S (p + q - 1) := hθ.1
    clear h
    revert θ
    generalize p + q = k
    cases k <;> intro θ hθ <;> first
      | exact mem_relativeCoboundaries_iff.2 ⟨θ, hθ, rfl⟩
      | exact mem_relativeCoboundaries_succ_iff.2 ⟨θ, hθ, rfl⟩
      | exact mem_relativeCoboundaries_zero_iff.2 rfl
  have e : cochainCup m p q (φ - φ') ψ + cochainCup m p q φ' (ψ - ψ') =
      cochainCup m p q φ ψ - cochainCup m p q φ' ψ' := by
    rw [map_sub, LinearMap.sub_apply, map_sub]
    abel
  rw [← e]
  exact Submodule.add_mem _ h₁ h₂

/-- **Values of products.**  Let `M` be a manifold of dimension `p + q` with an orientation `μ`.
Let the cocycles `φ`, `φ'` of degree `p` be cohomologous, and the cocycles `ψ`, `ψ'` of degree `q`
too. If `φ` and `ψ` vanish outside the compact set `K`, and one of `φ'`, `ψ'` vanishes outside the
compact set `L`, then `φ ∪ ψ` and `φ' ∪ ψ'` take the same value on the chains that represent `μ`
along `K` and along `L`. -/
theorem linearCombination_cochainCup_eq {p q : ℕ} (hM : IsNManifold (p + q) M)
    {μ : TopManifold.ROrientation ℤ (p + q) M} (m : A →ₗ[R] A →ₗ[R] A) {K L : Set M}
    (hK : IsCompact K) (hL : IsCompact L) {φ φ' : singularCochain M A p}
    {ψ ψ' : singularCochain M A q} (hφ : φ ∈ relativeCocycles R M A Kᶜ p)
    (hψ : ψ ∈ relativeCocycles R M A Kᶜ q) (hφ' : φ' ∈ singularCocyclesB R M A p)
    (hψ' : ψ' ∈ singularCocyclesB R M A q)
    (hL' : φ' ∈ relativeCochains R M A Lᶜ p ∨ ψ' ∈ relativeCochains R M A Lᶜ q)
    (hφφ' : φ - φ' ∈ singularCoboundariesB R M A p)
    (hψψ' : ψ - ψ' ∈ singularCoboundariesB R M A q) {z z' : singularChain M (p + q)}
    (hz : singularChainBoundary M (p + q) z ∈ singularChainsIn M Kᶜ (p + q - 1))
    (hzμ : ∀ x ∈ K, relChainClass {x}ᶜ (p + q) z = (μ.toFun x).val)
    (hz' : singularChainBoundary M (p + q) z' ∈ singularChainsIn M Lᶜ (p + q - 1))
    (hzμ' : ∀ x ∈ L, relChainClass {x}ᶜ (p + q) z' = (μ.toFun x).val) :
    Finsupp.linearCombination ℤ (cochainCup m p q φ ψ) z =
      Finsupp.linearCombination ℤ (cochainCup m p q φ' ψ') z' := by
  obtain ⟨w, hw, hwμ⟩ := exists_chain hM μ (hK.union hL)
  have hKL : (K ∪ L)ᶜ ⊆ Kᶜ := compl_subset_compl.2 subset_union_left
  have hLK : (K ∪ L)ᶜ ⊆ Lᶜ := compl_subset_compl.2 subset_union_right
  rw [linearCombination_eq_of_homologousRel (R := R) (z := z) (z' := w)
      ⟨cochainCup_mem_relativeCochains_left m q hφ.1 ψ, cochainCup_mem_singularCocycles m hφ.2 hψ.2⟩
      (homologousRel hM hK hz (singularChainsIn_mono hKL _ hw) fun x hx =>
        (hzμ x hx).trans (hwμ x (Or.inl hx)).symm),
    linearCombination_eq_of_homologousRel (R := R) (z := z') (z' := w)
      ⟨hL'.elim (cochainCup_mem_relativeCochains_left m q · ψ')
        (cochainCup_mem_relativeCochains_right m p φ' ·), cochainCup_mem_singularCocycles m hφ' hψ'⟩
      (homologousRel hM hL hz' (singularChainsIn_mono hLK _ hw) fun x hx =>
        (hzμ' x hx).trans (hwμ x (Or.inr hx)).symm)]
  have hφ₀ := relativeCochains_le_of_subset hKL p hφ.1
  have hψ₀ := relativeCochains_le_of_subset hKL q hψ.1
  rcases hL' with h | h
  · rw [← sub_eq_zero, ← linearCombination_sub_cochain]
    exact linearCombination_eq_zero_of_mem_relativeCoboundaries
      (cochainCup_sub_mem_relativeCoboundaries m ⟨relativeCochains_le_of_subset hLK p h, hφ'⟩
        ⟨hψ₀, hψ.2⟩ hφφ' hψψ') hw
  · rw [eq_comm, ← sub_eq_zero, ← linearCombination_sub_cochain]
    rw [← neg_sub, Submodule.neg_mem_iff] at hφφ' hψψ'
    exact linearCombination_eq_zero_of_mem_relativeCoboundaries
      (cochainCup_sub_mem_relativeCoboundaries m ⟨hφ₀, hφ.2⟩
        ⟨relativeCochains_le_of_subset hLK q h, hψ'⟩ hφφ' hψψ') hw

end Values

end Published2.FundamentalChain
