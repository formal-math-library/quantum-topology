import Canon.Lemmas.AlgebraicTopology.CochainCupComm
import Canon.Lemmas.Duality.CupPairingInvariance
import Canon.Lemmas.Duality.LocallyConstantFactor
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Duality.OrientationExistence
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Duality.Oriented.SelfPairing

/-!
# The boundary of a manifold has a Lagrangian subspace

Let `V` be a compact oriented manifold of dimension `n = k + k`, `k` even, and `M` an oriented
manifold of dimension `n + 1` with an end `β : ℝ × V → M`: an open embedding such that the sets
`β ((-∞, a] × V)` are closed and the complements of the sets `β ((-∞, a) × V)` are compact.  Such
an `M` is the interior of a compact manifold with boundary `V`, the boundary at `t = -∞`.  If
every locally constant function on `V` extends to `M`, the image of `H^k(M; ℚ)` in `H^k(V; ℚ)`
is its own orthogonal for the intersection form of `V` (Thom's vanishing of the signature of a
boundary, in the form of Hatcher, Section 3.3, exercise).  The orientations of `V` and `M` are
not assumed to be related: the boundary of a fundamental chain of `M` represents `μ • [V]` for a
locally constant nowhere zero factor `μ`, and the subspace is closed under such factors.
-/

open CategoryTheory Simplicial Opposite Set Topology

noncomputable section

namespace FurtherProofs.DInvariant.AlgebraicTopology

open _root_.AlgebraicTopology

/-- The extension by zero of a pulled back cochain, restricted to the subspace. -/
theorem singularCochainMap_extendByZero_comp {X : Type} [TopologicalSpace X] {Y : Type}
    [TopologicalSpace Y] {S : Set X} (g : C(Y, S)) {q : ℕ} (χ : singularCochain S ℚ q) :
    singularCochainMap ℚ ℚ q ((subsetInclusion S).comp g) (extendByZero S χ) =
      singularCochainMap ℚ ℚ q g χ :=
  funext fun σ => extendByZero_singularSimplexMap χ (singularSimplexMap q g σ)

namespace End

variable {V M : Type} [TopologicalSpace V] [TopologicalSpace M]

/-- The slice of the end at height `t`. -/
def slice (β : C(ℝ × V, M)) (t : ℝ) : C(V, M) :=
  β.comp ⟨fun v => (t, v), by fun_prop⟩

/-- The part of the end of negative height. -/
def band (β : C(ℝ × V, M)) : Set M := β '' (Iio 0 ×ˢ univ)

/-- The classes of `V` which extend over `M`. -/
def restrictionClasses (β : C(ℝ × V, M)) (k : ℕ) : Submodule ℚ (singularCohomologyB ℚ V ℚ k) :=
  LinearMap.range (singularCohomologyB.map ℚ ℚ k (slice β (-1)))

/-- The negative half of the product with the line. -/
@[reducible] def NegPart (V : Type) [TopologicalSpace V] : Type := ↥(Iio (0 : ℝ) ×ˢ (univ : Set V))

/-- The projection of the negative half to `V`. -/
def negProj : C(NegPart V, V) := ⟨fun p => p.1.2, by fun_prop⟩

/-- The negative half as the band. -/
def negIncl (β : C(ℝ × V, M)) : C(NegPart V, M) := β.comp (subsetInclusion _)

variable {β : C(ℝ × V, M)} (hβ : IsOpenEmbedding β)

include hβ in
/-- The band is open. -/
theorem isOpen_band : IsOpen (band β) := hβ.isOpenMap _ (isOpen_Iio.prod isOpen_univ)

include hβ in
/-- Cochains of `V` spread over the band. -/
theorem exists_spread {q : ℕ} {b : singularCochain V ℚ q}
    (hb : b ∈ singularCocyclesB ℚ V ℚ q) :
    ∃ χ : singularCochain M ℚ q,
      IsVanishingOn (singularCoboundary ℚ M ℚ q χ) (band β) ∧
      singularCochainMap ℚ ℚ q (negIncl β) χ = singularCochainMap ℚ ℚ q negProj b ∧
      ∀ S : Set V, IsVanishingOn b Sᶜ → IsVanishingOn χ (band β ∩ β '' (univ ×ˢ S))ᶜ := by
  let e : (Iio (0 : ℝ) ×ˢ (univ : Set V) : Set (ℝ × V)) ≃ₜ band β :=
    hβ.isEmbedding.homeomorphImage _
  let p : C(band β, V) := negProj.comp (e.symm : C(band β, NegPart V))
  have hdp : singularCoboundary ℚ (band β) ℚ q (singularCochainMap ℚ ℚ q p b) = 0 := by
    rw [← singularCochainMap_singularCoboundary, (LinearMap.mem_ker.1 hb), map_zero]
  refine ⟨extendByZero (band β) (singularCochainMap ℚ ℚ q p b), ?_, ?_, fun S hS => ?_⟩
  · refine (isVanishingOn_iff_comp_singularSimplexMap _).2 fun τ => ?_
    have h := singularCochainMap_extendByZero_comp (ContinuousMap.id (band β))
      (singularCochainMap ℚ ℚ q p b)
    rw [ContinuousMap.comp_id] at h
    have h' := congrFun (singularCochainMap_singularCoboundary ℚ ℚ q (subsetInclusion (band β))
      (extendByZero (band β) (singularCochainMap ℚ ℚ q p b))) τ
    rw [h] at h'
    exact h'.trans (congrFun ((congrArg (singularCoboundary ℚ (band β) ℚ q)
      (funext fun σ => rfl)).trans hdp) τ)
  · have hcomp : negIncl β = (subsetInclusion (band β)).comp (e : C(NegPart V, band β)) := rfl
    rw [hcomp, singularCochainMap_extendByZero_comp]
    funext σ
    change b _ = b _
    congr 1
    refine SingularSimplex.ext_toMap fun t => ?_
    change negProj (e.symm (e (SingularSimplex.toMap σ t))) = negProj (SingularSimplex.toMap σ t)
    rw [e.symm_apply_apply]
  · intro σ hσ
    by_cases h : ∀ t, SingularSimplex.toMap σ t ∈ band β
    · rw [extendByZero_apply_of_mem _ σ h]
      refine hS _ fun t ht => hσ t ⟨h t, ?_⟩
      refine ⟨(e.symm (SingularSimplex.toMap (restrictSimplex σ h) t)).1, ⟨mem_univ _, ht⟩, ?_⟩
      exact congrArg Subtype.val (e.apply_symm_apply (SingularSimplex.toMap (restrictSimplex σ h) t))
    · exact dif_neg h

variable [T2Space M] [T2Space V] [CompactSpace V] {n k : ℕ}
  {O : singularChain V n → V → Prop} {O' : singularChain M (n + 1) → M → Prop}

omit [T2Space M] [T2Space V] [CompactSpace V] in
include hβ in
/-- The boundary of a fundamental chain of the complement of the band is carried by a chain of
the negative half, a cycle. -/
theorem exists_cycle {z : singularChain M (n + 1)}
    (hz : IsOrientedFundamentalChain O' (band β)ᶜ z) :
    ∃ c : singularChain (NegPart V) n, singularChainBoundary (NegPart V) n c = 0 ∧
      singularChainPush n (negIncl β) c = singularChainBoundary M (n + 1) z := by
  have h : singularChainBoundary M (n + 1) z ∈ singularChainsIn M (band β) n := by
    have := hz.1
    rwa [compl_compl] at this
  have hr : range (negIncl β) = band β := by
    ext x
    exact ⟨fun ⟨p, hp⟩ => ⟨p.1, p.2, hp⟩, fun ⟨p, hp, hpx⟩ => ⟨⟨p, hp⟩, hpx⟩⟩
  have hemb : IsEmbedding (negIncl β) := hβ.isEmbedding.comp IsEmbedding.subtypeVal
  rw [← hr] at h
  obtain ⟨c, hc⟩ := exists_singularChainPush_eq_of_isEmbedding hemb h
  refine ⟨c, singularChainPush_injective _ hemb.injective ?_, hc⟩
  rw [← singularChainBoundary_singularChainPush, hc, map_zero]
  exact singularChainBoundary_singularChainBoundary_succ _ _

omit [T2Space M] [T2Space V] [CompactSpace V] in
/-- In the band the inclusion is homotopic to the projection followed by a slice. -/
theorem linearCombination_push_negIncl {m : ℕ} {φ : singularCochain M ℚ m}
    (hφ : φ ∈ cocyclesOn (band β) m) {c : singularChain (NegPart V) m}
    (hc : singularChainBoundary (NegPart V) m c = 0) :
    Finsupp.linearCombination ℤ φ (singularChainPush m ((slice β (-1)).comp negProj) c) =
      Finsupp.linearCombination ℤ φ (singularChainPush m (negIncl β) c) := by
  let H : C(unitInterval × NegPart V, M) := β.comp
    ⟨fun p => ((1 - (p.1 : ℝ)) * p.2.1.1 + (p.1 : ℝ) * (-1), p.2.1.2), by fun_prop⟩
  have hH : ∀ p, H p ∈ band β := fun p => by
    refine mem_image_of_mem β ⟨?_, mem_univ _⟩
    have h1 : p.2.1.1 < 0 := p.2.2.1
    have h2 := p.1.2.1
    have h3 := p.1.2.2
    show (1 - (p.1 : ℝ)) * p.2.1.1 + (p.1 : ℝ) * (-1) < 0
    rcases h2.eq_or_lt with h4 | h4
    · rw [← h4]
      linarith
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h3) h1.le]
  have h0 : homotopySlice H 0 = negIncl β := ContinuousMap.ext fun p => by
    change β ((1 - ((0 : unitInterval) : ℝ)) * p.1.1 + ((0 : unitInterval) : ℝ) * (-1), p.1.2) = β p.1
    simp
  have h1 : homotopySlice H 1 = (slice β (-1)).comp negProj := ContinuousMap.ext fun p => by
    change β ((1 - ((1 : unitInterval) : ℝ)) * p.1.1 + ((1 : unitInterval) : ℝ) * (-1), p.1.2) =
      β (-1, p.1.2)
    simp
  rw [← h0, ← h1]
  exact linearCombination_singularChainPush_eq_of_homotopy H hH hφ hc

omit [T2Space M] [T2Space V] [CompactSpace V] in
/-- A spread cochain restricts on the slices of negative height to the cochain it spreads. -/
theorem singularCochainMap_slice_of_spread {q : ℕ} {χ : singularCochain M ℚ q}
    {b : singularCochain V ℚ q}
    (hχ : singularCochainMap ℚ ℚ q (negIncl β) χ = singularCochainMap ℚ ℚ q negProj b) {t : ℝ}
    (ht : t < 0) : singularCochainMap ℚ ℚ q (slice β t) χ = b := by
  funext σ
  let g : C(V, NegPart V) := ⟨fun v => ⟨(t, v), ht, mem_univ v⟩, by fun_prop⟩
  exact congrFun hχ (singularSimplexMap q g σ)

omit [T2Space M] [T2Space V] [CompactSpace V] in
include hβ in
/-- A class of `V` whose spreading has a coboundary with the class zero in the cohomology with
compact support of `M` extends over `M`. -/
theorem mem_restrictionClasses_of_coboundary
    (hclosed : ∀ a : ℝ, IsClosed (β '' (Iic a ×ˢ univ))) {q : ℕ}
    {b : singularCochain V ℚ q} (hb : b ∈ singularCocyclesB ℚ V ℚ q) {χ η : singularCochain M ℚ q}
    (hχ : singularCochainMap ℚ ℚ q (negIncl β) χ = singularCochainMap ℚ ℚ q negProj b)
    (hη : η ∈ compactSupportCochains univ q)
    (hd : singularCoboundary ℚ M ℚ q (χ - η) = 0) :
    cocycleClass hb ∈ restrictionClasses β q := by
  obtain ⟨C, hC, -, hηC⟩ := hη
  -- a height below the support
  obtain ⟨t, ht, htC⟩ : ∃ t : ℝ, t < 0 ∧ ∀ v, β (t, v) ∉ C := by
    have hcpt : IsCompact (β ⁻¹' (C ∩ β '' (Iic (-1) ×ˢ univ))) :=
      hβ.isInducing.isCompact_preimage' (hC.inter_right (hclosed _))
        (inter_subset_right.trans (image_subset_range _ _))
    obtain ⟨r, hr⟩ := (hcpt.image continuous_fst).bddBelow
    refine ⟨min r (-1) - 1, by linarith [min_le_right r (-1 : ℝ)], fun v hv => ?_⟩
    have hle : min r (-1) - 1 ∈ Iic (-1 : ℝ) := by
      show min r (-1) - 1 ≤ -1
      linarith [min_le_right r (-1 : ℝ)]
    have hr' := hr ⟨(min r (-1) - 1, v), ⟨hv, ⟨(min r (-1) - 1, v), ⟨hle, mem_univ v⟩, rfl⟩⟩, rfl⟩
    linarith [min_le_left r (-1 : ℝ)]
  refine ⟨cocycleClass (φ := χ - η) hd, ?_⟩
  unfold cocycleClass
  rw [singularCohomologyB.map_mk]
  refine (Submodule.Quotient.eq _).2 ?_
  change singularCochainMap ℚ ℚ q (slice β (-1)) (χ - η) - b ∈ singularCoboundariesB ℚ V ℚ q
  rw [← coboundariesOn_univ]
  refine mem_coboundariesOn_of_forall_linearCombination_eq_zero fun c _ hc => ?_
  rw [linearCombination_sub_cochain, linearCombination_singularCochainMap_eq, sub_eq_zero]
  have hkey : singularCochainMap ℚ ℚ q (slice β t) (χ - η) = b := by
    rw [map_sub, singularCochainMap_slice_of_spread hχ ht, sub_eq_self]
    funext σ
    exact hηC _ fun s => htC _
  let H : C(unitInterval × V, M) := β.comp
    ⟨fun p => ((1 - (p.1 : ℝ)) * t + (p.1 : ℝ) * (-1), p.2), by fun_prop⟩
  have h0 : homotopySlice H 0 = slice β t := ContinuousMap.ext fun v => by
    change β ((1 - ((0 : unitInterval) : ℝ)) * t + ((0 : unitInterval) : ℝ) * (-1), v) = β (t, v)
    simp
  have h1 : homotopySlice H 1 = slice β (-1) := ContinuousMap.ext fun v => by
    change β ((1 - ((1 : unitInterval) : ℝ)) * t + ((1 : unitInterval) : ℝ) * (-1), v) = β (-1, v)
    simp
  have hd' : χ - η ∈ cocyclesOn (univ : Set M) q := by
    rw [mem_cocyclesOn, hd]
    exact isVanishingOn_zero _ _
  rw [← h1, linearCombination_singularChainPush_eq_of_homotopy H (fun p => mem_univ _) hd' hc, h0,
    ← linearCombination_singularCochainMap_eq (R := ℚ), hkey]

omit [T2Space M] [T2Space V] [CompactSpace V] in
/-- The value of a spread cochain times a cocycle of `M` on the coboundary side. -/
theorem linearCombination_cup_spread {p q : ℕ} (hpq : n = p + q) {a : singularCochain M ℚ p}
    (ha : singularCoboundary ℚ M ℚ p a = 0) {b : singularCochain V ℚ q}
    (hb : b ∈ singularCocyclesB ℚ V ℚ q) {χ : singularCochain M ℚ q}
    (hχ : singularCochainMap ℚ ℚ q (negIncl β) χ = singularCochainMap ℚ ℚ q negProj b)
    {c : singularChain (NegPart V) n} (hc : singularChainBoundary (NegPart V) n c = 0) :
    Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) p q n a χ)
        (singularChainPush n (negIncl β) c) =
      Finsupp.linearCombination ℤ
        (cochainCupAux (LinearMap.mul ℚ ℚ) p q n (singularCochainMap ℚ ℚ p (slice β (-1)) a) b)
        (singularChainPush n negProj c) := by
  rw [← linearCombination_singularCochainMap_eq (R := ℚ), singularCochainMap_cochainCupAux, hχ,
    ← linearCombination_singularCochainMap_eq (R := ℚ) n negProj, singularCochainMap_cochainCupAux,
    ← sub_eq_zero, ← linearCombination_sub_cochain, ← LinearMap.sub_apply, ← map_sub]
  refine linearCombination_eq_zero_of_mem_coboundariesOn ?_
    ((mem_singularChainsIn_iff c).2 fun _ _ _ => mem_univ _) hc
  rw [coboundariesOn_univ]
  refine cochainCupAux_mem_singularCoboundaries_left _ ?_ ?_ n hpq
  · rw [← coboundariesOn_univ]
    refine mem_coboundariesOn_of_forall_linearCombination_eq_zero fun d _ hd => ?_
    rw [linearCombination_sub_cochain, linearCombination_singularCochainMap_eq,
      linearCombination_singularCochainMap_eq, linearCombination_singularCochainMap_eq,
      ← singularChainPush_comp, sub_eq_zero]
    refine (linearCombination_push_negIncl ?_ hd).symm
    rw [mem_cocyclesOn, ha]
    exact isVanishingOn_zero _ _
  · rw [singularCocyclesB, LinearMap.mem_ker, ← singularCochainMap_singularCoboundary,
      LinearMap.mem_ker.1 hb, map_zero]

omit [T2Space V] [CompactSpace V] in
/-- A locally constant factor as the indicator of a clopen set. -/
theorem isLocallyConstant_indicator {D : Set V} (hD : IsClopen D) :
    IsLocallyConstant (D.indicator fun _ => (1 : ℚ)) := by
  refine (IsLocallyConstant.iff_exists_open _).2 fun x => ?_
  by_cases hx : x ∈ D
  · exact ⟨D, hD.isOpen, hx, fun y hy => by rw [indicator_of_mem hy, indicator_of_mem hx]⟩
  · exact ⟨Dᶜ, hD.compl.isOpen, hx, fun y hy => by
      rw [indicator_of_notMem hy, indicator_of_notMem hx]⟩

include hβ in
/-- Over a connected open closed part of the end, the boundary of a fundamental chain is not
killed by every cocycle of `V` supported there. -/
theorem exists_value_ne_zero (hO : IsOrientation O) (hO' : IsOrientation O') (hn : n ≠ 0)
    (hclosed : ∀ a : ℝ, IsClosed (β '' (Iic a ×ˢ univ)))
    (hcpt : IsCompact (band β)ᶜ) {z : singularChain M (n + 1)}
    (hz : IsOrientedFundamentalChain O' (band β)ᶜ z) {c : singularChain (NegPart V) n}
    (hc : singularChainBoundary (NegPart V) n c = 0)
    (hcz : singularChainPush n (negIncl β) c = singularChainBoundary M (n + 1) z) {D : Set V}
    (hD : IsClopen D) (hDc : IsPathConnected D) :
    ∃ b ∈ singularCocyclesB ℚ V ℚ n, IsVanishingOn b Dᶜ ∧
      Finsupp.linearCombination ℤ b (singularChainPush n negProj c) ≠ 0 := by
  classical
  set f : V → ℚ := D.indicator fun _ => 1 with hf
  have hfl : IsLocallyConstant f := isLocallyConstant_indicator hD
  obtain ⟨z₀, hz₀⟩ := exists_isOrientedFundamentalChain hO (isCompact_univ (X := V))
  have hvV : ∀ {m : ℕ} (φ : singularCochain V ℚ m), IsVanishingOn φ (univ : Set V)ᶜ := fun φ => by
    rw [compl_univ]
    exact fun σ hσ => (hσ (stdSimplex.vertex 0)).elim
  -- the indicator pairs with some cocycle
  let e : singularCochain V ℚ 0 := fun σ => f (SingularSimplex.toMap σ (stdSimplex.vertex 0))
  have hec : e ∈ cocyclesOn (univ : Set V) 0 := fun σ _ => by
    rw [singularCoboundary_zero_apply, sub_eq_zero]
    simp only [e, SingularSimplex.toMap_δ_apply]
    exact eq_of_toMap hfl σ _ _
  have hfv : ∀ x, e (SingularSimplex.vertexAt x) = f x := fun x => by
    simp only [e, SingularSimplex.vertexAt, SingularSimplex.toMap_ofMap, ContinuousMap.const_apply]
  obtain ⟨φ, hφ, hne⟩ : ∃ φ ∈ compactSupportCocycles (univ : Set V) n,
      Oriented.cupPairing O univ e φ ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 := (Oriented.isPoincareDualityOn_univ hO hn).mem_coboundariesOn hec fun q hq φ hφ => by
      obtain rfl : q = n := by omega
      exact hall φ hφ
    obtain ⟨v, hv⟩ := hDc.nonempty
    have h1 := mem_coboundariesOn_zero.1 h0 (SingularSimplex.vertexAt v) fun _ => mem_univ _
    rw [hfv, hf, indicator_of_mem hv] at h1
    exact one_ne_zero h1
  have hφ' : φ ∈ singularCocyclesB ℚ V ℚ n := hφ.2
  have hb : scaleCochain f φ ∈ singularCocyclesB ℚ V ℚ n :=
    scaleCochain_mem_singularCocycles hfl hφ'
  have hbD : IsVanishingOn (scaleCochain f φ) Dᶜ := fun σ hσ => by
    rw [scaleCochain, hf, indicator_of_notMem (hσ _), zero_mul]
  refine ⟨scaleCochain f φ, hb, hbD, fun hzero => hne ?_⟩
  rw [Oriented.cupPairing_eq hO isOpen_univ (Nat.zero_add n) hec hφ.2 isCompact_univ subset_rfl
    (hvV φ) ((mem_singularChainsIn_iff z₀).2 fun _ _ _ => mem_univ _) hz₀, cochainCupAux_zero_left,
    funext hfv]
  -- it suffices that the cocycle of the component be a coboundary
  set b := scaleCochain f φ
  suffices hbB : b ∈ coboundariesOn (univ : Set V) n from
    linearCombination_eq_zero_of_mem_coboundariesOn hbB
      ((mem_singularChainsIn_iff z₀).2 fun _ _ _ => mem_univ _)
      (eq_zero_of_mem_singularChainsIn_of_disjoint (by simp) hz₀.1 hz₀.1)
  obtain ⟨χ, hχd, hχ, hχS⟩ := exists_spread hβ hb
  have hband := isOpen_band hβ
  -- the open set above height one and off the component
  have hDcl : IsClosed (β '' (Iic 1 ×ˢ D)) := by
    have : β '' (Iic 1 ×ˢ D) = β '' (Iic 1 ×ˢ univ) ∩ (β '' (univ ×ˢ Dᶜ))ᶜ := by
      ext x
      constructor
      · rintro ⟨⟨t, v⟩, ⟨ht, hv⟩, rfl⟩
        refine ⟨⟨(t, v), ⟨ht, mem_univ v⟩, rfl⟩, ?_⟩
        rintro ⟨⟨t', v'⟩, ⟨-, hv'⟩, he⟩
        exact hv' ((Prod.ext_iff.1 (hβ.injective he)).2 ▸ hv)
      · rintro ⟨⟨⟨t, v⟩, ⟨ht, -⟩, rfl⟩, hx⟩
        exact ⟨(t, v), ⟨ht, by_contra fun hv => hx ⟨(t, v), ⟨mem_univ t, hv⟩, rfl⟩⟩, rfl⟩
    rw [this]
    exact (hclosed 1).inter
      (hβ.isOpenMap _ (isOpen_univ.prod hD.compl.isOpen)).isClosed_compl
  set U' : Set M := (β '' (Iic 1 ×ˢ D))ᶜ with hU'
  have hχU' : IsVanishingOn χ U' := by
    refine (hχS D hbD).mono (compl_subset_compl.2 ?_)
    rintro _ ⟨⟨⟨t, v⟩, ⟨ht, -⟩, rfl⟩, ⟨t', v'⟩, ⟨-, hv'⟩, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hβ.injective he)
    exact ⟨(t', v'), ⟨show t' ≤ 1 from le_of_lt (lt_trans ht zero_lt_one), hv'⟩, rfl⟩
  obtain ⟨Ψ, hΨd, hΨb, hΨU'⟩ := exists_isVanishingOn_coboundary_union (R := ℚ) hband
    hDcl.isOpen_compl χ hχd (hχU'.singularCoboundary ℚ)
  set W : Set M := β '' (univ ×ˢ D) with hW
  have hWo : IsOpen W := hβ.isOpenMap _ (isOpen_univ.prod hD.isOpen)
  have hΨc : singularCoboundary ℚ M ℚ n Ψ ∈ compactSupportCocycles W (n + 1) := by
    refine ⟨⟨(band β)ᶜ ∩ β '' (Iic 1 ×ˢ D), hcpt.inter_right hDcl, ?_, ?_⟩,
      singularCoboundary_sq_apply ℚ M ℚ n Ψ⟩
    · rintro _ ⟨-, q, hq, rfl⟩
      exact ⟨q, ⟨mem_univ _, hq.2⟩, rfl⟩
    · rw [compl_inter, compl_compl]
      exact hΨd
  -- its value on the fundamental chain
  have hval : Finsupp.linearCombination ℤ (singularCoboundary ℚ M ℚ n Ψ) z = 0 := by
    rw [linearCombination_singularCoboundary_eq (R := ℚ) n Ψ z, ← hcz,
      ← linearCombination_singularCochainMap_eq (R := ℚ)]
    have h1 : singularCochainMap ℚ ℚ n (negIncl β) Ψ = singularCochainMap ℚ ℚ n negProj b := by
      rw [← hχ, ← sub_eq_zero, ← map_sub]
      funext σ
      exact hΨb _ fun t => ⟨_, (SingularSimplex.toMap σ t).2, rfl⟩
    rw [h1, linearCombination_singularCochainMap_eq]
    exact hzero
  -- duality on the product of the line with the component
  have hWc : IsPathConnected W :=
    (isPathConnected_univ.prod hDc).image β.continuous
  have hcs : singularCoboundary ℚ M ℚ n Ψ ∈ compactSupportCoboundaries W (n + 1) := by
    by_contra hnot
    obtain ⟨l, hl, hlv⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
    obtain ⟨ψ, hψ, hψl⟩ :=
      (Oriented.isPoincareDualityOn_of_isOpen hO' (Nat.succ_ne_zero n) hWo).exists_cupPairing_eq
        (j := 0) (Nat.zero_add (n + 1)) l fun φ hφ => by
          rw [LinearMap.mem_ker, ← Submodule.mem_bot (R := ℚ), ← hlv]
          exact Submodule.mem_map_of_mem hφ
    refine hl ((hψl _ hΨc).symm.trans ?_)
    -- a cocycle of degree zero is constant on the connected set
    obtain ⟨x₀, hx₀⟩ := hWc.nonempty
    set r := ψ (SingularSimplex.vertexAt x₀)
    have hconst : ψ - (fun _ => r) ∈ coboundariesOn W 0 := by
      refine mem_coboundariesOn_zero.2 fun σ hσ => ?_
      obtain ⟨x, rfl⟩ := SingularSimplex.exists_vertexAt σ
      have hx : x ∈ W := by
        have h' := hσ default
        rwa [SingularSimplex.vertexAt, SingularSimplex.toMap_ofMap] at h'
      have hj := hWc.joinedIn _ hx₀ _ hx
      have h0 := mem_cocyclesOn.1 hψ (SingularSimplex.ofPath hj.somePath) fun t => by
        rw [SingularSimplex.toMap_ofPath]
        exact hj.somePath_mem _
      rw [singularCoboundary_zero_ofPath] at h0
      exact h0
    have hk := Oriented.cupPairing_eq_zero_of_mem_coboundariesOn hO' hWo (Nat.zero_add (n + 1))
      hconst hΨc
    rw [Oriented.cupPairing_sub_left hO' hWo (Nat.zero_add (n + 1)) hψ (const_mem_cocyclesOn W r)
      hΨc, sub_eq_zero] at hk
    rw [hk, Oriented.cupPairing_eq_of_subset hO' (Nat.zero_add (n + 1)) hWo isOpen_univ
      (subset_univ W) (const_mem_cocyclesOn univ r) hΨc,
      Oriented.cupPairing_const hO' isOpen_univ r hΨc.2 hcpt (subset_univ _)
        (by rw [compl_compl]; exact hΨd.mono subset_union_left)
        ((mem_singularChainsIn_iff z).2 fun _ _ _ => mem_univ _) hz, hval, mul_zero]
  obtain ⟨η, ⟨C, hC, hCW, hηC⟩, hη⟩ := mem_compactSupportCoboundaries_succ.1 hcs
  -- two slices which miss the support
  have hpre : IsCompact (β ⁻¹' C) :=
    hβ.isInducing.isCompact_preimage' hC (hCW.trans (image_subset_range _ _))
  obtain ⟨r₀, hr₀⟩ := (hpre.image continuous_fst).bddBelow
  obtain ⟨r₁, hr₁⟩ := (hpre.image continuous_fst).bddAbove
  set t₀ : ℝ := min r₀ 0 - 1
  set t₁ : ℝ := max r₁ 1 + 1
  have ht₀ : t₀ < 0 := by linarith [min_le_right r₀ (0 : ℝ)]
  have h₀C : ∀ v, β (t₀, v) ∉ C := fun v hv => by
    have := hr₀ ⟨(t₀, v), hv, rfl⟩
    linarith [min_le_left r₀ (0 : ℝ)]
  have h₁C : ∀ v, β (t₁, v) ∉ C := fun v hv => by
    have := hr₁ ⟨(t₁, v), hv, rfl⟩
    linarith [le_max_left r₁ (1 : ℝ)]
  have hd' : Ψ - η ∈ cocyclesOn (univ : Set M) n := by
    rw [mem_cocyclesOn, map_sub, hη, sub_self]
    exact isVanishingOn_zero _ _
  refine mem_coboundariesOn_of_forall_linearCombination_eq_zero fun d _ hd => ?_
  have hlow : singularCochainMap ℚ ℚ n (slice β t₀) (Ψ - η) = b := by
    rw [← singularCochainMap_slice_of_spread hχ ht₀, ← sub_eq_zero, ← map_sub]
    funext σ
    have h1 : (Ψ - χ) (singularSimplexMap n (slice β t₀) σ) = 0 :=
      hΨb _ fun s => ⟨(t₀, SingularSimplex.toMap σ s), ⟨ht₀, mem_univ _⟩, rfl⟩
    have h2 : η (singularSimplexMap n (slice β t₀) σ) = 0 := hηC _ fun s => h₀C _
    show (Ψ - η - χ) (singularSimplexMap n (slice β t₀) σ) = 0
    simp only [Pi.sub_apply] at h1 ⊢
    linarith
  have hhigh : singularCochainMap ℚ ℚ n (slice β t₁) (Ψ - η) = 0 := by
    funext σ
    have hmem : ∀ v, β (t₁, v) ∈ U' := fun v => by
      rintro ⟨⟨t, w⟩, ⟨ht, -⟩, he⟩
      have h := (Prod.ext_iff.1 (hβ.injective he)).1
      have : t ≤ 1 := ht
      linarith [le_max_right r₁ (1 : ℝ)]
    have h1 : (Ψ - χ) (singularSimplexMap n (slice β t₁) σ) = 0 := hΨU' _ fun s => hmem _
    have h2 : η (singularSimplexMap n (slice β t₁) σ) = 0 := hηC _ fun s => h₁C _
    have h3 : χ (singularSimplexMap n (slice β t₁) σ) = 0 := hχU' _ fun s => hmem _
    show (Ψ - η) (singularSimplexMap n (slice β t₁) σ) = 0
    simp only [Pi.sub_apply] at h1 ⊢
    linarith
  let H : C(unitInterval × V, M) := β.comp
    ⟨fun p => ((1 - (p.1 : ℝ)) * t₀ + (p.1 : ℝ) * t₁, p.2), by fun_prop⟩
  have h0 : homotopySlice H 0 = slice β t₀ := ContinuousMap.ext fun v => by
    change β ((1 - ((0 : unitInterval) : ℝ)) * t₀ + ((0 : unitInterval) : ℝ) * t₁, v) = β (t₀, v)
    simp
  have h1 : homotopySlice H 1 = slice β t₁ := ContinuousMap.ext fun v => by
    change β ((1 - ((1 : unitInterval) : ℝ)) * t₀ + ((1 : unitInterval) : ℝ) * t₁, v) = β (t₁, v)
    simp
  rw [← hlow, linearCombination_singularCochainMap_eq, ← h0,
    ← linearCombination_singularChainPush_eq_of_homotopy H (fun p => mem_univ _) hd' hd, h1,
    ← linearCombination_singularCochainMap_eq (R := ℚ), hhigh, linearCombination_zero_cochain]

include hβ in
/-- The boundary of a fundamental chain of `M` represents a nowhere zero locally constant multiple
of the fundamental class of `V`. -/
theorem exists_factor (hO : IsOrientation O) (hO' : IsOrientation O') (hn : n ≠ 0)
    (hclosed : ∀ a : ℝ, IsClosed (β '' (Iic a ×ˢ univ))) (hcpt : IsCompact (band β)ᶜ)
    {z : singularChain M (n + 1)} (hz : IsOrientedFundamentalChain O' (band β)ᶜ z)
    {c : singularChain (NegPart V) n} (hc : singularChainBoundary (NegPart V) n c = 0)
    (hcz : singularChainPush n (negIncl β) c = singularChainBoundary M (n + 1) z) :
    ∃ μ : V → ℚ, IsLocallyConstant μ ∧ (∀ v, μ v ≠ 0) ∧
      ∀ φ ∈ singularCocyclesB ℚ V ℚ n, ∀ z₀ : singularChain V n,
        IsOrientedFundamentalChain O univ z₀ →
          Finsupp.linearCombination ℤ φ (singularChainPush n negProj c) =
            Finsupp.linearCombination ℤ (scaleCochain μ φ) z₀ := by
  have hM : ∀ x : V, ∃ e : OpenPartialHomeomorph V (EuclideanSpace ℝ (Fin n)), x ∈ e.source :=
    fun x => let ⟨e, he, _⟩ := hO x; ⟨e, he⟩
  have := locallyPathConnectedSpace_of_forall_exists_chart hM
  set d := singularChainPush n negProj c with hd
  have hdd : singularChainBoundary V n d = 0 := by
    rw [hd, singularChainBoundary_singularChainPush, hc, map_zero]
  let l : singularCochain V ℚ n →ₗ[ℚ] ℚ :=
    { toFun := fun φ => Finsupp.linearCombination ℤ φ d
      map_add' := fun φ ψ => linearCombination_add_cochain φ ψ d
      map_smul' := fun r φ => linearCombination_smul_cochain r φ d }
  obtain ⟨ψ, hψ, hψl⟩ := (Oriented.isPoincareDualityOn_univ hO hn).exists_cupPairing_eq
    (j := 0) (Nat.zero_add n) l fun φ hφ => by
      refine LinearMap.mem_ker.2 (linearCombination_eq_zero_of_mem_coboundariesOn ?_
        ((mem_singularChainsIn_iff d).2 fun _ _ _ => mem_univ _) hdd)
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨η, -, rfl⟩ := mem_compactSupportCoboundaries_succ.1 hφ
      exact singularCoboundary_mem_coboundariesOn _ η
  set μ : V → ℚ := fun x => ψ (SingularSimplex.vertexAt x)
  have hψ' : ψ ∈ singularCocyclesB ℚ V ℚ 0 := by rwa [← cocyclesOn_univ]
  have hμ : IsLocallyConstant μ := isLocallyConstant_of_mem_singularCocycles hψ'
  have hkey : ∀ φ ∈ singularCocyclesB ℚ V ℚ n, ∀ z₀ : singularChain V n,
      IsOrientedFundamentalChain O univ z₀ →
        Finsupp.linearCombination ℤ φ d = Finsupp.linearCombination ℤ (scaleCochain μ φ) z₀ := by
    intro φ hφ z₀ hz₀
    rw [← cochainCupAux_zero_left]
    refine (hψl φ (mem_compactSupportCocycles_univ hφ)).symm.trans
      (Oriented.cupPairing_eq hO isOpen_univ (Nat.zero_add n) hψ hφ isCompact_univ subset_rfl ?_
        ((mem_singularChainsIn_iff z₀).2 fun _ _ _ => mem_univ _) hz₀)
    rw [compl_univ]
    exact fun σ hσ => (hσ (stdSimplex.vertex 0)).elim
  refine ⟨μ, hμ, fun v hv => ?_, hkey⟩
  have hD : IsClopen (pathComponent v) := IsClopen.pathComponent v
  obtain ⟨b, hb, hbD, hne⟩ := exists_value_ne_zero hβ hO hO' hn hclosed hcpt hz hc hcz hD
    isPathConnected_pathComponent
  obtain ⟨z₀, hz₀⟩ := exists_isOrientedFundamentalChain hO (isCompact_univ (X := V))
  refine hne ((hkey b hb z₀ hz₀).trans ?_)
  have h0 : scaleCochain μ b = 0 := funext fun σ => by
    show μ _ * b σ = 0
    by_cases hσ : SingularSimplex.toMap σ (stdSimplex.vertex 0) ∈ pathComponent v
    · have h1 : μ (SingularSimplex.toMap σ (stdSimplex.vertex 0)) = μ v :=
        hμ.apply_eq_of_isPreconnected isPathConnected_pathComponent.isConnected.isPreconnected hσ
          (mem_pathComponent_self v)
      rw [h1, hv, zero_mul]
    · have hc' : ∀ t, SingularSimplex.toMap σ t ∈ (pathComponent v)ᶜ := fun t ht => hσ (by
        have : PreconnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
          Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (n + 1))).isPreconnected
        exact (isPreconnected_range (SingularSimplex.toMap σ).continuous).subset_isClopen hD
          ⟨_, ⟨t, rfl⟩, ht⟩ ⟨_, rfl⟩)
      rw [hbD σ hc', mul_zero]
  rw [h0, linearCombination_zero_cochain]

end End

end FurtherProofs.DInvariant.AlgebraicTopology
