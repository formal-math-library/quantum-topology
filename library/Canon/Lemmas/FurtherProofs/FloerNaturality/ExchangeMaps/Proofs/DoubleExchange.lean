/-
Lemmas only: composites of two exchanges of the upper circles.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.GuardedExchange
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.MarkedExchange
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.TwoTorsionCorners
import Canon.Lemmas.FurtherProofs.FloerNaturality.Labels.Proofs.LabelSystems

/-!
# Two exchanges

Let the circles of a handlebody be exchanged for those of a second one, and these for those of a
third one, so that each of the second circles is one of the first or of the third ones.  When the
product of the two top generators is a top generator, the composite of the two exchanges is
homotopic to the exchange of the first circles for the third ones.

## Main definitions

* `FurtherProofs.FloerNaturality.IsDoubleExchange`: lower families and upper ones of three
  handlebodies.
* `FurtherProofs.FloerNaturality.HasDoubleExchangeSpan`: the windings along the circles.

## Main results

* `FurtherProofs.FloerNaturality.hasCornerLoops_both`: triangles with two torsion corners.
* `FurtherProofs.FloerNaturality.IsDoubleExchange.comp`: the composite.
* `FurtherProofs.FloerNaturality.IsGuardedFamily.isDoubleExchange`: guarded families.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis Bruschlinsky
open FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (discs)
open FloerTheory (mem_offCurves_of_notMem)
open FloerTheory.AbsoluteGrading (circleMap exists_isDualClass)
open FloerAnalysis.FlavourLevels (restrictCoeff)
open FurtherProofs.NeckTriangles (HasCornerLoops)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

section Loops

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N} {B : AddSubgroup (D.Surface → ℤ)}
  {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}

/-- **Torsion corners at both ends of the middle family**, between families with different spans. -/
theorem hasCornerLoops_both (hk : D.k = 1) (m : Fin D.k) (hij : i ≠ j) (hjl : j ≠ l)
    (hil : i ≠ l) (hB : blockDomains D {i, j} ⊔ blockDomains D {j, l} ≤ B)
    (hx : IsTorsionGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) x)
    (hy : IsTorsionGenerator (range ∘ D.curve j) (range ∘ D.curve l) (D.w m) y)
    (h : familySpan D j ≤ familySpan D j ⊓ familySpan D i ⊔ familySpan D j ⊓ familySpan D l) :
    HasCornerLoops B x y v := by
  refine hasCornerLoops_of_splice hij hjl hil fun p _ ψ => ?_
  obtain ⟨A, ⟨hAj, hAi⟩, A', ⟨-, hAl⟩, hA⟩ := Submodule.mem_sup.1 (h (familyWinding_mem j p))
  obtain ⟨r, rfl⟩ := mem_familySpan_iff.1 hAj
  obtain ⟨q, hq⟩ := mem_familySpan_iff.1 (neg_mem hAi)
  obtain ⟨q', hq'⟩ := mem_familySpan_iff.1 (neg_mem hAl)
  have hs : familyWinding D j (p - r) = A' := by rw [familyWinding_sub, ← hA, add_sub_cancel_left]
  obtain ⟨π, e, hν, he, -, hπ⟩ := exists_exchangedLoop hk m hij hx (p := q) (q := r)
    (by rw [hq, neg_add_cancel])
  obtain ⟨π', e', hν', he', hπ', -⟩ := exists_exchangedLoop hk m hjl hy (p := p - r) (q := q')
    (by rw [hs, hq', add_neg_cancel])
  have hc := D.isCurveFamily_curve
  refine ⟨spliceFirst π (spliceSecond π' ψ), e (D.w m) + e' (D.w m), e + e', ?_, fun μ hμ => ?_,
    fun f hf w h₁ h₂ h₃ => ?_, fun k t h₁ h₂ => ?_⟩
  · convert hB (AddSubgroup.add_mem_sup
      (sub_const_mem_blockDomains hk m hij (Or.inl rfl) (Or.inr rfl) he)
      (sub_const_mem_blockDomains hk m hjl (Or.inl rfl) (Or.inr rfl) he')) using 1
    funext w
    simp only [Pi.add_apply]
    ring
  · rw [show 2 * (e (D.w m) + e' (D.w m)) + μ = 2 * e (D.w m) + (2 * e' (D.w m) + μ) by ring]
    exact Polygon.isTriangleIndex_spliceFirst (hc i) (hc j) (hc l) (D.pair i j hij).crosses
      (D.pair j l hjl).crosses (D.pair i l hil).crosses hν
      (Polygon.isTriangleIndex_spliceSecond (hc i) (hc j) (hc l) (D.pair i j hij).crosses
        (D.pair j l hjl).crosses (D.pair i l hil).crosses hν' hμ)
  · rw [add_assoc, Pi.add_apply]
    exact isTriangleMultiplicity_spliceFirst (a := range ∘ D.curve i) (b := range ∘ D.curve j)
      (c := range ∘ D.curve l) h₁ h₂ h₃ ((he w (mem_offCurves_of_notMem h₁ h₂) _).2 rfl)
      (isTriangleMultiplicity_spliceSecond (a := range ∘ D.curve i) (b := range ∘ D.curve j)
        (c := range ∘ D.curve l) h₁ h₂ h₃ ((he' w (mem_offCurves_of_notMem h₂ h₃) _).2 rfl)
        (hf w h₁ h₂ h₃))
  · have := (hπ k t h₁).add (hπ' k t h₂)
    rwa [Pi.sub_apply, add_sub_cancel] at this

end Loops

section Composition

variable {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {f : Flavour} {T T' T'' T''' : Set (Fin N)}
  {S : ∀ a b : Fin N, Set (D.Generator a b)} {i j l o : Fin N}

/-- The families in `T` are lower circles, and those in `T'`, `T''` and `T'''` are upper circles of
three handlebodies, any two of which make an exchange.  Windings along the second upper circles are
sums of such along the first and along the third ones, and what is common to the latter is common to
all three. -/
structure IsDoubleExchange (D : MultiDiagram N) (m : Fin D.k) (f : Flavour)
    (T T' T'' T''' : Set (Fin N)) (S : ∀ a b : Fin N, Set (D.Generator a b)) : Prop where
  /-- The first exchange. -/
  fst : IsExchangeSetting D m f T T' T'' S
  /-- The second exchange. -/
  snd : IsExchangeSetting D m f T T'' T''' S
  /-- Both exchanges. -/
  both : IsExchangeSetting D m f T T' T''' S
  /-- The windings along the second upper circles. -/
  middle : ∀ j ∈ T', ∀ l ∈ T'', ∀ o ∈ T''', familySpan D l ≤
    familySpan D l ⊓ familySpan D j ⊔ familySpan D l ⊓ familySpan D o
  /-- The windings along the first and the third upper circles. -/
  ends : ∀ j ∈ T', ∀ l ∈ T'', ∀ o ∈ T''', familySpan D j ⊓ familySpan D o ≤ familySpan D l
  /-- There are guards against the periodic domains of all upper families. -/
  guard : ∀ i ∈ T, ∀ o ∈ T''', HasDomainGuard D (blockDomains D (T' ∪ T'' ∪ T''')) ∅ (S i o)
  /-- The same for the torsion generators. -/
  turn : ∀ j ∈ T', ∀ o ∈ T''',
    HasDomainGuard D (blockDomains D (T' ∪ T'' ∪ T''')) ∅ (torsionGenerators D m j o)
  /-- The second exchange respects the generators. -/
  mem : ∀ i ∈ T, ∀ l ∈ T'', ∀ o ∈ T''', l ≠ o → ∀ z ∈ torsionGenerators D m l o, ∀ p, ∀ v ∈ S i o,
    Nonempty (D.TriClass p z v) → p ∈ S i l

namespace IsDoubleExchange

variable (H : IsDoubleExchange D m f T T' T'' T''' S)
include H

section Turn

variable (hj : j ∈ T') (hl : l ∈ T'') (ho : o ∈ T''')
include hj hl ho

/-- The product of torsion generators of the upper families. -/
theorem product_turn (Δ : MultiAnalyticData D) : IsProductSetting D m .minus .minus .minus
    (torsionGenerators D m j l) (torsionGenerators D m l o) (torsionGenerators D m j o) := by
  have hjl := H.fst.turn.ne j hj l hl
  have hlo := H.snd.turn.ne l hl o ho
  have hjo := H.both.turn.ne j hj o ho
  have g := fun W => (H.turn j hj o ho).mono le_rfl (empty_subset W) subset_rfl
  exact isProductSetting_of_loops Δ H.fst.fst.one hjl hlo hjo
    (isDiscSetting_of_hasDomainGuard hjl (H.fst.turn.closed j hj l hl hjl)
      (H.fst.turn.guard j hj l hl) fun hf => H.fst.turn.strong hf j hj l hl)
    (isDiscSetting_of_hasDomainGuard hlo (H.snd.turn.closed l hl o ho hlo)
      (H.snd.turn.guard l hl o ho) fun hf => H.snd.turn.strong hf l hl o ho)
    (H.both.turn.closed j hj o ho hjo) (g _) (fun _ => g _) fun x hx y hy v _ =>
      hasCornerLoops_both H.fst.fst.one m hjl hlo hjo (sup_le
        (blockDomains_pair_le (.inl (.inl hj)) (.inl (.inr hl)))
        (blockDomains_pair_le (.inl (.inr hl)) (.inr ho))) hx hy (H.middle j hj l hl o ho)

/-- Triangles between the upper families keep torsion. -/
theorem mem_turn (y : D.Generator j l) (hy : y ∈ torsionGenerators D m j l) (z : D.Generator l o)
    (hz : z ∈ torsionGenerators D m l o) (q : D.Generator j o) (h : Nonempty (D.TriClass y z q)) :
    q ∈ torsionGenerators D m j o :=
  let ⟨ψ⟩ := h
  labelGenerators_zero.subset (mem_labelGenerators_output (H.fst.turn.ne j hj l hl)
    (H.snd.turn.ne l hl o ho) (H.both.turn.ne j hj o ho) hz ψ (H.ends j hj l hl o ho)
      (labelGenerators_zero.superset hy))

/-- **Products of top generators** that are top generators. -/
theorem hasTopImage [Fact (1 ≤ (3 : ℝ≥0∞))] {Δ : MultiAnalyticData D} {hjl : j ≠ l} {hlo : l ≠ o}
    {hjo : j ≠ o} (h : HasTopProduct Δ m hjl hlo hjo) : HasTopImage Δ m hjl hlo hjo :=
  h.hasTopImage (H.product_turn hj hl ho Δ) (H.mem_turn hj hl ho)

end Turn

/-- Windings along the first upper circles that come from the others are windings along the second
ones. -/
theorem inf_sup_le (hi : i ∈ T) (hj : j ∈ T') (hl : l ∈ T'') (ho : o ∈ T''') :
    familySpan D j ⊓ (familySpan D l ⊔ (familySpan D i ⊔ familySpan D o)) ≤ familySpan D l := calc
  _ ≤ (familySpan D l ⊓ familySpan D j ⊔ (familySpan D i ⊔ familySpan D o)) ⊓ familySpan D j :=
    le_inf (inf_le_right.trans (sup_le ((H.middle j hj l hl o ho).trans (sup_le_sup_left
      (inf_le_right.trans le_sup_right) _)) le_sup_right)) inf_le_left
  _ = familySpan D l ⊓ familySpan D j ⊔ (familySpan D i ⊔ familySpan D o) ⊓ familySpan D j :=
    sup_inf_assoc_of_le _ inf_le_right
  _ ≤ familySpan D l := sup_le inf_le_left ((le_inf inf_le_right ((inf_comm _ _).le.trans
    (H.both.span i hi j hj o ho))).trans (H.ends j hj l hl o ho))

/-- **The composite of two exchanges** is the exchange of the first circles for the third ones. -/
theorem comp {Δ : MultiAnalyticData D} [Fact (1 ≤ (3 : ℝ≥0∞))] (hi : i ∈ T) (hj : j ∈ T')
    (hl : l ∈ T'') (ho : o ∈ T''') {hij : i ≠ j} {hil : i ≠ l} {hio : i ≠ o} {hjl : j ≠ l}
    {hlo : l ≠ o} {hjo : j ≠ o} (hunit : HasTopImage Δ m hjl hlo hjo) {P R V : D.PathOn}
    (hP : Δ.IsRegularPath 3 i j hij P) (hR : Δ.IsRegularPath 3 i l hil R)
    (hV : Δ.IsRegularPath 3 i o hio V)
    {φ : (S i j × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i l × f.levels →₀ ZMod 2)}
    {φ' : (S i l × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i o × f.levels →₀ ZMod 2)}
    {φ'' : (S i j × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i o × f.levels →₀ ZMod 2)}
    (hφ : IsUpperMap Δ m f hjl P R φ) (hφ' : IsUpperMap Δ m f hlo R V φ')
    (hφ'' : IsUpperMap Δ m f hjo P V φ'') : AreHomotopicAt m P V (φ' ∘ₗ φ) φ'' := by
  have hB : blockDomains D {j, l} ⊔ blockDomains D {l, o} ≤ blockDomains D (T' ∪ T'' ∪ T''') :=
    sup_le (blockDomains_pair_le (.inl (.inl hj)) (.inl (.inr hl)))
      (blockDomains_pair_le (.inl (.inr hl)) (.inr ho))
  have g := fun W => (H.guard i hi o ho).mono hB (empty_subset W) subset_rfl
  exact comp_upper_of_span (H.fst.product Δ hi hj hl) (H.snd.product Δ hi hl ho)
    (H.product_turn hj hl ho Δ) (H.both.product Δ hi hj ho) (H.inf_sup_le hi hj hl ho)
    (H.snd.span i hi l hl o ho) (g _) (fun _ => g _)
    (H.mem_turn hj hl ho) (fun _ _ p v hv _ _ z hz _ ψ => H.mem i hi l hl o ho hlo z hz p v hv ψ)
    hunit hP hR hV hφ hφ' hφ''

/-- **Two exchanges** on the marked surface. -/
theorem marked (Z : MarkedSurface D.Surface) : IsDoubleExchange (markedMulti D Z) m f T T' T'' T'''
    fun a b => markedPoint D Z a b '' S a b where
  fst := H.fst.marked Z
  snd := H.snd.marked Z
  both := H.both.marked Z
  middle j hj l hl o ho := by
    simp only [familySpan_marked, ← Submodule.map_inf _ (LinearEquiv.injective _),
      ← Submodule.map_sup]
    exact Submodule.map_mono (H.middle j hj l hl o ho)
  ends j hj l hl o ho := by
    simp only [familySpan_marked, ← Submodule.map_inf _ (LinearEquiv.injective _)]
    exact Submodule.map_mono (H.ends j hj l hl o ho)
  guard i hi o ho := by
    have h := HasDomainGuard.marked Z (fun P hP => blockDomains_marked_le Z _ hP)
      (H.both.snd.ne i hi o ho) (H.guard i hi o ho)
    rwa [image_empty] at h
  turn j hj o ho := by
    have hjo := H.both.turn.ne j hj o ho
    have h := HasDomainGuard.marked Z (fun P hP => blockDomains_marked_le Z _ hP) hjo
      (H.turn j hj o ho)
    rwa [image_empty, image_markedPoint_torsionGenerators m hjo Z] at h
  mem := by
    rintro i hi l hl o ho hlo z hz p _ ⟨v, hv, rfl⟩ ⟨ψ⟩
    obtain ⟨z, rfl⟩ := (markedPoint D Z l o).surjective z
    obtain ⟨p, rfl⟩ := (markedPoint D Z i l).surjective p
    exact ⟨p, H.mem i hi l hl o ho hlo z
      ((isTorsionGenerator_marked_iff (D := D.pair l o hlo) m Z).1 hz) p v hv
        (nonempty_triangleClass_of_marked Z ψ), rfl⟩

end IsDoubleExchange

end Composition

/-- The windings along three upper families `b`, `b'`, `b''` and the lower one `a`: each change is
an exchange, and the second circles are among the first and the third ones. -/
structure HasDoubleExchangeSpan {S : Type} [TopologicalSpace S] {d : ℕ}
    (a b b' b'' : Fin d → Circle → S) : Prop where
  /-- The first exchange. -/
  fst : HasExchangeSpan a b b'
  /-- The second exchange. -/
  snd : HasExchangeSpan a b' b''
  /-- Both exchanges. -/
  both : HasExchangeSpan a b b''
  /-- The windings along the second circles. -/
  middle : windingSpan (range (range ∘ b')) ≤
    windingSpan (range (range ∘ b')) ⊓ windingSpan (range (range ∘ b)) ⊔
      windingSpan (range (range ∘ b')) ⊓ windingSpan (range (range ∘ b''))
  /-- The windings along the first and the third circles. -/
  ends : windingSpan (range (range ∘ b)) ⊓ windingSpan (range (range ∘ b'')) ≤
    windingSpan (range (range ∘ b'))

/-- **Three systems of circles** in which some are exchanged for dual ones have good spans. -/
theorem IsDualExchange.hasDoubleExchangeSpan {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [CompactSpace S] {d : ℕ} {a b b' b'' : Fin d → Circle → S} {z : S}
    (h₁ : IsDualExchange a b b') (h₂ : IsDualExchange a b' b'') (h₃ : IsDualExchange a b b'')
    (h : ∀ i, range (b i) = range (b' i) ∨ range (b' i) = range (b'' i))
    (hS : Surface.IsOfType S d 0 0) (ha : IsAttachingFamily a z) (hb : IsAttachingFamily b z)
    (hb' : IsAttachingFamily b' z) (hb'' : IsAttachingFamily b'' z) :
    HasDoubleExchangeSpan a b b' b'' where
  fst := h₁.hasExchangeSpan hS ha hb hb'
  snd := h₂.hasExchangeSpan hS ha hb' hb''
  both := h₃.hasExchangeSpan hS ha hb hb''
  middle := by
    intro L hL
    obtain ⟨p, rfl⟩ := (mem_windingSpan_iff_exists_sum hb'.1).1 hL
    have hmem := fun {c : Fin d → Circle → S} k (hk : range (b' k) = range (c k)) =>
      degree_mem_windingSpan (𝒞 := range (range ∘ c)) (γ := circleMap (hb'.1 k))
        (hb'.1 k).isEmbedding ⟨k, hk.symm⟩
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ((h k).elim
      (fun hk => Submodule.mem_sup_left ⟨hmem k rfl, hmem k hk.symm⟩)
      fun hk => Submodule.mem_sup_right ⟨hmem k rfl, hmem k hk⟩)
  ends := by
    rintro L ⟨hL, hL'⟩
    obtain ⟨p, rfl⟩ := (mem_windingSpan_iff_exists_sum hb.1).1 hL
    refine Submodule.sum_mem _ fun k _ => ?_
    by_cases hk : range (b k) = range (b' k)
    · exact Submodule.smul_mem _ _ (degree_mem_windingSpan (γ := circleMap (hb.1 k))
        (hb.1 k).isEmbedding ⟨k, hk.symm⟩)
    · obtain ⟨u, hu, -⟩ := exists_isDualClass (hb''.1 k)
      obtain ⟨ε, hε, hu'⟩ := h₃.exists_degree_fst hb.1 hu (hb''.1 k).isEmbedding.injective
        (((h k).resolve_left hk) ▸ hk)
      have e := apply_eq_zero_of_mem_windingSpan hb'' (hb''.1 k) (degree_mem_windingSpan
        (γ := circleMap (hb''.1 k)) (hb''.1 k).isEmbedding ⟨k, rfl⟩) hu hL'
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, hu', smul_eq_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true] at e
      rw [show p k = 0 by rw [← mul_one (p k), ← hε, ← mul_assoc, e, zero_mul], zero_smul]
      exact Submodule.zero_mem _

variable {E : PointedDiagram} {ι : Type*} {N : ℕ} {χ : C(E.Surface, AddCircle (1 : ℝ)) →+ ℝ}
  {m : Fin E.k} {β : ι → CircleFamily E} {o i j l : ι} {c : Fin N → CircleFamily E}
  {σ : Fin N → ι} {κ : H1 E.Surface}

/-- **Guarded families make double exchanges** of the upper circles, for the generators with one
label. -/
theorem IsGuardedFamily.isDoubleExchange (h : IsGuardedFamily χ m β o c σ) (hk : E.k = 1)
    (hχ : ∀ g, χ (realClass g) = 0) (hβ : ∀ i, MOV.IsSystem {E.w m} (β i))
    (hS : ∀ a₀ b₀ : CircleFamily E, IsPairedSystem χ m a₀ b₀ (chernTuples m κ)) (hi : i ≠ o)
    (hj : j ≠ o) (hl : l ≠ o) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (H : HasDoubleExchangeSpan (β o) (β i) (β j) (β l)) (f : Flavour) :
    IsDoubleExchange h.areFamilies.multi m f (σ ⁻¹' {o}) (σ ⁻¹' {i}) (σ ⁻¹' {j}) (σ ⁻¹' {l})
      (labelGenerators h.areFamilies.multi m κ) := by
  have hw := fun {i b} (hb : b ∈ σ ⁻¹' {i}) =>
    FloerTheory.TriangleEdges.windingSpan_eq_of_areEquivalentFamilies (h.joined_of_mem hb)
  have hU : ∀ {i}, i ≠ o → σ ⁻¹' {i} ⊆ σ ⁻¹' {o}ᶜ := fun hi _ hb hb' => hi (hb.symm.trans hb')
  have hU' := union_subset (union_subset (hU hi) (hU hj)) (hU hl)
  have hz := h.isGuarded.eq_zero hk hχ h.areFamilies (hU'.trans subset_union_right)
    (.inr (disjoint.mono_right hU'))
  have snd := h.isExchangeSetting hk hχ hβ hj hl hjl H.snd (hS _ _) (hS _ _) f
  have both := h.isExchangeSetting hk hχ hβ hi hl hil H.both (hS _ _) (hS _ _) f
  exact {
    fst := h.isExchangeSetting hk hχ hβ hi hj hij H.fst (hS _ _) (hS _ _) f
    snd := snd
    both := both
    middle := fun b hb b' hb' b'' hb'' => by
      have := H.middle
      rwa [hw hb, hw hb', hw hb''] at this
    ends := fun b hb b' hb' b'' hb'' => by
      have := H.ends
      rwa [hw hb, hw hb', hw hb''] at this
    guard := fun a ha b'' hb'' => (h.isGuarded.hasDomainGuard hk hχ h.areFamilies disjoint ha
      (hU hl hb'') ((hS _ _).pairing h.areFamilies (both.snd.ne a ha b'' hb'') (h.joined_of_mem ha)
        (h.joined_of_mem hb'')) (.inl (mem_Iio.2 neg_one_lt_zero))).mono
          ((blockDomains_mono hU').trans le_sup_right) subset_rfl subset_rfl
    turn := fun b hb b'' hb'' => hasBlockGuard_torsionGenerators (m := m) hk
      (both.turn.ne b hb b'' hb'') (.inl (.inl hb)) (.inr hb'') hz ∅
    mem := fun a ha b' hb' b'' hb'' hne z hz p v hv ⟨ψ⟩ => mem_labelGenerators_first
      (snd.fst.ne a ha b' hb') hne (snd.snd.ne a ha b'' hb'') hz ψ ((le_inf inf_le_right
        (inf_le_left.trans le_sup_left)).trans (snd.span a ha b' hb' b'' hb'')) hv }

end FurtherProofs.FloerNaturality
