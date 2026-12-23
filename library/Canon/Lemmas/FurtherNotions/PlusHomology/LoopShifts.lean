/-
Elements of infinite order in the plus homology, from the twisted complex.
-/
import Canon.Lemmas.FloerAnalysis.CLS.JuxtaposeClass
import Canon.Lemmas.FloerAnalysis.CLS.Straightening
import Canon.Lemmas.FloerAnalysis.Diag.Regions
import Canon.Lemmas.HeegaardFloer.PolynomialHomology
import Canon.Lemmas.KnotFloer.SurgeryFormula.SpinSplit
import Canon.Lemmas.FurtherNotions.PlusHomology.ForgottenTwist
import Canon.Lemmas.FurtherNotions.PlusHomology.InfiniteOrder
import Canon.Lemmas.FurtherNotions.PlusHomology.Untwisted

/-!
# Elements of infinite order in the plus homology

The classes from a generator to itself shift the triples of the twisted complex.  When the homology
of this complex is `ℤ[U, U⁻¹]` and each such class acts as the power of `U` of its multiplicity at
the basepoint, the plus homology without twists has an element of infinite order.

## Main definitions and results

* `FurtherNotions.PlusHomology.loopDomains`: what the classes from a generator to itself add.
* `FurtherNotions.PlusHomology.HasDiscCounts.exists_infinite_order`: the element.
-/

open scoped Manifold ContDiff Polynomial
open Set HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis FloerAnalysis.Degeneration FarFloer.Signs.Degeneration

noncomputable section

namespace FurtherNotions.PlusHomology

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {α β : Fin d → Circle → S} {w : S}

/-- What the classes from `x₀` to itself add to the function. -/
def loopDomains (hab : IsCurveFamily α ∧ IsCurveFamily β ∧ Crosses α β)
    (hw : w ∈ offCurves (range ∘ α) (range ∘ β)) (x₀ : Gen α β) : AddSubgroup (S → ℤ) where
  carrier := range fun ψ : Cls α β x₀ x₀ => (shift w ψ).2
  zero_mem' := ⟨_, congrArg Prod.snd (shift_refl hw x₀)⟩
  add_mem' := by
    rintro _ _ ⟨φ, rfl⟩ ⟨ψ, rfl⟩
    exact ⟨juxtapose φ ψ, congrArg Prod.snd (shift_juxtapose hw φ ψ).symm⟩
  neg_mem' := by
    rintro _ ⟨φ, rfl⟩
    obtain ⟨ψ, hψ⟩ := exists_shift_eq_neg hab.1 hab.2.1 hab.2.2 hw φ
    exact ⟨ψ, congrArg Prod.snd hψ⟩

/-- The functions added by loops have finite rank: they are constant on the regions. -/
theorem finite_loopDomains [CompactSpace S] (hab : IsCurveFamily α ∧ IsCurveFamily β ∧ Crosses α β)
    (hw : w ∈ offCurves (range ∘ α) (range ∘ β)) (x₀ : Gen α β) :
    Module.Finite ℤ (loopDomains hab hw x₀) := by
  obtain ⟨B, hB, -, -, hmeet⟩ := Diag.exists_finite_meetsEveryRegion hab.1 hab.2.1 hab.2.2
    finite_empty (empty_disjoint _)
  have e : (⋃ k, (range ∘ α) k ∪ (range ∘ β) k)ᶜ = offCurves (range ∘ α) (range ∘ β) := by
    rw [iUnion_union_distrib]
    rfl
  have := hB.to_subtype
  let f : loopDomains hab hw x₀ →ₗ[ℤ] (B → ℤ) :=
    { toFun := fun P p => P.1 p
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Module.Finite.of_injective f ((injective_iff_map_eq_zero f).2 ?_)
  rintro ⟨_, ψ, rfl⟩ h
  refine Subtype.ext (funext fun p => ?_)
  obtain ⟨g, hg⟩ := exists_isDomain ψ
  obtain ⟨-, h1, h2⟩ := (eq_shift_iff hw hg).1 rfl
  by_cases hp : p ∈ offCurves (range ∘ α) (range ∘ β)
  · obtain ⟨z, hz, hzp⟩ := hmeet p (e.ge hp)
    rw [e] at hzp
    have hz' := connectedComponentIn_subset _ _ hzp
    have h0 : (shift w ψ).2 z = 0 := congrFun h ⟨z, hz⟩
    rw [h1 z hz'] at h0
    refine (h1 p hp).trans (Eq.trans ?_ h0)
    rw [hg.eq_of_mem_connectedComponentIn hab.1.isClosed_range hab.2.1.isClosed_range hp hzp]
  · exact h2 p hp

/-- On levels that are closed upwards `U` commutes with the differential. -/
private theorem commute_lowerLevel {R X : Type*} [CommRing R] [Finite X] {c : X → X → ℤ → R}
    {L : Set ℤ} (hL : ∀ i ∈ L, ∀ j, i ≤ j → j ∈ L) (hf : ∀ x y, {n | c x y n ≠ 0}.Finite)
    (hneg : ∀ x y n, n < 0 → c x y n = 0) :
    Commute (lowerLevel R X L) (levelDifferential c L) := by
  classical
  have hs1 : ∀ (x : X) (k : L) (r : R) (h : (k : ℤ) - 1 ∈ L),
      lowerLevel R X L (Finsupp.single (x, k) r) =
        Finsupp.single (x, (⟨(k : ℤ) - 1, h⟩ : L)) r := fun x k r h => by
    simp [lowerLevel, h]
  have hs0 : ∀ (x : X) (k : L) (r : R), (k : ℤ) - 1 ∉ L →
      lowerLevel R X L (Finsupp.single (x, k) r) = 0 := fun x k r h => by
    simp [lowerLevel, h]
  have hu : ∀ (v : X × L →₀ R) (y : X) (l : L), lowerLevel R X L v (y, l) =
      v (y, (⟨(l : ℤ) + 1, hL l l.2 _ (by omega)⟩ : L)) := fun v y l => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]
    | single p r =>
      obtain ⟨x, k⟩ := p
      by_cases hk : (k : ℤ) - 1 ∈ L
      · rw [hs1 x k r hk, Finsupp.single_apply, Finsupp.single_apply]
        refine if_congr ?_ rfl rfl
        simp only [Prod.mk.injEq, Subtype.ext_iff, sub_eq_iff_eq_add]
      · rw [hs0 x k r hk, Finsupp.zero_apply, Finsupp.single_apply]
        refine (if_neg fun h => hk ?_).symm
        have h' : (k : ℤ) = (l : ℤ) + 1 := congrArg (fun q : X × L => (q.2 : ℤ)) h
        rw [h', add_sub_cancel_right]
        exact l.2
  have hfin : ∀ (x : X) (k : L), (Function.support fun q : X × L =>
      Finsupp.single q (c x q.1 ((k : ℤ) - q.2))).Finite := fun x k => by
    have hi : Function.Injective (fun q : X × L => (q.1, (k : ℤ) - q.2)) := fun p q h => by
      have h1 : p.1 = q.1 := (Prod.ext_iff.1 h).1
      have h2 : (k : ℤ) - p.2 = (k : ℤ) - q.2 := (Prod.ext_iff.1 h).2
      exact Prod.ext h1 (Subtype.ext (sub_right_inj.1 h2))
    have hU : (⋃ y, Prod.mk y '' {n | c x y n ≠ 0}).Finite :=
      Set.finite_iUnion fun y => (hf x y).image _
    refine (hU.preimage hi.injOn).subset fun q hq => Set.mem_preimage.2 (Set.mem_iUnion.2
      ⟨q.1, (k : ℤ) - q.2, fun h0 => hq (Finsupp.single_eq_zero.2 h0), rfl⟩)
  have hd : ∀ (x : X) (k : L) (r : R) (p : X × L),
      levelDifferential c L (Finsupp.single (x, k) r) p =
        r * c x p.1 ((k : ℤ) - p.2) := fun x k r p => by
    have h1 : levelDifferential c L (Finsupp.single (x, k) r) =
        r • ∑ᶠ q : X × L, Finsupp.single q (c x q.1 ((k : ℤ) - q.2)) := by
      simp only [levelDifferential, Finsupp.linearCombination_single]
    rw [h1, Finsupp.smul_apply, smul_eq_mul]
    refine congrArg (fun z => r * z) ?_
    refine ((Finsupp.applyAddHom (M := R) p).map_finsum (hfin x k)).trans ?_
    refine (finsum_eq_single _ p fun q hq => ?_).trans ?_
    · change Finsupp.single q _ p = 0
      simp [Finsupp.single_apply, hq]
    · change Finsupp.single p (c x p.1 ((k : ℤ) - p.2)) p = _
      exact Finsupp.single_eq_same
  refine LinearMap.ext fun v => ?_
  change lowerLevel R X L (levelDifferential c L v) = levelDifferential c L (lowerLevel R X L v)
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p r =>
    obtain ⟨x, k⟩ := p
    refine Finsupp.ext fun ⟨y, l⟩ => ?_
    rw [hu, hd]
    by_cases hk : (k : ℤ) - 1 ∈ L
    · rw [hs1 x k r hk, hd]
      exact congrArg (fun n : ℤ => r * c x y n)
        (show (k : ℤ) - ((l : ℤ) + 1) = (k : ℤ) - 1 - l by omega)
    · rw [hs0 x k r hk, map_zero, Finsupp.zero_apply]
      have h0 : c x y ((k : ℤ) - ((l : ℤ) + 1)) = 0 := hneg x y _ (by
        by_contra h
        exact hk (hL l l.2 _ (by omega)))
      exact (congrArg (fun z => r * z) h0).trans (mul_zero r)

section Complex

variable {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {o : CoherentOrientation 𝒥 (torus (range ∘ α)) (torus (range ∘ β))}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {G : Set (Gen α β)}
  {c : G → G → ℤ → ℤ} {δ : Module.End ℤ (Gen α β × ℤ × (S → ℤ) →₀ ℤ)}

variable (w G) in
/-- The triples at `x₀`: a generator in `G`, any level and what some class from `x₀` adds. -/
def loopTriples (x₀ : Gen α β) : Set (Gen α β × ℤ × (S → ℤ)) :=
  {t | t.1 ∈ G ∧ ∃ ψ : Cls α β x₀ t.1, (shift w ψ).2 = t.2.2}

/-- The differential commutes with the shifts by loops. -/
theorem isShiftComplex (hab : IsCurveFamily α ∧ IsCurveFamily β ∧ Crosses α β)
    (h : HasBalancedDiscs α β o J w G)
    (hδ : ∀ x ∈ G, ∀ t, δ (.single (x, t) 1) = ∑ᶠ u : Gen α β × ℤ × (S → ℤ), .single u
      (∑ᶠ r : {r : Disc α β J x u.1 // t + shift w r.1.1 = u.2}, discSign o J r.1))
    (x₀ : Gen α β) :
    IsShiftComplex δ (loopTriples w G x₀) (loopDomains hab h.notMem x₀) := by
  have hw := h.notMem
  have hsum : ∀ x ∈ G, ∀ t, δ (.single (x, t) 1) = ∑ᶠ r : Σ y, Disc α β J x y,
      Finsupp.single (r.1, t + shift w r.2.1.1) (discSign o J r.2) := fun x hx t => by
    have := h.finite x hx
    exact (hδ x hx t).trans (finsum_single_sigma (fun y (r : Disc α β J x y) =>
      t + shift w r.1.1) fun y r => discSign o J r)
  refine ⟨fun v hv => ?_, fun v hv => h.apply_apply_eq_zero hδ
    (Finsupp.supported_mono (fun _ ht => ht.1) hv), ?_, ?_⟩
  · suffices hsub : Finsupp.supported ℤ ℤ (loopTriples w G x₀) ≤
        (Finsupp.supported ℤ ℤ (loopTriples w G x₀)).comap δ from hsub hv
    rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨⟨x, t⟩, ⟨hx, ψ, hψ⟩, rfl⟩
    have := h.finite x hx
    have := Fintype.ofFinite (Σ y, Disc α β J x y)
    show δ (Finsupp.single (x, t) 1) ∈ Submodule.span ℤ _
    rw [← Finsupp.supported_eq_span_single, hsum x hx, finsum_eq_sum_of_fintype]
    exact Submodule.sum_mem _ fun r _ => Finsupp.single_mem_supported ℤ _ ⟨h.mem x hx _ r.2,
      juxtapose ψ r.2.1.1, (congrArg Prod.snd (shift_juxtapose hw ψ r.2.1.1).symm).trans
        (congrArg (· + (shift w r.2.1.1).2) hψ)⟩
  · rintro n _ ⟨φ, rfl⟩ ⟨x, t⟩ ⟨hx, ψ, hψ⟩
    exact ⟨hx, juxtapose φ ψ, (congrArg Prod.snd (shift_juxtapose hw φ ψ).symm).trans
      ((add_comm _ _).trans (congrArg (· + (shift w φ).2) hψ))⟩
  · intro n Q _ v hv
    suffices hsub : Finsupp.supported ℤ ℤ (loopTriples w G x₀) ≤ LinearMap.eqLocus
        (δ ∘ₗ Finsupp.lmapDomain ℤ ℤ (tripleShift n Q))
        (Finsupp.lmapDomain ℤ ℤ (tripleShift n Q) ∘ₗ δ) from hsub hv
    rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨⟨x, t⟩, ⟨hx, -⟩, rfl⟩
    have := h.finite x hx
    show δ (Finsupp.mapDomain _ (Finsupp.single (x, t) 1)) =
      Finsupp.lmapDomain ℤ ℤ _ (δ (Finsupp.single (x, t) 1))
    rw [Finsupp.mapDomain_single, hsum x hx t]
    refine (hsum x hx (t.1 - n, t.2 + Q)).trans (Eq.symm ?_)
    refine ((Finsupp.lmapDomain ℤ ℤ (tripleShift n Q)).toAddMonoidHom.map_finsum
      (toFinite _)).trans (finsum_congr fun r => ?_)
    refine Finsupp.mapDomain_single.trans (congrArg (fun u => Finsupp.single u _) ?_)
    exact Prod.ext rfl (Prod.ext (add_sub_right_comm _ _ _) (add_right_comm _ _ _))

/-- Forgetting the functions, the differential of a triple is that of its pair. -/
theorem HasDiscCounts.mapDomain_apply_single (hc : HasDiscCounts w o J c)
    (h : HasBalancedDiscs α β o J w G)
    (hδ : ∀ x ∈ G, ∀ t, δ (.single (x, t) 1) = ∑ᶠ u : Gen α β × ℤ × (S → ℤ), .single u
      (∑ᶠ r : {r : Disc α β J x u.1 // t + shift w r.1.1 = u.2}, discSign o J r.1))
    {x : Gen α β} (hx : x ∈ G) (t : ℤ × (S → ℤ)) :
    Finsupp.mapDomain (fun u => (u.1, u.2.1)) (δ (Finsupp.single (x, t) 1)) =
      Finsupp.mapDomain (fun p => ((p.1 : Gen α β), (p.2 : ℤ)))
        (levelDifferential c Flavour.infinity.levels
          (Finsupp.single (⟨x, hx⟩, ⟨t.1, trivial⟩) 1)) := by
  have := h.finite x hx
  have := Finite.of_equiv _ (discEquiv h ⟨x, hx⟩).symm
  rw [hc.levelDifferential_single h ⟨x, hx⟩ t.1, hδ x hx t,
    finsum_single_sigma (fun y (r : Disc α β J x y) => t + shift w r.1.1) fun y r => discSign o J r]
  refine (Finsupp.mapDomain.addMonoidHom (M := ℤ) fun u : Gen α β × ℤ × (S → ℤ) =>
    (u.1, u.2.1)).map_finsum (toFinite _) |>.trans (Eq.symm ?_)
  refine ((Finsupp.mapDomain.addMonoidHom (M := ℤ) fun p : G × Flavour.infinity.levels =>
    ((p.1 : Gen α β), (p.2 : ℤ))).map_finsum (toFinite _)).trans
      (finsum_eq_of_bijective (discEquiv h ⟨x, hx⟩) (Equiv.bijective _) fun r => ?_)
  exact Finsupp.mapDomain_single.trans
    (Finsupp.mapDomain_single (f := fun u : Gen α β × ℤ × (S → ℤ) => (u.1, u.2.1))
      (a := (r.1.1, t + shift w r.2.1.1)) (b := discSign o J r.2)).symm

/-- **An element of infinite order** in the plus homology: the homology of the twisted complex is
`ℤ[U, U⁻¹]`, and each class from `x₀` to itself acts as the power of `U` of its multiplicity. -/
theorem HasDiscCounts.exists_infinite_order [CompactSpace S] [Finite G]
    (hc : HasDiscCounts w o J c) (hab : IsCurveFamily α ∧ IsCurveFamily β ∧ Crosses α β)
    (h : HasBalancedDiscs α β o J w G)
    (hδ : ∀ x ∈ G, ∀ t, δ (.single (x, t) 1) = ∑ᶠ u : Gen α β × ℤ × (S → ℤ), .single u
      (∑ᶠ r : {r : Disc α β J x u.1 // t + shift w r.1.1 = u.2}, discSign o J r.1))
    {x₀ : Gen α β}
    {R : (Gen α β × ℤ × (S → ℤ) → Gen α β × ℤ × (S → ℤ)) → ℤ → Prop} (hU : R (tripleShift 1 0) 1)
    (hR : ∀ ψ : Cls α β x₀ x₀,
      R (tripleShift (-(shift w ψ).1) (shift w ψ).2) (-(shift w ψ).1))
    (hL : ∃ e : ↥(LinearMap.ker δ ⊓ Finsupp.supported ℤ ℤ (loopTriples w G x₀)) →ₗ[ℤ] (ℤ →₀ ℤ),
      Function.Surjective e ∧ (∀ v, e v = 0 ↔ (v : Gen α β × ℤ × (S → ℤ) →₀ ℤ) ∈
        (Finsupp.supported ℤ ℤ (loopTriples w G x₀)).map δ) ∧
      ∀ t k, R t k → ∀ v w : ↥(LinearMap.ker δ ⊓ Finsupp.supported ℤ ℤ (loopTriples w G x₀)),
        (w : Gen α β × ℤ × (S → ℤ) →₀ ℤ) = Finsupp.mapDomain t v →
          e w = Finsupp.mapDomain (fun m : ℤ => m + k) (e v)) :
    ∃ b : levelHomology c Flavour.plus.levels, ∀ n : ℤ, n ≠ 0 → n • b ≠ 0 := by
  have hw := h.notMem
  let G' : Set (Gen α β) := {y | y ∈ G ∧ Nonempty (Cls α β x₀ y)}
  have hG' : HasBalancedDiscs α β o J w G' :=
    ⟨hw, fun x hx y r => ⟨h.mem x hx.1 y r, hx.2.map fun ψ => juxtapose ψ r.1.1⟩,
      fun x hx => h.finite x hx.1, fun x hx => h.nonneg x hx.1, fun x hx => h.cancel x hx.1⟩
  let c' : G' → G' → ℤ → ℤ := fun x y => c ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩
  have hc' : HasDiscCounts w o J c' := fun x y n => hc ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩ n
  have hfin := hc'.finite hG'
  have hneg : ∀ x y n, n < 0 → c' x y n = 0 := fun x y n hn => hc'.eq_zero_of_neg hG' x y hn
  let θ : ∀ y : G', Cls α β x₀ y.1 := fun y => y.2.2.some
  have hV : ∀ t, t ∈ loopTriples w G x₀ ↔ ∃ hG : t.1 ∈ G',
      t.2.2 - (shift w (θ ⟨t.1, hG⟩)).2 ∈ loopDomains hab hw x₀ := fun t => by
    constructor
    · rintro ⟨hG, ψ, hψ⟩
      refine ⟨⟨hG, ⟨ψ⟩⟩, ?_⟩
      obtain ⟨η, hη⟩ := exists_shift_eq_neg hab.1 hab.2.1 hab.2.2 hw (θ ⟨t.1, hG, ⟨ψ⟩⟩)
      refine ⟨juxtapose ψ η, (congrArg Prod.snd (shift_juxtapose hw ψ η).symm).trans ?_⟩
      rw [hη, Prod.snd_add, Prod.snd_neg, hψ, sub_eq_add_neg]
    · rintro ⟨hG, φ, hφ⟩
      refine ⟨hG.1, juxtapose φ (θ ⟨t.1, hG⟩),
        (congrArg Prod.snd (shift_juxtapose hw φ (θ ⟨t.1, hG⟩)).symm).trans ?_⟩
      exact eq_sub_iff_add_eq.1 hφ
  have := finite_loopDomains hab hw x₀
  obtain ⟨v, hv, hfree⟩ := (isShiftComplex hab h hδ x₀).hasFreeCycle hL hU
    (by rintro _ ⟨ψ, rfl⟩; exact ⟨_, hR ψ⟩) (fun y => (shift w (θ y)).2) hV
    (δ' := levelDifferential c' Flavour.infinity.levels) fun t ht =>
      hc'.mapDomain_apply_single hG' (fun x hx => hδ x hx.1) ((hV t).1 ht).1 t.2
  have hcomm := commute_lowerLevel (c := c') (L := Flavour.infinity.levels)
    (fun _ _ _ _ => trivial) hfin hneg
  obtain ⟨b, hb⟩ := exists_infinite_order_plus hfin hneg
    (LinearMap.ext fun v => hc'.levelDifferential_apply_apply hG' v)
    (a := PolynomialHomology.cycleClass hcomm v hv) fun f hf h0 => hfree f hf (by
      have hf0 : levelDifferential c' Flavour.infinity.levels (Polynomial.aeval
          (lowerLevel ℤ G' Flavour.infinity.levels) f v) = 0 := by
        rw [← Module.End.mul_apply, ← (PolynomialHomology.aeval_commute hcomm f).eq,
          Module.End.mul_apply, hv, map_zero]
      refine (PolynomialHomology.cycleClass_eq_zero hcomm (hv := hf0)).1 (Eq.trans ?_ h0)
      exact congrArg Submodule.Quotient.mk (Subtype.ext (Module.AEval.of_aeval_smul (R := ℤ)
        (a := lowerLevel ℤ G' Flavour.infinity.levels) f v)))
  let T : Bool → Set G := fun i => {y | i = true ↔ Nonempty (Cls α β x₀ y.1)}
  have hT : ∀ i (x y : G) n, x ∈ T i → y ∉ T i → c x y n = 0 := fun i x y n hx hy => by
    by_contra h0
    have : Nonempty (Disc α β J x.1 y.1) := by
      by_contra hne
      have : IsEmpty {r : Disc α β J x.1 y.1 // -(shift w r.1.1).1 = n} :=
        ⟨fun r => hne ⟨r.1⟩⟩
      exact h0 ((hc x y n).trans (finsum_of_isEmpty _))
    obtain ⟨r⟩ := this
    obtain ⟨η, -⟩ := exists_shift_eq_neg hab.1 hab.2.1 hab.2.2 hw r.1.1
    exact hy (Iff.trans hx ⟨fun ⟨ψ⟩ => ⟨juxtapose ψ r.1.1⟩, fun ⟨ψ⟩ => ⟨juxtapose ψ η⟩⟩)
  obtain ⟨e⟩ := KnotFloer.SurgeryFormula.nonempty_levelHomology_partition (S := T)
    (commute_lowerLevel (c := c) (L := Flavour.plus.levels)
      (fun i hi j hij => show (0 : ℤ) ≤ j from (show (0 : ℤ) ≤ i from hi).trans hij)
      (hc.finite h) fun x y n hn => hc.eq_zero_of_neg h x y hn)
    (fun x => by
      by_cases hx : Nonempty (Cls α β x₀ x.1)
      · exact ⟨true, iff_of_true rfl hx, fun i hi => (show i = true ↔ _ from hi).2 hx⟩
      · exact ⟨false, iff_of_false Bool.false_ne_true hx, fun i hi =>
          Bool.eq_false_iff.2 fun h => hx ((show i = true ↔ _ from hi).1 h)⟩) hT
  let E : T true ≃ G' :=
    { toFun := fun y => ⟨y.1.1, y.1.2, (show true = true ↔ _ from y.2).1 rfl⟩
      invFun := fun y => ⟨⟨y.1, y.2.1⟩, iff_of_true rfl y.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  obtain ⟨e'⟩ := KnotFloer.SurgeryFormula.nonempty_levelHomology_equiv E
    (c := fun x y : T true => c x y) (c' := c') Flavour.plus.levels fun _ _ _ => rfl
  let F := e.symm.toLinearMap ∘ₗ DirectSum.lof ℤ[X] Bool (fun i => levelHomology
    (fun x y : T i => c x y) Flavour.plus.levels) true ∘ₗ e'.symm.toLinearMap
  have hF : Function.Injective F :=
    e.symm.injective.comp ((DirectSum.of_injective true).comp e'.symm.injective)
  exact ⟨F b, fun n hn h0 => hb n hn (hF ((map_zsmul F n b).trans (h0.trans (map_zero F).symm)))⟩

end Complex

end FurtherNotions.PlusHomology
