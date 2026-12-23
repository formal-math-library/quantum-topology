/-
The discs with one pole are cut out by conditions on a mean.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Append
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PolePlaces
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleSections

/-!
# Discs with one pole are cut out by conditions

The discs with one pole whose residue is real and whose place has a given imaginary part are cut out
by two conditions, which are means near every disc.  Conditions at the centre of the strip may be
added.

## Main definitions

* `SeidelSmith.IsPlaceFunction J f U g`: the functions `g` that measure the place of a pole.

## Main results

* `SeidelSmith.IsPlaceFunction.isNumerator`: the residue of `(g - c) / f` is a mean.
* `SeidelSmith.IsPlaceFunction.exists_isGermOff_level`: the conditions near a disc with one pole.
* `SeidelSmith.IsPlaceFunction.isCutOut`: the discs are cut out by conditions.
-/

open Set Metric Filter HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

variable {d k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {O U : Set X} {f g p : X → ℂ} {x : X}

/-- The derivative of a quotient of functions. -/
theorem derivAt_div (hp : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) p x)
    (hf : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) f x) (h0 : f x ≠ 0)
    (v : TangentSpace 𝓘(ℝ, Fin d → ℂ) x) : derivAt (fun x => p x / f x) x v =
      (f x)⁻¹ * derivAt p x v - p x * (f x ^ 2)⁻¹ * derivAt f x v := by
  have h1 := HasMFDerivAt.comp (I := 𝓘(ℝ, Fin d → ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ)) (f := f) x
    ((hasDerivAt_inv h0).hasFDerivAt.restrictScalars ℝ).hasMFDerivAt hf.hasMFDerivAt
  have h2 := congrArg (fun L : (Fin d → ℂ) →L[ℝ] ℂ => L v) (hp.hasMFDerivAt.mul h1).mfderiv
  refine (Eq.trans ?_ h2).trans ?_
  · simp only [derivAt]
    rfl
  · change p x * (derivAt f x v * -(f x ^ 2)⁻¹) + (f x)⁻¹ * derivAt p x v = _
    ring

/-- The function `g` is holomorphic on the open subset `U`, and its derivative is independent of
that of `f`. -/
structure IsPlaceFunction (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (f : X → ℂ) (U : Set X)
    (g : X → ℂ) : Prop extends IsHolomorphicFunction J U g where
  surjective : ∀ x ∈ U, Function.Surjective fun v : TangentSpace 𝓘(ℝ, Fin d → ℂ) x =>
    (derivAt f x v, derivAt g x v)

/-- The residue of `(g - c) / f` is a mean. -/
theorem IsPlaceFunction.isNumerator (hg : IsPlaceFunction J f U g)
    (hf : IsHolomorphicFunction J O f) (c : ℂ) : IsNumerator J O f U fun x => g x - c := by
  have hgx : ∀ {x}, x ∈ U → MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) g x := fun hx =>
    (hg.contMDiffOn.contMDiffAt (hg.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
  have hd : ∀ x ∈ U, derivAt (E := Fin d → ℂ) (fun x => g x - c) x = derivAt g x := fun x hx => by
    have h := ((hgx hx).hasMFDerivAt.sub (hasMFDerivAt_const (c := c) (x := x))).mfderiv
    refine h.trans (sub_zero _)
  refine ⟨⟨hg.isOpen, hg.contMDiffOn.sub contMDiffOn_const, fun s hs x hx v => ?_⟩,
    fun x hx h0 z => ?_⟩
  · rw [hd x hx]
    exact hg.holomorphic s hs x hx v
  · obtain ⟨v, hv⟩ := hg.surjective x hx.2 (0, f x * z)
    have h1 : derivAt f x v = 0 := congrArg Prod.fst hv
    have h2 : derivAt g x v = f x * z := congrArg Prod.snd hv
    refine ⟨v, ?_⟩
    rw [derivAt_div (p := fun x => g x - c) ((hgx hx.2).sub mdifferentiableAt_const)
      ((hf.contMDiffOn.contMDiffAt (hf.isOpen.mem_nhds hx.1)).mdifferentiableAt (by simp)) h0,
      hd x hx.2, h1, h2]
    field_simp
    ring

/-- The conditions hold at the discs with a pole of this kind. -/
theorem poleConditions_eq_zero {u : C(closedBall (0 : ℂ) 1, X)} {τ : ℝ} {P : Set (ℝ × ℝ)}
    (hu : u ∈ poleDiscs O f g τ P) : poleConditions O f g τ u = 0 := by
  obtain ⟨z, s, r, -, h, hz⟩ := hu
  rw [poleConditions, h.residueAlong_eq, h.residueAlong_eq, hz]
  simp

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {a b : X}
  {φ : WhitneyClass Tα Tβ a b} {τ : ℝ} {P : Set (ℝ × ℝ)} {w : C(closedBall (0 : ℂ) 1, X)}

/-- **Residues and other conditions** taken together: near a disc with one pole the real linear
forms in the residues of `1 / f` and `(g - c) / f`, together with conditions at the centre of the
strip, are a mean. -/
theorem IsPlaceFunction.exists_isGermOff (hg : IsPlaceFunction J f U g) (hf : IsPoleFunction J O f)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hw : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J w)
    {z r : ℂ} (h : HasResidue O f (stripForm w) z r)
    (hzU : stripForm w (Complex.equivRealProdCLM z) ∈ U) (c : ℂ) {l m : ℕ}
    (L : ℂ →L[ℝ] (Fin l → ℝ)) (L' : ℂ →L[ℝ] (Fin m → ℝ))
    {C : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ} {e : MeanCondition d X k} (he : e.card = 2)
    (hes : e.support ⊆ {PointCondition.centre})
    (heC : e.IsGermOff J {x | x ∈ O ∧ f x = 0} C w) :
    ∃ e' : MeanCondition d X (l + m + k), e'.IsGermOff J {x | x ∈ O ∧ f x = 0}
      (fun u => Fin.append (Fin.append (L (residueAlong O f 1 (stripForm u)))
        (L' (residueAlong O f (fun x => g x - c) (stripForm u)))) (C u)) w := by
  set q := Complex.equivRealProdCLM z with hq
  have hW : {PointCondition.centre}ᶜ ∪ {q} ∈ 𝓝 q := by
    rcases eq_or_ne q PointCondition.centre with h0 | h0
    · rw [h0, compl_union_self]
      exact univ_mem
    · exact mem_of_superset (isOpen_compl_singleton.mem_nhds h0) subset_union_left
  obtain ⟨e₁, hc₁, hs₁, h₁⟩ := hf.isNumerator_one.exists_isGermOff hf L hJ hw h (mem_univ _) hW
  have hW' : e₁.supportᶜ ∈ 𝓝 q :=
    e₁.isCompact_support.isClosed.isOpen_compl.mem_nhds fun h0 => (hs₁ h0).2 rfl
  obtain ⟨e₂, hc₂, hs₂, h₂⟩ := (hg.isNumerator hf.toIsHolomorphicFunction c).exists_isGermOff hf L'
    hJ hw h hzU (inter_mem hW hW')
  obtain ⟨e₃, hc₃, hs₃, h₃⟩ := h₁.exists_append h₂ (hc₁.trans hc₂.symm)
    (disjoint_left.2 fun x hx hx' => (hs₂ hx').1.2 hx)
  have hcen : ∀ x ∈ ({PointCondition.centre}ᶜ ∪ {q} : Set (ℝ × ℝ)) \ {q}, x ∉ e.support :=
    fun x hx hx' => hx.1.elim (fun h0 => h0 (hes hx')) hx.2
  obtain ⟨e₄, -, -, h₄⟩ := h₃.exists_append heC (hc₃.trans (hc₁.trans he.symm))
    (disjoint_left.2 fun x hx => (hs₃ ▸ hx).elim (fun h0 => hcen x (hs₁ h0))
      fun h0 => hcen x ⟨(hs₂ h0).1.1, (hs₂ h0).2⟩)
  exact ⟨e₄, h₄⟩

/-- Near a disc with a pole of this kind the two conditions on it, together with conditions at the
centre of the strip, are a mean. -/
theorem IsPlaceFunction.exists_isGermOff_poleConditions (hg : IsPlaceFunction J f U g)
    (hf : IsPoleFunction J O f) (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hw : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J w) (hwP : w ∈ poleDiscs O f g τ P)
    (hU : ∀ z r, HasResidue O f (stripForm w) z r → stripForm w (Complex.equivRealProdCLM z) ∈ U)
    {C : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ} {e : MeanCondition d X k} (he : e.card = 2)
    (hes : e.support ⊆ {PointCondition.centre})
    (heC : e.IsGermOff J {x | x ∈ O ∧ f x = 0} C w) :
    ∃ e' : MeanCondition d X (2 + k), e'.IsGermOff J {x | x ∈ O ∧ f x = 0}
      (fun u => Fin.append (poleConditions O f g τ u) (C u)) w := by
  obtain ⟨z, s, r, -, h, -⟩ := hwP
  obtain ⟨e', he'⟩ := hg.exists_isGermOff hf hJ hw h (hU z r h) (τ * Complex.I)
    (ContinuousLinearMap.pi fun _ : Fin 1 => Complex.imCLM)
      (ContinuousLinearMap.pi fun _ : Fin 1 => Complex.imCLM) he hes heC
  refine ⟨e', he'.1, fun l hl => (he'.2 l hl).mono fun u hu huJ => Eq.trans ?_ (hu huJ)⟩
  exact congrArg (fun v : Fin 2 → ℝ => Fin.append v (C u)) (funext fun i => by fin_cases i <;> rfl)

/-- **The discs with a pole of this kind** near one of them are those at which the two conditions
hold. -/
theorem IsPlaceFunction.eventually_mem_poleDiscs_iff (hg : IsPlaceFunction J f U g)
    (hf : IsPoleFunction J O f) (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hP : IsOpen P)
    (hw : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J w) (hwP : w ∈ poleDiscs O f g τ P)
    (hU : ∀ z r, HasResidue O f (stripForm w) z r → stripForm w (Complex.equivRealProdCLM z) ∈ U)
    {l : Filter C(closedBall (0 : ℂ) 1, X)} (hl : IsNearOff {x | x ∈ O ∧ f x = 0} w l) :
    ∀ᶠ u in l, IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u →
      (u ∈ poleDiscs O f g τ P ↔ poleConditions O f g τ u = 0) := by
  obtain ⟨z, s, r, hsr, h, hgz⟩ := hwP
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 (hP.mem_nhds hsr)
  have hgc : ContinuousAt (fun x => (g x).re) (stripForm w (Complex.equivRealProdCLM z)) :=
    Complex.continuous_re.continuousAt.comp
      (hg.contMDiffOn.continuousOn.continuousAt (hg.isOpen.mem_nhds (hU z r h)))
  obtain ⟨T, hT, N, hN, hTN⟩ := mem_prod_iff.1 (hl.eventually_mem _
    ⟨Ioo_subset_Icc_self h.re_mem, mem_univ _⟩ _ (hgc.preimage_mem_nhds (t := A) (by
      rw [hgz]
      simpa using hA)))
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1
    (Complex.equivRealProdCLM.continuous.continuousAt.preimage_mem_nhds hN)
  obtain ⟨δ, hδ, hδB⟩ := Metric.mem_nhds_iff.1 hB
  filter_upwards [hT, hf.eventually_hasResidue hJ hw hl h (lt_min hε hδ)] with u huT hu huJ
  refine ⟨poleConditions_eq_zero, fun h0 => ?_⟩
  obtain ⟨z', r', h', hz', hr'⟩ := hu huJ
  have hr0 : r'.im = 0 := by simpa [poleConditions, h'.residueAlong_eq] using congrFun h0 0
  have hrr : r' = (r'.re : ℂ) := Complex.ext (by simp) (by simpa using hr0)
  have hA' : (g (stripForm u (Complex.equivRealProdCLM z'))).re ∈ A :=
    hTN (a := (u, Complex.equivRealProdCLM z')) ⟨huT, hεN (mem_ball_iff_norm.2
      (hz'.trans_le (min_le_left _ _)))⟩ ⟨Ioo_subset_Icc_self h'.re_mem, mem_univ _⟩
  have hB' : r'.re ∈ B := hδB (mem_ball_iff_norm.2 (((Complex.abs_re_le_norm (r' - r)).trans_lt
    (hr'.trans_le (min_le_right _ _))).trans_eq' (by simp)))
  refine ⟨z', _, _, hAB ⟨hA', hB'⟩, hrr ▸ h', ?_⟩
  have h1 : r'.re ≠ 0 := fun h1 => h'.ne_zero (by rw [hrr, h1, Complex.ofReal_zero])
  have h2 := congrFun h0 1
  rw [poleConditions, h'.residueAlong_eq, h'.residueAlong_eq, hrr] at h2
  have h3 : (g (stripForm u (Complex.equivRealProdCLM z'))).im = τ := by
    simpa [h1, sub_eq_zero] using h2
  exact Complex.ext (by simp) (by simpa using h3)

/-- **The conditions on a disc with one pole**, together with conditions at the centre of the strip,
are a mean for all discs that are near it on bounded parts of the strip and have no pole elsewhere,
and the discs with one pole of this kind are a level of them. -/
theorem IsPlaceFunction.exists_isGermOff_level (hg : IsPlaceFunction J f U g)
    (hf : IsPoleFunction J O f) (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hP : IsOpen P)
    (hw : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J w) (hwP : w ∈ poleDiscs O f g τ P)
    (hU : ∀ z r, HasResidue O f (stripForm w) z r → stripForm w (Complex.equivRealProdCLM z) ∈ U)
    {C : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ} (hC : ∃ e : MeanCondition d X k, e.card = 2 ∧
      e.support ⊆ {PointCondition.centre} ∧ e.IsGermOff J {x | x ∈ O ∧ f x = 0} C w) :
    ∃ h : MeanCondition d X (2 + k), h.IsGermOff J {x | x ∈ O ∧ f x = 0}
      (fun u => Fin.append (poleConditions O f g τ u) (C u)) w ∧
        ∀ l, IsNearOff {x | x ∈ O ∧ f x = 0} w l →
          ∀ᶠ u in l, IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u →
            (u ∈ poleDiscs O f g τ P ∩ {u | C u = C w} ↔
              Fin.append (poleConditions O f g τ u) (C u) =
                Fin.append (poleConditions O f g τ w) (C w)) := by
  obtain ⟨e, he, hes, heC⟩ := hC
  obtain ⟨h, hh⟩ := hg.exists_isGermOff_poleConditions hf hJ hw hwP hU he hes heC
  refine ⟨h, hh, fun l hl => ?_⟩
  filter_upwards [hg.eventually_mem_poleDiscs_iff hf hJ hP hw hwP hU hl] with u hu huJ
  have h0 := (Fin.appendEquiv (α := ℝ) 2 k).injective.eq_iff
    (a := (poleConditions O f g τ u, C u)) (b := (0, C w))
  rw [Prod.mk_inj, ← hu huJ] at h0
  rw [poleConditions_eq_zero hwP]
  exact h0.symm

/-- **The discs with one pole are cut out** by the two conditions on the residue and the place,
together with conditions at the centre of the strip. -/
theorem IsPlaceFunction.isCutOut (hg : IsPlaceFunction J f U g) (hf : IsPoleFunction J O f)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (ha : ¬(a ∈ O ∧ f a = 0))
    (hb : ¬(b ∈ O ∧ f b = 0)) (hP : IsOpen P) {C : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ}
    {c : Fin k → ℝ} {S : Set C(closedBall (0 : ℂ) 1, X)}
    (hS : S = poleDiscs O f g τ P ∩ {u | C u = c} ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ a b φ)
    (hU : ∀ u ∈ S, ∀ z r, HasResidue O f (stripForm u) z r →
      stripForm u (Complex.equivRealProdCLM z) ∈ U)
    (hC : ∀ w ∈ S, ∃ e : MeanCondition d X k, e.card = 2 ∧ e.support ⊆ {PointCondition.centre} ∧
      e.IsGermOff J {x | x ∈ O ∧ f x = 0} C w) :
    IsCutOut J φ (fun u => Fin.append (poleConditions O f g τ u) (C u)) S := by
  have hM : ∀ u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ a b φ,
      IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u ∧ IsNearOff {x | x ∈ O ∧ f x = 0} u (𝓝 u) := by
    rintro u ⟨-, h, -, h'⟩
    exact ⟨h', isNearOff_nhds hf.isClosed ((h.1 StripPath.bottomPoint rfl).symm ▸ ha)
      ((h.2.1 StripPath.topPoint rfl).symm ▸ hb)⟩
  have key : ∀ w ∈ S, w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ a b φ ∧ C w = c ∧ _ := fun w hw =>
    have hw' := hS ▸ hw
    ⟨hw'.2, hw'.1.2, hg.exists_isGermOff_level hf hJ hP (hM w hw'.2).1 hw'.1.1 (hU w hw) (hC w hw)⟩
  refine ⟨hS ▸ inter_subset_right, fun w hw => ?_, fun w hw => ?_⟩ <;>
    obtain ⟨hwM, hwc, h, hh, hl⟩ := key w hw
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (hl _ (hM w hwM).2), self_mem_nhdsWithin] with u hu
      huM
    rw [hS, ← hwc]
    exact (and_iff_left huM).trans (hu (hM u huM).1)
  · exact ⟨h, hh.isGermAt (hM w hwM).2 fun u hu => (hM u hu).1⟩

end SeidelSmith
