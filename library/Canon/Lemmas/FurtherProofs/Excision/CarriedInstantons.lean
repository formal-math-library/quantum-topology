/-
Instantons of a cobordism of singular instanton homology under isomorphisms.
-/
import Canon.Lemmas.FurtherProofs.Excision.CarriedPoints
import Canon.Lemmas.FurtherProofs.Excision.StaticEquiv

/-!
# Instantons on a cobordism and isomorphisms

An isomorphism of marked connections over a cobordism, which is static on the ends and lies in the
enlarged gauge groups there, carries instantons to instantons.  It keeps their indices, their
regularity and their signs.

## Main results

* `FarTopology.Excision.CobordismData.IsInstanton.of_isStatic`: instantons.
* `FarTopology.Excision.CobordismData.IsInstanton.hasIndex_iff_of_isStatic`: the index.
* `FarTopology.Excision.CobordismData.IsInstanton.isRegular_iff_of_isStatic`: regularity.
* `FarTopology.Excision.CobordismData.IsInstanton.isInstantonSign_iff_of_isStatic`: the sign.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb GaugeAnalysis GaugeAnalysis.Marking FurtherProofs.Orbifold.Official
open FarTopology.InstantonClosed (BorderEquiv)
open FarTopology.Excision.FrameHolonomy (isBundleIso_star)
open GaugeAnalysis.TwistedOrientation (conjPair transport_conjugateBy_congr)
open SingularInstanton (Border TransportSign)
open FarTopology.Excision.TwistedFloerData (keeps_of_isInvariantPerturbation keeps_of_isTwistedIso)

noncomputable section

namespace FarTopology.Excision

/-- The perturbation on an end. -/
private theorem carriesPath_term {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S₄ w₄ : Set W} {A : BifoldAtlas 4 (𝓡 4) W S₄}
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [T2Space M] {S w : Set M} {A₃ : BifoldAtlas 3 (𝓡 3) M S}
    {g : BifoldMetric A} {g₃ : BifoldMetric A₃} {collar : ℝ × M → W} {T T' : Set ℝ}
    (e : CylindricalEnd g g₃ collar T) {α α' : MarkedConnection A₃ univ w}
    {c c' : MarkedConnection A univ w₄} (hα : e.IsAsymptotic c α T')
    (hα' : e.IsAsymptotic c' α' T') {η : EndTerm A₃ w} {π : Perturbation A₃ univ w}
    {σ : FrameZeroForm A₃} (hσ : α.bundle.IsBundleIso α'.bundle σ)
    (hπ : Keeps π α.spin α'.spin σ) (hη : Keeps η.auxiliary α.spin α'.spin σ)
    {τ : FrameZeroForm A} (hτ : c.bundle.IsBundleIso c'.bundle τ)
    (hs : ∀ i, ∀ t ∈ T, ∀ x ∈ A₃.domain i, τ (e.index i) (timeCons t x) = σ i x)
    {B B' : FrameOneForm A} (hB : c.bundle.IsConnection B) (hB' : c'.bundle.IsConnection B')
    (hc : Carries τ B B') (s : ℝ → ℝ) :
    CarriesPath T σ (fun t => (0, (2 : ℝ)⁻¹ • η.term g₃ π α.spin (s t) (e.slice B t)))
      fun t => (0, (2 : ℝ)⁻¹ • η.term g₃ π α'.spin (s t) (e.slice B' t)) := by
  intro i t ht x hx
  have h1 := carries_congr (e.isPiece.carries_slicePart hτ.1 hc ht) fun i x hx => hs i t ht x hx
  have h2 := (e.isPiece.isConnection_slicePart hα.1 ht hB).2
  have h3 := (e.isPiece.isConnection_slicePart hα'.1 ht hB').2
  have h4 : π.gradient g₃ α'.spin (e.slice B' t) =
      conjForm σ (π.gradient g₃ α.spin (e.slice B t)) := hπ.gradient_eq_of_carries hσ h2 h3 h1
  have h5 : η.auxiliary.gradient g₃ α'.spin (e.slice B' t) =
      conjForm σ (η.auxiliary.gradient g₃ α.spin (e.slice B t)) :=
    hη.gradient_eq_of_carries hσ h2 h3 h1
  refine ⟨by simp [conjPair], funext fun μ => ?_⟩
  simp only [EndTerm.term, h4, h5, Pi.add_apply, Pi.smul_apply, conjForm, conjPair, mul_add,
    add_mul, mul_smul_end3, smul_mul_end3]

/-- The derivative of a conjugated function. -/
private theorem deriv_conj {T : End3} (hT : star T * T = 1) (f : ℝ → End3) (t : ℝ) :
    deriv (fun s => T * f s * star T) t = T * deriv f t * star T := by
  by_cases hf : DifferentiableAt ℝ f t
  · exact ((hf.hasDerivAt.const_mul T).mul_const (star T)).deriv
  · rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt fun h => hf ?_,
      mul_zero, zero_mul]
    have h1 := (h.const_mul (star T)).mul_const T
    simpa only [← mul_assoc, hT, one_mul, mul_assoc _ (star T) T, mul_one] using h1

namespace ComplexField

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S₄ : Set W}
  {A : BifoldAtlas 4 (𝓡 4) W S₄} {g : BifoldMetric A} (J : ComplexField g) {P Q : BifoldBundle A}
  {τ : FrameZeroForm A} (hτ : P.IsBundleIso Q τ)

/-- The complex structure on one-forms commutes with isomorphisms. -/
theorem oneFormI_oneFormEquiv (u : FrameOneForm A) :
    J.oneFormI (oneFormEquiv hτ u) = oneFormEquiv hτ (J.oneFormI u) := by
  funext i z μ
  refine (congrArg Neg.neg (TwistedOrientation.sum_smul_conj (extendByOne τ i z)
    (star (extendByOne τ i z)) (fun ν => J.toFun i z ν μ) (u i z))).trans ?_
  rw [← neg_mul_end3, ← mul_neg_end3]
  rfl

/-- The complex structure on pairs commutes with isomorphisms. -/
theorem valueI_valueEquiv (v : FrameZeroForm A × FrameTwoForm A) :
    J.valueI (valueEquiv hτ v) = valueEquiv hτ (J.valueI v) := by
  refine Prod.ext (funext fun i => funext fun z => ?_)
    (funext fun i => funext fun z => funext fun μ => funext fun ν => ?_)
  · show _ = extendByOne τ i z * (J.valueI v).1 i z * star (extendByOne τ i z)
    simp only [valueI, mul_neg_end3, neg_mul_end3, Finset.mul_sum, Finset.sum_mul, mul_smul_end3,
      smul_mul_end3]
    rfl
  · show _ = extendByOne τ i z * (J.valueI v).2 i z μ ν * star (extendByOne τ i z)
    simp only [valueI, mul_sub, sub_mul, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul,
      mul_smul_end3, smul_mul_end3]
    rfl

end ComplexField

namespace CobordismData

variable {X X' : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
  {φ' : AddSubgroup (signClasses X'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData X φ} {b : TwistedFloerData X' φ'} {left : ℝ × X.Y → W}
  {right : ℝ × X'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  {E : CobordismData a b left right S₄ w₄ φ₄}

section Operators

variable {α α' : MarkedConnection a.atlas univ X.curve}
  {β β' : MarkedConnection b.atlas univ X'.curve} {c c' : MarkedConnection E.atlas univ w₄}
  {σ : FrameZeroForm a.atlas} {ρ : FrameZeroForm b.atlas} {τ : FrameZeroForm E.atlas}
  (hσ : IsTwistedIso φ α α' σ) (hρ : IsTwistedIso φ' β β' ρ)
  (hτ : c.bundle.IsBundleIso c'.bundle τ) (hs : E.IsStatic τ σ ρ)
  (hα : E.leftEnd.IsAsymptotic c α (Iic (-2))) (hα' : E.leftEnd.IsAsymptotic c' α' (Iic (-2)))
  (hβ : E.rightEnd.IsAsymptotic c β (Ici 2)) (hβ' : E.rightEnd.IsAsymptotic c' β' (Ici 2))
include hσ hρ hτ hs hα hα' hβ hβ'

/-- The perturbation at corresponding connections. -/
private theorem perturb_eq {B B' : FrameOneForm E.atlas} (hB : c.bundle.IsConnection B)
    (hB' : c'.bundle.IsConnection B') (hc : Carries τ B B') :
    E.perturb α' β' c' B' = conjTwoForm (extendByOne τ) (E.perturb α β c B) := by
  simp only [perturb, Supplements.IsBetween, endsPerturbation, hα, hβ, hα', hβ', and_self,
    if_true]
  exact congrArg Prod.snd (hs.endsForm_eq hτ
    (carriesPath_term E.leftEnd hα hα' hσ.1 (keeps_of_isTwistedIso hσ)
      (keeps_of_isInvariantPerturbation E.isInvariant_left hσ) hτ hs.1 hB hB' hc _)
    (carriesPath_term E.rightEnd hβ hβ' hρ.1 (keeps_of_isTwistedIso hρ)
      (keeps_of_isInvariantPerturbation E.isInvariant_right hρ) hτ hs.2 hB hB' hc _))

variable (hτ' : Carries τ c.form c'.form)
include hτ'

/-- The linearised operator on smooth one-forms. -/
private theorem operator_eq {u : FrameOneForm E.atlas} (hu : c.bundle.IsOneForm u) :
    linearised.operator E.metric c'.form (E.perturb α' β' c') (oneFormEquiv hτ u) =
      valueEquiv hτ (linearised.operator E.metric c.form (E.perturb α β c) u) := by
  have h1 := isBundleIso_extendByOne hτ
  have h2 : Carries (extendByOne τ) c.form c'.form :=
    carries_congr hτ' fun i x hx => (extendByOne_of_mem hx).symm
  refine Prod.ext (funext fun i => funext fun z => ?_)
    (funext fun i => funext fun z => funext fun μ => funext fun ν => ?_)
  · show _ = extendByOne τ i z * (linearised.operator E.metric c.form _ u).1 i z *
      star (extendByOne τ i z)
    by_cases hz : z ∈ E.atlas.domain i
    · simp only [linearised.operator, if_pos hz, mul_neg_end3, neg_mul_end3]
      exact congrArg Neg.neg (covAdjoint_conjForm h1 hz h2 hu E.metric)
    · simp only [linearised.operator, if_neg hz, mul_zero, zero_mul]
  · show _ = extendByOne τ i z * (linearised.operator E.metric c.form _ u).2 i z μ ν *
      star (extendByOne τ i z)
    by_cases hz : z ∈ E.atlas.domain i
    · have h3 (r : ℝ) : E.perturb α' β' c' (c'.form + r • oneFormEquiv hτ u) i z μ ν =
          extendByOne τ i z * E.perturb α β c (c.form + r • u) i z μ ν *
            star (extendByOne τ i z) :=
        congrFun (congrFun (congrFun (congrFun (perturb_eq hσ hρ hτ hs hα hα' hβ hβ'
          (isConnection_add c.isConnection (isOneForm_smul r hu))
          (isConnection_add c'.isConnection (isOneForm_smul r (isOneForm_conjForm h1 hu)))
          (carries_congr (carries_add_smul h1.2.1 h2 u r) fun i x hx => extendByOne_of_mem hx))
            i) z) μ) ν
      simp only [linearised.operator, if_pos hz, h3, deriv_conj (h1.2.1 i z hz).1, mul_add, add_mul]
      exact congrArg (· + _) (selfDual_conj E.metric (covCurl_conjForm h1 hz h2 hu) μ ν)
    · simp only [linearised.operator, if_neg hz, mul_zero, zero_mul]

/-- **The linearised operator.** -/
private theorem linearised_eq (u : FrameOneForm E.atlas) :
    E.linearised α' β' c' (oneFormEquiv hτ u) = valueEquiv hτ (E.linearised α β c u) :=
  extendForms_oneFormEquiv hτ
    (fun _ hu => operator_eq hσ hρ hτ hs hα hα' hβ hβ' hτ' hu) u

/-- **The deformed operator.** -/
private theorem deformed_eq (r : W → ℝ) (u : FrameOneForm E.atlas) :
    E.deformed α' β' c' r (oneFormEquiv hτ u) = valueEquiv hτ (E.deformed α β c r u) := by
  have h1 (u) := linearised_eq hσ hρ hτ hs hα hα' hβ hβ' hτ' u
  have h2 (v : FrameZeroForm E.atlas × FrameTwoForm E.atlas) :
      deformed.doubled (valueEquiv hτ v) = valueEquiv hτ (deformed.doubled v) :=
    have h3 (T S y : End3) : (2 : ℝ) • (T * y * S) = T * ((2 : ℝ) • y) * S := by
      rw [mul_smul_end3, smul_mul_end3]
    Prod.ext rfl (funext fun i => funext fun z => funext fun μ => funext fun ν => h3 _ _ _)
  simp only [deformed, h1, h2, E.complexField.oneFormI_oneFormEquiv,
    E.complexField.valueI_valueEquiv]
  refine Prod.ext (funext fun i => funext fun z => ?_)
    (funext fun i => funext fun z => funext fun μ => funext fun ν => ?_)
  · show _ = _ * (_ • _ - _ • _) * _
    simp only [mul_sub, sub_mul, mul_smul_end3, smul_mul_end3]
    rfl
  · show _ = _ * (_ • _ - _ • _) * _
    simp only [mul_sub, sub_mul, mul_smul_end3, smul_mul_end3]
    rfl

end Operators

/-! ### Indices and signs -/

section Framings

variable {U U' T T' : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup U'] [Module ℝ U']
  [AddCommGroup T] [Module ℝ T] [AddCommGroup T'] [Module ℝ T'] {U0 : Set U} {T0 : Set T}
  {Q0 : Set (U → ℝ)} {U0' : Set U'} {T0' : Set T'} {Q0' : Set (U' → ℝ)}
  (C : BorderEquiv U0 T0 Q0 U0' T0' Q0')

/-- Indices correspond. -/
private theorem framed_push {D : U → T} {D' : U' → T'} (hD : ∀ u, D' (C.unknown u) = C.rhs (D u))
    {d : ℤ} (h : HasIndex.Framed D U0 T0 Q0 d) : HasIndex.Framed D' U0' T0' Q0' d :=
  have ⟨hl, f, hd, hf⟩ := h
  ⟨C.isLinearOn hD hl, C.push f, hd, (C.isFraming_push_iff hD f).2 hf⟩

/-- Signs of transports to complex framings correspond. -/
private theorem sign_push {ι : Type*} {D : ι → U → T} {D' : ι → U' → T'}
    (hD : ∀ i u, D' i (C.unknown u) = C.rhs (D i u)) {J : U → U} {J₁ : T → T} {J' : U' → U'}
    {J₁' : T' → T'} (hJ : ∀ u, J' (C.unknown u) = C.unknown (J u))
    (hJ₁ : ∀ w, J₁' (C.rhs w) = C.rhs (J₁ w)) (hT : ∀ w ∈ T0, ∀ w' ∈ T0, w - w' ∈ T0)
    (h0 : (0 : T) ∈ T0) {i : ι} {r : ℝ → ℝ → ι} {f g : ℝ → Border U T} {f' g' : ℝ → Border U' T'}
    (hf : ∀ t, C.push (f t) = f' t) (hg : ∀ t, C.push (g t) = g' t) {s : ℤ}
    (h : ∃ b : Border U T, b.IsComplexFraming (D i) J J₁ U0 T0 Q0 ∧
      ∀ᶠ t in atTop, TransportSign (fun l => D (r t l)) U0 T0 Q0 (f t) (b.append (g t)) s) :
    ∃ b : Border U' T', b.IsComplexFraming (D' i) J' J₁' U0' T0' Q0' ∧
      ∀ᶠ t in atTop,
        TransportSign (fun l => D' (r t l)) U0' T0' Q0' (f' t) (b.append (g' t)) s := by
  obtain ⟨b, hb, h⟩ := h
  refine ⟨C.push b, C.isComplexFraming_push (fun u _ => hD i u) hJ hJ₁ hb, h.mono fun t ht => ?_⟩
  rw [← hf, ← hg, ← C.push_append]
  exact C.transportSign_push hT h0 (fun l u => hD _ u) ht

end Framings

section Places

omit [T2Space W] [IsManifold (𝓡 4) ∞ W] in
/-- Paths on an end, cut off towards the compact part, under isomorphisms. -/
private theorem smul_oneFormPath {A : BifoldAtlas 4 (𝓡 4) W S₄} {g : BifoldMetric A} {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S : Set M}
    {A₃ : BifoldAtlas 3 (𝓡 3) M S} {g₃ : BifoldMetric A₃} {collar : ℝ × M → W} {T : Set ℝ}
    (e : CylindricalEnd g g₃ collar T) {P Q : BifoldBundle A} {τ : FrameZeroForm A}
    (hτ : P.IsBundleIso Q τ) {σ : FrameZeroForm A₃}
    (hs : ∀ i, ∀ t ∈ T, ∀ x ∈ A₃.domain i, τ (e.index i) (timeCons t x) = σ i x) {r t : ℝ}
    (hr : t ∉ T → r = 0) (u : FrameOneForm A) :
    r • e.oneFormPath ((oneFormEquiv hτ).symm u) t =
      conjPair (fun i x => star (extendByOne σ i x)) (r • e.oneFormPath u t) := by
  have h1 (i : A₃.Index) (x : Coord 3) (y : End3) :
      r • (extendByOne (fun i x => star (τ i x)) (e.index i) (timeCons t x) * y *
        star (extendByOne (fun i x => star (τ i x)) (e.index i) (timeCons t x))) =
      star (extendByOne σ i x) * (r • y) * star (star (extendByOne σ i x)) := by
    by_cases ht : t ∈ T
    · have h2 : extendByOne (fun i x => star (τ i x)) (e.index i) (timeCons t x) =
          star (extendByOne σ i x) := by
        by_cases hx : x ∈ A₃.domain i
        · rw [extendByOne_of_mem (e.isPiece.timeCons_mem ht hx), extendByOne_of_mem hx,
            hs i t ht x hx]
        · rw [extendByOne_of_notMem hx, extendByOne_of_notMem fun h => hx ?_, star_one]
          rw [e.domain_index] at h
          exact h.2
      rw [h2, mul_smul_end3, smul_mul_end3]
    · rw [hr ht, FlatModel.zero_smul_end, FlatModel.zero_smul_end, mul_zero, zero_mul]
  exact Prod.ext (funext fun i => funext fun x => h1 i x _)
    (funext fun i => funext fun x => funext fun μ => h1 i x _)

/-- Paths which are placed on an end. -/
private theorem carriesPath_smul {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S : Set M} {A₃ : BifoldAtlas 3 (𝓡 3) M S}
    (T : Set ℝ) (σ : FrameZeroForm A₃) (r s : ℝ → ℝ) (v : PairPaths A₃) :
    CarriesPath T σ (fun t => r t • v (s t))
      fun t => r t • conjugateBy (extendByOne σ) v (s t) := fun i t _ x hx => by
  have h1 (y : End3) : r t • (extendByOne σ i x * y * star (extendByOne σ i x)) =
      σ i x * (r t • y) * star (σ i x) := by
    rw [extendByOne_of_mem hx, mul_smul_end3, smul_mul_end3]
  exact ⟨h1 _, funext fun μ => h1 _⟩

private theorem carriesPath_zero {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S : Set M} {A₃ : BifoldAtlas 3 (𝓡 3) M S}
    (T : Set ℝ) (σ : FrameZeroForm A₃) : CarriesPath T σ 0 0 := fun i t _ x _ => by
  have h1 : (0 : End3) = σ i x * 0 * star (σ i x) := by rw [mul_zero, zero_mul]
  exact ⟨h1, funext fun μ => h1⟩

variable {c c' : MarkedConnection E.atlas univ w₄} {σ : FrameZeroForm a.atlas}
  {ρ : FrameZeroForm b.atlas} {τ : FrameZeroForm E.atlas} (hs : E.IsStatic τ σ ρ)
  (hτ : c.bundle.IsBundleIso c'.bundle τ) (ε T : ℝ)
include hs hτ

/-- Framings which are placed at the first end. -/
private theorem push_placeEarly (f : Border (PairPaths a.atlas) (PairPaths a.atlas)) :
    (hs.borderEquiv hτ ε).push (E.placeEarly c T f) = E.placeEarly c' T (f.transport
      (conjugateBy (extendByOne σ)) (conjugateBy fun i x => star (extendByOne σ i x))) := by
  obtain ⟨m, n, ψ, Q, M⟩ := f
  have h1 (v : PairPaths a.atlas) : valueEquiv hτ (endsForm E.leftEnd E.rightEnd c.bundle
      (placeEarly.moved T v) 0) = endsForm E.leftEnd E.rightEnd c'.bundle
        (placeEarly.moved T (conjugateBy (extendByOne σ) v)) 0 :=
    (hs.endsForm_eq hτ (carriesPath_smul _ σ _ _ v) (carriesPath_zero _ ρ)).symm
  have h2 (u : FrameOneForm E.atlas) :
      placeEarly.back T (E.leftEnd.oneFormPath ((oneFormEquiv hτ).symm u)) =
        conjugateBy (fun i x => star (extendByOne σ i x))
          (placeEarly.back T (E.leftEnd.oneFormPath u)) :=
    funext fun t => smul_oneFormPath E.leftEnd hτ hs.1 (fun ht =>
      Real.smoothTransition.zero_of_nonpos (by linarith [show -1 ≤ t - T from not_lt.1 ht])) u
  show (⟨m, n, fun j => valueEquiv hτ (endsForm _ _ _ (placeEarly.moved T (ψ j)) 0), fun u =>
    Q (placeEarly.back T (E.leftEnd.oneFormPath ((oneFormEquiv hτ).symm u))), M⟩ : Border _ _) = _
  simp only [h1, h2]
  rfl

/-- Framings which are placed at the second end. -/
private theorem push_placeLate (f : Border (PairPaths b.atlas) (PairPaths b.atlas)) :
    (hs.borderEquiv hτ ε).push (E.placeLate c T f) = E.placeLate c' T (f.transport
      (conjugateBy (extendByOne ρ)) (conjugateBy fun i x => star (extendByOne ρ i x))) := by
  obtain ⟨m, n, ψ, Q, M⟩ := f
  have h1 (v : PairPaths b.atlas) : valueEquiv hτ (endsForm E.leftEnd E.rightEnd c.bundle 0
      (placeLate.moved T v)) = endsForm E.leftEnd E.rightEnd c'.bundle 0
        (placeLate.moved T (conjugateBy (extendByOne ρ) v)) :=
    (hs.endsForm_eq hτ (carriesPath_zero _ σ) (carriesPath_smul _ ρ _ _ v)).symm
  have h2 (u : FrameOneForm E.atlas) :
      placeLate.back T (E.rightEnd.oneFormPath ((oneFormEquiv hτ).symm u)) =
        conjugateBy (fun i x => star (extendByOne ρ i x))
          (placeLate.back T (E.rightEnd.oneFormPath u)) :=
    funext fun t => smul_oneFormPath E.rightEnd hτ hs.2 (fun ht =>
      Real.smoothTransition.zero_of_nonpos (by linarith [show t - -T ≤ 1 from not_lt.1 ht])) u
  show (⟨m, n, fun j => valueEquiv hτ (endsForm _ _ _ 0 (placeLate.moved T (ψ j))), fun u =>
    Q (placeLate.back T (E.rightEnd.oneFormPath ((oneFormEquiv hτ).symm u))), M⟩ : Border _ _) = _
  simp only [h1, h2]
  rfl

end Places

section Instantons

variable {p p' : a.OrientedPoint} {q q' : b.OrientedPoint} {σ : FrameZeroForm a.atlas}
  {ρ : FrameZeroForm b.atlas} {c c' : MarkedConnection E.atlas univ w₄} {τ : FrameZeroForm E.atlas}
  (hp : p.IsCarried p' σ) (hq : q.IsCarried q' ρ) (hτ : c.bundle.IsBundleIso c'.bundle τ)
  (hτ' : Carries τ c.form c'.form) (hs : E.IsStatic τ σ ρ)
  (h : E.IsInstanton p.connection q.connection c)
  (hα : E.leftEnd.IsAsymptotic c' p'.connection (Iic (-2)))
  (hβ : E.rightEnd.IsAsymptotic c' q'.connection (Ici 2))
include hp hq hτ hτ' hs h hα hβ

/-- **Instantons** are carried along isomorphisms. -/
theorem IsInstanton.of_isStatic : E.IsInstanton p'.connection q'.connection c' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨hα, hβ, fun i z hz μ ν => ?_⟩
  rw [selfDual_conj E.metric (curvature_eq_conj hτ hz hτ' c.isConnection c'.isConnection),
    perturb_eq hp.1 hq.1 hτ hs h1 hα h2 hβ c.isConnection c'.isConnection hτ']
  simp only [conjTwoForm, extendByOne_of_mem hz]
  rw [← add_mul, ← mul_add, h3 i z hz, mul_zero, zero_mul]

/-- The index is kept. -/
theorem IsInstanton.hasIndex_iff_of_isStatic (d : ℤ) :
    E.HasIndex p.connection q.connection c d ↔ E.HasIndex p'.connection q'.connection c' d := by
  have hD := linearised_eq hp.1 hq.1 hτ hs h.1 hα h.2.1 hβ hτ'
  exact eventually_congr (.of_forall fun ε => ⟨framed_push (hs.borderEquiv hτ ε) hD,
    framed_push (hs.borderEquiv hτ ε).symm ((hs.borderEquiv hτ ε).symm_apply hD)⟩)

/-- Regularity is kept. -/
theorem IsInstanton.isRegular_iff_of_isStatic :
    E.IsRegular p.connection q.connection c ↔ E.IsRegular p'.connection q'.connection c' := by
  have hD := linearised_eq hp.1 hq.1 hτ hs h.1 hα h.2.1 hβ hτ'
  refine eventually_congr (.of_forall fun ε => ?_)
  set C := hs.borderEquiv hτ ε
  exact ⟨fun ⟨hl, f, hm, hf⟩ =>
      ⟨C.isLinearOn hD hl, C.push f, hm, (C.isFraming_push_iff hD f).2 hf⟩,
    fun ⟨hl, f, hm, hf⟩ => ⟨C.symm.isLinearOn (C.symm_apply hD) hl, C.symm.push f, hm,
      (C.symm.isFraming_push_iff (C.symm_apply hD) f).2 hf⟩⟩

/-- **The sign** is kept. -/
theorem IsInstanton.isInstantonSign_iff_of_isStatic (ε : ℤ) :
    E.IsInstantonSign c p q ε ↔ E.IsInstantonSign c' p' q' ε := by
  have hD := deformed_eq hp.1 hq.1 hτ hs h.1 hα h.2.1 hβ hτ'
  refine eventually_congr (.of_forall fun δ => ?_)
  set C := hs.borderEquiv hτ δ
  have h1 (T : ℝ) : C.push (E.placeEarly c T p.framing) = E.placeEarly c' T p'.framing := by
    rw [push_placeEarly hs hτ, hp.2, transport_conjugateBy_congr p.isFraming (τ' := σ)
      fun i x hx => extendByOne_of_mem hx]
  have h2 (T : ℝ) : C.push (E.placeLate c T q.framing) = E.placeLate c' T q'.framing := by
    rw [push_placeLate hs hτ, hq.2, transport_conjugateBy_congr q.isFraming (τ' := ρ)
      fun i x hx => extendByOne_of_mem hx]
  have hT {P : BifoldBundle E.atlas} : (∀ v ∈ weightedValues E.leftEnd E.rightEnd P δ,
      ∀ w ∈ weightedValues E.leftEnd E.rightEnd P δ,
        v - w ∈ weightedValues E.leftEnd E.rightEnd P δ) ∧
          0 ∈ weightedValues E.leftEnd E.rightEnd P δ := by
    obtain ⟨F, hF⟩ := exists_submodule_weightedValues E.leftEnd E.rightEnd δ P
    exact hF ▸ ⟨fun v hv w hw => F.sub_mem hv hw, F.zero_mem⟩
  exact ⟨sign_push C hD (E.complexField.oneFormI_oneFormEquiv hτ)
      (E.complexField.valueI_valueEquiv hτ) hT.1 hT.2 h1 h2,
    sign_push C.symm (fun r => C.symm_apply (hD r))
      (E.complexField.oneFormI_oneFormEquiv (isBundleIso_star hτ))
      (E.complexField.valueI_valueEquiv (isBundleIso_star hτ)) hT.1 hT.2
      (fun T => h1 T ▸ C.symm_push _) fun T => h2 T ▸ C.symm_push _⟩

end Instantons

end CobordismData

end FarTopology.Excision
