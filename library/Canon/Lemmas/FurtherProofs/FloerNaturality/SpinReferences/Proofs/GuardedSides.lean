/-
Guarded settings are settings of lower and upper circles.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.SpinReferences.Proofs.GuardedSettings
import Canon.Lemmas.FurtherProofs.FloerNaturality.SurfaceEdges.Proofs.StepSettings

/-!
# Guarded settings are sided

Let each two families of circles come with a set of tuples that discs and triangles with torsion
corners respect, and let the index of a loop at such a tuple be the pairing of its domain.  Then the
families of a guarded setting are lower and upper circles for these tuples.

## Main definitions

* `FurtherProofs.FloerNaturality.IsPairedSystem`: the conditions on the tuples.

## Main results

* `FurtherProofs.FloerNaturality.AreGuarded.hasDomainGuard`: guards at the tuples.
* `FurtherProofs.FloerNaturality.isSidedClass_isGuardedSetting`: guarded settings are sided.
-/

open Set Function Filter HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality Manifold3
open FloerAnalysis.Isotopy
open FloerAnalysis.FlavourLevels (IsClassClosed)

noncomputable section

namespace FurtherProofs.FloerNaturality

section Lifts

variable {X : Type} [TopologicalSpace X] {κ ι : Type*} [Fintype κ] [Fintype ι]
  {F : κ → CutFamily X ι} {w : X} {U : Set κ} {q : (κ → ι → ℤ) × C(X, ℝ)}

/-- A lift without coefficients has value zero. -/
theorem cutValue_eq_zero [PreconnectedSpace X] (hq : q ∈ cutLifts F w) (h0 : q.1 = 0) (x : X) :
    cutValue F x q = 0 := by
  have hv : ∀ x, cutValue F x q = q.2 x := fun x => by
    simp [cutValue, h0]
  rw [← (mem_cutLifts.1 hq).2, hv, hv]
  exact eq_of_forall_exists_int q.2.continuous (fun z => by
    obtain ⟨k, hk⟩ := exists_int_cutValue hq z
    exact ⟨k, by rw [hk, hv]⟩) x w

/-- **The periodic domains of a pair** of the families have lifts. -/
theorem mem_cutLifts_of_isPeriodicLift [DecidableEq κ] {a b : κ} {v u : ι → ℤ}
    {L : C(X, ℝ)} (hL : IsPeriodicLift (F a) (F b) {w} v u L) :
    (Pi.single a v + Pi.single b u, L) ∈ cutLifts F w ∧
      ∀ x, cutValue F x (Pi.single a v + Pi.single b u, L) = liftValue (F a) (F b) v u L x := by
  have hsum : ∀ x, ∑ d, (F d).combo ((Pi.single a v + Pi.single b u : κ → ι → ℤ) d) x =
      (F a).combo v x + (F b).combo u x := fun x => by
    have h : ∀ (e : κ) (t : ι → ℤ), ∑ d, (F d).combo ((Pi.single e t : κ → ι → ℤ) d) x =
        (F e).combo t x := fun e t => by
      rw [Finset.sum_eq_single e (fun d _ hd => by simp [hd]) fun h => absurd (Finset.mem_univ e) h,
        Pi.single_eq_same]
    simp only [Pi.add_apply, CutFamily.combo_add, Finset.sum_add_distrib, h]
  have hv : ∀ x, cutValue F x (Pi.single a v + Pi.single b u, L) =
      liftValue (F a) (F b) v u L x := fun x => congrArg (L x - ·) (hsum x)
  refine ⟨mem_cutLifts.2 ⟨?_, (hv w).trans (hL.2 w rfl)⟩, hv⟩
  ext x
  rw [cutClass_apply, hsum, realClass_apply]
  exact (hL.1 x).symm

end Lifts

variable {E : PointedDiagram} {N : ℕ} {c : Fin N → CircleFamily E}
  {χ : C(E.Surface, AddCircle (1 : ℝ)) →+ ℝ} {m : Fin E.k}

section Domains

variable (hk : E.k = 1) (h : AreFamilies E c) {F : Fin N → CutFamily E.Surface (Fin E.d)}
  (hF : ∀ a, (F a).union = circleSet (c a))
include hk h hF

/-- Periodic domains of two of the families have lifts. -/
theorem AreFamilies.exists_isPeriodicLift {a b : Fin N} (hab : a ≠ b) {P : E.Surface → ℤ}
    (hP : IsPeriodicDomain univ (circleSet (c a)) (circleSet (c b)) (range E.w) P) :
    ∃ v u L, IsPeriodicLift (F a) (F b) {E.w m} v u L ∧
      ∀ x ∉ (F a).union ∪ (F b).union, liftValue (F a) (F b) v u L x = P x := by
  have hlc : LocallyConnectedSpace E.Surface := ChartedSpace.locallyConnectedSpace ℂ _
  refine exists_periodicLift_of_isPeriodicDomain (singleton_subset_iff.2 ?_)
    (by rwa [hF, hF, ← range_w_eq_singleton hk E.w m])
    (exists_crossingCharts (h.multi.isCurveFamily_curve a) (h.multi.isCurveFamily_curve b)
      (h.crosses a b hab) (hF a) (hF b))
  rw [hF, hF]
  exact fun hm => hm.elim ((h.isDiagramFamily a).w_notMem m) ((h.isDiagramFamily b).w_notMem m)

/-- **Sums of periodic domains of pairs** have lifts. -/
theorem AreFamilies.exists_mem_cutLifts {U : Set (Fin N)} {P : E.Surface → ℤ}
    (hP : P ∈ blockDomains h.multi U) : ∃ q ∈ cutLifts F (E.w m), (∀ a ∉ U, q.1 a = 0) ∧
      ∀ x ∉ ⋃ a, (F a).union, cutValue F x q = P x := by
  induction hP using AddSubgroup.closure_induction with
  | mem P hP =>
    obtain ⟨a, ha, b, hb, hab, hP⟩ := hP
    obtain ⟨v, u, L, hL, hv⟩ := h.exists_isPeriodicLift (m := m) hk hF hab hP
    obtain ⟨hq, hqv⟩ := mem_cutLifts_of_isPeriodicLift hL
    refine ⟨_, hq, fun d hd => ?_, fun x hx => (hqv x).trans (hv x fun hx' => hx ?_)⟩
    · have hda : d ≠ a := fun e => hd (e ▸ ha)
      have hdb : d ≠ b := fun e => hd (e ▸ hb)
      simp [hda, hdb]
    · exact hx'.elim (fun hx' => mem_iUnion.2 ⟨a, hx'⟩) fun hx' => mem_iUnion.2 ⟨b, hx'⟩
  | zero => exact ⟨0, zero_mem _, fun _ _ => rfl, fun x _ => by simp⟩
  | add P P' _ _ ih ih' =>
    obtain ⟨q, hq, hU, hv⟩ := ih
    obtain ⟨q', hq', hU', hv'⟩ := ih'
    exact ⟨q + q', add_mem hq hq', fun a ha => by simp [hU a ha, hU' a ha],
      fun x hx => by simp [hv x hx, hv' x hx]⟩
  | neg P _ ih =>
    obtain ⟨q, hq, hU, hv⟩ := ih
    exact ⟨-q, neg_mem hq, fun a ha => by simp [hU a ha], fun x hx => by simp [hv x hx]⟩

end Domains

variable {f : Flavour} {T T' U : Set (Fin N)}

section Pairing

variable {X : Type} [TopologicalSpace X] {κ ι : Type*} [Fintype κ] [Fintype ι]
  {F : κ → CutFamily X ι} {w : X} {V : Set κ} {q : (κ → ι → ℤ) × C(X, ℝ)}
  {χ : C(X, AddCircle (1 : ℝ)) →+ ℝ}

/-- The pairing of a lift for the lower families alone is zero. -/
theorem sidePairing_eq_zero (hχ : ∀ g, χ (realClass g) = 0) (hq : q ∈ cutLifts F w)
    (hV : ∀ a ∉ V, q.1 a = 0) : sidePairing χ F V q.1 = 0 := by
  have e : V.indicator q.1 = q.1 := indicator_eq_self.2 fun a ha => by_contra fun h => ha (hV a h)
  show -χ (cutClass F (V.indicator q.1)) = 0
  rw [e, ← (mem_cutLifts.1 hq).1, hχ, neg_zero]

/-- The pairing of coefficients for the upper families alone is zero. -/
theorem sidePairing_eq_zero_of_upper (hV : ∀ a ∈ V, q.1 a = 0) : sidePairing χ F V q.1 = 0 := by
  have e : V.indicator q.1 = 0 := indicator_eq_zero.2 <| disjoint_left.2 fun a ha h => ha (hV a h)
  show -χ (cutClass F (V.indicator q.1)) = 0
  rw [e, map_zero, map_zero, neg_zero]

end Pairing

namespace AreGuarded

variable (hg : AreGuarded χ m f c T T') (hk : E.k = 1) (hχ : ∀ g, χ (realClass g) = 0)
  (h : AreFamilies E c)
include hg hk hχ h

/-- **Periodic domains of families on one side** have both signs. -/
theorem eq_zero (hU : U ⊆ T ∪ T') (hU' : U ⊆ T ∨ Disjoint T U) : ∀ P ∈ blockDomains h.multi U,
    (∀ p ∉ ⋃ a, familySet h.multi.curve a, 0 ≤ P p) →
      ∀ p ∉ ⋃ a, familySet h.multi.curve a, P p = 0 := by
  have : ConnectedSpace E.Surface := E.isOfType.connectedSpace
  obtain ⟨F, hF, hg⟩ := hg
  have hc : ⋃ a, (F a).union = ⋃ a, familySet h.multi.curve a := iUnion_congr hF
  intro P hP hpos p hp
  obtain ⟨q, hq, hqU, hv⟩ := h.exists_mem_cutLifts (m := m) hk hF hP
  rw [← hc] at hpos hp
  have h0 : sidePairing χ F T q.1 = 0 := hU'.elim
    (fun hU' => sidePairing_eq_zero hχ hq fun a ha => hqU a fun h => ha (hU' h))
    fun hU' => sidePairing_eq_zero_of_upper fun a ha => hqU a (disjoint_left.1 hU' ha)
  have := cutValue_eq_zero hq (hg q hq (fun a ha => hqU a fun h => ha (hU h)) 0 (by rw [h0]; simp)
    (.inr rfl) fun x hx => by rw [hv x hx]; exact_mod_cast hpos x hx) p
  rw [hv p hp] at this
  exact_mod_cast this

/-- **The generators of a lower and an upper family have guards** when the index of a loop is the
pairing of its domain. -/
theorem hasDomainGuard (hd : Disjoint T T') {a b : Fin N} (ha : a ∈ T) (hb : b ∈ T')
    {S : Set (h.multi.Generator a b)}
    (hS : ∀ x ∈ S, ∀ (φ : h.multi.DiscClass x x) (μ : ℤ) (g : E.Surface → ℤ),
      IsMaslovIndex (range ∘ c a) (range ∘ c b) φ μ → IsDomain (range ∘ c a) (range ∘ c b) φ g →
        ∀ (F G : CutFamily E.Surface (Fin E.d)) (v u L), F.union = circleSet (c a) →
          G.union = circleSet (c b) → IsPeriodicLift F G {E.w m} v u L →
          (∀ p ∉ F.union ∪ G.union, liftValue F G v u L p = g p - g (E.w m)) →
            ((μ - 2 * g (E.w m) : ℤ) : ℝ) = -χ (comboClass F v)) {W : Set E.Surface}
    (hW : (-1 : ℤ) ∈ f.levels ∨ E.w m ∈ W) :
    HasDomainGuard h.multi (blockDomains h.multi T ⊔ blockDomains h.multi T') W S := by
  have : ConnectedSpace E.Surface := E.isOfType.connectedSpace
  obtain ⟨F, hF, hg⟩ := hg
  have hc : ⋃ a, (F a).union = ⋃ a, familySet h.multi.curve a := iUnion_congr hF
  have hab : a ≠ b := fun e => disjoint_left.1 hd ha (e ▸ hb)
  intro x hx φ k g P hP hμ hg' hgW hle
  obtain ⟨P₁, hP₁, P₂, hP₂, rfl⟩ := AddSubgroup.mem_sup.1 hP
  obtain ⟨q₁, hq₁, hqU₁, hv₁⟩ := h.exists_mem_cutLifts (m := m) hk hF hP₁
  obtain ⟨q₂, hq₂, hqU₂, hv₂⟩ := h.exists_mem_cutLifts (m := m) hk hF hP₂
  obtain ⟨v, u, L, hL, hv⟩ := h.exists_isPeriodicLift (m := m) hk hF hab
    (hg'.isPeriodicDomain_sub_const (h.multi.isCurveFamily_curve a).isClosed_range
      (h.multi.isCurveFamily_curve b).isClosed_range (n := g (E.w m)) fun p hp => by
        rw [range_w_eq_singleton hk E.w m] at hp
        rw [mem_singleton_iff.1 hp])
  obtain ⟨hq₀, hqv⟩ := mem_cutLifts_of_isPeriodicLift hL
  have hp := hS x hx φ _ g hμ hg' _ _ v u L (hF a) (hF b) hL fun p hp =>
    (hv p hp).trans (by push_cast; rfl)
  have hsp : sidePairing χ F T (Pi.single a v + Pi.single b u) = -χ (comboClass (F a) v) := by
    have e : T.indicator (Pi.single a v + Pi.single b u : Fin N → Fin E.d → ℤ) = Pi.single a v := by
      funext d
      by_cases hd' : d ∈ T
      · rw [indicator_of_mem hd', Pi.add_apply,
          Pi.single_eq_of_ne fun e : d = b => disjoint_left.1 hd hd' (e ▸ hb), add_zero]
      · rw [indicator_of_notMem hd', Pi.single_eq_of_ne fun e : d = a => hd' (e ▸ ha)]
    show -χ (cutClass F (T.indicator _)) = _
    rw [e]
    refine congrArg (-χ ·) ?_
    ext p
    rw [cutClass_apply, Finset.sum_eq_single a (fun d _ hd => by simp [hd])
      fun h => absurd (Finset.mem_univ a) h, Pi.single_eq_same]
    rfl
  -- the values of the sum
  have hval : ∀ p ∉ ⋃ a, (F a).union,
      cutValue F p ((Pi.single a v + Pi.single b u, L) + (q₁ + q₂)) =
        ((g p + (P₁ + P₂) p - g (E.w m) : ℤ) : ℝ) := fun p hp => by
    rw [map_add, map_add, hqv, hv₁ p hp, hv₂ p hp, hv p fun hp' => hp (hp'.elim
      (fun hp' => mem_iUnion.2 ⟨a, hp'⟩) fun hp' => mem_iUnion.2 ⟨b, hp'⟩)]
    push_cast [Pi.add_apply]
    ring
  have hwU : E.w m ∉ ⋃ a, (F a).union := fun hm => (mem_iUnion.1 hm).elim fun a ha => by
    rw [hF] at ha
    exact (h.isDiagramFamily a).w_notMem m ha
  have hw0 : (P₁ + P₂) (E.w m) = 0 := by
    have h1 := hv₁ _ hwU
    have h2 := hv₂ _ hwU
    rw [(mem_cutLifts.1 hq₁).2] at h1
    rw [(mem_cutLifts.1 hq₂).2] at h2
    rw [Pi.add_apply]
    exact_mod_cast (by rw [← h1, ← h2, add_zero] : (P₁ (E.w m) + P₂ (E.w m) : ℝ) = 0)
  have hq := add_mem hq₀ (add_mem hq₁ hq₂)
  have hpair : (2 : ℝ) * (k - g (E.w m) : ℤ) =
      sidePairing χ F T ((Pi.single a v + Pi.single b u, L) + (q₁ + q₂)).1 := by
    refine Eq.trans ?_ ((map_add (sidePairing χ F T) _ _).trans (congrArg₂ (· + ·) hsp
      ((map_add (sidePairing χ F T) _ _).trans (congrArg₂ (· + ·)
        (sidePairing_eq_zero hχ hq₁ hqU₁) (sidePairing_eq_zero_of_upper fun d hd' => hqU₂ d
          (disjoint_left.1 hd hd')))))).symm
    rw [← hp]
    push_cast
    ring
  have h0 := hg _ hq (fun d hd => ?_) _ hpair (hW.imp_right fun hW => ?_) fun p hp => ?_
  · intro p hp
    rw [← hc] at hp
    have h1 := cutValue_eq_zero hq h0 p
    rw [hval p hp] at h1
    have h1 : g p + (P₁ + P₂) p - g (E.w m) = 0 := by exact_mod_cast h1
    rw [h0, map_zero] at hpair
    have h2 : k - g (E.w m) = 0 := by
      exact_mod_cast (mul_eq_zero.1 hpair).resolve_left two_ne_zero
    omega
  · have hda : d ≠ a := fun e => hd (e ▸ .inl ha)
    have hdb : d ≠ b := fun e => hd (e ▸ .inr hb)
    simp [hda, hdb, hqU₁ d fun h => hd (.inl h), hqU₂ d fun h => hd (.inr h)]
  · have := hgW _ hW
    omega
  · rw [hval p hp]
    rw [hc] at hp
    have := hle p hp
    exact_mod_cast (by omega : k - g (E.w m) ≤ g p + (P₁ + P₂) p - g (E.w m))

end AreGuarded

variable {a₀ b₀ : CircleFamily E} {S : TupleSystem E}

variable (χ m a₀ b₀ S) in
/-- The sets `S` of tuples of lower and upper families, related to `a₀` and `b₀`, are closed under
discs and under triangles with torsion corners, and the index of a loop at such a tuple is the
pairing of its domain with `χ`. -/
structure IsPairedSystem : Prop where
  /-- The sets are closed under classes of discs. -/
  closed : ∀ {N} {c : Fin N → CircleFamily E} (h : AreFamilies E c) {a b : Fin N} (hab : a ≠ b),
    AreEquivalentFamilies (E.w m) a₀ (c a) → AreEquivalentFamilies (E.w m) b₀ (c b) →
      IsClassClosed (h.multi.pair a b hab) (h.gens S a b)
  /-- Triangles of a change of the lower circles respect them. -/
  mem_lower : ∀ {N} {c : Fin N → CircleFamily E} (h : AreFamilies E c) {a' a b : Fin N}, a' ≠ a →
    a ≠ b → a' ≠ b → AreEquivalentFamilies (E.w m) a₀ (c a') →
      AreEquivalentFamilies (E.w m) a₀ (c a) → AreEquivalentFamilies (E.w m) b₀ (c b) →
        ∀ y ∈ torsionGenerators h.multi m a' a, ∀ x v, Nonempty (h.multi.TriClass y x v) →
          (x ∈ h.gens S a b ↔ v ∈ h.gens S a' b)
  /-- Triangles of a change of the upper circles respect them. -/
  mem_upper : ∀ {N} {c : Fin N → CircleFamily E} (h : AreFamilies E c) {a b b' : Fin N}, a ≠ b →
    b ≠ b' → a ≠ b' → AreEquivalentFamilies (E.w m) a₀ (c a) →
      AreEquivalentFamilies (E.w m) b₀ (c b) → AreEquivalentFamilies (E.w m) b₀ (c b') →
        ∀ y ∈ torsionGenerators h.multi m b b', ∀ x v, Nonempty (h.multi.TriClass x y v) →
          (x ∈ h.gens S a b ↔ v ∈ h.gens S a b')
  /-- The index of a loop is the pairing of its domain. -/
  pairing : ∀ {N} {c : Fin N → CircleFamily E} (h : AreFamilies E c) {a b : Fin N}, a ≠ b →
    AreEquivalentFamilies (E.w m) a₀ (c a) → AreEquivalentFamilies (E.w m) b₀ (c b) →
      ∀ x ∈ h.gens S a b, ∀ (φ : h.multi.DiscClass x x) (μ : ℤ) (g : E.Surface → ℤ),
        IsMaslovIndex (range ∘ c a) (range ∘ c b) φ μ → IsDomain (range ∘ c a) (range ∘ c b) φ g →
          ∀ (F G : CutFamily E.Surface (Fin E.d)) (v u L), F.union = circleSet (c a) →
            G.union = circleSet (c b) → IsPeriodicLift F G {E.w m} v u L →
            (∀ p ∉ F.union ∪ G.union, liftValue F G v u L p = g p - g (E.w m)) →
              ((μ - 2 * g (E.w m) : ℤ) : ℝ) = -χ (comboClass F v)

/-- **Guarded settings are sided.** -/
theorem IsGuardedSetting.isSided (hk : E.k = 1) (hχ : ∀ g, χ (realClass g) = 0)
    (ha₀ : MOV.IsSystem {E.w m} a₀) (hb₀ : MOV.IsSystem {E.w m} b₀)
    (hS : IsPairedSystem χ m a₀ b₀ S) (h : IsGuardedSetting χ m a₀ b₀ f c T T') :
    IsSided m f S c T T' := by
  have hne : ∀ a ∈ T, ∀ b ∈ T', a ≠ b := fun a ha b hb e => disjoint_left.1 h.disjoint ha (e ▸ hb)
  have guard : ∀ a ∈ T, ∀ b ∈ T', ∀ W : Set E.Surface, ((-1 : ℤ) ∈ f.levels ∨ E.w m ∈ W) →
      HasDomainGuard h.areFamilies.multi
        (blockDomains h.areFamilies.multi T ⊔ blockDomains h.areFamilies.multi T') W
        (h.areFamilies.gens S a b) := fun a ha b hb _ =>
    h.isGuarded.hasDomainGuard hk hχ h.areFamilies h.disjoint ha hb
      (hS.pairing h.areFamilies (hne a ha b hb) (h.lower a ha) (h.upper b hb))
  exact ⟨h.areFamilies, hk, hne,
    ⟨fun a ha b hb => (areEquivalentFamilies_symm (ha₀.isSmoothCircleIsotopy rfl)
      (h.lower a ha)).trans (h.lower b hb),
      h.isGuarded.eq_zero hk hχ h.areFamilies subset_union_left (.inl subset_rfl)⟩,
    ⟨fun a ha b hb => (areEquivalentFamilies_symm (hb₀.isSmoothCircleIsotopy rfl)
      (h.upper a ha)).trans (h.upper b hb),
      h.isGuarded.eq_zero hk hχ h.areFamilies subset_union_right (.inr h.disjoint)⟩,
    fun a ha b hb hab => hS.closed h.areFamilies hab (h.lower a ha) (h.upper b hb),
    fun a ha b hb => guard a ha b hb _ (.inr ⟨m, rfl⟩),
    fun hf a ha b hb => guard a ha b hb _ (.inl hf),
    fun a' ha' a ha b hb haa => hS.mem_lower h.areFamilies haa (hne a ha b hb) (hne a' ha' b hb)
      (h.lower a' ha') (h.lower a ha) (h.upper b hb),
    fun a ha b hb b' hb' hbb => hS.mem_upper h.areFamilies (hne a ha b hb) hbb (hne a ha b' hb')
      (h.lower a ha) (h.upper b hb) (h.upper b' hb')⟩

/-- **Guarded settings are a class of settings.** -/
theorem isSidedClass_isGuardedSetting (hk : E.k = 1) (hχ : ∀ g, χ (realClass g) = 0)
    (ha₀ : MOV.IsSystem {E.w m} a₀) (hb₀ : MOV.IsSystem {E.w m} b₀)
    (hS : IsPairedSystem χ m a₀ b₀ S) :
    IsSidedClass m S fun {_} => IsGuardedSetting χ m a₀ b₀ where
  isSided h := h.isSided hk hχ ha₀ hb₀ hS
  comp h he hn hT hT' := h.comp he hn hT hT'
  of_minus h := h.of_minus

end FurtherProofs.FloerNaturality
