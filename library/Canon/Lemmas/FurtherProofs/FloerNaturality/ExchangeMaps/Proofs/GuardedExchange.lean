/-
Lemmas only: guarded families of circles for several handlebodies.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerMaps.Proofs.SideMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.DualCircles
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.ExchangeSetting
import Canon.Lemmas.FurtherProofs.FloerNaturality.SpinReferences.Proofs.GuardedReferences
import Canon.Lemmas.FurtherProofs.FloerNaturality.SpinReferences.Proofs.GuardedSides
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopMaps.Proofs.TorsionSides

/-!
# Guarded families for several handlebodies

Let a handlebody with lower circles and some others with upper circles have one boundary surface.
Families of circles of these handlebodies are guarded when the periodic domains of all of them are,
for the pairing with a function of maps from the surface to the circle.  They make the settings for
exchanges between the upper handlebodies, and families that are wound often join them.

## Main definitions

* `FurtherProofs.FloerNaturality.IsGuardedFamily`: guarded families for several handlebodies.

## Main results

* `FurtherProofs.FloerNaturality.IsGuardedFamily.eventually_snoc`,
  `FurtherProofs.FloerNaturality.IsGuardedFamily.exists_common`: one more family.
* `FurtherProofs.FloerNaturality.exists_isGuardedFamily`: they exist.
* `FurtherProofs.FloerNaturality.IsGuardedFamily.isExchangeSetting`: they make exchanges.
-/

open Set Function Filter HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality Manifold3
open FloerAnalysis.Isotopy

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- **Torsion generators** of families without periodic domains of one sign. -/
theorem isSideSetting_of_eq_zero {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {f : Flavour}
    {T T' : Set (Fin N)} (hk : D.k = 1) (hne : ∀ a ∈ T, ∀ b ∈ T', a ≠ b) (hT : IsSide D m T)
    (hT' : IsSide D m T')
    (hz : ∀ P ∈ blockDomains D (T ∪ T'), (∀ p ∉ ⋃ a, familySet D.curve a, 0 ≤ P p) →
      ∀ p ∉ ⋃ a, familySet D.curve a, P p = 0) :
    IsSideSetting D m f T T' (torsionGenerators D m) :=
  have hB : blockDomains D T ⊔ blockDomains D T' ≤ blockDomains D (T ∪ T') :=
    sup_le (blockDomains_mono subset_union_left) (blockDomains_mono subset_union_right)
  have guard : ∀ W, ∀ a ∈ T, ∀ b ∈ T', HasDomainGuard D (blockDomains D T ⊔ blockDomains D T') W
      (torsionGenerators D m a b) := fun W a ha b hb =>
    HasDomainGuard.mono (hasBlockGuard_torsionGenerators (m := m) hk (hne a ha b hb) (.inl ha)
      (.inr hb) hz W) hB subset_rfl subset_rfl
  { one := hk
    ne := hne
    lower := hT
    upper := hT'
    closed := fun _ _ _ _ hab => isClassClosed_torsionGenerators m hab
    guard := guard _
    strong := fun _ => guard _
    mem_lower := fun a' ha' a ha b hb h _ hy _ _ ⟨ψ⟩ => mem_torsionGenerators_iff_lower hk m h
      (hne a ha b hb) (hne a' ha' b hb) hT.isBlock ha' ha hy ψ
    mem_upper := fun a ha b hb b' hb' h _ hy _ _ ⟨ψ⟩ => mem_torsionGenerators_iff hk m
      (hne a ha b hb) h (hne a ha b' hb') hT'.isBlock hb hb' hy ψ }

variable {E : PointedDiagram} {ι : Type*} {N n : ℕ} {χ : C(E.Surface, AddCircle (1 : ℝ)) →+ ℝ}
  {m : Fin E.k} {β : ι → CircleFamily E} {o i j : ι} {c : Fin N → CircleFamily E} {σ : Fin N → ι}

variable (χ m β o) in
/-- The families `c` are in general position, the family `a` is related to the one of its side
`σ a`, and the periodic domains of all are guarded for the pairing with `χ`, the circles of the side
`o` being the lower ones. -/
structure IsGuardedFamily (c : Fin N → CircleFamily E) (σ : Fin N → ι) : Prop where
  /-- The families are in general position. -/
  areFamilies : AreFamilies E c
  /-- The circles of each side. -/
  joined : ∀ a, AreEquivalentFamilies (E.w m) (β (σ a)) (c a)
  /-- The periodic domains are guarded. -/
  isGuarded : AreGuarded χ m .minus c (σ ⁻¹' {o}) (σ ⁻¹' {o}ᶜ)

namespace IsGuardedFamily

/-- The lower families are not upper ones. -/
theorem disjoint : Disjoint (σ ⁻¹' {o}) (σ ⁻¹' {o}ᶜ) :=
  disjoint_compl_right.preimage σ

/-- The circles of one side. -/
theorem joined_of_mem (h : IsGuardedFamily χ m β o c σ) {a : Fin N} (ha : a ∈ σ ⁻¹' {i}) :
    AreEquivalentFamilies (E.w m) (β i) (c a) :=
  mem_singleton_iff.1 (mem_preimage.1 ha) ▸ h.joined a

/-- Some of the families. -/
theorem comp (h : IsGuardedFamily χ m β o c σ) {e : Fin n → Fin N} (he : Injective e)
    (hn : 2 ≤ n) : IsGuardedFamily χ m β o (c ∘ e) (σ ∘ e) where
  areFamilies := h.areFamilies.comp he hn
  joined a := h.joined (e a)
  isGuarded := h.isGuarded.comp disjoint he (fun _ ha => ha) fun _ ha => ha

/-- **Wound families join** guarded ones, on any side. -/
theorem eventually_snoc (h : IsGuardedFamily χ m β o c σ) (hk : E.k = 1)
    (hχ : ∀ g, χ (realClass g) = 0) (hβ : MOV.IsSystem {E.w m} (β i))
    (F₀ : CutFamily E.Surface (Fin E.d)) : ∀ᶠ b in woundFamilies F₀ (E.w m) (β i),
      IsGuardedFamily χ m β o (Fin.snoc c b : Fin (N + 1) → CircleFamily E)
        (Fin.snoc σ i : Fin (N + 1) → ι) := by
  filter_upwards [h.isGuarded.eventually_snoc hk hχ h.areFamilies hβ F₀
    (disjoint (o := o) (σ := (Fin.snoc σ i : Fin (N + 1) → ι))) (by simp) (by simp)]
    with b ⟨hb, hβb, hg⟩
  refine ⟨hb, fun a => ?_, hg⟩
  cases a using Fin.lastCases with
  | last => simpa using hβb
  | cast a => simpa using h.joined a

/-- One family joins two guarded ones. -/
theorem exists_common {χ' : C(E.Surface, AddCircle (1 : ℝ)) →+ ℝ} {c' : Fin n → CircleFamily E}
    {σ' : Fin n → ι} (h : IsGuardedFamily χ m β o c σ) (h' : IsGuardedFamily χ' m β o c' σ')
    (hk : E.k = 1) (hχ : ∀ g, χ (realClass g) = 0) (hχ' : ∀ g, χ' (realClass g) = 0)
    (hβ : MOV.IsSystem {E.w m} (β i)) : ∃ b,
      IsGuardedFamily χ m β o (Fin.snoc c b : Fin (N + 1) → CircleFamily E)
        (Fin.snoc σ i : Fin (N + 1) → ι) ∧
      IsGuardedFamily χ' m β o (Fin.snoc c' b : Fin (n + 1) → CircleFamily E)
        (Fin.snoc σ' i : Fin (n + 1) → ι) := by
  obtain ⟨F, hF⟩ := exists_cutFamily_of_circles hβ.isSmoothEmbedding hβ.disjoint
  have := neBot_woundFamilies hβ hF
  exact ((h.eventually_snoc hk hχ hβ F).and (h'.eventually_snoc hk hχ' hβ F)).exists

/-- The lower families with the upper ones of one handlebody. -/
theorem isGuardedSetting (h : IsGuardedFamily χ m β o c σ) (hi : i ≠ o) :
    IsGuardedSetting χ m (β o) (β i) .minus c (σ ⁻¹' {o}) (σ ⁻¹' {i}) where
  areFamilies := h.areFamilies
  disjoint := (disjoint_singleton.2 hi.symm).preimage σ
  lower _ ha := h.joined_of_mem ha
  upper _ ha := h.joined_of_mem ha
  isGuarded := by
    have := h.isGuarded.comp (e := id) (T₁ := σ ⁻¹' {o}) (T₁' := σ ⁻¹' {i}) disjoint injective_id
      (fun a ha => ha) fun a ha ha' => hi (ha.symm.trans ha')
    exact this

/-- **Guarded families make exchanges** between two of the upper handlebodies. -/
theorem isExchangeSetting {S : TupleSystem E} (h : IsGuardedFamily χ m β o c σ) (hk : E.k = 1)
    (hχ : ∀ g, χ (realClass g) = 0) (hβ : ∀ i, MOV.IsSystem {E.w m} (β i)) (hi : i ≠ o)
    (hj : j ≠ o) (hij : i ≠ j) (hspan : HasExchangeSpan (β o) (β i) (β j))
    (hS : IsPairedSystem χ m (β o) (β i) S) (hS' : IsPairedSystem χ m (β o) (β j) S)
    (f : Flavour) : IsExchangeSetting h.areFamilies.multi m f (σ ⁻¹' {o}) (σ ⁻¹' {i}) (σ ⁻¹' {j})
      (h.areFamilies.gens S) := by
  have fst := ((h.isGuardedSetting hi).isSided hk hχ (hβ o) (hβ i) hS).2
  have snd := ((h.isGuardedSetting hj).isSided hk hχ (hβ o) (hβ j) hS').2
  have hd := disjoint (o := o) (σ := σ)
  have hle : σ ⁻¹' {i} ∪ σ ⁻¹' {j} ⊆ σ ⁻¹' {o}ᶜ := union_subset
    (fun a ha ha' => hi (ha.symm.trans ha')) fun a ha ha' => hj (ha.symm.trans ha')
  have hz := h.isGuarded.eq_zero hk hχ h.areFamilies (hle.trans subset_union_right)
    (.inr (hd.mono_right hle))
  have hw := fun {i a} (ha : a ∈ σ ⁻¹' {i}) =>
    FloerTheory.TriangleEdges.windingSpan_eq_of_areEquivalentFamilies (h.joined_of_mem ha)
  have guard : ∀ W : Set E.Surface, ∀ a ∈ σ ⁻¹' {o}, ∀ b ∈ σ ⁻¹' {j},
      HasDomainGuard h.areFamilies.multi (blockDomains h.areFamilies.multi (σ ⁻¹' {o}) ⊔
        blockDomains h.areFamilies.multi (σ ⁻¹' {i} ∪ σ ⁻¹' {j})) W
          (h.areFamilies.gens S a b) := fun W a ha b hb =>
    (h.isGuarded.hasDomainGuard hk hχ h.areFamilies hd ha (hle (.inr hb)) (hS'.pairing h.areFamilies
      (snd.ne a ha b hb) (h.joined_of_mem ha) (h.joined_of_mem hb))
      (.inl (mem_Iio.2 neg_one_lt_zero))).mono (sup_le_sup_left (blockDomains_mono hle) _)
      subset_rfl subset_rfl
  have turn : IsSideSetting h.areFamilies.multi m .minus (σ ⁻¹' {i}) (σ ⁻¹' {j})
      (torsionGenerators h.areFamilies.multi m) :=
    isSideSetting_of_eq_zero hk (fun b hb b' hb' e => hij (hb.symm.trans (e ▸ hb'))) fst.upper
      snd.upper hz
  have span : ∀ a ∈ σ ⁻¹' {o}, ∀ b ∈ σ ⁻¹' {i}, ∀ b' ∈ σ ⁻¹' {j},
      familySpan h.areFamilies.multi b ⊓ (familySpan h.areFamilies.multi a ⊔
        familySpan h.areFamilies.multi b') ≤ familySpan h.areFamilies.multi b' :=
    fun a ha b hb b' hb' => by
      have := hspan.span
      rwa [hw ha, hw hb, hw hb'] at this
  have pure : ∀ b ∈ σ ⁻¹' {i}, ∀ b' ∈ σ ⁻¹' {j}, IsPureIn (familySpan h.areFamilies.multi b ⊔
      familySpan h.areFamilies.multi b') := fun b hb b' hb' => by
    have := hspan.pure
    rwa [hw hb, hw hb'] at this
  exact ⟨fst.of_minus f, snd.of_minus f, turn, span, pure, guard _, fun _ => guard _⟩

end IsGuardedFamily

/-- **Guarded families exist**: a lower family and one of each of two upper handlebodies. -/
theorem exists_isGuardedFamily (hk : E.k = 1) (hχ : ∀ g, χ (realClass g) = 0)
    (hβ : ∀ i, MOV.IsSystem {E.w m} (β i)) (hi : i ≠ o) :
    ∃ a b b', IsGuardedFamily χ m β o ![a, b, b'] ![o, i, j] := by
  obtain ⟨a, b, h⟩ := exists_isGuardedSetting hk hχ (hβ o) (hβ i)
  have h₂ : IsGuardedFamily χ m β o ![a, b] ![o, i] := by
    refine ⟨h.areFamilies, Fin.forall_fin_two.2 ⟨h.lower 0 rfl, h.upper 1 rfl⟩, ?_⟩
    have e : (![o, i] : Fin 2 → ι) ⁻¹' {o} = {0} := by
      ext a
      fin_cases a <;> simp [hi]
    have e' : (![o, i] : Fin 2 → ι) ⁻¹' {o}ᶜ = {1} := by
      ext a
      fin_cases a <;> simp [hi]
    rw [e, e']
    exact h.isGuarded
  obtain ⟨b', hb, -⟩ := h₂.exists_common h₂ hk hχ hχ (hβ j)
  have e : (Fin.snoc ![a, b] b' : Fin 3 → CircleFamily E) = ![a, b, b'] := by
    funext x
    fin_cases x <;> rfl
  have e' : (Fin.snoc ![o, i] j : Fin 3 → ι) = ![o, i, j] := by
    funext x
    fin_cases x <;> rfl
  exact ⟨a, b, b', e ▸ e' ▸ hb⟩

end FurtherProofs.FloerNaturality
