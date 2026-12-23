/-
The classes of the triangle maps of exchanges of lower circles.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.LowCorners

/-!
# The classes of the maps of exchanges of lower circles

Upper families of circles are given with lower families of two handlebodies, so that the changes of
the first lower circles to the second ones, the *exchanges*, have triangle maps that commute with
changes of circles up to homotopy.  Then the classes of these maps between the complexes of all
paths commute with those of changes of circles.

## Main definitions

* `FurtherProofs.FloerNaturality.AreLowExchangeMaps`: exchanges and changes of circles.
* `FurtherProofs.FloerNaturality.IsLowExchangeRule`: the families and their generators.

## Main results

* `FurtherProofs.FloerNaturality.IsLowExchangeRule.first_comp`,
  `FurtherProofs.FloerNaturality.IsLowExchangeRule.comp_second`,
  `FurtherProofs.FloerNaturality.IsLowExchangeRule.upper_comm`: exchanges and changes of circles.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {N : ℕ} {f : Flavour} {T T' T'' : Set (Fin N)}
  {i i' j j' l l' : Fin N}

/-- The triangle maps of changes from the lower families in `T'` to those in `T''`, the *exchanges*,
commute with those of changes of the families in `T`, in `T'` and in `T''` up to homotopy. -/
structure AreLowExchangeMaps {D : MultiDiagram N} (Δ : MultiAnalyticData D) (m : Fin D.k)
    (f : Flavour) (T T' T'' : Set (Fin N)) (S : ∀ a b : Fin N, Set (D.Generator a b)) : Prop where
  /-- Exchanges after changes of the first lower circles. -/
  comp_first : ∀ {i j j' l : Fin N} {P P' R : D.PathOn} (_ : i ∈ T'') (_ : j ∈ T') (_ : j' ∈ T')
    (_ : l ∈ T) {hij : i ≠ j} {hij' : i ≠ j'} {hil : i ≠ l} {hjj' : j ≠ j'} {hj'l : j' ≠ l}
    {hjl : j ≠ l} (_ : Δ.IsRegularPath 3 j' l hj'l P) (_ : Δ.IsRegularPath 3 j l hjl P')
    (_ : Δ.IsRegularPath 3 i l hil R)
    {φ : (S j' l × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S j l × f.levels →₀ ZMod 2)}
    {φ' : (S j l × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i l × f.levels →₀ ZMod 2)}
    {φ'' : (S j' l × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i l × f.levels →₀ ZMod 2)}
    (_ : IsLowerMap Δ m f hjj' P P' φ) (_ : IsLowerMap Δ m f hij P' R φ')
    (_ : IsLowerMap Δ m f hij' P R φ''), AreHomotopicAt m P R (φ' ∘ₗ φ) φ''
  /-- Exchanges before changes of the second lower circles. -/
  comp_second : ∀ {i i' j l : Fin N} {P R R' : D.PathOn} (_ : i ∈ T'') (_ : i' ∈ T'') (_ : j ∈ T')
    (_ : l ∈ T) {hij : i ≠ j} {hil : i ≠ l} {hi'i : i' ≠ i} {hi'j : i' ≠ j} {hi'l : i' ≠ l}
    {hjl : j ≠ l} (_ : Δ.IsRegularPath 3 j l hjl P) (_ : Δ.IsRegularPath 3 i l hil R)
    (_ : Δ.IsRegularPath 3 i' l hi'l R')
    {φ : (S j l × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i l × f.levels →₀ ZMod 2)}
    {φ' : (S i l × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i' l × f.levels →₀ ZMod 2)}
    {φ'' : (S j l × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i' l × f.levels →₀ ZMod 2)}
    (_ : IsLowerMap Δ m f hij P R φ) (_ : IsLowerMap Δ m f hi'i R R' φ')
    (_ : IsLowerMap Δ m f hi'j P R' φ''), AreHomotopicAt m P R' (φ' ∘ₗ φ) φ''
  /-- Exchanges commute with changes of the upper circles. -/
  comp_upper : ∀ {i j l l' : Fin N} {P P' R R' : D.PathOn} (_ : i ∈ T'') (_ : j ∈ T') (_ : l ∈ T)
    (_ : l' ∈ T) {hij : i ≠ j} {hjl : j ≠ l} {hll' : l ≠ l'} {hil : i ≠ l} {hjl' : j ≠ l'}
    {hil' : i ≠ l'} (_ : Δ.IsRegularPath 3 j l hjl P) (_ : Δ.IsRegularPath 3 i l hil P')
    (_ : Δ.IsRegularPath 3 j l' hjl' R) (_ : Δ.IsRegularPath 3 i l' hil' R')
    {φ : (S j l × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i l × f.levels →₀ ZMod 2)}
    {φ' : (S j l' × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i l' × f.levels →₀ ZMod 2)}
    {ψ : (S j l × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S j l' × f.levels →₀ ZMod 2)}
    {ψ' : (S i l × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i l' × f.levels →₀ ZMod 2)}
    (_ : IsLowerMap Δ m f hij P P' φ) (_ : IsLowerMap Δ m f hij R R' φ')
    (_ : IsUpperMap Δ m f hll' P R ψ) (_ : IsUpperMap Δ m f hll' P' R' ψ'),
      AreHomotopicAt m P R' (ψ' ∘ₗ φ) (φ' ∘ₗ ψ)

/-- The maps of exchanges depend on the generators of different families only. -/
theorem AreLowExchangeMaps.congr {D : MultiDiagram N} {m : Fin D.k} {Δ : MultiAnalyticData D}
    {S S' : ∀ a b : Fin N, Set (D.Generator a b)} (H : AreLowExchangeMaps Δ m f T T' T'' S)
    (h : ∀ a b, a ≠ b → S a b = S' a b) : AreLowExchangeMaps Δ m f T T' T'' S' where
  comp_first hi hj hj' hl _ _ hil _ hj'l hjl := by
    rw [← h _ _ hil, ← h _ _ hj'l, ← h _ _ hjl]
    exact H.comp_first hi hj hj' hl
  comp_second hi hi' hj hl _ hil _ _ hi'l hjl := by
    rw [← h _ _ hil, ← h _ _ hi'l, ← h _ _ hjl]
    exact H.comp_second hi hi' hj hl
  comp_upper hi hj hl hl' _ hjl _ hil hjl' hil' := by
    rw [← h _ _ hjl, ← h _ _ hil, ← h _ _ hjl', ← h _ _ hil']
    exact H.comp_upper hi hj hl hl'

variable {M : MultiDiagram N} {m : Fin M.k} {Z : MarkedSurface M.Surface}
  {S : ∀ a b : Fin N, Set (M.Generator a b)} {hk : M.k = 1}

/-- The families in `T` are upper circles, and those in `T'` and in `T''` are lower circles of two
handlebodies.  Changes from the first lower circles to the second ones have triangle maps with top
generators over all marked surfaces, and these commute with changes of circles. -/
structure IsLowExchangeRule (M : MultiDiagram N) (m : Fin M.k) (f : Flavour)
    (T T' T'' : Set (Fin N)) (S : ∀ a b : Fin N, Set (M.Generator a b)) : Prop where
  /-- The first lower circles and the upper ones. -/
  fst : IsSideSetting M m f T' T S
  /-- The second lower circles and the upper ones. -/
  snd : IsSideSetting M m f T'' T S
  /-- The antichains and the top generators. -/
  corner : ∀ i ∈ T'', ∀ j ∈ T', ∀ l ∈ T, ∀ h : i ≠ j, IsLowCorner M m f h (S j l) (S i l)
  /-- The maps commute with changes of circles. -/
  maps : ∀ (Z : MarkedSurface M.Surface) (Δ : MultiAnalyticData M),
    AreLowExchangeMaps (markedMultiData Z Δ) m f T T' T'' fun a b => markedPoint M Z a b '' S a b

namespace IsLowExchangeRule

variable (H : IsLowExchangeRule M m f T T' T'' S)
include H

/-- **Exchanges after changes of the first lower circles.** -/
theorem first_comp {hij : i ≠ j} {hij' : i ≠ j'} {hil : i ≠ l} {hjj' : j ≠ j'} {hj'l : j' ≠ l}
    {hjl : j ≠ l} {S₁ : Set (M.Generator j' l)} {S₂ : Set (M.Generator j l)}
    {S₃ : Set (M.Generator i l)} {hS : IsDiscSetting (M.pair j' l hj'l) f S₁}
    {hS' : IsDiscSetting (M.pair j l hjl) f S₂} {hS'' : IsDiscSetting (M.pair i l hil) f S₃}
    {g : PathMaps hj'l hjl m f S₁ S₂} {g' : PathMaps hjl hil m f S₂ S₃}
    {g'' : PathMaps hj'l hil m f S₁ S₃}
    (hg : IsRuleHom m (IsLowTurnRule hjj' m f S₁ S₂) hk hS hS' g)
    (hg' : IsRuleHom m (IsLowTurnRule hij m f S₂ S₃) hk hS' hS'' g')
    (hg'' : IsRuleHom m (IsLowTurnRule hij' m f S₁ S₃) hk hS hS'' g'') (hi : i ∈ T'') (hj : j ∈ T')
    (hj' : j' ∈ T') (hl : l ∈ T) (h₁ : S₁ = S j' l) (h₂ : S₂ = S j l) (h₃ : S₃ = S i l) (r q t) :
    g Z r q ≫ g' Z q t = g'' Z r t := by
  subst h₁ h₂ h₃
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData M
  obtain ⟨P, hP⟩ := exists_regularPath (markedMultiData Z Δ) hj'l
  obtain ⟨R, hR⟩ := exists_regularPath (markedMultiData Z Δ) hjl
  obtain ⟨V, hV⟩ := exists_regularPath (markedMultiData Z Δ) hil
  obtain ⟨ψ, φ, h, hψ, hφ, e⟩ := H.fst.exists_lower_eq hg hj hj' hP hR
  obtain ⟨ψ', φ', h', hψ', hφ', e'⟩ := (H.corner i hi j hj l hl hij).exists_eq hg' hR hV
  obtain ⟨ψ'', φ'', h'', hψ'', hφ'', e''⟩ := (H.corner i hi j' hj' l hl hij').exists_eq hg'' hP hV
  rw [← hg.conj_comp_eq hg' r ⟨_, lowPathOf (S j' l) hP⟩ q ⟨_, lowPathOf (S j l) hR⟩ t
    ⟨_, lowPathOf (S i l) hV⟩, ← hg''.conj_eq r ⟨_, lowPathOf (S j' l) hP⟩ t
    ⟨_, lowPathOf (S i l) hV⟩, e, e', e'', VariableComplex.homMk_comp]
  congr 2
  exact (VariableComplex.homMk_eq_iff _ _).2 (IsReadOn.areEquivariantlyHomotopic hj'l hil
    (comp_comp_eq hφ hφ') hφ'' ((H.maps Z Δ).comp_first hi hj hj' hl hP hR hV hψ hψ' hψ''))

/-- **Exchanges before changes of the second lower circles.** -/
theorem comp_second {hij : i ≠ j} {hil : i ≠ l} {hi'i : i' ≠ i} {hi'j : i' ≠ j} {hi'l : i' ≠ l}
    {hjl : j ≠ l} {S₁ : Set (M.Generator j l)} {S₂ : Set (M.Generator i l)}
    {S₃ : Set (M.Generator i' l)} {hS : IsDiscSetting (M.pair j l hjl) f S₁}
    {hS' : IsDiscSetting (M.pair i l hil) f S₂} {hS'' : IsDiscSetting (M.pair i' l hi'l) f S₃}
    {g : PathMaps hjl hil m f S₁ S₂} {g' : PathMaps hil hi'l m f S₂ S₃}
    {g'' : PathMaps hjl hi'l m f S₁ S₃}
    (hg : IsRuleHom m (IsLowTurnRule hij m f S₁ S₂) hk hS hS' g)
    (hg' : IsRuleHom m (IsLowTurnRule hi'i m f S₂ S₃) hk hS' hS'' g')
    (hg'' : IsRuleHom m (IsLowTurnRule hi'j m f S₁ S₃) hk hS hS'' g'') (hi : i ∈ T'')
    (hi' : i' ∈ T'') (hj : j ∈ T') (hl : l ∈ T) (h₁ : S₁ = S j l) (h₂ : S₂ = S i l)
    (h₃ : S₃ = S i' l) (r q t) : g Z r q ≫ g' Z q t = g'' Z r t := by
  subst h₁ h₂ h₃
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData M
  obtain ⟨P, hP⟩ := exists_regularPath (markedMultiData Z Δ) hjl
  obtain ⟨R, hR⟩ := exists_regularPath (markedMultiData Z Δ) hil
  obtain ⟨V, hV⟩ := exists_regularPath (markedMultiData Z Δ) hi'l
  obtain ⟨ψ, φ, h, hψ, hφ, e⟩ := (H.corner i hi j hj l hl hij).exists_eq hg hP hR
  obtain ⟨ψ', φ', h', hψ', hφ', e'⟩ := H.snd.exists_lower_eq hg' hi' hi hR hV
  obtain ⟨ψ'', φ'', h'', hψ'', hφ'', e''⟩ := (H.corner i' hi' j hj l hl hi'j).exists_eq hg'' hP hV
  rw [← hg.conj_comp_eq hg' r ⟨_, lowPathOf (S j l) hP⟩ q ⟨_, lowPathOf (S i l) hR⟩ t
    ⟨_, lowPathOf (S i' l) hV⟩, ← hg''.conj_eq r ⟨_, lowPathOf (S j l) hP⟩ t
    ⟨_, lowPathOf (S i' l) hV⟩, e, e', e'', VariableComplex.homMk_comp]
  congr 2
  exact (VariableComplex.homMk_eq_iff _ _).2 (IsReadOn.areEquivariantlyHomotopic hjl hi'l
    (comp_comp_eq hφ hφ') hφ'' ((H.maps Z Δ).comp_second hi hi' hj hl hP hR hV hψ hψ' hψ''))

/-- **Exchanges commute with changes of the upper circles.** -/
theorem upper_comm {hij : i ≠ j} {hjl : j ≠ l} {hll' : l ≠ l'} {hil : i ≠ l} {hjl' : j ≠ l'}
    {hil' : i ≠ l'} {S₁ : Set (M.Generator j l)} {S₂ : Set (M.Generator i l)}
    {S₃ : Set (M.Generator j l')} {S₄ : Set (M.Generator i l')}
    {hT : IsDiscSetting (M.pair j l hjl) f S₁} {hS : IsDiscSetting (M.pair i l hil) f S₂}
    {hT' : IsDiscSetting (M.pair j l' hjl') f S₃} {hS' : IsDiscSetting (M.pair i l' hil') f S₄}
    {g₁ : PathMaps hjl hil m f S₁ S₂} {g₂ : PathMaps hil hil' m f S₂ S₄}
    {g₃ : PathMaps hjl hjl' m f S₁ S₃} {g₄ : PathMaps hjl' hil' m f S₃ S₄}
    (hg₁ : IsRuleHom m (IsLowTurnRule hij m f S₁ S₂) hk hT hS g₁)
    (hg₂ : IsRuleHom m (IsTurnRule hll' m f S₂ S₄) hk hS hS' g₂)
    (hg₃ : IsRuleHom m (IsTurnRule hll' m f S₁ S₃) hk hT hT' g₃)
    (hg₄ : IsRuleHom m (IsLowTurnRule hij m f S₃ S₄) hk hT' hS' g₄) (hi : i ∈ T'') (hj : j ∈ T')
    (hl : l ∈ T) (hl' : l' ∈ T) (h₁ : S₁ = S j l) (h₂ : S₂ = S i l) (h₃ : S₃ = S j l')
    (h₄ : S₄ = S i l') (r q q' t) : g₁ Z r q ≫ g₂ Z q t = g₃ Z r q' ≫ g₄ Z q' t := by
  subst h₁ h₂ h₃ h₄
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData M
  obtain ⟨R, hR⟩ := exists_regularPath (markedMultiData Z Δ) hjl
  obtain ⟨P', hP'⟩ := exists_regularPath (markedMultiData Z Δ) hil
  obtain ⟨P, hP⟩ := exists_regularPath (markedMultiData Z Δ) hjl'
  obtain ⟨V, hV⟩ := exists_regularPath (markedMultiData Z Δ) hil'
  obtain ⟨ψ₁, φ₁, h₁, hψ₁, hφ₁, e₁⟩ := (H.corner i hi j hj l hl hij).exists_eq hg₁ hR hP'
  obtain ⟨ψ₂, φ₂, h₂, hψ₂, hφ₂, e₂⟩ := (H.snd.isTopCorner hl' hll' hi hl).exists_eq hg₂ hP' hV
  obtain ⟨ψ₃, φ₃, h₃, hψ₃, hφ₃, e₃⟩ := (H.fst.isTopCorner hl' hll' hj hl).exists_eq hg₃ hR hP
  obtain ⟨ψ₄, φ₄, h₄, hψ₄, hφ₄, e₄⟩ := (H.corner i hi j hj l' hl' hij).exists_eq hg₄ hP hV
  rw [← hg₁.conj_comp_eq hg₂ r ⟨_, lowPathOf (S j l) hR⟩ q ⟨_, lowPathOf (S i l) hP'⟩ t
    ⟨_, lowPathOf (S i l') hV⟩, ← hg₃.conj_comp_eq hg₄ r ⟨_, lowPathOf (S j l) hR⟩ q'
    ⟨_, lowPathOf (S j l') hP⟩ t ⟨_, lowPathOf (S i l') hV⟩, e₁, e₂, e₃, e₄,
    VariableComplex.homMk_comp, VariableComplex.homMk_comp]
  congr 2
  exact (VariableComplex.homMk_eq_iff _ _).2 (IsReadOn.areEquivariantlyHomotopic hjl hil'
    (comp_comp_eq hφ₁ hφ₂) (comp_comp_eq hφ₃ hφ₄) ((H.maps Z Δ).comp_upper hi hj hl hl' hR hP' hP hV
      hψ₁ hψ₄ hψ₃ hψ₂))

end IsLowExchangeRule

end FurtherProofs.FloerNaturality
