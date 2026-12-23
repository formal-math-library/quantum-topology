/-
The classes of the triangle maps of exchanges.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.MarkedExchange
import Canon.Lemmas.FurtherProofs.FloerNaturality.Potentials.Proofs.SideHoms

/-!
# The classes of the maps of exchanges

Lower families of circles are given with upper families of two handlebodies, so that the changes of
the first upper circles to the second ones, the *exchanges*, have triangle maps that commute with
changes of circles up to homotopy.  Then the classes of these maps between the complexes of all
paths commute with those of changes of circles.

## Main definitions

* `FurtherProofs.FloerNaturality.AreExchangeMaps`: exchanges and changes of circles.
* `FurtherProofs.FloerNaturality.IsExchangeRule`: the families and their generators.
* `FurtherProofs.FloerNaturality.IsTurnRule`, `FurtherProofs.FloerNaturality.IsLowTurnRule`: the
  triangle maps between any sets of generators.

## Main results

* `FurtherProofs.FloerNaturality.IsTopCorner.exists_isRuleHom`: the classes.
* `FurtherProofs.FloerNaturality.IsExchangeRule.first_comp`,
  `FurtherProofs.FloerNaturality.IsExchangeRule.comp_second`,
  `FurtherProofs.FloerNaturality.IsExchangeRule.lower_comm`: exchanges and changes of circles.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {N : ℕ} {f : Flavour} {T T' T'' : Set (Fin N)}
  {i i' j j' l l' : Fin N}

/-- The triangle maps of changes from the families in `T'` to those in `T''`, the *exchanges*,
commute with those of changes of the families in `T`, in `T'` and in `T''` up to homotopy. -/
structure AreExchangeMaps {D : MultiDiagram N} (Δ : MultiAnalyticData D) (m : Fin D.k) (f : Flavour)
    (T T' T'' : Set (Fin N)) (S : ∀ a b : Fin N, Set (D.Generator a b)) : Prop where
  /-- Exchanges after changes of the first upper circles. -/
  comp_first : ∀ {i j j' l : Fin N} {P P' R : D.PathOn} (_ : i ∈ T) (_ : j ∈ T') (_ : j' ∈ T')
    (_ : l ∈ T'') {hij : i ≠ j} {hij' : i ≠ j'} {hil : i ≠ l} {hjj' : j ≠ j'} {hj'l : j' ≠ l}
    {hjl : j ≠ l} (_ : Δ.IsRegularPath 3 i j hij P) (_ : Δ.IsRegularPath 3 i j' hij' P')
    (_ : Δ.IsRegularPath 3 i l hil R)
    {φ : (S i j × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i j' × f.levels →₀ ZMod 2)}
    {φ' : (S i j' × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i l × f.levels →₀ ZMod 2)}
    {φ'' : (S i j × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i l × f.levels →₀ ZMod 2)}
    (_ : IsUpperMap Δ m f hjj' P P' φ) (_ : IsUpperMap Δ m f hj'l P' R φ')
    (_ : IsUpperMap Δ m f hjl P R φ''), AreHomotopicAt m P R (φ' ∘ₗ φ) φ''
  /-- Exchanges before changes of the second upper circles. -/
  comp_second : ∀ {i j l l' : Fin N} {P R R' : D.PathOn} (_ : i ∈ T) (_ : j ∈ T') (_ : l ∈ T'')
    (_ : l' ∈ T'') {hij : i ≠ j} {hil : i ≠ l} {hil' : i ≠ l'} {hll' : l ≠ l'} {hjl : j ≠ l}
    {hjl' : j ≠ l'} (_ : Δ.IsRegularPath 3 i j hij P) (_ : Δ.IsRegularPath 3 i l hil R)
    (_ : Δ.IsRegularPath 3 i l' hil' R')
    {φ : (S i j × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i l × f.levels →₀ ZMod 2)}
    {φ' : (S i l × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i l' × f.levels →₀ ZMod 2)}
    {φ'' : (S i j × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i l' × f.levels →₀ ZMod 2)}
    (_ : IsUpperMap Δ m f hjl P R φ) (_ : IsUpperMap Δ m f hll' R R' φ')
    (_ : IsUpperMap Δ m f hjl' P R' φ''), AreHomotopicAt m P R' (φ' ∘ₗ φ) φ''
  /-- Exchanges commute with changes of the lower circles. -/
  comp_lower : ∀ {i i' j l : Fin N} {P P' R R' : D.PathOn} (_ : i ∈ T) (_ : i' ∈ T) (_ : j ∈ T')
    (_ : l ∈ T'') {hii' : i ≠ i'} {hij : i ≠ j} {hil : i ≠ l} {hi'j : i' ≠ j} {hi'l : i' ≠ l}
    {hjl : j ≠ l} (_ : Δ.IsRegularPath 3 i' j hi'j P) (_ : Δ.IsRegularPath 3 i j hij P')
    (_ : Δ.IsRegularPath 3 i' l hi'l R) (_ : Δ.IsRegularPath 3 i l hil R')
    {φ : (S i' j × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i j × f.levels →₀ ZMod 2)}
    {φ' : (S i' l × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i l × f.levels →₀ ZMod 2)}
    {ψ : (S i' j × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i' l × f.levels →₀ ZMod 2)}
    {ψ' : (S i j × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i l × f.levels →₀ ZMod 2)}
    (_ : IsLowerMap Δ m f hii' P P' φ) (_ : IsLowerMap Δ m f hii' R R' φ')
    (_ : IsUpperMap Δ m f hjl P R ψ) (_ : IsUpperMap Δ m f hjl P' R' ψ'),
      AreHomotopicAt m P R' (ψ' ∘ₗ φ) (φ' ∘ₗ ψ)

/-- Upper families of two handlebodies that make a connected sum of copies of `S¹ × S²` have such
maps. -/
theorem IsExchangeSetting.areExchangeMaps {D : MultiDiagram N} {Δ : MultiAnalyticData D}
    {m : Fin D.k} {S : ∀ a b : Fin N, Set (D.Generator a b)}
    (H : IsExchangeSetting D m f T T' T'' S) (htop : HaveTops Δ m T' T'') :
    AreExchangeMaps Δ m f T T' T'' S :=
  ⟨H.comp_first htop, H.comp_second htop, H.comp_lower htop⟩

variable {M : MultiDiagram N} {m : Fin M.k} {Z : MarkedSurface M.Surface}
  {S : ∀ a b : Fin N, Set (M.Generator a b)} {hk : M.k = 1}

/-- The triangle maps on the marked surface `Z` with a top generator at the second vertex, between
any sets of generators at the two others. -/
def IsTurnRule (hjl : j ≠ l) (m : Fin M.k) (f : Flavour) (S₁ : Set (M.Generator i j))
    (S₃ : Set (M.Generator i l)) (Z : MarkedSurface M.Surface) (Δ : MultiAnalyticData M)
    (P R : MarkedPath Z) (φ : (S₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2)) :
    Prop :=
  ∃ ψ, IsUpperMap (markedMultiData Z Δ) m f hjl P R ψ ∧ IsReadOn Z φ ψ

/-- The triangle maps on the marked surface `Z` with a top generator at the first vertex, between
any sets of generators at the two others. -/
def IsLowTurnRule (hij : i ≠ j) (m : Fin M.k) (f : Flavour) (S₂ : Set (M.Generator j l))
    (S₃ : Set (M.Generator i l)) (Z : MarkedSurface M.Surface) (Δ : MultiAnalyticData M)
    (Q R : MarkedPath Z) (φ : (S₂ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2)) :
    Prop :=
  ∃ ψ, IsLowerMap (markedMultiData Z Δ) m f hij Q R ψ ∧ IsReadOn Z φ ψ

section Corner

variable {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l} (H : IsTopCorner M m f S i hjl)
  {S₁ : Set (M.Generator i j)} {S₃ : Set (M.Generator i l)}
  {hS : IsDiscSetting (M.pair i j hij) f S₁} {hS' : IsDiscSetting (M.pair i l hil) f S₃}
include H

/-- There are maps with a top generator at the second vertex, for all regular paths. -/
theorem IsTopCorner.exists_isUpperMap {Δ : MultiAnalyticData M} {P R : MarkedPath Z}
    (hP : (markedMultiData Z Δ).IsRegularPath 3 i j hij P)
    (hR : (markedMultiData Z Δ).IsRegularPath 3 i l hil R) :
    ∃ (ψ : (markedPoint M Z i j '' S₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
        (markedPoint M Z i l '' S₃ × f.levels →₀ ZMod 2))
      (φ : (S₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2)),
      IsUpperMap (markedMultiData Z Δ) m f hjl P R ψ ∧ IsReadOn Z φ ψ := by
  obtain ⟨Q, hQ⟩ := exists_regularPath (markedMultiData Z Δ) hjl
  obtain ⟨θ, hθ⟩ := H.top Z Δ Q hQ
  obtain ⟨ψ, hψ⟩ := exists_isUpperMap_of_isTopGenerator (f := f) (markedPoint M Z i j '' S₁)
    (markedPoint M Z i l '' S₃) hP hQ hR hθ
  obtain ⟨φ, hφ⟩ := exists_isReadOn ψ
  exact ⟨ψ, φ, hψ, hφ⟩

/-- There are maps with a top generator at the second vertex. -/
theorem IsTopCorner.hasMaps : HasMaps (M := M) hij hil (IsTurnRule hjl m f S₁ S₃) := fun Z => by
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData M
  obtain ⟨P, hP⟩ := exists_regularPath (markedMultiData Z Δ) hij
  obtain ⟨R, hR⟩ := exists_regularPath (markedMultiData Z Δ) hil
  obtain ⟨ψ, φ, h⟩ := H.exists_isUpperMap hP hR
  exact ⟨Δ, ⟨_, lowPathOf S₁ hP⟩, ⟨_, lowPathOf S₃ hR⟩, φ, (lowPathOf S₁ hP).2.1,
    (lowPathOf S₃ hR).2.1, ψ, h⟩

/-- **The classes of the maps** with a top generator at the second vertex. -/
theorem IsTopCorner.exists_isRuleHom (h₁ : S₁ = S i j) (h₃ : S₃ = S i l) :
    ∃ g, IsRuleHom m (IsTurnRule hjl m f S₁ S₃) hk hS hS' g := by
  subst h₁ h₃
  exact (H.isLocalRule hij hil).exists_isRuleHom H.hasMaps

omit H in
/-- The maps with a top generator at the second vertex do not change along marked surfaces. -/
theorem IsTopCorner.isCornerRule_turn (H : IsTopCorner M m .minus S i hjl) (h₁ : S₁ = S i j)
    (h₃ : S₃ = S i l) : IsCornerRule (M := M) hij hil m (IsTurnRule hjl m f S₁ S₃) := by
  subst h₁ h₃
  exact H.isCornerRule f hij hil

/-- The class of the maps for regular paths. -/
theorem IsTopCorner.exists_eq {g : PathMaps hij hil m f S₁ S₃}
    (hg : IsRuleHom m (IsTurnRule hjl m f S₁ S₃) hk hS hS' g) {Δ : MultiAnalyticData M}
    {P R : MarkedPath Z} (hP : (markedMultiData Z Δ).IsRegularPath 3 i j hij P)
    (hR : (markedMultiData Z Δ).IsRegularPath 3 i l hil R) : ∃ ψ φ h,
      IsUpperMap (markedMultiData Z Δ) m f hjl P R ψ ∧ IsReadOn Z φ ψ ∧
        g Z ⟨_, lowPathOf S₁ hP⟩ ⟨_, lowPathOf S₃ hR⟩ = VariableComplex.homMk φ h := by
  obtain ⟨ψ, φ, hψ, hφ⟩ := H.exists_isUpperMap hP hR
  obtain ⟨h, e⟩ := hg.eq_homMk (r := ⟨_, lowPathOf S₁ hP⟩) (q := ⟨_, lowPathOf S₃ hR⟩)
    (lowPathOf S₁ hP).2.1 (lowPathOf S₃ hR).2.1 ⟨ψ, hψ, hφ⟩
  exact ⟨ψ, φ, h, hψ, hφ, e⟩

end Corner

/-- The families in `T` are lower circles, and those in `T'` and in `T''` are upper circles of two
handlebodies.  Changes from the first upper circles to the second ones have triangle maps with top
generators over all marked surfaces, and these commute with changes of circles. -/
structure IsExchangeRule (M : MultiDiagram N) (m : Fin M.k) (f : Flavour) (T T' T'' : Set (Fin N))
    (S : ∀ a b : Fin N, Set (M.Generator a b)) : Prop where
  /-- The lower circles and the first upper ones. -/
  fst : IsSideSetting M m f T T' S
  /-- The lower circles and the second upper ones. -/
  snd : IsSideSetting M m f T T'' S
  /-- The antichains and the top generators. -/
  corner : ∀ i ∈ T, ∀ j ∈ T', ∀ l ∈ T'', ∀ h : j ≠ l, IsTopCorner M m f S i h
  /-- The maps commute with changes of circles. -/
  maps : ∀ (Z : MarkedSurface M.Surface) (Δ : MultiAnalyticData M),
    AreExchangeMaps (markedMultiData Z Δ) m f T T' T'' fun a b => markedPoint M Z a b '' S a b

/-- **Upper families of two handlebodies** that make a connected sum of copies of `S¹ × S²`. -/
theorem IsExchangeSetting.isExchangeRule (H : IsExchangeSetting M m f T T' T'' S)
    (htop : ∀ Z (Δ : MultiAnalyticData M), HaveTops (markedMultiData Z Δ) m T' T'') :
    IsExchangeRule M m f T T' T'' S where
  fst := H.fst
  snd := H.snd
  corner _ hi _ hj _ hl h := H.isTopCorner htop hi hj hl h
  maps Z Δ := (H.marked Z).areExchangeMaps (htop Z Δ)

namespace IsExchangeRule

variable (H : IsExchangeRule M m f T T' T'' S)
include H

/-- **Exchanges after changes of the first upper circles.** -/
theorem first_comp {hij : i ≠ j} {hij' : i ≠ j'} {hil : i ≠ l} {hjj' : j ≠ j'} {hj'l : j' ≠ l}
    {hjl : j ≠ l} {S₁ : Set (M.Generator i j)} {S₂ : Set (M.Generator i j')}
    {S₃ : Set (M.Generator i l)} {hS : IsDiscSetting (M.pair i j hij) f S₁}
    {hS' : IsDiscSetting (M.pair i j' hij') f S₂} {hS'' : IsDiscSetting (M.pair i l hil) f S₃}
    {g : PathMaps hij hij' m f S₁ S₂} {g' : PathMaps hij' hil m f S₂ S₃}
    {g'' : PathMaps hij hil m f S₁ S₃} (hg : IsRuleHom m (IsTurnRule hjj' m f S₁ S₂) hk hS hS' g)
    (hg' : IsRuleHom m (IsTurnRule hj'l m f S₂ S₃) hk hS' hS'' g')
    (hg'' : IsRuleHom m (IsTurnRule hjl m f S₁ S₃) hk hS hS'' g'') (hi : i ∈ T) (hj : j ∈ T')
    (hj' : j' ∈ T') (hl : l ∈ T'') (h₁ : S₁ = S i j) (h₂ : S₂ = S i j') (h₃ : S₃ = S i l) (r q t) :
    g Z r q ≫ g' Z q t = g'' Z r t := by
  subst h₁ h₂ h₃
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData M
  obtain ⟨P, hP⟩ := exists_regularPath (markedMultiData Z Δ) hij
  obtain ⟨R, hR⟩ := exists_regularPath (markedMultiData Z Δ) hij'
  obtain ⟨V, hV⟩ := exists_regularPath (markedMultiData Z Δ) hil
  obtain ⟨ψ, φ, h, hψ, hφ, e⟩ := (H.fst.isTopCorner hj' hjj' hi hj).exists_eq hg hP hR
  obtain ⟨ψ', φ', h', hψ', hφ', e'⟩ :=
    (H.corner i hi j' hj' l hl hj'l).exists_eq hg' hR hV
  obtain ⟨ψ'', φ'', h'', hψ'', hφ'', e''⟩ :=
    (H.corner i hi j hj l hl hjl).exists_eq hg'' hP hV
  rw [← hg.conj_comp_eq hg' r ⟨_, lowPathOf (S i j) hP⟩ q ⟨_, lowPathOf (S i j') hR⟩ t
    ⟨_, lowPathOf (S i l) hV⟩, ← hg''.conj_eq r ⟨_, lowPathOf (S i j) hP⟩ t
    ⟨_, lowPathOf (S i l) hV⟩, e, e', e'', VariableComplex.homMk_comp]
  congr 2
  exact (VariableComplex.homMk_eq_iff _ _).2 (IsReadOn.areEquivariantlyHomotopic hij hil
    (comp_comp_eq hφ hφ') hφ'' ((H.maps Z Δ).comp_first hi hj hj' hl hP hR hV hψ hψ' hψ''))

/-- **Exchanges before changes of the second upper circles.** -/
theorem comp_second {hij : i ≠ j} {hil : i ≠ l} {hil' : i ≠ l'} {hll' : l ≠ l'} {hjl : j ≠ l}
    {hjl' : j ≠ l'} {S₁ : Set (M.Generator i j)} {S₂ : Set (M.Generator i l)}
    {S₃ : Set (M.Generator i l')} {hS : IsDiscSetting (M.pair i j hij) f S₁}
    {hS' : IsDiscSetting (M.pair i l hil) f S₂} {hS'' : IsDiscSetting (M.pair i l' hil') f S₃}
    {g : PathMaps hij hil m f S₁ S₂} {g' : PathMaps hil hil' m f S₂ S₃}
    {g'' : PathMaps hij hil' m f S₁ S₃} (hg : IsRuleHom m (IsTurnRule hjl m f S₁ S₂) hk hS hS' g)
    (hg' : IsRuleHom m (IsTurnRule hll' m f S₂ S₃) hk hS' hS'' g')
    (hg'' : IsRuleHom m (IsTurnRule hjl' m f S₁ S₃) hk hS hS'' g'') (hi : i ∈ T) (hj : j ∈ T')
    (hl : l ∈ T'') (hl' : l' ∈ T'') (h₁ : S₁ = S i j) (h₂ : S₂ = S i l) (h₃ : S₃ = S i l')
    (r q t) : g Z r q ≫ g' Z q t = g'' Z r t := by
  subst h₁ h₂ h₃
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData M
  obtain ⟨P, hP⟩ := exists_regularPath (markedMultiData Z Δ) hij
  obtain ⟨R, hR⟩ := exists_regularPath (markedMultiData Z Δ) hil
  obtain ⟨V, hV⟩ := exists_regularPath (markedMultiData Z Δ) hil'
  obtain ⟨ψ, φ, h, hψ, hφ, e⟩ := (H.corner i hi j hj l hl hjl).exists_eq hg hP hR
  obtain ⟨ψ', φ', h', hψ', hφ', e'⟩ :=
    (H.snd.isTopCorner hl' hll' hi hl).exists_eq hg' hR hV
  obtain ⟨ψ'', φ'', h'', hψ'', hφ'', e''⟩ :=
    (H.corner i hi j hj l' hl' hjl').exists_eq hg'' hP hV
  rw [← hg.conj_comp_eq hg' r ⟨_, lowPathOf (S i j) hP⟩ q ⟨_, lowPathOf (S i l) hR⟩ t
    ⟨_, lowPathOf (S i l') hV⟩, ← hg''.conj_eq r ⟨_, lowPathOf (S i j) hP⟩ t
    ⟨_, lowPathOf (S i l') hV⟩, e, e', e'', VariableComplex.homMk_comp]
  congr 2
  exact (VariableComplex.homMk_eq_iff _ _).2 (IsReadOn.areEquivariantlyHomotopic hij hil'
    (comp_comp_eq hφ hφ') hφ'' ((H.maps Z Δ).comp_second hi hj hl hl' hP hR hV hψ hψ' hψ''))

/-- **Exchanges commute with changes of the lower circles.** -/
theorem lower_comm {hii' : i ≠ i'} {hij : i ≠ j} {hil : i ≠ l} {hi'j : i' ≠ j} {hi'l : i' ≠ l}
    {hjl : j ≠ l} {S₁ : Set (M.Generator i' j)} {S₂ : Set (M.Generator i j)}
    {S₃ : Set (M.Generator i' l)} {S₄ : Set (M.Generator i l)}
    {hT : IsDiscSetting (M.pair i' j hi'j) f S₁} {hS : IsDiscSetting (M.pair i j hij) f S₂}
    {hT' : IsDiscSetting (M.pair i' l hi'l) f S₃} {hS' : IsDiscSetting (M.pair i l hil) f S₄}
    {g₁ : PathMaps hi'j hij m f S₁ S₂} {g₂ : PathMaps hij hil m f S₂ S₄}
    {g₃ : PathMaps hi'j hi'l m f S₁ S₃} {g₄ : PathMaps hi'l hil m f S₃ S₄}
    (hg₁ : IsRuleHom m (IsLowTurnRule hii' m f S₁ S₂) hk hT hS g₁)
    (hg₂ : IsRuleHom m (IsTurnRule hjl m f S₂ S₄) hk hS hS' g₂)
    (hg₃ : IsRuleHom m (IsTurnRule hjl m f S₁ S₃) hk hT hT' g₃)
    (hg₄ : IsRuleHom m (IsLowTurnRule hii' m f S₃ S₄) hk hT' hS' g₄) (hi : i ∈ T) (hi' : i' ∈ T)
    (hj : j ∈ T') (hl : l ∈ T'') (h₁ : S₁ = S i' j) (h₂ : S₂ = S i j) (h₃ : S₃ = S i' l)
    (h₄ : S₄ = S i l) (r q q' t) : g₁ Z r q ≫ g₂ Z q t = g₃ Z r q' ≫ g₄ Z q' t := by
  subst h₁ h₂ h₃ h₄
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData M
  obtain ⟨R, hR⟩ := exists_regularPath (markedMultiData Z Δ) hi'j
  obtain ⟨P', hP'⟩ := exists_regularPath (markedMultiData Z Δ) hij
  obtain ⟨P, hP⟩ := exists_regularPath (markedMultiData Z Δ) hi'l
  obtain ⟨V, hV⟩ := exists_regularPath (markedMultiData Z Δ) hil
  obtain ⟨ψ₁, φ₁, h₁, hψ₁, hφ₁, e₁⟩ := H.fst.exists_lower_eq hg₁ hi hi' hR hP'
  obtain ⟨ψ₂, φ₂, h₂, hψ₂, hφ₂, e₂⟩ := (H.corner i hi j hj l hl hjl).exists_eq hg₂ hP' hV
  obtain ⟨ψ₃, φ₃, h₃, hψ₃, hφ₃, e₃⟩ := (H.corner i' hi' j hj l hl hjl).exists_eq hg₃ hR hP
  obtain ⟨ψ₄, φ₄, h₄, hψ₄, hφ₄, e₄⟩ := H.snd.exists_lower_eq hg₄ hi hi' hP hV
  rw [← hg₁.conj_comp_eq hg₂ r ⟨_, lowPathOf (S i' j) hR⟩ q ⟨_, lowPathOf (S i j) hP'⟩ t
    ⟨_, lowPathOf (S i l) hV⟩, ← hg₃.conj_comp_eq hg₄ r ⟨_, lowPathOf (S i' j) hR⟩ q'
    ⟨_, lowPathOf (S i' l) hP⟩ t ⟨_, lowPathOf (S i l) hV⟩, e₁, e₂, e₃, e₄,
    VariableComplex.homMk_comp, VariableComplex.homMk_comp]
  congr 2
  exact (VariableComplex.homMk_eq_iff _ _).2 (IsReadOn.areEquivariantlyHomotopic hi'j hil
    (comp_comp_eq hφ₁ hφ₂) (comp_comp_eq hφ₃ hφ₄) ((H.maps Z Δ).comp_lower hi hi' hj hl hR hP' hP hV
      hψ₁ hψ₄ hψ₃ hψ₂))

end IsExchangeRule

end FurtherProofs.FloerNaturality
