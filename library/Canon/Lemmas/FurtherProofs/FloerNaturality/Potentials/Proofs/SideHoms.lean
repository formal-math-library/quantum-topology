/-
The classes of the triangle maps of changes of circles.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.MoveInputsOfTriangles
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerMaps.Proofs.SideMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.Equivalences.Proofs.ChangeInverses
import Canon.Lemmas.FurtherProofs.FloerNaturality.Potentials.Proofs.RuleHoms

/-!
# The classes of the maps of changes of circles

For a setting with lower and upper families of circles the triangle maps of the changes of the upper
and of the lower circles have classes between the complexes of all paths.  They compose, they
commute with each other, and they are isomorphisms.

## Main results

* `FurtherProofs.FloerNaturality.IsSideSetting.exists_isRuleHom_upper`,
  `FurtherProofs.FloerNaturality.IsSideSetting.exists_isRuleHom_lower`: the classes.
* `FurtherProofs.FloerNaturality.IsSideSetting.upper_comp`,
  `FurtherProofs.FloerNaturality.IsSideSetting.lower_comp`: composites.
* `FurtherProofs.FloerNaturality.IsSideSetting.upper_lower_comm`: the two kinds commute.
* `FurtherProofs.FloerNaturality.IsSideSetting.isIso_upper`,
  `FurtherProofs.FloerNaturality.IsSideSetting.isIso_lower`: isomorphisms.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerAnalysis.FlavourLevels (IsClassClosed)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- The class of a map with an inverse up to homotopy is an isomorphism. -/
theorem isIso_homMk {R : Type*} [CommRing R] {C C' : VariableComplex R}
    {φ : C.carrier →ₗ[R] C'.carrier}
    (h : IsEquivariantChainMap C.variableMap C.differential C'.variableMap C'.differential φ)
    (hφ : HasHomotopyInverse C.variableMap C.differential C'.variableMap C'.differential φ) :
    IsIso (VariableComplex.homMk φ h) :=
  (VariableComplex.isoMk hφ.choose_spec).isIso_hom

variable {N : ℕ} {M : MultiDiagram N} {m : Fin M.k} {f : Flavour} {Z : MarkedSurface M.Surface}

section Read

variable {a b a' b' a'' b'' : Fin N} {S : Set (M.Generator a b)} {S' : Set (M.Generator a' b')}
  {S'' : Set (M.Generator a'' b'')}
  {φ : (S × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S' × f.levels →₀ ZMod 2)}
  {ψ : (markedPoint M Z a b '' S × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
    (markedPoint M Z a' b' '' S' × f.levels →₀ ZMod 2)}
  {φ' : (S' × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S'' × f.levels →₀ ZMod 2)}
  {ψ' : (markedPoint M Z a' b' '' S' × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
    (markedPoint M Z a'' b'' '' S'' × f.levels →₀ ZMod 2)}

/-- Every map between chains on a marked surface is read on the surface. -/
theorem exists_isReadOn (ψ : (markedPoint M Z a b '' S × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
    (markedPoint M Z a' b' '' S' × f.levels →₀ ZMod 2)) : ∃ φ, IsReadOn Z φ ψ := by
  let e := LinearEquiv.ofBijective _
    (bijective_relabel (R := ZMod 2) (L := f.levels) ((markedPoint M Z a' b').image S'))
  exact ⟨e.symm ∘ₗ ψ ∘ₗ relabel (ZMod 2) f.levels ((markedPoint M Z a b).image S),
    LinearMap.ext fun x => (e.apply_symm_apply _).symm⟩

/-- Maps that correspond to ones with an inverse up to homotopy have one. -/
theorem IsReadOn.hasHomotopyInverse (hab : a ≠ b) (hab' : a' ≠ b') {P R : MarkedPath Z}
    (h : IsReadOn Z φ ψ) (H : HasInverseAt (D := markedMulti M Z) m P R ψ) :
    HasHomotopyInverse (lowerLevel (ZMod 2) S f.levels)
      (levelDifferential (markedCount (D := M.pair a b hab) m S Z P) f.levels)
      (lowerLevel (ZMod 2) S' f.levels)
      (levelDifferential (markedCount (D := M.pair a' b' hab') m S' Z R) f.levels) φ := by
  obtain ⟨χ, hψ, hχ, h₁, h₂⟩ := H
  obtain ⟨ξ, hξ⟩ := exists_isReadOn χ
  have hid : ∀ {a b : Fin N} {S : Set (M.Generator a b)}, IsReadOn Z
    (LinearMap.id : (S × f.levels →₀ ZMod 2) →ₗ[ZMod 2] _) LinearMap.id := rfl
  exact ⟨ξ, (h.areEquivariantlyHomotopic hab hab' h hψ.homotopic).1,
    (hξ.areEquivariantlyHomotopic hab' hab hξ hχ.homotopic).1,
    IsReadOn.areEquivariantlyHomotopic hab hab (comp_comp_eq h hξ) hid h₁,
    IsReadOn.areEquivariantlyHomotopic hab' hab' (comp_comp_eq hξ h) hid h₂⟩

end Read

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {T T' : Set (Fin N)} {S : ∀ a b : Fin N, Set (M.Generator a b)}
  {i j l o : Fin N}

namespace IsSideSetting

variable (H : IsSideSetting M m f T T' S)
include H

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- The pairs of a lower and an upper family. -/
theorem isDiscSetting (hi : i ∈ T) (hj : j ∈ T') (hij : i ≠ j) :
    IsDiscSetting (M.pair i j hij) f (S i j) :=
  isDiscSetting_of_hasDomainGuard hij (H.closed i hi j hj hij) (H.guard i hi j hj)
    fun hf => H.strong hf i hi j hj

variable {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l} {hlo : l ≠ o} {hjo : j ≠ o} {hio : i ≠ o}
  {hk : M.k = 1} {hS : IsDiscSetting (M.pair i j hij) f (S i j)}
  {hS' : IsDiscSetting (M.pair i l hil) f (S i l)} {hS'' : IsDiscSetting (M.pair i o hio) f (S i o)}
  {hT : IsDiscSetting (M.pair j l hjl) f (S j l)} {hT' : IsDiscSetting (M.pair j o hjo) f (S j o)}
  {hT'' : IsDiscSetting (M.pair l o hlo) f (S l o)}

/-- There are maps of a change of the upper circles. -/
theorem hasMaps_upper (hj : j ∈ T') (hl : l ∈ T') :
    HasMaps (M := M) hij hil (IsUpperRule hjl m f S) := fun Z => by
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData M
  obtain ⟨P, hP⟩ := exists_regularPath (markedMultiData Z Δ) hij
  obtain ⟨R, hR⟩ := exists_regularPath (markedMultiData Z Δ) hil
  obtain ⟨ψ, hψ⟩ := (H.marked Z).exists_isUpperMap (hjl := hjl) hj hl hP hR
  obtain ⟨φ, hφ⟩ := exists_isReadOn ψ
  exact ⟨Δ, ⟨_, lowPathOf (S i j) hP⟩, ⟨_, lowPathOf (S i l) hR⟩, φ, (lowPathOf (S i j) hP).2.1,
    (lowPathOf (S i l) hR).2.1, ψ, hψ, hφ⟩

/-- There are maps of a change of the lower circles. -/
theorem hasMaps_lower (hi : i ∈ T) (hj : j ∈ T) :
    HasMaps (M := M) hjl hil (IsLowerRule hij m f S) := fun Z => by
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData M
  obtain ⟨P, hP⟩ := exists_regularPath (markedMultiData Z Δ) hjl
  obtain ⟨R, hR⟩ := exists_regularPath (markedMultiData Z Δ) hil
  obtain ⟨ψ, hψ⟩ := (H.marked Z).exists_isLowerMap (hij := hij) hi hj hP hR
  obtain ⟨φ, hφ⟩ := exists_isReadOn ψ
  exact ⟨Δ, ⟨_, lowPathOf (S j l) hP⟩, ⟨_, lowPathOf (S i l) hR⟩, φ, (lowPathOf (S j l) hP).2.1,
    (lowPathOf (S i l) hR).2.1, ψ, hψ, hφ⟩

/-- **The classes of the maps** of a change of the upper circles. -/
theorem exists_isRuleHom_upper (hi : i ∈ T) (hj : j ∈ T') (hl : l ∈ T') :
    ∃ g, IsRuleHom m (IsUpperRule hjl m f S) H.one (H.isDiscSetting hi hj hij)
      (H.isDiscSetting hi hl hil) g :=
  (H.isLocalRule_upper hl hij hjl hil hi hj).exists_isRuleHom (H.hasMaps_upper hj hl)

/-- **The classes of the maps** of a change of the lower circles. -/
theorem exists_isRuleHom_lower (hi : i ∈ T) (hj : j ∈ T) (hl : l ∈ T') :
    ∃ g, IsRuleHom m (IsLowerRule hij m f S) H.one (H.isDiscSetting hj hl hjl)
      (H.isDiscSetting hi hl hil) g :=
  (H.isLocalRule_lower hl hij hjl hil hi hj).exists_isRuleHom (H.hasMaps_lower hi hj)

variable {Δ : MultiAnalyticData M} {P R : MarkedPath Z}

/-- The class of the maps of a change of the upper circles for regular paths. -/
theorem exists_upper_eq {g : PathMaps hij hil m f (S i j) (S i l)}
    (hg : IsRuleHom m (IsUpperRule hjl m f S) hk hS hS' g) (hj : j ∈ T') (hl : l ∈ T')
    (hP : (markedMultiData Z Δ).IsRegularPath 3 i j hij P)
    (hR : (markedMultiData Z Δ).IsRegularPath 3 i l hil R) : ∃ ψ φ h,
      IsUpperMap (markedMultiData Z Δ) m f hjl P R ψ ∧ IsReadOn Z φ ψ ∧
        g Z ⟨_, lowPathOf (S i j) hP⟩ ⟨_, lowPathOf (S i l) hR⟩ = VariableComplex.homMk φ h := by
  obtain ⟨ψ, hψ⟩ := (H.marked Z).exists_isUpperMap (hjl := hjl) hj hl hP hR
  obtain ⟨φ, hφ⟩ := exists_isReadOn ψ
  obtain ⟨h, e⟩ := hg.eq_homMk (r := ⟨_, lowPathOf (S i j) hP⟩) (q := ⟨_, lowPathOf (S i l) hR⟩)
    (lowPathOf (S i j) hP).2.1 (lowPathOf (S i l) hR).2.1 ⟨ψ, hψ, hφ⟩
  exact ⟨ψ, φ, h, hψ, hφ, e⟩

/-- The class of the maps of a change of the lower circles for regular paths. -/
theorem exists_lower_eq {g : PathMaps hjl hil m f (S j l) (S i l)}
    (hg : IsRuleHom m (IsLowerRule hij m f S) hk hT hS' g) (hi : i ∈ T) (hj : j ∈ T)
    (hP : (markedMultiData Z Δ).IsRegularPath 3 j l hjl P)
    (hR : (markedMultiData Z Δ).IsRegularPath 3 i l hil R) : ∃ ψ φ h,
      IsLowerMap (markedMultiData Z Δ) m f hij P R ψ ∧ IsReadOn Z φ ψ ∧
        g Z ⟨_, lowPathOf (S j l) hP⟩ ⟨_, lowPathOf (S i l) hR⟩ = VariableComplex.homMk φ h := by
  obtain ⟨ψ, hψ⟩ := (H.marked Z).exists_isLowerMap (hij := hij) hi hj hP hR
  obtain ⟨φ, hφ⟩ := exists_isReadOn ψ
  obtain ⟨h, e⟩ := hg.eq_homMk (r := ⟨_, lowPathOf (S j l) hP⟩) (q := ⟨_, lowPathOf (S i l) hR⟩)
    (lowPathOf (S j l) hP).2.1 (lowPathOf (S i l) hR).2.1 ⟨ψ, hψ, hφ⟩
  exact ⟨ψ, φ, h, hψ, hφ, e⟩

/-- **Two changes of the upper circles** compose. -/
theorem upper_comp {g : PathMaps hij hil m f (S i j) (S i l)}
    {g' : PathMaps hil hio m f (S i l) (S i o)} {g'' : PathMaps hij hio m f (S i j) (S i o)}
    (hg : IsRuleHom m (IsUpperRule hjl m f S) hk hS hS' g)
    (hg' : IsRuleHom m (IsUpperRule hlo m f S) hk hS' hS'' g')
    (hg'' : IsRuleHom m (IsUpperRule hjo m f S) hk hS hS'' g'') (hi : i ∈ T) (hj : j ∈ T')
    (hl : l ∈ T') (ho : o ∈ T') (r q t) : g Z r q ≫ g' Z q t = g'' Z r t := by
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData M
  obtain ⟨P, hP⟩ := exists_regularPath (markedMultiData Z Δ) hij
  obtain ⟨R, hR⟩ := exists_regularPath (markedMultiData Z Δ) hil
  obtain ⟨V, hV⟩ := exists_regularPath (markedMultiData Z Δ) hio
  obtain ⟨ψ, φ, h, hψ, hφ, e⟩ := H.exists_upper_eq hg hj hl hP hR
  obtain ⟨ψ', φ', h', hψ', hφ', e'⟩ := H.exists_upper_eq hg' hl ho hR hV
  obtain ⟨ψ'', φ'', h'', hψ'', hφ'', e''⟩ := H.exists_upper_eq hg'' hj ho hP hV
  rw [← hg.conj_comp_eq hg' r ⟨_, lowPathOf (S i j) hP⟩ q ⟨_, lowPathOf (S i l) hR⟩ t
    ⟨_, lowPathOf (S i o) hV⟩, ← hg''.conj_eq r ⟨_, lowPathOf (S i j) hP⟩ t
    ⟨_, lowPathOf (S i o) hV⟩, e, e', e'', VariableComplex.homMk_comp]
  congr 2
  refine (VariableComplex.homMk_eq_iff _ _).2 (IsReadOn.areEquivariantlyHomotopic hij hio
    (comp_comp_eq hφ hφ') hφ'' ?_)
  exact (H.marked Z).comp_upper hi hj hl ho ((H.marked Z).upper.hasTopProduct H.one _ hj hl ho hjl
    hlo hjo) hP hR hV hψ hψ' hψ''

/-- **Two changes of the lower circles** compose. -/
theorem lower_comp {g : PathMaps hlo hjo m f (S l o) (S j o)}
    {g' : PathMaps hjo hio m f (S j o) (S i o)} {g'' : PathMaps hlo hio m f (S l o) (S i o)}
    (hg : IsRuleHom m (IsLowerRule hjl m f S) hk hT'' hT' g)
    (hg' : IsRuleHom m (IsLowerRule hij m f S) hk hT' hS'' g')
    (hg'' : IsRuleHom m (IsLowerRule hil m f S) hk hT'' hS'' g'') (hi : i ∈ T) (hj : j ∈ T)
    (hl : l ∈ T) (ho : o ∈ T') (r q t) : g Z r q ≫ g' Z q t = g'' Z r t := by
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData M
  obtain ⟨P, hP⟩ := exists_regularPath (markedMultiData Z Δ) hlo
  obtain ⟨R, hR⟩ := exists_regularPath (markedMultiData Z Δ) hjo
  obtain ⟨V, hV⟩ := exists_regularPath (markedMultiData Z Δ) hio
  obtain ⟨ψ, φ, h, hψ, hφ, e⟩ := H.exists_lower_eq hg hj hl hP hR
  obtain ⟨ψ', φ', h', hψ', hφ', e'⟩ := H.exists_lower_eq hg' hi hj hR hV
  obtain ⟨ψ'', φ'', h'', hψ'', hφ'', e''⟩ := H.exists_lower_eq hg'' hi hl hP hV
  rw [← hg.conj_comp_eq hg' r ⟨_, lowPathOf (S l o) hP⟩ q ⟨_, lowPathOf (S j o) hR⟩ t
    ⟨_, lowPathOf (S i o) hV⟩, ← hg''.conj_eq r ⟨_, lowPathOf (S l o) hP⟩ t
    ⟨_, lowPathOf (S i o) hV⟩, e, e', e'', VariableComplex.homMk_comp]
  congr 2
  refine (VariableComplex.homMk_eq_iff _ _).2 (IsReadOn.areEquivariantlyHomotopic hlo hio
    (comp_comp_eq hφ hφ') hφ'' ?_)
  exact (H.marked Z).comp_lower hi hj hl ho ((H.marked Z).lower.hasTopProduct H.one _ hi hj hl hij
    hjl hil) hP hR hV hψ hψ' hψ''

/-- **Changes of the lower and of the upper circles** commute. -/
theorem upper_lower_comm {g₁ : PathMaps hjl hil m f (S j l) (S i l)}
    {g₂ : PathMaps hil hio m f (S i l) (S i o)} {g₃ : PathMaps hjl hjo m f (S j l) (S j o)}
    {g₄ : PathMaps hjo hio m f (S j o) (S i o)}
    (hg₁ : IsRuleHom m (IsLowerRule hij m f S) hk hT hS' g₁)
    (hg₂ : IsRuleHom m (IsUpperRule hlo m f S) hk hS' hS'' g₂)
    (hg₃ : IsRuleHom m (IsUpperRule hlo m f S) hk hT hT' g₃)
    (hg₄ : IsRuleHom m (IsLowerRule hij m f S) hk hT' hS'' g₄) (hi : i ∈ T) (hj : j ∈ T)
    (hl : l ∈ T') (ho : o ∈ T') (r q q' t) : g₁ Z r q ≫ g₂ Z q t = g₃ Z r q' ≫ g₄ Z q' t := by
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData M
  obtain ⟨R, hR⟩ := exists_regularPath (markedMultiData Z Δ) hjl
  obtain ⟨P', hP'⟩ := exists_regularPath (markedMultiData Z Δ) hil
  obtain ⟨P, hP⟩ := exists_regularPath (markedMultiData Z Δ) hjo
  obtain ⟨V, hV⟩ := exists_regularPath (markedMultiData Z Δ) hio
  obtain ⟨ψ₁, φ₁, h₁, hψ₁, hφ₁, e₁⟩ := H.exists_lower_eq hg₁ hi hj hR hP'
  obtain ⟨ψ₂, φ₂, h₂, hψ₂, hφ₂, e₂⟩ := H.exists_upper_eq hg₂ hl ho hP' hV
  obtain ⟨ψ₃, φ₃, h₃, hψ₃, hφ₃, e₃⟩ := H.exists_upper_eq hg₃ hl ho hR hP
  obtain ⟨ψ₄, φ₄, h₄, hψ₄, hφ₄, e₄⟩ := H.exists_lower_eq hg₄ hi hj hP hV
  rw [← hg₁.conj_comp_eq hg₂ r ⟨_, lowPathOf (S j l) hR⟩ q ⟨_, lowPathOf (S i l) hP'⟩ t
    ⟨_, lowPathOf (S i o) hV⟩, ← hg₃.conj_comp_eq hg₄ r ⟨_, lowPathOf (S j l) hR⟩ q'
    ⟨_, lowPathOf (S j o) hP⟩ t ⟨_, lowPathOf (S i o) hV⟩, e₁, e₂, e₃, e₄,
    VariableComplex.homMk_comp, VariableComplex.homMk_comp]
  congr 2
  refine (VariableComplex.homMk_eq_iff _ _).2 (IsReadOn.areEquivariantlyHomotopic hjl hio
    (comp_comp_eq hφ₁ hφ₂) (comp_comp_eq hφ₃ hφ₄) ?_)
  exact (H.marked Z).comp_comm hi hj hl ho hR hP' hP hV hψ₁ hψ₄ hψ₃ hψ₂

/-- **Changes of the upper circles** are isomorphisms. -/
theorem isIso_upper {g : PathMaps hij hil m f (S i j) (S i l)}
    (hg : IsRuleHom m (IsUpperRule hjl m f S) hk hS hS' g) (hi : i ∈ T) (hj : j ∈ T') (hl : l ∈ T')
    (r q) : IsIso (g Z r q) := by
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData M
  obtain ⟨P, hP⟩ := exists_regularPath (markedMultiData Z Δ) hij
  obtain ⟨R, hR⟩ := exists_regularPath (markedMultiData Z Δ) hil
  obtain ⟨ψ, φ, h, hψ, hφ, e⟩ := H.exists_upper_eq hg hj hl hP hR
  have := isIso_homMk h (hφ.hasHomotopyInverse hij hil
    ((H.marked Z).hasInverseAt_upper hi hj hl hP hR hψ))
  rw [← hg.conj_eq r ⟨_, lowPathOf (S i j) hP⟩ q ⟨_, lowPathOf (S i l) hR⟩, e]
  infer_instance

/-- **Changes of the lower circles** are isomorphisms. -/
theorem isIso_lower {g : PathMaps hjl hil m f (S j l) (S i l)}
    (hg : IsRuleHom m (IsLowerRule hij m f S) hk hT hS' g) (hi : i ∈ T) (hj : j ∈ T) (hl : l ∈ T')
    (r q) : IsIso (g Z r q) := by
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData M
  obtain ⟨P, hP⟩ := exists_regularPath (markedMultiData Z Δ) hjl
  obtain ⟨R, hR⟩ := exists_regularPath (markedMultiData Z Δ) hil
  obtain ⟨ψ, φ, h, hψ, hφ, e⟩ := H.exists_lower_eq hg hi hj hP hR
  have := isIso_homMk h (hφ.hasHomotopyInverse hjl hil
    ((H.marked Z).hasInverseAt_lower hi hj hl hP hR hψ))
  rw [← hg.conj_eq r ⟨_, lowPathOf (S j l) hP⟩ q ⟨_, lowPathOf (S i l) hR⟩, e]
  infer_instance

end IsSideSetting

end FurtherProofs.FloerNaturality
