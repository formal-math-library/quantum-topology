import Canon.Lemmas.LanglandsTheory.SegalLocal.ColourCover
import Canon.Lemmas.LanglandsTheory.SegalLocal.RootedGlue

/-!
# Squares of operations along which chains glue

Four maps of operations, to two parts and from these to a common part, along which chains with
roots glue: the part after keeps all labels, the other keeps those of the common part, the parts
cover every cut and every run of one input lies over a run of a part.  The parts at a colour whose
neighbours over the output are kept form such a square.

## Main definitions and results

* `LanglandsTheory.IsGluingSquare`
* `LanglandsTheory.isGluingSquare_colour`
-/

noncomputable section

universe w

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.FactorisationOperation

namespace LanglandsTheory

variable {ρ ρU ρY ρV : FactorisationOperation.{w}}

/-- Chains and their roots glue along the square. -/
structure IsGluingSquare (ou : ρ ⟶ ρU) (ov : ρ ⟶ ρY) (opu : ρU ⟶ ρV) (opy : ρY ⟶ ρV) : Prop where
  /-- The parts cover the cuts. -/
  cover : IsCoveredByParts ou ov opu opy
  /-- The part after keeps all labels. -/
  surjective_after : Function.Surjective (labelMap ov)
  /-- The part over the colour has the labels of the common part. -/
  surjective_over : Function.Surjective (labelMap opu)
  /-- The part after keeps the kind. -/
  isHecke_after : (colour ρY).isHecke = (colour ρ).isHecke
  /-- The common part has the kind of the part over the colour. -/
  isHecke_over : (colour ρV).isHecke = (colour ρU).isHecke
  /-- The part over the colour is of Hecke kind only under a Hecke output. -/
  isHecke_of_over : (colour ρU).isHecke = true → (colour ρ).isHecke = true
  /-- A run of one input lies over a run of a part. -/
  exists_run : ∀ D : RootSet ρ, D.carrier.Subsingleton →
    (∃ E, RootSet.IsComap ou D E) ∨ ∃ F, RootSet.IsComap ov D F
  /-- A run of one input of the part over the colour has one input over it. -/
  overRun : ∀ E : RootSet ρU, E.carrier.Subsingleton → (RootSet.comap ou E).carrier.Subsingleton
  /-- A run of one input of the part after has one input over it and none over the colour, or
  lies over a run of the common part. -/
  afterRun : ∀ F : RootSet ρY, F.carrier.Subsingleton →
    ((RootSet.comap ov F).carrier.Subsingleton ∧
      ∀ E, ¬ RootSet.IsComap ou (RootSet.comap ov F) E) ∨ ∃ G, RootSet.IsComap opy F G

variable {S T Z : FactorisationOperad.{w}} {φ : S ⟶ T} {γ : T ⟶ Z} {d : Fin T.index.card}
  {c : Fin Z.index.card} (hdc : γ.index d = some c)
  (hkept : ∀ b, γ.index b = some c → b ≠ d → ∀ a a', φ.index a = some b → φ.index a' = some b →
    (S.colour a).isHecke = true → (S.colour a').isHecke = true → a = a')
  {ov : (⟨S, Z, φ ≫ γ, c⟩ : FactorisationOperation.{w}) ⟶ ⟨T, Z, γ, c⟩}
  {ou : (⟨S, Z, φ ≫ γ, c⟩ : FactorisationOperation.{w}) ⟶ ⟨S, T, φ, d⟩}
  {opu : (⟨S, T, φ, d⟩ : FactorisationOperation.{w}) ⟶ ⟨T, T, 𝟙 T, d⟩}
  {opy : (⟨T, Z, γ, c⟩ : FactorisationOperation.{w}) ⟶ ⟨T, T, 𝟙 T, d⟩}

include hdc hkept in
/-- **The parts at a colour form a square along which chains glue.** -/
theorem isGluingSquare_colour (hov : ov.pre = φ ∧ ov.post = 𝟙 Z)
    (hou : ou.pre = 𝟙 S ∧ ou.post = γ) (hopu : opu.pre = φ ∧ opu.post = 𝟙 T)
    (hopy : opy.pre = 𝟙 T ∧ opy.post = γ) : IsGluingSquare ou ov opu opy := by
  have cover := isCoveredByParts_colour hdc hkept hov hou hopu hopy
  obtain ⟨pv, qv, hv₁, hv₂⟩ := ov
  obtain ⟨pu, qu, hu₁, hu₂⟩ := ou
  obtain ⟨pu', qu', hu₁', hu₂'⟩ := opu
  obtain ⟨pv', qv', hv₁', hv₂'⟩ := opy
  dsimp only at hov hou hopu hopy
  obtain ⟨rv₁, rv₂⟩ := hov
  obtain ⟨ru₁, ru₂⟩ := hou
  obtain ⟨ru₁', ru₂'⟩ := hopu
  obtain ⟨rv₁', rv₂'⟩ := hopy
  subst pv qv pu qu pu' qu' pv' qv'
  refine ⟨cover, fun i => ⟨i, Fin.ext rfl⟩, fun i => ⟨i, Fin.ext rfl⟩, rfl, rfl,
    fun h => γ.hecke_of_meets hdc h, fun D hD => ?_, fun E hE => ?_, fun F hF => ?_⟩
  · obtain ⟨a, ha⟩ := D.nonempty
    obtain ⟨hk, har⟩ := D.subset_heckeInputs ha
    obtain ⟨b, hab, hbc⟩ := FactorisationOperad.exists_of_comp_eq_some har
    by_cases hbd : b = d
    · refine Or.inl ⟨inputRun (x := a) ⟨hk, hbd ▸ hab⟩, ?_⟩
      refine (hD.eq_singleton_of_mem ha).trans (Set.ext fun x => ⟨?_, ?_⟩)
      · rintro rfl
        exact ⟨hk, x, rfl, rfl, hbd ▸ hab⟩
      · rintro ⟨-, y, hy, hxy, -⟩
        exact (Option.some_injective _ hxy).trans hy
    · refine Or.inr ⟨inputRun (x := b) ⟨φ.hecke_of_meets hab hk, hbc⟩, ?_⟩
      refine (hD.eq_singleton_of_mem ha).trans (Set.ext fun x => ⟨?_, ?_⟩)
      · rintro rfl
        exact ⟨hk, b, rfl, hab, hbc⟩
      · rintro ⟨hxk, y, hy, hxy, -⟩
        obtain rfl : y = b := hy
        exact hkept y hbc hbd x a hxy hab hxk hk
  · rintro x ⟨-, x', hx', hxx, -⟩ y ⟨-, y', hy', hyy, -⟩
    exact (Option.some_injective _ hxx).trans
      ((hE hx' hy').trans (Option.some_injective _ hyy).symm)
  · obtain ⟨b, hb⟩ := F.nonempty
    obtain ⟨hbk, hbc⟩ := F.subset_heckeInputs hb
    by_cases hbd : b = d
    · subst hbd
      refine Or.inr ⟨inputRun (x := b) ⟨hbk, rfl⟩, ?_⟩
      refine (hF.eq_singleton_of_mem hb).trans (Set.ext fun x => ⟨?_, ?_⟩)
      · rintro rfl
        exact ⟨hbk, x, rfl, rfl, rfl⟩
      · rintro ⟨-, y, hy, hxy, -⟩
        exact (Option.some_injective _ hxy).trans hy
    refine Or.inl ⟨?_, fun E hE => ?_⟩
    · rintro x ⟨hxk, x', hx', hxx, -⟩ y ⟨hyk, y', hy', hyy, -⟩
      obtain rfl := hF hx' hb
      obtain rfl := hF hy' hb
      exact hkept _ hbc hbd x y hxx hyy hxk hyk
    · obtain ⟨a, ha⟩ := (RootSet.comap (ρ := (⟨S, Z, φ ≫ γ, c⟩ : FactorisationOperation.{w}))
        ⟨φ, 𝟙 Z, hv₁, hv₂⟩ F).nonempty
      obtain ⟨-, a', -, haa, had⟩ := hE.le ha
      obtain ⟨-, b', hb', hab', -⟩ := ha
      obtain rfl := hF hb' hb
      obtain rfl := Option.some_injective _ haa
      exact hbd (Option.some_injective _ (hab'.symm.trans had))

end LanglandsTheory

end
