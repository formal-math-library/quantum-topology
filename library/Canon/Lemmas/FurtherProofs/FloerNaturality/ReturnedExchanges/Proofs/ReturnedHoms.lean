/-
The classes of an exchange of circles and of the exchange back.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.LoopClasses.Proofs.NaturalLoops
import Canon.Lemmas.FurtherProofs.FloerNaturality.ReturnedExchanges.Proofs.ReturnedExchanges

/-!
# The morphisms of an exchange and of the exchange back

Let a circle of the upper circles be exchanged for a dual one and back.  The composite of the two
morphisms between the complexes of all paths is the morphism of the change of the upper circles,
followed by the action of the new circle.

## Main results

* `FurtherProofs.FloerNaturality.IsTorsionExchange.comp_eq_loopHom`: the composite.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open Bruschlinsky
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {M : MultiDiagram N} [Fact (1 ≤ (3 : ℝ≥0∞))] {m : Fin M.k} {f : Flavour}
  {i j l o : Fin N} {hij : i ≠ j} {hjl : j ≠ l} {hlo : l ≠ o} {hil : i ≠ l} {hjo : j ≠ o}
  {hio : i ≠ o} {hk : M.k = 1} {Z : MarkedSurface M.Surface} {T T' T'' : Set (Fin N)}

/-- **An exchange of the upper circles followed by the exchange back** is the change of the upper
circles followed by the action of a parity, when points with this parity that the lower and the
first upper circles do not see take the highest class to its image. -/
theorem IsTorsionExchange.comp_eq_loopHom (H : IsTorsionExchange (markedMulti M Z) m T T' T'')
    (hi : i ∈ T) (hj : j ∈ T') (ho : o ∈ T') (hl : l ∈ T'')
    (hle : InvolutiveCobordism.familySpan H.one m i ⊓ InvolutiveCobordism.familySpan H.one m l ≤
      InvolutiveCobordism.familySpan H.one m j)
    (htors : ∀ y ∈ torsionGenerators (markedMulti M Z) m j l,
      ∀ z ∈ torsionGenerators (markedMulti M Z) m l o, ∀ v,
        Nonempty ((markedMulti M Z).TriClass y z v) → v ∈ torsionGenerators (markedMulti M Z) m j o)
    {ι : Type*} [Fintype ι] {p : ι → M.Surface} (hp : ∀ c, p c ∉ ⋃ e, familySet M.curve e)
    (hcard : Even (Fintype.card ι)) {μ : (H1 M.Surface →ₗ[ℤ] ℤ) →+ ZMod 2}
    (hμ : HasParity μ (M.curve i) (M.curve o) p) (hpair : PairOff M i j p)
    {Δ : MultiAnalyticData M}
    (h : HasLoopImage (markedMultiData Z Δ) m hjl hlo hjo (Z.map ∘ p))
    (C₁ : IsTopCorner M m f (torsionGenerators M m) i hjl)
    (C₂ : IsTopCorner M m f (torsionGenerators M m) i hlo)
    (C₃ : IsTopCorner M m f (torsionGenerators M m) i hjo)
    {S₁ : Set (M.Generator i j)} {S₂ : Set (M.Generator i l)} {S₃ : Set (M.Generator i o)}
    (h₁ : S₁ = torsionGenerators M m i j) (h₂ : S₂ = torsionGenerators M m i l)
    (h₃ : S₃ = torsionGenerators M m i o) {hS : IsDiscSetting (M.pair i j hij) f S₁}
    {hS' : IsDiscSetting (M.pair i l hil) f S₂} {hS'' : IsDiscSetting (M.pair i o hio) f S₃}
    {g : PathMaps hij hil m f S₁ S₂} {g' : PathMaps hil hio m f S₂ S₃}
    {g'' : PathMaps hij hio m f S₁ S₃} (hg : IsRuleHom m (IsTurnRule hjl m f _ _) hk hS hS' g)
    (hg' : IsRuleHom m (IsTurnRule hlo m f _ _) hk hS' hS'' g')
    (hg'' : IsRuleHom m (IsTurnRule hjo m f _ _) hk hS hS'' g'')
    (r : PathDatum (D := M.pair i j hij) S₁ Z) (q : PathDatum (D := M.pair i l hil) S₂ Z)
    (t : PathDatum (D := M.pair i o hio) S₃ Z) :
    g Z r q ≫ g' Z q t = g'' Z r t ≫ loopHom (D := M.pair i o hio) μ m f hk hS'' t := by
  subst h₁ h₂ h₃
  obtain ⟨P, hP⟩ := exists_regularPath (markedMultiData Z Δ) hij
  obtain ⟨R, hR⟩ := exists_regularPath (markedMultiData Z Δ) hil
  obtain ⟨V, hV⟩ := exists_regularPath (markedMultiData Z Δ) hio
  obtain ⟨ψ, φ, h₁, hψ, hφ, e⟩ := C₁.exists_eq hg hP hR
  obtain ⟨ψ', φ', h₂, hψ', hφ', e'⟩ := C₂.exists_eq hg' hR hV
  obtain ⟨Ψ, Φ, h₃, hΨ, hΦ, e''⟩ := C₃.exists_eq hg'' hP hV
  set r₀ : PathDatum (D := M.pair i j hij) (torsionGenerators M m i j) Z := ⟨_, lowPathOf _ hP⟩
  set q₀ : PathDatum (D := M.pair i l hil) (torsionGenerators M m i l) Z := ⟨_, lowPathOf _ hR⟩
  set t₀ : PathDatum (D := M.pair i o hio) (torsionGenerators M m i o) Z := ⟨_, lowPathOf _ hV⟩
  suffices key : g Z r₀ q₀ ≫ g' Z q₀ t₀ =
      g'' Z r₀ t₀ ≫ loopHom (D := M.pair i o hio) μ m f hk hS'' t₀ by
    rw [← hg.conj_comp_eq hg' r r₀ q q₀ t t₀, key, ← hg''.conj_eq r r₀ t t₀, Category.assoc,
      Category.assoc, Category.assoc]
    exact congrArg (_ ≫ g'' Z r₀ t₀ ≫ ·)
      (loopHom_comp_pathIso (D := M.pair i o hio) μ t₀ t)
  have hoff : ∀ x, p x ∈ offCurves (range ∘ M.curve i) (range ∘ M.curve o) := fun x =>
    FloerTheory.mem_offCurves_of_notMem (M.notMem_circle (hp x) i) (M.notMem_circle (hp x) o)
  rw [e, e', e'', loopHom_eq_pathLoop (D := M.pair i o hio) m f hk hS'' t₀ hoff hcard hμ]
  simp only [pathLoop, VariableComplex.homMk_comp]
  -- the torsion generators on the marked surface
  have key : ∀ {S₁ : Set ((markedMulti M Z).Generator i j)}
      {S₂ : Set ((markedMulti M Z).Generator i l)} {S₃ : Set ((markedMulti M Z).Generator i o)},
      S₁ = torsionGenerators (markedMulti M Z) m i j →
      S₂ = torsionGenerators (markedMulti M Z) m i l →
      S₃ = torsionGenerators (markedMulti M Z) m i o →
      ∀ {ψ : (S₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₂ × f.levels →₀ ZMod 2)}
        {ψ' : (S₂ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2)}
        {Ψ : (S₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2)},
        IsUpperMap (markedMultiData Z Δ) m f hjl P R ψ →
        IsUpperMap (markedMultiData Z Δ) m f hlo R V ψ' →
        IsUpperMap (markedMultiData Z Δ) m f hjo P V Ψ →
          AreHomotopicAt (D := markedMulti M Z) m P V (ψ' ∘ₗ ψ)
            (loopMap (D := markedMulti M Z) m f S₃ (Z.map ∘ p) V ∘ₗ Ψ) := by
    rintro _ _ _ rfl rfl rfl _ _ _ hψ hψ' hΨ
    have := H.comp_return hi hj ho hl hle htors h (notMem_familySet_marked hp Z) hP hR hV hψ hψ' hΨ
    rwa [(hpair.marked Z).loopMap_eq_zero, LinearMap.comp_zero, zero_add] at this
  exact (VariableComplex.homMk_eq_iff _ _).2 (IsReadOn.areEquivariantlyHomotopic hij hio
    (comp_comp_eq hφ hφ') (comp_comp_eq hΦ (isReadOn_levelMap fun _ _ _ => rfl))
    (key (image_markedPoint_torsionGenerators m hij Z) (image_markedPoint_torsionGenerators m hil Z)
      (image_markedPoint_torsionGenerators m hio Z) hψ hψ' hΨ))

end FurtherProofs.FloerNaturality
