import Canon.Lemmas.FurtherTheory.StolzTeichner.CliffordOperators
import Canon.Lemmas.FurtherTheory.StolzTeichner.CoreCoefficients
import Canon.Lemmas.FurtherTheory.StolzTeichner.PointAlgebra

/-!
# The Clifford algebra of a collar is not zero

## Main results

* `FurtherTheory.Collar.exists_isCliffordMap`: a nontrivial algebra with the relations of the
  Clifford algebra of the spinors on the core of a collar over the point.
* `FurtherTheory.Collar.IsCliffordAlgebra.one_ne_zero`: so the Clifford algebra is not zero.
-/

open TopologicalSpace Set MeasureTheory

noncomputable section

namespace FurtherTheory

open CSManifold ModuleSheaf

variable {S : CSManifold.{0}}

/-- The graded algebra `A ⊕ ε A`, with an odd element `ε` that commutes with `A` and has the square
one, as a family over the point. -/
theorem ModuleSheaf.exists_doubledAlgebra (hS : S.IsPoint) (A : Type) [NormedRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] :
    ∃ (V : ModuleSheaf S) (m : Bilinear V V V) (i ε : A →L[ℂ] V.sections ⊤),
      (∀ x y z, m.app ⊤ (m.app ⊤ x y) z = m.app ⊤ x (m.app ⊤ y z)) ∧
      (∀ x, m.app ⊤ (i 1) x = x ∧ m.app ⊤ x (i 1) = x) ∧ Function.Injective i ∧
      (∀ x, V.parity ⊤ (i x) = i x ∧ V.parity ⊤ (ε x) = -ε x) ∧
      ∀ x y, m.app ⊤ (i x) (ε y) = ε (x * y) ∧ m.app ⊤ (ε x) (i y) = ε (x * y) ∧
        m.app ⊤ (ε x) (ε y) = i (x * y) := by
  obtain ⟨s⟩ := hS.2.2
  obtain ⟨t, ht⟩ := S.locallyTrivial s.default
  let f := t.pointHom ht 0
  let w₀ : Opens.comap f.toContinuousMap ⊤ := ⟨⟨0, trivial⟩, trivial⟩
  let P : A × A →ₐ[ℂ] A × A := (AlgHom.snd ℂ A A).prod (AlgHom.fst ℂ A A)
  refine ⟨ofAlgebra f (P := P) (continuous_snd.prodMk continuous_fst) fun _ => rfl,
    mulAlgebra f _ _, ContinuousLinearMap.pi fun _ => (ContinuousLinearMap.id ℂ A).prod (.id ℂ A),
    ContinuousLinearMap.pi fun _ => (ContinuousLinearMap.id ℂ A).prod (-ContinuousLinearMap.id ℂ A),
    fun x y z => mul_assoc (G := _ → _) x y z,
    fun x => ⟨one_mul (M := _ → _) x, mul_one (M := _ → _) x⟩,
    fun x y h => congrArg Prod.fst (congrFun h w₀),
    fun x => ⟨rfl, funext fun _ => Prod.ext rfl (neg_neg x).symm⟩,
    fun x y => ⟨funext fun _ => Prod.ext rfl (mul_neg x y),
      funext fun _ => Prod.ext rfl (neg_mul x y), funext fun _ => Prod.ext rfl (neg_mul_neg x y)⟩⟩

/-- There is a nontrivial algebra with the relations of the Clifford algebra of the spinors on the
core of a collar over the point. -/
theorem Collar.exists_isCliffordMap (hS : S.IsPoint) (Y : Collar S) :
    ∃ (V : ModuleSheaf S) (m : Bilinear V V V) (e : V.sections ⊤)
      (j : Y.core.oddFunctions ⊤ →ₗ[ℂ] V.sections ⊤), Y.IsCliffordMap m e j ∧ e ≠ 0 := by
  have : Subsingleton S.space := hS.2.2.elim fun _ => inferInstance
  have : CompactSpace Y.core.space :=
    isCompact_univ_iff.1 (Y.isProperMap_core.isCompact_preimage isCompact_univ)
  let : MeasurableSpace Y.core.space := borel _
  have : BorelSpace Y.core.space := ⟨rfl⟩
  obtain ⟨ρ, g, μ, _, hρ, hρ'⟩ := Y.exists_continuousMap hS
  obtain ⟨A, _, _, ψ, hψ⟩ := exists_clifford_continuousMap μ g
  let := (Y.core.functionsTopology ⊤).induced (Subtype.val : Y.core.oddFunctions ⊤ → _)
  obtain ⟨V, m, i, ε, h₁, h₂, hi, h₃, h₄⟩ := exists_doubledAlgebra hS A
  refine ⟨V, m, i 1, ε.toLinearMap ∘ₗ ψ.toLinearMap ∘ₗ ρ, ⟨h₁, h₂, ε.continuous.comp
    (ψ.continuous.comp hρ), fun a => (h₃ _).2, fun a b w h => ?_⟩,
      (map_ne_zero_iff i hi).2 one_ne_zero⟩
  refine (congrArg₂ (· + ·) (h₄ _ _).2.2 (h₄ _ _).2.2).trans ?_
  rw [← map_add, ← map_smul, hρ' a b w h]
  exact congrArg i (hψ _ _)

theorem SuperCylinder.exists_isCliffordMap : ∃ (V : ModuleSheaf (superDomain 0 0 ⊤))
    (m : Bilinear V V V) (e : V.sections ⊤) (j : (circle ⊤ 0).core.oddFunctions ⊤ →ₗ[ℂ]
      V.sections ⊤), (circle ⊤ 0).IsCliffordMap m e j ∧ e ≠ 0 :=
  Collar.exists_isCliffordMap isPoint_superDomain _

/-- The Clifford algebra of a collar is not zero. -/
theorem Collar.IsCliffordAlgebra.one_ne_zero {Y : Collar S} {V : ModuleSheaf S}
    {m : Bilinear V V V} {e : V.sections ⊤} {j : Y.core.oddFunctions ⊤ →ₗ[ℂ] V.sections ⊤}
    (h : Y.IsCliffordAlgebra m e j) : e ≠ 0 := by
  obtain ⟨W, m', e', j', h', he'⟩ := Y.exists_isCliffordMap h.1
  obtain ⟨L, ⟨hL, -⟩, -⟩ := h.2.2 m' e' j' h'
  rintro rfl
  exact he' (hL.symm.trans (map_zero (L.app ⊤)))

end FurtherTheory

end
