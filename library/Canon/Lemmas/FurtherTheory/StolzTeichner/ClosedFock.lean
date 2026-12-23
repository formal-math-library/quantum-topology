import Canon.FurtherTheory.StolzTeichner.FermionicTwist.FockModule
import Canon.Lemmas.FurtherTheory.StolzTeichner.CoreSpinors
import Canon.Lemmas.FurtherTheory.StolzTeichner.EmptyClifford

/-!
# The Fock module of a closed surface

The Clifford algebra of an empty collar consists of the multiples of its unit.  So the Fock module
of a closed surface is a line, the dual of the top exterior power of the harmonic spinors.

## Main results

* `FurtherTheory.Bordism.isFockModule_closed`, `FurtherTheory.Bordism.IsFockModule.isFreeOn`: the
  Fock modules of a closed surface are the lines whose degree is the number of closed spinors.
-/

open TopologicalSpace Set Module

noncomputable section

universe u

namespace FurtherTheory

open CSManifold ModuleSheaf

variable {S : CSManifold.{u}}

namespace Bordism

variable {Y₀ Y₁ : Collar S} {B : Bordism Y₀ Y₁} [h₀ : IsEmpty Y₀.core.space]
  [h₁ : IsEmpty Y₁.core.space] {A₀ A₁ V W : ModuleSheaf S} {m₀ : Bilinear A₀ A₀ A₀}
  {e₀ : A₀.sections ⊤} {j₀ : Y₀.core.oddFunctions ⊤ →ₗ[ℂ] A₀.sections ⊤} {m₁ : Bilinear A₁ A₁ A₁}
  {e₁ : A₁.sections ⊤} {j₁ : Y₁.core.oddFunctions ⊤ →ₗ[ℂ] A₁.sections ⊤} {l : Bilinear A₁ V V}
  {r : Bilinear V A₀ V} {l' : Bilinear A₁ W W} {r' : Bilinear W A₀ W}

include h₀ h₁ in
/-- In a bimodule over the algebras of empty collars every homogeneous element is a vacuum. -/
theorem isVacuum_of_isEmpty (B : Bordism Y₀ Y₁)
    (j₀ : Y₀.core.oddFunctions ⊤ →ₗ[ℂ] A₀.sections ⊤)
    (j₁ : Y₁.core.oddFunctions ⊤ →ₗ[ℂ] A₁.sections ⊤) (l : Bilinear A₁ V V) (r : Bilinear V A₀ V)
    {k : ℕ} {x : V.sections ⊤} (hx : V.HasDegree x k) : B.IsVacuum j₀ j₁ l r k x := by
  refine ⟨hx, fun a₁ a₀ _ => ?_⟩
  obtain rfl : a₀ = 0 := Subtype.ext (Subsingleton.elim _ _)
  obtain rfl : a₁ = 0 := Subtype.ext (Subsingleton.elim _ _)
  rw [map_zero, map_zero, map_zero, map_zero, LinearMap.zero_apply, smul_zero]

include h₀ h₁ in
/-- The algebras of empty collars act by numbers, so that all maps respect the actions. -/
theorem isBimodule_hom (hA₀ : Y₀.IsCliffordAlgebra m₀ e₀ j₀) (hA₁ : Y₁.IsCliffordAlgebra m₁ e₁ j₁)
    (h : IsBimodule m₀ e₀ m₁ e₁ l r) (h' : IsBimodule m₀ e₀ m₁ e₁ l' r') (L : Hom (.id S) V W) :
    (∀ a x, L.app ⊤ (l.app ⊤ a x) = l'.app ⊤ a (L.app ⊤ x)) ∧
      ∀ x a, L.app ⊤ (r.app ⊤ x a) = r'.app ⊤ (L.app ⊤ x) a := by
  refine ⟨fun a x => ?_, fun x a => ?_⟩
  · obtain ⟨c, rfl⟩ := hA₁.exists_smul_unit a
    rw [l.app_smul_left, l'.app_smul_left, (h.1 _).1, (h'.1 _).1]
    exact L.app_smul ⊤ c x
  · obtain ⟨c, rfl⟩ := hA₀.exists_smul_unit a
    rw [r.app_smul_right_even _ _ _ _ (hA₀.1.parity_eq _),
      r'.app_smul_right_even _ _ _ _ (hA₀.1.parity_eq _), (h.1 _).2, (h'.1 _).2]
    exact L.app_smul ⊤ c x

include h₀ h₁ in
/-- The algebras of empty collars act on every family by numbers. -/
theorem exists_isBimodule (hA₀ : Y₀.IsCliffordAlgebra m₀ e₀ j₀)
    (hA₁ : Y₁.IsCliffordAlgebra m₁ e₁ j₁) (O : ModuleSheaf S) :
    ∃ (l : Bilinear A₁ O O) (r : Bilinear O A₀ O), IsBimodule m₀ e₀ m₁ e₁ l r := by
  have hS := hA₀.1
  have p₀ := Bilinear.parity_one hA₀.2.1.2.1
  have p₁ := Bilinear.parity_one hA₁.2.1.2.1
  let l : Bilinear A₁ O O := (smulBilinear O).precomp (hA₁.isFreeOn.coordinate p₁) (.id O)
  let r : Bilinear O A₀ O := ((smulBilinear O).precomp (hA₀.isFreeOn.coordinate p₀) (.id O)).swap
  have hl : ∀ (c : S.functions ⊤) x, l.app ⊤ (c • e₁) x = c • x := fun c x =>
    congrArg (fun c : S.functions ⊤ => c • x) (hA₁.isFreeOn.coordinate_smul_self p₁ c)
  have hr : ∀ (c : S.functions ⊤) x, r.app ⊤ x (c • e₀) = c • x := fun c x => by
    refine (Bilinear.swapApp_of_even _ ?_ x).trans (congrArg (fun c : S.functions ⊤ => c • x)
      (hA₀.isFreeOn.coordinate_smul_self p₀ c))
    rw [A₀.parity_smul, hS.parity_eq, p₀]
  refine ⟨l, r, fun x => ⟨?_, ?_⟩, fun a b x => ?_, fun x a b => ?_, fun a x b => ?_⟩
  · simpa only [one_smul] using hl 1 x
  · simpa only [one_smul] using hr 1 x
  · obtain ⟨c, rfl⟩ := hA₁.exists_smul_unit a
    obtain ⟨d, rfl⟩ := hA₁.exists_smul_unit b
    rw [m₁.app_smul_left, (hA₁.2.1.2.1 _).1, smul_smul, hl, hl, hl, smul_smul]
  · obtain ⟨c, rfl⟩ := hA₀.exists_smul_unit a
    obtain ⟨d, rfl⟩ := hA₀.exists_smul_unit b
    rw [m₀.app_smul_left, (hA₀.2.1.2.1 _).1, smul_smul, hr, hr, hr, smul_smul,
      (S.functions ⊤).even_comm d c (hS.parity_eq _)]
  · obtain ⟨c, rfl⟩ := hA₁.exists_smul_unit a
    obtain ⟨d, rfl⟩ := hA₀.exists_smul_unit b
    rw [hl, hl, hr, hr, smul_smul, smul_smul, (S.functions ⊤).even_comm c d (hS.parity_eq _)]

/-- The linear map from the alternating forms with a basis `b` to the multiples of `x`. -/
def vacua {E : Type*} [AddCommGroup E] [Module ℂ E] {k : ℕ} (b : Fin k → E)
    (x : V.sections ⊤) : (E [⋀^Fin k]→ₗ[ℂ] ℂ) →ₗ[ℂ] V.sections ⊤ where
  toFun d := d b • x
  map_add' _ _ := add_smul _ _ _
  map_smul' _ _ := mul_smul _ _ _

include h₀ h₁ in
/-- A line whose degree is the number of closed spinors is the Fock module of a closed surface. -/
theorem isFockModule_closed (hA₀ : Y₀.IsCliffordAlgebra m₀ e₀ j₀)
    (hA₁ : Y₁.IsCliffordAlgebra m₁ e₁ j₁) (hlr : IsBimodule m₀ e₀ m₁ e₁ l r) {k : ℕ}
    (b : Basis (Fin k) ℂ B.closedSpinors) {x : V.sections ⊤} (hx : V.IsFreeOn x)
    (hk : V.HasDegree x k) : B.IsFockModule m₀ e₀ j₀ m₁ e₁ j₁ l r (vacua b x) := by
  refine ⟨hA₀, hA₁, (finrank_eq_card_basis b).trans (Fintype.card_fin k), hlr, fun d =>
    B.isVacuum_of_isEmpty j₀ j₁ l r ?_, fun {W} l' r' h' v' hv' => ?_⟩
  · exact (map_smul (V.parity ⊤) _ _).trans ((congrArg _ hk).trans (smul_comm _ _ _))
  · obtain ⟨L, hL⟩ := hx.exists_hom hk (hv' b.det).1
    obtain ⟨h₂, h₃⟩ := isBimodule_hom hA₀ hA₁ hlr h' L
    refine ⟨L, ⟨h₂, h₃, fun d => ?_⟩, fun L' h => hx.hom_ext ?_⟩
    · refine ((L.linearMap ⊤).map_smul_of_tower (d b) x).trans ((congrArg (d b • ·) hL).trans ?_)
      rw [← map_smul, ← d.eq_smul_basis_det b]
    · refine Eq.trans ?_ ((h.2.2 b.det).trans hL.symm)
      exact congrArg (L'.app ⊤) ((congrArg (· • x) b.det_self).trans (one_smul ℂ x)).symm

include h₀ h₁ in
/-- The Fock module of a closed surface is a line, whose degree is the number of closed spinors. -/
theorem IsFockModule.isFreeOn {k : ℕ}
    {v : (B.closedSpinors [⋀^Fin k]→ₗ[ℂ] ℂ) →ₗ[ℂ] V.sections ⊤}
    (h : B.IsFockModule m₀ e₀ j₀ m₁ e₁ j₁ l r v) (b : Basis (Fin k) ℂ B.closedSpinors) :
    V.IsFreeOn (v b.det) := by
  obtain ⟨hA₀, hA₁, -, hlr, hv, hV⟩ := h
  obtain ⟨O, e, he, hd⟩ := exists_isFreeOn S k
  obtain ⟨l', r', h'⟩ := exists_isBimodule hA₀ hA₁ O
  have hO := isFockModule_closed hA₀ hA₁ h' b he hd
  obtain ⟨M, ⟨h₁, h₂, h₃⟩, -⟩ := hO.2.2.2.2.2 l r hlr v hv
  obtain ⟨L, ⟨h₄, h₅, h₆⟩, -⟩ := hV l' r' h' (vacua b e) hO.2.2.2.2.1
  have hM : M.app ⊤ e = v b.det := by
    refine Eq.trans ?_ (h₃ b.det)
    exact congrArg (M.app ⊤) ((congrArg (· • e) b.det_self).trans (one_smul ℂ e)).symm
  rw [← hM]
  refine he.of_comp_eq (L := L) ?_ ?_
  · exact (hV l r hlr v hv).unique ⟨fun a x => (congrArg (M.app ⊤) (h₄ a x)).trans (h₁ _ _),
      fun x a => (congrArg (M.app ⊤) (h₅ x a)).trans (h₂ _ _), fun d =>
        (congrArg (M.app ⊤) (h₆ d)).trans (h₃ d)⟩ ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  · refine he.hom_ext ((congrArg (L.app ⊤) hM).trans ((h₆ _).trans ?_))
    exact (congrArg (· • e) b.det_self).trans (one_smul ℂ e)

end Bordism

end FurtherTheory

end
