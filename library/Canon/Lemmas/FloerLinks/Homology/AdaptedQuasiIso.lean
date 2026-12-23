/-
Quasi-isomorphisms of complexes bounded above with adapted terms stay quasi-isomorphisms.
-/
import Canon.Lemmas.ClassicalLanglands.AcyclicComplexes

/-!
# Complexes bounded above with terms adapted to a functor

Let `S` be a class of objects of an abelian category such that, in a short exact sequence with
middle and last term in `S`, the first is in `S` and the additive functor `F` keeps the sequence
short exact. Then `F` keeps acyclic complexes bounded above with terms in `S` acyclic, and
quasi-isomorphisms between such complexes quasi-isomorphisms.

## Main results

* `FloerLinks.acyclic_map_of_adapted`
* `FloerLinks.quasiIso_map_of_adapted`
-/

universe v v' u u'

open CategoryTheory Limits

namespace FloerLinks

variable {A : Type u} [Category.{v} A] [Abelian A] {B : Type u'} [Category.{v'} B] [Abelian B]
  {F : A ⥤ B} [F.Additive] {S : ObjectProperty A}
  (hzero : ∀ X, IsZero X → S X)
  (hS : ∀ T : ShortComplex A, T.ShortExact → S T.X₂ → S T.X₃ →
    S T.X₁ ∧ (T.map F).ShortExact)

include hzero hS

/-- The cycles of an acyclic complex bounded above with terms in the class are in the class. -/
theorem cycles_mem_of_adapted {K : CochainComplex A ℤ} (N : ℤ) (hN : ∀ i, N < i → IsZero (K.X i))
    (hK : K.Acyclic) (hX : ∀ i, S (K.X i)) (n : ℤ) : S (K.cycles n) := by
  rcases lt_or_ge N n with h | h
  · exact hzero _ (IsZero.of_mono (K.iCycles n) (hN n h))
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, n + k = N + 1 := ⟨(N + 1 - n).toNat, by omega⟩
    clear h
    induction k generalizing n with
    | zero => exact hzero _ (IsZero.of_mono (K.iCycles n) (hN n (by omega)))
    | succ k ih =>
      exact (hS _ (Functor.IsAcyclicClass.shortExact_cycles hK n) (hX n)
        (ih (n + 1) (by push_cast at hk ⊢; omega))).1

/-- The functor keeps acyclic complexes bounded above with terms in the class acyclic. -/
theorem acyclic_map_of_adapted {K : CochainComplex A ℤ} (N : ℤ)
    (hN : ∀ i, N < i → IsZero (K.X i)) (hK : K.Acyclic) (hX : ∀ i, S (K.X i)) :
    ((F.mapHomologicalComplex _).obj K).Acyclic := by
  have hcyc := fun n => (hS _ (Functor.IsAcyclicClass.shortExact_cycles hK n) (hX n)
    (cycles_mem_of_adapted hzero hS N hN hK hX (n + 1))).2
  intro m
  obtain ⟨n, rfl⟩ : ∃ n : ℤ, m = n + 1 := ⟨m - 1, by simp⟩
  rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 1 + 1) (by simp) (by simp)]
  let T := (ShortComplex.mk (K.iCycles (n + 1)) (K.toCycles (n + 1) (n + 1 + 1))
    (by simp [← cancel_mono (K.iCycles (n + 1 + 1))])).map F
  let T' := ShortComplex.mk (F.map (K.iCycles (n + 1))) (F.map (K.d (n + 1) (n + 1 + 1)))
    (by rw [← F.map_comp, K.iCycles_d, F.map_zero])
  have hT : T.Exact := (hcyc (n + 1)).exact
  let ψ : T ⟶ T' :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := F.map (K.iCycles (n + 1 + 1))
      comm₁₂ := (Category.id_comp _).trans (Category.comp_id _).symm
      comm₂₃ := (Category.id_comp _).trans
        ((congrArg F.map (K.toCycles_i (n + 1) (n + 1 + 1)).symm).trans (F.map_comp _ _)) }
  let φ : ((F.mapHomologicalComplex _).obj K).sc' n (n + 1) (n + 1 + 1) ⟶ T' :=
    { τ₁ := F.map (K.toCycles n (n + 1))
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := by
        dsimp [T']
        erw [Category.comp_id, ← F.map_comp, K.toCycles_i]
        rfl
      comm₂₃ := by
        dsimp [T']
        erw [Category.id_comp, Category.comp_id]
        rfl }
  have : Epi ψ.τ₁ := inferInstanceAs (Epi (𝟙 _))
  have : IsIso ψ.τ₂ := IsIso.id _
  have : Mono ψ.τ₃ := (hcyc (n + 1 + 1)).mono_f
  have hT' : T'.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono ψ).1 hT
  have : IsIso φ.τ₂ := IsIso.id _
  have : Mono φ.τ₃ := inferInstanceAs (Mono (𝟙 _))
  have : Epi φ.τ₁ := (hcyc n).epi_g
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 hT'

/-- The functor keeps quasi-isomorphisms between complexes bounded above with terms in the class,
closed under sums, quasi-isomorphisms. -/
theorem quasiIso_map_of_adapted (hiso : ∀ {X Y : A}, (X ≅ Y) → S X → S Y)
    (hsum : ∀ {X Y : A}, S X → S Y → S (X ⊞ Y)) {K L : CochainComplex A ℤ} (φ : K ⟶ L)
    [QuasiIso φ] (N : ℤ) (hK : ∀ i, N < i → IsZero (K.X i)) (hL : ∀ i, N < i → IsZero (L.X i))
    (hKX : ∀ i, S (K.X i)) (hLX : ∀ i, S (L.X i)) :
    QuasiIso ((F.mapHomologicalComplex _).map φ) := by
  have e := fun i : ℤ => HomologicalComplex.homotopyCofiber.XIsoBiprod φ i (i + 1) rfl
  have hcone := acyclic_map_of_adapted hzero hS (F := F) (K := CochainComplex.mappingCone φ) N
    (fun i hi => (IsZero.of_iso ((biprod_isZero_iff _ _).2 ⟨hK _ (by omega), hL i hi⟩) (e i) :))
    ((CochainComplex.quasiIso_iff_acyclic_mappingCone φ).1 inferInstance)
    fun i => hiso (e i).symm (hsum (hKX _) (hLX _))
  exact (CochainComplex.quasiIso_iff_acyclic_mappingCone _).2 fun i =>
    (hcone i).of_iso (CochainComplex.mappingCone.mapHomologicalComplexIso φ F)

end FloerLinks
