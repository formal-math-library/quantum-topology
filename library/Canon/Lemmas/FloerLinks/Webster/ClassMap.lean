import Canon.Lemmas.FloerLinks.Webster.ClassEuler
import Canon.Lemmas.FoamCategories.Webster.TangleDrawing

/-!
# The map on classes of the functor of a diagram

Classes are unchanged by isomorphisms, and the Reshetikhin–Turaev map of a stack is the composite
of the maps. So the functor of every diagram sends classes to their images under the map of the
diagram as soon as the functor of each single slice does.

## Main results

* `FloerLinks.Webster.isClass_of_iso`
* `FloerLinks.Webster.rtMap_append`
* `FloerLinks.Webster.isClass_rtMap_of_slices`
-/

universe u v

open CategoryTheory

open scoped LaurentPolynomial TensorProduct

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {w : List I} {hC : C.IsFiniteType} {hN : C.IsNormalized} {S : STData C hC hN w}
  {col : Colouring C hC hN S.q w}

/-- Isomorphic objects have the same classes. -/
theorem isClass_of_iso {n : ℕ} {r : Fin n → (I → ℕ) × Bool} {X Y : Cat C Q D (labels C w r)}
    {x : Completion col r} (h : IsClass Q D col X x) (e : X ≅ Y) : IsClass Q D col Y x := by
  obtain ⟨a, hfin, hco, hx⟩ := h
  exact ⟨a, hfin, fun ν s =>
    funext (eulerCoeff_congr s ((Pi.eval _ ν).mapIso e)) ▸ hco ν s, hx⟩

/-- The Reshetikhin–Turaev map of a stack is the composite of the maps. -/
theorem rtMap_append {n m p : ℕ} {r : Fin n → (I → ℕ) × Bool} {s : Fin m → (I → ℕ) × Bool}
    {t : Fin p → (I → ℕ) × Bool} (T : Diagram r s) (T' : Diagram s t) :
    rtMap col (T.append T') = (rtMap col T').comp (rtMap col T) := by
  have h : rtHom col (T.append T') = rtHom col T' ∘ₗ rtHom col T := by
    simp only [rtHom, Diagram.tangleClass_append]
    let L := S.datum.laurentRibbon S.qRoot_eq
    let : BraidedCategory
        (FreeLusztigRep (ReductiveDatum.simplyConnected C hC hN) ℤ[T;T⁻¹] S.q) :=
      L.braided
    exact congrArg (fun f => f.hom.1)
      ((TensorCat.RibbonStructure.mk L.twist L.isRibbon).tangleCalculus.map_comp
        (T.tangleClass col.obj) (T'.tangleClass col.obj))
  rw [rtMap, rtMap, rtMap, h, LinearMap.baseChange_comp]
  rfl

/-- The map of the diagram without slices is the identity. -/
theorem rtMap_nil {n : ℕ} (r : Fin n → (I → ℕ) × Bool) (x : Completion col r) :
    rtMap col (.nil r) x = x := by
  have h : rtHom col (.nil r) = LinearMap.id := by
    unfold rtHom
    exact congrArg (fun f : RibbonDiagramB.obj (rowObj col.obj r) ⟶
      RibbonDiagramB.obj (rowObj col.obj r) => f.hom.1) (CategoryTheory.Functor.map_id _ _)
  rw [rtMap, h, LinearMap.baseChange_id]
  rfl

variable [NeZero D]

variable (Q D col) in
/-- A functor sends classes to their images under the map of a diagram. -/
abbrev MapsClasses {n m : ℕ} {r : Fin n → (I → ℕ) × Bool} {s : Fin m → (I → ℕ) × Bool}
    (T : Diagram r s) (Φ : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w s)) : Prop :=
  ∀ X x, IsClass Q D col X x → IsClass Q D col (Φ.obj X) (rtMap col T x)

/-- **The functor of a diagram maps classes by the Reshetikhin–Turaev map**, if the functors of
single crossings, cups and caps do. -/
theorem isClass_rtMap_of_slices
    (hpos : ∀ {n : ℕ} (r : Fin n → (I → ℕ) × Bool) (i : Fin (n - 1))
      (Φ : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w (r ∘ ⇑(crossingPerm i)⁻¹))),
      IsPositiveCrossing C D Q (labels C w r) i Φ →
        MapsClasses Q D col (.positive r i (.nil _)) Φ)
    (hneg : ∀ {n : ℕ} (r : Fin n → (I → ℕ) × Bool) (i : Fin (n - 1))
      (Φ : Cat C Q D (labels C w (r ∘ ⇑(crossingPerm i)⁻¹)) ⥤ Cat C Q D (labels C w r)),
      IsNegativeCrossing C D Q (labels C w r) i Φ →
        MapsClasses Q D col (.negative r i (.nil _)) Φ)
    (hcup : ∀ {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (j : Fin (n + 1))
      (h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2))
      (Φ : Cat C Q D (labels C w (r ∘ gapSkip j)) ⥤ Cat C Q D (labels C w r)),
      IsCup C D Q w (labels C w r) j Φ → MapsClasses Q D col (.cup r j h (.nil _)) Φ)
    (hcap : ∀ {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (j : Fin (n + 1))
      (h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2))
      (Φ : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w (r ∘ gapSkip j))),
      IsCap C D Q w (labels C w r) j Φ → MapsClasses Q D col (.cap r j h (.nil _)) Φ)
    {n m : ℕ} {r : Fin n → (I → ℕ) × Bool} {s : Fin m → (I → ℕ) × Bool} {T : Diagram r s}
    {Φ : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w s)}
    (hΦ : IsDiagramFunctor C D Q w T Φ) : MapsClasses Q D col T Φ := by
  induction hΦ with
  | nil r Φ e =>
    intro X x hx
    rw [rtMap_nil]
    exact isClass_of_iso hx (e.app X).symm
  | positive i T Φ₁ Φ₂ Φ h₁ _ e ih =>
    intro X x hx
    have := congrFun (congrArg DFunLike.coe
      (rtMap_append (col := col) (.positive _ i (.nil _)) T)) x
    exact isClass_of_iso (this ▸ ih _ _ (hpos _ i Φ₁ h₁ X x hx)) (e.app X).symm
  | negative i T Φ₁ Φ₂ Φ h₁ _ e ih =>
    intro X x hx
    have := congrFun (congrArg DFunLike.coe
      (rtMap_append (col := col) (.negative _ i (.nil _)) T)) x
    exact isClass_of_iso (this ▸ ih _ _ (hneg _ i Φ₁ h₁ X x hx)) (e.app X).symm
  | cup j h T Φ₁ Φ₂ Φ h₁ _ e ih =>
    intro X x hx
    have := congrFun (congrArg DFunLike.coe
      (rtMap_append (col := col) (.cup _ j h (.nil _)) T)) x
    exact isClass_of_iso (this ▸ ih _ _ (hcup _ j h Φ₁ h₁ X x hx)) (e.app X).symm
  | cap j h T Φ₁ Φ₂ Φ h₁ _ e ih =>
    intro X x hx
    have := congrFun (congrArg DFunLike.coe
      (rtMap_append (col := col) (.cap _ j h (.nil _)) T)) x
    exact isClass_of_iso (this ▸ ih _ _ (hcap _ j h Φ₁ h₁ X x hx)) (e.app X).symm

end FloerLinks.Webster
