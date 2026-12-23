import Canon.Lemmas.HigherCat.CoherentYoneda
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Homotopy coherent natural transformations out of a glued diagram of sets

When a diagram of sets `P` is glued from two diagrams `T` and `Q` along a third one `S`, the
homotopy coherent natural transformations out of `P` are the pairs of such transformations out of
`T` and `Q` that agree on `S`.
-/

open CategoryTheory Simplicial MonoidalCategory Limits Opposite

universe u

namespace HigherCat

variable {D : Type} [SmallCategory D] {G : D ⥤ SSet.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- A family whose restriction along a levelwise surjection of sources is coherent is coherent. -/
theorem CoherentFamily.isCoherent_of_precomp {F F' : D ⥤ SSet.{u}} {K : SSet.{u}} (β : F' ⟶ F)
    (hβ : ∀ d q, Function.Surjective ((β.app d).app q)) {χ : CoherentFamily F G K}
    (h : (χ.precomp β).IsCoherent) : χ.IsCoherent := fun k m θ σ => by
  have : Epi (β.app σ.left ▷ (Δ[k] ⊗ K)) := by
    have : ∀ q, Epi ((β.app σ.left ▷ (Δ[k] ⊗ K)).app q) := fun q =>
      (epi_iff_surjective _).2 fun y => by
        obtain ⟨x, hx⟩ := hβ σ.left q y.1
        exact ⟨(x, y.2), Prod.ext hx rfl⟩
    exact NatTrans.epi_of_epi_app _
  refine (cancel_epi (β.app σ.left ▷ (Δ[k] ⊗ K))).1 ?_
  have h' := h k m θ σ
  simp only [CoherentFamily.precomp, Category.assoc] at h'
  erw [← whisker_exchange_assoc, ← h', ← MonoidalCategory.comp_whiskerRight_assoc,
    ← MonoidalCategory.comp_whiskerRight_assoc, ← β.naturality]
  rfl

/-- Let `β : T ⟶ P` and `π : S ⟶ Q` be pointwise surjections in a commutative square of diagrams
of sets such that two elements of `T` with the same image in `P` are equal or are the images of
elements of `S` with the same image in `Q`. Then transformations out of `P` are the pullback of
those out of `T` and `Q` over those out of `S`. -/
theorem coherentNat.isPullback_precomp_of_glued {S T Q P : D ⥤ Type u} (α : S ⟶ T) (π : S ⟶ Q)
    (β : T ⟶ P) (γ : Q ⟶ P) (w : α ≫ β = π ≫ γ)
    (hβ : ∀ d, Function.Surjective (β.app d)) (hπ : ∀ d, Function.Surjective (π.app d))
    (hfib : ∀ d (x y : T.obj d), β.app d x = β.app d y →
      x = y ∨ ∃ s t, α.app d s = x ∧ α.app d t = y ∧ π.app d s = π.app d t) :
    IsPullback (coherentNat.precomp (Functor.whiskerRight β discrete) G)
      (coherentNat.precomp (Functor.whiskerRight γ discrete) G)
      (coherentNat.precomp (Functor.whiskerRight α discrete) G)
      (coherentNat.precomp (Functor.whiskerRight π discrete) G) := by
  have hw : ∀ d (s : S.obj d), β.app d (α.app d s) = γ.app d (π.app d s) := fun d s =>
    congrArg (fun t : S ⟶ P => t.app d s) w
  refine IsPullback.of_forall_isPullback_app fun Δ => (Types.isPullback_iff _ _ _ _).2
    ⟨?_, ?_, ?_⟩
  · ext φ
    refine Subtype.ext (funext fun m => funext fun σ => ?_)
    ext q ⟨s, r⟩
    exact congrArg (fun p => (φ.1 m σ).app q (p, r)) (hw _ s)
  · rintro χ χ' ⟨h, -⟩
    refine Subtype.ext (funext fun m => funext fun σ => ?_)
    ext q ⟨p, r⟩
    obtain ⟨x, rfl⟩ := hβ _ p
    exact congrArg (fun φ => (φ.1 m σ).app q (x, r)) h
  · intro φ ψ h
    have h' : ∀ m (σ : ComposableArrows D m) q (s : S.obj σ.left) r,
        (φ.1 m σ).app q (α.app _ s, r) = (ψ.1 m σ).app q (π.app _ s, r) := fun m σ q s r => by
      have h₁ : φ.1.precomp (Functor.whiskerRight α discrete) =
          ψ.1.precomp (Functor.whiskerRight π discrete) := congrArg Subtype.val h
      exact congrArg (fun f => f.app q (s, r)) (congrFun (congrFun h₁ m) σ)
    let χ : CoherentFamily (P ⋙ discrete) G (SSet.stdSimplex.obj Δ.unop) := fun m σ =>
      discreteDesc fun p =>
        CartesianMonoidalCategory.lift (SSet.const (Y := discrete.obj (T.obj σ.left))
          (hβ _ p).choose) (𝟙 _) ≫ φ.1 m σ
    have key : ∀ m (σ : ComposableArrows D m) q (x : T.obj σ.left) r,
        (χ m σ).app q (β.app _ x, r) = (φ.1 m σ).app q (x, r) := fun m σ q x r => by
      obtain e | ⟨s, t, hs, ht, hst⟩ := hfib _ _ x (hβ _ (β.app _ x)).choose_spec
      · exact congrArg (fun y => (φ.1 m σ).app q (y, r)) e
      · refine (congrArg (fun y => (φ.1 m σ).app q (y, r)) hs.symm).trans ?_
        rw [← ht, h', h', hst]
    have hχβ : χ.precomp (Functor.whiskerRight β discrete) = φ.1 := funext fun m => funext fun σ => by
      ext q ⟨x, r⟩
      exact key m σ q x r
    have hχ : χ.IsCoherent := CoherentFamily.isCoherent_of_precomp (Functor.whiskerRight β discrete)
      (fun d q => hβ d) (hχβ.symm ▸ φ.2)
    refine ⟨⟨χ, hχ⟩, Subtype.ext hχβ, Subtype.ext (funext fun m => funext fun σ => ?_)⟩
    · ext q ⟨y, r⟩
      obtain ⟨s, rfl⟩ := hπ _ y
      refine (congrArg (fun p => (χ m σ).app q (p, r)) (hw _ s).symm).trans ?_
      exact (key m σ q _ r).trans (h' m σ q s r)

end HigherCat
