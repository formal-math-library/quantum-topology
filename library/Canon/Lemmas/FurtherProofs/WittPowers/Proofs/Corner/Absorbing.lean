import Canon.Bridge.Proofs.Export.Category.IndFiniteSemisimple

/-!
# Objects absorbing a direct summand of the unit

`FurtherProofs.WittPowers.exists_hom_ne_zero_of_absorbing`: let a monoidal category act on a
finite semisimple category so that its morphisms are the natural transformations of the actions.
A non-zero object that absorbs a simple direct summand of the unit on both sides has a non-zero
morphism to it.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalRightAction

namespace FurtherProofs.WittPowers

open Canon

universe w

variable {k : Type w} [Field k] [IsAlgClosed k]

/-- Let `Q` act on the right on a finite semisimple category `N` so that morphisms of `Q` are the
natural transformations of the actions. A non-zero object `t` absorbing a simple direct summand `e`
of the unit on both sides has a non-zero morphism to `e`. -/
theorem exists_hom_ne_zero_of_absorbing {Q : Type (w + 1)} [Category.{w} Q] [Abelian Q]
    [Linear k Q] [MonoidalCategory Q] {N : Type (w + 1)} [Category.{w} N] [Abelian N] [Linear k N]
    [IsIndFiniteSemisimple k N] [MonoidalRightAction Q N]
    (hN : ∀ q : Q, IsCocontinuousLinear k (MonoidalRightAction.actionRight N q))
    (hQ : ∀ n : N, IsCocontinuousLinear k (MonoidalRightAction.actionLeft Q n))
    (hex : ∀ (q q' : Q)
      (θ : MonoidalRightAction.actionRight N q ⟶ MonoidalRightAction.actionRight N q'),
        ∃ g : q ⟶ q', ∀ n, θ.app n = n ⊴ᵣ g)
    (hinj : ∀ (q q' : Q) (g : q ⟶ q'), (∀ n : N, n ⊴ᵣ g = 0) → g = 0)
    {e t : Q} (r : Retract e (𝟙_ Q)) (he : Simple e) (ht : ¬ IsZero t)
    (h₁ : Nonempty (t ≅ e ⊗ t)) (h₂ : Nonempty (t ≅ t ⊗ e)) : ∃ g : t ⟶ e, g ≠ 0 := by
  obtain ⟨ι, -, s, hs⟩ := exists_isSplitSimpleFamily (k := k) (M := N)
  classical
  have hadd (n : N) {q q' : Q} : n ⊴ᵣ (0 : q ⟶ q') = 0 :=
    have := (hQ n).additive
    (MonoidalRightAction.actionLeft Q n).map_zero q q'
  have hadd' (q : Q) {n : N} (h : IsZero n) : IsZero (n ⊙ᵣ q) :=
    have := (hN q).additive
    (MonoidalRightAction.actionRight N q).map_isZero h
  -- an object acting as zero on the simple objects is zero
  have hzero {q : Q} (h : ∀ i, IsZero (s i ⊙ᵣ q)) : IsZero q := by
    rw [IsZero.iff_id_eq_zero]
    refine hinj q q (𝟙 q) fun n ↦ ?_
    have h₀ := congrArg (fun η ↦ η.app n) (hs.natTrans_ext (hN q)
      (η := 𝟙 (MonoidalRightAction.actionRight N q)) (η' := 0) fun i ↦ (h i).eq_of_src _ _)
    rw [actionHomRight_id]
    exact h₀
  -- a morphism between the actions at one simple object comes from one of `Q`
  have hlift {q q' : Q} (i : ι) (f : s i ⊙ᵣ q ⟶ s i ⊙ᵣ q') :
      ∃ g : q ⟶ q', s i ⊴ᵣ g = f ∧ ∀ j, j ≠ i → s j ⊴ᵣ g = 0 := by
    let φ : ∀ j, (MonoidalRightAction.actionRight N q).obj (s j) ⟶
        (MonoidalRightAction.actionRight N q').obj (s j) := Pi.single i f
    obtain ⟨θ, hθ, -⟩ := hs.existsUnique_natTrans (hN q) (hN q') φ
    obtain ⟨g, hg⟩ := hex q q' θ
    exact ⟨g, (hg _).symm.trans ((hθ i).trans (Pi.single_eq_same i _)), fun j hj ↦
      (hg _).symm.trans ((hθ j).trans (Pi.single_eq_of_ne hj _))⟩
  -- the object `e` acts as zero on all simple objects but one
  have hone {i j : ι} (hi : ¬ IsZero (s i ⊙ᵣ e)) (hj : ¬ IsZero (s j ⊙ᵣ e)) : j = i := by
    by_contra hij
    obtain ⟨g, hg, hg'⟩ := hlift i (𝟙 (s i ⊙ᵣ e))
    have hg0 : g ≠ 0 := by
      rintro rfl
      rw [hadd] at hg
      exact hi ((IsZero.iff_id_eq_zero _).2 hg.symm)
    have := isIso_of_hom_simple hg0
    refine hj ((IsZero.iff_id_eq_zero _).2 ?_)
    have h := hg' j hij
    rw [← actionHomRight_id, ← IsIso.hom_inv_id g, actionHomRight_comp, h, zero_comp]
  obtain ⟨i, hi⟩ : ∃ i, ¬ IsZero (s i ⊙ᵣ t) := by
    by_contra! h
    exact ht (hzero h)
  have hie : ¬ IsZero (s i ⊙ᵣ e) := fun h ↦ hi <|
    (hadd' t h).of_iso ((MonoidalRightAction.actionLeft Q (s i)).mapIso h₁.some ≪≫ αᵣ (s i) e t)
  -- the value of `t` contains the simple object
  have hit : ¬ IsZero ((s i ⊙ᵣ t) ⊙ᵣ e) := fun h ↦ hi <|
    h.of_iso ((MonoidalRightAction.actionLeft Q (s i)).mapIso h₂.some ≪≫ αᵣ (s i) t e)
  obtain ⟨j, g, hg⟩ : ∃ (j : ι) (g : s j ⟶ s i ⊙ᵣ t), g ⊵ᵣ e ≠ 0 := by
    by_contra! h
    refine hit ((IsZero.iff_id_eq_zero _).2 (hs.hom_ext (hN e) fun j g ↦ ?_))
    have h' : (MonoidalRightAction.actionRight N e).map g = 0 := h j g
    rw [h']
    exact zero_comp.trans zero_comp.symm
  obtain rfl : j = i := hone hie fun h ↦ hg (h.eq_of_src _ _)
  have hg0 : g ≠ 0 := by
    rintro rfl
    have := (hN e).additive
    exact hg ((MonoidalRightAction.actionRight N e).map_zero _ _)
  have := hs.simple j
  have := mono_of_nonzero_from_simple hg0
  obtain ⟨ρ, hρ⟩ := IsIndFiniteSemisimple.exists_retraction_of_mono k g
  obtain ⟨γ, hγ, -⟩ := hlift j (ρ ≫ (ρᵣ (s j)).inv ≫ s j ⊴ᵣ r.r)
  refine ⟨γ, ?_⟩
  rintro rfl
  rw [hadd] at hγ
  refine hie ((IsZero.iff_id_eq_zero _).2 ?_)
  have h₀ : s j ⊴ᵣ r.i ≫ (ρᵣ (s j)).hom ≫ g ≫ ρ ≫ (ρᵣ (s j)).inv ≫ s j ⊴ᵣ r.r =
      𝟙 (s j ⊙ᵣ e) := by
    rw [reassoc_of% hρ, Iso.hom_inv_id_assoc, ← actionHomRight_comp, r.retract, actionHomRight_id]
  rw [← h₀, ← hγ]
  simp

end FurtherProofs.WittPowers
