import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.CategoryTheory.Subfunctor.Image
import Mathlib.Order.Zorn
import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes

/-!
# Lifting maps of bisimplicial sets

A map of bisimplicial sets that lifts against the boundaries of the products of two simplices has a
section over every map of bisimplicial sets to its target.

## Main results

* `AdditionalLemmas.InfinityTwo.exists_lift_of_liftsBoundaries`
-/

universe u

open CategoryTheory Opposite Simplicial

namespace AdditionalLemmas.InfinityTwo

/-- The indices of bisimplicial sets. -/
abbrev BiIndex : Type := SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ

/-- Both maps of simplices are surjective. -/
def IsOnto {c d : BiIndex} (f : c ⟶ d) : Prop :=
  Function.Surjective f.1.unop.toOrderHom ∧ Function.Surjective f.2.unop.toOrderHom

/-- The sum of the two dimensions. -/
def biDegree (c : BiIndex) : ℕ := c.1.unop.len + c.2.unop.len

/-- A map that is not surjective factors through an index of smaller degree. -/
theorem exists_factor_of_not_isOnto {c d : BiIndex} {f : c ⟶ d} (hf : ¬ IsOnto f) :
    ∃ (e : BiIndex) (g : c ⟶ e) (h : e ⟶ d), g ≫ h = f ∧ biDegree e < biDegree c := by
  have key : ∀ {a b : SimplexCategoryᵒᵖ} (θ : a ⟶ b), ¬ Function.Surjective θ.unop.toOrderHom →
      ∃ (e : SimplexCategoryᵒᵖ) (g : a ⟶ e) (h : e ⟶ b), g ≫ h = θ ∧ e.unop.len < a.unop.len := by
    intro a b θ hθ
    obtain ⟨n, hn⟩ : ∃ n, a.unop.len = n + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => hθ fun i =>
      ⟨0, Fin.ext (by omega)⟩
    obtain ⟨a⟩ := a
    obtain rfl : a = ⦋n + 1⦌ := SimplexCategory.ext hn
    obtain ⟨i, θ', h⟩ := SimplexCategory.eq_comp_δ_of_not_surjective θ.unop hθ
    exact ⟨op ⦋n⦌, (SimplexCategory.δ i).op, θ'.op, Quiver.Hom.unop_inj h.symm, Nat.lt_succ_self n⟩
  rw [IsOnto, not_and_or] at hf
  obtain hf | hf := hf
  · obtain ⟨e, g, h, hgh, he⟩ := key f.1 hf
    exact ⟨(e, c.2), (g, 𝟙 _), (h, f.2), Prod.ext hgh (Category.id_comp _),
      Nat.add_lt_add_right he _⟩
  · obtain ⟨e, g, h, hgh, he⟩ := key f.2 hf
    exact ⟨(c.1, e), (𝟙 _, g), (f.1, h), Prod.ext (Category.id_comp _) hgh,
      Nat.add_lt_add_left he _⟩

/-- A surjective map of simplices has a section through every vertex. -/
theorem exists_section_through {a b : SimplexCategory} (θ : a ⟶ b)
    (hθ : Function.Surjective θ.toOrderHom) (j : Fin (a.len + 1)) :
    ∃ s : b ⟶ a, s ≫ θ = 𝟙 b ∧ s.toOrderHom (θ.toOrderHom j) = j := by
  classical
  choose r hr using hθ
  let s : Fin (b.len + 1) → Fin (a.len + 1) := Function.update r (θ.toOrderHom j) j
  have hs : ∀ i, θ.toOrderHom (s i) = i := fun i => by
    by_cases h : i = θ.toOrderHom j
    · subst h
      simp [s]
    · simp [s, h, hr]
  refine ⟨SimplexCategory.Hom.mk ⟨s, fun i i' h => ?_⟩, ?_, ?_⟩
  · by_contra hlt
    have := θ.toOrderHom.monotone (not_le.1 hlt).le
    rw [hs, hs] at this
    exact hlt (congrArg s (le_antisymm h this)).le
  · ext i
    exact congrArg Fin.val (hs i)
  · exact Function.update_self _ _ _

/-- Two maps are equal when the first one is surjective and every section of it is a section of the
second one. -/
theorem eq_of_isOnto {c d : BiIndex} {f f' : c ⟶ d} (hf : IsOnto f)
    (h : ∀ s : d ⟶ c, f ≫ s = 𝟙 c → f' ≫ s = 𝟙 c) : f' = f := by
  have key : ∀ (i : Fin (d.1.unop.len + 1)) (j : Fin (d.2.unop.len + 1)),
      f'.1.unop.toOrderHom i = f.1.unop.toOrderHom i ∧
        f'.2.unop.toOrderHom j = f.2.unop.toOrderHom j := fun i j => by
    obtain ⟨s, hs, hi⟩ := exists_section_through f.1.unop hf.1 i
    obtain ⟨t, ht, hj⟩ := exists_section_through f.2.unop hf.2 j
    have := h (s.op, t.op) (Prod.ext (Quiver.Hom.unop_inj hs) (Quiver.Hom.unop_inj ht))
    have h₁ : s ≫ f'.1.unop = 𝟙 _ := congrArg (fun k => k.1.unop) this
    have h₂ : t ≫ f'.2.unop = 𝟙 _ := congrArg (fun k => k.2.unop) this
    constructor
    · conv_lhs => rw [← hi]
      exact congrArg (fun k => k.toOrderHom (f.1.unop.toOrderHom i)) h₁
    · conv_lhs => rw [← hj]
      exact congrArg (fun k => k.toOrderHom (f.2.unop.toOrderHom j)) h₂
  refine Prod.ext (Quiver.Hom.unop_inj ?_) (Quiver.Hom.unop_inj ?_)
  · ext i
    exact congrArg Fin.val (key i 0).1
  · ext j
    exact congrArg Fin.val (key 0 j).2

/-- A surjective map from an index to itself is the identity. -/
theorem eq_id_of_isOnto {c : BiIndex} {f : c ⟶ c} (hf : IsOnto f) : f = 𝟙 c := by
  have h₁ := SimplexCategory.epi_iff_surjective.2 hf.1
  have h₂ := SimplexCategory.epi_iff_surjective.2 hf.2
  exact Prod.ext (Quiver.Hom.unop_inj (SimplexCategory.eq_id_of_epi f.1.unop))
    (Quiver.Hom.unop_inj (SimplexCategory.eq_id_of_epi f.2.unop))

/-- The map lifts against the boundaries of the products of two simplices. -/
def LiftsBoundaries {X Y : BiIndex ⥤ Type u} (p : X ⟶ Y) : Prop :=
  ∀ (c : BiIndex) (y : Y.obj c) (v : ∀ d (f : c ⟶ d), ¬ IsOnto f → X.obj d),
    (∀ d e (f : c ⟶ d) (g : d ⟶ e) hf hfg, X.map g (v d f hf) = v e (f ≫ g) hfg) →
    (∀ d f hf, p.app d (v d f hf) = Y.map f y) →
    ∃ x, p.app c x = y ∧ ∀ d f hf, X.map f x = v d f hf

/-- A composite with a map that is not surjective is not surjective. -/
theorem not_isOnto_comp {c d e : BiIndex} {f : c ⟶ d} (hf : ¬ IsOnto f) (g : d ⟶ e) :
    ¬ IsOnto (f ≫ g) := fun h =>
  hf ⟨Function.Surjective.of_comp (g := g.1.unop.toOrderHom) h.1,
    Function.Surjective.of_comp (g := g.2.unop.toOrderHom) h.2⟩

/-- **A map of bisimplicial sets that lifts against the boundaries lifts against every bisimplicial
set.** -/
theorem exists_lift_of_liftsBoundaries {S X Y : BiIndex ⥤ Type u} {p : X ⟶ Y}
    (hp : LiftsBoundaries p) (b : S ⟶ Y) : ∃ l : S ⟶ X, l ≫ p = b := by
  let 𝒮 : Set (Subfunctor (FunctorToTypes.prod S X)) := {Γ |
    (∀ d z, z ∈ Γ.obj d → p.app d z.2 = b.app d z.1) ∧
      ∀ d z w, z ∈ Γ.obj d → w ∈ Γ.obj d → z.1 = w.1 → z = w}
  obtain ⟨Γ, hΓ⟩ := zorn_le₀ 𝒮 fun C hC hc => by
    have mem : ∀ {d z}, z ∈ (sSup C).obj d ↔ ∃ Γ ∈ C, z ∈ Γ.obj d := fun {d z} => by
      simp [Subfunctor.sSup_obj]
    refine ⟨sSup C, ⟨fun d z hz => ?_, fun d z w hz hw h => ?_⟩, fun Γ hΓ => le_sSup hΓ⟩
    · obtain ⟨Γ, hΓ, hz⟩ := mem.1 hz
      exact (hC hΓ).1 d z hz
    · obtain ⟨Γ, hΓ, hz⟩ := mem.1 hz
      obtain ⟨Γ', hΓ', hw⟩ := mem.1 hw
      obtain h' | h' := hc.total hΓ hΓ'
      · exact (hC hΓ').2 d z w (h' d hz) hw h
      · exact (hC hΓ).2 d z w hz (h' d hw) h
  obtain ⟨⟨hΓp, hΓ'⟩, hmax⟩ := hΓ
  have total : ∀ n d, biDegree d = n → ∀ x : S.obj d, ∃ y, (x, y) ∈ Γ.obj d := by
    intro n
    induction n using Nat.strong_induction_on with | _ n ih =>
    rintro c rfl x
    by_contra hx
    have hb : ∀ d (f : c ⟶ d), ¬ IsOnto f → ∃ y, (S.map f x, y) ∈ Γ.obj d := fun d f hf => by
      obtain ⟨e, g, h, rfl, he⟩ := exists_factor_of_not_isOnto hf
      obtain ⟨y, hy⟩ := ih _ he e rfl (S.map g x)
      exact ⟨X.map h y, by rw [Functor.map_comp_apply]; exact Γ.map h hy⟩
    choose v hv using hb
    obtain ⟨y, hy, hyv⟩ := hp c (b.app c x) v
      (fun d e f g hf hfg => congrArg Prod.snd (hΓ' e _ _ (Γ.map g (hv d f hf)) (hv e _ hfg)
        (by exact (Functor.map_comp_apply S f g x).symm)))
      fun d f hf => (hΓp _ _ (hv d f hf)).trans (NatTrans.naturality_apply b f x)
    -- the new values at the images of `x`
    have hoff : ∀ d (f : c ⟶ d), ¬ IsOnto f → (S.map f x, X.map f y) ∈ Γ.obj d := fun d f hf => by
      rw [hyv d f hf]
      exact hv d f hf
    have hon : ∀ d (f : c ⟶ d), IsOnto f → ∀ z, (S.map f x, z) ∉ Γ.obj d := fun d f hf z hz => by
      obtain ⟨s, hs, -⟩ := exists_section_through f.1.unop hf.1 0
      obtain ⟨t, ht, -⟩ := exists_section_through f.2.unop hf.2 0
      let r : d ⟶ c := (s.op, t.op)
      have hr : f ≫ r = 𝟙 c := Prod.ext (Quiver.Hom.unop_inj hs) (Quiver.Hom.unop_inj ht)
      have hxr : S.map r (S.map f x) = x := by
        rw [← Functor.map_comp_apply, hr, Functor.map_id_apply]
      exact hx ⟨X.map r z, hxr ▸ Γ.map r hz⟩
    have hsame : ∀ d (f g : c ⟶ d), S.map f x = S.map g x → X.map f y = X.map g y :=
        fun d f g h => by
      by_cases hf : IsOnto f
      · have hg : IsOnto g := by
          by_contra hg
          exact hon d f hf _ (h ▸ hoff d g hg)
        refine congrArg (fun k => X.map k y) (eq_of_isOnto hf fun s hs => ?_).symm
        have hgs : S.map (g ≫ s) x = x := by
          rw [Functor.map_comp_apply, ← h, ← Functor.map_comp_apply, hs, Functor.map_id_apply]
        have : IsOnto (g ≫ s) := by
          by_contra hn
          exact hx ⟨_, hgs ▸ hoff c (g ≫ s) hn⟩
        exact eq_id_of_isOnto this
      · have hg : ¬ IsOnto g := fun hg => hon d g hg _ (h ▸ hoff d f hf)
        exact congrArg Prod.snd (hΓ' d _ _ (hoff d f hf) (hoff d g hg) h)
    let Γ₁ : Subfunctor (FunctorToTypes.prod S X) :=
      { obj := fun d => {z | ∃ f : c ⟶ d, z = (S.map f x, X.map f y)}
        map := by
          rintro d e g _ ⟨f, rfl⟩
          exact ⟨f ≫ g, Prod.ext (by exact (Functor.map_comp_apply S f g x).symm)
            (by exact (Functor.map_comp_apply X f g y).symm)⟩ }
    have hle := hmax (y := Γ ⊔ Γ₁) ⟨?_, ?_⟩ le_sup_left
    · exact hx ⟨y, hle c (Or.inr ⟨𝟙 c, Prod.ext (Functor.map_id_apply S c x).symm
        (Functor.map_id_apply X c y).symm⟩)⟩
    · rintro d z (hz | ⟨f, rfl⟩)
      · exact hΓp d z hz
      · exact (NatTrans.naturality_apply p f y).trans
          ((congrArg (Y.map f) hy).trans (NatTrans.naturality_apply b f x).symm)
    · have hΓ₁ : ∀ d z (f : c ⟶ d), z ∈ Γ.obj d → z.1 = S.map f x →
          z = (S.map f x, X.map f y) := fun d z f hz h => by
        by_cases hf : IsOnto f
        · exact absurd (h ▸ hz : (S.map f x, z.2) ∈ Γ.obj d) (hon d f hf z.2)
        · exact hΓ' d z _ hz (hoff d f hf) h
      rintro d z w (hz | ⟨f, rfl⟩) (hw | ⟨g, rfl⟩) h
      · exact hΓ' d z w hz hw h
      · exact hΓ₁ d z g hz h
      · exact (hΓ₁ d w f hw h.symm).symm
      · exact Prod.ext h (hsame d f g h)
  choose l hl using fun d => total _ d rfl
  refine ⟨{ app := fun d => ↾(l d), naturality := fun d e f => ?_ }, ?_⟩
  · ext x
    exact congrArg Prod.snd (hΓ' e _ _ (hl e (S.map f x)) (Γ.map f (hl d x)) rfl)
  · ext d x
    exact hΓp d _ (hl d x)

end AdditionalLemmas.InfinityTwo
