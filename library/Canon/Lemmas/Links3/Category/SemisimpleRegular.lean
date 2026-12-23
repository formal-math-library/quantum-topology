import Canon.CategoryTheory.Linear.Semisimple
import Mathlib.CategoryTheory.Limits.Shapes.NormalMono.Basic
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Regular morphisms of a semisimple category

A morphism `f` of a preadditive category is regular in the sense of von Neumann when
`f ≫ g ≫ f = f` for some morphism `g`. In a presemisimple category every morphism is regular. When
idempotents split, a regular morphism has a kernel and a cokernel, both of them split; a regular
monomorphism is a split kernel and a regular epimorphism a split cokernel.
-/

universe v u

namespace Published3

open CategoryTheory Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- In a presemisimple category a nonzero morphism to a simple object has a section. -/
theorem exists_section_of_ne_zero [IsPresemisimple C] {X T : C} [Simple T] (f : X ⟶ T)
    (hf : f ≠ 0) : ∃ s : T ⟶ X, s ≫ f = 𝟙 T := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject X
  obtain ⟨i, hi⟩ : ∃ i, b.ι i ≫ e.hom ≫ f ≠ 0 := by
    by_contra! h
    refine hf ?_
    rw [← e.inv_hom_id_assoc f, ← Category.id_comp (e.hom ≫ f), ← IsBilimit.total hb,
      Preadditive.sum_comp]
    simp [h]
  have := hS i
  have hmono : Mono (b.ι i ≫ e.hom ≫ f) := by
    refine Preadditive.mono_of_cancel_zero _ fun {Z} g hg => ?_
    obtain ⟨m, A, c, hA, ⟨hc⟩, ⟨d⟩⟩ := IsPresemisimple.isSemisimpleObject Z
    have h0 : ∀ j, c.ι j ≫ d.hom ≫ g = 0 := fun j => by
      have := hA j
      by_contra hne
      exact IsPresemisimple.comp_ne_zero hne hi (by simp [hg])
    rw [← d.inv_hom_id_assoc g, ← Category.id_comp (d.hom ≫ g), ← IsBilimit.total hc,
      Preadditive.sum_comp]
    simp [h0]
  have := isIso_of_mono_of_nonzero hi
  exact ⟨inv (b.ι i ≫ e.hom ≫ f) ≫ b.ι i ≫ e.hom, by simp⟩

/-- McCoy's lemma: if `f - f ≫ a ≫ f` is regular, then `f` is regular. -/
theorem exists_regular_of_sub {X Y : C} (f : X ⟶ Y) (a : Y ⟶ X)
    (h : ∃ g : Y ⟶ X, (f - f ≫ a ≫ f) ≫ g ≫ (f - f ≫ a ≫ f) = f - f ≫ a ≫ f) :
    ∃ g : Y ⟶ X, f ≫ g ≫ f = f := by
  obtain ⟨g, hg⟩ := h
  refine ⟨(𝟙 Y - a ≫ f) ≫ g ≫ (𝟙 X - f ≫ a) + a, ?_⟩
  have e : f ≫ ((𝟙 Y - a ≫ f) ≫ g ≫ (𝟙 X - f ≫ a) + a) ≫ f =
      (f - f ≫ a ≫ f) ≫ g ≫ (f - f ≫ a ≫ f) + f ≫ a ≫ f := by
    simp only [Preadditive.add_comp, Preadditive.comp_add, Preadditive.sub_comp,
      Preadditive.comp_sub, Category.assoc, Category.comp_id, Category.id_comp]
  rw [e, hg, sub_add_cancel]

/-- In a presemisimple category every morphism is regular in the sense of von Neumann. -/
theorem exists_regular [IsPresemisimple C] {X Y : C} (f : X ⟶ Y) : ∃ g : Y ⟶ X, f ≫ g ≫ f = f := by
  classical
  obtain ⟨n, T, b, hT, ⟨hb⟩, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject Y
  induction hk : (Finset.univ.filter fun j => f ≫ e.inv ≫ b.π j ≠ 0).card using
    Nat.strong_induction_on generalizing f with
  | _ k ih =>
    by_cases h0 : ∃ j, f ≫ e.inv ≫ b.π j ≠ 0
    · obtain ⟨j, hj⟩ := h0
      have := hT j
      obtain ⟨s, hs⟩ := exists_section_of_ne_zero _ hj
      refine exists_regular_of_sub f ((e.inv ≫ b.π j) ≫ s) (ih _ ?_ _ rfl)
      rw [← hk]
      refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨j, by simpa using hj, ?_⟩)
      · intro i hi
        rw [Finset.mem_filter] at hi ⊢
        refine ⟨hi.1, fun hz => hi.2 ?_⟩
        simp [Preadditive.sub_comp, hz]
      · simp only [Finset.mem_filter, not_and, not_not]
        intro _
        have := congrArg (fun t => (f ≫ e.inv ≫ b.π j) ≫ t) hs
        simp only [Category.assoc, Category.comp_id] at this
        simp [Preadditive.sub_comp, this]
    · push Not at h0
      have hf : f = 0 := by
        have : (f ≫ e.inv) ≫ 𝟙 b.pt = 0 := by
          rw [← IsBilimit.total hb, Preadditive.comp_sum]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [← Category.assoc, Category.assoc f, h0 j, zero_comp]
        rw [Category.comp_id] at this
        rw [← Category.comp_id f, ← e.inv_hom_id, ← Category.assoc, this, zero_comp]
      exact ⟨0, by simp [hf]⟩

/-- A regular morphism has a kernel when idempotents split. -/
theorem hasKernel_of_regular [IsIdempotentComplete C] {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X)
    (h : f ≫ g ≫ f = f) : HasKernel f := by
  obtain ⟨K, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split X (𝟙 X - f ≫ g) (by
    have : (f ≫ g) ≫ f ≫ g = f ≫ g := by
      simpa only [Category.assoc] using congrArg (· ≫ g) h
    simp [Preadditive.sub_comp, Preadditive.comp_sub, this])
  have hif : i ≫ f = 0 := by
    have : i ≫ (p ≫ i) ≫ f = 0 := by
      rw [hpi, Preadditive.sub_comp, Category.id_comp, Category.assoc, h, sub_self, comp_zero]
    rwa [Category.assoc, ← Category.assoc i p, hip, Category.id_comp] at this
  exact ⟨⟨KernelFork.ofι i hif, KernelFork.IsLimit.ofι _ _ (fun k _ => k ≫ p) (fun k hk => by
    rw [Category.assoc, hpi, Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hk,
      zero_comp, sub_zero]) (fun k _ m hm => by
    rw [← hm, Category.assoc, hip, Category.comp_id])⟩⟩

/-- A regular morphism has a cokernel when idempotents split. -/
theorem hasCokernel_of_regular [IsIdempotentComplete C] {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X)
    (h : f ≫ g ≫ f = f) : HasCokernel f := by
  obtain ⟨K, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split Y (𝟙 Y - g ≫ f) (by
    have : (g ≫ f) ≫ g ≫ f = g ≫ f := by
      simpa only [Category.assoc] using congrArg (g ≫ ·) h
    simp [Preadditive.sub_comp, Preadditive.comp_sub, this])
  have hfp : f ≫ p = 0 := by
    have : f ≫ (p ≫ i) ≫ p = 0 := by
      rw [hpi, ← Category.assoc, Preadditive.comp_sub, Category.comp_id, h, sub_self, zero_comp]
    rwa [Category.assoc, hip, Category.comp_id] at this
  exact ⟨⟨CokernelCofork.ofπ p hfp, CokernelCofork.IsColimit.ofπ _ _ (fun k _ => i ≫ k)
    (fun k hk => by
      rw [← Category.assoc, hpi, Preadditive.sub_comp, Category.id_comp, Category.assoc, hk,
        comp_zero, sub_zero]) (fun k _ m hm => by
      rw [← hm, ← Category.assoc, hip, Category.id_comp])⟩⟩

/-- A regular monomorphism is the kernel of a morphism. -/
theorem nonempty_normalMono_of_regular {X Y : C} (f : X ⟶ Y) [Mono f] (g : Y ⟶ X)
    (h : f ≫ g ≫ f = f) : Nonempty (NormalMono f) := by
  have hfg : f ≫ g = 𝟙 X := (cancel_mono f).1 (by rw [Category.assoc, h, Category.id_comp])
  exact ⟨{
    Z := Y
    g := 𝟙 Y - g ≫ f
    w := by rw [Preadditive.comp_sub, Category.comp_id, h, sub_self]
    isLimit := KernelFork.IsLimit.ofι _ _ (fun k _ => k ≫ g) (fun k hk => by
      rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at hk
      rw [Category.assoc, ← hk]) (fun k _ m hm => by
      rw [← hm, Category.assoc, hfg, Category.comp_id]) }⟩

/-- A regular epimorphism is the cokernel of a morphism. -/
theorem nonempty_normalEpi_of_regular {X Y : C} (f : X ⟶ Y) [Epi f] (g : Y ⟶ X)
    (h : f ≫ g ≫ f = f) : Nonempty (NormalEpi f) := by
  have hgf : g ≫ f = 𝟙 Y := (cancel_epi f).1 (by rw [h, Category.comp_id])
  exact ⟨{
    W := X
    g := 𝟙 X - f ≫ g
    w := by rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, h, sub_self]
    isColimit := CokernelCofork.IsColimit.ofπ _ _ (fun k _ => g ≫ k) (fun k hk => by
      rw [Preadditive.sub_comp, Category.id_comp, sub_eq_zero] at hk
      rw [← Category.assoc, ← hk]) (fun k _ m hm => by
      rw [← hm, ← Category.assoc, hgf, Category.id_comp]) }⟩

end Published3
