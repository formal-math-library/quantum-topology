import Canon.Lemmas.FurtherTheory.StolzTeichner.IsoOnto

/-!
# Supermanifolds as unions of two open subsets

## Main definitions

* `FurtherTheory.CSManifold.IsUnion a b i j`: the supermanifold `M` is covered by the images of the
  open embeddings `a : A → M` and `b : B → M`, which intersect in `W`.

## Main results

* `FurtherTheory.CSManifold.IsUnion.existsUnique_hom`: then `M` is a pushout.
-/

open TopologicalSpace Set Topology

noncomputable section

universe u

namespace FurtherTheory.CSManifold

variable {A B W M N : CSManifold.{u}}

theorem Hom.IsIsoOnto.comp {a : Hom A M} {i : Hom W A} {U : Opens M.space} {V : Opens A.space}
    (ha : a.IsIsoOnto U) (hi : i.IsIsoOnto V) :
    (a.comp i).IsIsoOnto ⟨a '' V, ha.isOpenEmbedding.1.isOpenMap _ V.2⟩ := by
  refine ⟨fun w => ⟨i w, hi.1 w, rfl⟩, fun T f hf => ?_⟩
  obtain ⟨h, rfl, hu⟩ := ha.2 T f fun t => by
    obtain ⟨x, -, e⟩ := hf t
    exact e ▸ ha.1 x
  obtain ⟨k, rfl, hk⟩ := hi.2 T h fun t => by
    obtain ⟨x, hx, e⟩ := hf t
    exact ha.isOpenEmbedding.1.injective e ▸ hx
  exact ⟨k, rfl, fun l hl => hk l (hu _ hl)⟩

theorem hasValue_onGlobal_iff (f : Hom M N) {s : N.functions ⊤} {x : M.space} {c : ℂ} :
    M.HasValue (f.onGlobal s) x c ↔ N.HasValue s (f x) c := by
  have h : ∀ c, N.HasValue s (f x) c → M.HasValue (f.onGlobal s) x c := fun c h =>
    (hasValue_restrict_iff (U' := ⊤) _ trivial).2 (h.pullback f)
  refine ⟨fun hc => ?_, h c⟩
  obtain ⟨d, hd⟩ := exists_hasValue (U := ⊤) (x := f x) trivial s
  exact hc.unique (U := ⊤) trivial (h d hd) ▸ hd

/-- Let the images of `a` and `b` cover `M`.  Morphisms on the two parts come from one morphism if
this holds for the functions that they pull back. -/
theorem existsUnique_hom_of_function {a : Hom A M} {b : Hom B M} {f : Hom A N} {g : Hom B N}
    (hab : range a ∪ range b = univ) (h : ∀ x : N.functions ⊤, ∃! s : M.functions ⊤,
      a.onGlobal s = f.onGlobal x ∧ b.onGlobal s = g.onGlobal x) :
    ∃! s : Hom M N, s.comp a = f ∧ s.comp b = g := by
  choose F hF hu using h
  let F' : ComplexSuperalgebra.Hom (N.functions ⊤) (M.functions ⊤) :=
    { toFun := F
      map_one' := (hu 1 1 ⟨by rw [map_one, map_one], by rw [map_one, map_one]⟩).symm
      map_mul' := fun x y => (hu _ _ ⟨by rw [map_mul, map_mul, (hF x).1, (hF y).1],
        by rw [map_mul, map_mul, (hF x).2, (hF y).2]⟩).symm
      map_zero' := (hu 0 0 ⟨by rw [map_zero, map_zero], by rw [map_zero, map_zero]⟩).symm
      map_add' := fun x y => (hu _ _ ⟨by rw [map_add, map_add, (hF x).1, (hF y).1],
        by rw [map_add, map_add, (hF x).2, (hF y).2]⟩).symm
      commutes' := fun r => (hu _ _ ⟨by rw [AlgHom.commutes, AlgHom.commutes],
        by rw [AlgHom.commutes, AlgHom.commutes]⟩).symm
      map_parity := fun x => (hu _ _
        ⟨(a.onGlobal.map_parity _).trans ((congrArg (A.functions ⊤).parity (hF x).1).trans
          (f.onGlobal.map_parity x).symm),
        (b.onGlobal.map_parity _).trans ((congrArg (B.functions ⊤).parity (hF x).2).trans
          (g.onGlobal.map_parity x).symm)⟩).symm }
  choose φ hφ using fun m =>
      show ∃ n, ∀ x c, N.HasValue x n c → M.HasValue (F x) m c by
    rcases hab.ge (mem_univ m) with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨f t, fun x c hc => by
        rwa [← hasValue_onGlobal_iff, (hF x).1, hasValue_onGlobal_iff]⟩
    · exact ⟨g t, fun x c hc => by
        rwa [← hasValue_onGlobal_iff, (hF x).2, hasValue_onGlobal_iff]⟩
  obtain ⟨s, -, hs⟩ := exists_onGlobal_eq F' φ fun x m c hc => hφ m x c hc
  refine ⟨s, ⟨Hom.ext_onGlobal fun x => ?_, Hom.ext_onGlobal fun x => ?_⟩, fun t ht =>
    Hom.ext_onGlobal fun x => ((hu x _ ⟨?_, ?_⟩).trans (hs x).symm)⟩
  · rw [Hom.onGlobal_comp, hs]
    exact (hF x).1
  · rw [Hom.onGlobal_comp, hs]
    exact (hF x).2
  · rw [← Hom.onGlobal_comp, ht.1]
  · rw [← Hom.onGlobal_comp, ht.2]

/-- The supermanifold `M` is covered by the images of the open embeddings `a` and `b`, which
intersect in `W`. -/
structure IsUnion (a : Hom A M) (b : Hom B M) (i : Hom W A) (j : Hom W B) : Prop where
  comm : a.comp i = b.comp j
  exists_left : ∃ U, a.IsIsoOnto U
  exists_right : ∃ U, b.IsIsoOnto U
  exists_inter : ∃ U, i.IsIsoOnto U
  cover : range a ∪ range b = univ
  inter : range a ∩ range b ⊆ range (a.comp i)

namespace IsUnion

variable {a : Hom A M} {b : Hom B M} {i : Hom W A} {j : Hom W B} (h : IsUnion a b i j)

include h

theorem apply_eq_iff {x : A.space} {y : B.space} : a x = b y ↔ ∃ w, i w = x ∧ j w = y := by
  obtain ⟨U₁, h₁⟩ := h.exists_left
  obtain ⟨U₂, h₂⟩ := h.exists_right
  have hc : ∀ w, a (i w) = b (j w) := fun w => congrArg (fun k : Hom W M => k w) h.comm
  refine ⟨fun e => ?_, ?_⟩
  · obtain ⟨w, hw⟩ := h.inter ⟨⟨x, rfl⟩, ⟨y, e.symm⟩⟩
    exact ⟨w, h₁.isOpenEmbedding.1.injective hw,
      h₂.isOpenEmbedding.1.injective ((hc w).symm.trans (hw.trans e))⟩
  · rintro ⟨w, rfl, rfl⟩
    exact hc w

/-- Functions on the two parts that agree on the intersection come from exactly one function. -/
theorem existsUnique_function {f : A.functions ⊤} {g : B.functions ⊤}
    (hfg : i.onGlobal f = j.onGlobal g) :
    ∃! s : M.functions ⊤, a.onGlobal s = f ∧ b.onGlobal s = g := by
  obtain ⟨U₁, h₁⟩ := h.exists_left
  obtain ⟨U₂, h₂⟩ := h.exists_right
  obtain ⟨V, hV⟩ := h.exists_inter
  have r₁ := h₁.isOpenEmbedding.2
  have r₂ := h₂.isOpenEmbedding.2
  have hU : U₁ ⊔ U₂ = ⊤ := Opens.ext (by rw [Opens.coe_sup, ← r₁, ← r₂, h.cover, Opens.coe_top])
  have hc : ∀ w, (a.comp i) w ∈ U₁ ⊓ U₂ := fun w =>
    ⟨h₁.1 _, (congrArg (fun k : Hom W M => k w) h.comm).symm ▸ h₂.1 _⟩
  have hk : (a.comp i).IsIsoOnto (U₁ ⊓ U₂) := by
    have e := (h₁.comp hV).isOpenEmbedding.2
    refine (?_ : (⟨a '' V, h₁.isOpenEmbedding.1.isOpenMap _ V.2⟩ : Opens M.space) = U₁ ⊓ U₂) ▸
      h₁.comp hV
    refine Opens.ext (e.symm.trans (subset_antisymm ?_ ?_))
    · rintro _ ⟨w, rfl⟩
      exact hc w
    · rw [Opens.coe_inf, ← r₁, ← r₂]
      exact h.inter
  obtain ⟨f', rfl⟩ := h₁.bijective_onOpen.2 f
  obtain ⟨g', rfl⟩ := h₂.bijective_onOpen.2 g
  have hr : ∀ {U : Opens M.space} (hU : ∀ w, (a.comp i) w ∈ U) (h' : U₁ ⊓ U₂ ≤ U) s,
      (a.comp i).onOpen _ hc (M.restrict h' s) = (a.comp i).onOpen U hU s :=
    fun hU h' s => (a.comp i).restrict_pullback _ _ _
  have hcongr : ∀ (k : Hom W M) (hk : ∀ w, k w ∈ U₂) (e : a.comp i = k), ∀ s,
      (a.comp i).onOpen U₂ (fun w => (hc w).2) s = k.onOpen U₂ hk s := by
    rintro _ hk rfl s
    rfl
  obtain ⟨s, hs₁, hs₂⟩ := M.exists_glue_two hU (a := f') (b := g') (hk.bijective_onOpen.1 (by
    rw [hr (fun w => (hc w).1), hr fun w => (hc w).2, hcongr _ (fun w => h₂.1 _) h.comm]
    exact (a.onOpen_comp U₁ h₁.1 i f').trans (hfg.trans (b.onOpen_comp U₂ h₂.1 j g').symm)))
  refine ⟨s, ⟨?_, ?_⟩, fun t ht => eq_of_locally_eq fun x _ => ?_⟩
  · rw [← a.onOpen_restrict h₁.1, hs₁]
  · rw [← b.onOpen_restrict h₂.1, hs₂]
  · rcases hU.ge (trivial : x ∈ (⊤ : Opens M.space)) with hx | hx
    · exact ⟨U₁, le_top, hx, h₁.bijective_onOpen.1 (by rw [a.onOpen_restrict, ht.1, hs₁])⟩
    · exact ⟨U₂, le_top, hx, h₂.bijective_onOpen.1 (by rw [b.onOpen_restrict, ht.2, hs₂])⟩

/-- Morphisms on the two parts that agree on the intersection come from exactly one morphism. -/
theorem existsUnique_hom {f : Hom A N} {g : Hom B N} (hfg : f.comp i = g.comp j) :
    ∃! s : Hom M N, s.comp a = f ∧ s.comp b = g :=
  existsUnique_hom_of_function h.cover fun x => h.existsUnique_function
    ((Hom.onGlobal_comp _ _ x).symm.trans ((congrArg (fun k => k.onGlobal x) hfg).trans
      (Hom.onGlobal_comp _ _ x)))

end IsUnion

end FurtherTheory.CSManifold

end
