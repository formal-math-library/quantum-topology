/-
Localisations of one fibre of a map of simplicial sets.
-/
import Canon.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.LocalizationBridge
import Canon.Lemmas.InfinityCat.LocalizationEquivalence
import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.InfinityCat.NerveFibration
import Mathlib.CategoryTheory.Adhesive.Basic
import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# Localising one fibre

A localisation of the fibre of a map of simplicial sets over a vertex extends to a map out of the
total space over the same base. If the base is the nerve of a category, the edges of the fibre that
become invertible in the new total space are those that the localisation of the fibre inverts.

* `InfinityCat.exists_isLocalization_fibre`
* `InfinityCat.isInvertibleEdge_of_map_fibre`
-/

universe v u

open CategoryTheory Limits Opposite SSet Simplicial

namespace InfinityCat

/-- **A localisation of one fibre of a map of simplicial sets extends to the total space**: gluing
the localised fibre to the total space gives a map to the same base that is the localisation on
this fibre. -/
theorem exists_isLocalization_fibre {X S : SSet.{u}} (q : X ⟶ S) (a : S _⦋0⦌)
    (W : Set ((fibre q a : SSet.{u}) _⦋1⦌)) :
    ∃ (L : SSet.{u}) (p : L ⟶ S) (l : X ⟶ L) (l₀ : (fibre q a : SSet.{u}) ⟶ fibre p a),
      l ≫ p = q ∧ l₀ ≫ (fibre p a).ι = (fibre q a).ι ≫ l ∧ IsLocalization l₀ W := by
  obtain ⟨L₀, i, hL₀, hi⟩ := exists_isLocalizationAt (X := (fibre q a : SSet.{u})) (· ∈ W)
  have hw : (fibre q a).ι ≫ q = i ≫ SSet.const a := by
    ext d x
    obtain ⟨g, hg⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 x.2
    rw [Subsingleton.elim g (SimplexCategory.const _ _ 0)] at hg
    exact hg.symm
  have sq := IsPushout.of_hasPushout (fibre q a).ι i
  let l : X ⟶ pushout (fibre q a).ι i := pushout.inl _ _
  let r : L₀ ⟶ pushout (fibre q a).ι i := pushout.inr _ _
  let p : pushout (fibre q a).ι i ⟶ S := pushout.desc q (SSet.const a) hw
  have hl : l ≫ p = q := pushout.inl_desc _ _ _
  have hr : r ≫ p = SSet.const a := pushout.inr_desc _ _ _
  have : Mono r := Adhesive.mono_of_isPushout_of_mono_left sq
  let j : L₀ ⟶ (fibre p a : SSet.{u}) := Subcomplex.lift r (by
    rintro d _ ⟨z, rfl⟩
    have h : p.app d (r.app d z) = S.map (SimplexCategory.const _ _ 0).op a :=
      congrArg (fun f : L₀ ⟶ S => f.app d z) hr
    exact (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨_, h.symm⟩)
  have hj : IsIso j := by
    refine (NatTrans.isIso_iff_isIso_app _).2 fun d => (isIso_iff_bijective _).2
      ⟨fun x y h => injective_of_mono (r.app d) (congrArg Subtype.val h), fun y => ?_⟩
    rcases Types.eq_or_eq_of_isPushout (sq.map ((evaluation SimplexCategoryᵒᵖ (Type u)).obj d)) y.1
      with ⟨x, hx⟩ | ⟨z, hz⟩
    · have h : q.app d x = p.app d y.1 :=
        (congrArg (fun f : X ⟶ S => f.app d x) hl).symm.trans (congrArg (p.app d) hx)
      have hm : q.app d x ∈ (Subcomplex.ofSimplex a).obj d := h ▸ y.2
      exact ⟨i.app d ⟨x, hm⟩, Subtype.ext ((congrArg (fun f : (fibre q a : SSet.{u}) ⟶
        pushout (fibre q a).ι i => f.app d ⟨x, hm⟩) sq.w).symm.trans hx)⟩
    · exact ⟨z, Subtype.ext hz⟩
  have : Quasicategory (fibre p a : SSet.{u}) := quasicategory_of_iso (asIso j)
  exact ⟨_, p, l, i ≫ j, hl, sq.w.symm,
    isLocalization_of_isLocalizationAt_mem
      (isLocalizationAt_comp_of_isEquivalence hi (isEquivalence_of_isIso j))⟩

/-- A triangle of a nerve is constant if two of its sides with a common end are. -/
theorem mem_ofSimplex_of_sides {C : Type u} [Category.{v} C] {a : (nerve C) _⦋0⦌}
    {s : (nerve C) _⦋2⦌} (h1 : (nerve C).δ 1 s ∈ (Subcomplex.ofSimplex a).obj (op ⦋1⦌))
    (h : (nerve C).δ 0 s ∈ (Subcomplex.ofSimplex a).obj (op ⦋1⦌) ∨
      (nerve C).δ 2 s ∈ (Subcomplex.ofSimplex a).obj (op ⦋1⦌)) :
    s ∈ (Subcomplex.ofSimplex a).obj (op ⦋2⦌) := by
  obtain ⟨c, rfl⟩ := nerveEquiv.symm.surjective a
  have key : ∀ {x y : C} {f : x ⟶ y}, ComposableArrows.mk₁ f ∈
      (Subcomplex.ofSimplex (X := nerve C) (nerveEquiv.symm c)).obj (op ⦋1⦌) →
        ComposableArrows.mk₁ f = ComposableArrows.mk₁ (𝟙 c) := fun he => by
    obtain ⟨g, hg⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 he
    rw [Subsingleton.elim g (SimplexCategory.σ 0)] at hg
    exact hg.symm.trans (nerve.σ₀_mk₀_eq c)
  obtain ⟨x, y, z, f, g, rfl⟩ := ComposableArrows.mk₂_surjective s
  rw [nerve.δ₁_mk₂_eq] at h1
  rw [nerve.δ₀_mk₂_eq, nerve.δ₂_mk₂_eq] at h
  obtain ⟨hx, hz, hfg⟩ := (mk₁_eq_mk₁_iff _ _).1 (key h1)
  subst hx hz
  obtain ⟨rfl, rfl, rfl⟩ : ∃ h : y = z, f = eqToHom h.symm ∧ g = eqToHom h := by
    rcases h with h | h
    · obtain ⟨rfl, _, rfl⟩ := (mk₁_eq_mk₁_iff _ _).1 (key h)
      exact ⟨rfl, by simpa using hfg, by simp⟩
    · obtain ⟨_, rfl, rfl⟩ := (mk₁_eq_mk₁_iff _ _).1 (key h)
      exact ⟨rfl, by simp, by simpa using hfg⟩
  exact (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const _ _ 0,
    ComposableArrows.ext₂_of_arrow rfl rfl⟩

/-- An edge of a fibre over an object of a category is invertible if it is invertible in the total
space. -/
theorem isInvertibleEdge_of_map_fibre {C : Type u} [Category.{v} C] {L : SSet.{max u v}}
    {p : L ⟶ nerve C} {a : (nerve C) _⦋0⦌} {x y : (fibre p a : SSet.{max u v}) _⦋0⦌} {f : Edge x y}
    (hf : IsInvertibleEdge (f.map (fibre p a).ι)) : IsInvertibleEdge f := by
  have key : ∀ {s : L _⦋2⦌}, L.δ 1 s ∈ (fibre p a).obj (op ⦋1⦌) →
      (L.δ 0 s ∈ (fibre p a).obj (op ⦋1⦌) ∨ L.δ 2 s ∈ (fibre p a).obj (op ⦋1⦌)) →
        s ∈ (fibre p a).obj (op ⦋2⦌) := fun {s} h1 h => by
    have hn : ∀ i, p.app _ (L.δ i s) = (nerve C).δ i (p.app _ s) := fun i =>
      NatTrans.naturality_apply p (SimplexCategory.δ i).op s
    refine mem_ofSimplex_of_sides (hn 1 ▸ h1) (h.imp (fun h => ?_) fun h => ?_)
    · exact hn 0 ▸ h
    · exact hn 2 ▸ h
  obtain ⟨g, l, ⟨c⟩, ⟨d⟩⟩ := hf
  have hc := key (s := c.simplex) (c.d₁ ▸ (Edge.id x).edge.2) (.inr (c.d₂ ▸ f.edge.2))
  have hd := key (s := d.simplex) (d.d₁ ▸ (Edge.id y).edge.2) (.inl (d.d₀ ▸ f.edge.2))
  have hg : g.edge ∈ (fibre p a).obj (op ⦋1⦌) := c.d₀ ▸ (fibre p a).map (SimplexCategory.δ 0).op hc
  have hl : l.edge ∈ (fibre p a).obj (op ⦋1⦌) := d.d₂ ▸ (fibre p a).map (SimplexCategory.δ 2).op hd
  exact ⟨.mk ⟨g.edge, hg⟩ (Subtype.ext g.src_eq) (Subtype.ext g.tgt_eq),
    .mk ⟨l.edge, hl⟩ (Subtype.ext l.src_eq) (Subtype.ext l.tgt_eq),
    ⟨.mk ⟨c.simplex, hc⟩ (Subtype.ext c.d₂) (Subtype.ext c.d₀) (Subtype.ext c.d₁)⟩,
    ⟨.mk ⟨d.simplex, hd⟩ (Subtype.ext d.d₂) (Subtype.ext d.d₀) (Subtype.ext d.d₁)⟩⟩

end InfinityCat
