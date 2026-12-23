/-
A normal surface is the sum of its connected components.
-/
import Canon.Lemmas.ThreeDIndex.ComponentClass
import Canon.Lemmas.ThreeDIndex.OneEfficient
import Canon.Published3.NormalSurface.Component

/-!
# The components of a normal surface

## Main results

* `Published3.NormalSurface.mk_eq_mk_iff`: two discs lie in one component when a chain joins them.
* `Published3.NormalSurface.exists_sum_components`: a normal surface is the sum of connected
  normal surfaces, one for each component.
* `Published3.NormalSurface.card_component_of_quad_eq_zero`: the number of components of a surface
  made of triangles.
-/

open Finset TuraevViro TuraevViro.GluedTetrahedra

namespace Published3.NormalSurface

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (S : T.NormalSurface)

/-- The discs at a corner of a face are discs of the surface. -/
theorem hasDisc_of_mem_arcDiscs {t : T.Tet} {b c : Fin 4}
    {x : GluedTetrahedra.NormalSurface.Disc T} (h : x ∈ S.arcDiscs t b c) : S.HasDisc x := by
  simp only [GluedTetrahedra.NormalSurface.arcDiscs, List.mem_append, List.mem_map] at h
  obtain ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ := h
  · exact List.mem_range.1 hi
  · split_ifs at hi
    · exact List.mem_range.1 hi
    · exact List.mem_range.1 (List.mem_reverse.1 hi)

variable {S}

/-- Discs that meet along an arc are discs of the surface. -/
theorem hasDisc_of_discLink {x y : GluedTetrahedra.NormalSurface.Disc T} (h : S.DiscLink x y) :
    S.HasDisc x ∧ S.HasDisc y := by
  obtain ⟨f, c, -, h⟩ := h
  obtain ⟨hx, hy⟩ := List.of_mem_zip h
  exact ⟨hasDisc_of_mem_arcDiscs S hx, hasDisc_of_mem_arcDiscs S hy⟩

/-- Two discs lie in the same component exactly when a chain of discs joins them. -/
theorem mk_eq_mk_iff {x y : {x : GluedTetrahedra.NormalSurface.Disc T // S.HasDisc x}} :
    (Quot.mk _ x : Component S) = Quot.mk _ y ↔ Relation.EqvGen S.DiscLink x.1 y.1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' := Quot.eqvGen_exact h
    clear h
    induction h' with
    | rel _ _ h => exact .rel _ _ h
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
  · have key : ∀ a b, Relation.EqvGen S.DiscLink a b → ∀ ha : S.HasDisc a, ∃ hb : S.HasDisc b,
        (Quot.mk _ ⟨a, ha⟩ : Component S) = Quot.mk _ ⟨b, hb⟩ := fun a b h => by
      have both : (∀ ha : S.HasDisc a, ∃ hb : S.HasDisc b,
          (Quot.mk _ ⟨a, ha⟩ : Component S) = Quot.mk _ ⟨b, hb⟩) ∧
          ∀ hb : S.HasDisc b, ∃ ha : S.HasDisc a,
            (Quot.mk _ ⟨b, hb⟩ : Component S) = Quot.mk _ ⟨a, ha⟩ := by
        induction h with
        | rel a b h =>
          obtain ⟨ha, hb⟩ := hasDisc_of_discLink h
          have e : (Quot.mk _ ⟨a, ha⟩ : Component S) = Quot.mk _ ⟨b, hb⟩ := Quot.sound h
          exact ⟨fun _ => ⟨hb, e⟩, fun _ => ⟨ha, e.symm⟩⟩
        | refl a => exact ⟨fun h => ⟨h, rfl⟩, fun h => ⟨h, rfl⟩⟩
        | symm _ _ _ ih => exact ih.symm
        | trans a b c _ _ ih ih' =>
          refine ⟨fun ha => ?_, fun hc => ?_⟩
          · obtain ⟨hb, e⟩ := ih.1 ha
            obtain ⟨hc, e'⟩ := ih'.1 hb
            exact ⟨hc, e.trans e'⟩
          · obtain ⟨hb, e⟩ := ih'.2 hc
            obtain ⟨ha, e'⟩ := ih.2 hb
            exact ⟨ha, e.trans e'⟩
      exact both.1
    exact (key _ _ h x.2).2

variable (S)

/-- The class of the discs of a component. -/
def classOf : Component S → DiscClass S.tri S.quad :=
  Quot.lift (fun x => discClass S.tri S.quad x.1) fun _ _ h =>
    Quot.sound ((S.discLink_iff _ _).1 h)

theorem classOf_injective : Function.Injective (classOf S) := by
  rintro ⟨x⟩ ⟨y⟩ h
  refine mk_eq_mk_iff.2 ((Quot.eqvGen_exact h).mono fun a b hab => ?_)
  exact (S.discLink_iff a b).2 hab

theorem mem_components_iff (κ : DiscClass S.tri S.quad) :
    κ ∈ components S.tri S.quad ↔ ∃ c, classOf S c = κ := by
  simp only [components, mem_biUnion, mem_univ, true_and, mem_union, mem_image, mem_range]
  constructor
  · rintro ⟨t, ⟨a, p, hp, rfl⟩ | ⟨j, p, hp, rfl⟩⟩
    · exact ⟨Quot.mk _ ⟨(t, .inl a, p), hp⟩, rfl⟩
    · exact ⟨Quot.mk _ ⟨(t, .inr j, p), hp⟩, rfl⟩
  · rintro ⟨⟨⟨t, a | j, p⟩, hp⟩, rfl⟩
    · exact ⟨t, .inl ⟨a, p, hp, rfl⟩⟩
    · exact ⟨t, .inr ⟨j, p, hp, rfl⟩⟩

instance : Finite (Component S) :=
  Finite.of_injective (fun c => (⟨classOf S c, (mem_components_iff S _).2 ⟨c, rfl⟩⟩ :
    {κ // κ ∈ components S.tri S.quad})) fun _ _ h => classOf_injective S (congrArg Subtype.val h)

/-- A sum over the components. -/
theorem sum_classOf [Fintype (Component S)] (f : DiscClass S.tri S.quad → ℕ) :
    ∑ c, f (classOf S c) = ∑ κ ∈ components S.tri S.quad, f κ :=
  sum_bij (fun c _ => classOf S c) (fun c _ => (mem_components_iff S _).2 ⟨c, rfl⟩)
    (fun _ _ _ _ h => classOf_injective S h)
    (fun κ hκ => by
      obtain ⟨c, hc⟩ := (mem_components_iff S κ).1 hκ
      exact ⟨c, mem_univ _, hc⟩) fun _ _ => rfl

/-- The normal surface formed by the discs of one component. -/
noncomputable def piece (c : Component S) : T.NormalSurface :=
  GluedTetrahedra.NormalSurface.ofMatched (componentTri S.tri S.quad (classOf S c))
    (componentQuad S.tri S.quad (classOf S c)) (isMatched_component _ _ S.isMatched _) fun t => by
      obtain ⟨Q, hQ⟩ := S.exists_quadType t
      exact ⟨Q, fun j hj => by simp [componentQuad, hQ j hj]⟩

/-- Each component is a connected normal surface. -/
theorem isConnected_piece (c : Component S) : (piece S c).IsConnected := by
  classical
  constructor
  · obtain ⟨⟨t, a | j, p⟩, hp⟩ := c
    · refine ⟨(t, .inl a, 0), ?_⟩
      show 0 < componentTri _ _ _ t a
      exact card_pos.2 ⟨p, mem_filter.2 ⟨mem_range.2 hp, rfl⟩⟩
    · refine ⟨(t, .inr j, 0), ?_⟩
      show 0 < componentQuad _ _ _ t j
      exact card_pos.2 ⟨p, mem_filter.2 ⟨mem_range.2 hp, rfl⟩⟩
  · rintro ⟨t, x, q⟩ ⟨t', x', q'⟩ hx hy
    have hlink : (piece S c).DiscLink = DiscStep (piece S c).tri (piece S c).quad :=
      funext fun a => funext fun b => propext ((piece S c).discLink_iff a b)
    rw [hlink]
    exact Quot.eqvGen_exact (discClass_component_unique S.tri S.quad S.isMatched (classOf S c)
      (q := q) (q' := q') (by cases x <;> exact hx) (by cases x' <;> exact hy))

/-- A normal surface is the sum of connected normal surfaces, one for each component. -/
theorem exists_sum_components [Fintype (Component S)] :
    ∃ f : Component S → T.NormalSurface, (∀ c, (f c).IsConnected) ∧
      (∀ t a, ∑ c, (f c).tri t a = S.tri t a) ∧ ∀ t j, ∑ c, (f c).quad t j = S.quad t j :=
  ⟨piece S, isConnected_piece S,
    fun t a => (sum_classOf S fun κ => componentTri S.tri S.quad κ t a).trans
      (sum_componentTri S.tri S.quad t a),
    fun t j => (sum_classOf S fun κ => componentQuad S.tri S.quad κ t j).trans
      (sum_componentQuad S.tri S.quad t j)⟩

/-- In a triangulation with one cusp a normal surface without quadrilaterals has as many components
as triangles at each vertex. -/
theorem card_component_of_quad_eq_zero [Subsingleton T.Cusp] (hq : ∀ t j, S.quad t j = 0)
    (t : T.Tet) (a : Fin 4) : Nat.card (Component S) = S.tri t a := by
  have := Fintype.ofFinite (Component S)
  rw [Nat.card_eq_fintype_card, ← sum_componentTri S.tri S.quad t a,
    ← sum_classOf S fun κ => componentTri S.tri S.quad κ t a, Fintype.card_eq_sum_ones]
  refine (sum_congr rfl fun c _ => ?_).symm
  obtain ⟨v, hv⟩ := exists_componentTri_eq_indicator S.tri S.quad S.isMatched
    ((mem_components_iff S _).2 ⟨c, rfl⟩) fun t j => by simp [componentQuad, hq]
  exact (hv t a).1 (Subsingleton.elim (α := T.Cusp) _ _)

end Published3.NormalSurface
