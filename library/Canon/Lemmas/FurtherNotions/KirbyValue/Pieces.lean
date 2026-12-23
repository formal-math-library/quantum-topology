/-
Ribbon graphs put together from curves and squares.
-/
import Canon.RibbonGraph.Diagram

/-!
# Ribbon graphs put together from curves and squares

Let all ribbons of a ribbon graph have one colour, which is its own dual.  Then a ribbon graph in
the cube is given by its curves, framings and squares, numbered by any finite sets, and by the place
of every base of a ribbon: the coupon, the base of the coupon and the position on it where the
ribbon ends.

## Main definitions

* `FurtherNotions.KirbyValue.Pieces`: such data.
* `FurtherNotions.KirbyValue.Pieces.legSet`: the bases of ribbons at a base of a coupon.

## Main results

* `FurtherNotions.KirbyValue.Pieces.exists_diagram`: a ribbon diagram with this figure.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherNotions.KirbyValue

/-- A finite set on which the function `f` is injective is listed in the order of the values. -/
theorem exists_sorted_list {α : Type*} {S : Set α} (hS : S.Finite) {f : α → ℝ} (hf : InjOn f S) :
    ∃ l : List α, l.Nodup ∧ (∀ a, a ∈ l ↔ a ∈ S) ∧ (l.map f).SortedLT := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · exact ⟨[], List.nodup_nil, by simp, by simp [List.sortedLT_iff_pairwise]⟩
  have : Nonempty α := ⟨a₀⟩
  set T : Finset ℝ := hS.toFinset.image f with hT
  have hinv : ∀ x ∈ T, Function.invFunOn f S x ∈ S ∧ f (Function.invFunOn f S x) = x := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨Function.invFunOn_mem ⟨a, (hS.mem_toFinset.1 ha), rfl⟩,
      Function.invFunOn_eq ⟨a, (hS.mem_toFinset.1 ha), rfl⟩⟩
  have hmap : ((T.sort (· ≤ ·)).map (Function.invFunOn f S)).map f = T.sort (· ≤ ·) := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (T.sort (· ≤ ·))]
    exact List.map_congr_left fun x hx => (hinv x ((Finset.mem_sort _).1 hx)).2
  refine ⟨(T.sort (· ≤ ·)).map (Function.invFunOn f S), ?_, fun a => ?_, ?_⟩
  · refine List.Nodup.of_map f ?_
    rw [hmap]
    exact Finset.sort_nodup _ _
  · rw [List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hinv x ((Finset.mem_sort _).1 hx)).1
    · intro ha
      refine ⟨f a, (Finset.mem_sort _).2 (Finset.mem_image_of_mem f (hS.mem_toFinset.2 ha)), ?_⟩
      have h := hinv (f a) (Finset.mem_image_of_mem f (hS.mem_toFinset.2 ha))
      exact hf h.1 ha h.2
  · rw [hmap]
    exact Finset.sortedLT_sort T

variable {C : Type u}

/-- Curves with framings and squares in the cube from which a ribbon graph is put together, all
ribbons having the colour `X`.  The base `b` of a ribbon is attached at the position `x` of the base
`top` of the coupon `c` when `place b = some (c, top, x)`. -/
structure Pieces (X : C) (A B : Boundary C) (ι κ : Type*) where
  /-- The closed ribbons. -/
  annular : ι → Bool
  /-- The cores of the ribbons. -/
  strand : ι → ℝ → ℝ × ℝ × ℝ
  /-- The framings of the ribbons. -/
  framing : ι → ℝ → ℝ × ℝ × ℝ
  /-- The squares of the coupons. -/
  plaque : κ → ℝ × ℝ → ℝ × ℝ × ℝ
  /-- The places of the bases of ribbons. -/
  place : ι × Bool → Option (κ × Bool × ℝ)
  place_injective : ∀ b b' y, place b = some y → place b' = some y → b = b'
  place_mem : ∀ b c top x, place b = some (c, top, x) → x ∈ Ioo (0 : ℝ) 1
  annular_eq_false : ∀ b y, place b = some y → annular b.1 = false
  isLegAt : ∀ b c top x, place b = some (c, top, x) →
    IsLegAt (strand b.1) (framing b.1) (plaque c) b.2 top x
  strand_contDiff : ∀ r, ContDiff ℝ ∞ (strand r)
  framing_contDiff : ∀ r, ContDiff ℝ ∞ (framing r)
  plaque_contDiff : ∀ c, ContDiff ℝ ∞ (plaque c)
  framing_independent : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
    LinearIndependent ℝ ![deriv (strand r) s, framing r s]
  plaque_immersion : ∀ c, ∀ q ∈ unitSquare, Function.Injective (fderiv ℝ (plaque c) q)
  plaque_upward : ∀ c, ∀ q ∈ unitSquare, 0 < (fderiv ℝ (plaque c) q (0, 1)).2.2
  annular_periodic : ∀ r, annular r = true →
    Function.Periodic (strand r) 1 ∧ Function.Periodic (framing r) 1
  strand_injective : ∀ r r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, strand r s = strand r' s' →
    r = r' ∧ (s = s' ∨ annular r = true ∧ |s - s'| = 1)
  plaque_injective : ∀ c c', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare, plaque c q = plaque c' q' →
    c = c' ∧ q = q'
  strand_plaque : ∀ r c, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare, strand r s = plaque c q →
    ∃ e top x, place (r, e) = some (c, top, x) ∧ s = level e ∧ q.2 = level top
  strand_mem_openCube : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
    (∀ e, annular r = false → place (r, e) = none → s ≠ level e) → strand r s ∈ openCube
  plaque_mem_openCube : ∀ c, ∀ q ∈ unitSquare, plaque c q ∈ openCube
  free_end : ∀ b : ι × Bool, annular b.1 = false → place b = none →
    ∃ top, ∃ a ∈ (if top then B else A).pts, X = a.2.2.1 ∧ a.2.2.2 = (b.2 == top) ∧
      IsVerticalEnd (strand b.1) (framing b.1) b.2 top a.1 a.2.1
  boundary_covered : ∀ top, ∀ a ∈ (if top then B else A).pts, ∃ b : ι × Bool,
    annular b.1 = false ∧ place b = none ∧ strand b.1 (level b.2) = (a.1.1, a.1.2, level top)

namespace Pieces

variable {X : C} {A B : Boundary C} {ι κ : Type*} (P : Pieces X A B ι κ)

/-- The bases of ribbons which are attached to the base `top` of the coupon `c`. -/
def legSet (c : κ) (top : Bool) : Set (ι × Bool) :=
  {b | ∃ x, P.place b = some (c, top, x)}

/-- The position of a base of a ribbon on the base of its coupon. -/
def position (b : ι × Bool) : ℝ :=
  ((P.place b).map fun y => y.2.2).getD 0

/-- The position of a base of a ribbon is the one in its place. -/
theorem position_eq {b : ι × Bool} {c : κ} {top : Bool} {x : ℝ}
    (h : P.place b = some (c, top, x)) : P.position b = x := by
  simp [position, h]

/-- The ribbons at a base of a coupon are attached at different positions. -/
theorem injOn_position (c : κ) (top : Bool) : InjOn P.position (P.legSet c top) := by
  rintro b ⟨x, hx⟩ b' ⟨x', hx'⟩ h
  rw [P.position_eq hx, P.position_eq hx'] at h
  subst h
  exact P.place_injective b b' _ hx hx'

/-- A morphism with given source and target, as an arrow. -/
theorem mk_eqToHom_comp [Category.{v} C] (w : Arrow C) {Y Z : C} (h : Y = w.left)
    (h' : w.right = Z) : Arrow.mk (eqToHom h ≫ w.hom ≫ eqToHom h') = w := by
  subst h h'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The pieces are put together to a ribbon diagram, for any colours of the coupons. -/
theorem exists_diagram [Finite ι] [Finite κ] (hX : Xᘁ = X) (u : κ → Arrow C)
    (hl : ∀ c, (u c).left = tensorList (List.replicate (P.legSet c false).ncard X))
    (hr : ∀ c, (u c).right = tensorList (List.replicate (P.legSet c true).ncard X)) :
    ∃ D : Diagram A B, D.figure =
      ({z | ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ k : ℝ,
        z = (P.strand r s, a • deriv (P.strand r) s,
          b • P.framing r s + k • deriv (P.strand r) s, X)},
        range fun c => (unitSquare.domRestrict (P.plaque c), u c)) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨m, ⟨f⟩⟩ := Finite.exists_equiv_fin κ
  -- the legs of the coupons, in their order
  choose l hl1 hl2 hl3 using fun (c : κ) (top : Bool) =>
    exists_sorted_list (Set.toFinite (P.legSet c top)) (P.injOn_position c top)
  have hlen : ∀ c top, (l c top).length = (P.legSet c top).ncard := by
    classical
    intro c top
    rw [← List.toFinset_card_of_nodup (hl1 c top), ← Set.ncard_coe_finset]
    congr 1
    ext b
    simp [hl2]
  have hmem : ∀ c top b, b ∈ l c top ↔ ∃ x, P.place b = some (c, top, x) := hl2
  let ε : ι × Bool → Fin n × Bool := fun b => (e b.1, b.2)
  have hε : Function.Injective ε := fun b b' h => Prod.ext (e.injective (congrArg Prod.fst h :))
    (congrArg Prod.snd h :)
  have hmem' : ∀ (r : Fin n) (e' : Bool) c top, (r, e') ∈ (l c top).map ε ↔
      ∃ x, P.place (e.symm r, e') = some (c, top, x) := by
    intro r e' c top
    rw [← hmem, List.mem_map]
    constructor
    · rintro ⟨b, hb, hb'⟩
      obtain rfl : b = (e.symm r, e') := hε (hb'.trans (by simp [ε]))
      exact hb
    · exact fun h => ⟨_, h, by simp [ε]⟩
  let Γ : RibbonGraphB :=
    { ribbons := n
      coupons := m
      dir := fun _ => true
      annular := fun r => P.annular (e.symm r)
      legs := fun c top => (l (f.symm c) top).map ε
      legs_nodup := fun c top => (hl1 _ _).map hε
      legs_disjoint := by
        rintro c top c' top' h ⟨r, e'⟩ h1 h2
        obtain ⟨x, hx⟩ := (hmem' _ _ _ _).1 h1
        obtain ⟨x', hx'⟩ := (hmem' _ _ _ _).1 h2
        rw [hx, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at hx'
        exact h (Prod.ext (f.symm.injective hx'.1) hx'.2.1)
      annular_not_leg := by
        intro r e' c top h h1
        obtain ⟨x, hx⟩ := (hmem' _ _ _ _).1 h1
        rw [P.annular_eq_false _ _ hx] at h
        exact absurd h (by simp) }
  have hfree : ∀ b : Fin n × Bool, Γ.IsFree b →
      P.annular (e.symm b.1) = false ∧ P.place (e.symm b.1, b.2) = none := by
    rintro ⟨r, e'⟩ ⟨h1, h2⟩
    refine ⟨h1, Option.eq_none_iff_forall_ne_some.2 ?_⟩
    rintro ⟨c, top, x⟩ hx
    refine h2 (f c) top ((hmem' _ _ _ _).2 ⟨x, ?_⟩)
    rw [f.symm_apply_apply]
    exact hx
  have hfree' : ∀ b : ι × Bool, P.annular b.1 = false → P.place b = none →
      Γ.IsFree (ε b) := by
    rintro ⟨r, e'⟩ h1 h2
    refine ⟨by simpa [Γ, ε] using h1, fun c top h => ?_⟩
    obtain ⟨x, hx⟩ := (hmem' _ _ _ _).1 h
    rw [e.symm_apply_apply, h2] at hx
    exact absurd hx (by simp)
  have hbase : ∀ c top, Γ.baseColour (fun _ => X) c top =
      tensorList (List.replicate (P.legSet (f.symm c) top).ncard X) := by
    intro c top
    refine congrArg tensorList (List.eq_replicate_iff.2 ⟨?_, ?_⟩)
    · rw [List.length_map, ← hlen]
      exact List.length_map _
    · intro Y hY
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hY
      unfold legColour
      split_ifs
      · rfl
      · exact hX
  let D : Diagram A B :=
    { graph := Γ
      colouring :=
        { ribbon := fun _ => X
          coupon := fun c => eqToHom ((hbase c false).trans (hl _).symm) ≫ (u (f.symm c)).hom ≫
            eqToHom ((hr _).trans (hbase c true).symm) }
      strand := fun r => P.strand (e.symm r)
      framing := fun r => P.framing (e.symm r)
      plaque := fun c => P.plaque (f.symm c)
      boundary_covered := by
        intro top a ha
        obtain ⟨b, h1, h2, h3⟩ := P.boundary_covered top a ha
        refine ⟨ε b, hfree' b h1 h2, ?_⟩
        simpa [ε] using h3
      plaque_upward := fun c => P.plaque_upward _
      strand_contDiff := fun r => P.strand_contDiff _
      framing_contDiff := fun r => P.framing_contDiff _
      plaque_contDiff := fun c => P.plaque_contDiff _
      framing_independent := fun r => P.framing_independent _
      plaque_immersion := fun c => P.plaque_immersion _
      annular_periodic := fun r => P.annular_periodic _
      strand_injective := by
        intro r r' s s' hs hs' h
        obtain ⟨h1, h2⟩ := P.strand_injective _ _ s hs s' hs' h
        exact ⟨e.symm.injective h1, h2⟩
      plaque_injective := by
        intro c c' q q' hq hq' h
        obtain ⟨h1, h2⟩ := P.plaque_injective _ _ q hq q' hq' h
        exact ⟨f.symm.injective h1, h2⟩
      strand_plaque := by
        intro r c s q hs hq h
        obtain ⟨e', top, x, h1, h2⟩ := P.strand_plaque _ _ s hs q hq h
        exact ⟨e', top, (hmem' _ _ _ _).2 ⟨x, h1⟩, h2⟩
      legs_attached := by
        intro c top
        refine ⟨(l (f.symm c) top).map P.position, hl3 _ _, ?_, ?_⟩
        · intro x hx
          obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
          obtain ⟨x, hx⟩ := (hmem _ _ _).1 hb
          rw [P.position_eq hx]
          exact P.place_mem _ _ _ _ hx
        · show List.Forall₂ _ ((l (f.symm c) top).map ε) ((l (f.symm c) top).map P.position)
          rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
          intro b hb
          obtain ⟨x, hx⟩ := (hmem _ _ _).1 hb
          rw [P.position_eq hx]
          simpa [ε] using P.isLegAt _ _ _ _ hx
      strand_mem_openCube := by
        intro r s hs h
        refine P.strand_mem_openCube _ s hs fun e' h1 h2 => h e' ?_
        have := hfree' (e.symm r, e') h1 h2
        simpa [ε] using this
      plaque_mem_openCube := fun c => P.plaque_mem_openCube _
      free_end := by
        intro b hb
        obtain ⟨h1, h2⟩ := hfree b hb
        obtain ⟨top, a, ha, h3, h4, h5⟩ := P.free_end (e.symm b.1, b.2) h1 h2
        refine ⟨top, a, ha, h3, ?_, h5⟩
        rw [h4]
        simp [upward, Γ] }
  refine ⟨D, Prod.ext ?_ ?_⟩
  · ext z
    constructor
    · rintro ⟨r, s, hs, a, ha, b, hb, k, rfl⟩
      refine ⟨e.symm r, s, hs, a, ha, b, hb, k, ?_⟩
      simp [D, Γ, outward]
    · rintro ⟨r, s, hs, a, ha, b, hb, k, rfl⟩
      refine ⟨e r, s, hs, a, ha, b, hb, k, ?_⟩
      simp [D, Γ, outward]
  · ext w
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨f.symm c, Prod.ext rfl (mk_eqToHom_comp _ _ _).symm⟩
    · rintro ⟨c, rfl⟩
      refine ⟨f c, Prod.ext ?_ ((mk_eqToHom_comp _ _ _).trans ?_)⟩
      · simp [D]
      · rw [f.symm_apply_apply]

end Pieces

end FurtherNotions.KirbyValue

end
