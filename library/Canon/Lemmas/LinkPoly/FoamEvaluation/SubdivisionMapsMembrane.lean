/-
Membrane foams of two webs and of subdivisions of them.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.SubdivisionMapsUnion
import Canon.Lemmas.LinkPoly.FoamEvaluation.SubdivisionMapsExchange
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexStepSurfaces

/-!
# Membranes of subdivisions

The membrane foam of two subdivisions, round the quadrilateral of a membrane of the two webs, has
the same colourings, surfaces and circles as that membrane.  If the webs do not run one way round
the quadrilateral, no circle runs round it.

* `GlFoam.IsSubdivision.exists_membraneLift`: the colourings.
* `GlFoam.IsSubdivision.membraneLift_circleEdge_iff`: the circles.
* `GlFoam.IsSubdivision.eulerChar_membraneLift`: the surfaces.
* `GlFoam.exists_quadSide_no_circle`: no circle runs round the quadrilateral.
-/

namespace GlFoam

open Triangulation FoamBetween

variable {N : ℕ} {Γ Γ' Γ₁ Γ₁' : PlaneWeb} {P : Fin 4 → ℝ × ℝ}

open Classical in
/-- The webs under and over a coloured membrane foam differ by the pigment of the membrane. -/
theorem isPigmentStep_membrane (hs : IsSquareStep Γ Γ₁ P) (y : Colouring N (membraneFoam hs)) :
    IsPigmentStep ((membrane hs).bottomPigments y) ((membrane hs).topPigments y)
      (y.pigments (membraneFan Γ Γ₁ (Sum.inr (Sum.inr ())) 0)) P := fun i p q => by
  rw [pigmentFlow_membrane hs y i p q, polygonTurns, Finset.sum_sub_distrib, Finset.sum_boole,
    Finset.sum_boole]
  split_ifs <;> ring

/-- The edges of the circles of two pigments in a coloured membrane foam. -/
theorem membrane_circleEdge_iff (hs : IsSquareStep Γ Γ₁ P) (y : Colouring N (membraneFoam hs))
    {a : Fin N} (ha : y.pigments (membraneFan Γ Γ₁ (Sum.inr (Sum.inr ())) 0) = {a}) (i j : Fin N)
    (ε : Sym2 ((ℝ × ℝ) × ℝ)) :
    (∃ u, y.IsCircleSide i j u ∧ edge (membraneFoam hs).vertex u = ε) ↔
      (∃ p, ε = s((p, (0 : ℝ)), (p, 1 / 2)) ∧
        Parted (Γ.coloursAt ((membrane hs).bottomPigments y) p) i j) ∨
      (∃ p, ε = s((p, (1 : ℝ)), (p, 1 / 2)) ∧
        Parted (Γ₁.coloursAt ((membrane hs).topPigments y) p) i j) ∨
      ∃ k, ε = s((P k, (1 / 2 : ℝ)), (P (k + 1), 1 / 2)) ∧
        Parted (sideColours ((membrane hs).bottomPigments y) ((membrane hs).topPigments y) a
          (P k) (P (k + 1))) i j := by
  have hl : ∀ e l, y.pigments (membraneFan Γ Γ₁ (Sum.inl e) l) =
      (membrane hs).bottomPigments y e := fun e l => by
    rw [pigments_membraneFan, ← bottomPigments_membrane]
  have hu : ∀ e l, y.pigments (membraneFan Γ Γ₁ (Sum.inr (Sum.inl e)) l) =
      (membrane hs).topPigments y e := fun e l => by
    rw [pigments_membraneFan, ← topPigments_membrane]
  have hm : ∀ l, y.pigments (membraneFan Γ Γ₁ (Sum.inr (Sum.inr ())) l) = {a} := fun l => by
    rw [pigments_membraneFan, ha]
  constructor
  · rintro ⟨u, hu', rfl⟩
    exact y.membrane_circleSide_cases hl hu hm hu'
  · rintro (⟨p, rfl, hp⟩ | ⟨p, rfl, hp⟩ | ⟨k, rfl, hk⟩)
    exacts [y.exists_circleSide_lowerVertical hl hp, y.exists_circleSide_upperVertical hu hp,
      y.exists_circleSide_quadSide hl hu hm hk]

/-- A side at which a membrane parts two pigments carries one of them on the membrane and the
other on both webs. -/
theorem exists_mem_of_parted_quadSide (hs : IsSquareStep Γ Γ₁ P)
    (y : Colouring N (membraneFoam hs)) {a : Fin N}
    (ha : y.pigments (membraneFan Γ Γ₁ (Sum.inr (Sum.inr ())) 0) = {a}) {i j : Fin N} {k : Fin 4}
    (hk : Parted (sideColours ((membrane hs).bottomPigments y) ((membrane hs).topPigments y) a
      (P k) (P (k + 1))) i j) :
    ∃ e, s(Γ.tail e, Γ.head e) = s(P k, P (k + 1)) ∧
      (a = i ∧ j ∈ (membrane hs).bottomPigments y e ∨
        a = j ∧ i ∈ (membrane hs).bottomPigments y e) := by
  classical
  set γ := (membrane hs).bottomPigments y with hγ
  set γ₁ := (membrane hs).topPigments y with hγ₁
  have hst := isPigmentStep_membrane hs y
  rw [ha] at hst
  -- a pigment off the membrane is on the segment of the one web if on that of the other
  have down : ∀ {o e}, o ≠ a → s(Γ₁.tail e, Γ₁.head e) = s(P k, P (k + 1)) → o ∈ γ₁ e →
      ∃ e', s(Γ.tail e', Γ.head e') = s(P k, P (k + 1)) ∧ o ∈ γ e' := by
    intro o e ho he hoe
    have hflow := hst o (Γ₁.tail e) (Γ₁.head e)
    rw [if_neg (by simp [ho]), add_zero, Γ₁.pigmentFlow_eq, if_pos hoe] at hflow
    by_contra H
    rcases Classical.em (∃ e', s(Γ.tail e', Γ.head e') = s(Γ₁.tail e, Γ₁.head e)) with
      ⟨e', he'⟩ | hno
    · obtain ⟨ht, hh⟩ := (Sym2.eq_iff.1 he').resolve_right (hs.not_against (.inl e') (.inr e))
      rw [← ht, ← hh, Γ.pigmentFlow_eq, if_neg fun ho' => H ⟨e', he'.trans he, ho'⟩] at hflow
      simp at hflow
    · rw [Γ.pigmentFlow_eq_zero γ o (not_exists.1 hno)] at hflow
      simp at hflow
  have same : ∀ {e e'}, s(Γ.tail e, Γ.head e) = s(P k, P (k + 1)) →
      s(Γ.tail e', Γ.head e') = s(P k, P (k + 1)) → e = e' := fun he he' =>
    Γ.eq_of_ends (he.trans he'.symm)
  have up : ∀ {o e e₁}, o ≠ a → s(Γ.tail e, Γ.head e) = s(P k, P (k + 1)) →
      s(Γ₁.tail e₁, Γ₁.head e₁) = s(P k, P (k + 1)) → o ∈ γ e → o ∈ γ₁ e₁ := by
    intro o e e₁ ho he he₁ hoe
    obtain ⟨ht, hh⟩ := (Sym2.eq_iff.1 (he.trans he₁.symm)).resolve_right
      (hs.not_against (.inl e) (.inr e₁))
    have hflow := hst o (Γ₁.tail e₁) (Γ₁.head e₁)
    rw [if_neg (by simp [ho]), add_zero, Γ₁.pigmentFlow_eq, ← ht, ← hh, Γ.pigmentFlow_eq,
      if_pos hoe] at hflow
    by_contra H
    rw [if_neg H] at hflow
    simp at hflow
  -- a set with the first pigment and not the second, both off the membrane, parts nothing
  have below : ∀ {o o'}, o ≠ a → o' ≠ a → ∀ s ∈ sideColours γ γ₁ a (P k) (P (k + 1)),
      o ∈ s ∧ o' ∉ s →
      ∃ e, s(Γ.tail e, Γ.head e) = s(P k, P (k + 1)) ∧ o ∈ γ e ∧ o' ∉ γ e := by
    rintro o o' ho ho' s (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | rfl) hs'
    · exact ⟨e, he, hs'⟩
    · obtain ⟨e', he', hoe⟩ := down ho he hs'.1
      exact ⟨e', he', hoe, fun h => hs'.2 (up ho' he' he h)⟩
    · exact absurd (Finset.mem_singleton.1 hs'.1) ho
  have other : ∀ {o}, o ≠ a → (∃ s ∈ sideColours γ γ₁ a (P k) (P (k + 1)), o ∈ s) →
      ∃ e, s(Γ.tail e, Γ.head e) = s(P k, P (k + 1)) ∧ o ∈ γ e := by
    rintro o ho ⟨s, ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | rfl, hs'⟩
    exacts [⟨e, he, hs'⟩, down ho he hs', absurd (Finset.mem_singleton.1 hs') ho]
  obtain ⟨⟨s, hs₁, hsi⟩, t, ht₁, htj⟩ := hk
  have hij : i ≠ j := fun e => hsi.2 (e ▸ hsi.1)
  by_cases hai : a = i
  · obtain ⟨e, he, hje⟩ := other (fun e => hij (hai.symm.trans e.symm)) ⟨t, ht₁, htj.1⟩
    exact ⟨e, he, Or.inl ⟨hai, hje⟩⟩
  by_cases haj : a = j
  · obtain ⟨e, he, hie⟩ := other (Ne.symm hai) ⟨s, hs₁, hsi.1⟩
    exact ⟨e, he, Or.inr ⟨haj, hie⟩⟩
  · obtain ⟨e, he, hie, -⟩ := below (Ne.symm hai) (Ne.symm haj) s hs₁ hsi
    obtain ⟨e', he', -, hie'⟩ := below (Ne.symm haj) (Ne.symm hai) t ht₁ htj
    exact absurd hie (same he he' ▸ hie')

/-- If the webs do not run one way round the quadrilateral, no circle of a coloured membrane foam
runs round it. -/
theorem exists_quadSide_no_circle (hs : IsSquareStep Γ Γ₁ P)
    (halong : ∃ k x, unionTail Γ Γ₁ x = P k ∧ unionHead Γ Γ₁ x = P (k + 1))
    (hagainst : ∃ k x, unionTail Γ Γ₁ x = P (k + 1) ∧ unionHead Γ Γ₁ x = P k)
    (y : Colouring N (membraneFoam hs)) (i j : Fin N) :
    ∃ k, ¬ ∃ u, y.IsCircleSide i j u ∧
      edge (membraneFoam hs).vertex u = s((P k, (1 / 2 : ℝ)), (P (k + 1), 1 / 2)) := by
  obtain ⟨a, ha⟩ := exists_membranePigment hs y
  by_contra! H
  have hall : ∀ k, ∃ e, s(Γ.tail e, Γ.head e) = s(P k, P (k + 1)) ∧
      (a = i ∧ j ∈ (membrane hs).bottomPigments y e ∨
        a = j ∧ i ∈ (membrane hs).bottomPigments y e) := by
    intro k
    refine exists_mem_of_parted_quadSide hs y ha ?_
    rcases (membrane_circleEdge_iff hs y ha i j _).1 (H k) with
      ⟨p, e, -⟩ | ⟨p, e, -⟩ | ⟨l, e, hl⟩
    · norm_num [Sym2.eq_iff] at e
    · norm_num [Sym2.eq_iff] at e
    · have e' : s(P k, P (k + 1)) = s(P l, P (l + 1)) := by
        simpa [Sym2.eq_iff] using e
      rcases Sym2.eq_iff.1 e' with ⟨e₁, -⟩ | ⟨e₁, e₂⟩
      · rwa [hs.corner_injective e₁]
      · have := hs.corner_injective e₁
        have := hs.corner_injective e₂
        omega
  let A : Fin 4 → Prop := fun k => ∃ x, unionTail Γ Γ₁ x = P k ∧ unionHead Γ Γ₁ x = P (k + 1)
  obtain ⟨k, hkA, hkB⟩ : ∃ k, A k ∧ ¬ A (k + 1) := by
    by_contra! hA
    obtain ⟨k, hk⟩ := halong
    obtain ⟨l, x, hx₁, hx₂⟩ := hagainst
    obtain ⟨z, hz⟩ : A l := by
      have h₁ := hA k hk
      have h₂ := hA _ h₁
      have h₃ := hA _ h₂
      obtain rfl | rfl | rfl | rfl : l = k ∨ l = k + 1 ∨ l = k + 1 + 1 ∨ l = k + 1 + 1 + 1 := by
        omega
      exacts [hk, h₁, h₂, h₃]
    exact hs.not_against x z ⟨hx₁.trans hz.2.symm, hx₂.trans hz.1.symm⟩
  obtain ⟨x, hx₁, hx₂⟩ := hkA
  obtain ⟨e, he, hoe⟩ := hall k
  obtain ⟨e', he', hoe'⟩ := hall (k + 1)
  have h₁ : Γ.tail e = P k ∧ Γ.head e = P (k + 1) :=
    (Sym2.eq_iff.1 he).resolve_right fun h =>
      hs.not_against (.inl e) x ⟨h.1.trans hx₂.symm, h.2.trans hx₁.symm⟩
  have h₂ : Γ.tail e' = P (k + 1 + 1) ∧ Γ.head e' = P (k + 1) :=
    (Sym2.eq_iff.1 he').resolve_left fun h => hkB ⟨.inl e', h⟩
  have hne : e ≠ e' := fun h => by
    have := hs.corner_injective (h₁.1.symm.trans (h ▸ h₂.1))
    omega
  have hd := ((membrane hs).isColouring_bottomPigments y).2.1 e e' hne (h₁.2.trans h₂.2.symm)
  rcases hoe with ⟨hai, hje⟩ | ⟨haj, hie⟩ <;> rcases hoe' with ⟨hai', hje'⟩ | ⟨haj', hie'⟩
  · exact Finset.disjoint_left.1 hd hje hje'
  · exact Finset.disjoint_left.1 hd hje (hai.symm.trans haj' ▸ hie')
  · exact Finset.disjoint_left.1 hd hie (haj.symm.trans hai' ▸ hje')
  · exact Finset.disjoint_left.1 hd hie hie'

namespace IsSubdivision

variable {parent : Fin Γ'.numEdges → Fin Γ.numEdges}
  {parent₁ : Fin Γ₁'.numEdges → Fin Γ₁.numEdges} (h : IsSubdivision Γ Γ' parent)
  (h₁ : IsSubdivision Γ₁ Γ₁' parent₁) (hs : IsSquareStep Γ Γ₁ P) (hs' : IsSquareStep Γ' Γ₁' P)

include h h₁

/-- **The colourings** of the membrane of the subdivisions are those of the membrane of the
webs. -/
theorem exists_membraneLift :
    ∃ lift : Colouring N (membraneFoam hs) ≃ Colouring N (membraneFoam hs'), ∀ y,
      (membrane hs').bottomPigments (lift y) = (membrane hs).bottomPigments y ∘ parent ∧
      (membrane hs').topPigments (lift y) = (membrane hs).topPigments y ∘ parent₁ ∧
      (lift y).pigments (membraneFan Γ' Γ₁' (Sum.inr (Sum.inr ())) 0) =
        y.pigments (membraneFan Γ Γ₁ (Sum.inr (Sum.inr ())) 0) := by
  have down : ∀ y : Colouring N (membraneFoam hs), ∃ y' : Colouring N (membraneFoam hs'),
      (membrane hs').bottomPigments y' = (membrane hs).bottomPigments y ∘ parent ∧
      (membrane hs').topPigments y' = (membrane hs).topPigments y ∘ parent₁ ∧
      y'.pigments (membraneFan Γ' Γ₁' (Sum.inr (Sum.inr ())) 0) =
        y.pigments (membraneFan Γ Γ₁ (Sum.inr (Sum.inr ())) 0) := fun y => by
    obtain ⟨a, ha⟩ := exists_membranePigment hs y
    obtain ⟨y', hb, ht, hm⟩ := exists_membraneColouring hs' (a := a)
      (h.isColouring_comp ((membrane hs).isColouring_bottomPigments y))
      (h₁.isColouring_comp ((membrane hs).isColouring_topPigments y))
      ((h.isPigmentStep_pullback h₁ hs hs' _ _ _).2 (ha ▸ isPigmentStep_membrane hs y))
    exact ⟨y', hb, ht, hm.trans ha.symm⟩
  have up : ∀ y' : Colouring N (membraneFoam hs'), ∃ y : Colouring N (membraneFoam hs),
      (membrane hs').bottomPigments y' = (membrane hs).bottomPigments y ∘ parent ∧
      (membrane hs').topPigments y' = (membrane hs).topPigments y ∘ parent₁ ∧
      y'.pigments (membraneFan Γ' Γ₁' (Sum.inr (Sum.inr ())) 0) =
        y.pigments (membraneFan Γ Γ₁ (Sum.inr (Sum.inr ())) 0) := fun y' => by
    obtain ⟨a, ha⟩ := exists_membranePigment hs' y'
    have e := h.pullback_pushforward ((membrane hs').isColouring_bottomPigments y')
    have e₁ := h₁.pullback_pushforward ((membrane hs').isColouring_topPigments y')
    have hst := isPigmentStep_membrane hs' y'
    rw [ha, ← e, ← e₁] at hst
    obtain ⟨y, hb, ht, hm⟩ := exists_membraneColouring hs (a := a)
      (h.isColouring_pushforward ((membrane hs').isColouring_bottomPigments y'))
      (h₁.isColouring_pushforward ((membrane hs').isColouring_topPigments y'))
      ((h.isPigmentStep_pullback h₁ hs hs' _ _ _).1 hst)
    exact ⟨y, by rw [hb, e], by rw [ht, e₁], ha.trans hm.symm⟩
  choose f hfb hft hfm using down
  choose g hgb hgt hgm using up
  refine ⟨⟨f, g, fun y => ?_, fun y' => ?_⟩, fun y => ⟨hfb y, hft y, hfm y⟩⟩
  · refine membraneColouring_ext hs ?_ ?_ ((hgm _).symm.trans (hfm y))
    · have := congrArg h.pushforward ((hgb (f y)).symm.trans (hfb y))
      rwa [h.pushforward_pullback, h.pushforward_pullback] at this
    · have := congrArg h₁.pushforward ((hgt (f y)).symm.trans (hft y))
      rwa [h₁.pushforward_pullback, h₁.pushforward_pullback] at this
  · exact membraneColouring_ext hs' ((hfb _).trans (hgb y').symm) ((hft _).trans (hgt y').symm)
      ((hfm _).trans (hgm y').symm)

include hs hs' in
/-- The sides of the quadrilateral part the pigments alike. -/
theorem sideColours_pullback (γ : Fin Γ.numEdges → Finset (Fin N))
    (γ₁ : Fin Γ₁.numEdges → Finset (Fin N)) (a : Fin N) (k : Fin 4) :
    sideColours (γ ∘ parent) (γ₁ ∘ parent₁) a (P k) (P (k + 1)) =
      sideColours γ γ₁ a (P k) (P (k + 1)) := by
  ext s
  constructor
  · rintro (⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩ | rfl)
    · obtain ⟨e₁, e₂⟩ := h.union_side h₁ hs hs' (.inl f) k (Or.inl hf)
      exact Or.inl ⟨parent f, (congrArg₂ (fun p q => s(p, q)) e₁ e₂).symm.trans hf, rfl⟩
    · obtain ⟨e₁, e₂⟩ := h.union_side h₁ hs hs' (.inr f) k (Or.inl hf)
      exact Or.inr (Or.inl ⟨parent₁ f, (congrArg₂ (fun p q => s(p, q)) e₁ e₂).symm.trans hf, rfl⟩)
    · exact Or.inr (Or.inr rfl)
  · rintro (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | rfl)
    · obtain ⟨⟨x', hx, -⟩, -⟩ := h.union_first_last h₁ (.inl e)
      rcases x' with f | f <;> simp only [unionParent, Sum.map_inl, Sum.map_inr, reduceCtorEq,
        Sum.inl.injEq] at hx
      obtain ⟨e₁, e₂⟩ := h.union_side h₁ hs hs' (.inl f) k (Or.inr (by
        simpa [unionParent, unionTail, unionHead, hx] using he))
      exact Or.inl ⟨f, (congrArg₂ (fun p q => s(p, q)) e₁ e₂).trans (by
        simpa [unionParent, unionTail, unionHead, hx] using he), congrArg γ hx⟩
    · obtain ⟨⟨x', hx, -⟩, -⟩ := h.union_first_last h₁ (.inr e)
      rcases x' with f | f <;> simp only [unionParent, Sum.map_inl, Sum.map_inr, reduceCtorEq,
        Sum.inr.injEq] at hx
      obtain ⟨e₁, e₂⟩ := h.union_side h₁ hs hs' (.inr f) k (Or.inr (by
        simpa [unionParent, unionTail, unionHead, hx] using he))
      exact Or.inr (Or.inl ⟨f, (congrArg₂ (fun p q => s(p, q)) e₁ e₂).trans (by
        simpa [unionParent, unionTail, unionHead, hx] using he), congrArg γ₁ hx⟩)
    · exact Or.inr (Or.inr rfl)

variable {hs hs'} {y : Colouring N (membraneFoam hs)} {y' : Colouring N (membraneFoam hs')}
  (hb : (membrane hs').bottomPigments y' = (membrane hs).bottomPigments y ∘ parent)
  (ht : (membrane hs').topPigments y' = (membrane hs).topPigments y ∘ parent₁)
  (hm : y'.pigments (membraneFan Γ' Γ₁' (Sum.inr (Sum.inr ())) 0) =
    y.pigments (membraneFan Γ Γ₁ (Sum.inr (Sum.inr ())) 0))

include hb ht hm

/-- **The circles** of corresponding colourings run along the same edges. -/
theorem membraneLift_circleEdge_iff (i j : Fin N) (ε : Sym2 ((ℝ × ℝ) × ℝ)) :
    (∃ u, y'.IsCircleSide i j u ∧ edge (membraneFoam hs').vertex u = ε) ↔
      ∃ u, y.IsCircleSide i j u ∧ edge (membraneFoam hs).vertex u = ε := by
  obtain ⟨a, ha⟩ := exists_membranePigment hs y
  rw [membrane_circleEdge_iff hs' y' (hm.trans ha) i j ε, membrane_circleEdge_iff hs y ha i j ε,
    hb, ht]
  simp only [h.parted_pullback, h₁.parted_pullback, h.sideColours_pullback h₁ hs hs']

open Classical in
/-- **The surfaces** of corresponding colourings have the same Euler characteristics. -/
theorem eulerChar_membraneLift (S : Finset (Fin N) → Prop) :
    eulerChar (membraneFoam hs').vertex (Finset.univ.filter fun t => S (y'.pigments t)) =
      eulerChar (membraneFoam hs).vertex (Finset.univ.filter fun t => S (y.pigments t)) := by
  obtain ⟨a, ha⟩ := exists_membranePigment hs y
  rw [eulerChar_membrane_select hs' y' (hm.trans ha) S, eulerChar_membrane_select hs y ha S,
    hb, ht]
  set γ := (membrane hs).bottomPigments y
  set γ₁ := (membrane hs).topPigments y
  set U := (Finset.univ.filter fun e => S (γ e)).image (fun e => s(Γ.tail e, Γ.head e)) ∪
    (Finset.univ.filter fun e => S (γ₁ e)).image (fun e => s(Γ₁.tail e, Γ₁.head e)) ∪
    if S {a} then Finset.univ.image (fun k => s(P k, P (k + 1))) else ∅ with hUdef
  have hU : ∀ ε, ε ∈ U ↔ (∃ e, S (γ e) ∧ s(Γ.tail e, Γ.head e) = ε) ∨
      (∃ e, S (γ₁ e) ∧ s(Γ₁.tail e, Γ₁.head e) = ε) ∨
        S {a} ∧ ∃ k, s(P k, P (k + 1)) = ε := fun ε => by
    by_cases hS : S {a} <;> simp [U, hS]
  congr 1
  refine Eq.trans (congrArg pairEuler (Finset.ext fun ε => ?_))
    (h.pairEuler_pullback h₁ hs hs' U fun ε hε => ?_)
  · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Function.comp_apply, hU]
    constructor
    · rintro ((⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩) | hε)
      · exact ⟨.inl f, Or.inl ⟨parent f, hf, rfl⟩, rfl⟩
      · exact ⟨.inr f, Or.inr (Or.inl ⟨parent₁ f, hf, rfl⟩), rfl⟩
      · by_cases hS : S {a}
        · rw [if_pos hS] at hε
          obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hε
          obtain ⟨z, hz⟩ := hs.exists_segment k
          obtain ⟨⟨x', rfl, -⟩, -⟩ := h.union_first_last h₁ z
          obtain ⟨e₁, e₂⟩ := h.union_side h₁ hs hs' x' k (Or.inr hz)
          exact ⟨x', Or.inr (Or.inr ⟨hS, k, hz.symm⟩), by rw [e₁, e₂, hz]⟩
        · simp [if_neg hS] at hε
    · rintro ⟨x', ⟨e, he, hε⟩ | ⟨e, he, hε⟩ | ⟨hS, k, hk⟩, rfl⟩
      · obtain ⟨e₁, e₂⟩ := (Sym2.eq_iff.1 hε).resolve_right (hs.not_against (.inl e) _)
        obtain ⟨y', hy, h₂, h₃⟩ := h.exists_twin h₁ hs' x' (.inl e) e₁ e₂
        rcases y' with f | f <;> simp only [unionParent, Sum.map_inl, Sum.map_inr, reduceCtorEq,
          Sum.inl.injEq] at hy
        exact Or.inl (Or.inl ⟨f, by rw [hy]; exact he, by rw [← h₂, ← h₃]; rfl⟩)
      · obtain ⟨e₁, e₂⟩ := (Sym2.eq_iff.1 hε).resolve_right (hs.not_against (.inr e) _)
        obtain ⟨y', hy, h₂, h₃⟩ := h.exists_twin h₁ hs' x' (.inr e) e₁ e₂
        rcases y' with f | f <;> simp only [unionParent, Sum.map_inl, Sum.map_inr, reduceCtorEq,
          Sum.inr.injEq] at hy
        exact Or.inl (Or.inr ⟨f, by rw [hy]; exact he, by rw [← h₂, ← h₃]; rfl⟩)
      · obtain ⟨e₁, e₂⟩ := h.union_side h₁ hs hs' x' k (Or.inr hk.symm)
        refine Or.inr ?_
        rw [if_pos hS, e₁, e₂, ← hk]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
  · rcases (hU ε).1 hε with ⟨e, -, rfl⟩ | ⟨e, -, rfl⟩ | ⟨-, k, rfl⟩
    exacts [⟨.inl e, rfl⟩, ⟨.inr e, rfl⟩, hs.exists_segment k]

end IsSubdivision

end GlFoam
