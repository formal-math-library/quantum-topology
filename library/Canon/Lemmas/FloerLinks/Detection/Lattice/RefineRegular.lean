/-
Lemmas only: refining the lattice keeps sheets regular.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Layout

/-!
# Regular sheets after refinement

When the lattice is refined `M` times and every sheet is replaced by its subsquares, the picture
at a vertex of the fine lattice is that at the vertex of the coarse lattice below it, seen from
the axes on which the fine vertex lies on coarse planes.  So acute sheets stay acute, and negative
faces chained by edges in every sector stay so.

## Main definitions

* `FloerLinks.Lattice.coarseOctant`: the coarse octant over an octant at a fine vertex.

## Main results

* `FloerLinks.Lattice.isExposed_refine_iff`: exposure at a fine vertex.
* `FloerLinks.Lattice.IsAcuteAt.refine`: acuteness is kept.
* `FloerLinks.Lattice.IsNegConnectedAt.refine`: the faces of one sign stay chained.
* `FloerLinks.Lattice.Layout.IsRegular.refine`: regularity is kept.
-/

open Grid.Cubical

namespace FloerLinks.Lattice

/-- The coordinate of a vertex on the axis normal to the plane. -/
def coordinate (v : Vertex) : Plane → ℤ
  | .xy => v.z
  | .xz => v.y
  | .yz => v.x

/-- The vertex lies on a coarse plane normal to the axis. -/
def OnCoarse (M : ℕ) (v : Vertex) (p : Plane) : Prop :=
  (M : ℤ) ∣ coordinate v p

/-- The coarse octant over an octant at a fine vertex: the side is kept on the axes where the
vertex is on a coarse plane and is the upper one on the others. -/
def coarseOctant (M : ℕ) (v : Vertex) (o : Octant) : Octant :=
  (o.1 || !decide ((M : ℤ) ∣ v.x), o.2.1 || !decide ((M : ℤ) ∣ v.y),
    o.2.2 || !decide ((M : ℤ) ∣ v.z))

variable {M : ℕ} {v : Vertex} {o : Octant} {p q : Plane}

/-- On a coarse plane the coarse octant keeps the side. -/
theorem side_coarseOctant_of_on (h : OnCoarse M v p) :
    (coarseOctant M v o).side p = o.side p := by
  cases p <;> simp_all [OnCoarse, coordinate, coarseOctant, Octant.side]

/-- Flipping across a coarse plane flips the coarse octant. -/
theorem coarseOctant_flip_of_on (h : OnCoarse M v q) :
    coarseOctant M v (o.flip q) = (coarseOctant M v o).flip q := by
  cases q <;> simp_all [OnCoarse, coordinate, coarseOctant, Octant.flip]

/-- Flipping on another axis keeps the coarse octant. -/
theorem coarseOctant_flip_of_not_on (h : ¬OnCoarse M v q) :
    coarseOctant M v (o.flip q) = coarseOctant M v o := by
  cases q <;> simp_all [OnCoarse, coordinate, coarseOctant, Octant.flip]

/-- The lower one of the two coarse intervals at a coarse point, or the one round a point. -/
theorem ediv_sub_octant (hM : 0 < M) (x : ℤ) (b : Bool) :
    (x - if b then 0 else 1) / (M : ℤ) =
      x / M - if (b || !decide ((M : ℤ) ∣ x)) then 0 else 1 := by
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  cases b
  · by_cases h : (M : ℤ) ∣ x
    · obtain ⟨a, rfl⟩ := h
      rw [Int.mul_ediv_cancel_left _ hM'.ne']
      simp only [Bool.false_eq_true, if_false, dvd_mul_right, decide_true, Bool.not_true,
        Bool.false_or]
      exact ((Int.ediv_emod_unique hM' (r := (M : ℤ) - 1)).2
        ⟨by ring, by omega, by omega⟩).1
    · simp only [Bool.false_eq_true, if_false, h, decide_false, Bool.not_false, Bool.or_true,
        if_true, sub_zero]
      have h₁ := Int.emod_add_mul_ediv x M
      have h₂ := Int.emod_nonneg x hM'.ne'
      have h₃ := Int.emod_lt_of_pos x hM'
      have h₄ : x % M ≠ 0 := fun e => h (Int.dvd_of_emod_eq_zero e)
      exact ((Int.ediv_emod_unique hM' (r := x % M - 1)).2
        ⟨by linarith, by omega, by omega⟩).1
  · simp

/-- The coarse cube of the cube in an octant. -/
theorem coarseCube_octantCube (hM : 0 < M) :
    coarseCube M (octantCube v o) = octantCube (coarseCube M v) (coarseOctant M v o) := by
  simp only [coarseCube, octantCube, coarseOctant]
  congr 1 <;> exact ediv_sub_octant hM _ _

/-- The face of an octant at a fine vertex has a coarse square over it exactly on a coarse plane,
and that is the face of the coarse octant. -/
theorem isSubsquare_octantFace_iff (hM : 0 < M) (s : Square) :
    IsSubsquare M s (octantFace v o p) ↔
      OnCoarse M v p ∧ s = octantFace (coarseCube M v) (coarseOctant M v o) p := by
  have hM' : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  obtain ⟨⟨a, b, c⟩, P⟩ := s
  cases p <;> cases P <;>
    simp only [IsSubsquare, octantFace, OnCoarse, coordinate, coarseCube, coarseOctant,
      Square.mk.injEq, Vertex.mk.injEq, ediv_sub_octant hM, reduceCtorEq, false_and, and_false,
      true_and, and_true]
  · constructor
    · rintro ⟨h₁, h₂, h₃⟩
      refine ⟨⟨c, h₃⟩, h₁.symm, h₂.symm, ?_⟩
      rw [h₃, Int.mul_ediv_cancel_left _ hM']
    · rintro ⟨h, h₁, h₂, h₃⟩
      exact ⟨h₁.symm, h₂.symm, by rw [h₃, Int.mul_ediv_cancel' h]⟩
  · constructor
    · rintro ⟨h₁, h₂, h₃⟩
      refine ⟨⟨b, h₃⟩, h₁.symm, ?_, h₂.symm⟩
      rw [h₃, Int.mul_ediv_cancel_left _ hM']
    · rintro ⟨h, h₁, h₂, h₃⟩
      exact ⟨h₁.symm, h₃.symm, by rw [h₂, Int.mul_ediv_cancel' h]⟩
  · constructor
    · rintro ⟨h₁, h₂, h₃⟩
      refine ⟨⟨a, h₃⟩, ?_, h₁.symm, h₂.symm⟩
      rw [h₃, Int.mul_ediv_cancel_left _ hM']
    · rintro ⟨h, h₁, h₂, h₃⟩
      exact ⟨h₂.symm, h₃.symm, by rw [h₁, Int.mul_ediv_cancel' h]⟩

/-- **Exposure at a fine vertex** is exposure of the coarse octant on a coarse plane. -/
theorem isExposed_refine_iff {S S' : Set Square} (hM : 0 < M)
    (hS : ∀ s', s' ∈ S' ↔ ∃ s ∈ S, IsSubsquare M s s') :
    IsExposed S' v o p ↔
      OnCoarse M v p ∧ IsExposed S (coarseCube M v) (coarseOctant M v o) p := by
  simp only [IsExposed, hS, isSubsquare_octantFace_iff hM]
  exact ⟨fun ⟨_, h, h', e⟩ => ⟨h', e ▸ h⟩, fun ⟨h, h'⟩ => ⟨_, h', h, rfl⟩⟩

/-- Octants in one sector of the fine vertex lie over octants in one sector of the coarse one. -/
theorem SameSector.coarseOctant {S S' : Set Square} (hM : 0 < M)
    (hS : ∀ s', s' ∈ S' ↔ ∃ s ∈ S, IsSubsquare M s s') {o o' : Octant}
    (h : SameSector S' v o o') :
    SameSector S (coarseCube M v) (Lattice.coarseOctant M v o) (Lattice.coarseOctant M v o') := by
  induction h with
  | refl => exact .refl
  | @tail a b _ hab ih =>
    obtain ⟨q, hq, rfl⟩ := hab
    by_cases hon : OnCoarse M v q
    · rw [coarseOctant_flip_of_on hon]
      exact ih.trans (SameSector.flip fun he => hq ((isExposed_refine_iff hM hS).2 ⟨hon, he⟩))
    · rwa [coarseOctant_flip_of_not_on hon]

/-- **Refining keeps acuteness.** -/
theorem IsAcuteAt.refine {S S' : Set Square} (hM : 0 < M)
    (hS : ∀ s', s' ∈ S' ↔ ∃ s ∈ S, IsSubsquare M s s') (h : IsAcuteAt S (coarseCube M v)) :
    IsAcuteAt S' v := fun o o' p hs he he' => by
  rw [isExposed_refine_iff hM hS] at he he'
  have := h _ _ p (hs.coarseOctant hM hS) he.2 he'.2
  rwa [side_coarseOctant_of_on he.1, side_coarseOctant_of_on he.1] at this

/-- On the axis of a flip an octant agrees with another or with its flip. -/
theorem Octant.side_eq_or (o o' : Octant) (p : Plane) :
    o'.side p = o.side p ∨ (o'.flip p).side p = o.side p := by
  cases h : o'.side p <;> cases h' : o.side p <;> simp [h]

/-- **Where nothing at the vertex depends on one axis the negative faces of each sector are chained
by edges**, round the edge on that axis. -/
theorem isNegConnectedAt_of_invariant {sheets : Set Square} {neg : Square → Bool} {a : Plane}
    (hfree : ∀ o, ¬IsExposed sheets v o a)
    (hexp : ∀ o q, IsExposed sheets v (o.flip a) q ↔ IsExposed sheets v o q)
    (hneg : ∀ o q, IsNegFace sheets neg v o q → IsNegFace sheets neg v (o.flip a) q) :
    IsNegConnectedAt sheets neg v := by
  intro o o' p p' hs hp hp'
  have hpa : p ≠ a := fun e => hfree o (e ▸ hp.1)
  have hpa' : p' ≠ a := fun e => hfree o' (e ▸ hp'.1)
  have comm : ∀ (x : Octant) (q r : Plane), (x.flip q).flip r = (x.flip r).flip q := fun x q r => by
    cases q <;> cases r <;> rfl
  -- the path, projected to the side of `o`
  have proj : ∀ x, SameSector sheets v o x → ∀ y, (y = x ∨ y = x.flip a) →
      y.side a = o.side a → Relation.ReflTransGen (IsEdgeStep sheets v a) o y := by
    intro x hx
    induction hx with
    | refl =>
      rintro y (rfl | rfl) hy
      · exact .refl
      · simp at hy
    | @tail u x _ hux ih =>
      obtain ⟨q, hq, rfl⟩ := hux
      intro y hy hside
      by_cases hqa : q = a
      · subst hqa
        exact ih y (by rcases hy with rfl | rfl <;> simp) hside
      · rcases hy with rfl | rfl
        · exact (ih u (.inl rfl) (by rw [← hside, Octant.side_flip_of_ne _ (Ne.symm hqa)])).tail
            ⟨q, hqa, hq, rfl⟩
        · refine (ih (u.flip a) (.inr rfl) ?_).tail
            ⟨q, hqa, fun he => hq ((hexp u q).1 he), comm u q a⟩
          rw [← hside, comm, Octant.side_flip_of_ne _ (Ne.symm hqa)]
  rcases Octant.side_eq_or o o' a with ha | ha
  · exact .single ⟨hp', a, hpa, hpa', proj o' hs o' (.inl rfl) ha⟩
  · have hp'' := hneg o' p' hp'
    obtain ⟨r, hra, hrp⟩ : ∃ r, a ≠ r ∧ r ≠ p' := by
      cases a <;> cases p' <;>
        first | exact absurd rfl hpa' | exact ⟨.xy, by decide, by decide⟩ |
          exact ⟨.xz, by decide, by decide⟩ | exact ⟨.yz, by decide, by decide⟩
    have h₁ : EdgeJoinedAt sheets neg v (o, p) (o'.flip a, p') :=
      ⟨hp'', a, hpa, hpa', proj o' hs _ (.inr rfl) ha⟩
    have h₂ : EdgeJoinedAt sheets neg v (o'.flip a, p') (o', p') :=
      ⟨hp', r, hrp.symm, hrp.symm, .single ⟨a, hra, hfree _, by simp⟩⟩
    exact (Relation.ReflTransGen.single h₁).tail h₂

/-- The negative faces at a fine vertex are those of the coarse octants on coarse planes. -/
theorem isNegFace_refine_iff {S S' : Set Square} {neg neg' : Square → Bool} (hM : 0 < M)
    (hS : ∀ s', s' ∈ S' ↔ ∃ s ∈ S, IsSubsquare M s s')
    (hneg : ∀ s ∈ S, ∀ s', IsSubsquare M s s' → neg' s' = neg s) :
    IsNegFace S' neg' v o p ↔
      OnCoarse M v p ∧ IsNegFace S neg (coarseCube M v) (coarseOctant M v o) p := by
  unfold IsNegFace
  rw [isExposed_refine_iff hM hS]
  constructor
  · rintro ⟨⟨hon, he⟩, hn⟩
    refine ⟨hon, he, ?_⟩
    rw [← hneg _ he _ ((isSubsquare_octantFace_iff hM _).2 ⟨hon, rfl⟩), hn,
      side_coarseOctant_of_on hon]
  · rintro ⟨hon, he, hn⟩
    refine ⟨⟨hon, he⟩, ?_⟩
    rw [hneg _ he _ ((isSubsquare_octantFace_iff hM _).2 ⟨hon, rfl⟩), hn,
      side_coarseOctant_of_on hon]

/-- **Refining keeps the negative faces of sectors chained.** -/
theorem IsNegConnectedAt.refine {S S' : Set Square} {neg neg' : Square → Bool} (hM : 0 < M)
    (hS : ∀ s', s' ∈ S' ↔ ∃ s ∈ S, IsSubsquare M s s')
    (hneg : ∀ s ∈ S, ∀ s', IsSubsquare M s s' → neg' s' = neg s)
    (h : IsNegConnectedAt S neg (coarseCube M v)) : IsNegConnectedAt S' neg' v := by
  by_cases hall : ∀ q, OnCoarse M v q
  · have hid : ∀ o, Lattice.coarseOctant M v o = o := fun o => by
      simp [Lattice.coarseOctant, show (M : ℤ) ∣ v.x from hall .yz,
        show (M : ℤ) ∣ v.y from hall .xz, show (M : ℤ) ∣ v.z from hall .xy]
    have hn : ∀ o q, IsNegFace S' neg' v o q ↔ IsNegFace S neg (coarseCube M v) o q :=
      fun o q => by
        rw [isNegFace_refine_iff hM hS hneg, hid]
        exact and_iff_right (hall q)
    have he : ∀ o q, IsExposed S' v o q ↔ IsExposed S (coarseCube M v) o q := fun o q => by
      rw [isExposed_refine_iff hM hS, hid]
      exact and_iff_right (hall q)
    intro o o' p p' hs hp hp'
    have hs' := hs.coarseOctant hM hS
    rw [hid, hid] at hs'
    refine Relation.ReflTransGen.mono (fun x y hxy => ?_) _ _
      (h _ _ _ _ hs' ((hn o p).1 hp) ((hn o' p').1 hp'))
    obtain ⟨hy, r, hx, hy', hpath⟩ := hxy
    exact ⟨(hn _ _).2 hy, r, hx, hy', Relation.ReflTransGen.mono
      (fun u w ⟨q, hqr, hq, e⟩ => ⟨q, hqr, fun h' => hq ((he u q).1 h'), e⟩) _ _ hpath⟩
  · obtain ⟨a, ha⟩ := not_forall.1 hall
    refine isNegConnectedAt_of_invariant
      (fun o he => ha ((isExposed_refine_iff hM hS).1 he).1) (fun o q => ?_) fun o q hn => ?_
    · rw [isExposed_refine_iff hM hS, isExposed_refine_iff hM hS,
        coarseOctant_flip_of_not_on ha]
    · rw [isNegFace_refine_iff hM hS hneg] at hn ⊢
      rwa [coarseOctant_flip_of_not_on ha]

/-- **Refining keeps regularity.** -/
theorem Layout.IsRegular.refine {L L' : Layout} (h : L.IsRegular) (hM : 0 < M)
    (hS : ∀ s', s' ∈ L'.sheets ↔ ∃ s ∈ L.sheets, IsSubsquare M s s')
    (hneg : ∀ s ∈ L.sheets, ∀ s', IsSubsquare M s s' → L'.neg s' = L.neg s) :
    L'.IsRegular where
  acute v := (h.acute _).refine hM hS
  negFaces v := (h.negFaces _).refine hM hS hneg
  posFaces v := (h.posFaces _).refine hM hS fun s hs s' hsub => by simp only [hneg s hs s' hsub]

end FloerLinks.Lattice
