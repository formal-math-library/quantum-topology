/-
Generators after a slide, seen on the old map.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.Tuples

/-!
# Generators after a slide, seen on the old map

If the points on the parallel are moved to the circle along alpha edges, the generators after a
slide become sets of crossings of the old map.  Their differences are kept, and the first generators
of the pairs are determined by these sets.

## Main results

* `FurtherProofs.BorderedSlides.Differ.image_crossDart`: differences.
* `FurtherProofs.BorderedSlides.eq_of_image_crossDart`: the first generators.
-/

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap

noncomputable section

namespace FurtherProofs.BorderedSlides

variable {M : SquareMap} {t e : M.Dart} {ι κ : Type} {C : Curves M ι κ}
  (h : (bare M).CanSlide t e)

/-- Old darts on the old map. -/
@[simp]
theorem crossDart_oldDart (x : M.Dart) : crossDart h (oldDart h x) = x := rfl

/-- New darts on the old map. -/
@[simp]
theorem crossDart_newDart_false (x : M.side e) : crossDart h (newDart h x false) = x := rfl

/-- New darts on the old map. -/
@[simp]
theorem crossDart_newDart_true (x : M.side e) : crossDart h (newDart h x true) = M.fB x := rfl

/-- Across the alpha axis. -/
theorem crossDart_fA : ∀ d, crossDart h ((slid h).fA d) = M.fA (crossDart h d) :=
  oldDart_or_newDart h (fun _ => rfl) <| by rintro x (_ | _) <;> simp [M.fA_fB]

/-- Across the beta axis. -/
theorem crossDart_fB : ∀ d, crossDart h ((slid h).fB d) = M.fB (crossDart h d) :=
  oldDart_or_newDart h (fun _ => rfl) <| by rintro x (_ | _) <;> simp

/-- The alpha curves stay. -/
theorem alpha_crossDart (C : Curves M ι κ) :
    ∀ d, C.alpha (crossDart h d) = (slidCurves h C).alpha d :=
  oldDart_or_newDart h (fun _ => rfl) <| by
    rintro x (_ | _)
    exacts [rfl, C.alpha_fB x]

/-- The two generators of a pair are the same on the old map. -/
@[simp]
theorem crossDart_swapDart : ∀ d, crossDart h (swapDart h d) = crossDart h d :=
  dart_cases h (fun x => ⟨by rintro (_ | _) <;> simp, by simp, by simp⟩) fun x hx hx' => by
    rw [swapDart_of_notMem h hx hx']

/-- The two generators of a pair are the same on the old map. -/
theorem image_crossDart_swapDart (F : Set (slid h).Dart) :
    crossDart h '' (swapDart h '' F) = crossDart h '' F := by
  rw [Set.image_image]
  exact Set.image_congr fun d _ => crossDart_swapDart h d

/-- The old generators on the old map. -/
theorem image_crossDart_oldDart (X : Set M.Dart) : crossDart h '' (oldDart h '' X) = X := by
  rw [Set.image_image]
  exact Set.image_id X

/-- The quadrants at a crossing stay different. -/
theorem AtCrossing.eq_of_crossDart {x y : (slid h).Dart} (hxy : AtCrossing x y)
    (he : crossDart h x = crossDart h y) : x = y := by
  rcases hxy with rfl | rfl | rfl | rfl
  · rfl
  · rw [crossDart_fA] at he
    exact absurd he.symm (fA_ne _)
  · rw [crossDart_fB] at he
    exact absurd he.symm (fB_ne _)
  · rw [crossDart_fA, crossDart_fB] at he
    exact absurd he.symm (fA_fB_ne _)

/-- The points of a generator stay different. -/
theorem IsTuple.injOn_crossDart {F : Set (slid h).Dart} (hF : IsTuple (slidCurves h C) F) :
    Set.InjOn (crossDart h) F := fun x hx y hy he => AtCrossing.eq_of_crossDart h
  (hF.alpha_unique x hx y hy (by rw [← alpha_crossDart, ← alpha_crossDart, he])) he

/-- The crossings on the old map. -/
theorem image_crossing (x : (slid h).Dart) :
    crossDart h '' crossing x = crossing (crossDart h x) := by
  ext d
  constructor
  · rintro ⟨y, rfl | rfl | rfl | rfl, rfl⟩
    exacts [.inl rfl, .inr (.inl (crossDart_fA h x)), .inr (.inr (.inl (crossDart_fB h x))),
      .inr (.inr (.inr (by rw [crossDart_fA, crossDart_fB])))]
  · rintro (rfl | rfl | rfl | rfl)
    exacts [⟨_, .inl rfl, rfl⟩, ⟨_, .inr (.inl rfl), crossDart_fA h x⟩,
      ⟨_, .inr (.inr (.inl rfl)), crossDart_fB h x⟩,
      ⟨_, .inr (.inr (.inr rfl)), by rw [crossDart_fA, crossDart_fB]⟩]

/-- **Differences of generators** are kept on the old map. -/
theorem Differ.image_crossDart {X Y : Set (slid h).Dart} {p q : List (slid h).Dart}
    (hXY : Differ X Y p q) (hX : IsTuple (slidCurves h C) X) (hY : IsTuple (slidCurves h C) Y) :
    Differ (crossDart h '' X) (crossDart h '' Y) (p.map (crossDart h)) (q.map (crossDart h)) := by
  classical
  have := Fintype.ofFinite (slid h).Dart
  intro d
  set S : Finset (slid h).Dart := Finset.univ.filter fun x => crossDart h x = d
  have hsum : ∀ T : Set (slid h).Dart, Set.InjOn (crossDart h) T →
      ∑ x ∈ S, T.indicator (1 : (slid h).Dart → ℤ) x = (crossDart h '' T).indicator 1 d := by
    intro T hT
    by_cases hd : d ∈ crossDart h '' T
    · obtain ⟨x, hx, rfl⟩ := id hd
      rw [Set.indicator_of_mem hd, Finset.sum_eq_single x (fun y hy hyx => ?_) fun hxS => ?_,
        Set.indicator_of_mem hx]
      · rfl
      · exact Set.indicator_of_notMem (fun hyT => hyx (hT hyT hx (Finset.mem_filter.1 hy).2)) _
      · exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ x, rfl⟩ : x ∈ S) hxS
    · rw [Set.indicator_of_notMem hd]
      exact Finset.sum_eq_zero fun y hy => Set.indicator_of_notMem
        (fun hyT => hd ⟨y, hyT, (Finset.mem_filter.1 hy).2⟩) _
  have hpts : ∀ p : List (slid h).Dart, ∑ x ∈ S, pts p x = pts (p.map (crossDart h)) d := by
    intro p
    induction p with
    | nil => simp
    | cons x p ih =>
      simp only [pts_cons, List.map_cons, Finset.sum_add_distrib, ih]
      rw [hsum _ fun y hy z hz he => AtCrossing.eq_of_crossDart h ?_ he, image_crossing]
      show z ∈ crossing y
      rwa [crossing_eq hy]
  rw [← hsum X (hX.injOn_crossDart h), ← hsum Y (hY.injOn_crossDart h), ← hpts, ← hpts,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => hXY x

/-- **The first generators of the pairs** are determined by their crossings on the old map. -/
theorem eq_of_image_crossDart {F G : Set (slid h).Dart} (hF : IsTuple (slidCurves h C) F)
    (hG : IsTuple (slidCurves h C) G) (hF₁ : IsFirst h F) (hG₁ : IsFirst h G)
    (hFG : crossDart h '' F = crossDart h '' G) : F = G := by
  obtain ⟨i, j, hij, hp⟩ := hF₁
  obtain ⟨i', j', hij', hp'⟩ := hG₁
  have he : ∀ x : M.side e, C.beta x = C.beta e := fun x => beta_of_mem_side C x.2
  -- the points on the circle
  have key : ∀ {G : Set (slid h).Dart} {i j}, IsTuple (slidCurves h C) G → HasPoints h G i j →
      ∀ l < circleLength e, (circleDart e l : M.Dart) ∈ crossDart h '' G → l = i ∨ l = j := by
    rintro G i j hG hp l hl ⟨g, hg, hgl⟩
    refine oldDart_or_newDart h (p := fun g => g ∈ G → crossDart h g = circleDart e l →
      l = i ∨ l = j) (fun x hx hxl => .inr ?_) ?_ g hg hgl
    · obtain rfl : x = circleDart e l := hxl
      exact eq_of_atCrossing hl hp.lt₂ ((atCrossing_oldDart h).1
        (hG.beta_unique _ hx _ hp.mem₂ ((he _).trans (he _).symm)))
    · rintro x (_ | _) hx hxl
      · obtain rfl : x = circleDart e l := Subtype.ext hxl
        exact .inl (eq_of_atCrossing hl hp.lt₁
          (AtCrossing.of_newDart h (hG.beta_unique _ hx _ hp.mem₁ rfl)))
      · exact absurd (circleDart e l).2 (hxl ▸ fB_notMem_side x.2)
  have hi : i = i' ∧ j = j' := by
    have h1 := key hG hp' i hp.lt₁ (hFG ▸ ⟨_, hF.fB_mem _ hp.mem₁, rfl⟩)
    have h2 := key hG hp' j hp.lt₂ (hFG ▸ ⟨_, hp.mem₂, rfl⟩)
    omega
  obtain ⟨rfl, rfl⟩ := hi
  have hsub : ∀ {F G : Set (slid h).Dart}, IsTuple (slidCurves h C) F →
      IsTuple (slidCurves h C) G → HasPoints h F i j → HasPoints h G i j →
      crossDart h '' F = crossDart h '' G → F ⊆ G := by
    intro F G hF hG hp hp' hFG
    refine oldDart_or_newDart h (fun x hx => ?_) fun x k hx =>
      hG.crossing_subset hp'.mem₁ (hF.beta_unique _ hp.mem₁ _ hx rfl)
    by_cases hxe : C.beta x = C.beta e
    · exact hG.crossing_subset hp'.mem₂ (hF.beta_unique _ hp.mem₂ _ hx ((he _).trans hxe.symm))
    obtain ⟨g, hg, hgx⟩ : x ∈ crossDart h '' G := hFG ▸ ⟨_, hx, rfl⟩
    refine oldDart_or_newDart h (p := fun g => g ∈ G → crossDart h g = x → oldDart h x ∈ G)
      (fun y hy hyx => ?_) ?_ g hg hgx
    · rwa [← hyx]
    · rintro y (_ | _) - rfl
      exacts [absurd (he y) hxe, absurd ((C.beta_fB y).trans (he y)) hxe]
  exact (hsub hF hG hp hp' hFG).antisymm (hsub hG hF hp' hp hFG.symm)

end FurtherProofs.BorderedSlides
