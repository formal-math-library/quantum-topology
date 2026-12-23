/-
Surfaces with the same list lie in the same stratum.
-/
import Canon.Lemmas.JacobiGroup.CircleOrder
import Canon.Lemmas.FurtherNotions.SurfaceStrata.Arcs
import Canon.Lemmas.FurtherNotions.SurfaceStrata.Matching
import Canon.Lemmas.FurtherNotions.SurfaceStrata.PieceHomeo
import Canon.Lemmas.FurtherNotions.SurfaceStrata.Transport

/-!
# Surfaces with the same list

Two surfaces that one list presents have the same components, with the special points on their
boundary circles in the same cyclic order.  So there is a homeomorphism between them that carries
the special points, the labels and the cuts of the one to those of the other.

## Main results

* `FurtherNotions.SurfaceStrata.exists_rimHomeo`: boundary circles with the same word.
* `FurtherNotions.SurfaceStrata.corresponds_of_items_eq`: components with the same items.
* `FurtherNotions.SurfaceStrata.Presents.sameStratum`: the surfaces lie in the same stratum.
-/

open ComplementaryLemmas ComplementaryLemmas.GluingStage ChainFactorization Filter Function Set Topology

noncomputable section

namespace FurtherNotions.SurfaceStrata

section Labels

variable {L : Type*} {F G : Circle → L} {P : Set Circle}

/-- Two labels of a circle agree where both are constant near a point if they agree just after
finitely many points, at least one, and are constant near all others. -/
theorem eq_of_after (hP : P.Finite) (h0 : P.Nonempty) (h : ∀ p ∈ P, ∃ l, After F p l ∧ After G p l)
    (hF : ∀ η ∉ P, ∀ᶠ ξ in 𝓝 η, F ξ = F η) (hG : ∀ η ∉ P, ∀ᶠ ξ in 𝓝 η, G ξ = G η) {η : Circle}
    (hFη : ∀ᶠ ξ in 𝓝 η, F ξ = F η) (hGη : ∀ᶠ ξ in 𝓝 η, G ξ = G η) : F η = G η := by
  obtain ⟨p, hp, hmin⟩ := exists_min_image P (Circle.angleDiff · η) hP h0
  obtain ⟨l, hl, hl'⟩ := h p hp
  by_cases hpη : p = η
  · subst hpη
    exact ((before_and_after hFη).2.unique hl).trans ((before_and_after hGη).2.unique hl').symm
  have h1 : Circle.angleDiff p p < Circle.angleDiff p η :=
    (Circle.angleDiff_self p).trans_lt (Circle.angleDiff_pos hpη)
  have h2 (ξ) (h2 : Circle.angleDiff p p < Circle.angleDiff p ξ)
      (h3 : Circle.angleDiff p ξ < Circle.angleDiff p η) : ξ ∉ P := fun hξ => by
    have := hmin ξ hξ
    linarith [Circle.angleDiff_self p, Circle.angleDiff_add_of_le h3.le]
  exact (eq_of_arc h1 (fun ξ h3 h4 => ⟨_, before_and_after (hF ξ (h2 ξ h3 h4))⟩) hl
    (before_and_after hFη).1).symm.trans (eq_of_arc h1 (fun ξ h3 h4 =>
      ⟨_, before_and_after (hG ξ (h2 ξ h3 h4))⟩) hl' (before_and_after hGη).1)

end Labels

variable {L : Type*} {α β : OpenClosedBoundary L} {S T : BorderedNodalSurface α β}
  {l : CellList α β}

section Rims

variable {slot : Special S → ℕ} {slot' : Special T → ℕ} {brane : Fin S.holes → Circle → L}
  {brane' : Fin T.holes → Circle → L} {i : Fin S.holes} {j : Fin T.holes} {ζ ζ' : Circle}
  {u : List (Special S)} {u' : List (Special T)}

/-- **Boundary circles with the same word** have a homeomorphism that keeps the orientation, the
special points and the labels. -/
theorem exists_rimHomeo (hi : i ∉ range S.closedOut) (hj : j ∉ range T.closedOut)
    (hS : ∀ ζ, After (fun η => S.label (i, η)) ζ (brane i ζ))
    (hT : ∀ ζ, After (fun η => T.label (j, η)) ζ (brane' j ζ)) (h : IsRim S i ζ u)
    (h' : IsRim T j ζ' u') (hu : u.map (letter S slot brane) = u'.map (letter T slot' brane'))
    (hb : brane i ζ = brane' j ζ') (h0 : (u.map fun s => (place S s).2).head? = some ζ ↔
      (u'.map fun s => (place T s).2).head? = some ζ') (hs : Injective slot') :
    ∃ ψ : Circle ≃ₜ Circle, IsIncreasing ψ ∧ ψ ζ = ζ' ∧
      (∀ s t, slot s = slot' t → (place S s).1 = i → place T t = (j, ψ (place S s).2)) ∧
      ∀ η, (i, η) ∉ range (place S) → T.label (j, ψ η) = S.label (i, η) := by
  have hlen : u.length = u'.length := by simpa using congrArg List.length hu
  obtain ⟨ψ, hψ, hζ, hp⟩ := exists_isIncreasing (p := u.map fun s => (place S s).2)
    (p' := u'.map fun s => (place T s).2) (by simpa using hlen) (List.pairwise_map.2 h.1)
    (List.pairwise_map.2 h'.1) h0
  have key (s) (hs' : (place S s).1 = i) : ∃ t, slot' t = slot s ∧
      brane' j (place T t).2 = brane i (place S s).2 ∧ place T t = (j, ψ (place S s).2) := by
    obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 ((h.2 s).2 hs')
    have hn' : n < u'.length := hlen ▸ hn
    have h1 := List.getElem_of_eq hu (by simpa using hn : n < (u.map _).length)
    have h2 := List.getElem_of_eq hp (by simpa using hn : n < ((u.map _).map _).length)
    have h3 := (h'.2 _).1 (List.getElem_mem hn')
    simp only [List.getElem_map, letter, Prod.mk.injEq, Option.some.injEq, h3, hs'] at h1 h2
    exact ⟨u'[n], h1.1.symm, h1.2.symm, Prod.ext h3 h2.symm⟩
  refine ⟨ψ, hψ, hζ, fun s t hst hs' => ?_, fun η hη => ?_⟩
  · obtain ⟨t', h1, -, h2⟩ := key s hs'
    rwa [hs (hst.symm.trans h1.symm)]
  have hT' (η) (h1 : (i, η) ∉ range (place S)) :
      ∀ᶠ ξ in 𝓝 η, T.label (j, ψ ξ) = T.label (j, ψ η) := by
    refine ψ.continuous.continuousAt.eventually (T.label_locallyConstant j (ψ η) hj ?_)
    rintro ⟨t, ht⟩
    have h2 : ψ η ∈ u'.map fun s => (place T s).2 :=
      List.mem_map.2 ⟨t, (h'.2 t).2 (congrArg Prod.fst ht), congrArg Prod.snd ht⟩
    rw [← hp, List.mem_map_of_injective ψ.injective] at h2
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h2
    exact h1 ⟨s, Prod.ext ((h.2 s).1 hs) rfl⟩
  refine (eq_of_after (F := fun η => S.label (i, η)) (G := fun η => T.label (j, ψ η))
    (P := insert ζ (Prod.mk i ⁻¹' range (place S)))
    (((finite_range _).preimage (Prod.mk_right_injective i).injOn).insert ζ) (insert_nonempty _ _)
    ?_ (fun η hη => S.label_locallyConstant i η hi fun h => hη (.inr h))
    (fun η hη => hT' η fun h => hη (.inr h)) (S.label_locallyConstant i η hi hη) (hT' η hη)).symm
  intro p hp'
  have h1 : brane' j (ψ p) = brane i p := by
    obtain rfl | ⟨s, hs⟩ := hp'
    · rw [hζ, hb]
    · obtain ⟨t, -, h1, h2⟩ := key s (congrArg Prod.fst hs)
      rwa [h2, hs] at h1
  exact ⟨_, hS p, h1 ▸ .comp (F := fun η => T.label (j, η)) hψ (hT _)⟩

end Rims

/-- A homeomorphism of boundary circles that keeps everything on them. -/
structure Carries (R : Reading S l) (R' : Reading T l) (m : Fin S.holes) (k : Fin T.holes)
    (ψ : Circle ≃ₜ Circle) : Prop where
  isIncreasing : ¬ S.IsExceptionalAnnulus m → IsIncreasing ψ
  closed : ∀ c, S.closedOut c = m → T.closedOut c = k ∧ T.closedMark c = ψ (S.closedMark c)
  place_eq : ∀ s t, R.slot s = R'.slot t → (place S s).1 = m → place T t = (k, ψ (place S s).2)
  label : m ∉ range S.closedOut → ∀ η, (m, η) ∉ range (place S) →
    T.label (k, ψ η) = S.label (m, η)

/-- The components of two holes are homeomorphic with everything on them. -/
def Corresponds (R : Reading S l) (R' : Reading T l) (i : Fin S.holes) (j : Fin T.holes) : Prop :=
  ∃ Φ Ψ, PieceMap False (piece S.coords i) (piece T.coords j) Φ Ψ ∧
    ∀ m, S.coords.point m ∈ connectedComponent (S.coords.point i) →
      (∃ k ψ, Carries R R' m k ψ ∧
        ∀ ζ, Φ (S.coords.boundaryParam m ζ) = T.coords.boundaryParam k (ψ ζ)) ∧
      ∀ c, S.closedOut c = m → Φ '' cut S c = cut T c

section Components

variable {R : Reading S l} {R' : Reading T l} {i : Fin S.holes} {j : Fin T.holes}
  {ψ : Circle ≃ₜ Circle}

theorem Carries.corresponds_of_disc (h : Carries R R' i j ψ) (hi : i ∉ range S.closedOut)
    (h1 : BoundsDisc S.coords i) (h2 : BoundsDisc T.coords j) : Corresponds R R' i j := by
  have := S.compactSpace
  have := T.compactSpace
  obtain ⟨Φ, Ψ, f, hf⟩ := exists_discHomeo h1 h2 ψ
  refine ⟨Φ, Ψ, f, fun m hm => ?_⟩
  obtain rfl := h1.2 m hm
  exact ⟨⟨j, ψ, h, hf⟩, fun c hc => (hi ⟨c, hc⟩).elim⟩

theorem Carries.corresponds_of_annulus (h : Carries R R' i j ψ) (hi : i ∉ range S.closedOut)
    {c ζ ζ'} (h1 : IsCutEnd S c i ζ) (h2 : IsCutEnd T c j ζ') (hψ : IsIncreasing ψ)
    (hζ : ψ ζ = ζ') : Corresponds R R' i j := by
  obtain ⟨Φ, Ψ, ψ', f, hψ', hmark, hf, hf', hcut⟩ := exists_cutHomeo h1 h2 hψ hζ
  refine ⟨Φ, Ψ, f, fun m hm => ?_⟩
  obtain rfl | rfl := (h1.1 m).1 hm
  · exact ⟨⟨j, ψ, h, hf⟩, fun c hc => (hi ⟨c, hc⟩).elim⟩
  · refine ⟨⟨T.closedOut c, ψ', ⟨fun _ => hψ', fun c' hc => ?_,
      fun s t _ hs => (S.special_not_closed s ⟨c, hs.symm⟩).elim, fun h => (h ⟨c, rfl⟩).elim⟩, hf'⟩,
      fun c' hc => ?_⟩
    all_goals obtain rfl := S.closedOut.injective hc
    exacts [⟨rfl, hmark.symm⟩, hcut]

/-- **Components with the same items** are homeomorphic with everything on them. -/
theorem corresponds_of_items_eq (hi : i ∈ R.hole) (hj : j ∈ R'.hole) (h : R.items i = R'.items j) :
    Corresponds R R' i j := by
  have h1 := R.describes i hi
  have h2 := R'.describes j hj
  have hi' := h1.notMem_closedOut
  have hj' := h2.notMem_closedOut
  have rim {ζ ζ' u u'} (h3 : IsRim S i ζ u) (h4 : IsRim T j ζ' u')
      (hu : u.map (letter S R.slot R.brane) = u'.map (letter T R'.slot R'.brane))
      (hb : R.brane i ζ = R'.brane j ζ') (h0 : (u.map fun s => (place S s).2).head? = some ζ ↔
        (u'.map fun s => (place T s).2).head? = some ζ') :
      ∃ ψ, Carries R R' i j ψ ∧ IsIncreasing ψ ∧ ψ ζ = ζ' := by
    obtain ⟨ψ, hψ, hζ, h5, h6⟩ := exists_rimHomeo hi' hj' (R.after i hi') (R'.after j hj') h3 h4 hu
      hb h0 R'.injective_slot
    exact ⟨ψ, ⟨fun _ => hψ, fun c hc => (hi' ⟨c, hc⟩).elim, h5, fun _ => h6⟩, hψ, hζ⟩
  rw [h] at h1
  generalize R'.items j = g at h1 h2
  cases h1 with
  | freeDisc h3 h4 =>
    generalize hg : [CellItem.freeDisc (R.brane i 1)] = g at h2
    cases h2 with
    | freeDisc h5 h6 =>
      obtain ⟨ψ, h7, -⟩ := rim h4 h6 rfl (by simpa using hg) (by simp)
      exact h7.corresponds_of_disc hi' h3 h5
    | _ => simp at hg
  | @disc _ ζ s w h3 h4 =>
    generalize hg : [CellItem.disc (List.map (letter S R.slot R.brane) (s :: w))] = g at h2
    cases h2 with
    | @disc _ ζ' s' w' h5 h6 =>
      have hu := CellItem.disc.inj (List.head_eq_of_cons_eq hg)
      have h7 := (h4.2 s).1 List.mem_cons_self
      have h8 := (h6.2 s').1 List.mem_cons_self
      have h9 : R.brane i (place S s).2 = R'.brane j (place T s').2 := by
        simpa [letter, h7, h8] using congrArg Prod.snd (List.head_eq_of_cons_eq hu)
      obtain ⟨ψ, h7, -⟩ := rim h4.of_head h6.of_head hu h9 (by simp)
      exact h7.corresponds_of_disc hi' h3 h5
    | _ => simp at hg
  | @annulus c _ ζ s w h3 h4 hs =>
    generalize hg : [CellItem.annulus c (List.map (letter S R.slot R.brane) (s :: w))] = g at h2
    cases h2 with
    | @annulus c' _ ζ' s' w' h5 h6 hs' =>
      obtain ⟨rfl, hu⟩ := CellItem.annulus.inj (List.head_eq_of_cons_eq hg)
      have h7 := (h4.2 s).1 List.mem_cons_self
      have h8 := (h6.2 s').1 List.mem_cons_self
      have h9 : R.brane i ζ = R'.brane j ζ' := by
        simpa [letter, h7, h8, hs, hs'] using congrArg Prod.snd (List.head_eq_of_cons_eq hu)
      obtain ⟨ψ, h7, h8, h9⟩ := rim h4 h6 hu h9 (by simp [hs, hs'])
      exact h7.corresponds_of_annulus hi' h3 h5 h8 h9
    | _ => simp at hg
  | @freeAnnulus c _ ζ w a b x h3 h4 hs hx =>
    generalize hg : [CellItem.annulus c ((a, some (R.brane i ζ)) ::
      w.map (letter S R.slot R.brane)), x, .disc [(b, some (R.brane i ζ))]] = g at h2
    cases h2 with
    | @freeAnnulus c' _ ζ' w' a' b' x' h5 h6 hs' hx' =>
      have h0 {U : BorderedNodalSurface α β} {k : Fin U.holes} {ξ v} (h : IsRim U k ξ v)
          (h' : (k, ξ) ∉ range (place U)) : (v.map fun s => (place U s).2).head? ≠ some ξ := by
        intro h1
        obtain ⟨s, hs, h2⟩ := List.mem_map.1 (List.mem_of_head? h1)
        exact h' ⟨s, Prod.ext ((h.2 s).1 hs) h2⟩
      simp only [List.cons.injEq, CellItem.annulus.injEq, Prod.mk.injEq, Option.some.injEq] at hg
      obtain ⟨⟨rfl, ⟨-, h9⟩, hu⟩, -⟩ := hg
      obtain ⟨ψ, h7, h8, h9⟩ := rim h4 h6 hu h9 (iff_of_false (h0 h4 hs) (h0 h6 hs'))
      exact h7.corresponds_of_annulus hi' h3 h5 h8 h9
    | _ => simp at hg
  | @exceptional _ k a b x h3 hk hk' hx =>
    generalize hg : [CellItem.disc [(a, some (R.brane i 1)), (b, some (R.brane k 1))], x] = g at h2
    cases h2 with
    | @exceptional _ k' a' b' x' h5 hl hl' hx' =>
      obtain ⟨Φ, Ψ, ψ₁, ψ₂, f1, f2, f3, f4, hf, hf'⟩ := exists_annulusHomeo hk.symm hl.symm h3.1
        h5.1 (mem_annulus_iff h3 hk hk') (mem_annulus_iff h5 hl hl')
      simp only [List.cons.injEq, CellItem.disc.injEq, Prod.mk.injEq, Option.some.injEq] at hg
      have key {m n} (hm : S.coords.point m ∈ connectedComponent (S.coords.point i))
          (hn : T.coords.point n ∈ connectedComponent (T.coords.point j))
          (hmn : R.brane m 1 = R'.brane n 1) (ψ) : Carries R R' m n ψ := by
        have h7 := h3.2.2 m hm
        have h8 := h5.2.2 n hn
        refine ⟨fun h => (h (isExceptionalAnnulus_of_mem h3 (connectedComponent_eq hm).symm)).elim,
          fun c hc => (h7.1 ⟨c, hc⟩).elim, fun s t _ hs => (h7.2 s hs).elim, fun _ η _ => ?_⟩
        rw [← eq_label_of_after h7.1 h7.2 (R.after m h7.1 1),
          ← eq_label_of_after h8.1 h8.2 (R'.after n h8.1 1), hmn]
      refine ⟨Φ, Ψ, ⟨f1, f2, f3, f4, False.elim⟩, fun m hm => ⟨?_, fun c hc =>
        ((h3.2.2 m hm).1 ⟨c, hc⟩).elim⟩⟩
      obtain rfl | rfl := (mem_annulus_iff h3 hk hk' m).1 hm
      · exact ⟨j, ψ₁, key hm mem_connectedComponent hg.1.1.2 _, hf⟩
      · exact ⟨k', ψ₂, key hm hl' hg.1.2.1.2 _, hf'⟩
    | _ => simp at hg

end Components

section Assemble

variable {X Y I : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  [ChartedSpace ℂ Y]

/-- **A homeomorphism from homeomorphisms of components.** -/
theorem pieceMap_of_components {r : X → I} {r' : Y → I} {P : Set X} {Q : Set Y} {Φ : I → X → Y}
    {Ψ : I → Y → X} (hr : ∀ x, ∀ y ∈ connectedComponent x, r y = r x)
    (hr' : ∀ x, ∀ y ∈ connectedComponent x, r' y = r' x)
    (h : ∀ i, PieceMap False (r ⁻¹' {i} ∩ P) (r' ⁻¹' {i} ∩ Q) (Φ i) (Ψ i)) :
    PieceMap False P Q (fun x => Φ (r x) x) fun y => Ψ (r' y) y := by
  have := ChartedSpace.locallyConnectedSpace ℂ X
  have := ChartedSpace.locallyConnectedSpace ℂ Y
  have h1 (x) (hx : x ∈ P) : r' (Φ (r x) x) = r x ∧ Φ (r x) x ∈ Q :=
    (h (r x)).bijOn.mapsTo ⟨rfl, hx⟩
  have h2 (y) (hy : y ∈ Q) : r (Ψ (r' y) y) = r' y ∧ Ψ (r' y) y ∈ P :=
    (h (r' y)).bijOn_symm.mapsTo ⟨rfl, hy⟩
  have hi : InvOn (fun y => Ψ (r' y) y) (fun x => Φ (r x) x) P Q := by
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · beta_reduce
      rw [(h1 x hx).1]
      exact (h (r x)).invOn.1 ⟨rfl, hx⟩
    · beta_reduce
      rw [(h2 y hy).1]
      exact (h (r' y)).invOn.2 ⟨rfl, hy⟩
  exact ⟨hi.bijOn (fun x hx => (h1 x hx).2) fun y hy => (h2 y hy).2, hi,
    continuousOn_of_components hr fun x hx => ((h (r x)).continuousOn x ⟨rfl, hx⟩).mono
      (inter_subset_inter_left _ (hr x)),
    continuousOn_of_components hr' fun y hy => ((h (r' y)).continuousOn_symm y ⟨rfl, hy⟩).mono
      (inter_subset_inter_left _ (hr' y)), False.elim⟩

variable [T2Space X] {m n : ℕ} {c : BoundaryCoordinates X m} {c' : BoundaryCoordinates Y n}

/-- A homeomorphism of surfaces permutes the boundary circles. -/
theorem bijective_of_boundaryParam {h : Prop} {Φ : X → Y} {Ψ : Y → X}
    (f : PieceMap h c.surface c'.surface Φ Ψ) {s : Fin m → Fin n} {ψ : Fin m → Circle ≃ₜ Circle}
    (hs : ∀ j ζ, Φ (c.boundaryParam j ζ) = c'.boundaryParam (s j) (ψ j ζ)) : Bijective s := by
  refine ⟨fun j j' hj => ?_, fun k => ?_⟩
  · refine (BorderedDisc.eq_of_boundaryParam_eq c (ζ := (ψ j).symm 1) (ξ := (ψ j').symm 1)
      (f.bijOn.injOn (boundaryParam_mem_surface _ _ _) (boundaryParam_mem_surface _ _ _) ?_)).1
    rw [hs, hs, hj, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  · have hy := boundaryParam_mem_surface c' k 1
    obtain ⟨i, ζ, h⟩ := BorderedDisc.exists_boundaryParam_eq c (f.bijOn_symm.mapsTo hy) fun h =>
      BorderedDisc.boundaryParam_notMem_interior c' k 1 (f.invOn.2 hy ▸ f.mapsTo_interior h)
    refine ⟨i, (BorderedDisc.eq_of_boundaryParam_eq c' (ζ := ψ i ζ) (ξ := 1) ?_).1⟩
    rw [← hs, h, f.invOn.2 hy]

end Assemble

/-- The chosen hole of the component of a point. -/
theorem Reading.exists_holeOf (R : Reading S l) : ∃ r : S.carrier → R.hole, ∀ x i,
    r x = i ↔ x ∈ connectedComponent (S.coords.point i) := by
  choose r hr hr' using R.existsUnique_hole
  refine ⟨fun x => ⟨r x, (hr x).1⟩, fun x i => ⟨?_, fun h => ?_⟩⟩
  · rintro rfl
    exact connectedComponent_eq (hr x).2 ▸ mem_connectedComponent
  · exact Subtype.ext (hr' x i ⟨i.2, connectedComponent_eq h ▸ mem_connectedComponent⟩).symm

/-- **Surfaces with the same list** lie in the same stratum. -/
theorem Presents.sameStratum (hS : Presents S l) (hT : Presents T l) : SameStratum S T := by
  obtain ⟨R⟩ := hS
  obtain ⟨R'⟩ := hT
  obtain ⟨κ, hκ⟩ := R.exists_equiv_hole R'
  obtain ⟨τ, hτ⟩ := R.exists_equiv_nodes R'
  obtain ⟨r, hr⟩ := R.exists_holeOf
  obtain ⟨r', hr'⟩ := R'.exists_holeOf
  have hc (x) (y) (hy : y ∈ connectedComponent x) : r y = r x :=
    (hr _ _).2 (connectedComponent_eq ((hr x _).1 rfl) ▸ hy)
  have hc' (x) (y) (hy : y ∈ connectedComponent x) : r' y = r' x :=
    (hr' _ _).2 (connectedComponent_eq ((hr' x _).1 rfl) ▸ hy)
  choose Φ Ψ f hf using fun i : R.hole =>
    corresponds_of_items_eq i.2 (κ i).2 (hκ i).symm
  have F : PieceMap False S.coords.surface T.coords.surface (fun x => Φ (r x) x)
      fun y => Ψ (κ.symm (r' y)) y := by
    refine pieceMap_of_components (r' := κ.symm ∘ r') hc
      (fun x y hy => congrArg κ.symm (hc' x y hy)) fun i => ?_
    rw [show r ⁻¹' {i} = connectedComponent (S.coords.point i) from ext fun x => hr x i,
      show κ.symm ∘ r' ⁻¹' {i} = connectedComponent (T.coords.point (κ i)) from
        ext fun y => κ.symm_apply_eq.trans (hr' y (κ i))]
    exact f i
  have hm (m) : S.coords.point m ∈ connectedComponent (S.coords.point (r (S.coords.point m))) :=
    (hr _ _).1 rfl
  choose s ψ hs hb using fun m => (hf (r (S.coords.point m)) m (hm m)).1
  have hbd (m ζ) : Φ (r (S.coords.boundaryParam m ζ)) (S.coords.boundaryParam m ζ) =
      T.coords.boundaryParam (s m) (ψ m ζ) := by
    rw [hc _ _ (disc_subset_connectedComponent S.coords m (boundaryParam_mem_disc _ m ζ))]
    exact hb m ζ
  have hplace (s₀ t) (h : R.slot s₀ = R'.slot t) :
      place T t = (s (place S s₀).1, ψ (place S s₀).1 (place S s₀).2) := (hs _).place_eq s₀ t h rfl
  refine ⟨_, _, .ofBijective s (bijective_of_boundaryParam F hbd), ψ, τ, F,
    fun m => (hs m).isIncreasing, hbd, fun k => ?_, fun c => ⟨((hs _).closed c rfl).1,
      ((hs _).closed c rfl).2, ?_⟩, fun o => hplace (.inl o) (.inl o) (R.slot_openIn R' o).symm,
    fun o => hplace (.inr (.inl o)) (.inr (.inl o)) (R.slot_openOut R' o).symm,
    fun p hp => (hs p.1).label hp p.2⟩
  · obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := (R.joins k).eq_or_eq (hτ k ▸ R'.joins (τ k))
    · exact .inl (Prod.ext (hplace _ _ h2) (hplace _ _ h1))
    · exact .inr (Prod.ext (hplace _ _ h1) (hplace _ _ h2))
  · refine Eq.trans (image_congr ?_) ((hf _ (S.closedOut c) (hm _)).2 c rfl)
    rintro _ ⟨G, ⟨⟨G', hG⟩, -⟩, t, ht, rfl⟩
    have h1 : (t : ℂ) ∈ ring := by
      change ‖(t : ℂ)‖ ∈ Icc (1 : ℝ) 2
      rwa [Complex.norm_of_nonneg (zero_le_one.trans ht.1)]
    exact congrArg (Φ · (G t)) (hc _ _ (hG.bijOn.mapsTo h1).1)

end FurtherNotions.SurfaceStrata
