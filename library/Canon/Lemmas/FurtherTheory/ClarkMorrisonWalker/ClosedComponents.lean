/-
The values of closed disoriented surfaces made of spheres.
-/
import Canon.Lemmas.ClarkMorrisonWalker.ClosedSpan
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.ComponentGenus

/-!
# Closed surfaces by their components

A closed surface vanishes, over every ring and for every unit `ω`, if one of its components has a
degree other than zero, whatever its seams.  If each component is, seams forgotten, a sphere with
one dot, the surface is a power of `ω`.  Both are proved by removing the closed seams one by one.

## Main results

* `ClarkMorrisonWalker.DisCob.ofSurface_eq_zero_of_component`
* `ClarkMorrisonWalker.DisCob.exists_ofSurface_eq_zpow_smul`
-/

noncomputable section

open scoped Classical

namespace ClarkMorrisonWalker

open CategoryTheory Sum DisorientedSurface

variable {R : Type} [CommRing R] {ω : Rˣ}
  (Y : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty)

/-- A closed surface without seams has no boundary pieces. -/
theorem isEmpty_boundaryPiece_closed [IsEmpty Y.Seam] :
    IsEmpty (BoundaryPiece DisorientedSmoothing.empty DisorientedSmoothing.empty Y.Seam) :=
  ⟨fun p => by
    rcases p with c | c | ⟨z, -⟩
    exacts [c.elim, c.elim, isEmptyElim z]⟩

/-- A closed surface without seams vanishes if one of its regions has a degree other than zero. -/
theorem ofSurface_eq_zero_of_region (g : ℕ)
    (Y : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty) [IsEmpty Y.Seam]
    (r₀ : Y.Region) (hg : Y.euler r₀ = 2 - 2 * (g : ℤ)) (hd : Y.dots r₀ + g ≠ 1) :
    (DisCob.ofSurface Y : (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶ _) = 0 := by
  have hP := isEmpty_boundaryPiece_closed Y
  induction g generalizing Y with
  | zero =>
    rcases Nat.lt_or_ge 1 (Y.dots r₀) with h | h
    · exact ofSurface_eq_zero_of_two_le_dots Y r₀ h
    · exact ofSurface_eq_zero_of_sphere Y r₀ (fun p => hP.elim p) (by simpa using hg) (by omega)
  | succ g ih =>
    have hlow : Y.euler r₀ + Nat.card {p // Y.regionOf p = r₀} < 2 := by
      rw [Nat.card_of_isEmpty, hg]
      push_cast
      omega
    have : IsEmpty ((lessHandle Y r₀ hlow).addDot r₀).Seam := inferInstanceAs (IsEmpty Y.Seam)
    rw [ofSurface_eq_handle Y r₀ hlow, ih ((lessHandle Y r₀ hlow).addDot r₀) r₀ ?_ ?_ hP, add_zero]
    · show Y.euler r₀ + (if r₀ = r₀ then 2 else 0) = _
      rw [if_pos rfl, hg]
      push_cast
      ring
    · show Y.dots r₀ + (if r₀ = r₀ then 1 else 0) + g ≠ 1
      rw [if_pos rfl]
      omega

/-- A fibre sum with one more on the point `a`. -/
theorem fiberSum_add_ite {α β M : Type*} [Finite α] [AddCommMonoid M] (e : α → M) (φ : α → β)
    (a : α) (m : M) (k : β) : fiberSum (fun x => e x + if x = a then m else 0) φ k =
      fiberSum e φ k + if φ a = k then m else 0 := by
  let _ : Fintype α := Fintype.ofFinite _
  simp only [fiberSum, finsum_eq_sum_of_fintype]
  have h : ∀ x, (if φ x = k then e x + (if x = a then m else 0) else 0) =
      (if φ x = k then e x else 0) + if x = a then (if φ a = k then m else 0) else 0 := fun x => by
    by_cases hx : x = a
    · subst hx
      split_ifs <;> simp
    · simp [hx]
  rw [Finset.sum_congr rfl fun x _ => h x, Finset.sum_add_distrib]
  simp

section removeSeam

variable {Y} (z : Y.Seam) {c : Y.Region} (hc : Y.compOf c = Y.seamComp z)

variable (c) in
/-- The component of a surface that holds a component of the surface without the seam `z`. -/
def seamlessComponent : ((removeSeam Y z).addDot c).Component → Y.Component :=
  Quot.map id fun _ _ ⟨w, h, h'⟩ => ⟨w.1, h, h'⟩

/-- Removing a closed seam adds two spheres' worth to the Euler characteristic of its component. -/
theorem fiberSum_euler_removeSeam (k : Y.Component) :
    fiberSum (fiberSum ((removeSeam Y z).addDot c).euler ((removeSeam Y z).addDot c).compOf)
        (seamlessComponent z c) k =
      fiberSum Y.euler Y.compOf k + if Y.seamComp z = k then 2 else 0 := by
  refine (fiberSum_fiberSum _ _ _ k).trans ?_
  refine (fiberSum_add_ite (fun r => Y.euler r + if r = fringeSide Y z then 1 else 0) Y.compOf
    (backSide Y z) (1 : ℤ) k).trans ?_
  rw [fiberSum_add_ite, Y.compOf_side, Y.compOf_side]
  split_ifs <;> ring

include hc in
/-- The dots on the component of a seam after it is removed, with one dot more. -/
theorem fiberSum_dots_removeSeam (k : Y.Component) :
    fiberSum ((removeSeam Y z).addDot c).dotsOn (seamlessComponent z c) k =
      Y.dotsOn k + if Y.seamComp z = k then 1 else 0 := by
  refine (fiberSum_fiberSum _ _ _ k).trans ?_
  refine (fiberSum_add_ite Y.dots Y.compOf c 1 k).trans ?_
  rw [hc]
  rfl

end removeSeam

/-- **A closed surface vanishes if one of its components has a degree other than zero**, whatever
its seams. -/
theorem DisCob.ofSurface_eq_zero_of_component (k : Y.Component)
    (h : fiberSum Y.euler Y.compOf k ≠ 2 * (Y.dotsOn k : ℤ)) :
    (ofSurface Y : (of DisorientedSmoothing.empty : DisCob R ω) ⟶ _) = 0 := by
  induction hn : Nat.card Y.Seam generalizing Y with
  | zero =>
    have : IsEmpty Y.Seam :=
      (Nat.card_eq_zero.1 hn).resolve_right (not_infinite_iff_finite.2 inferInstance)
    have := isEmpty_boundaryPiece_closed Y
    obtain ⟨r₀, rfl⟩ := Quot.exists_rep k
    have inj : Function.Injective Y.compOf := fun r r' e =>
      congrArg (Quot.lift id fun a b (h : Y.Adjacent a b) => isEmptyElim h.choose) e
    have one {M : Type} [AddCommMonoid M] (e : Y.Region → M) :
        fiberSum e Y.compOf (Y.compOf r₀) = e r₀ :=
      (finsum_eq_single _ r₀ fun r hr => if_neg fun e => hr (inj e)).trans (if_pos rfl)
    obtain ⟨g, hg⟩ := Y.exists_genus_closedSeams r₀
    rw [Nat.card_of_isEmpty, Nat.cast_zero, sub_zero] at hg
    have h' : Y.euler r₀ ≠ 2 * (Y.dots r₀ : ℤ) := by
      have := h
      rwa [show (Quot.mk _ r₀ : Y.Component) = Y.compOf r₀ from rfl, dotsOn, one, one] at this
    exact ofSurface_eq_zero_of_region g Y r₀ hg (by omega)
  | succ n ih =>
    obtain ⟨z⟩ : Nonempty Y.Seam := (Nat.card_pos_iff.1 (hn ▸ n.succ_pos)).1
    have hz : Nat.card {w : Y.Seam // w ≠ z} = n := by
      let _ : Fintype Y.Seam := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card] at hn ⊢
      simp [Fintype.card_subtype_compl, hn]
    have key (c : Y.Region) (hc : Y.compOf c = Y.seamComp z) :
        (ofSurface ((removeSeam Y z).addDot c) :
          (of DisorientedSmoothing.empty : DisCob R ω) ⟶ _) = 0 := by
      by_contra hN
      let N := (removeSeam Y z).addDot c
      have h0 (k' : N.Component) : fiberSum N.euler N.compOf k' = 2 * (N.dotsOn k' : ℤ) := by
        by_contra hk
        exact hN (ih N k' hk hz)
      have h₁ := fiberSum_euler_removeSeam (c := c) z k
      have h₂ := fiberSum_dots_removeSeam z hc k
      rw [show fiberSum N.euler N.compOf = fun k' => 2 * (N.dotsOn k' : ℤ) from funext h0] at h₁
      let _ : Fintype N.Component := Fintype.ofFinite _
      have h₃ : fiberSum (fun k' => 2 * (N.dotsOn k' : ℤ)) (seamlessComponent z c) k =
          2 * ((fiberSum N.dotsOn (seamlessComponent z c) k : ℕ) : ℤ) := by
        simp only [fiberSum, finsum_eq_sum_of_fintype, Nat.cast_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
      rw [h₃, h₂] at h₁
      refine h ?_
      push_cast at h₁
      split_ifs at h₁ <;> linarith
    rw [ofSurface_removeSeam Y z, key _ (Y.compOf_side z false), key _ (Y.compOf_side z true),
      smul_zero, smul_zero, add_zero]

/-- A closed surface without seams that consists of spheres with one dot each is the empty
surface. -/
theorem DisCob.ofSurface_eq_id_of_dottedSpheres (n : ℕ)
    (Y : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty) [IsEmpty Y.Seam]
    (hn : Nat.card Y.Region = n) (he : ∀ r, Y.euler r = 2) (hd : ∀ r, Y.dots r = 1) :
    (ofSurface Y : (of DisorientedSmoothing.empty : DisCob R ω) ⟶ _) = 𝟙 _ := by
  have hP := isEmpty_boundaryPiece_closed Y
  induction n generalizing Y with
  | zero =>
    have : IsEmpty Y.Region :=
      (Nat.card_eq_zero.1 hn).resolve_right (not_infinite_iff_finite.2 inferInstance)
    rw [← DisCob.ofSurface_product]
    refine congrArg DisCob.ofCobordism (Quotient.sound ?_)
    have : IsEmpty (DisorientedSurface.product DisorientedSmoothing.empty).Region :=
      inferInstanceAs (IsEmpty (PEmpty.{1} ⊕ PEmpty.{1} × Bool))
    have : IsEmpty (DisorientedSurface.product DisorientedSmoothing.empty).Seam :=
      inferInstanceAs (IsEmpty (PEmpty.{1} ⊕ PEmpty.{1}))
    exact ⟨Equiv.equivOfIsEmpty _ _, Equiv.equivOfIsEmpty _ _, fun m => isEmptyElim m,
      fun p => hP.elim p, fun r => isEmptyElim r, fun r => isEmptyElim r⟩
  | succ n ih =>
    obtain ⟨r₀⟩ : Nonempty Y.Region := (Nat.card_pos_iff.1 (hn ▸ n.succ_pos)).1
    have : IsEmpty (Y.eraseRegion r₀ fun p => hP.elim p).Seam := inferInstanceAs (IsEmpty Y.Seam)
    rw [ofSurface_eq_erase_of_dottedSphere Y r₀ (fun p => hP.elim p) (he r₀) (hd r₀)]
    refine ih _ ?_ (fun r => he r.1) (fun r => hd r.1) hP
    show Nat.card {r : Y.Region // r ≠ r₀} = n
    let _ : Fintype Y.Region := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card] at hn ⊢
    simp [Fintype.card_subtype_compl, hn]

/-- The Euler characteristic of a component of a closed surface is at most two. -/
theorem fiberSum_euler_le (k : Y.Component) : fiberSum Y.euler Y.compOf k ≤ 2 := by
  obtain ⟨g, hg⟩ := FurtherTheory.ClarkMorrisonWalker.exists_component_genus Y k
  omega

section split

variable {Y} (z : Y.Seam)

/-- On the component of a seam every region is, once the seam is removed, in the component of one
of its sides. -/
theorem compOf_removeSeam_or {r : Y.Region} (hr : Y.compOf r = Y.seamComp z) :
    (removeSeam Y z).compOf r = (removeSeam Y z).compOf (fringeSide Y z) ∨
      (removeSeam Y z).compOf r = (removeSeam Y z).compOf (backSide Y z) := by
  let H : Y.Region → Prop := fun r =>
    (removeSeam Y z).compOf r = (removeSeam Y z).compOf (fringeSide Y z) ∨
      (removeSeam Y z).compOf r = (removeSeam Y z).compOf (backSide Y z)
  have hH : ∀ r r', Y.Adjacent r r' → H r = H r' := by
    rintro _ _ ⟨w, rfl, rfl⟩
    by_cases h : w = z
    · subst h
      exact propext (iff_of_true (.inl rfl) (.inr rfl))
    · have e : (removeSeam Y z).compOf (Y.regionOf (inr (inr (w, true)))) =
          (removeSeam Y z).compOf (Y.regionOf (inr (inr (w, false)))) :=
        Quot.sound ⟨⟨w, h⟩, rfl, rfl⟩
      simp only [H, e]
  exact (congrArg (Quot.lift H hH) hr).mpr (.inl rfl)

/-- Off the component of a seam the components stay when the seam is removed. -/
theorem compOf_removeSeam_eq {r r' : Y.Region} (h : Y.compOf r = Y.compOf r')
    (hr : Y.compOf r ≠ Y.seamComp z) : (removeSeam Y z).compOf r = (removeSeam Y z).compOf r' := by
  let F : Y.Region → Option (removeSeam Y z).Component := fun r =>
    if Y.compOf r = Y.seamComp z then none else some ((removeSeam Y z).compOf r)
  have hF : ∀ r r', Y.Adjacent r r' → F r = F r' := by
    rintro _ _ ⟨w, rfl, rfl⟩
    simp only [F, Y.compOf_side]
    split_ifs with hw
    · rfl
    · exact congrArg some (Quot.sound ⟨⟨w, fun e => hw (e ▸ rfl)⟩, rfl, rfl⟩)
  have e : F r = F r' := congrArg (Quot.lift F hF) h
  simp only [F, if_neg hr, if_neg fun e => hr (h.trans e)] at e
  exact Option.some.inj e

end split

/-- **A closed surface of spheres with one dot each is a power of `ω`**, whatever its seams. -/
theorem DisCob.exists_ofSurface_eq_zpow_smul (he : ∀ k, fiberSum Y.euler Y.compOf k = 2)
    (hd : ∀ k, Y.dotsOn k = 1) : ∃ n : ℤ,
      (ofSurface Y : (of DisorientedSmoothing.empty : DisCob R ω) ⟶ _) =
        ((ω ^ n : Rˣ) : R) • 𝟙 _ := by
  induction hn : Nat.card Y.Seam generalizing Y with
  | zero =>
    have : IsEmpty Y.Seam :=
      (Nat.card_eq_zero.1 hn).resolve_right (not_infinite_iff_finite.2 inferInstance)
    have inj : Function.Injective Y.compOf := fun r r' e =>
      congrArg (Quot.lift id fun a b (h : Y.Adjacent a b) => isEmptyElim h.choose) e
    have one {M : Type} [AddCommMonoid M] (e : Y.Region → M) (r₀) :
        fiberSum e Y.compOf (Y.compOf r₀) = e r₀ :=
      (finsum_eq_single _ r₀ fun r hr => if_neg fun e => hr (inj e)).trans (if_pos rfl)
    refine ⟨0, (ofSurface_eq_id_of_dottedSpheres _ Y rfl (fun r => ?_) fun r => ?_).trans (by simp)⟩
    · rw [← he (Y.compOf r), one]
    · rw [← hd (Y.compOf r), dotsOn, one]
  | succ n ih =>
    obtain ⟨z⟩ : Nonempty Y.Seam := (Nat.card_pos_iff.1 (hn ▸ n.succ_pos)).1
    have hz : Nat.card {w : Y.Seam // w ≠ z} = n := by
      let _ : Fintype Y.Seam := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card] at hn ⊢
      simp [Fintype.card_subtype_compl, hn]
    let M := removeSeam Y z
    let _ : Fintype M.Component := Fintype.ofFinite _
    let f := M.compOf (fringeSide Y z)
    let b := M.compOf (backSide Y z)
    let π : M.Component → Y.Component := seamlessComponent z (fringeSide Y z)
    let χ := fiberSum M.euler M.compOf
    let δ := M.dotsOn
    have hχ : ∀ k, fiberSum χ π k = 2 + if Y.seamComp z = k then 2 else 0 := fun k =>
      (fiberSum_euler_removeSeam (c := fringeSide Y z) z k).trans (by rw [he])
    have hδ : ∀ k, fiberSum δ π k = 1 := fun k => (fiberSum_fiberSum _ _ _ k).trans (hd k)
    have hf : π f = Y.seamComp z := Y.compOf_side z true
    have hb : π b = Y.seamComp z := Y.compOf_side z false
    have off : ∀ {A : Type} [AddCommMonoid A] (g : M.Component → A) (k' : M.Component),
        π k' ≠ Y.seamComp z → fiberSum g π (π k') = g k' := fun g k' h => by
      refine (finsum_eq_single _ k' fun x hx => if_neg fun e => hx ?_).trans (if_pos rfl)
      obtain ⟨r, rfl⟩ := Quot.exists_rep k'
      obtain ⟨r', rfl⟩ := Quot.exists_rep x
      exact compOf_removeSeam_eq z e fun h' => h (e.symm.trans h')
    have on : ∀ k', π k' = Y.seamComp z → k' = f ∨ k' = b := Quot.ind fun r h =>
      compOf_removeSeam_or z h
    have le : ∀ k', χ k' ≤ 2 := fiberSum_euler_le M
    have hne : f ≠ b := fun e => by
      have h := hχ (Y.seamComp z)
      rw [if_pos rfl] at h
      have h' : fiberSum χ π (Y.seamComp z) = χ f :=
        (finsum_eq_single _ f fun x hx => if_neg fun h' =>
          hx ((on x h').elim id fun h'' => h''.trans e.symm)).trans (if_pos hf)
      have := le f
      omega
    have two : ∀ {A : Type} [AddCommMonoid A] (g : M.Component → A),
        fiberSum g π (Y.seamComp z) = g f + g b := fun g => by
      rw [fiberSum, finsum_eq_sum_of_fintype, Finset.sum_eq_add f b hne (fun x _ hx =>
        if_neg fun h => (on x h).elim hx.1 hx.2) (by simp) (by simp), if_pos hf, if_pos hb]
    have h₂ : ∀ k', χ k' = 2 := fun k' => by
      by_cases h : π k' = Y.seamComp z
      · have h' := hχ (Y.seamComp z)
        rw [two, if_pos rfl] at h'
        have := le f
        have := le b
        rcases on k' h with rfl | rfl <;> omega
      · have h' := hχ (π k')
        rwa [off χ k' h, if_neg (Ne.symm h), add_zero] at h'
    have h₁ : ∀ k', π k' ≠ Y.seamComp z → δ k' = 1 := fun k' h => (off δ k' h).symm.trans (hδ _)
    have hfb : δ f + δ b = 1 := (two δ).symm.trans (hδ _)
    have dots : ∀ (c : Y.Region) (k' : M.Component), (M.addDot c).dotsOn k' =
        δ k' + if M.compOf c = k' then 1 else 0 := fun c k' =>
      fiberSum_add_ite M.dots M.compOf c 1 k'
    have good : ∀ c : Y.Region, (∀ k', (M.addDot c).dotsOn k' = 1) → ∃ n : ℤ,
        (ofSurface (M.addDot c) : (of DisorientedSmoothing.empty : DisCob R ω) ⟶ _) =
          ((ω ^ n : Rˣ) : R) • 𝟙 _ := fun c hc => ih (M.addDot c) h₂ hc hz
    have bad : ∀ (c : Y.Region) (k' : M.Component), (M.addDot c).dotsOn k' = 0 →
        (ofSurface (M.addDot c) : (of DisorientedSmoothing.empty : DisCob R ω) ⟶ _) = 0 :=
      fun c k' hc => ofSurface_eq_zero_of_component (M.addDot c) k' (by
        rw [hc, show fiberSum (M.addDot c).euler (M.addDot c).compOf k' = 2 from h₂ k']
        simp)
    rw [ofSurface_removeSeam Y z]
    rcases (by omega : δ f = 1 ∧ δ b = 0 ∨ δ f = 0 ∧ δ b = 1) with ⟨h, h'⟩ | ⟨h, h'⟩
    · obtain ⟨n, hn⟩ := good (backSide Y z) fun k' => by
        refine (dots (backSide Y z) k').trans ?_
        by_cases hk : π k' = Y.seamComp z
        · rcases on k' hk with rfl | rfl
          · rw [h, if_neg (Ne.symm hne)]
          · rw [h', if_pos rfl]
        · rw [h₁ k' hk, if_neg fun e : b = k' => hk (e ▸ hb)]
      refine ⟨-1 + n, ?_⟩
      rw [hn, bad (fringeSide Y z) b (by rw [dots, h', if_neg hne]), smul_zero, add_zero, smul_smul,
        ← Units.val_mul, zpow_add, zpow_neg_one]
    · obtain ⟨n, hn⟩ := good (fringeSide Y z) fun k' => by
        refine (dots (fringeSide Y z) k').trans ?_
        by_cases hk : π k' = Y.seamComp z
        · rcases on k' hk with rfl | rfl
          · rw [h, if_pos rfl]
          · rw [h', if_neg hne]
        · rw [h₁ k' hk, if_neg fun e : f = k' => hk (e ▸ hf)]
      refine ⟨1 + n, ?_⟩
      rw [hn, bad (backSide Y z) f (by rw [dots, h, if_neg (Ne.symm hne)]), smul_zero, zero_add,
        smul_smul, ← Units.val_mul, zpow_add, zpow_one]

end ClarkMorrisonWalker

end
