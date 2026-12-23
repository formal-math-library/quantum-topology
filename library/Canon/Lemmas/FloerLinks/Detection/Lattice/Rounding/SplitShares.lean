/-
Lemmas only: indicator and face shares of a new sector as products.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.BalancedClimb
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.SplitProduct

/-!
# The shares of a new sector

Let a set of axes hold those of the faces of an old sector, let no sheet be added on them, and let
a new sector hold with each of its octants the old ones that agree with it on the other axes.  The
projected sheets on the other axes cut out the pattern of the new sector there.  Then, as the
weights of octants are products, the new indicator is the old times that of the pattern, and the
weighted signed faces are the old times the pattern's indicator plus the sign of the added faces
times the old indicator times the faces of the pattern.

## Main results

* `FloerLinks.Lattice.sum_octantWeight_mul_sum`: weights are independent.
* `FloerLinks.Lattice.sectorFun_eq_mul_projected`, `FloerLinks.Lattice.sum_faces_eq_projected`
-/

open Grid.Cubical Finset
open scoped ContDiff

noncomputable section

namespace FloerLinks.Lattice

variable {R : Plane → Prop} {sheets sheets' : Set Square} {v : Vertex} {o a b : Octant}
  {p p' : ℝ × ℝ × ℝ} {r : Plane}

open Classical in
/-- The octant with the sides of the first on the given axes and of the second on the others. -/
def axisMerge (R : Plane → Prop) (a b : Octant) : Octant :=
  ofSide fun r => if R r then a.side r else b.side r

/-- The sides on the given axes. -/
theorem side_axisMerge_of_mem (hr : R r) : (axisMerge R a b).side r = a.side r := by
  simp [axisMerge, hr]

/-- The sides on the other axes. -/
theorem side_axisMerge_of_notMem (hr : ¬R r) : (axisMerge R a b).side r = b.side r := by
  simp [axisMerge, hr]

/-- **Weights are independent:** functions of the sides on the given axes and on the others
average apart, also at two points with the same coordinates on the others. -/
theorem sum_octantWeight_mul_sum (h : ∀ r, ¬R r → pointCoord r p' = pointCoord r p)
    {f g : Octant → ℝ} (hf : ∀ a b, (∀ r, R r → a.side r = b.side r) → f a = f b)
    (hg : ∀ a b, (∀ r, ¬R r → a.side r = b.side r) → g a = g b) :
    (∑ a, octantWeight v a p * f a) * (∑ b, octantWeight v b p' * g b) =
      ∑ a, octantWeight v a p * (f a * g a) := by
  let swap : Octant × Octant → Octant × Octant := fun x =>
    (axisMerge R x.1 x.2, axisMerge R x.2 x.1)
  have hinv : Function.Involutive swap := fun ⟨a, b⟩ => by
    refine Prod.ext (Octant.ext_side fun r => ?_) (Octant.ext_side fun r => ?_) <;>
      by_cases hr : R r <;>
      simp [swap, side_axisMerge_of_mem, side_axisMerge_of_notMem, hr]
  rw [sum_mul_sum, ← Fintype.sum_prod_type']
  calc ∑ x : Octant × Octant, octantWeight v x.1 p * f x.1 * (octantWeight v x.2 p' * g x.2)
      = ∑ x : Octant × Octant, octantWeight v (swap x).1 p * octantWeight v (swap x).2 p' *
          (f (swap x).1 * g (swap x).1) := by
        refine sum_congr rfl fun ⟨a, b⟩ _ => ?_
        rw [hf (swap (a, b)).1 a fun r hr => side_axisMerge_of_mem hr,
          hg (swap (a, b)).1 b fun r hr => side_axisMerge_of_notMem hr,
          show octantWeight v (swap (a, b)).1 p * octantWeight v (swap (a, b)).2 p' =
            octantWeight v a p * octantWeight v b p' by
          rw [octantWeight, octantWeight, octantWeight, octantWeight, ← prod_mul_distrib,
            ← prod_mul_distrib]
          refine prod_congr rfl fun r _ => ?_
          by_cases hr : R r
          · simp [swap, side_axisMerge_of_mem hr]
          · simp [swap, side_axisMerge_of_notMem hr, h r hr, mul_comm]]
        ring
    _ = ∑ x : Octant × Octant, octantWeight v x.1 p * octantWeight v x.2 p' *
          (f x.1 * g x.1) := Equiv.sum_comp (hinv.toPerm swap) fun x : Octant × Octant =>
            octantWeight v x.1 p * octantWeight v x.2 p' * (f x.1 * g x.1)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun a _ => ?_
      simp only [← sum_mul, ← mul_sum, sum_octantWeight, mul_one]

/-- The sheets of a sector seen on the axes outside the given ones. -/
def projectedSheets (R : Plane → Prop) (sheets' : Set Square) (v : Vertex) (o : Octant) :
    Set Square :=
  {s | ∃ a r, ¬R r ∧ IsExposed sheets' v (axisMerge R o a) r ∧ octantFace v a r = s}

/-- The projected faces. -/
theorem isExposed_projected :
    IsExposed (projectedSheets R sheets' v o) v a r ↔
      ¬R r ∧ IsExposed sheets' v (axisMerge R o a) r := by
  refine ⟨fun ⟨b, r', hr, he, hs⟩ => ?_, fun h => ⟨a, r, h.1, h.2, rfl⟩⟩
  obtain rfl : r' = r := by
    have := congrArg Square.plane hs
    cases r' <;> cases r <;> simp [octantFace] at this <;> rfl
  refine ⟨hr, ?_⟩
  have hab : a = b ∨ a = b.flip r' := by
    obtain ⟨⟨i, j, l⟩, ⟨i', j', l'⟩⟩ := b, a
    cases r' <;> cases i <;> cases j <;> cases l <;> cases i' <;> cases j' <;> cases l' <;>
      simp [octantFace, Octant.flip] at hs ⊢ <;> omega
  rcases hab with rfl | rfl
  · exact he
  · rw [show axisMerge R o (b.flip r') = (axisMerge R o b).flip r' from Octant.ext_side fun s => by
      rcases eq_or_ne s r' with rfl | hs'
      · simp [side_axisMerge_of_notMem hr, Octant.side_flip_self]
      · by_cases hR : R s <;> simp [side_axisMerge_of_mem, side_axisMerge_of_notMem, hR,
          Octant.side_flip_of_ne _ hs']]
    exact isExposed_flip_iff.2 he

/-- A step across a given axis keeps the projection, one across another moves it along. -/
theorem axisMerge_flip (a : Octant) (r : Plane) [Decidable (R r)] :
    axisMerge R o (a.flip r) = if R r then axisMerge R o a else (axisMerge R o a).flip r := by
  refine Octant.ext_side fun s => ?_
  rcases eq_or_ne s r with rfl | hs
  · by_cases hr : R s <;>
      simp [hr, side_axisMerge_of_mem, side_axisMerge_of_notMem, Octant.side_flip_self]
  · by_cases hr : R r <;> by_cases hR : R s <;>
      simp [hr, hR, side_axisMerge_of_mem, side_axisMerge_of_notMem, Octant.side_flip_of_ne _ hs]

/-- The projection carries sectors of the projected sheets to new ones. -/
theorem sameSector_axisMerge (h : SameSector (projectedSheets R sheets' v o) v a b) :
    SameSector sheets' v (axisMerge R o a) (axisMerge R o b) := by
  classical
  induction h with
  | refl => exact .refl
  | @tail x y _ hxy ih =>
    obtain ⟨r, hr, rfl⟩ := hxy
    rw [axisMerge_flip]
    split_ifs with hR
    · exact ih
    · exact ih.trans (SameSector.flip fun he => hr (isExposed_projected.2 ⟨hR, he⟩))

/-- The projection of an octant is itself. -/
theorem axisMerge_self (a : Octant) : axisMerge R a a = a := Octant.ext_side fun r => by
  by_cases hr : R r <;> simp [side_axisMerge_of_mem, side_axisMerge_of_notMem, hr]

/-- The projected sheets are acute. -/
theorem isAcuteAt_projected (hac' : IsAcuteAt sheets' v) :
    IsAcuteAt (projectedSheets R sheets' v o) v := fun a b r hab ha hb => by
  obtain ⟨hr, ha'⟩ := isExposed_projected.1 ha
  have h := hac' _ _ r (sameSector_axisMerge hab) ha' (isExposed_projected.1 hb).2
  rwa [side_axisMerge_of_notMem hr, side_axisMerge_of_notMem hr] at h

section

variable (hac' : IsAcuteAt sheets' v) (hsub : sheets ⊆ sheets')
  (hold : ∀ r, IsReached sheets v o r → R r)
  (hkey : ∀ a b, SameSector sheets' v o a → SameSector sheets v o b →
    (∀ r, ¬R r → b.side r = a.side r) → SameSector sheets' v o b)

include hold in
/-- The old sector holds what agrees with it on the given axes. -/
theorem sameSector_of_agree (ha : SameSector sheets v o a) (h : ∀ r, R r → b.side r = a.side r) :
    SameSector sheets v o b :=
  sameSector_of_agree_reached ha fun r hr => h r (hold r hr)

include hac' hold hkey in
/-- **The pattern of a new sector.** -/
theorem sameSector_projected_iff :
    SameSector (projectedSheets R sheets' v o) v o a ↔
      SameSector sheets' v o (axisMerge R o a) := by
  classical
  refine ⟨fun h => by simpa [axisMerge_self] using sameSector_axisMerge (R := R) h, fun h => ?_⟩
  have main : ∀ x, SameSector sheets' v o x →
      SameSector (projectedSheets R sheets' v o) v o (axisMerge R o x) := fun x hx => by
    induction hx with
    | refl => rw [axisMerge_self]; exact .refl
    | @tail y z hy hyz ih =>
      obtain ⟨r, hr, rfl⟩ := hyz
      rw [axisMerge_flip]
      split_ifs with hR
      · exact ih
      · refine ih.trans (SameSector.flip fun he => ?_)
        obtain ⟨-, he'⟩ := isExposed_projected.1 he
        rw [show axisMerge R o (axisMerge R o y) = axisMerge R o y from Octant.ext_side fun s => by
          by_cases hs : R s <;> simp [side_axisMerge_of_mem, side_axisMerge_of_notMem, hs]] at he'
        -- across another axis the sectors agree at the projection
        have hflip : SameSector sheets' v o ((axisMerge R o y).flip r) := by
          rw [show (axisMerge R o y).flip r = axisMerge R o (y.flip r) by
            rw [axisMerge_flip, if_neg hR]]
          exact hkey _ _ (hy.trans (SameSector.flip hr))
            (sameSector_of_agree hold .refl fun s hs => side_axisMerge_of_mem hs)
            fun s hs => side_axisMerge_of_notMem hs
        have hy' : SameSector sheets' v o (axisMerge R o y) := hkey _ _ hy
          (sameSector_of_agree hold .refl fun s hs => side_axisMerge_of_mem hs)
          fun s hs => side_axisMerge_of_notMem hs
        exact hac'.sameSector_flip_iff.1 (hy'.symm.trans hflip) he'
  have h' := main _ h
  rw [show axisMerge R o (axisMerge R o a) = axisMerge R o a from Octant.ext_side fun s => by
    by_cases hs : R s <;> simp [side_axisMerge_of_mem, side_axisMerge_of_notMem, hs]] at h'
  exact sameSector_of_agree_reached h' fun s ⟨b, _, hb⟩ =>
    (side_axisMerge_of_notMem (isExposed_projected.1 hb).1).symm

open Classical in
/-- A sum over a sector as an average over all octants. -/
theorem sum_sector_eq_sum_ite (S : Set Square) (G : Octant → ℝ) :
    ∑ a ∈ sector S v o, G a = ∑ a, if SameSector S v o a then G a else 0 := by
  rw [show sector S v o = univ.filter fun a => SameSector S v o a from
    Finset.ext fun a => by simp [mem_sector], sum_filter]

open Classical in
/-- An indicator as an average over all octants. -/
theorem sectorFun_eq_sum_ite (S : Set Square) :
    sectorFun S v o p = ∑ a, if SameSector S v o a then octantWeight v a p else 0 :=
  sum_sector_eq_sum_ite S fun a => octantWeight v a p

include hsub hold hkey in
/-- In the old sector the new one is read off the pattern. -/
theorem sameSector_iff_axisMerge :
    SameSector sheets' v o a ↔
      SameSector sheets v o a ∧ SameSector sheets' v o (axisMerge R o a) :=
  ⟨fun h => ⟨h.of_subset hsub, hkey _ _ h
      (sameSector_of_agree hold .refl fun _ hs => side_axisMerge_of_mem hs)
      fun _ hs => side_axisMerge_of_notMem hs⟩,
    fun h => hkey _ _ h.2 h.1 fun _ hs => (side_axisMerge_of_notMem hs).symm⟩

include hac' hsub hold hkey in
/-- **The new indicator** is the old times that of the pattern. -/
theorem sectorFun_eq_mul_projected :
    sectorFun sheets' v o p =
      sectorFun sheets v o p * sectorFun (projectedSheets R sheets' v o) v o p := by
  classical
  rw [sectorFun_eq_sum_ite, sectorFun_eq_sum_ite, sectorFun_eq_sum_ite]
  simp only [sameSector_projected_iff hac' hold hkey]
  have h := sum_octantWeight_mul_sum (R := R) (v := v) (p := p) (p' := p) (fun _ _ => rfl)
    (f := fun a => if SameSector sheets v o a then 1 else 0)
    (g := fun a => if SameSector sheets' v o (axisMerge R o a) then 1 else 0)
    (fun a b hab => if_congr ⟨fun h => sameSector_of_agree hold h fun s hs => (hab s hs).symm,
      fun h => sameSector_of_agree hold h fun s hs => hab s hs⟩ rfl rfl)
    (fun a b hab => by
      rw [show axisMerge R o a = axisMerge R o b from Octant.ext_side fun s => by
        by_cases hs : R s <;> simp [side_axisMerge_of_mem, side_axisMerge_of_notMem, hs, hab]])
  simp only [mul_ite, mul_one, mul_zero] at h
  rw [h]
  refine sum_congr rfl fun a _ => ?_
  rw [if_congr (sameSector_iff_axisMerge hsub hold hkey) rfl rfl]
  by_cases h₁ : SameSector sheets v o a <;>
    by_cases h₂ : SameSector sheets' v o (axisMerge R o a) <;> simp [h₁, h₂]

include hac' hsub hold hkey in
/-- **The new signed faces.**  Let old faces keep their units in the new sector, let the units of
old faces depend on the given axes alone, and let added faces lie on other axes with unit `σ`. -/
theorem sum_faces_eq_projected (hac : IsAcuteAt sheets v) {u u' : Octant → Plane → ℝ} {σ : ℝ}
    (hu : ∀ a b r, SameSector sheets v o a → IsExposed sheets v a r →
      (∀ s, R s → b.side s = a.side s) → u b r = u a r)
    (hsame : ∀ a r, SameSector sheets' v o a → IsExposed sheets v a r → u' a r = u a r)
    (hadd : ∀ a r, SameSector sheets' v o a → IsExposed sheets' v a r →
      ¬IsExposed sheets v a r → ¬R r ∧ u' a r = σ) :
    ∑ x ∈ sectorFaces sheets' v o, u' x.1 x.2 * faceWeight v x.1 x.2 p =
      sectorFun (projectedSheets R sheets' v o) v o p *
          ∑ x ∈ sectorFaces sheets v o, u x.1 x.2 * faceWeight v x.1 x.2 p +
        σ * (sectorFun sheets v o p * faceShare (projectedSheets R sheets' v o) v o p) := by
  classical
  set S'' := projectedSheets R sheets' v o
  let one : (Octant → Prop) → Octant → ℝ := fun P a => if P a then 1 else 0
  let other : Octant → Plane → ℝ := fun a r =>
    sideWeight (!a.side r) (pointCoord r p - normalCoord r v)
  -- one sum for each axis
  have hsum : ∀ (T : Set Square) (w : Octant → Plane → ℝ),
      ∑ x ∈ sectorFaces T v o, w x.1 x.2 * faceWeight v x.1 x.2 p = ∑ r ∈ planes, ∑ a,
        octantWeight v a p * (one (fun a => SameSector T v o a ∧ IsExposed T v a r) a *
          (w a r * other a r)) := fun T w => by
    rw [sectorFaces, sum_filter, sum_product, sum_comm]
    refine sum_congr rfl fun r _ => ?_
    rw [sum_sector_eq_sum_ite T]
    refine sum_congr rfl fun a _ => ?_
    simp only [one, other, faceWeight]
    by_cases h₁ : SameSector T v o a <;> by_cases h₂ : IsExposed T v a r <;> simp [h₁, h₂]
    ring
  have hflip : ∀ {a r}, ¬R r → SameSector sheets v o a → SameSector sheets v o (a.flip r) :=
    fun {a r} hr ha => ha.trans (SameSector.flip fun he => hr (hold r ⟨a, ha, he⟩))
  have hmem : ∀ {a}, SameSector sheets v o a →
      (SameSector sheets' v o a ↔ SameSector S'' v o a) := fun {a} ha => by
    rw [sameSector_iff_axisMerge hsub hold hkey, sameSector_projected_iff hac' hold hkey]
    exact and_iff_right ha
  have hSR : ∀ a b, (∀ r, R r → a.side r = b.side r) →
      (SameSector sheets v o a ↔ SameSector sheets v o b) := fun a b hab =>
    ⟨fun h => sameSector_of_agree hold h fun s hs => (hab s hs).symm,
      fun h => sameSector_of_agree hold h hab⟩
  have hFN : ∀ a b, (∀ r, ¬R r → a.side r = b.side r) →
      (SameSector S'' v o a ↔ SameSector S'' v o b) := fun a b hab => by
    rw [sameSector_projected_iff hac' hold hkey, sameSector_projected_iff hac' hold hkey,
      show axisMerge R o a = axisMerge R o b from Octant.ext_side fun s => by
        by_cases hs : R s <;> simp [side_axisMerge_of_mem, side_axisMerge_of_notMem, hs, hab]]
  have hfaces' : faceShare S'' v o p = ∑ r ∈ planes, ∑ a, octantWeight v a p *
      (one (fun a => SameSector S'' v o a ∧ IsExposed S'' v a r) a * other a r) := by
    simpa [faceShare] using hsum S'' fun _ _ => 1
  rw [hsum, hsum, hfaces', sectorFun_eq_sum_ite, sectorFun_eq_sum_ite, mul_sum, mul_sum, mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  have hside : ∀ a b : Octant, a.side r = b.side r → other a r = other b r := fun a b h => by
    simp [other, h]
  by_cases hr : R r
  · -- an axis of old faces
    have hproj : ∀ a, one (fun a => SameSector S'' v o a ∧ IsExposed S'' v a r) a = 0 := fun a =>
      if_neg fun h => (isExposed_projected.1 h.2).1 hr
    simp only [hproj, zero_mul, mul_zero, sum_const_zero, add_zero]
    have h := sum_octantWeight_mul_sum (R := R) (v := v) (p := p) (p' := p) (fun _ _ => rfl)
      (f := fun a => one (fun a => SameSector sheets v o a ∧ IsExposed sheets v a r) a *
        (u a r * other a r)) (g := one fun a => SameSector S'' v o a) (fun a b hab => by
        rw [hside a b (hab r hr)]
        by_cases ha : SameSector sheets v o a
        · have hb := (hSR a b hab).1 ha
          have hab' : ∀ s, R s → (a.flip r).side s = (b.flip r).side s := fun s hs => by
            rcases eq_or_ne s r with rfl | h
            · simp [Octant.side_flip_self, hab s hs]
            · simp [Octant.side_flip_of_ne _ h, hab s hs]
          have he : IsExposed sheets v a r ↔ IsExposed sheets v b r := by
            have e : ∀ c, SameSector sheets v o c →
                (IsExposed sheets v c r ↔ ¬SameSector sheets v o (c.flip r)) := fun c hc =>
              ⟨fun he h => hac.sameSector_flip_iff.1 (hc.symm.trans h) he,
                fun h => by_contra fun he => h (hc.trans (SameSector.flip he))⟩
            rw [e a ha, e b hb, hSR _ _ hab']
          by_cases hea : IsExposed sheets v a r
          · rw [hu a b r ha hea fun s hs => (hab s hs).symm]
            simp [one, ha, hb, hea, he.1 hea]
          · simp [one, hea, mt he.2 hea]
        · simp [one, ha, mt (hSR a b hab).2 ha])
      fun a b hab => if_congr (hFN a b hab) rfl rfl
    rw [show (∑ a, if SameSector S'' v o a then octantWeight v a p else 0) =
      ∑ a, octantWeight v a p * one (fun a => SameSector S'' v o a) a by simp [one],
      mul_comm, h]
    refine sum_congr rfl fun a _ => ?_
    by_cases ha : SameSector sheets v o a
    swap
    · simp [one, ha, mt (fun h : SameSector sheets' v o a => h.of_subset hsub) ha]
    by_cases hF : SameSector S'' v o a
    swap
    · simp [one, hF, mt (hmem ha).1 hF]
    have ha' := (hmem ha).2 hF
    by_cases he : IsExposed sheets v a r
    · simp [one, ha, hF, ha', he, show IsExposed sheets' v a r from hsub he, hsame a r ha' he]
    · have he' : ¬IsExposed sheets' v a r := fun h => (hadd a r ha' h he).1 hr
      simp [one, he, he']
  · -- an axis of added faces
    have hz : ∀ a, SameSector sheets v o a → ¬IsExposed sheets v a r := fun a ha he =>
      hr (hold r ⟨a, ha, he⟩)
    have h := sum_octantWeight_mul_sum (R := R) (v := v) (p := p) (p' := p) (fun _ _ => rfl)
      (f := one fun a => SameSector sheets v o a)
      (g := fun a => one (fun a => SameSector S'' v o a ∧ IsExposed S'' v a r) a * other a r)
      (fun a b hab => if_congr (hSR a b hab) rfl rfl) fun a b hab => by
        have he : IsExposed S'' v a r ↔ IsExposed S'' v b r := by
          rw [isExposed_projected, isExposed_projected,
            show axisMerge R o a = axisMerge R o b from Octant.ext_side fun s => by
              by_cases hs : R s <;>
                simp [side_axisMerge_of_mem, side_axisMerge_of_notMem, hs, hab]]
        simp only [one]
        rw [hside a b (hab r hr)]
        have hiff := and_congr (hFN a b hab) he
        by_cases h : SameSector S'' v o a ∧ IsExposed S'' v a r
        · rw [if_pos h, if_pos (hiff.1 h)]
        · rw [if_neg h, if_neg (mt hiff.2 h)]
    have hold0 : ∀ a, one (fun a => SameSector sheets v o a ∧ IsExposed sheets v a r) a = 0 :=
      fun a => if_neg fun h => hz a h.1 h.2
    simp only [hold0, zero_mul, mul_zero, sum_const_zero, zero_add]
    rw [show (∑ a, if SameSector sheets v o a then octantWeight v a p else 0) =
      ∑ a, octantWeight v a p * one (fun a => SameSector sheets v o a) a by simp [one],
      h, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    by_cases ha : SameSector sheets v o a
    swap
    · simp [one, ha, mt (fun h : SameSector sheets' v o a => h.of_subset hsub) ha]
    by_cases hF : SameSector S'' v o a
    swap
    · simp [one, hF, mt (hmem ha).1 hF]
    have ha' := (hmem ha).2 hF
    have hm : SameSector sheets' v o (axisMerge R o a) :=
      (sameSector_projected_iff hac' hold hkey).1 hF
    have he : IsExposed sheets' v a r ↔ IsExposed S'' v a r := by
      rw [isExposed_projected, and_iff_right hr]
      have e : ∀ c, SameSector sheets' v o c →
          (IsExposed sheets' v c r ↔ ¬SameSector sheets' v o (c.flip r)) := fun c hc =>
        ⟨fun he h => hac'.sameSector_flip_iff.1 (hc.symm.trans h) he,
          fun h => by_contra fun he => h (hc.trans (SameSector.flip he))⟩
      rw [e a ha', e _ hm, hmem (hflip hr ha), sameSector_projected_iff hac' hold hkey,
        axisMerge_flip, if_neg hr]
    by_cases he' : IsExposed sheets' v a r
    · simp [one, ha, hF, ha', he', he.1 he', (hadd a r ha' he' (hz a ha)).2]
      ring
    · simp [one, he', mt he.2 he']

end

end FloerLinks.Lattice
