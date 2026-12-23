/-
The Euler characteristic of one component of a disoriented surface.
-/
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.MarkInduction

/-!
# One component of a surface

A component of a disoriented surface is a disoriented surface of its own, between the circles of the
two ends that lie on it.  So with a disc on each of these circles its Euler characteristic is even
and at most two, if the ends have potentials.

## Main definitions and results

* `ClarkMorrisonWalker.DisorientedSmoothing.restrict`: some circles of a smoothing.
* `ClarkMorrisonWalker.DisorientedSurface.onComponent`: one component of a surface.
* `ClarkMorrisonWalker.DisorientedSurface.sum_componentEuler`, `even_componentEuler_add` and
  `componentEuler_add_le`: its Euler characteristic.
-/

noncomputable section

namespace ClarkMorrisonWalker

open Sum

namespace DisorientedSmoothing

variable (S : DisorientedSmoothing) (p : S.EndCycle → Prop)

/-- An interval runs along one circle. -/
theorem mk_interval (y : S.Source × Bool) :
    (Quot.mk _ (inr (inr (S.interval y).1)) : S.EndCycle) = Quot.mk _ (inr (inl y.1)) :=
  (Quot.sound ⟨y, rfl, rfl⟩).symm

theorem mk_interval_symm (q : S.Sink × Bool) :
    (Quot.mk _ (inr (inl (S.interval.symm q).1)) : S.EndCycle) = Quot.mk _ (inr (inr q.1)) := by
  rw [← S.mk_interval, Equiv.apply_symm_apply]

/-- The smoothing made of some of the circles, with and without marks, of a smoothing. -/
def restrict : DisorientedSmoothing where
  Circle := {c : S.Circle // p (Quot.mk _ (inl c))}
  Source := {s : S.Source // p (Quot.mk _ (inr (inl s)))}
  Sink := {t : S.Sink // p (Quot.mk _ (inr (inr t)))}
  interval :=
    { toFun := fun y => (⟨(S.interval (y.1.1, y.2)).1, by rw [mk_interval]; exact y.1.2⟩,
        (S.interval (y.1.1, y.2)).2)
      invFun := fun q => (⟨(S.interval.symm (q.1.1, q.2)).1, by rw [mk_interval_symm]; exact q.1.2⟩,
        (S.interval.symm (q.1.1, q.2)).2)
      left_inv := fun y => by simp
      right_inv := fun q => by simp }

/-- The circle of the whole smoothing on which a point of some circles lies. -/
def restrictPoint : (S.restrict p).Point → {c // p c} :=
  Sum.elim (fun c => ⟨_, c.2⟩) (Sum.elim (fun s => ⟨_, s.2⟩) fun t => ⟨_, t.2⟩)

/-- The circles of the smoothing made of some circles are these circles. -/
def restrictCycle : (S.restrict p).EndCycle ≃ {c // p c} where
  toFun := Quot.lift (S.restrictPoint p) (by
    rintro _ _ ⟨y, rfl, rfl⟩
    exact Subtype.ext (S.mk_interval (y.1.1, y.2)).symm)
  invFun c := Quot.rec (motive := fun c => p c → (S.restrict p).EndCycle)
    (fun a => match a with
      | inl c => fun h => Quot.mk _ (inl ⟨c, h⟩)
      | inr (inl s) => fun h => Quot.mk _ (inr (inl ⟨s, h⟩))
      | inr (inr t) => fun h => Quot.mk _ (inr (inr ⟨t, h⟩))) (by
      rintro _ _ ⟨y, rfl, rfl⟩
      have key : ∀ {a b : S.EndCycle} (e : a = b) (f : p a → (S.restrict p).EndCycle) (h : p b),
          (e ▸ f) h = f (e ▸ h) := by rintro a _ rfl f h; rfl
      exact funext fun h => (key _ _ h).trans (Quot.sound ⟨(⟨y.1, _⟩, y.2), rfl, rfl⟩)) c.1 c.2
  left_inv := Quot.ind (by rintro (c | s | t) <;> rfl)
  right_inv := by rintro ⟨⟨c | s | t⟩, h⟩ <;> rfl

variable {S} in
/-- A potential restricts to some of the circles. -/
theorem _root_.ClarkMorrisonWalker.PairCancel.HasPotential.restrict
    (hS : PairCancel.HasPotential S) : PairCancel.HasPotential (S.restrict p) := by
  obtain ⟨v, hv, hi⟩ := hS
  exact ⟨fun q => v (Sum.map Subtype.val Subtype.val q.1, q.2), fun m => hv _,
    fun y => hi (y.1.1, y.2)⟩

end DisorientedSmoothing

namespace DisorientedSurface

variable {S T : DisorientedSmoothing} (Y : DisorientedSurface S T) (k : Y.Component)

/-- The circles of the lower end on a component. -/
abbrev lowerOn : DisorientedSmoothing := S.restrict fun c => Y.lowerComp c = k

/-- The circles of the upper end on a component. -/
abbrev upperOn : DisorientedSmoothing := T.restrict fun c => Y.upperComp c = k

variable {Y k}

/-- A mark at the ends of a component, in the whole surface. -/
def markOn : EndMark (Y.lowerOn k) (Y.upperOn k) → EndMark S T :=
  Sum.map (Sum.map Subtype.val Subtype.val) (Sum.map Subtype.val Subtype.val)

theorem seamComp_markOn (m : EndMark (Y.lowerOn k) (Y.upperOn k)) :
    Y.seamComp (Y.seamOf (markOn m)) = k := by
  rcases m with (s | t) | (s | t)
  exacts [s.2, t.2, s.2, t.2]

theorem markOn_injective : Function.Injective (markOn (Y := Y) (k := k)) :=
  (Subtype.val_injective.sumMap Subtype.val_injective).sumMap
    (Subtype.val_injective.sumMap Subtype.val_injective)

theorem isEntry_markOn (m : EndMark (Y.lowerOn k) (Y.upperOn k)) :
    (markOn m).isEntry = m.isEntry := by
  rcases m with (s | t) | (s | t) <;> rfl

theorem exists_markOn {m : EndMark S T} (hm : Y.seamComp (Y.seamOf m) = k) :
    ∃ m' : EndMark (Y.lowerOn k) (Y.upperOn k), markOn m' = m := by
  rcases m with (s | t) | (s | t)
  exacts [⟨inl (inl ⟨s, hm⟩), rfl⟩, ⟨inl (inr ⟨t, hm⟩), rfl⟩, ⟨inr (inl ⟨s, hm⟩), rfl⟩,
    ⟨inr (inr ⟨t, hm⟩), rfl⟩]

/-- A piece of the boundary of the regions of a component, in the whole surface. -/
def pieceOn : BoundaryPiece (Y.lowerOn k) (Y.upperOn k) {z // Y.seamComp z = k} →
    BoundaryPiece S T Y.Seam :=
  Sum.map Subtype.val (Sum.map Subtype.val (Prod.map Subtype.val id))

theorem compOf_pieceOn (q : BoundaryPiece (Y.lowerOn k) (Y.upperOn k) {z // Y.seamComp z = k}) :
    Y.compOf (Y.regionOf (pieceOn q)) = k := by
  rcases q with c | c | ⟨z, b⟩
  exacts [c.2, c.2, (Y.compOf_side z.1 b).trans z.2]

theorem pieceOn_injective : Function.Injective (pieceOn (Y := Y) (k := k)) :=
  Subtype.val_injective.sumMap
    (Subtype.val_injective.sumMap (Subtype.val_injective.prodMap Function.injective_id))

theorem exists_pieceOn {q : BoundaryPiece S T Y.Seam} (hq : Y.compOf (Y.regionOf q) = k) :
    ∃ q' : BoundaryPiece (Y.lowerOn k) (Y.upperOn k) {z // Y.seamComp z = k}, pieceOn q' = q := by
  rcases q with c | c | ⟨z, b⟩
  exacts [⟨inl ⟨c, hq⟩, rfl⟩, ⟨inr (inl ⟨c, hq⟩), rfl⟩,
    ⟨inr (inr (⟨z, (Y.compOf_side z b).symm.trans hq⟩, b)), rfl⟩]

/-- The intervals at the ends of a component are those of the ends. -/
theorem intervalStep_iff
    (q q' : BoundaryPiece (Y.lowerOn k) (Y.upperOn k) {z // Y.seamComp z = k}) :
    IntervalStep (fun m => ⟨Y.seamOf (markOn m), seamComp_markOn m⟩) q q' ↔
      IntervalStep Y.seamOf (pieceOn q) (pieceOn q') := by
  constructor
  · rintro (⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩)
    exacts [.inl ⟨(x.1.1, x.2), rfl, rfl⟩, .inr ⟨(x.1.1, x.2), rfl, rfl⟩]
  · have hq := compOf_pieceOn q
    rintro (⟨x, h, h'⟩ | ⟨x, h, h'⟩) <;> rw [h] at hq <;>
      replace hq := (Y.compOf_side _ _).symm.trans hq
    exacts [.inl ⟨(⟨x.1, hq⟩, x.2), pieceOn_injective h, pieceOn_injective h'⟩,
      .inr ⟨(⟨x.1, hq⟩, x.2), pieceOn_injective h, pieceOn_injective h'⟩]

variable (Y k) in
/-- **One component of a surface**, between the circles of the ends that lie on it. -/
def onComponent : DisorientedSurface (Y.lowerOn k) (Y.upperOn k) where
  Seam := {z // Y.seamComp z = k}
  Region := {r // Y.compOf r = k}
  seamOf m := ⟨Y.seamOf (markOn m), seamComp_markOn m⟩
  regionOf q := ⟨Y.regionOf (pieceOn q), compOf_pieceOn q⟩
  regionOf_step q q' h := Subtype.ext (Y.regionOf_step _ _ ((intervalStep_iff q q').1 h))
  euler r := Y.euler r.1
  dots r := Y.dots r.1
  seam_ends z := by
    rcases Y.seam_ends z.1 with h | ⟨a, b, ha, hb, h⟩
    · exact .inl fun m e => h _ (congrArg Subtype.val e)
    · obtain ⟨a, rfl⟩ := exists_markOn ((congrArg Y.seamComp ((h a).2 (.inl rfl))).trans z.2)
      obtain ⟨b, rfl⟩ := exists_markOn ((congrArg Y.seamComp ((h b).2 (.inr rfl))).trans z.2)
      refine .inr ⟨a, b, (isEntry_markOn a).symm.trans ha, (isEntry_markOn b).symm.trans hb,
        fun m => Subtype.ext_iff.trans ((h _).trans ?_)⟩
      rw [markOn_injective.eq_iff, markOn_injective.eq_iff]
  exists_genus r := by
    obtain ⟨g, hg⟩ := Y.exists_genus r.1
    refine ⟨g, hg.trans (congrArg (fun n : ℕ => 2 - 2 * (g : ℤ) - n) (Nat.card_congr ?_))⟩
    exact (Quot.congr (Equiv.ofBijective (fun q => ⟨pieceOn q.1, congrArg Subtype.val q.2⟩)
      ⟨fun q q' h => Subtype.ext (pieceOn_injective (congrArg Subtype.val h)), fun q => by
        obtain ⟨q', h⟩ := exists_pieceOn ((congrArg Y.compOf q.2).trans r.2)
        exact ⟨⟨q', Subtype.ext ((congrArg Y.regionOf h).trans q.2)⟩, Subtype.ext h⟩⟩)
      fun q q' => intervalStep_iff q.1 q'.1).symm

variable (Y k)

instance : Subsingleton (Y.onComponent k).Component := by
  classical
  let g : Y.Component → Option (Y.onComponent k).Component :=
    Quot.lift (fun r => if h : Y.compOf r = k then some (Quot.mk _ ⟨r, h⟩) else none) (by
      rintro _ _ ⟨z, rfl, rfl⟩
      by_cases h : Y.seamComp z = k
      · rw [dif_pos ((Y.compOf_side z _).trans h), dif_pos ((Y.compOf_side z _).trans h)]
        exact congrArg some (Quot.sound ⟨⟨z, h⟩, rfl, rfl⟩)
      · rw [dif_neg fun e => h ((Y.compOf_side z _).symm.trans e),
          dif_neg fun e => h ((Y.compOf_side z _).symm.trans e)])
  have hg : ∀ a : {r // Y.compOf r = k}, g k = some (Quot.mk _ a) := fun a =>
    (congrArg g a.2).symm.trans (dif_pos a.2)
  exact ⟨Quot.ind fun a => Quot.ind fun b => Option.some.inj ((hg a).symm.trans (hg b))⟩

theorem eulerChar_onComponent : (Y.onComponent k).eulerChar = Y.componentEuler k := by
  refine congrArg (fun n : ℕ => ∑ᶠ r : {r // Y.compOf r = k}, Y.euler r - n) (Nat.card_eq_of_bijective
    (fun m => ⟨markOn m.1, (isEntry_markOn m.1).trans m.2, seamComp_markOn m.1⟩)
    ⟨fun m m' h => Subtype.ext (markOn_injective (congrArg Subtype.val h)), fun m => ?_⟩)
  obtain ⟨m', h⟩ := exists_markOn m.2.2
  exact ⟨⟨m', (isEntry_markOn m').symm.trans ((congrArg EndMark.isEntry h).trans m.2.1)⟩,
    Subtype.ext h⟩

/-- The Euler characteristics of the components add up to that of the surface. -/
theorem sum_componentEuler [Fintype Y.Component] : ∑ k, Y.componentEuler k = Y.eulerChar := by
  classical
  let _ : Fintype Y.Region := Fintype.ofFinite _
  simp only [componentEuler, eulerChar, Finset.sum_sub_distrib, finsum_eq_sum_of_fintype]
  rw [← Nat.cast_sum, ← Nat.card_sigma, ← (Equiv.sigmaFiberEquiv Y.compOf).sum_comp,
    Fintype.sum_sigma]
  refine congrArg (fun n : ℕ => _ - (n : ℤ)) (Nat.card_congr
    ⟨fun m => ⟨m.2.1, m.2.2.1⟩, fun m => ⟨_, m.1, m.2, rfl⟩, ?_, fun _ => rfl⟩)
  rintro ⟨_, m, h, rfl⟩
  rfl

/-- The circles on a component are those of the two ends. -/
theorem natCard_endComp : Nat.card {c // Y.endComp c = k} =
    Nat.card (Y.lowerOn k).EndCycle + Nat.card (Y.upperOn k).EndCycle := by
  rw [Nat.card_congr (S.restrictCycle _), Nat.card_congr (T.restrictCycle _), ← Nat.card_sum]
  exact Nat.card_congr Equiv.subtypeSum

/-- **With discs on its circles a component has Euler characteristic at most two.** -/
theorem componentEuler_add_le : Y.componentEuler k + Nat.card {c // Y.endComp c = k} ≤ 2 := by
  have h := (Y.onComponent k).eulerChar_add_le
  have h₁ : Nat.card (Y.onComponent k).Component ≤ 1 :=
    Finite.card_le_one_iff_subsingleton.2 inferInstance
  rw [eulerChar_onComponent] at h
  rw [natCard_endComp]
  push_cast
  omega

/-- **With discs on its circles a component has an even Euler characteristic**, if the ends have
potentials. -/
theorem even_componentEuler_add (hS : PairCancel.HasPotential S) (hT : PairCancel.HasPotential T) :
    Even (Y.componentEuler k + Nat.card {c // Y.endComp c = k}) := by
  have h := even_eulerChar_add (hS.restrict _) (hT.restrict _) (Y.onComponent k)
  rw [eulerChar_onComponent, add_assoc] at h
  rwa [natCard_endComp, Nat.cast_add]

end DisorientedSurface

end ClarkMorrisonWalker
