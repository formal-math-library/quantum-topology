/-
Marked surfaces and open-closed cobordisms.
-/
import Canon.Lemmas.Checks.OpenClosed.CollarFaces
import Canon.Lemmas.OpenClosedTFT.Marked.ExistsDatum
import Canon.Lemmas.OpenClosedTFT.Marked.PieceMaps

/-!
# Marked surfaces are open-closed cobordisms

An `OpenClosedTFT.MarkedSurface` carries collars of circles and intervals in its boundary, an
`OpenClosedBordism` carries two ends.  Let the ends `X` and `Y` be cut into circles and intervals.
Then a marked surface with these circles and intervals is a cobordism from `X` to `Y` on the same
oriented surface, and up to diffeomorphism every cobordism arises from exactly one marked surface.

## Main definitions and results

* `Published2.Links.OpenClosed.toBordism`: the cobordism of a marked surface.
* `Published2.Links.OpenClosed.homEquiv`: diffeomorphism classes of marked surfaces are those of
  cobordisms.
* `Published2.Links.OpenClosed.exists_homEquiv`: for any finite families of circles and intervals,
  marked surfaces are the cobordisms from their disjoint union to the empty one-manifold.
* `Published2.Links.OpenClosed.finite_circles`, `Published2.Links.OpenClosed.finite_intervals`:
  there are no marked surfaces for infinite families.
-/

open Set Function OpenClosedTFT
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.OpenClosed

section Collar

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 1) X]
  [IsManifold (𝓡∂ 1) ∞ X] {o : Manifold.Orientation (𝓡∂ 1) X} {γ α δ β : Type}

/-- Every point of a one-manifold is a point of exactly one of its circles and intervals. -/
def pointEquiv (P : CurvePieces o γ α) :
    (γ × Manifold.OverHalfSpace 1 Circle) ⊕ (α × Icc (0 : ℝ) 1) ≃ X :=
  Equiv.ofBijective (Sum.elim (fun p => P.circle p.1 p.2) fun p => P.interval p.1 p.2) <| by
    refine ⟨?_, fun x => ?_⟩
    · rintro (⟨c, z⟩ | ⟨a, s⟩) (⟨c', z'⟩ | ⟨a', s'⟩) h
      · obtain rfl : c = c' := by_contra fun hne =>
          Set.disjoint_left.1 (P.disjoint_circle hne) ⟨z, rfl⟩ ⟨z', h.symm⟩
        exact congrArg (fun w => Sum.inl (c, w)) (P.injective_circle c h)
      · exact (Set.disjoint_left.1 (P.disjoint_circle_interval c a') ⟨z, rfl⟩ ⟨s', h.symm⟩).elim
      · exact (Set.disjoint_left.1 (P.disjoint_circle_interval c' a) ⟨z', rfl⟩ ⟨s, h⟩).elim
      · obtain rfl : a = a' := by_contra fun hne =>
          Set.disjoint_left.1 (P.disjoint_interval hne) ⟨s, rfl⟩ ⟨s', h.symm⟩
        exact congrArg (fun w => Sum.inr (a, w)) (P.injective_interval a h)
    · rcases P.cover x with ⟨c, z, rfl⟩ | ⟨a, s, rfl⟩
      · exact ⟨Sum.inl (c, z), rfl⟩
      · exact ⟨Sum.inr (a, s), rfl⟩

variable (M : MarkedSurface δ β) (P : CurvePieces o γ α) (i : γ → δ) (j : α → β)

/-- The collars of some marks of a marked surface, put together to a collar of the one-manifold
with these circles and intervals. -/
def collar (p : EuclideanHalfSpace 1 × X) : M.carrier :=
  Sum.elim (fun q => M.circleCollar (i q.1) (p.1, q.2))
    (fun q => M.intervalCollar (j q.1) (p.1, q.2)) ((pointEquiv P).symm p.2)

/-- On a circle the assembled collar is the collar of this circle. -/
theorem collar_circle (c : γ) (p : EuclideanHalfSpace 1 × Manifold.OverHalfSpace 1 Circle) :
    collar M P i j (p.1, P.circle c p.2) = M.circleCollar (i c) p := by
  have h : (pointEquiv P).symm (P.circle c p.2) = Sum.inl (c, p.2) :=
    (pointEquiv P).symm_apply_eq.2 rfl
  rw [collar, h]
  rfl

/-- On an interval the assembled collar is the collar of this interval. -/
theorem collar_interval (a : α) (p : EuclideanHalfSpace 1 × Icc (0 : ℝ) 1) :
    collar M P i j (p.1, P.interval a p.2) = M.intervalCollar (j a) p := by
  have h : (pointEquiv P).symm (P.interval a p.2) = Sum.inr (a, p.2) :=
    (pointEquiv P).symm_apply_eq.2 rfl
  rw [collar, h]
  rfl

omit [IsManifold (𝓡∂ 1) ∞ X] in
/-- The product of the half line with a piece is a local diffeomorphism. -/
theorem isLocalDiffeomorph_prodMap {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 1) N] {f : N → X}
    (hf : IsLocalDiffeomorph (𝓡∂ 1) (𝓡∂ 1) ∞ f) :
    IsLocalDiffeomorph Manifold.quarterPlane Manifold.quarterPlane ∞
      (Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1) f) :=
  IsLocalDiffeomorph.prodMap
    (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph hf

/-- The assembled collar is a local diffeomorphism. -/
theorem isLocalDiffeomorph_collar :
    IsLocalDiffeomorph Manifold.quarterPlane Manifold.quarterPlane ∞ (collar M P i j) := by
  rintro ⟨t, x⟩
  rcases P.cover x with ⟨c, z, rfl⟩ | ⟨a, s, rfl⟩
  · refine Manifold.isLocalDiffeomorphAt_of_comp_right (j := Prod.map id (P.circle c))
      (w := (t, z)) (isLocalDiffeomorph_prodMap (P.isLocalDiffeomorph_circle c) _) ?_
    have h : collar M P i j ∘ Prod.map id (P.circle c) = M.circleCollar (i c) :=
      funext (collar_circle M P i j c)
    rw [h]
    exact M.isLocalDiffeomorph_circleCollar (i c) (t, z)
  · refine Manifold.isLocalDiffeomorphAt_of_comp_right (j := Prod.map id (P.interval a))
      (w := (t, s)) (isLocalDiffeomorph_prodMap (P.isLocalDiffeomorph_interval a) _) ?_
    have h : collar M P i j ∘ Prod.map id (P.interval a) = M.intervalCollar (j a) :=
      funext (collar_interval M P i j a)
    rw [h]
    exact M.isLocalDiffeomorph_intervalCollar (j a) (t, s)

/-- The assembled collar preserves orientation. -/
theorem preserves_collar :
    (BordismB.halfLine.prod o).Preserves M.orientation (collar M P i j) := by
  rintro ⟨t, x⟩
  have hd := (isLocalDiffeomorph_collar M P i j).mdifferentiable (by simp)
  rcases P.cover x with ⟨c, z, rfl⟩ | ⟨a, s, rfl⟩
  · have hf := P.isLocalDiffeomorph_circle c
    refine Manifold.Orientation.PreservesAt.of_comp_right (j := Prod.map id (P.circle c))
      (w := (t, z)) (Manifold.Orientation.Preserves.prodMap
        (Manifold.Orientation.Preserves.id BordismB.halfLine) (P.preserves_circle c)
        mdifferentiable_id (hf.mdifferentiable (by simp)) (t, z)) ?_ (hd _)
      (((isLocalDiffeomorph_prodMap hf).mdifferentiable (by simp)) _)
    have h : collar M P i j ∘ Prod.map id (P.circle c) = M.circleCollar (i c) :=
      funext (collar_circle M P i j c)
    rw [h]
    exact M.preserves_circleCollar (i c) (t, z)
  · have hf := P.isLocalDiffeomorph_interval a
    refine Manifold.Orientation.PreservesAt.of_comp_right (j := Prod.map id (P.interval a))
      (w := (t, s)) (Manifold.Orientation.Preserves.prodMap
        (Manifold.Orientation.Preserves.id BordismB.halfLine) (P.preserves_interval a)
        mdifferentiable_id (hf.mdifferentiable (by simp)) (t, s)) ?_ (hd _)
      (((isLocalDiffeomorph_prodMap hf).mdifferentiable (by simp)) _)
    have h : collar M P i j ∘ Prod.map id (P.interval a) = M.intervalCollar (j a) :=
      funext (collar_interval M P i j a)
    rw [h]
    exact M.preserves_intervalCollar (j a) (t, s)

/-- The assembled collar is injective when different pieces are different marks. -/
theorem injective_collar {i : γ → δ} {j : α → β} (hi : Injective i) (hj : Injective j) :
    Injective (collar M P i j) := by
  rintro ⟨t, x⟩ ⟨t', x'⟩ h
  rcases P.cover x with ⟨c, z, rfl⟩ | ⟨a, s, rfl⟩ <;>
    rcases P.cover x' with ⟨c', z', rfl⟩ | ⟨a', s', rfl⟩
  · have h' := (collar_circle M P i j c (t, z)).symm.trans
      (h.trans (collar_circle M P i j c' (t', z')))
    obtain rfl : c = c' := by_contra fun hne =>
      Set.disjoint_left.1 (M.disjoint_circle (hi.ne hne)) ⟨_, rfl⟩ ⟨_, h'.symm⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (M.injective_circleCollar _ h')
    rfl
  · have h' := (collar_circle M P i j c (t, z)).symm.trans
      (h.trans (collar_interval M P i j a' (t', s')))
    exact (Set.disjoint_left.1 (M.disjoint_circle_interval _ _) ⟨_, rfl⟩ ⟨_, h'.symm⟩).elim
  · have h' := (collar_interval M P i j a (t, s)).symm.trans
      (h.trans (collar_circle M P i j c' (t', z')))
    exact (Set.disjoint_left.1 (M.disjoint_circle_interval _ _) ⟨_, rfl⟩ ⟨_, h'⟩).elim
  · have h' := (collar_interval M P i j a (t, s)).symm.trans
      (h.trans (collar_interval M P i j a' (t', s')))
    obtain rfl : a = a' := by_contra fun hne =>
      Set.disjoint_left.1 (M.disjoint_interval (hj.ne hne)) ⟨_, rfl⟩ ⟨_, h'.symm⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (M.injective_intervalCollar _ h')
    rfl

/-- Collars assembled from different marks have disjoint ranges. -/
theorem disjoint_range_collar {X' : Type} [TopologicalSpace X']
    [ChartedSpace (EuclideanHalfSpace 1) X'] [IsManifold (𝓡∂ 1) ∞ X']
    {o' : Manifold.Orientation (𝓡∂ 1) X'} {γ' α' : Type} (Q : CurvePieces o' γ' α') {i : γ → δ}
    {j : α → β} {i' : γ' → δ} {j' : α' → β} (hi : ∀ c c', i c ≠ i' c') (hj : ∀ a a', j a ≠ j' a') :
    Disjoint (range (collar M P i j)) (range (collar M Q i' j')) := by
  rw [Set.disjoint_left]
  rintro _ ⟨⟨t, x⟩, rfl⟩ ⟨⟨t', x'⟩, h⟩
  rcases P.cover x with ⟨c, z, rfl⟩ | ⟨a, s, rfl⟩ <;>
    rcases Q.cover x' with ⟨c', z', rfl⟩ | ⟨a', s', rfl⟩
  · exact Set.disjoint_left.1 (M.disjoint_circle (hi c c'))
      ⟨_, (collar_circle M P i j c (t, z)).symm⟩
      ⟨_, (collar_circle M Q i' j' c' (t', z')).symm.trans h⟩
  · exact Set.disjoint_left.1 (M.disjoint_circle_interval (i c) (j' a'))
      ⟨_, (collar_circle M P i j c (t, z)).symm⟩
      ⟨_, (collar_interval M Q i' j' a' (t', s')).symm.trans h⟩
  · exact Set.disjoint_left.1 (M.disjoint_circle_interval (i' c') (j a))
      ⟨_, (collar_circle M Q i' j' c' (t', z')).symm.trans h⟩
      ⟨_, (collar_interval M P i j a (t, s)).symm⟩
  · exact Set.disjoint_left.1 (M.disjoint_interval (hj a a'))
      ⟨_, (collar_interval M P i j a (t, s)).symm⟩
      ⟨_, (collar_interval M Q i' j' a' (t', s')).symm.trans h⟩

end Collar

/-- A corner of the collar of the unit interval lies over an end point of the interval. -/
theorem of_mem_stripCorners {p : EuclideanHalfSpace 1 × Icc (0 : ℝ) 1} (hp : p ∈ stripCorners) :
    p.1 = Manifold.halfLineMk 0 ∧ p.2 ∈ (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) := by
  have h : (stripCoord p).im = 0 ∧ ((stripCoord p).re = 0 ∨ (stripCoord p).re = 1) := by
    rcases hp with hp | hp <;> simp [hp]
  refine ⟨Manifold.halfLine_ext
    (h.1.trans (Manifold.halfLineCoord_mk_of_nonneg le_rfl).symm), ?_⟩
  rw [boundary_Icc]
  exact h.2.imp (fun h => Subtype.ext h) fun h => Subtype.ext h

section Bordism

variable {X Y : CompactOrientedCurve} {γ γ' α α' δ β : Type} (P : CurvePieces X.orientation γ α)
  (Q : CurvePieces (-Y.orientation) γ' α') (e : γ ⊕ γ' ≃ δ) (f : α ⊕ α' ≃ β)

/-- The open-closed cobordism of a marked surface whose marks are divided into the pieces of an
incoming and of an outgoing one-manifold: the same oriented surface, with the marks as ends. -/
def toBordism (M : MarkedSurface δ β) : OpenClosedBordism X Y where
  carrier := M.carrier
  orientation := M.orientation
  inEnd x := collar M P (e ∘ Sum.inl) (f ∘ Sum.inl) (Manifold.halfLineMk 0, x)
  outEnd y := collar M Q (e ∘ Sum.inr) (f ∘ Sum.inr) (Manifold.halfLineMk 0, y)
  exists_collars := by
    refine ⟨collar M P (e ∘ Sum.inl) (f ∘ Sum.inl), collar M Q (e ∘ Sum.inr) (f ∘ Sum.inr),
      ⟨isLocalDiffeomorph_collar _ _ _ _, injective_collar _ _ (e.injective.comp Sum.inl_injective)
        (f.injective.comp Sum.inl_injective), preserves_collar _ _ _ _, fun _ => rfl⟩,
      ⟨isLocalDiffeomorph_collar _ _ _ _, injective_collar _ _ (e.injective.comp Sum.inr_injective)
        (f.injective.comp Sum.inr_injective), ?_, fun _ => rfl⟩,
      disjoint_range_collar _ _ _ (fun _ _ h => Sum.inl_ne_inr (e.injective h))
        fun _ _ h => Sum.inl_ne_inr (f.injective h)⟩
    refine Manifold.Orientation.neg_preserves_iff.1 ?_
    rw [← Manifold.Orientation.prod_neg]
    exact preserves_collar _ _ _ _
  corner_mem w hw := by
    obtain ⟨b, ⟨t, s⟩, hp, rfl⟩ := M.corner_mem w hw
    obtain ⟨rfl, hs⟩ := of_mem_stripCorners hp
    obtain ⟨a | a, rfl⟩ := f.surjective b
    · exact Or.inl ⟨P.interval a s,
        ((P.isLocalDiffeomorph_interval a s).isBoundaryPoint_iff (by simp)).1 hs,
        collar_interval M P (e ∘ Sum.inl) (f ∘ Sum.inl) a (Manifold.halfLineMk 0, s)⟩
    · exact Or.inr ⟨Q.interval a s,
        ((Q.isLocalDiffeomorph_interval a s).isBoundaryPoint_iff (by simp)).1 hs,
        collar_interval M Q (e ∘ Sum.inr) (f ∘ Sum.inr) a (Manifold.halfLineMk 0, s)⟩

variable (M : MarkedSurface δ β)

/-- The incoming end runs through the incoming marked circles. -/
theorem inEnd_circle (c : γ) (z : Manifold.OverHalfSpace 1 Circle) :
    (toBordism P Q e f M).inEnd (P.circle c z) = M.circleEnd (e (Sum.inl c)) z :=
  collar_circle M P (e ∘ Sum.inl) (f ∘ Sum.inl) c (Manifold.halfLineMk 0, z)

/-- The incoming end runs through the incoming marked intervals. -/
theorem inEnd_interval (a : α) (s : Icc (0 : ℝ) 1) :
    (toBordism P Q e f M).inEnd (P.interval a s) = M.intervalEnd (f (Sum.inl a)) s :=
  collar_interval M P (e ∘ Sum.inl) (f ∘ Sum.inl) a (Manifold.halfLineMk 0, s)

/-- The outgoing end runs through the outgoing marked circles. -/
theorem outEnd_circle (c : γ') (z : Manifold.OverHalfSpace 1 Circle) :
    (toBordism P Q e f M).outEnd (Q.circle c z) = M.circleEnd (e (Sum.inr c)) z :=
  collar_circle M Q (e ∘ Sum.inr) (f ∘ Sum.inr) c (Manifold.halfLineMk 0, z)

/-- The outgoing end runs through the outgoing marked intervals. -/
theorem outEnd_interval (a : α') (s : Icc (0 : ℝ) 1) :
    (toBordism P Q e f M).outEnd (Q.interval a s) = M.intervalEnd (f (Sum.inr a)) s :=
  collar_interval M Q (e ∘ Sum.inr) (f ∘ Sum.inr) a (Manifold.halfLineMk 0, s)

/-- Marked surfaces are equivalent exactly when their cobordisms are. -/
theorem toBordism_equiv_iff (M' : MarkedSurface δ β) :
    (toBordism P Q e f M).Equiv (toBordism P Q e f M') ↔ M.Equiv M' := by
  refine exists_congr fun ψ => and_congr Iff.rfl ⟨fun ⟨hi, ho⟩ => ⟨fun c z => ?_, fun a s => ?_⟩,
    fun ⟨hc, ha⟩ => ⟨fun x => ?_, fun y => ?_⟩⟩
  · obtain ⟨c | c, rfl⟩ := e.surjective c
    · rw [← inEnd_circle P Q e f M, ← inEnd_circle P Q e f M']
      exact hi _
    · rw [← outEnd_circle P Q e f M, ← outEnd_circle P Q e f M']
      exact ho _
  · obtain ⟨a | a, rfl⟩ := f.surjective a
    · rw [← inEnd_interval P Q e f M, ← inEnd_interval P Q e f M']
      exact hi _
    · rw [← outEnd_interval P Q e f M, ← outEnd_interval P Q e f M']
      exact ho _
  · rcases P.cover x with ⟨c, z, rfl⟩ | ⟨a, s, rfl⟩
    · rw [inEnd_circle, inEnd_circle]
      exact hc _ _
    · rw [inEnd_interval, inEnd_interval]
      exact ha _ _
  · rcases Q.cover y with ⟨c, z, rfl⟩ | ⟨a, s, rfl⟩
    · rw [outEnd_circle, outEnd_circle]
      exact hc _ _
    · rw [outEnd_interval, outEnd_interval]
      exact ha _ _

/-- Every cobordism between these ends is, up to equivalence, that of a marked surface. -/
theorem exists_toBordism_equiv (W : OpenClosedBordism X Y) :
    ∃ M : MarkedSurface δ β, (toBordism P Q e f M).Equiv W := by
  let N := MarkedSurface.ofBordism W P Q
  let M : MarkedSurface δ β :=
    { carrier := N.carrier
      orientation := N.orientation
      circleCollar := N.circleCollar ∘ e.symm
      intervalCollar := N.intervalCollar ∘ f.symm
      isLocalDiffeomorph_circleCollar := fun c => N.isLocalDiffeomorph_circleCollar (e.symm c)
      isLocalDiffeomorph_intervalCollar := fun a => N.isLocalDiffeomorph_intervalCollar (f.symm a)
      injective_circleCollar := fun c => N.injective_circleCollar (e.symm c)
      injective_intervalCollar := fun a => N.injective_intervalCollar (f.symm a)
      preserves_circleCollar := fun c => N.preserves_circleCollar (e.symm c)
      preserves_intervalCollar := fun a => N.preserves_intervalCollar (f.symm a)
      disjoint_circle := fun _ _ h => N.disjoint_circle (e.symm.injective.ne h)
      disjoint_interval := fun _ _ h => N.disjoint_interval (f.symm.injective.ne h)
      disjoint_circle_interval := fun c a => N.disjoint_circle_interval (e.symm c) (f.symm a)
      corner_mem := fun w hw =>
        have ⟨a, p, hp, h⟩ := N.corner_mem w hw
        ⟨f a, p, hp, by rwa [comp_apply, f.symm_apply_apply]⟩ }
  have hc : ∀ c z, M.circleEnd (e c) z = N.circleEnd c z := fun c z =>
    congrArg (fun c => N.circleEnd c z) (e.symm_apply_apply c)
  have ha : ∀ a s, M.intervalEnd (f a) s = N.intervalEnd a s := fun a s =>
    congrArg (fun a => N.intervalEnd a s) (f.symm_apply_apply a)
  refine ⟨M, Diffeomorph.refl _ _ _, Manifold.Orientation.preserves_diffeomorph_refl _,
    fun x => ?_, fun y => ?_⟩
  · rcases P.cover x with ⟨c, z, rfl⟩ | ⟨a, s, rfl⟩
    · exact (inEnd_circle P Q e f M c z).trans
        ((hc _ _).trans (MarkedSurface.circleEnd_ofBordism_inl W P Q c z))
    · exact (inEnd_interval P Q e f M a s).trans
        ((ha _ _).trans (MarkedSurface.intervalEnd_ofBordism_inl W P Q a s))
  · rcases Q.cover y with ⟨c, z, rfl⟩ | ⟨a, s, rfl⟩
    · exact (outEnd_circle P Q e f M c z).trans
        ((hc _ _).trans (MarkedSurface.circleEnd_ofBordism_inr W P Q c z))
    · exact (outEnd_interval P Q e f M a s).trans
        ((ha _ _).trans (MarkedSurface.intervalEnd_ofBordism_inr W P Q a s))

end Bordism

/-- Equivalence of marked surfaces, as a setoid. -/
def markedSetoid (δ β : Type) : Setoid (MarkedSurface δ β) where
  r := MarkedSurface.Equiv
  iseqv :=
    { refl := fun _ => ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.preserves_diffeomorph_refl _,
        fun _ _ => rfl, fun _ _ => rfl⟩
      symm := fun ⟨ψ, ho, hc, ha⟩ => ⟨ψ.symm, ho.diffeomorph_symm,
        fun c z => ψ.symm_apply_eq.2 (hc c z).symm, fun a s => ψ.symm_apply_eq.2 (ha a s).symm⟩
      trans := fun ⟨ψ, ho, hc, ha⟩ ⟨ψ', ho', hc', ha'⟩ => ⟨ψ.trans ψ', ho.diffeomorph_trans ho',
        fun c z => (congrArg ψ' (hc c z)).trans (hc' c z),
        fun a s => (congrArg ψ' (ha a s)).trans (ha' a s)⟩ }

/-- **Marked surfaces are open-closed cobordisms.**  When the marks are divided into the pieces of
an incoming one-manifold `X` and an outgoing one `Y`, reading the marks as ends is a bijection from
the marked surfaces up to equivalence to the cobordisms from `X` to `Y` up to equivalence. -/
def homEquiv {X Y : CompactOrientedCurve} {γ γ' α α' δ β : Type}
    (P : CurvePieces X.orientation γ α) (Q : CurvePieces (-Y.orientation) γ' α')
    (e : γ ⊕ γ' ≃ δ) (f : α ⊕ α' ≃ β) :
    Quotient (markedSetoid δ β) ≃ OpenClosedBordism.Hom X Y :=
  Equiv.ofBijective (Quotient.lift (fun M => OpenClosedBordism.Hom.mk (toBordism P Q e f M))
    fun _ _ h => OpenClosedBordism.Hom.mk_eq_mk_iff.2
      ((toBordism_equiv_iff P Q e f _ _).2 h)) <| by
    refine ⟨fun x y => ?_, fun w => ?_⟩
    · refine Quotient.inductionOn₂ x y fun M M' h => Quotient.sound ?_
      exact (toBordism_equiv_iff P Q e f _ _).1 (OpenClosedBordism.Hom.mk_eq_mk_iff.1 h)
    · obtain ⟨W, rfl⟩ := w.exists_rep
      obtain ⟨M, hM⟩ := exists_toBordism_equiv P Q e f W
      exact ⟨Quotient.mk _ M, OpenClosedBordism.Hom.mk_eq_mk_iff.2 hM⟩

/-- Pieces may be renamed. -/
theorem nonempty_curvePieces_of_equiv {X : CompactOrientedCurve} {γ α δ β : Type}
    (P : CurvePieces X.orientation γ α) (e : γ ≃ δ) (f : α ≃ β) :
    Nonempty (CurvePieces X.orientation δ β) :=
  ⟨{ circle := P.circle ∘ e.symm
     interval := P.interval ∘ f.symm
     isLocalDiffeomorph_circle := fun c => P.isLocalDiffeomorph_circle (e.symm c)
     isLocalDiffeomorph_interval := fun a => P.isLocalDiffeomorph_interval (f.symm a)
     injective_circle := fun c => P.injective_circle (e.symm c)
     injective_interval := fun a => P.injective_interval (f.symm a)
     preserves_circle := fun c => P.preserves_circle (e.symm c)
     preserves_interval := fun a => P.preserves_interval (f.symm a)
     disjoint_circle := fun _ _ h => P.disjoint_circle (e.symm.injective.ne h)
     disjoint_interval := fun _ _ h => P.disjoint_interval (f.symm.injective.ne h)
     disjoint_circle_interval := fun c a => P.disjoint_circle_interval (e.symm c) (f.symm a)
     cover := fun x => (P.cover x).imp
      (fun ⟨c, h⟩ => ⟨e c, by rwa [comp_apply, e.symm_apply_apply]⟩)
      fun ⟨a, h⟩ => ⟨f a, by rwa [comp_apply, f.symm_apply_apply]⟩ }⟩

/-- Any finite families of circles and intervals are the pieces of some compact oriented
one-manifold, their disjoint union. -/
theorem exists_curvePieces (δ β : Type) [Finite δ] [Finite β] :
    ∃ X : CompactOrientedCurve, Nonempty (CurvePieces X.orientation δ β) := by
  have h0 : IsEmpty (PLift ((1 : Fin 2) = 0)) := ⟨fun h => absurd h.down (by decide)⟩
  have h1 : IsEmpty (PLift ((0 : Fin 2) = 1)) := ⟨fun h => absurd h.down (by decide)⟩
  have opt (a : Fin 2) (T : Type) : PLift (a = a) ⊕ T ≃ Option T :=
    ⟨Sum.elim (fun _ => none) some, fun x => x.elim (Sum.inl ⟨rfl⟩) Sum.inr,
      by rintro (_ | _) <;> rfl, by rintro (_ | _) <;> rfl⟩
  induction δ using Finite.induction_empty_option with
  | of_equiv e h =>
    obtain ⟨X, ⟨P⟩⟩ := h
    exact ⟨X, nonempty_curvePieces_of_equiv P e (Equiv.refl β)⟩
  | h_empty =>
    induction β using Finite.induction_empty_option with
    | of_equiv f h =>
      obtain ⟨X, ⟨P⟩⟩ := h
      exact ⟨X, nonempty_curvePieces_of_equiv P (Equiv.refl _) f⟩
    | h_empty => exact ⟨CompactOrientedCurve.empty, ⟨CurvePieces.ofIsEmpty⟩⟩
    | h_option h =>
      obtain ⟨X, ⟨P⟩⟩ := h
      exact ⟨CompactOrientedCurve.interval.sum X, nonempty_curvePieces_of_equiv
        (CurvePieces.ofInterval.sum P) (Equiv.emptySum _ _) (opt 1 _)⟩
  | h_option h =>
    obtain ⟨X, ⟨P⟩⟩ := h
    exact ⟨CompactOrientedCurve.circle.sum X, nonempty_curvePieces_of_equiv
      (CurvePieces.ofCircle.sum P) (opt 0 _) (Equiv.emptySum _ _)⟩

/-- For any finite families of circles and intervals, the marked surfaces up to equivalence are the
open-closed cobordisms from their disjoint union to the empty one-manifold up to equivalence. -/
theorem exists_homEquiv (δ β : Type) [Finite δ] [Finite β] :
    ∃ (X : CompactOrientedCurve) (P : CurvePieces X.orientation δ β)
      (Φ : Quotient (markedSetoid δ β) ≃ OpenClosedBordism.Hom X CompactOrientedCurve.empty),
      ∀ M, Φ (Quotient.mk _ M) = OpenClosedBordism.Hom.mk
        (toBordism P CurvePieces.ofIsEmpty (Equiv.sumEmpty δ Empty) (Equiv.sumEmpty β Empty) M) :=
  have ⟨X, ⟨P⟩⟩ := exists_curvePieces δ β
  ⟨X, P, homEquiv P CurvePieces.ofIsEmpty (Equiv.sumEmpty δ Empty) (Equiv.sumEmpty β Empty),
    fun _ => rfl⟩

/-- A chart of a surface with corners contains at most one corner. -/
theorem eq_of_isCornerPoint {W : Type} [TopologicalSpace W] [ChartedSpace QuarterSpace W]
    [IsManifold Manifold.quarterPlane ∞ W] {w x y : W} (hx : x ∈ (chartAt QuarterSpace w).source)
    (hy : y ∈ (chartAt QuarterSpace w).source) (hx' : Manifold.IsCornerPoint x)
    (hy' : Manifold.IsCornerPoint y) : x = y := by
  set φ := chartAt QuarterSpace w with hφ
  have key {z : W} (hz : z ∈ φ.source) (hz' : Manifold.IsCornerPoint z) :
      Manifold.quarterPlane (φ z) = 0 := by
    have hd : IsLocalDiffeomorphAt Manifold.quarterPlane Manifold.quarterPlane ∞ φ z :=
      ⟨{ φ.toPartialEquiv with
          open_source := φ.open_source
          open_target := φ.open_target
          contMDiffOn_toFun := contMDiffOn_chart
          contMDiffOn_invFun := contMDiffOn_chart_symm }, hz, fun _ _ => rfl⟩
    exact hd.isCornerPoint_iff.2 hz'
  exact φ.injOn hx hy (Manifold.quarterPlane.injective ((key hx hx').trans (key hy hy').symm))

variable {δ β : Type} (M : MarkedSurface δ β)

include M

/-- A marked surface has finitely many marked intervals. -/
theorem finite_intervals : Finite β := by
  have hfin : {w : M.carrier | Manifold.IsCornerPoint w}.Finite := by
    obtain ⟨t, -, ht⟩ := (isCompact_univ (X := M.carrier)).elim_nhds_subcover
      (fun w => (chartAt QuarterSpace w).source) fun w _ => chart_source_mem_nhds _ w
    refine (t.finite_toSet.biUnion
      (t := fun w => {x | Manifold.IsCornerPoint x ∧ x ∈ (chartAt QuarterSpace w).source})
      fun w _ => Set.Subsingleton.finite fun x hx y hy =>
        eq_of_isCornerPoint hx.2 hy.2 hx.1 hy.1).subset fun x hx => ?_
    obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.1 (ht (mem_univ x))
    exact mem_iUnion₂.2 ⟨w, hw, hx, hxw⟩
  have := hfin.to_subtype
  let p : EuclideanHalfSpace 1 × Icc (0 : ℝ) 1 := (Manifold.halfLineMk 0, 0)
  have hp : Manifold.IsCornerPoint p := by
    refine (Checks.isCornerPoint_prod_iff _ _).2 ⟨rfl, ?_⟩
    rw [boundary_Icc]
    exact Or.inl rfl
  refine Finite.of_injective (fun b => (⟨M.intervalCollar b p,
    (M.isLocalDiffeomorph_intervalCollar b p).isCornerPoint_iff.2 hp⟩ :
      {w : M.carrier | Manifold.IsCornerPoint w})) fun b b' h => by_contra fun hne => ?_
  exact Set.disjoint_left.1 (M.disjoint_interval hne) ⟨p, rfl⟩ ⟨p, (congrArg Subtype.val h).symm⟩

/-- A marked surface has finitely many marked circles. -/
theorem finite_circles : Finite δ := by
  have := finite_intervals M
  let N : MarkedSurface Empty β :=
    { carrier := M.carrier
      orientation := M.orientation
      circleCollar := Empty.elim
      intervalCollar := M.intervalCollar
      isLocalDiffeomorph_circleCollar := fun c => c.elim
      isLocalDiffeomorph_intervalCollar := M.isLocalDiffeomorph_intervalCollar
      injective_circleCollar := fun c => c.elim
      injective_intervalCollar := M.injective_intervalCollar
      preserves_circleCollar := fun c => c.elim
      preserves_intervalCollar := M.preserves_intervalCollar
      disjoint_circle := fun c => c.elim
      disjoint_interval := M.disjoint_interval
      disjoint_circle_interval := fun c => c.elim
      corner_mem := M.corner_mem }
  have hN : ∀ c z, M.circleEnd c z ∈ N.free := fun c z =>
    N.mem_free_iff.2 ⟨M.circleEnd_mem_edge c z, fun c => c.elim, fun a s _ h =>
      Set.disjoint_left.1 (M.disjoint_circle_interval c a) ⟨_, rfl⟩ ⟨_, h⟩⟩
  let z : Manifold.OverHalfSpace 1 Circle := Manifold.OverHalfSpace.diffeomorph 1 Circle ∞ 1
  have := N.finite_connectedComponents_free
  refine Finite.of_injective (fun c => ConnectedComponents.mk (⟨M.circleEnd c z, hN c z⟩ : N.free))
    fun c c' h => by_contra fun hne => ?_
  have hj : Continuous fun x : N.free => (⟨x.1, N.free_subset_edge x.2⟩ : M.edge) :=
    continuous_inclusion N.free_subset_edge
  have h' := ((M.isClopen_circleEnd c).preimage hj).connectedComponent_subset
    (x := ⟨M.circleEnd c z, hN c z⟩) ⟨z, rfl⟩
  obtain ⟨w, hw⟩ := h' (ConnectedComponents.coe_eq_coe'.1 h.symm)
  exact Set.disjoint_left.1 (M.disjoint_circle hne) ⟨_, hw⟩ ⟨_, rfl⟩

end Published2.Links.OpenClosed
