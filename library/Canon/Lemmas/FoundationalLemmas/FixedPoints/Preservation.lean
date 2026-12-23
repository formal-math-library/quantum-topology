import Canon.Lemmas.FoundationalLemmas.FixedPoints.Component
import Canon.Lemmas.FoundationalLemmas.FixedPoints.EquivariantLifting
import Canon.Lemmas.FoundationalLemmas.FixedPoints.Functor
import Canon.Lemmas.FoundationalLemmas.FixedPoints.LevelBijective
import Canon.Lemmas.FoundationalLemmas.FixedPoints.SlicePairs

/-!
# Pre-homotopy fixed points preserve weak equivalences between `Ω`-spectra

Let `G` be a compact group that is a Euclidean neighbourhood retract, such as a compact Lie group.
An equivariant map that is bijective on `π_m` at fixed base points for `m ≥ 1` stays so on the
spaces of equivariant maps out of `E G`, with the constant maps as base points.  As a weak
equivalence between spectra with bijective suspensions has this property on every level, its map
of pre-homotopy-fixed-point spectra is a weak equivalence (Freed–Hopkins §6.2.1).

## Main results

* `FoundationalLemmas.FixedPoints.exists_homotopic_postcomp`,
  `FoundationalLemmas.FixedPoints.homotopic_of_postcomp`: surjectivity and injectivity on loops.
* `FoundationalLemmas.FixedPoints.weakEquivalences_fixedPointsMap`: the preservation.
-/

open Set Topology Function MilnorJoin CategoryTheory
open scoped unitInterval Topology.Homotopy

noncomputable section

namespace FoundationalLemmas.FixedPoints

universe u

variable {G : Type u} [Group G] [TopologicalSpace G]
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y]

/-- The constant equivariant map at a fixed point. -/
def constPoint {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀) : EquivariantMaps G X :=
  ⟨ContinuousMap.const _ x₀, fun g _ => (hx₀ g).symm⟩

/-- Composition with an equivariant map. -/
def postcompEquivariant (f : C(X, Y)) (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) :
    C(EquivariantMaps G X, EquivariantMaps G Y) :=
  ⟨fun φ => ⟨f.comp φ.1, fun g e => (congrArg f (φ.2 g e)).trans (hf g _)⟩,
    ((ContinuousMap.continuous_postcomp f).comp continuous_subtype_val).subtype_mk _⟩

/-- The values of a loop of equivariant maps lie in the path component of the base point. -/
theorem mem_pathComponent_of_loop {k : ℕ} {x₀ : X} (p : C(Fin k → I, EquivariantMaps G X))
    {y₀ : Fin k → I} (h : ∀ e, (p y₀).1 e = x₀) (y : Fin k → I) (e : Point G) :
    (p y).1 e ∈ pathComponent x₀ := by
  have : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, unitInterval.zero_mem⟩)
  have hc : Continuous fun y => (p y).1 e :=
    (continuous_eval_const e).comp (continuous_subtype_val.comp p.continuous)
  have hj := (PathConnectedSpace.joined y₀ y).map hc
  rwa [h e] at hj

/-- The action on the path component of a fixed point. -/
@[reducible] def componentAction [ContinuousConstSMul G X] {x₀ : X}
    (hx₀ : ∀ g : G, g • x₀ = x₀) : MulAction G (pathComponent x₀) where
  smul g x := ⟨g • x.1, by
    have h : Joined x₀ x.1 := x.2
    have h' := h.map (continuous_const_smul g)
    rwa [hx₀] at h'⟩
  one_smul x := Subtype.ext (one_smul G x.1)
  mul_smul g g' x := Subtype.ext (mul_smul g g' x.1)

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [ContinuousSMul G X]
  [ContinuousSMul G Y]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [MulAction G Y] [ContinuousSMul G Y] in
/-- A family of equivariant maps with values in a component is one into the component. -/
theorem exists_toComponent {P : Type*} [TopologicalSpace P] {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀)
    (p : C(P, EquivariantMaps G X)) (h : ∀ y e, (p y).1 e ∈ pathComponent x₀) :
    letI := componentAction hx₀
    ∃ q : C(P, EquivariantMaps G (pathComponent x₀)), ∀ y e, ((q y).1 e).1 = (p y).1 e := by
  let := componentAction hx₀
  refine ⟨⟨fun y => ⟨⟨fun e => ⟨(p y).1 e, h y e⟩, (p y).1.continuous.subtype_mk _⟩,
    fun g e => Subtype.ext ((p y).2 g e)⟩, Continuous.subtype_mk ?_ _⟩, fun y e => rfl⟩
  rw [(ContinuousMap.isInducing_postcomp ⟨Subtype.val, continuous_subtype_val⟩
    IsInducing.subtypeVal).continuous_iff]
  exact continuous_subtype_val.comp p.continuous

variable (hG : IsEuclideanNeighborhoodRetract G) {f : C(X, Y)}
  (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀)
  (hbij : ∀ (m : ℕ) [Nonempty (Fin m)], Function.Bijective (f.onHomotopyGroup (Fin m) x₀))

include hG hf hx₀ hbij in
/-- A cube of equivariant maps into `Y` that starts in the component of `f x₀` and is lifted on
the boundary into the component of `x₀` lifts, after the deformation of the join into its stages,
up to a homotopy relative to the boundary. -/
theorem exists_lift_of_bijective {k : ℕ} (a : C(Cube.boundary (Fin k), EquivariantMaps G X))
    (b : C(Fin k → I, EquivariantMaps G Y))
    (hab : ∀ (y : Cube.boundary (Fin k)) (e : Point G), f ((a y).1 e) = (b y).1 e)
    (ha : ∀ y e, (a y).1 e ∈ pathComponent x₀) (hb : ∀ y e, (b y).1 e ∈ pathComponent (f x₀)) :
    ∃ (c : C(Fin k → I, EquivariantMaps G X)) (H : C(I × (Fin k → I), EquivariantMaps G Y)),
      (∀ (y : Cube.boundary (Fin k)) (e : Point G), (c y).1 e = (a y).1 (cutoff e)) ∧
      (∀ y e, (H (0, y)).1 e = f ((c y).1 e)) ∧
      (∀ y e, (H (1, y)).1 e = (b y).1 (cutoff e)) ∧
      ∀ (t : I) (y : Cube.boundary (Fin k)) (e : Point G),
        (H (t, y)).1 e = (b y).1 (cutoff e) := by
  have hy₀ : ∀ g : G, g • f x₀ = f x₀ := fun g => by rw [← hf, hx₀]
  let := componentAction hx₀
  let := componentAction hy₀
  have : ContinuousSMul G (pathComponent x₀) :=
    ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  have : ContinuousSMul G (pathComponent (f x₀)) :=
    ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  obtain ⟨a', ha'⟩ := exists_toComponent hx₀ a ha
  obtain ⟨b', hb'⟩ := exists_toComponent hy₀ b hb
  obtain ⟨c, H, hc, hH0, hH1, hH⟩ := exists_lift_equivariant (f := componentMap f x₀)
    (fun g x => Subtype.ext (hf g x.1)) a' b'
    (fun y e => Subtype.ext (by
      change f ((a' y).1 e).1 = _
      rw [ha', hb', hab]))
    (fun n => liftsUpToHomotopy_cube_slice (isWeakHomotopyEquiv_componentMap f x₀ hbij) hG k n)
  refine ⟨(postcompEquivariant (componentIncl x₀) (fun _ _ => rfl)).comp c,
    (postcompEquivariant (componentIncl (f x₀)) (fun _ _ => rfl)).comp H,
    fun y e => ?_, fun y e => ?_, fun y e => ?_, fun t y e => ?_⟩
  · exact (congrArg Subtype.val (hc y e)).trans (ha' y _)
  · exact congrArg Subtype.val (hH0 y e)
  · exact (congrArg Subtype.val (hH1 y e)).trans (hb' y _)
  · exact (congrArg Subtype.val (hH t y e)).trans (hb' y _)

omit [CompactSpace G] [T2Space G] [IsTopologicalGroup G] [ContinuousSMul G X] in
/-- A loop of equivariant maps is homotopic to its composite with the deformation of the join into
its stages. -/
theorem exists_homotopic_cutoff {k : ℕ}
    (p : GenLoop (Fin k) (EquivariantMaps G X) (constPoint hx₀)) :
    ∃ p' : GenLoop (Fin k) (EquivariantMaps G X) (constPoint hx₀),
      GenLoop.Homotopic p p' ∧ ∀ y e, (p' y).1 e = (p y).1 (cutoff e) := by
  refine ⟨⟨⟨fun y => ⟨(p y).1.comp cutoff, fun g e => ?_⟩, ?_⟩, fun y hy => ?_⟩,
    ⟨{  toFun := fun q => ⟨(p q.2).1.comp ⟨fun e => mix (e, q.1),
            continuous_mix.comp (continuous_id.prodMk continuous_const)⟩, fun g e => by
              change (p q.2).1 (mix (g • e, q.1)) = g • (p q.2).1 (mix (e, q.1))
              rw [mix_smul, (p q.2).2]⟩
        continuous_toFun := ((continuous_comp_slice continuous_mix).comp
          ((continuous_subtype_val.comp (p.1.continuous.comp continuous_snd)).prodMk
            continuous_fst)).subtype_mk _
        map_zero_left := fun y => Subtype.ext (ContinuousMap.ext fun e => by
          change (p y).1 (mix (e, 0)) = (p y).1 e
          rw [mix_zero])
        map_one_left := fun y => rfl
        prop' := fun t y hy => Subtype.ext (ContinuousMap.ext fun e => by
          have hy' : p y = constPoint hx₀ := p.2 y hy
          change (p y).1 (mix (e, t)) = (p y).1 e
          rw [hy']
          rfl) }⟩, fun y e => rfl⟩
  · change (p y).1 (cutoff (g • e)) = g • (p y).1 (cutoff e)
    rw [cutoff_smul, (p y).2]
  · exact ((ContinuousMap.continuous_precomp cutoff).comp
      (continuous_subtype_val.comp p.1.continuous)).subtype_mk _
  · exact Subtype.ext (ContinuousMap.ext fun e => by
      have hy' : p y = constPoint hx₀ := p.2 y hy
      change (p y).1 (cutoff e) = x₀
      rw [hy']
      rfl)

include hG hbij in
/-- Every loop of equivariant maps into `Y` comes, up to homotopy, from one into `X`. -/
theorem exists_homotopic_postcomp {k : ℕ} [Nonempty (Fin k)] (hy₀ : ∀ g : G, g • f x₀ = f x₀)
    (q : GenLoop (Fin k) (EquivariantMaps G Y) (constPoint hy₀)) :
    ∃ p : GenLoop (Fin k) (EquivariantMaps G X) (constPoint hx₀),
      ((postcompEquivariant f hf).comp p.1).HomotopicRel q.1 (Cube.boundary (Fin k)) := by
  have hbd : (fun _ => 0 : Fin k → I) ∈ Cube.boundary (Fin k) :=
    ⟨Classical.arbitrary _, Or.inl rfl⟩
  have hq : ∀ y ∈ Cube.boundary (Fin k), ∀ e, (q y).1 e = f x₀ := fun y hy e => by
    rw [show q y = constPoint hy₀ from q.2 y hy]
    rfl
  obtain ⟨c, H, hc, hH0, hH1, hH⟩ := exists_lift_of_bijective hG hf hx₀ hbij
    (ContinuousMap.const _ (constPoint hx₀)) q.1 (fun y e => (hq y y.2 e).symm)
    (fun _ _ => Joined.refl _) (fun y e => mem_pathComponent_of_loop q.1 (hq _ hbd) y e)
  obtain ⟨q', ⟨hqq⟩, hq'⟩ := exists_homotopic_cutoff hy₀ q
  refine ⟨⟨c, fun y hy => Subtype.ext (ContinuousMap.ext fun e => hc ⟨y, hy⟩ e)⟩,
    ContinuousMap.HomotopicRel.trans ⟨{
      toContinuousMap := H
      map_zero_left := fun y => Subtype.ext (ContinuousMap.ext fun e => hH0 y e)
      map_one_left := fun y => Subtype.ext (ContinuousMap.ext fun e =>
        (hH1 y e).trans (hq' y e).symm)
      prop' := fun t y hy => Subtype.ext (ContinuousMap.ext fun e => by
        change (H (t, y)).1 e = f ((c y).1 e)
        rw [hH t ⟨y, hy⟩ e, hc ⟨y, hy⟩ e]
        exact hq y hy (cutoff e)) }⟩ ⟨hqq.symm⟩⟩

include hG hbij in
/-- Loops of equivariant maps into `X` with homotopic images are homotopic. -/
theorem homotopic_of_postcomp {k : ℕ} [Nonempty (Fin k)]
    {p₀ p₁ : GenLoop (Fin k) (EquivariantMaps G X) (constPoint hx₀)}
    (h : ((postcompEquivariant f hf).comp p₀.1).HomotopicRel ((postcompEquivariant f hf).comp p₁.1)
      (Cube.boundary (Fin k))) :
    GenLoop.Homotopic p₀ p₁ := by
  classical
  obtain ⟨K⟩ := h
  have hp : ∀ (p : GenLoop (Fin k) (EquivariantMaps G X) (constPoint hx₀)),
      ∀ y ∈ Cube.boundary (Fin k), p y = constPoint hx₀ := fun p y hy => p.2 y hy
  have hbd : (fun _ => 0 : Fin k → I) ∈ Cube.boundary (Fin k) :=
    ⟨Classical.arbitrary _, Or.inl rfl⟩
  have htail : Continuous fun y : Fin (k + 1) → I => fun i : Fin k => y i.succ :=
    continuous_pi fun i => continuous_apply _
  have hcons : ∀ {y : Fin (k + 1) → I}, y ∈ Cube.boundary (Fin (k + 1)) → y 0 ≠ 0 →
      y 0 = 1 ∨ (fun i : Fin k => y i.succ) ∈ Cube.boundary (Fin k) := by
    rintro y ⟨i, hi⟩ h0
    induction i using Fin.cases with
    | zero => exact Or.inl (hi.resolve_left h0)
    | succ j => exact Or.inr ⟨j, hi⟩
  let a : C(Cube.boundary (Fin (k + 1)), EquivariantMaps G X) :=
    ⟨fun y => if y.1 0 = 0 then p₀ (fun i => y.1 i.succ) else p₁ (fun i => y.1 i.succ), by
      have hS : IsClosed {y : Cube.boundary (Fin (k + 1)) | y.1 0 = 0} :=
        isClosed_eq ((continuous_apply 0).comp continuous_subtype_val) continuous_const
      have hT : IsClosed {y : Cube.boundary (Fin (k + 1)) |
          y.1 0 = 1 ∨ (fun i : Fin k => y.1 i.succ) ∈ Cube.boundary (Fin k)} :=
        (isClosed_eq ((continuous_apply 0).comp continuous_subtype_val) continuous_const).union
          ((DeltaGeneratedQuillen.isClosed_boundary k).preimage (htail.comp continuous_subtype_val))
      rw [← continuousOn_univ, show (univ : Set (Cube.boundary (Fin (k + 1)))) =
          {y | y.1 0 = 0} ∪ {y | y.1 0 = 1 ∨ (fun i : Fin k => y.1 i.succ) ∈ Cube.boundary (Fin k)}
        from (eq_univ_of_forall fun y => or_iff_not_imp_left.2 (hcons y.2)).symm]
      refine ContinuousOn.union_of_isClosed
        ((p₀.1.continuous.comp (htail.comp continuous_subtype_val)).continuousOn.congr
          fun y hy => if_pos hy)
        ((p₁.1.continuous.comp (htail.comp continuous_subtype_val)).continuousOn.congr ?_) hS hT
      intro y hy
      change ite _ _ _ = _
      split
      · next h0 =>
        rcases hy with h1 | ht
        · exact absurd (h0.symm.trans h1) zero_ne_one
        · exact (hp p₀ _ ht).trans (hp p₁ _ ht).symm
      · rfl⟩
  let b : C(Fin (k + 1) → I, EquivariantMaps G Y) :=
    ⟨fun y => K (y 0, fun i => y i.succ),
      K.continuous.comp ((continuous_apply 0).prodMk htail)⟩
  have hab : ∀ y : Cube.boundary (Fin (k + 1)), ∀ e : Point G, f ((a y).1 e) = (b y.1).1 e := by
    intro y e
    change f ((ite _ _ _ : EquivariantMaps G X).1 e) = (K (y.1 0, _)).1 e
    split
    · next h0 =>
      rw [h0, K.apply_zero]
      rfl
    · next h0 =>
      rcases hcons y.2 h0 with h1 | ht
      · rw [h1, K.apply_one]
        rfl
      · rw [K.eq_fst _ ht, hp p₁ _ ht]
        exact (congrArg (fun φ : EquivariantMaps G X => f (φ.1 e)) (hp p₀ _ ht)).symm
  have ha : ∀ y e, (a y).1 e ∈ pathComponent x₀ := by
    intro y e
    change (ite _ _ _ : EquivariantMaps G X).1 e ∈ _
    split
    · exact mem_pathComponent_of_loop p₀.1 (y₀ := fun _ => 0)
        (fun e' => by rw [show p₀.1 _ = _ from hp p₀ _ hbd]; rfl) _ e
    · exact mem_pathComponent_of_loop p₁.1 (y₀ := fun _ => 0)
        (fun e' => by rw [show p₁.1 _ = _ from hp p₁ _ hbd]; rfl) _ e
  have hb : ∀ y e, (b y).1 e ∈ pathComponent (f x₀) := fun y e =>
    mem_pathComponent_of_loop b (y₀ := fun _ => 0) (fun e' => by
      change (K (0, _)).1 e' = _
      rw [K.apply_zero]
      change f ((p₀ _).1 e') = _
      rw [hp p₀ _ hbd]
      rfl) y e
  obtain ⟨c, -, hc, -, -, -⟩ := exists_lift_of_bijective hG hf hx₀ hbij a b hab ha hb
  obtain ⟨p₀', h₀, hp₀'⟩ := exists_homotopic_cutoff hx₀ p₀
  obtain ⟨p₁', h₁, hp₁'⟩ := exists_homotopic_cutoff hx₀ p₁
  refine h₀.trans (ContinuousMap.HomotopicRel.trans ⟨{
    toFun := fun q => c (Fin.cons (α := fun _ => I) q.1 q.2)
    continuous_toFun := c.continuous.comp (continuous_pi (Fin.cases
      (by simpa only [Fin.cons_zero] using continuous_fst) fun i => by
        simp only [Fin.cons_succ]
        exact (continuous_apply i).comp continuous_snd))
    map_zero_left := fun s => Subtype.ext (ContinuousMap.ext fun e => by
      refine (hc ⟨_, 0, Or.inl (Fin.cons_zero _ _)⟩ e).trans ?_
      simpa [a] using (hp₀' s e).symm)
    map_one_left := fun s => Subtype.ext (ContinuousMap.ext fun e => by
      refine (hc ⟨_, 0, Or.inr (Fin.cons_zero _ _)⟩ e).trans ?_
      simpa [a] using (hp₁' s e).symm)
    prop' := fun t s hs => Subtype.ext (ContinuousMap.ext fun e => by
      obtain ⟨i, hi⟩ := hs
      change (c (Fin.cons (α := fun _ => I) t s)).1 e = (p₀' s).1 e
      refine (hc ⟨_, i.succ, hi⟩ e).trans ?_
      rw [hp₀']
      change (ite _ (p₀ s) (p₁ s) : EquivariantMaps G X).1 _ = _
      split
      · rfl
      · rw [hp p₁ s ⟨i, hi⟩, hp p₀ s ⟨i, hi⟩]) }⟩ h₁.symm)

end FoundationalLemmas.FixedPoints

namespace FoundationalLemmas.FixedPoints

universe v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G]

/-- For spectra with bijective suspensions, and a compact group `G` that is a Euclidean
neighbourhood retract, pre-homotopy fixed points take Borel weak equivalences to weak
equivalences of spectra. -/
theorem weakEquivalences_fixedPointsMap (hG : IsEuclideanNeighborhoodRetract G)
    {X Y : GSpectrum.{v} G} (hX : HasBijectiveSuspensions X.toSequentialSpectrum)
    (hY : HasBijectiveSuspensions Y.toSequentialSpectrum) (f : X ⟶ Y)
    (hf : GSpectrum.borelWeakEquivalences G f) :
    SequentialSpectrum.weakEquivalences ((fixedPointsFunctor G).map f) := by
  refine fun n => bijective_homotopyGroupMap_of_levels _ n fun j => ?_
  have key : ∀ (k m : ℕ) [Nonempty (Fin m)],
      Function.Bijective ((fixedPointsMap f).mapHomotopyGroup k m) := by
    intro k m _
    let : MulAction G (X.space k) :=
      { smul := X.act k, one_smul := X.act_one k, mul_smul := X.act_mul k }
    let : MulAction G (Y.space k) :=
      { smul := Y.act k, one_smul := Y.act_one k, mul_smul := Y.act_mul k }
    have : ContinuousSMul G (X.space k) := ⟨X.continuous_act k⟩
    have : ContinuousSMul G (Y.space k) := ⟨Y.continuous_act k⟩
    let φ := SequentialSpectrum.Hom.app f.hom k
    have hbase : φ (X.base k) = Y.base k := f.hom.app_base k
    have hbij : ∀ (m : ℕ) [Nonempty (Fin m)],
        Function.Bijective (φ.onHomotopyGroup (Fin m) (X.base k)) := by
      intro m _
      have h := bijective_mapHomotopyGroup_of_weakEquivalences hX hY hf k m
      refine ⟨?_, ?_⟩
      · rintro ⟨p⟩ ⟨q⟩ hpq
        exact h.1 (Quotient.sound (Quotient.exact hpq :))
      · rintro ⟨q⟩
        obtain ⟨⟨p⟩, hp⟩ := h.2 ⟦⟨q.1, fun y hy => (q.2 y hy).trans hbase⟩⟧
        exact ⟨⟦p⟧, Quotient.sound (Quotient.exact hp :)⟩
    have hy₀ : ∀ g : G, g • φ (X.base k) = φ (X.base k) := fun g => by
      rw [hbase]; exact Y.act_base k g
    refine ⟨?_, ?_⟩
    · rintro ⟨p⟩ ⟨q⟩ hpq
      exact Quotient.sound (homotopic_of_postcomp hG (f := φ) (x₀ := X.base k)
        (f.hom_act k) (X.act_base k) hbij (Quotient.exact hpq :))
    · rintro ⟨q⟩
      obtain ⟨p, hp⟩ := exists_homotopic_postcomp hG (f := φ) (x₀ := X.base k)
        (f.hom_act k) (X.act_base k) hbij hy₀ ⟨q.1, fun y hy => (q.2 y hy).trans
          (Subtype.ext (ContinuousMap.ext fun _ => hbase.symm))⟩
      exact ⟨⟦p⟧, Quotient.sound hp⟩
  exact key _ _

end FoundationalLemmas.FixedPoints
