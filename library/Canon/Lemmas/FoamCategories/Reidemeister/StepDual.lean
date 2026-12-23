/-
The step back of a coloured cycle step as its dual.
-/
import Canon.Lemmas.FoamCategories.Sweep.LevelChoices
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepEntries
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepMirror

/-!
# Steps back are dual to steps

In a coloured slab foam between fillable colourings the positive arcs lead from the points where
they enter to the points where they leave, one to one.  So the circles of the step back are those
of the step, whatever the references are, and the weights of the two are the same up to a factor of
the coloured webs alone: the colour matrix of the step back is the transposed one, read with these
factors.

* `FoamCat.exists_sink`: arcs lead out of a point where none ends.
* `FoamCat.exists_paths`: the paths of the positive arcs.
* `FoamCat.openCircleCount_symm`: the circles of the step back.
* `FoamCat.transferWeight_mul_symm`: the weight there and back.
* `FoamCat.dualFactor`: a factor for each coloured web.
* `FoamCat.transferWeight_mul_dualFactor`: weights of foams there and back.
* `FoamCat.colourMatrix_symm_mul_dualFactor`: **the step back is dual to the step**.
-/

open GlFoam Triangulation LinkPoly.FoamEvaluation

namespace FoamCat

section Paths

variable {V E : Type*} {s t : E → V}

/-- Arcs read backwards join the same points. -/
theorem eqvGen_arcStep_swap {v w : V} (h : Relation.EqvGen (ArcStep s t) v w) :
    Relation.EqvGen (ArcStep t s) v w := by
  induction h with
  | rel v w h =>
    obtain ⟨e, hs, ht⟩ := h
    exact (Relation.EqvGen.rel _ _ ⟨e, ht, hs⟩).symm _ _
  | refl v => exact .refl _
  | symm _ _ _ ih => exact ih.symm _ _
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂

/-- From a point where no arc ends finitely many arcs lead to one where none starts. -/
theorem exists_sink [Finite E] (ht : Function.Injective t) {x : E} (hx : ∀ e, t e ≠ s x) :
    ∃ y, (∀ e, s e ≠ t y) ∧ Relation.EqvGen (ArcStep s t) (s x) (t y) := by
  by_contra hno
  have next : ∀ e : {e : E // Relation.EqvGen (ArcStep s t) (s x) (s e)},
      ∃ e' : {e : E // Relation.EqvGen (ArcStep s t) (s x) (s e)}, s e'.1 = t e.1 := fun e => by
    have h : Relation.EqvGen (ArcStep s t) (s x) (t e.1) :=
      e.2.trans _ _ _ (.rel _ _ ⟨e.1, rfl, rfl⟩)
    obtain ⟨e', he'⟩ : ∃ e', s e' = t e.1 := by
      by_contra hne
      exact hno ⟨e.1, fun e' he' => hne ⟨e', he'⟩, h⟩
    exact ⟨⟨e', he' ▸ h⟩, he'⟩
  choose f hf using next
  have hinj : Function.Injective f := fun a b hab =>
    Subtype.ext (ht ((hf a).symm.trans (hab ▸ hf b)))
  obtain ⟨e, he⟩ := Finite.injective_iff_surjective.1 hinj ⟨x, .refl _⟩
  exact hx e.1 ((hf e).symm.trans (by rw [he]))

end Paths

variable {Γ Γ' : PlaneWeb} {N : ℕ}

section Slab

variable {i j : Fin N} {W : SlabFoam Γ Γ'} {y : Colouring N W.toFoam}
  {R : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ → Prop}

/-- **The paths of the positive arcs** lead from the points of the planes where the arcs enter to
those where they leave, one to one. -/
theorem exists_paths (hb : FoamBetween.IsFillable (W.bottomPigments y))
    (ht : FoamBetween.IsFillable (W.topPigments y)) (hR : SlabFoam.HasArcs y i j R) :
    ∃ (ι : Type) (sP tP : ι → (ℝ × ℝ) × ℝ), Function.Injective sP ∧ Function.Injective tP ∧
      (∀ x, Relation.EqvGen R (sP x) (tP x)) ∧
      (∀ v : (ℝ × ℝ) × ℝ, (∃ x, sP x = v) ↔
        (v.2 = 0 ∧ v.1 ∈ y.startsAt i j 0) ∨ (v.2 = 1 ∧ v.1 ∈ y.startsAt i j 1)) ∧
      ∀ v : (ℝ × ℝ) × ℝ, (∃ x, tP x = v) ↔
        (v.2 = 0 ∧ v.1 ∈ y.endsAt i j 0) ∨ (v.2 = 1 ∧ v.1 ∈ y.endsAt i j 1) := by
  have ho := SlabFoam.isOpenArcs_of_fillable (i := i) (j := j) hb ht
  let s := fun x : y.PositiveSides i j => head W.vertex x.1
  let t := fun x : y.PositiveSides i j => tail W.vertex x.1
  let Starts : Set ((ℝ × ℝ) × ℝ) :=
    {v | (v.2 = 0 ∧ v.1 ∈ y.startsAt i j 0) ∨ (v.2 = 1 ∧ v.1 ∈ y.startsAt i j 1)}
  have hdis := fun z hz =>
    Set.disjoint_left.1 (SlabFoam.disjoint_startsAt_endsAt W y i j (z := z) hz)
  have start : ∀ v ∈ Starts, (∃ x, s x = v) ∧ ∀ e, t e ≠ v := by
    rintro ⟨p, z⟩ hv
    obtain ⟨hz, x, hx⟩ : (z = 0 ∨ z = 1) ∧ p ∈ y.startsAt i j z := by
      rcases hv with ⟨rfl, hv⟩ | ⟨rfl, hv⟩
      exacts [⟨.inl rfl, hv⟩, ⟨.inr rfl, hv⟩]
    exact ⟨⟨x, hx⟩, fun e he => hdis z hz ⟨x, hx⟩ ⟨e, he⟩⟩
  have sink : ∀ x, (∀ e, s e ≠ t x) →
      ((t x).2 = 0 ∧ (t x).1 ∈ y.endsAt i j 0) ∨ ((t x).2 = 1 ∧ (t x).1 ∈ y.endsAt i j 1) := by
    intro x hx
    have hz := W.height_mem x.1.1 x.1.2
    rcases eq_or_lt_of_le hz.1 with h₀ | h₀
    · exact .inl ⟨h₀.symm, x, Prod.ext rfl h₀.symm⟩
    rcases eq_or_lt_of_le hz.2 with h₁ | h₁
    · exact .inr ⟨h₁, x, Prod.ext rfl h₁⟩
    obtain ⟨e, he⟩ := ho.next x ⟨h₀, h₁⟩
    exact absurd he (hx e)
  have source : ∀ x, (∀ e, t e ≠ s x) → s x ∈ Starts := by
    intro x hx
    have hz := W.height_mem x.1.1 (x.1.2 + 1)
    rcases eq_or_lt_of_le hz.1 with h₀ | h₀
    · exact .inl ⟨h₀.symm, x, Prod.ext rfl h₀.symm⟩
    rcases eq_or_lt_of_le hz.2 with h₁ | h₁
    · exact .inr ⟨h₁, x, Prod.ext rfl h₁⟩
    obtain ⟨e, he⟩ := ho.prev x ⟨h₀, h₁⟩
    exact absurd he (hx e)
  have lead : ∀ v : Starts, ∃ x, (∀ e, s e ≠ t x) ∧ Relation.EqvGen (ArcStep s t) v.1 (t x) := by
    rintro ⟨v, hv⟩
    obtain ⟨⟨x, rfl⟩, hx⟩ := start v hv
    exact exists_sink ho.end_injective hx
  choose f hf hpath using lead
  have arcs : ∀ {v w}, Relation.EqvGen (ArcStep s t) v w → Relation.EqvGen R v w := by
    intro v w h
    induction h with
    | rel v w h =>
      obtain ⟨e, rfl, rfl⟩ := h
      obtain ⟨a, b, hab, he⟩ := hR.1 e.1 e.2.1
      rcases Sym2.eq_iff.1 he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · refine (Relation.EqvGen.rel _ _ ?_).symm _ _
        rwa [show t e = a from h₁, show s e = b from h₂]
      · refine .rel _ _ ?_
        rwa [show t e = b from h₁, show s e = a from h₂]
    | refl v => exact .refl _
    | symm _ _ _ ih => exact ih.symm _ _
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂
  refine ⟨Starts, Subtype.val, fun v => t (f v), Subtype.val_injective, fun v w h => ?_,
    fun v => arcs (hpath v), fun v => ⟨fun ⟨x, hx⟩ => hx ▸ x.2, fun hv => ⟨⟨v, hv⟩, rfl⟩⟩,
    fun v => ⟨fun ⟨x, hx⟩ => hx ▸ sink (f x) (hf x), fun hv => ?_⟩⟩
  · exact Subtype.ext (eq_of_eqvGen_of_source ho.start_injective ho.end_injective
      ((hpath v).trans _ _ _ ((show t (f v) = t (f w) from h) ▸ (hpath w).symm _ _))
      (start _ v.2).2 (start _ w.2).2)
  · obtain ⟨p, z⟩ := v
    obtain ⟨hz, x, hx⟩ : (z = 0 ∨ z = 1) ∧ p ∈ y.endsAt i j z := by
      rcases hv with ⟨rfl, hv⟩ | ⟨rfl, hv⟩
      exacts [⟨.inl rfl, hv⟩, ⟨.inr rfl, hv⟩]
    have hsink : ∀ e, s e ≠ (p, z) := fun e he => hdis z hz ⟨e, he⟩ ⟨x, hx⟩
    obtain ⟨x', hx', hback⟩ := exists_sink (s := t) (t := s) ho.start_injective (x := x)
      fun e he => hsink e (he.trans hx)
    refine ⟨⟨s x', source x' hx'⟩, ?_⟩
    refine (eq_of_eqvGen_of_source (s := t) (t := s) ho.end_injective ho.start_injective
      ?_ (hf _) hsink)
    exact (eqvGen_arcStep_swap ((hpath ⟨s x', source x' hx'⟩).symm _ _)).trans _ _ _
      ((show t x = (p, z) from hx) ▸ hback.symm _ _)

end Slab

/-- A fillable colouring has data that fit it. -/
theorem exists_fits {γ : Fin Γ.numEdges → Finset (Fin N)} (hγ : FoamBetween.IsFillable γ) :
    ∃ L : LevelData N, L.Fits γ := by
  choose E hE using fun i j : Fin N => exists_eventLevel hγ i j
  exact ⟨⟨fun i j => eventRefs (E i j),
    fun i => (Γ.circlesOf (Finset.univ.filter fun e => i ∈ γ e) : ℤ),
    fun i j => (Γ.circlesOf (Finset.univ.filter fun e => ¬ (i ∈ γ e ↔ j ∈ γ e)) : ℤ)⟩,
    fun i j _ => (hE i j).refs, fun _ => Even.add_self _, fun _ _ _ => Even.add_self _⟩

/-- There are as many references as crossings. -/
theorem card_refs {R : Finset ((ℝ × ℝ) × (ℝ × ℝ))} {U V : Set (ℝ × ℝ)}
    (h : IsLevelReference R U V) : R.card = U.ncard := by
  classical
  rw [← Finset.card_image_of_injOn h.fst_injOn, ← Set.ncard_coe_finset]
  congr 1
  ext p
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
  exact (h.mem_up p).symm

section Step

variable {n : ℕ} [NeZero n] {m : ℕ} {P : Fin n → ℝ × ℝ} {a : Bool}

/-- A step read backwards has exits too. -/
theorem hasExits_symm (e : HasExits Γ Γ' P) : HasExits Γ' Γ (P ∘ Fin.rev) := by
  have flow : ∀ (Δ : PlaneWeb) (j : Fin n),
      Δ.netFlow ((P ∘ Fin.rev) (j + 1).rev) ((P ∘ Fin.rev) ((j + 1).rev + 1)) =
        -Δ.netFlow (P j) (P (j + 1)) := fun Δ j => by
    rw [rev_add_one_add_one]
    simp [PlaneWeb.netFlow]
  obtain ⟨j, hj⟩ := e.first
  obtain ⟨k, hk⟩ := e.second
  obtain ⟨l, hl⟩ := e.both
  refine ⟨⟨(k + 1).rev, ?_⟩, ⟨(j + 1).rev, ?_⟩, ⟨(l + 1).rev, ?_⟩⟩
  · rw [flow]; omega
  · rw [flow]; omega
  · rw [flow, flow]; omega

variable (hs : IsCycleStep Γ Γ' m P a) (D D' : MvPolynomial.symmetricSubalgebra (Fin m) ℤ)
  (e : HasExits Γ Γ' P) (y : Colouring N hs.foam) (y' : Colouring N hs.symm.foam)
  (hb' : (hs.symm.slab D').bottomPigments y' = (hs.slab D).topPigments y)
  (ht' : (hs.symm.slab D').topPigments y' = (hs.slab D).bottomPigments y)
  (hb : FoamBetween.IsFillable ((hs.slab D).bottomPigments y))
  (ht : FoamBetween.IsFillable ((hs.slab D).topPigments y))
include e hb' ht' hb ht

/-- **The circles of the step back** are those of the step, with the references exchanged. -/
theorem openCircleCount_symm {R₀ R₁ : Finset ((ℝ × ℝ) × (ℝ × ℝ))} {i j : Fin N}
    (h₀ : IsLevelReference R₀ (Γ.upCrossings ((hs.slab D).bottomPigments y) i j)
      (Γ.downCrossings ((hs.slab D).bottomPigments y) i j))
    (h₁ : IsLevelReference R₁ (Γ'.upCrossings ((hs.slab D).topPigments y) i j)
      (Γ'.downCrossings ((hs.slab D).topPigments y) i j)) :
    y.openCircleCount i j R₀ R₁ = y'.openCircleCount i j R₁ R₀ := by
  obtain ⟨b₀, b₁⟩ := (hs.slab D).startsAt_endsAt_bottom y (i := i) (j := j)
  obtain ⟨t₀, t₁⟩ := (hs.slab D).endsAt_startsAt_top y (i := i) (j := j)
  obtain ⟨ι, sP, tP, hinj, hinj', hconn, hstarts, hends⟩ := exists_paths hb ht
    (SlabFoam.hasArcs_cycleStep (W := hs.slab D) (Equiv.refl _) (fun _ => rfl)
      hs.flowStep.isFanTriangulation y (fun t => congrFun (hs.pigments_eq D y) t) i j)
  exact hs.openCircleCount_symm D D' y y' hb' ht' e (hasExits_symm e) hb ht h₀ h₁ hinj hinj' hconn
    (fun v => by rw [← b₀, ← t₁]; exact hstarts v) fun v => by rw [← b₁, ← t₀]; exact hends v

open Classical in
/-- **The weight there and back** has the sign of the monochrome surfaces and of the crossings of
positive arcs with the two planes, over the powers of the bichrome surfaces. -/
theorem transferWeight_mul_symm :
    SlabFoam.transferWeight (hs.slab D) y * SlabFoam.transferWeight (hs.symm.slab D') y' =
      (-1) ^ ((∑ i : Fin N, ((i : ℕ) + 1 : ℤ) * eulerChar (hs.slab D).vertex (y.monochrome i)) +
          ∑ p ∈ pigmentPairs N,
            (((Γ.upCrossings ((hs.slab D).bottomPigments y) p.1 p.2).ncard : ℤ) +
              (Γ'.upCrossings ((hs.slab D).topPigments y) p.1 p.2).ncard)) /
        ∏ p ∈ pigmentPairs N, diagonal ℤ p.1 p.2 ^
          eulerChar (hs.slab D).vertex (y.bichrome p.1 p.2) := by
  obtain ⟨L₀, h₀⟩ := exists_fits hb
  obtain ⟨L₁, h₁⟩ := exists_fits ht
  refine (hs.transferWeight_mul_symm_of_fits D D' y y' hb' ht' hb ht h₀ h₁ fun p hp =>
    openCircleCount_symm hs D D' e y y' hb' ht' hb ht (h₀.refs _ _ (Finset.mem_filter.1 hp).2)
      (h₁.refs _ _ (Finset.mem_filter.1 hp).2)).trans ?_
  refine congrArg (fun k : ℤ => (-1) ^ (_ + k) / _) (Finset.sum_congr rfl fun p hp => ?_)
  rw [card_refs (h₀.refs _ _ (Finset.mem_filter.1 hp).2),
    card_refs (h₁.refs _ _ (Finset.mem_filter.1 hp).2)]

end Step

/-- Two numbers that agree with their gauges up to signs over products agree with the squares of
the gauges. -/
theorem dual_identity {K : Type*} [Field K] {T T' g₀ g₁ a a' Q Q' q₀ q₁ s₀ s₁ : K}
    (w₁ : T * g₀ = g₁ * (a / Q)) (w₂ : T' * g₁ = g₀ * (a' / Q')) (hden : q₁ * Q' = q₀ * Q)
    (hsgn : s₁ * a' = s₀ * a) : T' * (s₁ * g₁ ^ 2 / q₁) = T * (s₀ * g₀ ^ 2 / q₀) := by
  calc T' * (s₁ * g₁ ^ 2 / q₁) = g₁ * s₁ * (T' * g₁) / q₁ := by ring
    _ = g₀ * g₁ * (s₁ * a') / (q₁ * Q') := by rw [w₂, mul_comm q₁, ← div_div]; ring
    _ = g₀ * g₁ * (s₀ * a) / (q₀ * Q) := by rw [hsgn, hden]
    _ = g₀ * s₀ * (T * g₀) / q₀ := by rw [w₁, mul_comm q₀, ← div_div]; ring
    _ = T * (s₀ * g₀ ^ 2 / q₀) := by ring

/-- The factor of a coloured web, given data that fit it. -/
noncomputable def levelFactor {Γ : PlaneWeb} (γ : Fin Γ.numEdges → Finset (Fin N))
    (L : LevelData N) : FractionRing (MvPolynomial (Fin N) ℤ) :=
  (-1) ^ ((∑ i : Fin N, ((i : ℕ) + 1 : ℤ) * L.mono i) +
      ∑ p ∈ pigmentPairs N, ((L.refs p.1 p.2).card : ℤ)) * SlabFoam.levelGauge L γ ^ 2 /
    ∏ p ∈ pigmentPairs N, diagonal ℤ p.1 p.2 ^ L.bi p.1 p.2

open Classical in
/-- The factors of the coloured webs by which foams turned upside down are dual to foams. -/
noncomputable def dualFactor (N : ℕ) (Γ : PlaneWeb) (γ : Fin Γ.numEdges → Finset (Fin N)) :
    FractionRing (MvPolynomial (Fin N) ℤ) :=
  if h : FoamBetween.IsFillable γ then levelFactor γ (exists_fits h).choose else 1

/-- The factors do not vanish. -/
theorem dualFactor_ne_zero (γ : Fin Γ.numEdges → Finset (Fin N)) : dualFactor N Γ γ ≠ 0 := by
  unfold dualFactor
  split_ifs with h
  · exact div_ne_zero (mul_ne_zero (zpow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
      (pow_ne_zero _ (SlabFoam.levelGauge_ne_zero h))) (Finset.prod_ne_zero_iff.2 fun p hp =>
        zpow_ne_zero _ (diagonal_ne_zero (Finset.mem_filter.1 hp).2.ne))
  · exact one_ne_zero

/-- **Weights there and back.**  A coloured slab foam and one back, with the same surfaces and the
same circles, have the same weight up to the factors of the coloured webs. -/
theorem transferWeight_mul_dualFactor {W : SlabFoam Γ Γ'} {W' : SlabFoam Γ' Γ}
    {y : Colouring N W.toFoam} {y' : Colouring N W'.toFoam}
    (hb' : W'.bottomPigments y' = W.topPigments y) (ht' : W'.topPigments y' = W.bottomPigments y)
    (hb : FoamBetween.IsFillable (W.bottomPigments y))
    (ht : FoamBetween.IsFillable (W.topPigments y))
    (mono : ∀ i, eulerChar W'.vertex (y'.monochrome i) = eulerChar W.vertex (y.monochrome i))
    (bi : ∀ i j, eulerChar W'.vertex (y'.bichrome i j) = eulerChar W.vertex (y.bichrome i j))
    (circles : ∀ {i j R₀ R₁}, i < j →
      IsLevelReference R₀ (Γ.upCrossings (W.bottomPigments y) i j)
        (Γ.downCrossings (W.bottomPigments y) i j) →
      IsLevelReference R₁ (Γ'.upCrossings (W.topPigments y) i j)
        (Γ'.downCrossings (W.topPigments y) i j) →
      y.openCircleCount i j R₀ R₁ = y'.openCircleCount i j R₁ R₀) :
    SlabFoam.transferWeight W' y' * dualFactor N Γ' (W.topPigments y) =
      SlabFoam.transferWeight W y * dualFactor N Γ (W.bottomPigments y) := by
  have hne : (-1 : FractionRing (MvPolynomial (Fin N) ℤ)) ≠ 0 := neg_ne_zero.2 one_ne_zero
  rw [dualFactor, dualFactor, dif_pos hb, dif_pos ht]
  have h₀ := (exists_fits hb).choose_spec
  have h₁ := (exists_fits ht).choose_spec
  set L₀ := (exists_fits hb).choose
  set L₁ := (exists_fits ht).choose
  have w₁ := W.transferWeight_mul_levelGauge_of_fits y hb ht h₀ h₁
  have w₂ := W'.transferWeight_mul_levelGauge_of_fits y' (hb'.symm ▸ ht) (ht'.symm ▸ hb)
    (hb'.symm ▸ h₁) (ht'.symm ▸ h₀)
  rw [hb', ht'] at w₂
  have ev := W.hasEvenSurfaces_of_fillable y hb ht h₀.parity h₁.parity
  have hoc : ∀ p ∈ pigmentPairs N,
      y.openCircleCount p.1 p.2 (L₀.refs p.1 p.2) (L₁.refs p.1 p.2) =
        y'.openCircleCount p.1 p.2 (L₁.refs p.1 p.2) (L₀.refs p.1 p.2) := fun p hp =>
    circles (Finset.mem_filter.1 hp).2 (h₀.refs _ _ (Finset.mem_filter.1 hp).2)
      (h₁.refs _ _ (Finset.mem_filter.1 hp).2)
  -- the denominators
  have hden : (∏ p ∈ pigmentPairs N, diagonal ℤ p.1 p.2 ^ L₁.bi p.1 p.2) *
      y'.openDenominator L₁ L₀ =
        (∏ p ∈ pigmentPairs N, diagonal ℤ p.1 p.2 ^ L₀.bi p.1 p.2) * y.openDenominator L₀ L₁ := by
    rw [Colouring.openDenominator, Colouring.openDenominator, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hlt := (Finset.mem_filter.1 hp).2
    have hd : diagonal ℤ p.1 p.2 ≠ 0 := diagonal_ne_zero hlt.ne
    refine (zpow_add₀ hd _ _).symm.trans (Eq.trans ?_ (zpow_add₀ hd _ _))
    refine congrArg (diagonal ℤ p.1 p.2 ^ ·) ?_
    obtain ⟨u, hu⟩ := ev.bi p.1 p.2 hlt
    rw [bi]
    omega
  -- the signs
  let σ : LevelData N → ℤ := fun L => (∑ i : Fin N, ((i : ℕ) + 1 : ℤ) * L.mono i) +
    ∑ p ∈ pigmentPairs N, ((L.refs p.1 p.2).card : ℤ)
  have hsign : σ L₁ + y'.openSign L₁ L₀ = σ L₀ + y.openSign L₀ L₁ +
      2 * ∑ p ∈ pigmentPairs N, (((L₁.refs p.1 p.2).card : ℤ) - (L₀.refs p.1 p.2).card) := by
    have e₁ : ∀ i : Fin N, ((i : ℕ) + 1 : ℤ) *
        ((eulerChar W'.vertex (y'.monochrome i) + L₀.mono i - L₁.mono i) / 2) =
      ((i : ℕ) + 1 : ℤ) *
          ((eulerChar W.vertex (y.monochrome i) + L₁.mono i - L₀.mono i) / 2) +
        ((i : ℕ) + 1 : ℤ) * L₀.mono i - ((i : ℕ) + 1 : ℤ) * L₁.mono i := fun i => by
      obtain ⟨u, hu⟩ := ev.mono i
      rw [mono, ← mul_add, ← mul_sub]
      refine congrArg _ ?_
      omega
    have e₂ : ∑ p ∈ pigmentPairs N,
        ((y'.openCircleCount p.1 p.2 (L₁.refs p.1 p.2) (L₀.refs p.1 p.2) +
          (L₁.refs p.1 p.2).card : ℕ) : ℤ) = ∑ p ∈ pigmentPairs N,
        (((y.openCircleCount p.1 p.2 (L₀.refs p.1 p.2) (L₁.refs p.1 p.2) +
          (L₀.refs p.1 p.2).card : ℕ) : ℤ) +
            (((L₁.refs p.1 p.2).card : ℤ) - (L₀.refs p.1 p.2).card)) :=
      Finset.sum_congr rfl fun p hp => by
        rw [hoc p hp]
        push_cast
        ring
    have e₄ := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin N))) rfl fun i _ => e₁ i
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at e₄
    rw [Finset.sum_add_distrib] at e₂
    simp only [Colouring.openSign]
    rw [e₄, e₂]
    simp only [σ, Finset.sum_sub_distrib]
    ring
  have hsgn : (-1 : FractionRing (MvPolynomial (Fin N) ℤ)) ^ σ L₁ * (-1) ^ y'.openSign L₁ L₀ =
      (-1) ^ σ L₀ * (-1) ^ y.openSign L₀ L₁ := by
    rw [← zpow_add₀ hne, ← zpow_add₀ hne, hsign, zpow_add₀ hne, (even_two_mul _).neg_one_zpow,
      mul_one]
  exact dual_identity w₁ w₂ hden hsgn

/-- **The step back is dual to the step.**  The colour matrix of a step back is that of the step
transposed, up to a factor for each coloured web. -/
theorem colourMatrix_symm_mul_dualFactor {n : ℕ} [NeZero n] {m : ℕ} {P : Fin n → ℝ × ℝ} {a : Bool}
    (hs : IsCycleStep Γ Γ' m P a) (e : HasExits Γ Γ' P)
    (hΓ : ∀ γ : Fin Γ.numEdges → Finset (Fin N), Γ.IsColouring γ → FoamBetween.IsFillable γ)
    (hΓ' : ∀ γ : Fin Γ'.numEdges → Finset (Fin N), Γ'.IsColouring γ → FoamBetween.IsFillable γ)
    (D : MvPolynomial.symmetricSubalgebra (Fin m) ℤ) (γ γ') :
    SlabFoam.colourMatrix N (hs.symm.slab D) γ' γ * dualFactor N Γ' γ' =
      SlabFoam.colourMatrix N (hs.slab D) γ γ' * dualFactor N Γ γ := by
  by_cases hex : ∃ y : Colouring N hs.foam, (hs.slab D).bottomPigments y = γ ∧
      (hs.slab D).topPigments y = γ'
  swap
  · rw [hs.colourMatrix_eq_zero D fun y h h' => hex ⟨y, h, h'⟩,
      hs.symm.colourMatrix_eq_zero D fun y' h h' => hex ?_, zero_mul, zero_mul]
    obtain ⟨y, h₀, h₁, -⟩ := hs.exists_colouring D ((hs.symm.slab D).isColouring_topPigments y')
      ((hs.symm.slab D).isColouring_bottomPigments y') (hs.symm.card_membrane y')
      (isPigmentStep_rev_iff.1 (hs.symm.isPigmentStep D y'))
    exact ⟨y, h₀.trans h', h₁.trans h⟩
  obtain ⟨y, rfl, rfl⟩ := hex
  have hγ := (hs.slab D).isColouring_bottomPigments y
  have hγ' := (hs.slab D).isColouring_topPigments y
  obtain ⟨y', hb', ht', hm⟩ := hs.symm.exists_colouring D hγ' hγ (hs.card_membrane y)
    (hs.isPigmentStep D y).rev
  have v := hs.colourMatrix_eq D y
  have v' := hs.symm.colourMatrix_eq D y'
  rw [hb', ht', rename_orderEmbOfFin_congr hm _ (hs.card_membrane y)] at v'
  rw [v, v', mul_assoc, mul_assoc]
  exact congrArg (_ * ·) (transferWeight_mul_dualFactor hb' ht' (hΓ _ hγ) (hΓ' _ hγ')
    (hs.eulerChar_monochrome_symm D D y y' hb' ht') (hs.eulerChar_bichrome_symm D D hb' ht')
    fun _ h₀ h₁ => openCircleCount_symm hs D D e y y' hb' ht' (hΓ _ hγ) (hΓ' _ hγ') h₀ h₁)

end FoamCat
