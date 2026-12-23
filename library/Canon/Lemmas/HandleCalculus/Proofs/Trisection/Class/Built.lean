/-
The pieces built from a corner, up to carrying.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.CornerMoves
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Follow.Carried

/-!
# Built pieces

A corner of a convergent flow has built pieces at each small scale with a smaller radius of
rounding.  Built pieces of corners joined by paths are carried into each other by
orientation-preserving diffeomorphisms, so they do not depend on the scale, on the radius or on
the upper cut.

## Main definitions and results

* `HandleCalculus.Trisect.Corner.walls`, `HandleCalculus.Trisect.IsBuilt X φ A T`.
* `HandleCalculus.Trisect.Corner.IsOf.exists_isBuilt`: there are built pieces.
* `HandleCalculus.Trisect.IsBuilt.isCarried`: built pieces of joined corners are carried.
-/

noncomputable section

open Set Filter Canon Bridge.HeegaardStable
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

/-- The walls built from a corner at the scale `δ`, rounded at `η`. -/
def Corner.walls {M : Type*} (A : Corner M) (δ η : ℝ) : WallTriple M :=
  builtWalls A.level A.side A.upper δ η

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {A B : Corner M}
  {T T' : Fin 3 → Set M} {δ η : ℝ}

/-- All scales up to `δ` are thin and all radii up to `η` give wall systems at the scale `δ`. -/
structure IsScale (X : M → EuclideanSpace ℝ (Fin 4)) (φ : ℝ → M → M) (A : Corner M) (δ η : ℝ) :
    Prop where
  /-- The radius is positive. -/
  pos : 0 < η
  /-- The scale is positive. -/
  scale_pos : 0 < δ
  /-- Smaller scales are thin. -/
  thin : ∀ δ' ∈ Ioc 0 δ, IsThinScale X A.level A.side A.upper δ'
  /-- Smaller radii give wall systems. -/
  walls : ∀ η' ∈ Ioc 0 η, IsWallSystem X φ (A.walls δ η')

/-- `T` are the pieces of walls built from the corner `A` of the flow. -/
def IsBuilt (X : M → EuclideanSpace ℝ (Fin 4)) (φ : ℝ → M → M) (A : Corner M)
    (T : Fin 3 → Set M) : Prop :=
  A.IsOf X φ ∧ ∃ δ η, IsScale X φ A δ η ∧ T = (A.walls δ η).piece

/-- Built pieces are those of a wall system with the surface of the corner. -/
theorem IsBuilt.exists_isWallSystem (h : IsBuilt X φ A T) :
    ∃ W : WallTriple M, IsWallSystem X φ W ∧ W.piece = T ∧ W.right = A.level ∧
      W.surface = {x | A.level x = 0 ∧ A.side x = 0} ∧
      W.side = {x | A.level x = 0 ∧ A.side x < 0} := by
  obtain ⟨-, δ, η, hs, rfl⟩ := h
  exact ⟨_, hs.walls η ⟨hs.pos, le_rfl⟩, rfl, rfl, surface_builtWalls hs.scale_pos.ne',
    side_builtWalls hs.scale_pos⟩

variable [CompactSpace M]

/-- A corner has built pieces, at any prescribed small scale. -/
theorem Corner.IsOf.exists_isBuilt (hA : A.IsOf X φ) :
    ∃ δ₀, 0 < δ₀ ∧ ∀ δ ∈ Ioc 0 δ₀, ∃ η, IsScale X φ A δ η ∧
      IsBuilt X φ A (A.walls δ η).piece := by
  obtain ⟨δ₀, hδ₀, hthin⟩ := IsCornerFamily.exists_isThinScale hA
  refine ⟨δ₀, hδ₀, fun δ hδ => ?_⟩
  obtain ⟨η, hη, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    (IsCornerFamily.eventually_isWallSystem hA (δ := fun _ => δ) continuous_const
      (hthin δ hδ))
  have hs : IsScale X φ A δ η :=
    ⟨hη, hδ.1, fun δ' h' => hthin δ' ⟨h'.1, h'.2.trans hδ.2⟩ (), fun η' h' => hsub h' ()⟩
  exact ⟨η, hs, hA, δ, η, hs, rfl⟩

omit [CompactSpace M] in
/-- The corners at the ends of a path are corners of the flow. -/
theorem IsCornerPath.isOf (h : IsCornerPath X φ A B) : A.IsOf X φ ∧ B.IsOf X φ := by
  obtain ⟨H, N, V, -, -, -, hc, rfl, rfl⟩ := h
  exact ⟨hc.comap (f := fun _ : Unit => (⟨0, left_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1))
      continuous_const,
    hc.comap (f := fun _ : Unit => (⟨1, right_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1))
      continuous_const⟩

variable [T2Space M] {o : Manifold.Orientation (𝓡 4) M}

/-- Along smooth families of corners, scales and radii which give wall systems all along, the
first pieces are carried to the last. -/
theorem isCarried_of_family {H N V : ℝ → M → ℝ} {d e : ℝ → ℝ}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => H q.1 q.2))
    (hN : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => N q.1 q.2))
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => V q.1 q.2))
    (hd : ContDiff ℝ ∞ d) (he : ContDiff ℝ ∞ e) (hepos : ∀ t, e t ≠ 0)
    (hW : ∀ t ∈ Icc (0 : ℝ) 1, IsWallSystem X φ (builtWalls (H t) (N t) (V t) (d t) (e t)))
    (o : Manifold.Orientation (𝓡 4) M) :
    IsCarried o (builtWalls (H 0) (N 0) (V 0) (d 0) (e 0)).piece
      (builtWalls (H 1) (N 1) (V 1) (d 1) (e 1)).piece := by
  have hd' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => d q.1 :=
    hd.contMDiff.comp contMDiff_fst
  have he' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => e q.1 :=
    he.contMDiff.comp contMDiff_fst
  refine WallTriple.IsSmoothFamily.isCarried
    (W := fun t => builtWalls (H t) (N t) (V t) (d t) (e t))
    ⟨hH.add (hd'.mul hN), hH, ?_⟩ (fun t ht => (hW t ht).isRegular) o
  have hu : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞
      fun q : ℝ × M => H q.1 q.2 + 2 * d q.1 * N q.1 q.2 :=
    hH.add ((contMDiff_const.mul hd').mul hN)
  exact hu.sub (he'.mul (contDiff_ramp.contMDiff.comp ((hu.sub hV).div₀ he' fun q => hepos q.1)))

/-- The straight passage from `a` to `b` in a time run smoothly inside the unit interval. -/
private def passage (a b t : ℝ) : ℝ :=
  (1 - Real.smoothTransition t) * a + Real.smoothTransition t * b

private theorem contDiff_passage (a b : ℝ) : ContDiff ℝ ∞ (passage a b) :=
  ((contDiff_const.sub Real.smoothTransition.contDiff).mul contDiff_const).add
    (Real.smoothTransition.contDiff.mul contDiff_const)

private theorem passage_mem {a b : ℝ} (hab : b ≤ a) (t : ℝ) : passage a b t ∈ Icc b a := by
  have h0 := Real.smoothTransition.nonneg t
  have h1 := Real.smoothTransition.le_one t
  constructor <;> simp only [passage] <;> nlinarith

/-- The walls of one corner at two scales and radii of built pieces, the second of them not
larger, are carried. -/
theorem IsScale.isCarried (hA : A.IsOf X φ) (hs : IsScale X φ A δ η) {δ' : ℝ}
    (hδ' : δ' ∈ Ioc 0 δ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsCarried o (A.walls δ η).piece (A.walls δ' ε).piece := by
  have hI : IsCornerFamily (fun _ : Icc δ' δ => X) (fun _ => φ) (fun _ => A.level)
      (fun _ => A.side) fun _ => A.upper :=
    IsCornerFamily.comap hA (f := fun _ : Icc δ' δ => ()) continuous_const
  have hev := hI.eventually_isWallSystem (δ := fun p => (p : ℝ)) continuous_subtype_val
    fun p => hs.thin p ⟨hδ'.1.trans_le p.2.1, p.2.2⟩
  filter_upwards [hev, Ioo_mem_nhdsGT hs.pos] with ε hε hεI
  have hsm : ∀ {u : M → ℝ}, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ u →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => u q.2) :=
    fun hu => hu.comp contMDiff_snd
  have hH := hsm (hA.cut_level.contMDiff ())
  have hN := hsm (hA.rated_side.contMDiff ())
  have hV := hsm (hA.cut_top.contMDiff ())
  have hpos : ∀ t, 0 < passage η ε t := fun t => hεI.1.trans_le (passage_mem hεI.2.le t).1
  -- first the radius, then the scale
  have h1 := isCarried_of_family (d := fun _ => δ) (e := passage η ε) hH hN hV
    contDiff_const (contDiff_passage η ε) (fun t => (hpos t).ne')
    (fun t _ => hs.walls _ ⟨hpos t, (passage_mem hεI.2.le t).2⟩) o
  have h2 := isCarried_of_family (d := passage δ δ') (e := fun _ => ε) hH hN hV
    (contDiff_passage δ δ') contDiff_const (fun _ => hεI.1.ne')
    (fun t _ => hε ⟨passage δ δ' t, passage_mem hδ'.2 t⟩) o
  simp [passage] at h1 h2
  exact h1.trans h2

/-- Built pieces of the corners at the ends of a path are carried. -/
theorem IsCornerPath.isCarried (h : IsCornerPath X φ A B) (hT : IsBuilt X φ A T)
    (hT' : IsBuilt X φ B T') (o : Manifold.Orientation (𝓡 4) M) : IsCarried o T T' := by
  obtain ⟨hA, δ, η, hs, rfl⟩ := hT
  obtain ⟨hB, δ', η', hs', rfl⟩ := hT'
  obtain ⟨H, N, V, hH, hN, hV, hc, rfl, rfl⟩ := h
  obtain ⟨δ₀, hδ₀, hthin⟩ := hc.exists_isThinScale
  set d := min δ₀ (min δ δ') with hd
  have hd0 : 0 < d := lt_min hδ₀ (lt_min hs.scale_pos hs'.scale_pos)
  have hev := hc.eventually_isWallSystem (δ := fun _ => d) continuous_const
    fun p => hthin d ⟨hd0, min_le_left _ _⟩ p
  obtain ⟨ε, ⟨⟨h0, h1⟩, hmid⟩, (hε : 0 < ε)⟩ := ((((IsScale.isCarried (o := o) hA hs
    ⟨hd0, (min_le_right _ _).trans (min_le_left _ _)⟩).and (IsScale.isCarried (o := o) hB hs'
    ⟨hd0, (min_le_right _ _).trans (min_le_right _ _)⟩)).and hev).and self_mem_nhdsWithin).exists
  set τ := Real.smoothTransition
  have hτ : ∀ t, τ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hre : ∀ {u : ℝ → M → ℝ},
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => u q.1 q.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => u (τ q.1) q.2) :=
    fun hu => hu.comp ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd)
  have hf := isCarried_of_family (H := fun t => H (τ t)) (N := fun t => N (τ t))
    (V := fun t => V (τ t)) (d := fun _ => d) (e := fun _ => ε) (hre hH) (hre hN) (hre hV)
    contDiff_const contDiff_const (fun _ => hε.ne') (fun t _ => hmid ⟨τ t, hτ t⟩) o
  simp only [τ, Real.smoothTransition.zero, Real.smoothTransition.one] at hf
  exact (h0.trans hf).trans h1.symm

/-- Built pieces of one corner are carried into each other. -/
theorem IsBuilt.isCarried_self (hT : IsBuilt X φ A T) (hT' : IsBuilt X φ A T')
    (o : Manifold.Orientation (𝓡 4) M) : IsCarried o T T' := by
  have hA := hT.1
  have hsm : ∀ {u : M → ℝ}, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ u →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => u q.2) :=
    fun hu => hu.comp contMDiff_snd
  exact IsCornerPath.isCarried ⟨fun _ => A.level, fun _ => A.side, fun _ => A.upper,
    hsm (hA.cut_level.contMDiff ()), hsm (hA.rated_side.contMDiff ()),
    hsm (hA.cut_top.contMDiff ()),
    IsCornerFamily.comap hA (f := fun _ : Icc (0 : ℝ) 1 => ()) continuous_const, rfl, rfl⟩
    hT hT' o

/-- **Built pieces of corners joined by paths are carried into each other.** -/
theorem IsBuilt.isCarried (h : Relation.EqvGen (IsCornerPath X φ) A B) (hT : IsBuilt X φ A T)
    (hT' : IsBuilt X φ B T') (o : Manifold.Orientation (𝓡 4) M) : IsCarried o T T' := by
  suffices key : (A.IsOf X φ ↔ B.IsOf X φ) ∧
      ∀ T T', IsBuilt X φ A T → IsBuilt X φ B T' → IsCarried o T T' from key.2 T T' hT hT'
  clear hT hT'
  induction h with
  | rel A B hAB =>
    exact ⟨iff_of_true hAB.isOf.1 hAB.isOf.2, fun T T' hT hT' => hAB.isCarried hT hT' o⟩
  | refl A => exact ⟨Iff.rfl, fun T T' hT hT' => hT.isCarried_self hT' o⟩
  | symm A B _ ih => exact ⟨ih.1.symm, fun T T' hT hT' => (ih.2 T' T hT' hT).symm⟩
  | trans A B C _ _ ih ih' =>
    refine ⟨ih.1.trans ih'.1, fun T T' hT hT' => ?_⟩
    obtain ⟨δ₀, hδ₀, hex⟩ := (ih.1.1 hT.1).exists_isBuilt
    obtain ⟨η, -, hmid⟩ := hex δ₀ ⟨hδ₀, le_rfl⟩
    exact (ih.2 _ _ hT hmid).trans (ih'.2 _ _ hmid hT')

/-- The built pieces over one level and side do not depend on the upper cut. -/
theorem IsBuilt.isCarried_upper {h ν v w : M → ℝ} (hT : IsBuilt X φ ⟨h, ν, v⟩ T)
    (hT' : IsBuilt X φ ⟨h, ν, w⟩ T') (o : Manifold.Orientation (𝓡 4) M) : IsCarried o T T' :=
  hT.isCarried (eqvGen_isCornerPath_top hT.1 hT'.1) hT' o

end HandleCalculus.Trisect

end
