import Canon.Lemmas.InfinityCat.Stable.SquareDuality
import Canon.Lemmas.FurtherNotions.GluedExcision.IntervalCore
import Canon.Lemmas.FurtherNotions.GluedExcision.ZigzagCofinal

/-!
# Colimits over the disc-like subsets that contain both ends

Let a cocone under a diagram on the disc-like open subsets of `[-1, 1]` be given, in an ∞-category,
and let the diagram invert isotopy equivalences.  Then the cocone is a colimit cocone exactly when
its restriction to the subsets that contain both ends is one.

The subsets that contain both ends are final in those that keep a distance from the ends which
they miss.  The pairs of a small number and a disc-like subset map to the latter by the core, and
to all disc-like subsets by the second member; both maps are final, and the core is isotopy
equivalent to the subset.

## Main results

* `FurtherNotions.GluedExcision.isColimitCocone_containsEnds_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat Set FactorizationHomology IntervalOp

namespace FurtherNotions.GluedExcision

/-- The ordered set of the disc-like subsets of `[-1, 1]`. -/
abbrev DiscLikeSet : Type (u + 1) :=
  ULift.{u + 1} {U : Set ℝ // IsDiscLike (Icc (-1) 1) U}

/-- The disc-like subsets that contain both ends. -/
abbrev EndsSet : Type (u + 1) :=
  {U : DiscLikeSet.{u} // (-1 : ℝ) ∈ U.down.1 ∧ (1 : ℝ) ∈ U.down.1}

/-- The disc-like subsets that keep a distance from the ends which they miss. -/
abbrev ApartSet : Type (u + 1) :=
  {U : DiscLikeSet.{u} // ∃ ε, 0 < ε ∧ ε < 1 ∧ U.down.1 ⊆ core ε U.down.1}

/-- The disc-like subsets with a distance for which the core meets each component. -/
abbrev WideSet : Type (u + 1) :=
  {p : ℝᵒᵈ × DiscLikeSet.{u} // 0 < p.1.ofDual ∧ p.1.ofDual < 1 ∧ IsWide p.1.ofDual p.2.down.1}

/-- A subset that contains both ends keeps a distance from the others. -/
def EndsSet.toApart (U : EndsSet.{u}) : ApartSet.{u} :=
  ⟨U.1, 1 / 2, by norm_num, by norm_num, fun _ hx =>
    ⟨hx, fun h => absurd U.2.1 h, fun h => absurd U.2.2 h⟩⟩

/-- The core. -/
def WideSet.toApart (p : WideSet.{u}) : ApartSet.{u} :=
  ⟨⟨⟨core p.1.1.ofDual p.1.2.down.1,
      (isIsotopyEquivalence_core p.1.2.down.2 p.2.2.1 p.2.2.2).isDiscLike_left⟩⟩,
    p.1.1.ofDual, p.2.1, p.2.2.1, core_subset_core_core p.2.2.1⟩

theorem EndsSet.monotone_toApart : Monotone EndsSet.toApart.{u} := fun _ _ h => h

theorem WideSet.monotone_toApart : Monotone WideSet.toApart.{u} := fun _ _ h =>
  core_mono h.1 h.2

/-- The subsets that contain both ends are final in those that keep a distance from the ends which
they miss. -/
theorem EndsSet.isLeftCofinal_toApart :
    IsLeftCofinal (nerveMap EndsSet.monotone_toApart.{u}.functor) := by
  refine isLeftCofinal_nerveMap_of_zigzag _ fun b => ?_
  obtain ⟨ε, h₀, h₁, hb⟩ := b.2
  obtain ⟨x, hx, hxb⟩ := exists_notMem b.1.down.2 h₀ h₁ hb
  have hE := isDiscLike_Ico_union_Ioc hx.1 le_rfl hx.2
  have hbE : b.1.down.1 ⊆ Ico (-1) x ∪ Ioc x 1 := fun y hy => by
    have h := b.1.down.2.subset hy
    rcases lt_trichotomy y x with h' | rfl | h'
    exacts [Or.inl ⟨h.1, h'⟩, absurd hy hxb, Or.inr ⟨h', h.2⟩]
  have h2 : (-1 : ℝ) ∈ Ico (-1) x ∪ Ioc x 1 := Or.inl ⟨le_rfl, hx.1⟩
  have h3 : (1 : ℝ) ∈ Ico (-1) x ∪ Ioc x 1 := Or.inr ⟨hx.2, le_rfl⟩
  exact ⟨fun a => ⟨⟨⟨⟨_, isDiscLike_inter a.1.1.down.2 hE⟩⟩, ⟨a.1.2.1, h2⟩, ⟨a.1.2.2, h3⟩⟩,
      subset_inter a.2 hbE⟩, ⟨⟨⟨⟨_, hE⟩⟩, h2, h3⟩, hbE⟩, fun _ _ h => inter_subset_inter_left _ h,
    Or.inr fun _ => ⟨inter_subset_left, inter_subset_right⟩⟩

/-- The same subset with a smaller distance. -/
def WideSet.closer {ε : ℝ} (hε : 0 < ε) (p : WideSet.{u}) : WideSet.{u} :=
  ⟨(OrderDual.toDual (min p.1.1.ofDual ε), p.1.2), lt_min p.2.1 hε, min_lt_of_left_lt p.2.2.1,
    p.2.2.2.anti (min_le_left _ _)⟩

theorem WideSet.monotone_closer {ε : ℝ} (hε : 0 < ε) : Monotone (WideSet.closer.{u} hε) :=
  fun _ _ h => ⟨OrderDual.toDual_le_toDual.2 (min_le_min_right ε h.1), h.2⟩

theorem WideSet.le_closer {ε : ℝ} (hε : 0 < ε) (p : WideSet.{u}) : p ≤ p.closer hε :=
  ⟨OrderDual.le_toDual.2 (min_le_left _ ε), le_rfl⟩

/-- The core is a final map. -/
theorem WideSet.isLeftCofinal_toApart :
    IsLeftCofinal (nerveMap WideSet.monotone_toApart.{u}.functor) := by
  refine isLeftCofinal_nerveMap_of_zigzag _ fun b => ?_
  obtain ⟨ε, h₀, h₁, hb⟩ := b.2
  exact ⟨fun a => ⟨a.1.closer h₀, a.2.trans (WideSet.monotone_toApart (a.1.le_closer h₀))⟩,
    ⟨⟨(OrderDual.toDual ε, b.1), h₀, h₁, isWide_of_subset_core hb⟩, hb⟩,
    fun _ _ h => WideSet.monotone_closer h₀ h, Or.inl fun a => ⟨a.1.le_closer h₀,
      OrderDual.toDual_le_toDual.2 (min_le_right _ ε), fun _ hx => core_subset (a.2 hx)⟩⟩

theorem WideSet.monotone_snd : Monotone fun p : WideSet.{u} => p.1.2 := fun _ _ h => h.2

/-- The second member is a final map. -/
theorem WideSet.isLeftCofinal_snd :
    IsLeftCofinal (nerveMap WideSet.monotone_snd.{u}.functor) := by
  refine isLeftCofinal_nerveMap_of_zigzag _ fun b => ?_
  obtain ⟨ε, h₀, h₁, hb⟩ := exists_isWide b.down.2
  exact ⟨fun a => ⟨a.1.closer h₀, a.2⟩, ⟨⟨(OrderDual.toDual ε, b), h₀, h₁, hb⟩, le_rfl⟩,
    fun _ _ h => WideSet.monotone_closer h₀ h, Or.inl fun a => ⟨a.1.le_closer h₀,
      OrderDual.toDual_le_toDual.2 (min_le_right _ ε), a.2⟩⟩

/-- The chains of disc-like subsets, in either form. -/
def discChains : nerve (Disc.{u} (Icc (-1 : ℝ) 1)) ≅ nerve DiscLikeSet.{u} where
  hom :=
    { app := fun _ => ↾fun U => U ⋙
        { obj := fun V => (V : DiscLikeSet.{u}), map := fun a => homOfLE a.down.down }
      naturality := fun _ _ _ => rfl }
  inv :=
    { app := fun _ => ↾fun U => U ⋙
        { obj := fun V => (V : Disc.{u} (Icc (-1 : ℝ) 1))
          map := fun {V V'} a => ⟨⟨(leOfHom a : V ≤ V')⟩⟩ }
      naturality := fun _ _ _ => rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The chains of disc-like subsets that contain both ends, in either form. -/
def endsChains : nerve Disc.containsEnds.{u}.FullSubcategory ≅ nerve EndsSet.{u} where
  hom :=
    { app := fun _ => ↾fun U => U ⋙
        { obj := fun V => (⟨V.obj, V.property⟩ : EndsSet.{u})
          map := fun a => homOfLE a.hom.down.down }
      naturality := fun _ _ _ => rfl }
  inv :=
    { app := fun _ => ↾fun U => U ⋙
        { obj := fun V => (⟨V.1, V.2⟩ : Disc.containsEnds.{u}.FullSubcategory)
          map := fun {V V'} a => ObjectProperty.homMk ⟨⟨(leOfHom a : V ≤ V')⟩⟩ }
      naturality := fun _ _ _ => rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

variable {W : SSet.{u + 1}} [Quasicategory W]

/-- **Colimits over the disc-like subsets that contain both ends.**  A cocone whose diagram inverts
isotopy equivalences is a colimit cocone exactly when it is one on the subsets that contain both
ends. -/
theorem isColimitCocone_containsEnds_iff
    {h : nerve (Disc.{u} (Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶ W} {x : W _⦋0⦌}
    (hx : ι₁ ≫ h = SSet.const x)
    (hinv : ∀ {U U' : Disc.{u} (Icc (-1 : ℝ) 1)} (a : U ⟶ U'),
      IsIsotopyEquivalence (Icc (-1) 1) U.down.1 U'.down.1 →
        IsInvertibleEdge (Edge.mk' ((ι₀ ≫ h).app (op ⦋1⦌) (ComposableArrows.mk₁ a)))) :
    IsColimitCocone (nerveMap Disc.containsEnds.ι ▷ Δ[1] ≫ h) x ↔ IsColimitCocone h x := by
  let h' : nerve DiscLikeSet.{u} ⊗ Δ[1] ⟶ W := discChains.inv ▷ Δ[1] ≫ h
  have hx' : ι₁ ≫ h' = SSet.const x := by rw [ι₁_comp_assoc, hx, comp_const]
  have hA : Monotone (Subtype.val : ApartSet.{u} → DiscLikeSet.{u}) := fun _ _ h => h
  let α : WideSet.monotone_toApart.{u}.functor ⋙ hA.functor ⟶ WideSet.monotone_snd.{u}.functor :=
    { app := fun p => homOfLE (core_subset : core p.1.1.ofDual p.1.2.down.1 ⊆ p.1.2.down.1)
      naturality := fun _ _ _ => Subsingleton.elim _ _ }
  have key := isColimitCocone_ends_iff_of_inverts hx' (T := nerveHomotopy α) fun p => ?_
  · let k : nerve ApartSet.{u} ⊗ Δ[1] ⟶ W := nerveMap hA.functor ▷ Δ[1] ≫ h'
    have hk : ι₁ ≫ k = SSet.const x := by rw [ι₁_comp_assoc, hx', comp_const]
    have e₁ : nerveMap (WideSet.monotone_toApart.{u}.functor ⋙ hA.functor) ▷ Δ[1] ≫ h' =
        nerveMap WideSet.monotone_toApart.functor ▷ Δ[1] ≫ k := by
      rw [← comp_whiskerRight_assoc]
      rfl
    have e₂ : nerveMap EndsSet.monotone_toApart.{u}.functor ▷ Δ[1] ≫ k =
        endsChains.inv ▷ Δ[1] ≫ nerveMap Disc.containsEnds.ι ▷ Δ[1] ≫ h := by
      simp only [k, h', ← comp_whiskerRight_assoc]
      rfl
    rw [ι₀_nerveHomotopy, ι₁_nerveHomotopy, e₁,
      FoundationalLemmas.isColimitCocone_whiskerRight_iff_of_isCofinal WideSet.isLeftCofinal_snd hx',
      FoundationalLemmas.isColimitCocone_whiskerRight_iff_of_isCofinal
        WideSet.isLeftCofinal_toApart hk,
      ← FoundationalLemmas.isColimitCocone_whiskerRight_iff_of_isCofinal
        EndsSet.isLeftCofinal_toApart hk, e₂] at key
    exact (isColimitCocone_whiskerRight_iff endsChains.symm _ x
      (by rw [ι₁_comp_assoc, hx, comp_const])).symm.trans
        (key.trans (isColimitCocone_whiskerRight_iff discChains.symm _ x hx))
  · obtain ⟨p, rfl⟩ := nerveEquiv.symm.surjective p
    refine isInvertibleEdge_of_edge_eq ?_ (hinv (U := p.toApart.1) (U' := p.1.2)
      ⟨⟨core_subset⟩⟩ (isIsotopyEquivalence_core p.1.2.down.2 p.2.2.1 p.2.2.2))
    refine Eq.trans ?_ ((component_comp _ _ _).trans
      (congrArg _ (component_nerveHomotopy α p))).symm
    rw [ι₀_comp_assoc]
    rfl

end FurtherNotions.GluedExcision
