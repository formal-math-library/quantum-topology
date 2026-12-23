import Canon.InfinityCat.GoodDeltaMonoidal
import Canon.InfinityCat.DeltaOfSymmetric
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.Colimit
import Canon.Lemmas.InfinityCat.CutBaseChange
import Canon.Lemmas.InfinityCat.MeetFamiliesColimit
import Canon.Lemmas.InfinityCat.MeetFamiliesCut
import Canon.Lemmas.InfinityCat.SiftedDirected

/-!
# Sifted colimits without pushouts

In the meet semilattice of a least element, two incomparable elements above it and a descending
sequence of elements above both, every directed family has a greatest member, and the two
incomparable elements have upper bounds and no least one.  So it is a good
`E_0`-monoidal infinity-category without the colimit of a finite connected shape: sifted shapes
cannot be replaced by connected ones.

## Main definitions and results

* `FoundationalLemmas.GoodDelta.Fork`: the semilattice.
* `FoundationalLemmas.GoodDelta.good_and_no_pushout_fork`: the example.
-/

universe w u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  InfinityCat

namespace FoundationalLemmas.GoodDelta

/-- A least element, two incomparable elements above it and a descending sequence above both. -/
inductive Fork : Type w
  | bot
  | left
  | right
  | up (k : ℕ)

namespace Fork

/-- The meet. -/
def inf : Fork.{w} → Fork.{w} → Fork.{w}
  | bot, _ => bot
  | _, bot => bot
  | up k, up l => up (max k l)
  | up _, y => y
  | x, up _ => x
  | left, left => left
  | right, right => right
  | left, right => bot
  | right, left => bot

/-- The order: `x` is below `y` when their meet is `x`. -/
instance : PartialOrder Fork.{w} where
  le x y := inf x y = x
  le_refl x := by cases x <;> simp [inf]
  le_trans x y z := by
    cases x <;> cases y <;> cases z <;> simp [inf]
    omega
  le_antisymm x y := by
    cases x <;> cases y <;> simp [inf]
    omega

/-- The order of the fork is that of its infima. -/
theorem le_iff {x y : Fork.{w}} : x ≤ y ↔ inf x y = x := Iff.rfl

/-- The fork is a meet semilattice. -/
instance : SemilatticeInf Fork.{w} where
  inf := inf
  inf_le_left x y := by cases x <;> cases y <;> simp [le_iff, inf]
  inf_le_right x y := by cases x <;> cases y <;> simp [le_iff, inf]
  le_inf x y z := by
    cases x <;> cases y <;> cases z <;> simp [le_iff, inf]
    omega

/-- The fork has a greatest element. -/
instance : OrderTop Fork.{w} where
  top := up 0
  le_top x := by cases x <;> simp [le_iff, inf]

/-- A directed family has a greatest member. -/
theorem exists_forall_le {ι : Type*} [Nonempty ι] (f : ι → Fork.{w})
    (hf : ∀ a b, ∃ j, f a ≤ f j ∧ f b ≤ f j) : ∃ i, ∀ j, f j ≤ f i := by
  classical
  by_cases h : ∃ k i, f i = up k
  · obtain ⟨i, hi⟩ := Nat.find_spec h
    refine ⟨i, fun j => ?_⟩
    rcases hj : f j with - | - | - | l <;> simp [hi, le_iff, inf]
    exact ⟨l, le_rfl, j, hj⟩
  · push Not at h
    by_cases hl : ∃ i, f i = left
    · obtain ⟨i, hi⟩ := hl
      refine ⟨i, fun j => ?_⟩
      obtain ⟨k, hk, hk'⟩ := hf i j
      rcases hj : f j with - | - | - | l <;> rcases hk'' : f k with - | - | - | m <;>
        simp_all [le_iff, inf]
    · by_cases hr : ∃ i, f i = right
      · obtain ⟨i, hi⟩ := hr
        refine ⟨i, fun j => ?_⟩
        rcases hj : f j with - | - | - | l <;> simp_all [le_iff, inf]
      · refine ⟨Classical.arbitrary ι, fun j => ?_⟩
        rcases hj : f j with - | - | - | l <;> simp_all [le_iff, inf]

end Fork

/-- The shape of a pushout: the least element and the two incomparable elements. -/
abbrev Span : Type w := {x : Fork.{w} // x = .bot ∨ x = .left ∨ x = .right}

variable {V : SSet.{u + 1}}

/-- The fork without tensor product is good and has no colimit of the finite connected shape of
a pushout. -/
theorem good_and_no_pushout_fork {p : V ⟶ NDelta.{u + 1} 0}
    (h : IsDeltaOfSymmetric (MeetFam.proj Fork.{u + 1}) p) :
    IsGoodDeltaMonoidal 0 p ∧ ∃ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) ∧ K.IsConnected ∧
      ¬ HasColimitsOfShape K (deltaUnderlying 0 p : SSet.{u + 1}) := by
  obtain ⟨t, sq⟩ := h
  obtain ⟨e, -⟩ := exists_deltaUnderlying_iso_of_isPullback_cut sq
  obtain ⟨t₁, sq₁⟩ : IsDeltaOfSymmetric (MeetFam.proj Fork.{u + 1})
      (pullback.snd (MeetFam.proj Fork.{u + 1}) (NDelta.cut.{u + 1} 1)) :=
    ⟨_, IsPullback.of_hasPullback _ _⟩
  obtain ⟨e₁, -⟩ := exists_deltaUnderlying_iso_of_isPullback_cut sq₁
  let E : (deltaUnderlying 0 p : SSet.{u + 1}) ≅ nerve Fork.{u + 1} :=
    e ≪≫ e₁.symm ≪≫ MeetFam.deltaIso sq₁ (NDelta.cut_corolla 1)
  refine ⟨⟨isDeltaMonoidal_of_isPullback_cut sq (MeetFam.isSymmetricMonoidal_proj _),
    fun σ => (σ 0).elim0, fun _ => ⟨⟨E.inv.app _ (nerveEquiv.symm Fork.bot)⟩, fun K _ hs =>
      HasColimitsOfShape.of_iso E.symm ((hasColimitsOfShape_nerve_iff K).2 fun d => ?_)⟩⟩,
    nerve Span.{u + 1}, fun m => ?_, ?_, fun hc => ?_⟩
  · have := hs.1
    obtain ⟨i, hi⟩ := Fork.exists_forall_le (fun k : K _⦋0⦌ => nerveEquiv (d.app _ k))
      (hs.exists_le_le _ fun e => nerve_le_of_edge d e)
    exact ⟨_, IsGreatest.isLUB ⟨⟨i, rfl⟩, by rintro _ ⟨j, rfl⟩; exact hi j⟩⟩
  · have : Finite Span.{u + 1} :=
      ((Set.toFinite {Fork.bot, Fork.left, Fork.right}).subset fun x hx => hx).to_subtype
    have : Finite ((nerve Span.{u + 1}).obj m) :=
      Finite.of_injective (fun s : ComposableArrows Span.{u + 1} m.unop.len => s.obj)
        fun _ _ h => CategoryTheory.Functor.ext (congr_fun h) fun _ _ _ => Subsingleton.elim _ _
    exact Countable.toSmall _
  · have key : ∀ s : (nerve Span.{u + 1}) _⦋0⦌,
        SSet.π₀.mk s = SSet.π₀.mk (nerveEquiv.symm ⟨.bot, .inl rfl⟩) := fun s => by
      obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective s
      exact (SSet.π₀.sound
        (nerve.edgeMk (homOfLE (show (⟨.bot, .inl rfl⟩ : Span) ≤ y from rfl)))).symm
    have : (nerve Span.{u + 1}).IsPreconnected := ⟨fun a b => by
      induction a with
      | mk s =>
        induction b with
        | mk s' => exact (key s).trans (key s').symm⟩
    have : (nerve Span.{u + 1}).Nonempty := Nonempty.intro (nerveEquiv.symm ⟨.bot, .inl rfl⟩)
    exact SSet.IsConnected.mk
  · obtain ⟨x, hx⟩ := (hasColimitsOfShape_nerve_iff _).1 (hc.of_iso E)
      (nerveMap
        (Subtype.mono_coe fun x : Fork.{u + 1} => x = .bot ∨ x = .left ∨ x = .right).functor)
    have hl : Fork.left ≤ x := hx.1 ⟨nerveEquiv.symm ⟨.left, .inr (.inl rfl)⟩, rfl⟩
    have hr : Fork.right ≤ x := hx.1 ⟨nerveEquiv.symm ⟨.right, .inr (.inr rfl)⟩, rfl⟩
    rcases x with - | - | - | k <;> simp [Fork.le_iff, Fork.inf] at hl hr
    have hle : Fork.up k ≤ Fork.up (k + 1) := hx.2 (by
      rintro _ ⟨s, rfl⟩
      obtain ⟨⟨y, hy⟩, rfl⟩ := nerveEquiv.symm.surjective s
      rcases hy with rfl | rfl | rfl <;> exact rfl)
    simp [Fork.le_iff, Fork.inf] at hle

end FoundationalLemmas.GoodDelta
