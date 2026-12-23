/-
Every relative 2-handlebody has exactly one value.
-/
import Canon.Lemmas.FurtherNotions.KirbyIsotopy.ShellCone
import Canon.Lemmas.FurtherNotions.KirbyValue.MixedCut
import Canon.Lemmas.FurtherNotions.KirbyValue.Numbering
import Canon.Lemmas.FurtherNotions.KirbyValue.OneRadius
import Canon.Lemmas.FurtherNotions.KirbyValue.StraightPositions
import Canon.Lemmas.FurtherNotions.KirbyValue.SweptValue

/-!
# The value is an invariant of isotopy

Band germs in the front boundary of 1-handles have exactly one value: it does not change when the
attaching maps and the band germs are moved, nor when the handles are cut at other radii.  So every
relative 2-handlebody has exactly one value.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.IsStraightUp.hasValue_iff`: the value does not depend
  on the radius at which the handles are cut.
* `FurtherNotions.RelativeHandlebody.Position.hasVal_iff`: the value is computed at every straight
  position.
* `FurtherNotions.RelativeHandlebody.Position.existsUnique_hasVal`: band germs have exactly one value.
* `FurtherNotions.RelativeHandlebody.Handlebody.existsUnique_hasVal`: so have relative 2-handlebodies.
-/

open Set Function Metric Topology Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

open KirbyIsotopy _root_.RibbonGraphB

variable {s t n : ℕ} {a : Combination s t} {c c' : ℝ}

namespace OneHandlebody

variable {V : OneHandlebody s t} {g g' : Fin n → ℝ × ℝ → V.region.Front}

/-- Bands that run in cones between two pages have the same values at both pages. -/
theorem hasValue_iff_of_conical (hlt : c < c') (hV : ∀ φ ∈ V.handles, IsUpright φ)
    (hg : V.IsStraight (cutRadius fun _ => c) g) (hg' : V.IsStraight (cutRadius fun _ => c') g)
    (hcone : ∀ φ ∈ V.region.feet, ∀ v τ ν, ‖v‖ ∈ Icc c c' → V.region.IsFrame (φ false) g v τ ν →
      ‖v‖ < 2 * ((if V.legSide φ then (1 : ℝ) else -1) * v 2)) :
    V.HasValue (cutRadius fun _ => c) g a ↔ V.HasValue (cutRadius fun _ => c') g a := by
  classical
  -- the handles in `S` are cut at the radius `c'`
  let d : Finset AttachingMap → AttachingMap → ℝ := fun S φ => if φ ∈ S then c' else c
  have hd : ∀ S, V.IsStraight (cutRadius (d S)) g := fun S => hg.mix hg' fun φ _ =>
    (em (φ ∈ S)).symm.imp (fun h => if_neg h) fun h => if_pos h
  have key : ∀ S : Finset AttachingMap, ↑S ⊆ V.region.feet →
      (V.HasValue (cutRadius (d ∅)) g a ↔ V.HasValue (cutRadius (d S)) g a) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact fun _ => Iff.rfl
    | insert φ S hφ ih =>
      intro hS
      rw [Finset.coe_insert, insert_subset_iff] at hS
      have h1 : d S φ = c := if_neg hφ
      have h2 : d (insert φ S) φ = c' := if_pos (Finset.mem_insert_self _ _)
      refine (ih hS.2).trans (HasValue.of_oneRadius hS.1 (by rwa [h1, h2]) (fun ψ _ hψ => ?_) hV
        (hd _) (hd _) ?_)
      · simp only [d, Finset.mem_insert, hψ, false_or]
      · rw [h1, h2]
        exact hcone φ hS.1
  have h1 := key V.isFeet.finite.toFinset (by simp [region])
  refine (iff_of_eq (by congr!)).trans (h1.trans ⟨fun h => h.congr_cut ?_, fun h => h.congr_cut ?_⟩)
  all_goals
    intro φ hφ
    have h2 : d V.isFeet.finite.toFinset φ = c' := if_pos (by simpa [region] using hφ)
    exact funext fun e => by simp only [cutRadius, h2]

/-- **The value does not depend on the page** at which straight bands are cut. -/
theorem IsStraightUp.hasValue_iff (hc : c ∈ Ioo (1 / 2 : ℝ) 2) (hc' : c' ∈ Ioo (1 / 2 : ℝ) 2)
    (hV : ∀ φ ∈ V.handles, IsUpright φ) (hg : V.IsStraightUp g c) (hg' : V.IsStraightUp g c') :
    V.HasValue (cutRadius fun _ => c) g a ↔ V.HasValue (cutRadius fun _ => c') g a := by
  wlog hlt : c < c' generalizing c c'
  · obtain rfl | h := (not_lt.1 hlt).eq_or_lt
    exacts [Iff.rfl, (this hc' hc hg' hg h).symm]
  obtain ⟨f, hf, hcone⟩ := exists_conical hg hg'
  have h1 : ∀ b ∈ Ioo (1 / 2 : ℝ) 2, b ∉ Ioo c c' →
      IsIsotopyEnd (𝓡 3) (V.region.pages {b})ᶜ f := fun b hb hb' =>
    hf.mono <| iUnion₂_subset fun r hr => ((V.isPageFamily_front n).disjoint r
      ⟨hc.1.trans hr.1, hr.2.trans hc'.2⟩ b hb fun h => hb' (h ▸ hr)).subset_compl_right
  have h2 := h1 c hc left_notMem_Ioo
  have h3 := h1 c' hc' right_notMem_Ioo
  have h4 := (V.isPageFamily_front n).comp c hc g f h2 hg
  have h5 := (V.isPageFamily_front n).comp c' hc' g f h3 hg'
  exact (hasValue_comp_iff hc hg.1.isBandGerm h2).symm.trans ((hasValue_iff_of_conical hlt hV h4.1
    h5.1 hcone).trans (hasValue_comp_iff hc' hg.1.isBandGerm h3))

/-- **The value is an invariant of isotopy** of the band germs. -/
theorem setOf_hasValue_eq_of_germIsotopic (hc : c ∈ Ioo (1 / 2 : ℝ) 2)
    (hc' : c' ∈ Ioo (1 / 2 : ℝ) 2) (hV : ∀ φ ∈ V.handles, IsUpright φ)
    (hg : V.IsStraightUp g c) (hg' : V.IsStraightUp g' c') (h : GermIsotopic (𝓡 3) g g') :
    {a | V.HasValue (cutRadius fun _ => c) g a} =
      {a | V.HasValue (cutRadius fun _ => c') g' a} := by
  obtain ⟨G, hG, rfl, rfl⟩ := h
  exact (V.isPageFamily_front n).eq_of_isGermFamily
    (v := fun g c => {a | V.HasValue (cutRadius fun _ => c) g a})
    (fun c hc g f hg _ hf => ext fun a => hasValue_comp_iff hc hg hf)
    (fun c hc c' hc' _ g _ h1 h2 => ext fun a => h1.hasValue_iff hc hc' hV h2) (by simp)
    (fun c _ g g' _ _ h _ _ => ext fun a =>
      ⟨fun ha => ha.congr_germ h, fun ha => ha.congr_germ fun i s => (h i s).symm⟩) hG hc hc' hg hg'

end OneHandlebody

/-- Isotopies of the front face carry straight bands with upward legs to such bands. -/
theorem IsCarriedBy.isStraightUp {V V' : OneHandlebody s t} {F : ℝ → Space → Space}
    {g : Fin n → ℝ × ℝ → V.region.Front} {g' : Fin n → ℝ × ℝ → V'.region.Front}
    (h : IsCarriedBy F V V' g g') (hg : V.IsStraightUp g c) : V'.IsStraightUp g' c := by
  refine ⟨h.isStraight hg.1 fun _ _ _ _ _ => rfl, fun φ' hφ' e => ?_⟩
  obtain ⟨φ, hφ, hφφ'⟩ : ∃ φ ∈ standardFeet s 0 ∪ V.handles, CarriesFeet (F 1) φ φ' := by
    obtain ⟨i, hi, rfl⟩ | hφ' := hφ'
    · exact ⟨_, Or.inl ⟨i, hi, rfl⟩, h.isFaceIsotopy.carriesFeet_floor hi⟩
    · obtain ⟨φ, hφ, h1⟩ := h.isCarriedTo.2 φ' hφ'
      exact ⟨φ, Or.inr hφ, h1⟩
  refine eq_empty_of_subset_empty (Subset.trans ?_ (hg.2 φ hφ e).subset)
  rintro v ⟨hv, hv', τ, ν, hf⟩
  exact ⟨hv, hv', τ, ν, (h.isFrame_iff hφφ' (hv.trans_lt
    (hg.1.isCut.mem φ (Or.inl hφ) e).2)).1 hf⟩

namespace Position

variable {x y : Position s t n}

/-- Isotopies of the attaching maps carry straight positions to straight ones. -/
theorem IsStraightAt.of_isCarriedBy {F : ℝ → Space → Space} (hx : x.IsStraightAt c)
    (h : IsCarriedBy F x.base y.base x.germ y.germ) (hy : ∀ φ ∈ y.base.handles, IsUpright φ) :
    y.IsStraightAt c :=
  ⟨hx.mem_Ioo, hy, h.isStraightUp hx.isStraightUp⟩

variable (s t n) in
/-- The set of values of a straight position is invariant under isotopies of the band germs and of
the attaching maps. -/
theorem isInvariant_hasValue : IsInvariant (s := s) (t := t) (n := n)
    (fun V => ∀ φ ∈ V.handles, IsUpright φ) IsStraightAt
    (fun x c => {a | x.base.HasValue (cutRadius fun _ => c) x.germ a}) where
  eq_of_germ V g g' hg hg' c c' hV h hc hc' := OneHandlebody.setOf_hasValue_eq_of_germIsotopic
    hc.mem_Ioo hc'.mem_Ioo hV hc.isStraightUp hc'.isStraightUp h
  of_face x y F c hx hy h hc := by
    have h1 := hc.of_isCarriedBy h hy
    obtain ⟨G, hG⟩ := h.exists_symm
    refine ⟨h1, ext fun a => ⟨h.hasValue hc.mem_Ioo fun u hu => ?_,
      hG.hasValue hc.mem_Ioo fun u hu => ?_⟩⟩
    exacts [h1.isStraightUp.1.exists_isDrawn hy rfl hu, hc.isStraightUp.1.exists_isDrawn hx rfl hu]

/-- Straight positions have a value. -/
theorem IsStraightAt.exists_hasValue (hx : x.IsStraightAt c) :
    ∃ a, x.base.HasValue (cutRadius fun _ => c) x.germ a := by
  obtain ⟨N, ι, hi, hr⟩ := x.base.exists_numbering
  obtain ⟨u, hu⟩ := OneHandlebody.exists_plugColours (cutRadius fun _ => c) x.germ hi hr
  obtain ⟨D, hD⟩ := hx.isStraightUp.1.exists_isDrawn hx.isUpright rfl hu.isColouring
  exact ⟨closedVal D, N, ι, u, D, hu, hD, rfl⟩

/-- **The value is computed at every straight position.** -/
theorem hasVal_iff (h : Relation.EqvGen Move x y) (hy : y.IsStraightAt c) :
    x.HasVal a ↔ y.base.HasValue (cutRadius fun _ => c) y.germ a := by
  refine ⟨fun ⟨z, c', hz, hc', ha⟩ => ?_, fun ha => ⟨y, c, h, hy, ha⟩⟩
  exact ((isInvariant_hasValue s t n).eq_of_eqvGen hc'.isUpright hy.isUpright hc' hy
    (hz.symm.trans _ _ _ h)).le ha

variable (x) in
/-- **Band germs in the front boundary of 1-handles have exactly one value.** -/
theorem existsUnique_hasVal : ∃! a, x.HasVal a := by
  obtain ⟨y, c, h, hy⟩ := x.exists_isStraightAt
  obtain ⟨a, ha⟩ := hy.exists_hasValue
  exact ⟨a, (hasVal_iff h hy).2 ha, fun b hb => ((hasVal_iff h hy).1 hb).unique ha⟩

end Position

/-- **Every relative 2-handlebody has exactly one value.** -/
theorem Handlebody.existsUnique_hasVal (W : Handlebody s t) : ∃! a, W.HasVal a := by
  obtain ⟨n, g, hg⟩ := W.exists_isSweptBy
  obtain ⟨a, ha, h⟩ := hg.position.existsUnique_hasVal
  exact ⟨a, ⟨n, g, hg, ha⟩, fun b hb => h b (hb.of_isSweptBy hg)⟩

end FurtherNotions.RelativeHandlebody

end
