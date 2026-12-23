import Canon.Lemmas.KLR.StendhalPicture.Reading
import Mathlib.Topology.Order.IntermediateValue

/-!
# What an isotopy of drawn Stendhal diagrams keeps

An isotopy moves the points of a strand along the strand without changing their order. So it keeps
the order of the strands at the bottom and, on each strand, the sequence of its crossings and dots.
-/

universe u

namespace KLR

variable {I : Type u} {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}

namespace StendhalPicture

/-- The homeomorphism `φ` of the strip takes the curve `f` to the curve `g`. -/
def Takes (φ : Strip ≃ₜ Strip) (f g : C(unitInterval, ℝ)) : Prop :=
  φ '' {p | p.1 = f p.2} = {p | p.1 = g p.2}

namespace Takes

variable {φ : Strip ≃ₜ Strip} {f g : C(unitInterval, ℝ)} (h : Takes φ f g)

include h

/-- The image of a point of a curve lies on the image of the curve. -/
theorem apply (y : unitInterval) : φ (f y, y) = (g (φ (f y, y)).2, (φ (f y, y)).2) :=
  Prod.ext (h ▸ ⟨(f y, y), rfl, rfl⟩ : φ (f y, y) ∈ {p : Strip | p.1 = g p.2}) rfl

/-- Every point of the image of a curve is the image of a point of the curve. -/
theorem exists_apply_eq (z : unitInterval) : ∃ y, φ (f y, y) = (g z, z) := by
  obtain ⟨p, hp, e⟩ := (h.symm ▸ rfl : ((g z, z) : Strip) ∈ φ '' {p | p.1 = f p.2})
  exact ⟨p.2, by rw [← e]; exact congrArg φ (Prod.ext (Eq.symm hp) rfl)⟩

/-- Different points of a curve go to different heights. -/
theorem height_injective : Function.Injective fun y => (φ (f y, y)).2 := fun y z e => by
  have e' : φ (f y, y) = φ (f z, z) := by
    rw [h.apply y, h.apply z]; exact congrArg (fun z => (g z, z)) e
  exact congrArg Prod.snd (φ.injective e')

/-- Curves that meet at most once are taken to such curves. -/
theorem subsingleton {f' g' : C(unitInterval, ℝ)} (h' : Takes φ f' g')
    (hs : {y | f y = f' y}.Subsingleton) : {y | g y = g' y}.Subsingleton := by
  have key {y} (hy : g y = g' y) : ∃ z, f z = f' z ∧ φ (f z, z) = (g y, y) := by
    obtain ⟨z, hz⟩ := h.exists_apply_eq y
    obtain ⟨z', hz'⟩ := h'.exists_apply_eq y
    have e : (f z, z) = (f' z', z') := φ.injective (by rw [hz, hz', show g y = g' y from hy])
    obtain rfl : z = z' := congrArg Prod.snd e
    exact ⟨z, congrArg Prod.fst e, hz⟩
  intro y hy y' hy'
  obtain ⟨z, hz, e⟩ := key hy
  obtain ⟨z', hz', e'⟩ := key hy'
  obtain rfl := hs hz hz'
  exact congrArg Prod.snd (e.symm.trans e')

end Takes

/-- An isotopy, stopped at some moment. -/
theorem continuous_stop {φ : unitInterval → Strip ≃ₜ Strip}
    (hφ : Continuous fun p : unitInterval × Strip => φ p.1 p.2) (u : unitInterval) :
    Continuous fun p : unitInterval × Strip => φ (u * p.1) p.2 :=
  hφ.comp (Continuous.prodMk (Continuous.subtype_mk (by fun_prop) _) continuous_snd)

section Isotopy

variable {f f' g g' : C(unitInterval, ℝ)} {φ : unitInterval → Strip ≃ₜ Strip}
  (hφ : Continuous fun p : unitInterval × Strip => φ p.1 p.2) (h0 : φ 0 = Homeomorph.refl Strip)

include hφ h0

/-- An isotopy keeps the order of the points of a curve. -/
theorem strictMono_height (hf : ∀ t, ∃ g, Takes (φ t) f g) (t : unitInterval) :
    StrictMono fun y => (φ t (f y, y)).2 := by
  have hc : ∀ y, Continuous fun t => (φ t (f y, y)).2 := fun y =>
    continuous_snd.comp (hφ.comp (continuous_id.prodMk continuous_const))
  obtain ⟨g, h⟩ := hf t
  refine Continuous.strictMono_of_inj_boundedOrder
    (continuous_snd.comp ((φ t).continuous.comp (f.continuous.prodMk continuous_id))) ?_
    h.height_injective
  by_contra! hlt
  have h1 : (φ 0 (f ⊥, ⊥)).2 ≤ (φ 0 (f ⊤, ⊤)).2 := by
    rw [h0]; exact bot_le (a := (⊤ : unitInterval))
  obtain ⟨u, hu⟩ := intermediate_value_univ₂ (hc ⊥) (hc ⊤) h1 hlt.le
  obtain ⟨g', h'⟩ := hf u
  exact (bot_lt_top (α := unitInterval)).ne (h'.height_injective hu)

/-- An isotopy keeps the ends of a curve at the bottom and at the top. -/
theorem height_eq (hf : ∀ t, ∃ g, Takes (φ t) f g) (t : unitInterval) {z : unitInterval}
    (hz : z = 0 ∨ z = 1) : (φ t (f z, z)).2 = z := by
  obtain ⟨g, h⟩ := hf t
  obtain ⟨y, hy⟩ := h.exists_apply_eq z
  have hy' : (φ t (f y, y)).2 = z := congrArg Prod.snd hy
  have hm := (strictMono_height hφ h0 hf t).monotone
  rcases hz with rfl | rfl
  · exact le_antisymm ((hm unitInterval.nonneg').trans_eq hy') unitInterval.nonneg'
  · exact le_antisymm unitInterval.le_one' (hy'.symm.trans_le (hm unitInterval.le_one'))

/-- An isotopy keeps the order of two curves at the bottom and at the top, if their images never
meet there. -/
theorem lt_of_isotopy {y : unitInterval} (hy : y = 0 ∨ y = 1)
    (hf : ∀ t, ∃ g g', Takes (φ t) f g ∧ Takes (φ t) f' g' ∧ g y ≠ g' y)
    (hg : Takes (φ 1) f g) (hg' : Takes (φ 1) f' g') (h : f y < f' y) : g y < g' y := by
  have hf₁ (t) : ∃ g, Takes (φ t) f g := let ⟨g, _, h, _⟩ := hf t; ⟨g, h⟩
  have hf₂ (t) : ∃ g, Takes (φ t) f' g := let ⟨_, g, _, h, _⟩ := hf t; ⟨g, h⟩
  have hc (f : C(unitInterval, ℝ)) : Continuous fun t => (φ t (f y, y)).1 :=
    continuous_fst.comp (hφ.comp (continuous_id.prodMk continuous_const))
  have key {u : unitInterval} {f g : C(unitInterval, ℝ)} (hf : ∀ t, ∃ g, Takes (φ t) f g)
      (h : Takes (φ u) f g) : (φ u (f y, y)).1 = g y := by
    have e := h.apply y
    rw [height_eq hφ h0 hf u hy] at e
    exact congrArg Prod.fst e
  by_contra! hlt
  rw [← key hf₁ hg, ← key hf₂ hg'] at hlt
  obtain ⟨u, hu⟩ := intermediate_value_univ₂ (hc f) (hc f') (a := 0) (by rw [h0]; exact h.le) hlt
  obtain ⟨e, e', he, he', hne⟩ := hf u
  rw [key hf₁ he, key hf₂ he'] at hu
  exact hne hu

end Isotopy

variable {P P' : StendhalPicture lam ν}

theorem IsImage.takes {φ : Strip ≃ₜ Strip} (h : IsImage φ P P') (s : Strand l ν) :
    Takes φ (P.curve s) (P'.curve s) := h.image_points s

/-- Different strands do not meet at the bottom and at the top. -/
theorem curve_ne (P : StendhalPicture lam ν) {s t : Strand l ν} (h : s ≠ t) {y : unitInterval}
    (hy : y = 0 ∨ y = 1) : P.curve s y ≠ P.curve t y := fun e => by
  rcases hy with rfl | rfl
  · exact lt_irrefl _ (P.crosses h e).1
  · exact lt_irrefl _ (P.crosses h e).2.1

/-- An isotopy keeps the order of the strands at the bottom and at the top. -/
theorem Isotopic.lt_iff (h : P.Isotopic P') (s t : Strand l ν) {y : unitInterval}
    (hy : y = 0 ∨ y = 1) : P.curve s y < P.curve t y ↔ P'.curve s y < P'.curve t y := by
  obtain ⟨φ, hφ, h0, hE, h1⟩ := h
  have main {s t} (hst : P.curve s y < P.curve t y) : P'.curve s y < P'.curve t y :=
    lt_of_isotopy hφ h0 hy (fun u => let ⟨E, hE⟩ := hE u
      ⟨_, _, hE.takes s, hE.takes t, E.curve_ne (fun e => hst.ne (by rw [e])) hy⟩)
      (h1.takes s) (h1.takes t) hst
  refine ⟨main, fun hst => ?_⟩
  by_contra! hlt
  rcases hlt.eq_or_lt with e | hlt
  · exact P.curve_ne (fun e' => hst.ne (by rw [e'])) hy e.symm
  · exact lt_asymm hst (main hlt)

/-- An isotopy keeps the labels. -/
theorem Isotopic.label_eq (h : P.Isotopic P') : P'.label = P.label := by
  obtain ⟨φ, -, -, -, h1⟩ := h
  exact h1.label_eq

/-- The crossings and dots on a strand go to crossings of the same strands and to dots. -/
theorem IsImage.hasEvent_iff {φ : Strip ≃ₜ Strip} (h : IsImage φ P P') {s : Strand l ν}
    {e : Sym2 (Strand l ν)} (hs : s ∈ e) (y : unitInterval) :
    P.HasEvent y e ↔ P'.HasEvent (φ (P.curve s y, y)).2 e := by
  constructor
  · rintro (⟨t, r, htr, hy, rfl⟩ | ⟨a, hy, rfl⟩)
    · have e : (P.curve t y, y) = (P.curve r y, y) := Prod.ext hy rfl
      have hs' : φ (P.curve s y, y) = φ (P.curve t y, y) := by
        rcases Sym2.mem_iff.1 hs with rfl | rfl
        · rfl
        · rw [e]
      refine Or.inl ⟨t, r, htr, ?_, rfl⟩
      rw [hs']
      have e1 := congrArg Prod.fst ((h.takes t).apply y)
      have e2 := congrArg Prod.fst ((h.takes r).apply y)
      rw [← e] at e2
      exact e1.symm.trans e2
    · obtain rfl : s = Sum.inr a := by simpa using hs
      have hm : φ (P.curve (Sum.inr a) y, y) ∈ P'.dotPoints a :=
        h.image_dotPoints a ▸ ⟨_, ⟨hy, rfl⟩, rfl⟩
      exact Or.inr ⟨a, hm.1, rfl⟩
  · rintro (⟨t, r, htr, hy, rfl⟩ | ⟨a, hy, rfl⟩)
    · obtain ⟨yt, ht⟩ := (h.takes t).exists_apply_eq (φ (P.curve s y, y)).2
      obtain ⟨yr, hr⟩ := (h.takes r).exists_apply_eq (φ (P.curve s y, y)).2
      have e : (P.curve t yt, yt) = (P.curve r yr, yr) := φ.injective (by
        rw [ht, hr]; exact Prod.ext hy rfl)
      have e2 : yt = yr := congrArg Prod.snd e
      subst e2
      have hyt : y = yt := by
        rcases Sym2.mem_iff.1 hs with rfl | rfl
        · exact (h.takes s).height_injective (congrArg Prod.snd ht).symm
        · exact (h.takes s).height_injective (congrArg Prod.snd hr).symm
      subst hyt
      exact Or.inl ⟨t, r, htr, congrArg Prod.fst e, rfl⟩
    · obtain rfl : s = Sum.inr a := by simpa using hs
      have hm : φ (P.curve (Sum.inr a) y, y) ∈ P'.dotPoints a :=
        ⟨hy, congrArg Prod.fst ((h.takes (Sum.inr a)).apply y)⟩
      rw [← h.image_dotPoints a] at hm
      obtain ⟨p, hp, e⟩ := hm
      obtain rfl := φ.injective e
      exact Or.inr ⟨a, hp.1, rfl⟩

/-- An isotopy keeps the crossings and dots on every strand and their order. -/
theorem Isotopic.filter_eq {L L' : List (unitInterval × Sym2 (Strand l ν))} (h : P.Isotopic P')
    (hL : P.Reads L) (hL' : P'.Reads L') (s : Strand l ν) :
    (L.map Prod.snd).filter (fun e => decide (s ∈ e)) =
      (L'.map Prod.snd).filter (fun e => decide (s ∈ e)) := by
  obtain ⟨φ, hφ, h0, hE, h1⟩ := h
  have hmono := strictMono_height hφ h0 (fun t => let ⟨E, hE⟩ := hE t; ⟨_, hE.takes s⟩) 1
  set η : unitInterval → unitInterval := fun y => (φ 1 (P.curve s y, y)).2 with hη
  have key : (L.filter fun p => decide (s ∈ p.2)).map (Prod.map η id) =
      L'.filter fun p => decide (s ∈ p.2) := by
    have hs1 : ((L.filter fun p => decide (s ∈ p.2)).map (Prod.map η id)).Pairwise
        fun p q => p.1 < q.1 :=
      List.pairwise_map.2 ((hL.1.filter _).imp fun hpq => hmono hpq)
    have hs2 : (L'.filter fun p => decide (s ∈ p.2)).Pairwise fun p q => p.1 < q.1 := hL'.1.filter _
    refine List.Perm.eq_of_pairwise (fun a b _ _ hab hba => absurd hab (lt_asymm hba)) hs1 hs2
      ((List.perm_ext_iff_of_nodup (hs1.imp fun hpq e => hpq.ne (congrArg Prod.fst e))
        (hs2.imp fun hpq e => hpq.ne (congrArg Prod.fst e))).2 ?_)
    rintro ⟨z, e⟩
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.exists, Prod.map_apply, id,
      Prod.mk.injEq]
    constructor
    · rintro ⟨y, e', ⟨hy, hs⟩, rfl, rfl⟩
      exact ⟨(hL'.2 _ _).1 ((h1.hasEvent_iff hs y).1 ((hL.2 _ _).2 hy)), hs⟩
    · rintro ⟨hz, hs⟩
      obtain ⟨y, hy⟩ := (h1.takes s).exists_apply_eq z
      have hy' : η y = z := congrArg Prod.snd hy
      refine ⟨y, e, ⟨(hL.2 _ _).1 ((h1.hasEvent_iff hs y).2 ?_), hs⟩, hy', rfl⟩
      change P'.HasEvent (η y) e
      rw [hy']
      exact (hL'.2 _ _).2 hz
  rw [List.filter_map, List.filter_map]
  have := congrArg (List.map Prod.snd) key
  rw [List.map_map] at this
  exact this

end StendhalPicture

end KLR
