/-
Composites of births along a system of circles in any order.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.AlongMoves
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.BasedGroupoid
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.DualDiscs
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.GoodDuals
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.SurgeryLifts

/-!
# Births along a system of circles in any order

In a composite of births along a system of circles every circle can come last. So the composite
depends on the circles alone.

## Main results

* `FurtherProofs.FloerNaturality.BendTheory.Arrow.IsAlong.exists_handle`: every circle can come
  last;
* `FurtherProofs.FloerNaturality.BendTheory.Arrow.IsAlong.eq`: composites of births along the same
  circles are equal.
-/

noncomputable section

open CategoryTheory Set Function Canon FundamentalGroup
open scoped Manifold ContDiff

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F₀ F F' : BasedSurface} {G H : Type*} [Group G] [Group H] {c : Set (Set F)}

/-- The loops that die after surgery are those with one more disc. -/
theorem Cut.Lifts.adds {K : Cut F} {ρ' : FundamentalGroup K.base K.base.point →* G}
    {ρ : FundamentalGroup F F.point →* G} (h : K.Lifts ρ' ρ) :
    K.Adds ρ'.ker K.curve K.curve.range ρ.ker :=
  ⟨h.bounds, fun p q hp hq => by rw [MonoidHom.mem_ker, MonoidHom.mem_ker, h.apply_eq p q hp hq]⟩

/-- The circles of a system that are left after surgery on two of them. -/
theorem Cut.after_after (hc : F.IsCircleSystem c) {K K' : Cut F} (hK : K.curve.range ∈ c)
    (hK' : K'.curve.range ∈ c) (hne : K'.curve.range ≠ K.curve.range) {L : Cut K.base}
    (hL : K.cap.toFun '' K'.curve.range = L.curve.range) :
    L.after (K.after c) = (fun S => L.cap.toFun '' (K.cap.toFun '' S)) ''
      (c \ ({K.curve.range} ∪ {K'.curve.range})) := by
  have h1 : K.after c \ {L.curve.range} =
      (K.cap.toFun '' ·) '' (c \ ({K.curve.range} ∪ {K'.curve.range})) := by
    ext S'
    constructor
    · rintro ⟨⟨S, hS, rfl⟩, hS'⟩
      exact ⟨S, ⟨hS.1, fun h => h.elim hS.2 fun h => hS' (by
        rw [mem_singleton_iff.1 h]
        exact hL)⟩, rfl⟩
    · rintro ⟨S, ⟨hS, hS'⟩, rfl⟩
      refine ⟨⟨S, ⟨hS, fun h => hS' (.inl h)⟩, rfl⟩, fun h => hS' (.inr ?_)⟩
      exact (K.cap.leftInvOn.injOn.image_eq_image_iff
        (hc.subset_compl hK ⟨hS, fun h => hS' (.inl h)⟩) (hc.subset_compl hK ⟨hK', hne⟩)).1
          ((mem_singleton_iff.1 h).trans hL.symm)
  exact (congrArg ((L.cap.toFun '' ·) '' ·) h1).trans (image_image _ _ _)

/-- The other circles after surgery on two circles in both orders. -/
theorem Cut.IsSquare.image_after {K K' : Cut F} {L' : Cut K.base} {L : Cut K'.base}
    {h : Diffeo L'.base L.base} (hs : K.IsSquare K' L' L h) (hc : F.IsCircleSystem c)
    (hK : K.curve.range ∈ c) (hK' : K'.curve.range ∈ c) (hne : K.curve.range ≠ K'.curve.range) :
    (h '' ·) '' L'.after (K.after c) = L.after (K'.after c) := by
  rw [Cut.after_after hc hK hK' hne.symm hs.image_curve', Cut.after_after hc hK' hK hne
    hs.image_curve, union_comm {K'.curve.range}]
  refine (image_image _ _ _).trans (image_congr fun S hS => ?_)
  refine (image_image _ _ _).trans ((image_image _ _ _).trans (Eq.trans ?_
    (image_image _ _ _).symm))
  exact image_congr fun x hx => hs.apply_toFun x fun h' => h'.elim
    (hc.subset_compl hK ⟨hS.1, fun h => hS.2 (.inl h)⟩ hx)
    (hc.subset_compl hK' ⟨hS.1, fun h => hS.2 (.inr h)⟩ hx)

namespace BendTheory.Arrow

variable {C : Type u} [Category.{v} C] {T : BendTheory C} {P : T.Pair F₀}
  {ι : FundamentalGroup F₀ F₀.point →* G} {κ : G →* H} {ρ : FundamentalGroup F F.point →* G}
  {x : T.Arrow P F}

/-- All loops are, in the given space, loops off the circles. -/
theorem IsAlong.exists_loop (h : IsAlong ι κ P ρ c x) (hc : F.IsCircleSystem c)
    (z : FundamentalGroup F F.point) : ∃ p : Path F.point F.point, (∀ t, p t ∉ ⋃₀ c) ∧
      κ (ρ (fromPath (.mk p))) = κ (ρ z) := by
  induction h with
  | @move F ρ g h =>
    obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective z
    exact ⟨p, fun t => by simp, rfl⟩
  | @handle F ρ c K e ρ' x hK hρ he hx ih =>
    have hA : IsClosed (⋃₀ K.after c) := by
      have hc' := hc.after hK
      rw [sUnion_eq_biUnion]
      exact hc'.finite.isClosed_biUnion fun S hS => hc'.isClosed hS
    obtain ⟨p, hp, hpz⟩ := K.exists_mul_inv_mem e inferInstance (hρ.comp κ).bounds he z
    have hp' : ∀ t, p t ∉ K.curve.range := fun t h => hp t (.inl h)
    obtain ⟨q, hq, hqp⟩ := ih (hc.after hK) (fromPath (.mk (K.loop p hp')))
    obtain ⟨r, q', h, hr, hq', hh⟩ := K.exists_homotopy_off hA q hq
    refine ⟨r, ?_, ?_⟩
    · rintro t ⟨S, hS, ht⟩
      have h1 : q' t ∉ ⋃₀ K.after c := by simpa using hh (1, t)
      refine h1 ⟨_, ⟨S, ⟨hS, fun h => hr t (h ▸ ht)⟩, rfl⟩, r t, ht, (hq' t).symm⟩
    · have h1 : κ (ρ z) = κ (ρ (fromPath (.mk p))) := mul_inv_eq_one.1 (by
        rw [← map_inv, ← map_inv, ← map_mul, ← map_mul]
        exact hpz)
      rw [h1, hρ.apply_eq r q' hr hq', hρ.apply_eq p (K.loop p hp') hp' fun t => rfl, ← hqp]
      exact congrArg (fun y => κ (ρ' y)) (Path.Homotopic.Quotient.eq.2 ⟨h.symm⟩)

/-- All dual circles that die in the given space give the same birth. -/
theorem IsAlong.handle_eq (hB : T.BirthsAgree) (hP : T.upper P = (κ.comp ι).ker) {K : Cut F}
    {ρ' : FundamentalGroup K.base K.base.point →* G} {c' : Set (Set K.base)}
    {x' : T.Arrow P K.base} (h : IsAlong ι κ P ρ' c' x') (hρ : K.Lifts ρ' ρ) {e e' : K.Dual}
    (he : Body.Bounds (κ.comp ρ).ker e.curve) (he' : Body.Bounds (κ.comp ρ).ker e'.curve) :
    x'.handle K e = x'.handle K e' :=
  (h.isSplit hP).handle_eq hB ((hρ.comp κ).adds.near inferInstance he he')

/-- The last cut can be replaced by another cut along the same circle. -/
theorem IsAlong.exists_handle_of_range_eq (hc : F.IsCircleSystem c) {K K' : Cut F}
    (hK : K.curve.range ∈ c) (hKK : K.curve.range = K'.curve.range)
    {ρ₁ : FundamentalGroup K.base K.base.point →* G}
    {ρ' : FundamentalGroup K'.base K'.base.point →* G} (hρ₁ : K.Lifts ρ₁ ρ) (hρ : K'.Lifts ρ' ρ)
    {e : K.Dual} (he : Body.Bounds (κ.comp ρ).ker e.curve) {y : T.Arrow P K.base}
    (hy : IsAlong ι κ P ρ₁ (K.after c) y) : ∃ (e' : K'.Dual) (y' : T.Arrow P K'.base),
      Body.Bounds (κ.comp ρ).ker e'.curve ∧ IsAlong ι κ P ρ' (K'.after c) y' ∧
        y.handle K e = y'.handle K' e' := by
  obtain ⟨g, h, hg, hgU, hh⟩ := Cut.exists_induces_of_range_eq hKK (hc.isOpen_others K)
    (hc.subset_others hK)
  obtain ⟨e', he'⟩ := hh.exists_dual e
  have h1 : (g '' ·) '' c = c := (image_congr fun S hS => by
    by_cases h : S = K.curve.range
    · rw [h, hh.image_curve, hKK]
    · exact (image_congr fun y hy => hgU y fun h' => h' ⟨S, ⟨hS, h⟩, hy⟩).trans
        (image_id' _)).trans (image_id' _)
  have hg1 : ρ.comp g.loops = ρ := by
    rw [Diffeo.loops_of_isTrivial hg, MonoidHom.comp_id]
  have h2 : ρ'.comp h.loops = ρ₁ := by
    have h3 : (ρ₁.comp h.symm.loops).comp h.loops = ρ₁ := by
      rw [MonoidHom.comp_assoc, h.loops_symm_comp, MonoidHom.comp_id]
    rw [hρ.unique (hh.lifts (ρ' := ρ₁.comp h.symm.loops) (by rwa [h3, hg1])), h3]
  refine ⟨e', y.move h, (Body.bounds_comap_iff inferInstance g he').1 ?_, ?_, ?_⟩
  · rwa [MonoidHom.comap_ker, MonoidHom.comp_assoc, hg1]
  · have h3 := hy.map (hc.after hK) h h2
    rwa [hh.image_after hc hK, h1] at h3
  · rw [← move_handle hh he', move_of_isTrivial hg]

/-- **Every circle of a system can come last.** -/
theorem IsAlong.exists_handle (hT : T.Commutes) (hB : T.BirthsAgree)
    (hP : T.upper P = (κ.comp ι).ker) (h : IsAlong ι κ P ρ c x) (hc : F.IsCircleSystem c)
    {K : Cut F} (hK : K.curve.range ∈ c) {ρ' : FundamentalGroup K.base K.base.point →* G}
    (hρ : K.Lifts ρ' ρ) : ∃ (e : K.Dual) (y : T.Arrow P K.base),
      Body.Bounds (κ.comp ρ).ker e.curve ∧ IsAlong ι κ P ρ' (K.after c) y ∧ x = y.handle K e := by
  induction h with
  | @move F ρ g h => exact absurd hK (notMem_empty _)
  | @handle F ρ c K₁ e₁ ρ₁ x₁ hK₁ hρ₁ he₁ hx₁ ih =>
    by_cases hKK : K₁.curve.range = K.curve.range
    · -- the same circle
      exact hx₁.exists_handle_of_range_eq hc hK₁ hKK hρ₁ hρ he₁
    · -- two circles
      have hd : Disjoint K₁.curve.range K.curve.range := hc.disjoint hK₁ hK hKK
      obtain ⟨L', L, h, hs⟩ := Cut.exists_isSquare hd (hc.isConnected_pair hK₁ hK)
      obtain ⟨e, e', d, d', hed, hed', hee', he, he'⟩ := hs.exists_duals (θ := κ.comp ρ)
        (hρ₁.comp κ).bounds (hρ.comp κ).bounds fun z => by
          obtain ⟨p, hp, hpz⟩ := (IsAlong.handle K₁ e₁ hK₁ hρ₁ he₁ hx₁).exists_loop hc z
          exact ⟨p, fun t h => hp t (h.elim (fun h => ⟨_, hK₁, h⟩) fun h => ⟨_, hK, h⟩), hpz⟩
      have hL' : L'.curve.range ∈ K₁.after c := ⟨_, ⟨hK, Ne.symm hKK⟩, hs.image_curve'⟩
      have hL : L.curve.range ∈ K.after c := ⟨_, ⟨hK₁, hKK⟩, hs.image_curve⟩
      obtain ⟨ρ₂, hρ₂⟩ := L'.exists_lifts ((hρ₁.bounds_iff hd.symm hs.image_curve').2 hρ.bounds)
      obtain ⟨d₁, y, hd₁, hy, rfl⟩ := ih (hc.after hK₁) hL' hρ₂
      have hd' : Body.Bounds (κ.comp ρ₁).ker d'.curve :=
        ((hρ₁.comp κ).bounds_iff hed'.disjoint hed'.image_curve).2 he'
      have h2 : (ρ₂.comp h.symm.loops).comp h.loops = ρ₂ := by
        rw [MonoidHom.comp_assoc, h.loops_symm_comp, MonoidHom.comp_id]
      refine ⟨e', (y.move h).handle L d, he', ?_, ?_⟩
      · refine .handle L d hL (hs.lifts hρ₁ hρ (by rwa [h2]))
          (((hρ.comp κ).bounds_iff hed.disjoint hed.image_curve).2 he) ?_
        rw [← hs.image_after hc hK₁ hK hKK]
        exact hy.map ((hc.after hK₁).after hL') h h2
      · rw [hx₁.handle_eq hB hP hρ₁ he₁ he, hy.handle_eq hB hP hρ₂ hd₁ hd',
          handle_handle hT hs hed hed' hee']

/-- Diffeomorphisms of the first surface that agree on loops carry `P` to the same pair. -/
theorem refl_move_eq (hι : Injective ι) {g g' : Diffeo F₀ F} (hg : ρ.comp g.loops = ι)
    (hg' : ρ.comp g'.loops = ι) : (refl P).move g = (refl P).move g' := by
  have hloops : g.loops = g'.loops := MonoidHom.ext fun z => by
    obtain ⟨z', hz'⟩ := g.loops_surjective (g'.loops z)
    have h1 : ι z' = ι z := by
      rw [← hg, MonoidHom.comp_apply, hz', ← MonoidHom.comp_apply, hg', hg]
    rw [← hz', hι h1]
  have hgg : g.trans (g.symm.trans g') = g' :=
    Diffeo.ext fun z => congrArg g' (g.toDiffeomorph.symm_apply_apply z)
  rw [← hgg, move_trans, move_of_isTrivial (Diffeo.isTrivial_symm_trans hloops)]

/-- **Composites of births along the same circles are equal.** -/
theorem IsAlong.eq (hT : T.Commutes) (hB : T.BirthsAgree) (hι : Injective ι)
    (hP : T.upper P = (κ.comp ι).ker) (h : IsAlong ι κ P ρ c x) (hc : F.IsCircleSystem c)
    {x' : T.Arrow P F} (h' : IsAlong ι κ P ρ c x') : x = x' := by
  induction h with
  | @move F ρ g hg =>
    obtain ⟨g', hg', rfl⟩ : ∃ g' : Diffeo F₀ F, ρ.comp g'.loops = ι ∧ x' = (refl P).move g' := by
      cases h' with
      | move g' hg' => exact ⟨g', hg', rfl⟩
      | handle K e hK => exact absurd hK (notMem_empty _)
    exact refl_move_eq hι hg hg'
  | @handle F ρ c K e ρ' x hK hρ he hx ih =>
    obtain ⟨e', y, he', hy, rfl⟩ := h'.exists_handle hT hB hP hc hK hρ
    rw [ih (hc.after hK) hy, hy.handle_eq hB hP hρ he he']

end BendTheory.Arrow

end FurtherProofs.FloerNaturality

end
