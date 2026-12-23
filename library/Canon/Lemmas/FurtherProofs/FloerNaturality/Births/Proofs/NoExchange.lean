/-
Disjoint births that commute up to a natural automorphism commute.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.AlongSystems
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.BentArrows
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.FixedBirths
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ThreeCircles

/-!
# The automorphism of an exchange of births

Let disjoint bends commute up to a natural automorphism `ε`, and let births see only the class of
the dual circle. Then `ε` is the identity.

Route: three circles bound a pair of pants. A birth along one of them before a birth along a second
one is, up to `ε`, one in the other order. The first circle can slide over the last one to the third
circle. Three exchanges and three slides lead back to the first two circles in their order, and so
do two exchanges. Hence the composite of the births is not changed by the cube and by the square of
`ε`.

## Main results

* `FurtherProofs.FloerNaturality.BendTheory.CommutesUpTo.eq_refl`.
-/

noncomputable section

open CategoryTheory Set Function Canon
open scoped Manifold ContDiff

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F₀ F : BasedSurface} {G H : Type*} [Group G] [Group H] {c : Set (Set F)}

/-- The second circle of a pair after surgery on the first one. -/
theorem Cut.after_pair (K : Cut F) {a : Set F} (h : a ≠ K.curve.range) :
    K.after {a, K.curve.range} = {K.cap.toFun '' a} := by
  have h1 : ({a, K.curve.range} : Set (Set F)) \ {K.curve.range} = {a} := by
    rw [insert_sdiff_of_notMem _ (mem_singleton_iff.not.2 h), Set.sdiff_self, insert_empty_eq]
  exact (congrArg ((K.cap.toFun '' ·) '' ·) h1).trans image_singleton

/-- After surgery on the only circle no circles are left. -/
theorem Cut.after_self (K : Cut F) : K.after {K.curve.range} = ∅ :=
  (congrArg ((K.cap.toFun '' ·) '' ·) Set.sdiff_self).trans (image_empty _)

namespace BendTheory

variable {C : Type u} [Category.{v} C] {T : BendTheory C} {P : T.Pair F₀}
  {ε : ∀ {F : BasedSurface} (P : T.Pair F), T.obj P ≅ T.obj P}

namespace Arrow

variable (ι : FundamentalGroup F₀ F₀.point →* G) (κ : G →* H)

/-- The morphism is a composite of births along the circles in `c`, the last one along `b`. -/
def IsLast (P : T.Pair F₀) (ρ : FundamentalGroup F F.point →* G) (c : Set (Set F)) (b : Set F)
    (x : T.Arrow P F) : Prop :=
  ∃ (K : Cut F) (e : K.Dual) (ρ' : FundamentalGroup K.base K.base.point →* G)
    (y : T.Arrow P K.base), K.curve.range = b ∧ K.Lifts ρ' ρ ∧
      Body.Bounds (κ.comp ρ).ker e.curve ∧ IsAlong ι κ P ρ' (K.after c) y ∧ y.handle K e = x

variable {ι κ} {ρ : FundamentalGroup F F.point →* G} {b : Set F} {x x' : T.Arrow P F}

/-- Some birth is the last one. -/
theorem IsAlong.exists_isLast (h : IsAlong ι κ P ρ c x) :
    (c = ∅ ∧ ∃ g : Diffeo F₀ F, ρ.comp g.loops = ι ∧ (refl P).move g = x) ∨
      ∃ b ∈ c, IsLast ι κ P ρ c b x := by
  cases h with
  | move g h => exact .inl ⟨rfl, g, h, rfl⟩
  | handle K e hK hρ he hx => exact .inr ⟨_, hK, K, e, _, _, rfl, hρ, he, hx, rfl⟩

/-- Composites of births are monomorphisms. -/
theorem IsAlong.mono (h : IsAlong ι κ P ρ c x) : Mono x.hom := by
  induction h with
  | move g h => exact inferInstanceAs (Mono (𝟙 _ ≫ (T.map g rfl).hom))
  | @handle F ρ c K e ρ' x hK hρ he hx ih =>
    exact inferInstanceAs (Mono (x.hom ≫ T.birth K e x.pair))

/-- Composites of births with a last one are monomorphisms. -/
theorem IsLast.mono (h : IsLast ι κ P ρ c b x) : Mono x.hom := by
  obtain ⟨K, e, ρ', y, -, -, -, hy, rfl⟩ := h
  have := hy.mono
  exact inferInstanceAs (Mono (y.hom ≫ T.birth K e y.pair))

/-- The last birth can be replaced by one after another cut along the same circle. -/
theorem IsLast.exists_handle (h : IsLast ι κ P ρ c b x) (hc : F.IsCircleSystem c) (hb : b ∈ c)
    {K : Cut F} (hK : K.curve.range = b) {ρ' : FundamentalGroup K.base K.base.point →* G}
    (hρ : K.Lifts ρ' ρ) : ∃ (e : K.Dual) (y : T.Arrow P K.base),
      Body.Bounds (κ.comp ρ).ker e.curve ∧ IsAlong ι κ P ρ' (K.after c) y ∧ x = y.handle K e := by
  obtain ⟨K₁, e₁, ρ₁, x₁, rfl, hρ₁, he₁, hx₁, rfl⟩ := h
  exact hx₁.exists_handle_of_range_eq hc hb hK.symm hρ₁ hρ he₁

/-- Composites with the same last circle are equal when those of the other births are. -/
theorem IsLast.eq (hB : T.BirthsAgree) (hP : T.upper P = (κ.comp ι).ker)
    (hc : F.IsCircleSystem c) (hb : b ∈ c) (h : IsLast ι κ P ρ c b x) (h' : IsLast ι κ P ρ c b x')
    (hu : ∀ (K : Cut F) (ρ' : FundamentalGroup K.base K.base.point →* G) (y y' : T.Arrow P K.base),
      K.curve.range = b → IsAlong ι κ P ρ' (K.after c) y → IsAlong ι κ P ρ' (K.after c) y' →
        y = y') : x = x' := by
  obtain ⟨K, e, ρ', y, hK, hρ, he, hy, rfl⟩ := h
  obtain ⟨e', y', he', hy', rfl⟩ := h'.exists_handle hc hb hK hρ
  rw [hu K ρ' y y' hK hy hy', hy'.handle_eq hB hP hρ he he']

/-- Composites of births along at most one circle are equal. -/
theorem IsAlong.eq_of_subsingleton (hB : T.BirthsAgree) (hι : Injective ι)
    (hP : T.upper P = (κ.comp ι).ker) (hc : F.IsCircleSystem c) (hs : c.Subsingleton)
    (h : IsAlong ι κ P ρ c x) (h' : IsAlong ι κ P ρ c x') : x = x' := by
  rcases h.exists_isLast with ⟨rfl, g, hg, rfl⟩ | ⟨b, hb, hx⟩
  · rcases h'.exists_isLast with ⟨-, g', hg', rfl⟩ | ⟨b, hb, -⟩
    · exact refl_move_eq hι hg hg'
    · exact absurd hb (notMem_empty _)
  · rcases h'.exists_isLast with ⟨rfl, -⟩ | ⟨b', hb', hx'⟩
    · exact absurd hb (notMem_empty _)
    · obtain rfl := hs hb hb'
      refine hx.eq hB hP hc hb hx' fun K ρ' y y' hK hy hy' => ?_
      have h1 : K.after c = ∅ := by
        refine image_eq_empty.2 (sdiff_eq_empty.2 fun S hS => ?_)
        rw [mem_singleton_iff, hK]
        exact hs hS hb
      rw [h1] at hy hy'
      rcases hy.exists_isLast with ⟨-, g, hg, rfl⟩ | ⟨b, hb, -⟩
      · rcases hy'.exists_isLast with ⟨-, g', hg', rfl⟩ | ⟨b, hb, -⟩
        · exact refl_move_eq hι hg hg'
        · exact absurd hb (notMem_empty _)
      · exact absurd hb (notMem_empty _)

/-- A morphism before a birth. -/
theorem pre_handle {F₁ : BasedSurface} {Q : T.Pair F₁} (a : T.obj Q ⟶ T.obj P) (K : Cut F)
    (e : K.Dual) (x : T.Arrow P K.base) : (x.pre a).handle K e = (x.handle K e).pre a :=
  congrArg (fun c => (⟨T.sum K x.pair, c⟩ : T.Arrow Q F)) (Category.assoc _ _ _)

/-- **Two births change places** up to the automorphism `ε`. -/
theorem IsLast.exists_exchange (hT : T.CommutesUpTo ε) (hB : T.BirthsAgree)
    (hP : T.upper P = (κ.comp ι).ker) {a : Set F} (hab : a ≠ b) (hc : F.IsCircleSystem {a, b})
    (h : IsLast ι κ P ρ {a, b} b x) :
    ∃ x' : T.Arrow P F, IsLast ι κ P ρ {a, b} a x' ∧ x = x'.pre (ε P).hom := by
  obtain ⟨K₁, e₁, ρ₁, x₁, rfl, hρ₁, he₁, hx₁, rfl⟩ := h
  obtain ⟨K, rfl⟩ := hc.exists_cut (mem_insert a _)
  have hK : K.curve.range ∈ ({K.curve.range, K₁.curve.range} : Set (Set F)) := .inl rfl
  have hK₁ : K₁.curve.range ∈ ({K.curve.range, K₁.curve.range} : Set (Set F)) := .inr rfl
  have hd : Disjoint K₁.curve.range K.curve.range := hc.disjoint hK₁ hK hab.symm
  have hx := IsAlong.handle K₁ e₁ hK₁ hρ₁ he₁ hx₁
  obtain ⟨ρ', hρ⟩ := K.exists_lifts (hx.bounds hc hK)
  obtain ⟨L', L, h, hs⟩ := Cut.exists_isSquare hd (hc.isConnected_pair hK₁ hK)
  obtain ⟨e, e', d, d', hed, hed', hee', he, he'⟩ := hs.exists_duals (θ := κ.comp ρ)
    (hρ₁.comp κ).bounds (hρ.comp κ).bounds fun z => by
      obtain ⟨p, hp, hpz⟩ := hx.exists_loop hc z
      exact ⟨p, fun t h => hp t (h.elim (fun h => ⟨_, hK₁, h⟩) fun h => ⟨_, hK, h⟩), hpz⟩
  have h1 : K₁.after {K.curve.range, K₁.curve.range} = {L'.curve.range} :=
    (K₁.after_pair hab).trans (congrArg singleton hs.image_curve')
  have hL' : L'.curve.range ∈ K₁.after {K.curve.range, K₁.curve.range} := h1 ▸ rfl
  have hL : L.curve.range ∈ K.after {K.curve.range, K₁.curve.range} :=
    ⟨_, ⟨hK₁, hab.symm⟩, hs.image_curve⟩
  obtain ⟨ρ₂, hρ₂⟩ := L'.exists_lifts ((hρ₁.bounds_iff hd.symm hs.image_curve').2 hρ.bounds)
  obtain ⟨d₁, y, hd₁, hy, rfl⟩ : ∃ (e : L'.Dual) (y : T.Arrow P L'.base),
      Body.Bounds (κ.comp ρ₁).ker e.curve ∧
        IsAlong ι κ P ρ₂ (L'.after (K₁.after {K.curve.range, K₁.curve.range})) y ∧
          x₁ = y.handle L' e := by
    rcases hx₁.exists_isLast with ⟨h2, -⟩ | ⟨b, hb, hx⟩
    · exact absurd (h2 ▸ hL') (notMem_empty _)
    · exact hx.exists_handle (hc.after hK₁) hb (mem_singleton_iff.1 (h1 ▸ hb)).symm hρ₂
  have hd' : Body.Bounds (κ.comp ρ₁).ker d'.curve :=
    ((hρ₁.comp κ).bounds_iff hed'.disjoint hed'.image_curve).2 he'
  have h2 : (ρ₂.comp h.symm.loops).comp h.loops = ρ₂ := by
    rw [MonoidHom.comp_assoc, h.loops_symm_comp, MonoidHom.comp_id]
  refine ⟨((y.move h).handle L d).handle K e', ⟨K, e', ρ', _, rfl, hρ, he', ?_, rfl⟩, ?_⟩
  · refine .handle L d hL (hs.lifts hρ₁ hρ (by rwa [h2]))
      (((hρ.comp κ).bounds_iff hed.disjoint hed.image_curve).2 he) ?_
    rw [← hs.image_after hc hK₁ hK hab.symm]
    exact hy.map ((hc.after hK₁).after hL') h h2
  · have h3 : (⟨y.pair, y.hom ≫ (ε y.pair).hom⟩ : T.Arrow P L'.base) = y.pre (ε P).hom := by
      rw [h1, L'.after_self] at hy
      rcases hy.exists_isLast with ⟨-, g, -, rfl⟩ | ⟨b, hb, -⟩
      · have h5 := congrArg Iso.hom (hT.map g (P := P) rfl)
        simp only [Iso.trans_hom] at h5
        simp only [refl, move, pre, Category.id_comp]
        rw [h5]
      · exact absurd hb (notMem_empty _)
    rw [hx₁.handle_eq hB hP hρ₁ he₁ he, hy.handle_eq hB hP hρ₂ hd₁ hd',
      handle_handle_upTo hT hs hed hed' hee', h3, pre_move, pre_handle, pre_handle]

/-- **A circle slides over the last one** to another circle. -/
theorem IsLast.slide {a a' : Set F} (ha : a ≠ b) (ha' : a' ≠ b) (hc : F.IsCircleSystem {a, b})
    (hm : ∀ K : Cut F, K.curve.range = b → ∃ k : Diffeo K.base K.base, k.IsTrivial ∧
      k '' (K.cap.toFun '' a) = K.cap.toFun '' a') (h : IsLast ι κ P ρ {a, b} b x) :
    IsLast ι κ P ρ {a', b} b x := by
  obtain ⟨K, e, ρ', y, rfl, hρ, he, hy, rfl⟩ := h
  obtain ⟨k, hk, hka⟩ := hm K rfl
  have h1 : (k '' ·) '' K.after {a, K.curve.range} = K.after {a', K.curve.range} :=
    (congrArg ((k '' ·) '' ·) (K.after_pair ha)).trans
      (image_singleton.trans ((congrArg singleton hka).trans (K.after_pair ha').symm))
  have h2 := hy.map (hc.after (.inr rfl)) k (ρ₂ := ρ')
    (by rw [Diffeo.loops_of_isTrivial hk, MonoidHom.comp_id])
  rw [move_of_isTrivial hk, h1] at h2
  exact ⟨K, e, ρ', y, rfl, hρ, he, h2, rfl⟩

/-- **Births along two circles** lead from every pair to a surface with two handles more. -/
theorem exists_isLast (P : T.Pair F₀) (κ : FundamentalGroup F₀ F₀.point →* H) {a : Set F}
    (hab : a ≠ b) (hc : F.IsCircleSystem {a, b}) {g : ℕ} (h₀ : IsSurfaceOfType g 0 F₀)
    (h : IsSurfaceOfType (g + 2) 0 F) :
    ∃ (ρ : FundamentalGroup F F.point →* FundamentalGroup F₀ F₀.point) (x : T.Arrow P F),
      IsLast (.id _) κ P ρ {a, b} b x := by
  have hκ : ∀ {F : BasedSurface} (ρ : FundamentalGroup F F.point →* FundamentalGroup F₀ F₀.point),
      ρ.ker ≤ (κ.comp ρ).ker := fun ρ x hx => by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, hx, map_one]
  obtain ⟨K, rfl⟩ := hc.exists_cut (S := b) (.inr rfl)
  have h1 := K.after_pair hab
  obtain ⟨L, hL⟩ := (hc.after (K := K) (.inr rfl)).exists_cut (h1 ▸ mem_singleton _)
  have h4 : L.after (K.after {a, K.curve.range}) = ∅ :=
    (congrArg L.after (h1.trans (congrArg singleton hL.symm))).trans L.after_self
  obtain ⟨-, h2⟩ := K.cap.isSurfaceOfType_surface h K.isConnected
  obtain ⟨-, h3⟩ := L.cap.isSurfaceOfType_surface h2 L.isConnected
  obtain ⟨j⟩ := nonempty_diffeo (F' := L.base) h₀ h3
  obtain ⟨d⟩ := L.nonempty_dual
  obtain ⟨ρ', hρ', hd⟩ := d.exists_lifts j.symm.loops
  obtain ⟨e⟩ := K.nonempty_dual
  obtain ⟨ρ, hρ, he⟩ := e.exists_lifts ρ'
  refine ⟨ρ, _, K, e, ρ', ((refl P).move j).handle L d, rfl, hρ, he.mono (hκ ρ), ?_, rfl⟩
  refine .handle L d (by rw [h1, hL]; rfl) hρ' (hd.mono (hκ ρ')) ?_
  rw [h4]
  exact .move j j.loops_symm_comp

end Arrow

/-- **No exchange.** If disjoint bends commute up to a natural automorphism and births see only the
class of the dual circle, the automorphism is the identity. -/
theorem CommutesUpTo.eq_refl (hT : T.CommutesUpTo ε) (hB : T.BirthsAgree) {F : BasedSurface}
    (P : T.Pair F) : ε P = Iso.refl (T.obj P) := by
  obtain ⟨F', m, hg, hm, hs⟩ := exists_threeCircles F
  obtain ⟨g, h₀⟩ := F.exists_isSurfaceOfType
  have := normal_upper P
  let κ := QuotientGroup.mk' (T.upper P)
  have hP : T.upper P = (κ.comp (.id _)).ker := by
    rw [MonoidHom.comp_id, QuotientGroup.ker_mk']
  have hne : ∀ {i j : Fin 3}, i ≠ j → (m i).range ≠ (m j).range := fun hij h =>
    disjoint_left.1 (hm hij).1 ⟨0, rfl⟩ (h ▸ ⟨0, rfl⟩)
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  obtain ⟨ρ, x, hx⟩ := Arrow.exists_isLast P κ (hne h12) (hm h12).2 h₀ (hg g h₀)
  let W (i j : Fin 3) (x : T.Arrow P F') : Prop :=
    Arrow.IsLast (.id _) κ P ρ {(m i).range, (m j).range} (m j).range x
  have exchange : ∀ {i j : Fin 3} {x : T.Arrow P F'}, i ≠ j → W i j x →
      ∃ x', W j i x' ∧ x = x'.pre (ε P).hom := fun hij h => by
    obtain ⟨x', h', hx⟩ := h.exists_exchange hT hB hP (hne hij) (hm hij).2
    exact ⟨x', by rwa [pair_comm] at h', hx⟩
  have slide : ∀ {i k : Fin 3} {x : T.Arrow P F'} (j : Fin 3), i ≠ j → i ≠ k → j ≠ k → W i k x →
      W j k x := fun j hij hik hjk =>
    Arrow.IsLast.slide (hne hik) (hne hjk) (hm hik).2 (hs _ j _ hij hik hjk)
  have unique : ∀ {x' : T.Arrow P F'}, W 1 2 x' → x' = x := fun h =>
    h.eq hB hP (hm h12).2 (.inr rfl) hx fun K ρ' y y' hK hy hy' => by
      have hc := (hm h12).2
      rw [← hK] at hy hy' hc
      refine hy.eq_of_subsingleton hB injective_id hP (hc.after (.inr rfl)) ?_ hy'
      rw [K.after_pair (hK ▸ hne h12)]
      exact subsingleton_singleton
  obtain ⟨x₁, h₁, -⟩ := exchange h12 hx
  obtain ⟨x', h', hx'⟩ := exchange h12.symm h₁
  obtain ⟨x₂, h₂, hx₂⟩ := exchange (by decide) (slide 0 (by decide) (by decide) (by decide) h₁)
  obtain ⟨x₃, h₃, hx₃⟩ := exchange (by decide) (slide 2 (by decide) (by decide) (by decide) h₂)
  have h₄ := slide 1 (by decide) (by decide) (by decide) h₃
  rw [unique h₄, ← unique h', ← hx'] at hx₃
  have hmono : Mono x₂.hom := h₂.mono
  rw [← hx₃] at hx₂
  obtain ⟨Q, b⟩ := x₂
  have h5 : b = (ε P).hom ≫ b := by injection hx₂
  refine Iso.ext ((cancel_mono b).1 ?_)
  exact h5.symm.trans (Category.id_comp b).symm

end BendTheory

end FurtherProofs.FloerNaturality

end
