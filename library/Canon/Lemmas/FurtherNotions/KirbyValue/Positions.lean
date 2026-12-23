/-
Invariants of framed links in the front boundaries of relative 2-handlebodies.
-/
import Canon.Lemmas.FurtherNotions.KirbyFullness.Feet
import Canon.Lemmas.FurtherNotions.KirbyIsotopy.GermFamily

/-!
# Invariants of framed links under isotopies of the attaching maps

An isotopy of the attaching maps of a relative 2-handlebody moves the feet of the 1-handles, or the
framed link, in any order.  Suppose that a value is given to every family of band germs which is
straight in the front boundary of 1-handles with upright feet, that it does not change under
isotopies of the band germs, nor when the 1-handles and the germs are carried along by an isotopy of
the front face.  Then it is an invariant of isotopy, although the 1-handles need not be upright
meanwhile.

## Main definitions

* `FurtherNotions.RelativeHandlebody.Position`: the attaching maps of 1-handles and band germs in the
  front boundary.
* `FurtherNotions.RelativeHandlebody.Position.Move`: the two kinds of isotopies.

## Main results

* `FurtherNotions.RelativeHandlebody.Position.IsInvariant.eq_of_eqvGen`: the invariance.
-/

open Set Function Metric Topology Skein Skein.Fibred
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {s t n : ℕ}

/-- An isotopy of the front face is run backwards. -/
theorem Handlebody.IsFaceIsotopy.exists_symm {h h' : ℝ} {F : ℝ → Space → Space}
    (hF : IsFaceIsotopy s t h h' F) :
    ∃ G, IsFaceIsotopy s t h' h G ∧ LeftInverse (G 1) (F 1) ∧ RightInverse (G 1) (F 1) := by
  obtain ⟨F', hF', hl, hr⟩ := hF.exists_inverse 1
  obtain ⟨c, hc, hcF⟩ := hF.ceiling
  have h0 : c 0 = 0 := by
    have e := congrArg (fun p : Space => p 2)
      (hcF 0 (EuclideanSpace.single 2 h) (Or.inl (by simp)))
    rw [hF.zero] at e
    simpa using e
  have e1 : F 0 ∘ F' = F' := by rw [hF.zero, id_comp]
  refine ⟨fun u => F (1 - u) ∘ F', ⟨?_, ?_, fun u => ?_, fun u p hp => ?_,
    fun u => c (1 - u) - c 1, ?_, fun u p hp => ?_⟩, ?_, ?_⟩
  · exact hF.contDiff.comp ((contDiff_const.sub contDiff_fst).prodMk (hF'.comp contDiff_snd))
  · funext p
    simpa using hr p
  · obtain ⟨K, hK, hl', hr'⟩ := hF.exists_inverse (1 - u)
    exact ⟨F 1 ∘ K, (hF.contDiff_apply 1).comp hK, hl'.comp hr, hr'.comp hl⟩
  · have e : F' p = p := by
      have := hl p
      rwa [hF.floor 1 p hp] at this
    rw [comp_apply, e, hF.floor _ p hp]
  · beta_reduce
    rw [sub_self, h0, hc]
    ring
  · have hq : raise (-c 1) p ∈ {p : Space | h ≤ p 2} ∪ balls (standardFeet t h) := by
      rcases hp with hp | ⟨_, ⟨i, hi, rfl⟩, b, v, hv, rfl⟩
      · refine Or.inl (show h ≤ raise (-c 1) p 2 from ?_)
        rw [raise_apply_two, hc]
        linarith [show h' ≤ p 2 from hp]
      · refine Or.inr ⟨_, ⟨i, hi, rfl⟩, b, v, hv, ?_⟩
        rw [congrFun (congrFun (raise_standardFoot (-c 1) i h') b) v, hc]
        congr 2
        ring
    have e : F' p = raise (-c 1) p := by
      have := hl (raise (-c 1) p)
      rwa [hcF 1 _ hq, raise_raise, neg_add_cancel, raise_zero] at this
    rw [comp_apply, e, hcF _ _ hq, raise_raise]
    congr 1
    ring
  · beta_reduce
    rw [sub_self, e1]
    exact hl
  · beta_reduce
    rw [sub_self, e1]
    exact hr

/-- The isotopy `F` of the front face carries the 1-handles of `V` and the family `g` of bands in
their front boundary to those of `V'` and to the family `g'`. -/
structure IsCarriedBy (F : ℝ → Space → Space) (V V' : OneHandlebody s t)
    (g : Fin n → ℝ × ℝ → V.region.Front) (g' : Fin n → ℝ × ℝ → V'.region.Front) : Prop where
  isFaceIsotopy : Handlebody.IsFaceIsotopy s t V.height V'.height F
  isCarriedTo : V.IsCarriedTo V' (F 1)
  eq_image : ∀ i q, V'.region.trace {g' i q} = F 1 '' V.region.trace {g i q}

namespace IsCarriedBy

variable {F G : ℝ → Space → Space} {V V' V'' : OneHandlebody s t}
  {g g₁ : Fin n → ℝ × ℝ → V.region.Front} {g' g₁' : Fin n → ℝ × ℝ → V'.region.Front}
  {g'' : Fin n → ℝ × ℝ → V''.region.Front}

/-- The carried family is the image under the map of the front boundaries. -/
theorem eq_map (h : IsCarriedBy F V V' g g') (i : Fin n) (q : ℝ × ℝ) :
    g' i q = (h.isCarriedTo.isEmbedding h.isFaceIsotopy).map (g i q) := by
  have e := (h.eq_image i q).trans
    ((h.isCarriedTo.isEmbedding h.isFaceIsotopy).trace_image {g i q}).symm
  rw [image_singleton] at e
  exact singleton_injective (V'.region.trace_injective e)

/-- An isotopy of the front face carries every family of bands along. -/
theorem of_isFaceIsotopy (hF : Handlebody.IsFaceIsotopy s t V.height V'.height F)
    (h : V.IsCarriedTo V' (F 1)) (g : Fin n → ℝ × ℝ → V.region.Front) :
    IsCarriedBy F V V' g fun i q => (h.isEmbedding hF).map (g i q) :=
  ⟨hF, h, fun i q => by rw [← (h.isEmbedding hF).trace_image, image_singleton]⟩

/-- What is carried by two isotopies of the front face, one after the other, is carried by one. -/
theorem exists_trans (h : IsCarriedBy F V V' g g') (h' : IsCarriedBy G V' V'' g' g'') :
    ∃ H, IsCarriedBy H V V'' g g'' := by
  obtain ⟨H, hH, e⟩ := h.isFaceIsotopy.exists_trans h'.isFaceIsotopy
  refine ⟨H, hH, ⟨fun φ hφ => ?_, fun φ hφ => ?_⟩, fun i q => ?_⟩
  · obtain ⟨ψ, hψ, h1⟩ := h.isCarriedTo.1 φ hφ
    obtain ⟨χ, hχ, h2⟩ := h'.isCarriedTo.1 ψ hψ
    refine ⟨χ, hχ, fun b v hv => ?_⟩
    rw [h2 b hv, comp_apply, h1 b hv, e]
    rfl
  · obtain ⟨ψ, hψ, h1⟩ := h'.isCarriedTo.2 φ hφ
    obtain ⟨χ, hχ, h2⟩ := h.isCarriedTo.2 ψ hψ
    refine ⟨χ, hχ, fun b v hv => ?_⟩
    rw [h1 b hv, comp_apply, h2 b hv, e]
    rfl
  · rw [h'.eq_image, h.eq_image, e, image_comp]

/-- What is carried by an isotopy of the front face is carried back by one. -/
theorem exists_symm (h : IsCarriedBy F V V' g g') : ∃ G, IsCarriedBy G V' V g' g := by
  obtain ⟨G, hG, hl, -⟩ := h.isFaceIsotopy.exists_symm
  refine ⟨G, hG, ⟨fun φ hφ => ?_, fun φ hφ => ?_⟩, fun i q => ?_⟩
  · obtain ⟨ψ, hψ, h1⟩ := h.isCarriedTo.2 φ hφ
    refine ⟨ψ, hψ, fun b v hv => ?_⟩
    rw [comp_apply, h1 b hv]
    exact (hl _).symm
  · obtain ⟨ψ, hψ, h1⟩ := h.isCarriedTo.1 φ hφ
    refine ⟨ψ, hψ, fun b v hv => ?_⟩
    rw [comp_apply, h1 b hv]
    exact (hl _).symm
  · rw [h.eq_image, ← image_comp, hl.comp_eq_id, image_id]

/-- The constant isotopy carries every family of bands to itself. -/
theorem refl (g : Fin n → ℝ × ℝ → V.region.Front) : IsCarriedBy (fun _ => id) V V g g where
  isFaceIsotopy := ⟨contDiff_snd, rfl, fun _ => ⟨id, contDiff_id, fun _ => rfl, fun _ => rfl⟩,
    fun _ _ _ => rfl, fun _ => 0, by simp, fun _ p _ => by rw [raise_zero]⟩
  isCarriedTo := ⟨fun φ hφ => ⟨φ, hφ, fun _ _ _ => rfl⟩, fun φ hφ => ⟨φ, hφ, fun _ _ _ => rfl⟩⟩
  eq_image i q := (image_id _).symm

end IsCarriedBy

open KirbyIsotopy

variable (s t n) in
/-- The attaching maps of 1-handles, and a family of band germs in their front boundary. -/
structure Position where
  /-- The 1-handles. -/
  base : OneHandlebody s t
  /-- The band germs. -/
  germ : Fin n → ℝ × ℝ → base.region.Front
  isBandGerm : IsBandGerm (𝓡 3) germ

namespace Position

/-- **Isotopies of the attaching maps**: either the front face is moved, and the 1-handles and the
band germs are carried along, or the band germs alone are moved. -/
inductive Move : Position s t n → Position s t n → Prop
  | face {x y : Position s t n} {F : ℝ → Space → Space}
      (h : IsCarriedBy F x.base y.base x.germ y.germ) : Move x y
  | germ {V : OneHandlebody s t} {g g' : Fin n → ℝ × ℝ → V.region.Front}
      (hg : IsBandGerm (𝓡 3) g) (hg' : IsBandGerm (𝓡 3) g') (h : GermIsotopic (𝓡 3) g g') :
      Move ⟨V, g, hg⟩ ⟨V, g', hg'⟩

/-- An isotopy of the attaching maps can be run backwards. -/
theorem Move.symm {x y : Position s t n} (h : Move x y) : Move y x := by
  obtain ⟨h⟩ | ⟨h0, h1, h⟩ := h
  · exact .face h.exists_symm.choose_spec
  · exact .germ h1 h0 h.symm

variable {Y : Type*} {U : OneHandlebody s t → Prop} {S : Position s t n → ℝ → Prop}
  {v : Position s t n → ℝ → Y}

variable (U S v) in
/-- The value `v x c` of a position `x` which is straight at `c` (`S x c`) with upright handles
(`U`) does not change under isotopies of the two kinds between such positions. -/
structure IsInvariant : Prop where
  eq_of_germ : ∀ (V : OneHandlebody s t) (g g' : Fin n → ℝ × ℝ → V.region.Front)
    (hg : IsBandGerm (𝓡 3) g) (hg' : IsBandGerm (𝓡 3) g') (c c' : ℝ), U V →
    GermIsotopic (𝓡 3) g g' → S ⟨V, g, hg⟩ c → S ⟨V, g', hg'⟩ c' →
    v ⟨V, g, hg⟩ c = v ⟨V, g', hg'⟩ c'
  of_face : ∀ (x y : Position s t n) (F : ℝ → Space → Space) (c : ℝ), U x.base → U y.base →
    IsCarriedBy F x.base y.base x.germ y.germ → S x c → S y c ∧ v x c = v y c

variable (U S v) in
/-- The value `a` is computed at every straight position with upright handles to which `x` is
carried by an isotopy of the front face, followed by an isotopy of the band germs. -/
def HasValue (x : Position s t n) (a : Y) : Prop :=
  ∀ (V : OneHandlebody s t) (g g' : Fin n → ℝ × ℝ → V.region.Front) (hg' : IsBandGerm (𝓡 3) g')
    (F : ℝ → Space → Space) (c : ℝ), U V → IsCarriedBy F x.base V x.germ g →
    GermIsotopic (𝓡 3) g g' → S ⟨V, g', hg'⟩ c → v ⟨V, g', hg'⟩ c = a

/-- An isotopy of the attaching maps does not change the values. -/
theorem HasValue.of_move {x y : Position s t n} {a : Y} (hx : x.HasValue U S v a) (hxy : Move x y) :
    y.HasValue U S v a := by
  obtain ⟨h⟩ | @⟨W, p, p', h0, h1, h⟩ := hxy
  · intro V g g' hg' F' c hV hF' hgg' hc
    obtain ⟨H, hH⟩ := h.exists_trans hF'
    exact hx V g g' hg' H c hV hH hgg' hc
  · intro V k k' hk' F c hV hF hkk' hc
    have e := hF.isCarriedTo.isEmbedding hF.isFaceIsotopy
    obtain rfl : k = fun i q => e.map (p' i q) := funext fun i => funext fun q => hF.eq_map i q
    exact hx V _ k' hk' F c hV (.of_isFaceIsotopy hF.isFaceIsotopy hF.isCarriedTo p)
      ((h.image e.contMDiff_map e.injective_map e.injective_mfderiv_map).trans hkk') hc

namespace IsInvariant

variable (h : IsInvariant U S v) {x y : Position s t n} {c c' : ℝ}
include h

/-- The value of a straight position with upright handles. -/
theorem hasValue (hx : U x.base) (hc : S x c) : x.HasValue U S v (v x c) := by
  intro V g g' hg' F c' hV hF hgg' hc'
  obtain ⟨h1, h2⟩ := h.of_face x ⟨V, g, hgg'.isBandGerm_left⟩ F c hx hV hF hc
  exact (h2.trans (h.eq_of_germ V g g' _ hg' c c' hV hgg' h1 hc')).symm

/-- **Invariance**: straight positions with upright handles that are joined by isotopies of the
attaching maps have the same value. -/
theorem eq_of_eqvGen (hx : U x.base) (hy : U y.base) (hc : S x c) (hc' : S y c')
    (hxy : Relation.EqvGen Move x y) : v x c = v y c' := by
  have key : ∀ {x y : Position s t n}, Relation.EqvGen Move x y → ∀ a, x.HasValue U S v a ↔
      y.HasValue U S v a := by
    intro x y hxy a
    induction hxy with
    | rel x y hxy => exact ⟨fun hx => hx.of_move hxy, fun hy => hy.of_move hxy.symm⟩
    | refl x => exact Iff.rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans ih'
  exact ((key hxy _).1 (h.hasValue hx hc) y.base y.germ y.germ y.isBandGerm _ c' hy (.refl _)
    (.refl y.isBandGerm) hc').symm

end IsInvariant

end Position

end FurtherNotions.RelativeHandlebody

end
