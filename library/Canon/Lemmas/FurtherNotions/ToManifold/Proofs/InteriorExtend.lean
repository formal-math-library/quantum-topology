/-
Homeomorphisms of the interiors of compact 3-manifolds, extended to the boundary.
-/
import Canon.Lemmas.FurtherTheory.OrientedRegluing.Thickening
import Canon.Lemmas.FurtherNotions.ToManifold.Proofs.InteriorUnique
import Canon.Lemmas.Topology.CompactQuotient

/-!
# Homeomorphisms of interiors

A homeomorphism of the interiors of two compact 3-manifolds need not extend to the boundaries.  But
off any neighbourhood of the boundary it agrees with a homeomorphism of the manifolds: the image of
a thin collar, with the boundary of the second manifold, is again a collar.

## Main results

* `FurtherNotions.ToManifold.exists_homeomorph_end_eq`
* `FurtherNotions.ToManifold.exists_homeomorph_eqOn`
-/

noncomputable section

open Set Function Topology TopManifold
open scoped unitInterval

namespace FurtherNotions.ToManifold

universe u v

variable {M : Type u} [TopologicalSpace M] [CompactSpace M]

section Pieces

variable {X N N' : Type*} [TopologicalSpace X] [TopologicalSpace N] [TopologicalSpace N']
  {U V : Set X}

/-- In an open piece the boundary is that of the space in which the piece is placed. -/
theorem mem_boundary_iff_of_piece (hU : IsOpen U) {f : U → N} (hf : IsOpenEmbedding f) (x : U) :
    (x : X) ∈ boundary 3 X ↔ f x ∈ boundary 3 N :=
  (mem_boundary_iff_of_isOpenEmbedding hU.isOpenEmbedding_subtypeVal x).trans
    (mem_boundary_iff_of_isOpenEmbedding hf x).symm

/-- A space covered by two open pieces of manifolds is a manifold. -/
theorem isTopologicalManifold_of_pieces [T2Space X] [SecondCountableTopology X]
    (hN : IsTopologicalManifold 3 N) (hN' : IsTopologicalManifold 3 N') (hU : IsOpen U)
    (hV : IsOpen V) (hUV : ∀ x, x ∈ U ∨ x ∈ V) {f : U → N} {g : V → N'} (hf : IsOpenEmbedding f)
    (hg : IsOpenEmbedding g) : IsTopologicalManifold 3 X := by
  have key : ∀ {W : Set X}, IsOpen W → IsTopologicalManifold 3 W → ∀ x ∈ W,
      ∃ Φ : OpenPartialHomeomorph X (EuclideanHalfSpace 3), x ∈ Φ.source := by
    intro W hW hWM x hx
    obtain ⟨ψ, hψ⟩ := hWM.exists_halfSpace_chart ⟨x, hx⟩
    have : Nonempty W := ⟨⟨x, hx⟩⟩
    have hi : (hW.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val).symm x =
        (⟨x, hx⟩ : W) :=
      hW.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_left_inv (x := (⟨x, hx⟩ : W))
    exact ⟨(hW.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val).symm.trans ψ, by
      simp [hi, hx, hψ]⟩
  exact isTopologicalManifold_of_forall_exists_chart fun x => (hUV x).elim
    (key hU (hN.of_isOpenEmbedding hf) x) (key hV (hN'.of_isOpenEmbedding hg) x)

end Pieces

section Collar

variable {B : Type u} [TopologicalSpace B] [CompactSpace B] {k : C(B × I, M)}
  (hM : IsTopologicalManifold 3 M) (hk : Injective k)
  (hkb : ∀ p, k p ∈ boundary 3 M ↔ p.2 = 0) (hko : IsOpen (k '' {p | p.2 < 1}))

include hM hk in
omit [CompactSpace M] in
/-- A closed collar is a closed embedding. -/
theorem isClosedEmbedding_collar : IsClosedEmbedding k :=
  have := hM.t2Space
  k.continuous.isClosedEmbedding hk

include hM hk hko in
omit [CompactSpace M] in
/-- The collar without its top, in the manifold. -/
theorem isOpenEmbedding_low : IsOpenEmbedding fun p : {p : B × I | p.2 < 1} => k p :=
  ⟨(isClosedEmbedding_collar hM hk).isEmbedding.comp .subtypeVal, by
    rwa [← image_eq_range]⟩

include hM hk hko in
omit [CompactSpace M] in
/-- The collar without its bottom, turned upside down in the manifold. -/
theorem isOpenEmbedding_high :
    IsOpenEmbedding fun p : {p : B × I | 0 < p.2} => k (p.1.1, σ p.1.2) := by
  let F : B × I ≃ₜ B × I := (Homeomorph.refl B).prodCongr unitInterval.symmHomeomorph
  refine ⟨((isClosedEmbedding_collar hM hk).isEmbedding.comp F.isEmbedding).comp .subtypeVal, ?_⟩
  convert hko using 1
  ext y
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨(p.1.1, σ p.1.2), show (1 : ℝ) - p.1.2 < 1 from sub_lt_self _ p.2, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨(p.1, σ p.2), show (0 : ℝ) < 1 - p.2 from sub_pos.2 hp⟩, by simp⟩

include hM hk hkb hko in
omit [CompactSpace M] in
/-- The collar is a manifold whose boundary is its bottom and top. -/
theorem isTopologicalManifold_collar :
    IsTopologicalManifold 3 (B × I) ∧
      ∀ p : B × I, p ∈ boundary 3 (B × I) ↔ p.2 = 0 ∨ p.2 = 1 := by
  have := hM.t2Space
  have := hM.secondCountableTopology
  have hek := (isClosedEmbedding_collar hM hk).isEmbedding
  have := hek.t2Space
  have := hek.secondCountableTopology
  have hl : IsOpen {p : B × I | p.2 < 1} := isOpen_lt continuous_snd continuous_const
  have hh : IsOpen {p : B × I | 0 < p.2} := isOpen_lt continuous_const continuous_snd
  refine ⟨isTopologicalManifold_of_pieces hM hM hl hh (fun p => ?_)
    (isOpenEmbedding_low hM hk hko) (isOpenEmbedding_high hM hk hko), fun p => ?_⟩
  · exact (lt_or_ge p.2 1).imp id fun h => zero_lt_one.trans_le h
  · rcases (unitInterval.le_one' (t := p.2)).lt_or_eq with h | h
    · rw [mem_boundary_iff_of_piece hl (isOpenEmbedding_low hM hk hko) ⟨p, h⟩, hkb,
        or_iff_left h.ne]
    · refine iff_of_true ((mem_boundary_iff_of_piece hh (isOpenEmbedding_high hM hk hko)
        ⟨p, zero_lt_one.trans_eq h.symm⟩).2 ((hkb _).2 ?_)) (.inr h)
      simp [h]

variable {M' : Type v} [TopologicalSpace M'] [CompactSpace M']
  (hM' : IsTopologicalManifold 3 M') {c : {p : B × I | 0 < p.2} → M'}
  (hc : IsEmbedding c) (hcb : ∀ p, c p ∉ boundary 3 M')
  (hcl : IsClosed (boundary 3 M' ∪ range c))
  (hco : IsOpen (boundary 3 M' ∪ c '' {p | p.1.2 < 1}))

include hM hk hkb hko hM' hc hcb hcl hco in
omit [CompactSpace M] in
/-- If the collar without its bottom is the end of the interior of a compact manifold, the end with
the boundary of that manifold is homeomorphic to the collar. -/
theorem exists_homeomorph_end :
    ∃ f : B × I ≃ₜ ↥(boundary 3 M' ∪ range c), ∀ p, p.2 = 0 ∨ p.2 = 1 ↔
      (f p : M') ∈ boundary 3 M' ∨ (f p : M') ∈ c '' {p | p.1.2 = 1} := by
  have := hM'.t2Space
  have := hM'.secondCountableTopology
  have hcR : CompactSpace ↥(boundary 3 M' ∪ range c) :=
    isCompact_iff_compactSpace.1 hcl.isCompact
  obtain ⟨hB, hBb⟩ := isTopologicalManifold_collar hM hk hkb hko
  set R := boundary 3 M' ∪ range c with hR
  -- the end without its top, in the second manifold
  have hOR : boundary 3 M' ∪ c '' {p | p.1.2 < 1} ⊆ R :=
    union_subset_union_right _ (image_subset_range _ _)
  let U : Set R := Subtype.val ⁻¹' (boundary 3 M' ∪ c '' {p | p.1.2 < 1})
  have hU : IsOpen U := hco.preimage continuous_subtype_val
  have hf : IsOpenEmbedding fun y : U => (y : M') := ⟨IsEmbedding.subtypeVal.comp .subtypeVal, by
    convert hco using 1
    ext y
    exact ⟨by rintro ⟨y, rfl⟩; exact y.2, fun hy => ⟨⟨⟨y, hOR hy⟩, hy⟩, rfl⟩⟩⟩
  -- the end without the boundary, in the first manifold
  let V : Set R := Subtype.val ⁻¹' range c
  have hVb : V = Subtype.val ⁻¹' (boundary 3 M')ᶜ := by
    ext ⟨y, hy⟩
    refine ⟨?_, hy.resolve_left⟩
    rintro ⟨p, rfl⟩
    exact hcb p
  have hV : IsOpen V := hVb ▸ hM'.isClosed_boundary.isOpen_compl.preimage continuous_subtype_val
  let j : V ≃ₜ range c :=
    { toFun := fun y => ⟨y.1, y.2⟩
      invFun := fun z => ⟨⟨z, .inr z.2⟩, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hg := (isOpenEmbedding_high hM hk hko).comp
    (j.trans hc.toHomeomorph.symm).isOpenEmbedding
  have hjc : ∀ p (hp : (⟨c p, .inr ⟨p, rfl⟩⟩ : R) ∈ V),
      (j.trans hc.toHomeomorph.symm) ⟨_, hp⟩ = p := fun p _ => hc.toHomeomorph.symm_apply_apply p
  have hRM : IsTopologicalManifold 3 R :=
    isTopologicalManifold_of_pieces hM' hM hU hV (fun y => y.2.imp .inl id) hf hg
  have hRb : ∀ y : R, y ∈ boundary 3 R ↔
      (y : M') ∈ boundary 3 M' ∨ (y : M') ∈ c '' {p | p.1.2 = 1} := by
    intro y
    by_cases hy : y ∈ U
    · refine (mem_boundary_iff_of_piece hU hf ⟨y, hy⟩).trans (or_iff_left ?_).symm
      rintro ⟨p, hp, hpy⟩
      rcases hy with h | ⟨q, hq, hqy⟩
      · exact hcb p (hpy ▸ h)
      · exact (hc.injective (hqy.trans hpy.symm) ▸ hq : p.1.2 < 1).ne hp
    · obtain ⟨y, h | ⟨p, rfl⟩⟩ := y
      · exact absurd (.inl h) hy
      have hp : p.1.2 = 1 := unitInterval.le_one'.antisymm (not_lt.1 fun h => hy (.inr ⟨p, h, rfl⟩))
      refine iff_of_true ((mem_boundary_iff_of_piece hV hg ⟨_, p, rfl⟩).2 ((hkb _).2 ?_))
        (.inr ⟨p, hp, rfl⟩)
      exact (congrArg (fun q : {p : B × I | 0 < p.2} => σ q.1.2) (hjc p ⟨p, rfl⟩)).trans
        ((congrArg σ hp).trans unitInterval.symm_one)
  have hpos : ∀ p : ↥(boundary 3 (B × I))ᶜ, 0 < p.1.2 := fun p =>
    unitInterval.pos_iff_ne_zero.2 fun h => p.2 ((hBb _).2 (.inl h))
  let G : ↥(boundary 3 (B × I))ᶜ → R := fun p => ⟨c ⟨p, hpos p⟩, .inr ⟨_, rfl⟩⟩
  have hG : IsEmbedding G := by
    have h1 : IsEmbedding fun p : ↥(boundary 3 (B × I))ᶜ =>
        (⟨p, hpos p⟩ : {p : B × I | 0 < p.2}) :=
      .of_comp (by fun_prop) continuous_subtype_val .subtypeVal
    exact .of_comp ((hc.continuous.comp h1.continuous).subtype_mk _) continuous_subtype_val
      (hc.comp h1)
  have hGr : range G = (boundary 3 R)ᶜ := by
    ext y
    rw [mem_compl_iff, hRb]
    constructor
    · rintro ⟨p, rfl⟩ (h | ⟨q, hq, hqp⟩)
      · exact hcb _ h
      · exact p.2 ((hBb _).2 (.inr (hc.injective hqp ▸ hq :)))
    · obtain ⟨y, h | ⟨p, rfl⟩⟩ := y
      · exact fun h' => absurd (.inl h) h'
      · exact fun h => ⟨⟨p, fun hp => ((hBb _).1 hp).elim p.2.ne' fun h1 =>
          h (.inr ⟨p, h1, rfl⟩)⟩, rfl⟩
  obtain ⟨f⟩ := nonempty_homeomorph_of_interior hB hRM
    (hG.toHomeomorph.trans (Homeomorph.setCongr hGr))
  exact ⟨f, fun p => by
    rw [← hBb, ← hRb, mem_boundary_iff_of_isOpenEmbedding f.isOpenEmbedding]⟩

omit [CompactSpace B] in
/-- An open and closed part of the collar without its bottom is made of vertical lines. -/
theorem mem_iff_of_isClopen {P : Set {p : B × I | 0 < p.2}} (hP : IsClopen P) (x : B) {r s : I}
    (hr : 0 < r) (hs : 0 < s) :
    (⟨(x, r), hr⟩ : {p : B × I | 0 < p.2}) ∈ P ↔ (⟨(x, s), hs⟩ : {p : B × I | 0 < p.2}) ∈ P := by
  have : PreconnectedSpace (Ioc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioc
  let l : Ioc (0 : ℝ) 1 → {p : B × I | 0 < p.2} := fun t => ⟨(x, ⟨t, t.2.1.le, t.2.2⟩), t.2.1⟩
  have hl : Continuous l := by fun_prop
  have key : ∀ t t', l t ∈ P → l t' ∈ P := fun t t' h =>
    ((isClopen_iff.1 (hP.preimage hl)).resolve_left fun he => (he ▸ h : t ∈ (∅ : Set _))).ge trivial
  exact ⟨key ⟨r, hr, r.2.2⟩ ⟨s, hs, s.2.2⟩, key ⟨s, hs, s.2.2⟩ ⟨r, hr, r.2.2⟩⟩

include hM' hc hcb in
omit [CompactSpace M'] in
/-- If the end with the boundary is homeomorphic to the collar, one end of each vertical line goes
to the top and the other to the boundary. -/
theorem mem_top_iff_notMem {f : B × I ≃ₜ ↥(boundary 3 M' ∪ range c)}
    {t : B → M'} (htc : ∀ x, t x = c ⟨(x, 1), show (0 : I) < 1 from zero_lt_one⟩)
    (ht : IsClosed (range t))
    (hf : ∀ p, p.2 = 0 ∨ p.2 = 1 ↔ (f p : M') ∈ boundary 3 M' ∨ (f p : M') ∈ range t) :
    IsClopen {x | (f (x, 0) : M') ∈ range t} ∧
      ∀ x, (f (x, 0) : M') ∈ range t ↔ (f (x, 1) : M') ∉ range t := by
  have := hM'.t2Space
  have hexcl : ∀ p, (f p : M') ∈ range t → (f p : M') ∉ boundary 3 M' := by
    rintro p ⟨y, hy⟩ h
    rw [htc] at hy
    exact hcb _ (hy ▸ h)
  have hend : ∀ s : I, s = 0 ∨ s = 1 → IsClopen {x | (f (x, s) : M') ∈ range t} := by
    intro s hs
    have hcont : Continuous fun x => (f (x, s) : M') := by fun_prop
    refine ⟨ht.preimage hcont, ?_⟩
    convert hM'.isClosed_boundary.isOpen_compl.preimage hcont using 1
    exact Set.ext fun x => ⟨hexcl _, ((hf (x, s)).1 hs).resolve_left⟩
  let q : {p : B × I | 0 < p.2} → B × I := fun p => f.symm ⟨c p, .inr ⟨p, rfl⟩⟩
  have hq : Continuous q := f.symm.continuous.comp (hc.continuous.subtype_mk _)
  have hfq : ∀ p, (f (q p) : M') = c p := fun p => congrArg Subtype.val (f.apply_symm_apply _)
  have hqf : ∀ {z} p, (f z : M') = c p → q p = z := fun p h =>
    f.injective (Subtype.ext ((hfq p).trans h.symm))
  refine ⟨hend 0 (.inl rfl), fun x => ⟨fun h0 h1 => ?_, fun h1 => by_contra fun h0 => ?_⟩⟩
  · set A : Set B := {x | (f (x, 0) : M') ∈ range t} ∩ {x | (f (x, 1) : M') ∈ range t}
    have hA : IsClopen A := (hend 0 (.inl rfl)).inter (hend 1 (.inr rfl))
    have hP : IsClopen (q ⁻¹' (Prod.fst ⁻¹' A)) := (hA.preimage continuous_fst).preimage hq
    have hK : IsCompact ((fun z => (f z : M')) '' (Prod.fst ⁻¹' A)) :=
      (hA.1.preimage continuous_fst).isCompact.image (by fun_prop)
    have hKc : (fun z => (f z : M')) '' (Prod.fst ⁻¹' A) ⊆ range c := by
      rintro _ ⟨⟨y, r⟩, hy, rfl⟩
      refine (f (y, r)).2.resolve_left fun h => ?_
      rcases (hf (y, r)).2 (.inl h) with rfl | rfl
      exacts [hexcl _ hy.1 h, hexcl _ hy.2 h]
    have hPK : q ⁻¹' (Prod.fst ⁻¹' A) = c ⁻¹' ((fun z => (f z : M')) '' (Prod.fst ⁻¹' A)) := by
      ext p
      refine ⟨fun hp => ⟨q p, hp, hfq p⟩, ?_⟩
      rintro ⟨z, hz, hzp⟩
      exact show (q p).1 ∈ A from hqf p hzp ▸ hz
    have hPc : IsCompact (q ⁻¹' (Prod.fst ⁻¹' A)) :=
      hPK ▸ (hc.isInducing.isCompact_preimage_iff hKc).2 hK
    obtain ⟨y, hy⟩ := h0
    obtain ⟨⟨⟨z, r⟩, hr⟩, hp, hmin⟩ := hPc.exists_isMinOn
      ⟨⟨(y, 1), show (0 : I) < 1 from zero_lt_one⟩,
        show (q _).1 ∈ A from hqf _ (hy.symm.trans (htc y)) ▸ ⟨⟨y, hy⟩, h1⟩⟩
      (f := fun p => (p.1.2 : ℝ)) (by fun_prop)
    have hr' : (0 : ℝ) < r := hr
    have h2 : (0 : I) < ⟨r / 2, by linarith, by linarith [r.2.2]⟩ := half_pos hr'
    exact (half_lt_self hr').not_ge (hmin ((mem_iff_of_isClopen hP z hr h2).1 hp))
  · set A : Set B := {x | (f (x, 0) : M') ∈ range t}ᶜ ∩ {x | (f (x, 1) : M') ∈ range t}ᶜ
    have hA : IsClopen A := (hend 0 (.inl rfl)).compl.inter (hend 1 (.inr rfl)).compl
    have hP : IsClopen (q ⁻¹' (Prod.fst ⁻¹' A)) := (hA.preimage continuous_fst).preimage hq
    let half : I := ⟨1 / 2, by norm_num, by norm_num⟩
    have hhalf : ¬(half = 0 ∨ half = 1) := by
      rintro (h | h) <;> exact absurd (congrArg Subtype.val h) (by norm_num [half])
    obtain ⟨⟨⟨z, r⟩, hr⟩, hz⟩ := (f (x, half)).2.resolve_left fun h => hhalf ((hf _).2 (.inl h))
    have h2 := (mem_iff_of_isClopen hP z hr (show (0 : I) < 1 from zero_lt_one)).1
      (show (q _).1 ∈ A from hqf _ hz.symm ▸ ⟨h0, h1⟩)
    have h3 := hfq ⟨(z, 1), show (0 : I) < 1 from zero_lt_one⟩
    rw [← htc] at h3
    obtain ⟨h4, h5⟩ : (q ⟨(z, 1), show (0 : I) < 1 from zero_lt_one⟩).1 ∈ A := h2
    generalize q ⟨(z, 1), show (0 : I) < 1 from zero_lt_one⟩ = w at h3 h4 h5
    obtain ⟨w, r⟩ := w
    rcases (hf (w, r)).2 (.inr (h3 ▸ ⟨z, rfl⟩)) with rfl | rfl
    exacts [h4 ⟨z, h3.symm⟩, h5 ⟨z, h3.symm⟩]

omit [CompactSpace B] in
/-- Turn the vertical lines of the collar upside down over an open and closed set. -/
theorem exists_homeomorph_flip {D : Set B} (hD : IsClopen D) :
    ∃ F : B × I ≃ₜ B × I, ∀ x r, (x ∈ D → F (x, r) = (x, r)) ∧ (x ∉ D → F (x, r) = (x, σ r)) := by
  classical
  let F : B × I → B × I := fun p => if p.1 ∈ D then p else (p.1, σ p.2)
  have hF : Continuous F := by
    refine Continuous.if (fun p hp => ?_) continuous_id (by fun_prop)
    rw [show {p : B × I | p.1 ∈ D} = Prod.fst ⁻¹' D from rfl,
      (hD.preimage continuous_fst).frontier_eq] at hp
    exact hp.elim
  have hFF : Involutive F := fun p => by
    by_cases h : p.1 ∈ D <;> simp [F, h]
  exact ⟨⟨hFF.toPerm, hF, hF⟩, fun x r => ⟨fun h => if_pos h, fun h => if_neg h⟩⟩

include hM hk hkb hko hM' hc hcb hcl hco in
omit [CompactSpace M] in
/-- The homeomorphism of the collar with the end may be chosen to take the bottom to the top. -/
theorem exists_homeomorph_end_eq :
    ∃ f : B × I ≃ₜ ↥(boundary 3 M' ∪ range c),
      ∀ x, (f (x, 0) : M') = c ⟨(x, 1), show (0 : I) < 1 from zero_lt_one⟩ := by
  have := hM'.t2Space
  obtain ⟨f, hf⟩ := exists_homeomorph_end hM hk hkb hko hM' hc hcb hcl hco
  set t : B → M' := fun x => c ⟨(x, 1), show (0 : I) < 1 from zero_lt_one⟩ with ht
  have htr : c '' {p | p.1.2 = 1} = range t := by
    ext y
    constructor
    · rintro ⟨⟨⟨x, r⟩, hr⟩, rfl : r = 1, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨_, rfl, rfl⟩
  have htc : Continuous t := hc.continuous.comp (by fun_prop)
  have hte : IsClosedEmbedding t := htc.isClosedEmbedding fun x y h =>
    congrArg (fun p : {p : B × I | 0 < p.2} => p.1.1) (hc.injective h)
  have := hte.isEmbedding.t2Space
  rw [htr] at hf
  obtain ⟨hD, hD'⟩ := mem_top_iff_notMem hM' hc hcb (fun _ => rfl) hte.isClosed_range hf
  obtain ⟨F, hF⟩ := exists_homeomorph_flip hD
  have h0 : ∀ x, (f (F (x, 0)) : M') ∈ range t := fun x => by
    by_cases hx : (f (x, 0) : M') ∈ range t
    · rwa [(hF x 0).1 hx]
    · rw [(hF x 0).2 hx, unitInterval.symm_zero]
      exact not_not.1 fun h => hx ((hD' x).2 h)
  have hw : IsEmbedding fun x => (f (F (x, 0)) : M') :=
    (Continuous.isClosedEmbedding (by fun_prop) fun x y h =>
      congrArg Prod.fst (F.injective (f.injective (Subtype.ext h)))).isEmbedding
  have hr : range t = range fun x => (f (F (x, 0)) : M') := by
    refine Subset.antisymm ?_ (range_subset_iff.2 h0)
    rintro _ ⟨y, rfl⟩
    obtain ⟨⟨x, r⟩, hx⟩ := f.surjective ⟨t y, .inr ⟨_, rfl⟩⟩
    replace hx : (f (x, r) : M') = t y := congrArg Subtype.val hx
    refine ⟨x, Eq.trans ?_ hx⟩
    rcases (hf (x, r)).2 (.inr ⟨y, hx.symm⟩) with rfl | rfl
    · exact congrArg (fun z => (f z : M')) ((hF x 0).1 ⟨y, hx.symm⟩)
    · refine congrArg (fun z => (f z : M'))
        (((hF x 0).2 fun h => (hD' x).1 h ⟨y, hx.symm⟩).trans ?_)
      rw [unitInterval.symm_zero]
  let β : B ≃ₜ B := hte.isEmbedding.toHomeomorph.trans
    ((Homeomorph.setCongr hr).trans hw.toHomeomorph.symm)
  refine ⟨((β.prodCongr (.refl I)).trans F).trans f, fun x => ?_⟩
  exact congrArg Subtype.val
    (hw.toHomeomorph.apply_symm_apply (Homeomorph.setCongr hr (hte.isEmbedding.toHomeomorph x)))

end Collar

omit [CompactSpace M] in
/-- The complement of the image of a part of the interior. -/
theorem union_image_eq_compl {M' : Type v} [TopologicalSpace M']
    (e : ↥(boundary 3 M)ᶜ ≃ₜ ↥(boundary 3 M')ᶜ) (S : Set M) :
    boundary 3 M' ∪ (fun y => (e y : M')) '' (Subtype.val ⁻¹' S) =
      ((fun y => (e y : M')) '' (Subtype.val ⁻¹' Sᶜ))ᶜ := by
  ext z
  by_cases hz : z ∈ boundary 3 M'
  · refine iff_of_true (.inl hz) ?_
    rintro ⟨y, -, rfl⟩
    exact (e y).2 hz
  · obtain ⟨y, hy⟩ := e.surjective ⟨z, hz⟩
    obtain rfl : (e y : M') = z := congrArg Subtype.val hy
    have hinj : Injective fun y => (e y : M') := Subtype.val_injective.comp e.injective
    rw [mem_union, or_iff_right hz, mem_compl_iff, hinj.mem_set_image (a := y),
      hinj.mem_set_image (a := y)]
    exact not_not.symm

/-- A homeomorphism of the interiors of two compact manifolds agrees, on a given closed set off the
boundary, with a homeomorphism of the manifolds. -/
theorem exists_homeomorph_eqOn {M' : Type v} [TopologicalSpace M'] [CompactSpace M']
    (hM : IsTopologicalManifold 3 M) (hM' : IsTopologicalManifold 3 M')
    (e : ↥(boundary 3 M)ᶜ ≃ₜ ↥(boundary 3 M')ᶜ) {C : Set M} (hC : IsClosed C)
    (hCb : Disjoint C (boundary 3 M)) :
    ∃ Φ : M ≃ₜ M', ∀ y : ↥(boundary 3 M)ᶜ, (y : M) ∈ C → Φ y = e y := by
  have := hM.t2Space
  have := hM'.t2Space
  have hB : CompactSpace (boundary 3 M) :=
    isCompact_iff_compactSpace.1 hM.isClosed_boundary.isCompact
  obtain ⟨k, hke, hk0, hko, hkC⟩ : ∃ k : C(boundary 3 M × I, M), IsClosedEmbedding k ∧
      (∀ y, k (y, 0) = y) ∧ IsOpen (k '' {p | p.2 < 1}) ∧ Disjoint C (range k) :=
    FurtherTheory.exists_boundaryCollar_disjoint hM hC hCb
  have hk := hke.injective
  have hkb : ∀ p, k p ∈ boundary 3 M ↔ p.2 = 0 := by
    rintro ⟨x, r⟩
    refine ⟨fun h => (congrArg Prod.snd (hk (hk0 ⟨_, h⟩)) :).symm, ?_⟩
    rintro rfl
    exact hk0 x ▸ x.2
  let i : {p : boundary 3 M × I | 0 < p.2} → ↥(boundary 3 M)ᶜ := fun p =>
    ⟨k p, fun h => p.2.ne' ((hkb _).1 h)⟩
  have hi : IsEmbedding i := .of_comp (by fun_prop) continuous_subtype_val
    (hke.isEmbedding.comp .subtypeVal)
  let c : {p : boundary 3 M × I | 0 < p.2} → M' := fun p => e (i p)
  have hc : IsEmbedding c := IsEmbedding.subtypeVal.comp (e.isEmbedding.comp hi)
  have hcb : ∀ p, c p ∉ boundary 3 M' := fun p => (e (i p)).2
  set U : Set M := k '' {p | p.2 < 1} with hU
  have hbU : ∀ y ∈ Uᶜ, y ∉ boundary 3 M := fun y hy h =>
    hy ⟨(⟨y, h⟩, 0), show (0 : I) < 1 from zero_lt_one, hk0 _⟩
  have hcl : IsClosed (boundary 3 M' ∪ range c) := by
    have : range c = (fun y => (e y : M')) '' (Subtype.val ⁻¹' range k) := by
      ext z
      constructor
      · rintro ⟨p, rfl⟩
        exact ⟨i p, ⟨p, rfl⟩, rfl⟩
      · rintro ⟨⟨_, hp⟩, ⟨p, rfl⟩, rfl⟩
        exact ⟨⟨p, unitInterval.pos_iff_ne_zero.2 fun h => hp ((hkb p).2 h)⟩, rfl⟩
    rw [this, union_image_eq_compl, isClosed_compl_iff]
    have hkr := hke.isClosed_range
    exact (hM'.isClosed_boundary.isOpen_compl.isOpenEmbedding_subtypeVal.comp
      e.isOpenEmbedding).isOpenMap _ (hkr.isOpen_compl.preimage continuous_subtype_val)
  have hco : IsOpen (boundary 3 M' ∪ c '' {p | p.1.2 < 1}) := by
    have : c '' {p | p.1.2 < 1} = (fun y => (e y : M')) '' (Subtype.val ⁻¹' U) := by
      ext z
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨i p, ⟨p, hp, rfl⟩, rfl⟩
      · rintro ⟨⟨_, hp⟩, ⟨p, hp1, rfl⟩, rfl⟩
        exact ⟨⟨p, unitInterval.pos_iff_ne_zero.2 fun h => hp ((hkb p).2 h)⟩, hp1, rfl⟩
    rw [this, union_image_eq_compl, isOpen_compl_iff]
    exact (((IsEmbedding.subtypeVal.isInducing.isCompact_preimage_iff fun y hy =>
      ⟨⟨y, hbU y hy⟩, rfl⟩).2 hko.isClosed_compl.isCompact).image (by fun_prop)).isClosed
  obtain ⟨f, hf⟩ := exists_homeomorph_end_eq hM hk hkb hko hM' hc hcb hcl hco
  have : CompactSpace ↥Uᶜ := isCompact_iff_compactSpace.1 hko.isClosed_compl.isCompact
  let π : ↥Uᶜ ⊕ boundary 3 M × I → M := Sum.elim Subtype.val k
  let F : ↥Uᶜ ⊕ boundary 3 M × I → M' :=
    Sum.elim (fun y => e ⟨y, hbU y y.2⟩) fun p => f (p.1, σ p.2)
  have hπ : IsQuotientMap π :=
    .of_compact_t2 (continuous_subtype_val.sumElim k.continuous) fun y => by
      by_cases hy : y ∈ U
      · obtain ⟨p, -, hp⟩ := hy
        exact ⟨.inr p, hp⟩
      · exact ⟨.inl ⟨y, hy⟩, rfl⟩
  have hF : IsQuotientMap F := .of_compact_t2 (.sumElim (by fun_prop) (by fun_prop)) fun z => by
    by_cases hz : z ∈ boundary 3 M' ∪ range c
    · obtain ⟨⟨x, r⟩, hx⟩ := f.surjective ⟨z, hz⟩
      refine ⟨.inr (x, σ r), ?_⟩
      show (f (x, σ (σ r)) : M') = z
      rw [unitInterval.symm_symm, hx]
    · obtain ⟨y, hy⟩ := e.surjective ⟨z, fun h => hz (.inl h)⟩
      obtain rfl : (e y : M') = z := congrArg Subtype.val hy
      refine ⟨.inl ⟨y, ?_⟩, rfl⟩
      rintro ⟨p, -, hp⟩
      have hp0 : 0 < p.2 := unitInterval.pos_iff_ne_zero.2 fun h => y.2 (hp ▸ (hkb p).2 h)
      exact hz (.inr ⟨⟨p, hp0⟩, congrArg (fun y => (e y : M')) (Subtype.ext hp)⟩)
  have hone : ∀ p, k p ∉ U → p.2 = 1 := fun p hp =>
    unitInterval.le_one'.antisymm (not_lt.1 fun h => hp ⟨p, h, rfl⟩)
  have hmix : ∀ y p, π (.inl y) = π (.inr p) ↔ F (.inl y) = F (.inr p) := by
    rintro ⟨y, hy⟩ ⟨x, r⟩
    constructor
    · rintro (rfl : y = k (x, r))
      obtain rfl : r = 1 := hone _ hy
      show _ = (f (x, σ 1) : M')
      rw [unitInterval.symm_one, hf]
      rfl
    · intro h
      obtain ⟨⟨⟨x', s⟩, hs⟩, hq⟩ := (f (x, σ r)).2.resolve_left fun h' =>
        (e ⟨y, hbU y hy⟩).2 ((show (e ⟨y, hbU y hy⟩ : M') = f (x, σ r) from h) ▸ h')
      have hy' : y = k (x', s) := congrArg (fun y : ↥(boundary 3 M)ᶜ => (y : M))
        (e.injective (Subtype.ext (h.trans hq.symm)))
      obtain rfl : s = 1 := hone _ (hy' ▸ hy)
      have hx := f.injective (Subtype.ext (hq.symm.trans (hf x').symm))
      obtain rfl : x = x' := congrArg Prod.fst hx
      obtain rfl : r = 1 := by simpa using congrArg (fun z => σ z.2) hx
      exact hy'
  have hker : ∀ a b, π a = π b ↔ F a = F b := by
    rintro (a | a) (b | b)
    · exact ⟨fun h => congrArg (fun y : ↥Uᶜ => F (.inl y)) (Subtype.ext h), fun h =>
        congrArg (fun y : ↥(boundary 3 M)ᶜ => (y : M)) (e.injective (Subtype.ext h))⟩
    · exact hmix a b
    · exact eq_comm.trans ((hmix b a).trans eq_comm)
    · refine ⟨fun h => congrArg (fun p => F (.inr p)) (hk h), fun h => congrArg k ?_⟩
      have h' := f.injective (Subtype.ext h)
      exact Prod.ext (congrArg Prod.fst h' :) (unitInterval.symm_bijective.1 (congrArg Prod.snd h'))
  refine ⟨hπ.homeomorphOfKerEq hF hker, fun y hy => ?_⟩
  exact hπ.homeomorphOfKerEq_apply hF hker
    (.inl ⟨y, fun h => Set.disjoint_left.1 hkC hy (image_subset_range _ _ h)⟩)

end FurtherNotions.ToManifold
