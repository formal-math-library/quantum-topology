/-
The IHX relation at an inner edge next to a leg.
-/
import Canon.Lemmas.JacobiGroup.InnerEdge

/-!
# The IHX relation next to a leg

An inner edge with a leg at one of its ends is resolved twice by the STU relation. The six graphs
that are left differ by the order of three feet on an arc, and the twelve terms of the three graphs
of the IHX relation cancel as in the Jacobi identity.

## Main results

* `UniTrivalentGraph.IsInnerLeg.jacobiClass_add_add`: the IHX relation next to a leg.
-/

open Set unitInterval

namespace UniTrivalentGraph

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {P : LinkPattern 𝓜 M} {k : ℕ}

/-- An inner edge `u` of a generator, a leg `h₀` at the end of `pair u` and an arc that starts at
the foot of the leg and misses the other feet. -/
structure IsInnerLeg (k : ℕ) (D : UniTrivalentGraph P.Source) (u h₀ : D.HalfEdge)
    (f : I → P.Source) : Prop extends IsFreeArc D.foot h₀ f where
  isGenerator : IsGenerator P k D
  isInner : D.IsInner u
  rot_self : D.rot h₀ = h₀
  pair_eq : D.pair h₀ = D.rot (D.rot (D.pair u))

namespace IsInnerLeg

variable {D : UniTrivalentGraph P.Source} {u h₀ : D.HalfEdge} {f : I → P.Source}
  (h : IsInnerLeg k D u h₀ f)

include h

theorem isLeg : D.IsLeg h₀ where
  rot_self := h.rot_self
  rot_pair_ne := by
    rw [h.pair_eq, D.rot_rot_rot]
    exact (rot_rot_ne h.isInner.rot_pair_ne).symm

theorem rot_pair : D.rot (D.pair h₀) = D.pair u := by rw [h.pair_eq, D.rot_rot_rot]

/-- A permutation of the edges next to `u` that fixes the leg keeps all this. -/
protected theorem glue {ρ : Equiv.Perm (Fin 4)} (hρ : ρ 3 = 3) :
    IsInnerLeg k (h.isInner.glue ρ) u h₀ f where
  toIsFreeArc := h.toIsFreeArc
  isGenerator := h.isInner.isGenerator_glue h.isGenerator ρ
  isInner := h.isInner.isInner_glue ρ
  rot_self := h.rot_self
  pair_eq := by
    have h1 := h.isInner.glue_pair ρ h₀
    rw [h.isInner.slotPerm_of_notMem ρ (h.isInner.notMem_range_slots_of_rot_eq h.rot_self),
      h.pair_eq] at h1
    rw [h.isInner.glue_pair_self]
    exact h1.trans ((h.isInner.slotPerm_slots ρ 3).trans (congrArg h.isInner.slots hρ))

end IsInnerLeg

variable {D : UniTrivalentGraph P.Source}

open Classical in
/-- The class of the graph with the half-edges of `R` removed, `0` if they cannot be removed. -/
noncomputable def cutClass (k : ℕ) (R : Finset D.HalfEdge) (g : D.HalfEdge → Option P.Source) :
    JacobiGroup P k :=
  if hc : D.IsCut R g then jacobiClass k (cut hc) else 0

theorem cutClass_of_isCut {R : Finset D.HalfEdge} {g : D.HalfEdge → Option P.Source}
    (hc : D.IsCut R g) : cutClass k R g = jacobiClass k (cut hc) :=
  dif_pos hc

/-- Graphs that agree outside the removed half-edges. -/
theorem cutClass_eq_of_equiv {D' : UniTrivalentGraph P.Source} {R : Finset D.HalfEdge}
    {g : D.HalfEdge → Option P.Source} {R' : Finset D'.HalfEdge}
    {g' : D'.HalfEdge → Option P.Source}
    (hc : D.IsCut R g) (hc' : D'.IsCut R' g') (φ : D.HalfEdge ≃ D'.HalfEdge)
    (hR : ∀ x, φ x ∈ R' ↔ x ∈ R) (hpair : ∀ x, D'.pair (φ x) = φ (D.pair x))
    (hg : ∀ x ∉ R, g' (φ x) = g x)
    (h : ∀ x ∉ R, g x = none → D'.rot (φ x) = φ (D.rot x) ∧ D'.foot (φ x) = D.foot x) :
    cutClass k R' g' = cutClass k R g := by
  rw [cutClass_of_isCut hc, cutClass_of_isCut hc']
  refine (jacobiClass_eq_of_equiv (φ.subtypeEquiv fun x => (hR x).symm.not)
    fun x => ⟨?_, ?_, ?_⟩).symm
  · exact Subtype.ext (hpair x.1)
  · by_cases hx : g x.1 = none
    · exact Subtype.ext ((cut_rot_of_eq_none hc' ((hg _ x.2).trans hx)).trans
        ((h _ x.2 hx).1.trans (congrArg φ (cut_rot_of_eq_none hc hx).symm)))
    · rw [cut_rot_of_ne_none hc hx, cut_rot_of_ne_none hc' ((hg _ x.2).trans_ne hx)]
  · change (g' (φ x.1)).or (D'.foot (φ x.1)) = (g x.1).or (D.foot x.1)
    rw [hg _ x.2]
    rcases hx : g x.1 with - | a
    · rw [(h _ x.2 hx).2]
    · rfl

/-- The feet after the first resolution. -/
def feetTwo (u : D.HalfEdge) (f : I → P.Source) (s t : I) (x : D.HalfEdge) : Option P.Source :=
  if x = D.rot (D.pair u) then some (f s) else if x = D.pair u then some (f t) else none

/-- The feet after the second resolution. -/
def feetThree (u : D.HalfEdge) (f : I → P.Source) (a b c : I) (x : D.HalfEdge) : Option P.Source :=
  if x = D.rot u then some (f a) else if x = D.rot (D.rot u) then some (f b) else
    if x = D.rot (D.pair u) then some (f c) else none

section Feet

variable {u : D.HalfEdge} {f : I → P.Source} {a b c : I}

theorem feetThree_rot : feetThree u f a b c (D.rot u) = some (f a) := if_pos rfl

theorem IsInner.feetThree_rot_rot (hu : D.IsInner u) :
    feetThree u f a b c (D.rot (D.rot u)) = some (f b) :=
  (if_neg (rot_rot_ne_rot hu.rot_ne)).trans (if_pos rfl)

theorem IsInner.feetThree_rot_pair (hu : D.IsInner u) :
    feetThree u f a b c (D.rot (D.pair u)) = some (f c) :=
  (if_neg (hu.not_isAt (.inr (.inl rfl)) (.inr (.inl rfl))).symm).trans
    ((if_neg (hu.not_isAt (.inr (.inr rfl)) (.inr (.inl rfl))).symm).trans (if_pos rfl))

theorem feetThree_of_ne {x : D.HalfEdge} (h1 : x ≠ D.rot u) (h2 : x ≠ D.rot (D.rot u))
    (h3 : x ≠ D.rot (D.pair u)) : feetThree u f a b c x = none :=
  (if_neg h1).trans ((if_neg h2).trans (if_neg h3))

end Feet

variable (D) in
/-- The class of `D` with the leg `h₀` removed and two feet in its place. -/
noncomputable def classTwo (k : ℕ) (u h₀ : D.HalfEdge) (f : I → P.Source) (s t : I) :
    JacobiGroup P k :=
  cutClass k {h₀, D.pair h₀} (feetTwo u f s t)

variable (D) in
/-- The class of `D` with the leg `h₀` and the edge of `u` removed and three feet in their place. -/
noncomputable def classThree (k : ℕ) (u h₀ : D.HalfEdge) (f : I → P.Source) (a b c : I) :
    JacobiGroup P k :=
  cutClass k {h₀, D.pair h₀, D.pair u, u} (feetThree u f a b c)

namespace IsInnerLeg

variable {u h₀ : D.HalfEdge} {f : I → P.Source} (h : IsInnerLeg k D u h₀ f)

include h

theorem isCut_of {R : Finset D.HalfEdge} (hR : h₀ ∈ R) {g : D.HalfEdge → Option P.Source}
    (hpair : ∀ x ∈ R, D.pair x ∈ R)
    (hrot : ∀ x ∉ R, g x = none → D.rot x ∉ R ∧ g (D.rot x) = none)
    (hg : ∀ x a, g x = some a → a ∈ range f)
    (hg' : ∀ x y a, g x = some a → g y = some a → x = y) : D.IsCut R g where
  pair_mem := hpair
  rot_notMem := hrot
  injective x hx y hy a hxa hya := by
    rcases hgx : g x with - | b <;> rcases hgy : g y with - | c
    · rw [hgx] at hxa
      rw [hgy] at hya
      exact D.foot_injective x y a hxa hya
    · rw [hgx] at hxa
      rw [hgy] at hya
      refine absurd (h.eq_of_foot x a hxa ?_) (fun e => hx (e ▸ hR))
      exact Option.some_injective _ hya ▸ hg y c hgy
    · rw [hgx] at hxa
      rw [hgy] at hya
      refine absurd (h.eq_of_foot y a hya ?_) (fun e => hy (e ▸ hR))
      exact Option.some_injective _ hxa ▸ hg x b hgx
    · rw [hgx] at hxa
      rw [hgy] at hya
      exact hg' x y a (hgx.trans hxa) (hgy.trans hya)

theorem isCut_two {s t : I} (hst : s ≠ t) :
    D.IsCut {h₀, D.pair h₀} (feetTwo u f s t) := by
  refine h.isCut_of (Finset.mem_insert_self _ _) (by simp [D.pair_pair]) (fun x hx hg => ?_)
    (fun x a hx => ?_) fun x y a hx hy => ?_
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx ⊢
    unfold feetTwo at hg ⊢
    split_ifs at hg with h1 h2
    refine ⟨⟨fun e => hx.1 (D.rot_injective (e.trans h.rot_self.symm)),
      fun e => h1 (D.rot_injective (e.trans h.pair_eq))⟩, ?_⟩
    rw [if_neg fun e => h2 (D.rot_injective e),
      if_neg fun e => hx.2 (D.rot_injective (e.trans h.rot_pair.symm))]
  · unfold feetTwo at hx
    split_ifs at hx
    exacts [⟨s, Option.some_injective _ hx⟩, ⟨t, Option.some_injective _ hx⟩]
  · unfold feetTwo at hx hy
    split_ifs at hx hy with h1 h2 h3 h4 h5
    · exact h1.trans h2.symm
    · exact (hst (h.isOrientedArc.injective (Option.some_injective _ (hx.trans hy.symm)))).elim
    · exact (hst.symm (h.isOrientedArc.injective (Option.some_injective _ (hx.trans hy.symm)))).elim
    · exact h4.trans (by assumption : y = _).symm

theorem isCut_three {a b c : I} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    D.IsCut {h₀, D.pair h₀, D.pair u, u} (feetThree u f a b c) := by
  refine h.isCut_of (Finset.mem_insert_self _ _) (by simp [D.pair_pair]) (fun x hx hg => ?_)
    (fun x a hx => ?_) fun x y a hx hy => ?_
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx ⊢
    unfold feetThree at hg ⊢
    split_ifs at hg with h1 h2 h3
    refine ⟨⟨fun e => hx.1 (D.rot_injective (e.trans h.rot_self.symm)),
      fun e => h3 (D.rot_injective (e.trans h.pair_eq)),
      fun e => hx.2.1 (D.rot_injective (e.trans h.rot_pair.symm)), fun e => h2 (eq_rot_rot e)⟩, ?_⟩
    rw [if_neg fun e => hx.2.2.2 (D.rot_injective e), if_neg fun e => h1 (D.rot_injective e),
      if_neg fun e => hx.2.2.1 (D.rot_injective e)]
  · unfold feetThree at hx
    split_ifs at hx
    exacts [⟨_, Option.some_injective _ hx⟩, ⟨_, Option.some_injective _ hx⟩,
      ⟨_, Option.some_injective _ hx⟩]
  · unfold feetThree at hx hy
    have hf (s t : I) (hs : some (f s) = some a) (ht : some (f t) = some a) : s = t :=
      h.isOrientedArc.injective (Option.some_injective _ (hs.trans ht.symm))
    split_ifs at hx hy <;> first | (simp_all; done) | exact absurd (hf _ _ hx hy) (by tauto)

theorem isSTUResolution_two {s t : I} (hst : s ≠ t) :
    D.IsSTUResolution (cut (h.isCut_two hst)) h₀ (f s) (f t) := by
  refine isSTUResolution_cut_pair ?_ ?_ fun x h1 h2 => ?_
  · rw [h.rot_pair, feetTwo, if_neg h.isInner.rot_pair_ne.symm, if_pos rfl]
  · rw [h.rot_pair, feetTwo, if_pos rfl]
  · rw [h.rot_pair] at h1 h2
    rw [feetTwo, if_neg h2, if_neg h1]

/-- The first resolution. -/
theorem jacobiClass_eq {t : I} (ht : 0 < t) :
    jacobiClass k D = D.classTwo k u h₀ f 0 t - D.classTwo k u h₀ f t 0 := by
  rw [classTwo, classTwo, cutClass_of_isCut (h.isCut_two ht.ne),
    cutClass_of_isCut (h.isCut_two ht.ne')]
  refine jacobiClass_eq_sub h.isGenerator h.isLeg (h.toIsFreeArc.comp (g := fun r => t * r)
    (by fun_prop) (fun r s hrs => ?_) (by simp)) (by simp) (by simp)
    (h.isSTUResolution_two ht.ne) (h.isSTUResolution_two ht.ne')
  exact Subtype.coe_lt_coe.1 (mul_lt_mul_of_pos_left (Subtype.coe_lt_coe.2 hrs)
    (Subtype.coe_lt_coe.2 ht))

/-- The second resolution. -/
theorem classTwo_eq {s t t' : I} (ht : t < t') (hs : s < t ∨ t' < s) :
    D.classTwo k u h₀ f s t = D.classThree k u h₀ f t' t s - D.classThree k u h₀ f t t' s := by
  have hst : s ≠ t := by
    rintro rfl
    exact hs.elim (lt_irrefl _) ht.not_gt
  have hst' : s ≠ t' := by
    rintro rfl
    exact hs.elim ht.not_gt (lt_irrefl _)
  have hv : D.pair u ∉ ({h₀, D.pair h₀} : Finset D.HalfEdge) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun e => h.isInner.rot_pair_ne (by rw [e, h.rot_self]), fun e => ?_⟩
    rw [h.pair_eq] at e
    exact rot_rot_ne h.isInner.rot_pair_ne e.symm
  have hu : feetTwo u f s t u = none := by
    rw [feetTwo, if_neg (h.isInner.not_isAt (.inl rfl) (.inr (.inl rfl))),
      if_neg (D.pair_ne u).symm]
  have hv' : feetTwo u f s t (D.pair u) = some (f t) := by
    rw [feetTwo, if_neg h.isInner.rot_pair_ne.symm, if_pos rfl]
  have hres {a b : I} (ha : a ≠ b)
      (hc : D.IsCut {h₀, D.pair h₀, D.pair u, u} (feetThree u f b a s)) :
      (cut (h.isCut_two hst)).IsSTUResolution (cut hc) ⟨D.pair u, hv⟩ (f a) (f b) := by
    refine isSTUResolution_cut _ _ (fun x => ?_) ?_ ?_ ?_ fun x hx h1 h2 => ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton, D.pair_pair]
      tauto
    · rwa [D.pair_pair]
    · rw [D.pair_pair, feetThree, if_pos rfl]
    · rw [D.pair_pair, feetThree, if_neg (rot_rot_ne_rot h.isInner.rot_ne), if_pos rfl]
    · rw [D.pair_pair] at h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      rw [feetThree, feetTwo, if_neg h1, if_neg h2, if_neg hx.2.2.1]
  have htt' : (t : ℝ) < t' := ht
  have hmem (r : I) : (t : ℝ) + r * (t' - t) ∈ I :=
    ⟨by nlinarith [t.2.1, r.2.1], by nlinarith [t'.2.2, r.2.2, r.2.1]⟩
  rw [classTwo, classThree, classThree, cutClass_of_isCut (h.isCut_two hst),
    cutClass_of_isCut (h.isCut_three ht.ne' hst'.symm hst.symm),
    cutClass_of_isCut (h.isCut_three ht.ne hst.symm hst'.symm)]
  refine jacobiClass_eq_sub (f := f ∘ fun r => ⟨t + r * (t' - t), hmem r⟩)
    (h.isGenerator.of_isSTUResolution h.isLeg (h.isSTUResolution_two hst) (h.notMem_boundary s)
      (h.notMem_boundary t)) ⟨?_, fun e => ?_⟩
    ⟨h.continuous.comp (by fun_prop), h.isOrientedArc.comp (by fun_prop) fun r r' hr => ?_, ?_,
      fun x c hx hc => ?_, fun r => h.notMem_boundary _⟩ (by simp) (by simp)
    (hres ht.ne _) (hres ht.ne' _)
  · exact cut_rot_of_ne_none _ (by simp [hv'])
  · have hu' : feetTwo u f s t (D.pair (D.pair u)) = none := (D.pair_pair u).symm ▸ hu
    have e : D.rot (D.pair (D.pair u)) = D.pair (D.pair u) := (cut_rot_of_eq_none (h.isCut_two hst)
      (x := (cut (h.isCut_two hst)).pair ⟨D.pair u, hv⟩) hu').symm.trans (congrArg Subtype.val e)
    rw [D.pair_pair] at e
    exact h.isInner.rot_ne e
  · have : (r : ℝ) < r' := hr
    exact Subtype.mk_lt_mk.2 (by nlinarith)
  · refine (congrArg (fun o => Option.or o _) hv').trans ?_
    simp
  · obtain ⟨r, rfl⟩ := hc
    have hx : (feetTwo u f s t x.1).or (D.foot x.1) = _ := hx
    refine Subtype.ext ?_
    by_contra hxv
    rw [feetTwo, if_neg hxv] at hx
    split_ifs at hx
    · have h1 : (s : ℝ) = t + r * (t' - t) :=
        congrArg Subtype.val (h.isOrientedArc.injective (Option.some_injective _ hx))
      rcases hs with hs | hs
      · have : (s : ℝ) < t := hs
        nlinarith [r.2.1]
      · have : (t' : ℝ) < s := hs
        nlinarith [r.2.2]
    · refine x.2 ?_
      rw [h.eq_of_foot _ _ hx ⟨_, rfl⟩]
      exact Finset.mem_insert_self _ _

/-- The Jacobi identity: the terms of three graphs cancel if their second resolutions differ by a
cyclic permutation of the feet. -/
theorem add_add_eq_zero {D₁ D₂ : UniTrivalentGraph P.Source} {u₁ h₁ : D₁.HalfEdge}
    {u₂ h₂ : D₂.HalfEdge} (H₁ : IsInnerLeg k D₁ u₁ h₁ f) (H₂ : IsInnerLeg k D₂ u₂ h₂ f)
    (e₁ : ∀ a b c : I, a ≠ b → a ≠ c → b ≠ c →
      D₁.classThree k u₁ h₁ f a b c = D.classThree k u h₀ f b c a)
    (e₂ : ∀ a b c : I, a ≠ b → a ≠ c → b ≠ c →
      D₂.classThree k u₂ h₂ f a b c = D₁.classThree k u₁ h₁ f b c a) :
    jacobiClass k D + jacobiClass k D₁ + jacobiClass k D₂ = 0 := by
  let L (s t : I) : JacobiGroup P k :=
    D.classTwo k u h₀ f s t + D₁.classTwo k u₁ h₁ f s t + D₂.classTwo k u₂ h₂ f s t
  have key {b c : I} (hb : 0 < b) (hc : b < c) : L 0 b = L c 0 := by
    have hc0 := hb.trans hc
    dsimp only [L]
    rw [h.classTwo_eq hc (.inl hb), H₁.classTwo_eq hc (.inl hb), H₂.classTwo_eq hc (.inl hb),
      h.classTwo_eq hb (.inr hc), H₁.classTwo_eq hb (.inr hc), H₂.classTwo_eq hb (.inr hc),
      e₂ _ _ _ hc.ne' hc0.ne' hb.ne', e₂ _ _ _ hc.ne hb.ne' hc0.ne', e₂ _ _ _ hb.ne' hc.ne hc0.ne,
      e₂ _ _ _ hb.ne hc0.ne hc.ne, e₁ _ _ _ hc.ne' hc0.ne' hb.ne', e₁ _ _ _ hc.ne hb.ne' hc0.ne',
      e₁ _ _ _ hb.ne' hc.ne hc0.ne, e₁ _ _ _ hb.ne hc0.ne hc.ne,
      e₁ _ _ _ hc0.ne' hc.ne' hb.ne, e₁ _ _ _ hc0.ne hb.ne hc.ne']
    abel
  obtain ⟨b, hb, hb1⟩ := exists_between (zero_lt_one' I)
  obtain ⟨a, ha, hab⟩ := exists_between hb
  have h1 : L 0 b = L b 0 := (key hb hb1).trans ((key ha (hab.trans hb1)).symm.trans (key ha hab))
  rw [h.jacobiClass_eq hb, H₁.jacobiClass_eq hb, H₂.jacobiClass_eq hb, ← sub_eq_zero.2 h1]
  dsimp only [L]
  abel

/-- Three feet after a cyclic permutation of three edges are three feet before it. -/
theorem classThree_eq_of_equiv {D' : UniTrivalentGraph P.Source} {u' h' : D'.HalfEdge}
    (H : IsInnerLeg k D' u' h' f) (φ : D.HalfEdge ≃ D'.HalfEdge)
    (hpair : ∀ x, D'.pair (φ x) = φ (D.pair x)) (h0 : φ h₀ = h') (hu : φ u = u')
    (h1 : φ (D.rot u) = D'.rot (D'.rot u')) (h2 : φ (D.rot (D.rot u)) = D'.rot (D'.pair u'))
    (h3 : φ (D.rot (D.pair u)) = D'.rot u')
    (hφ : ∀ x, ¬ D.IsAt u x → ¬ D.IsAt (D.pair u) x →
      D'.rot (φ x) = φ (D.rot x) ∧ D'.foot (φ x) = D.foot x)
    {a b c : I} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    D'.classThree k u' h' f a b c = D.classThree k u h₀ f b c a := by
  refine cutClass_eq_of_equiv (h.isCut_three hbc hab.symm hac.symm) (H.isCut_three hab hac hbc) φ
    (fun x => ?_) hpair (fun x hx => ?_) fun x hx hg => ?_
  · simp only [← h0, ← hu, hpair, Finset.mem_insert, Finset.mem_singleton, φ.apply_eq_iff_eq]
  · by_cases hx1 : x = D.rot u
    · rw [hx1, h1, H.isInner.feetThree_rot_rot, feetThree_rot]
    by_cases hx2 : x = D.rot (D.rot u)
    · rw [hx2, h2, H.isInner.feetThree_rot_pair, h.isInner.feetThree_rot_rot]
    by_cases hx3 : x = D.rot (D.pair u)
    · rw [hx3, h3, h.isInner.feetThree_rot_pair, feetThree_rot]
    rw [feetThree_of_ne hx1 hx2 hx3, feetThree_of_ne]
    · rwa [← h3, ne_eq, φ.apply_eq_iff_eq]
    · rwa [← h1, ne_eq, φ.apply_eq_iff_eq]
    · rwa [← h2, ne_eq, φ.apply_eq_iff_eq]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or, h.pair_eq] at hx
    refine hφ x ?_ ?_
    · rintro (rfl | rfl | rfl)
      · exact hx.2.2.2 rfl
      · simp [feetThree_rot] at hg
      · simp [h.isInner.feetThree_rot_rot] at hg
    · rintro (rfl | rfl | rfl)
      · exact hx.2.2.1 rfl
      · simp [h.isInner.feetThree_rot_pair] at hg
      · exact hx.2.1 rfl

/-- Three feet after a cyclic permutation of the edges are three feet before it. -/
theorem classThree_glue {a b c : I} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (h.isInner.glue (Equiv.swap 0 1 * Equiv.swap 1 2)).classThree k u h₀ f a b c =
      D.classThree k u h₀ f b c a := by
  set ρ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hρ : ρ 3 = 3 := by decide
  have hρ' {i j : Fin 4} (hi : ρ i = j) :
      h.isInner.slotPerm ρ (h.isInner.slots i) = h.isInner.slots j :=
    (h.isInner.slotPerm_slots ρ i).trans (congrArg h.isInner.slots hi)
  refine h.classThree_eq_of_equiv (h.glue hρ) (h.isInner.slotPerm ρ) (h.isInner.glue_pair ρ)
    (h.isInner.slotPerm_of_notMem ρ (h.isInner.notMem_range_slots_of_rot_eq h.rot_self))
    (h.isInner.slotPerm_of_notMem ρ h.isInner.self_notMem_range_slots)
    (hρ' (by decide : ρ 0 = 1)) ((hρ' (by decide : ρ 1 = 2)).trans ?_) (hρ' (by decide : ρ 2 = 0))
    (fun x hx hx' => ⟨?_, ?_⟩) hab hac hbc
  · exact congrArg D.rot (h.isInner.glue_pair_self ρ).symm
  · exact (congrArg D.rot (h.isInner.slotPerm_of_not_isAt ρ hx hx')).trans
      (h.isInner.slotPerm_of_not_isAt ρ (isAt_rot.not.2 hx) (isAt_rot.not.2 hx')).symm
  · exact congrArg D.foot (h.isInner.slotPerm_of_not_isAt ρ hx hx')

/-- The IHX relation next to a leg. -/
theorem jacobiClass_add_add : jacobiClass k D +
    jacobiClass k (h.isInner.glue (Equiv.swap 0 1 * Equiv.swap 1 2)) +
    jacobiClass k (h.isInner.glue (Equiv.swap 0 1 * Equiv.swap 1 2 *
      (Equiv.swap 0 1 * Equiv.swap 1 2))) = 0 := by
  have hρ : (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 3 = 3 := by decide
  have h1 := h.glue hρ
  have h2 := h.add_add_eq_zero h1 (h1.glue hρ) (fun _ _ _ => h.classThree_glue) fun _ _ _ =>
    h1.classThree_glue
  rwa [h.isInner.glue_glue] at h2

end IsInnerLeg

end UniTrivalentGraph
