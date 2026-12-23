/-
The cohomology of a family of spaces relative to collars is that of a member.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Fibre

/-!
# The relative cohomology of a member of a family

Let `A` be an open subset of the product `B × S` that is a disjoint union of products of `B` with
other spaces, embedded over the simply connected space `B`.  The cohomology of `(B × S, A)` in
degrees zero and one is that of a fibre.

## Main results

* `FurtherNotions.OpenClosedModuli.isQuis_relRestrict_fibre`
-/

open Set Topology DetCohomology Function StatementNotions.OpenModuli

universe u

namespace FurtherNotions.OpenClosedModuli

/-- A cocycle with primitives on disjoint open sets has a primitive on their union. -/
theorem exists_primitive {S : Type*} [TopologicalSpace S] {K : Type*} {H : K → Type*}
    [∀ k, TopologicalSpace (H k)] {a : ∀ k, C(H k, S)} (ha : ∀ k, IsOpenEmbedding (a k))
    (hne : ∀ k l, k ≠ l → ∀ p q, a k p ≠ a l q) (c : relCocycles (∅ : Set S)) (f : ∀ k, H k → ℤ)
    (hf : ∀ k {x y} (p : Path x y), c.1 _ _ (p.map (a k).continuous) = f k y - f k x) :
    ∃ g : S → ℤ, (∀ k z, g (a k z) = f k z) ∧
      ∀ {x y} (p : Path x y), (∀ t, ∃ k z, a k z = p t) → c.1 _ _ p = g y - g x := by
  classical
  let g : S → ℤ := fun q => if h : ∃ k p, a k p = q then f h.choose h.choose_spec.choose else 0
  have hg : ∀ k p, g (a k p) = f k p := by
    intro k p
    have h : ∃ l r, a l r = a k p := ⟨k, p, rfl⟩
    have h₁ : h.choose = k := by
      by_contra hk
      exact hne _ _ hk _ _ h.choose_spec.choose_spec
    have h₂ : ∀ l (r : H l), l = k → a l r = a k p → f l r = f k p := by
      rintro l r rfl hr
      rw [(ha l).injective hr]
    exact (dif_pos h).trans (h₂ _ _ h₁ h.choose_spec.choose_spec)
  let e : relCocycles (∅ : Set S) :=
    c - relCoboundary ∅ ⟨g, fun _ hx => absurd hx (notMem_empty _)⟩
  refine ⟨g, hg, fun {x y} p hp => sub_eq_zero.1 ?_⟩
  refine e.2.eq_zero_of_iUnion (W := fun k => range (a k)) (B := {q | ∃ k z, a k z = q})
    (fun k => (ha k).isOpen_range) (fun q ⟨k, z, hz⟩ => mem_iUnion.2 ⟨k, z, hz⟩)
      (fun k x y q _ hq => ?_) p hp
  have h := hf k (liftPath (ha k) q hq)
  have hz : ∀ z : range (a k), f k ((ha k).toHomeomorph.symm z) = g z := fun z =>
    (hg k _).symm.trans (congrArg (g ∘ Subtype.val) ((ha k).toHomeomorph.apply_symm_apply z))
  rw [hz, hz] at h
  change c.1 _ _ q - (g y - g x) = 0
  rw [← h, sub_eq_zero]
  exact VanKampen.congr_of_forall_eq c.1 _ _ fun t => (apply_liftPath (ha k) q hq t).symm

variable {B S : Type u} [TopologicalSpace B] [TopologicalSpace S] {K : Type*} {H : K → Type u}
  [∀ k, TopologicalSpace (H k)] {a : ∀ k, C(B × H k, B × S)}

/-- The relative cohomology of a family is that of its members. -/
theorem isQuis_relRestrict_fibre [SimplyConnectedSpace B] (ha : ∀ k, IsOpenEmbedding (a k))
    (hfst : ∀ k p, (a k p).1 = p.1) (hne : ∀ k l, k ≠ l → ∀ p q, a k p ≠ a l q) (b : B)
    {A : Set (B × S)} {C : Set S} (hA : ∀ q, q ∈ A ↔ ∃ k p, a k p = q)
    (hC : ∀ x, x ∈ C ↔ (b, x) ∈ A) (hb : MapsTo (fibreMap b) C A) :
    (relRestrict (fibreMap b) hb).IsQuis := by
  have h₀ : (relRestrict (fibreMap b : C(S, B × S)) (mapsTo_empty _ ∅)).IsQuis :=
    StatementNotions.OpenModuli.isQuis_relRestrict_fibre (K := Empty) (H := PUnit)
      (a := Empty.elim) (fun k => k.elim) (fun k => k.elim) (fun k => k.elim) b
      (fun _ => ⟨False.elim, fun ⟨k, _⟩ => k.elim⟩) (fun _ => Iff.rfl) _
  have hfib : ∀ k z, (b, (a k (b, z)).2) = a k (b, z) := fun k z =>
    Prod.ext (hfst k (b, z)).symm rfl
  -- the paths over a path in the base
  let σ : ∀ k (b' : B) (z : H k), Path (b, z) (b', z) := fun k b' z =>
    (PathConnectedSpace.somePath b b').prod (Path.refl z)
  have key : ∀ q ∈ A, ∃ x, ∃ p : Path (b, x) q, x ∈ C ∧ ∀ t, p t ∈ A := by
    intro q hq
    obtain ⟨k, ⟨b', z⟩, rfl⟩ := (hA q).1 hq
    exact ⟨(a k (b, z)).2, ((σ k b' z).map (a k).continuous).cast (hfib k z) rfl,
      (hC _).2 ((hA _).2 ⟨k, (b, z), (hfib k z).symm⟩), fun t => (hA _).2 ⟨k, _, rfl⟩⟩
  -- a function with differences in a relative cocycle vanishes on `A` if it does on `C`
  have hzero : ∀ (m : B × S → ℤ) (c : relCocycles A),
      (∀ {q r} (p : Path q r), c.1 _ _ p = m r - m q) → (∀ x ∈ C, m (b, x) = 0) →
        ∀ q ∈ A, m q = 0 := fun m c hm h q hq => by
    obtain ⟨x, p, hx, hp⟩ := key q hq
    have h₁ := hm p
    rw [c.2.eq_zero p hp, h x hx, sub_zero] at h₁
    exact h₁.symm
  let abs : ∀ {T : Type u} [TopologicalSpace T], (T → ℤ) → relFunctions (∅ : Set T) :=
    fun m => ⟨m, fun _ h => h.elim⟩
  refine ⟨fun m hm hm' => ?_, fun n hn => ?_, fun c n hcn => ?_, fun c => ?_⟩
  · have h := h₀.inj₀ (abs m.1) (Subtype.ext (congrArg Subtype.val hm :))
      (Subtype.ext (congrArg Subtype.val hm' :))
    exact Subtype.ext (congrArg Subtype.val h :)
  · obtain ⟨m, hm, hmn⟩ := h₀.surj₀ (abs n.1) (Subtype.ext (congrArg Subtype.val hn :))
    have hmn' : ∀ x, m.1 (b, x) = n.1 x := congrFun (congrArg Subtype.val hmn :)
    refine ⟨⟨m.1, hzero m.1 0 (fun p => ?_) fun x hx => (hmn' x).trans (n.2 x hx)⟩,
      Subtype.ext (congrArg Subtype.val hm :), Subtype.ext (congrArg Subtype.val hmn :)⟩
    exact (congrFun (congrFun (congrFun (congrArg Subtype.val hm) _) _) p).symm
  · obtain ⟨m, hm⟩ := h₀.inj₁ ⟨c.1, c.2.trans, c.2.homotopic, fun p hp => (hp 0).elim⟩ (abs n.1)
      (Subtype.ext (congrArg Subtype.val hcn :))
    have hm' : ∀ {q r} (p : Path q r), c.1 _ _ p = m.1 r - m.1 q := fun p =>
      (congrFun (congrFun (congrFun (congrArg Subtype.val hm) _) _) p).symm
    obtain ⟨l, hl, hln⟩ := h₀.surj₀ (abs (m.1 ∘ fibreMap b - n.1)) (Subtype.ext (funext fun x =>
      funext fun y => funext fun p => by
        have h := congrFun (congrFun (congrFun (congrArg Subtype.val hcn) x) y) p
        have h' := hm' (p.map (fibreMap b).continuous)
        change m.1 (b, y) - n.1 y - (m.1 (b, x) - n.1 x) = 0
        change c.1 _ _ _ = n.1 y - n.1 x at h
        change _ = m.1 (b, y) - m.1 (b, x) at h'
        rw [h] at h'
        linarith))
    have hln' : ∀ x, l.1 (b, x) = m.1 (b, x) - n.1 x := congrFun (congrArg Subtype.val hln :)
    have hl' : ∀ {q r} (p : Path q r), l.1 r - l.1 q = 0 := fun p =>
      congrFun (congrFun (congrFun (congrArg Subtype.val hl) _) _) p
    have h : ∀ {q r} (p : Path q r), c.1 _ _ p = (m.1 - l.1) r - (m.1 - l.1) q := fun p => by
      rw [hm', Pi.sub_apply, Pi.sub_apply, sub_sub_sub_comm, hl' p, sub_zero]
    refine ⟨⟨m.1 - l.1, hzero _ c h fun x hx => ?_⟩, Subtype.ext (funext fun x => funext fun y =>
      funext fun p => (h p).symm)⟩
    rw [Pi.sub_apply, hln', sub_sub_cancel, n.2 x hx]
  · -- the pullback of a cocycle has a primitive on the collars that vanishes on the fibre
    let c₀ := (relRestrict ⟨Prod.snd, continuous_snd⟩ (mapsTo_empty (Prod.snd : B × S → S) C)).φ₁ c
    have hc₀ : ∀ k (z w : H k) (p : Path z w),
        c₀.1 _ _ (((Path.refl b).prod p).map (a k).continuous) = 0 := fun k z w p =>
      c.2.eq_zero _ fun t => (hC _).2 ((hA _).2 ⟨k, (b, p t), (hfib k _).symm⟩)
    obtain ⟨g, hg, hg'⟩ := exists_primitive ha hne c₀
      (fun k q => c₀.1 _ _ ((σ k q.1 q.2).map (a k).continuous)) fun k {x y} p => by
        have h : ((σ k x.1 x.2).trans p).Homotopic
            (((Path.refl b).prod (p.map continuous_snd)).trans (σ k y.1 y.2)) := by
          refine homotopic_of_snd ?_
          rw [Path.map_trans, Path.map_trans]
          exact ⟨(Path.Homotopy.reflTrans (p.map continuous_snd)).trans
            (Path.Homotopy.transRefl (p.map continuous_snd)).symm⟩
        have h' := c₀.2.homotopic (h.map (a k))
        rw [Path.map_trans, Path.map_trans, c₀.2.trans, c₀.2.trans, hc₀, zero_add] at h'
        rw [← h']
        exact (add_sub_cancel_left _ _).symm
    let e := c₀ - relCoboundary ∅ (abs g)
    have he : ∀ {x y : B × S} (p : Path x y), (∀ t, p t ∈ A) → e.1 _ _ p = 0 := fun p hp =>
      sub_eq_zero.2 (hg' p fun t => (hA _).1 (hp t))
    refine ⟨⟨e.1, e.2.trans, e.2.homotopic, he⟩, ⟨g ∘ fibreMap b, fun x hx => ?_⟩, ?_⟩
    · obtain ⟨k, ⟨b', z⟩, hz⟩ := (hA _).1 ((hC x).1 hx)
      obtain rfl : b' = b := (hfst k _).symm.trans (congrArg Prod.fst hz)
      refine (congrArg g hz.symm).trans ((hg k _).trans ?_)
      refine (c₀.2.homotopic ((homotopic_of_snd (Path.Homotopic.refl _) :
        (σ k b' z).Homotopic ((Path.refl b').prod (Path.refl z))).map (a k))).trans (hc₀ k z z _)
    · refine Subtype.ext (funext fun x => funext fun y => funext fun p => ?_)
      change c.1 x y p = c.1 _ _ ((p.map (fibreMap b).continuous).map continuous_snd) -
        (g (b, y) - g (b, x)) + (g (b, y) - g (b, x))
      rw [sub_add_cancel]
      rfl

end FurtherNotions.OpenClosedModuli
