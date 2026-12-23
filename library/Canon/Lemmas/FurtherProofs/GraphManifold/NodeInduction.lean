/-
The group of a node is built from the filled pair of pants times the circle by amalgams.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.NodeGroup
import Mathlib.GroupTheory.PushoutI

/-!
# Groups of nodes by amalgamation

The group of a node is that of the filled pair of pants times the circle, amalgamated with the
groups of those trees that have a node, one after the other.

## Main definitions

* `GraphManifold.IsPartialNode`: the amalgam with the groups of some of the trees.

## Main results

* `GraphManifold.IsAmalgam.injective`: the factors of an amalgam are mapped injectively.
* `GraphManifold.Code.IsGroup.isNodeGroup`, `GraphManifold.ClosedCode.IsGroup.isNodeGroup`: the
  groups of rooted and closed codes are groups of nodes.
* `GraphManifold.IsNodeGroup.induction`: the induction along the trees.
-/

open Function

noncomputable section

universe u

namespace FurtherProofs.GraphManifold

/-- The factors of an amalgam along injective maps are mapped injectively. -/
theorem IsAmalgam.injective {C : Type*} {S T G : Type u} [Group C] [Group S] [Group T] [Group G]
    {f : C →* S} {g : C →* T} {k : S →* G} {l : T →* G} (h : IsAmalgam f g k l) (hf : Injective f)
    (hg : Injective g) : Injective k ∧ Injective l := by
  let M : Bool → Type u := fun b => bif b then S else T
  let _ : ∀ b, Group (M b) := fun | true => ‹Group S› | false => ‹Group T›
  let e : C ≃* f.range := MonoidHom.ofInjective hf
  let φ : ∀ b, f.range →* M b := fun
    | true => f.range.subtype
    | false => g.comp e.symm.toMonoidHom
  have hφ : ∀ b, Injective (φ b) := fun
    | true => Subtype.val_injective
    | false => hg.comp e.symm.injective
  let k' : S →* Monoid.PushoutI φ := Monoid.PushoutI.of (φ := φ) true
  let l' : T →* Monoid.PushoutI φ := Monoid.PushoutI.of (φ := φ) false
  have h1 : l'.comp g = k'.comp f := by
    ext x
    have h2 := Monoid.PushoutI.of_apply_eq_base φ false (e x)
    have h3 := Monoid.PushoutI.of_apply_eq_base φ true (e x)
    have h4 : φ false (e x) = g x := congrArg g (e.symm_apply_apply x)
    rw [h4] at h2
    exact h2.trans h3.symm
  obtain ⟨a, ⟨h2, h3⟩, -⟩ := h.existsUnique _ _ _ h1
  refine ⟨Injective.of_comp (f := a) ?_, Injective.of_comp (f := a) ?_⟩
  · rw [← MonoidHom.coe_comp, h2]
    exact Monoid.PushoutI.of_injective hφ true
  · rw [← MonoidHom.coe_comp, h3]
    exact Monoid.PushoutI.of_injective hφ false

/-- The map of a gluing is injective. -/
theorem Gluing.hom_injective (A : Gluing) : Injective A.hom := fun v w h =>
  Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 (by
    rw [A.2]
    exact isUnit_one.neg)) h

/-- A rooted node. -/
theorem Code.IsGroup.isNodeGroup {A B : Gluing} {s t : Code} {G : Type u} [Group G]
    {ψ : Lattice →* G} (h : (Code.node A s B t).IsGroup G ψ) :
    ∃ p : PantsGroup →* G, ψ = p.comp (peripheral 0) ∧
      IsNodeGroup ![A, A, B] ![none, some s, some t] G p := by
  obtain ⟨S, T, _, _, f, g, p, k, l, hs, ht, hk, hl, hψ, hu⟩ := h
  refine ⟨p, hψ, fun | 0 => PUnit | 1 => S | 2 => T, fun
    | 0 => inferInstanceAs (Group PUnit) | 1 => ‹Group S› | 2 => ‹Group T›,
    fun | 0 => 1 | 1 => f | 2 => g, fun | 0 => 1 | 1 => k | 2 => l, ?_, ?_, ?_, ?_⟩
  · exact fun | 0 => fun _ => inferInstanceAs (Subsingleton PUnit) | 1 => nofun | 2 => nofun
  · exact fun
      | 0 => nofun
      | 1 => fun _ h => Option.some_injective _ h ▸ hs
      | 2 => fun _ h => Option.some_injective _ h ▸ ht
  · exact fun | 0 => fun h => (h rfl).elim | 1 => fun _ => hk | 2 => fun _ => hl
  · intro H _ p' k' hk'
    obtain ⟨a, ⟨h1, h2, h3⟩, h4⟩ := hu H p' (k' 1) (k' 2) (hk' 1 nofun) (hk' 2 nofun)
    refine ⟨a, ⟨h1, fun | 0 => ?_ | 1 => h2 | 2 => h3⟩, fun b hb => h4 b ⟨hb.1, hb.2 1, hb.2 2⟩⟩
    exact MonoidHom.ext fun x => by
      rw [show x = 1 from rfl, map_one, map_one]

/-- A node with three trees. -/
theorem Code.IsGroup.exists_isNodeGroup {A B C : Gluing} {s t r : Code} {G W R : Type u} [Group G]
    [Group W] [Group R] {q : Lattice →* W} {g : Lattice →* R} {k : W →* G} {l : R →* G}
    (h : (Code.node A s B t).IsGroup W q) (hr : r.IsGroup R g)
    (hG : IsAmalgam (q.comp C.hom) g k l) : ∃ p : PantsGroup →* G,
      p.comp (peripheral 0) = k.comp q ∧ IsNodeGroup ![C, A, B] ![some r, some s, some t] G p := by
  obtain ⟨S, T, _, _, f₁, f₂, p, k₁, k₂, hs, ht, hk₁, hk₂, rfl, hu₁⟩ := h
  refine ⟨k.comp p, rfl, fun | 0 => R | 1 => S | 2 => T,
    fun | 0 => ‹Group R› | 1 => ‹Group S› | 2 => ‹Group T›, fun | 0 => g | 1 => f₁ | 2 => f₂,
    fun | 0 => l | 1 => k.comp k₁ | 2 => k.comp k₂, ?_, ?_, ?_, ?_⟩
  · exact fun | 0 => nofun | 1 => nofun | 2 => nofun
  · exact fun
      | 0 => fun _ h => Option.some_injective _ h ▸ hr
      | 1 => fun _ h => Option.some_injective _ h ▸ hs
      | 2 => fun _ h => Option.some_injective _ h ▸ ht
  · exact fun
      | 0 => fun _ => hG.comp_eq
      | 1 => fun _ => congrArg k.comp hk₁
      | 2 => fun _ => congrArg k.comp hk₂
  · intro H _ p' k' hk'
    obtain ⟨a, ⟨h1, h2, h3⟩, h4⟩ := hu₁ H p' (k' 1) (k' 2) (hk' 1 nofun) (hk' 2 nofun)
    obtain ⟨b, ⟨h5, h6⟩, h7⟩ :=
      hG.existsUnique H a (k' 0) ((hk' 0 nofun).trans (by rw [← h1]; rfl))
    refine ⟨b, ⟨by rw [← MonoidHom.comp_assoc, h5, h1], fun
      | 0 => h6
      | 1 => by rw [← MonoidHom.comp_assoc, h5, h2]
      | 2 => by rw [← MonoidHom.comp_assoc, h5, h3]⟩, fun c hc => h7 c ⟨?_, hc.2 0⟩⟩
    exact h4 _ ⟨hc.1, hc.2 1, hc.2 2⟩

/-- The group of a closed tree is that of a node with three trees. -/
theorem ClosedCode.IsGroup.isNodeGroup {A B C : Gluing} {s t r : Code} {G : Type u} [Group G]
    (h : (⟨.node A s B t, C, r⟩ : ClosedCode).IsGroup G) :
    ∃ p : PantsGroup →* G, IsNodeGroup ![C, A, B] ![some r, some s, some t] G p := by
  obtain ⟨W, R, _, _, q, g, k, l, hW, hR, hl, hu⟩ := h
  exact (hW.exists_isNodeGroup hR ⟨hl, hu⟩).imp fun _ h => h.2

section Partial

variable {A : Fin 3 → Gluing} {S : Fin 3 → Type u} [∀ i, Group (S i)] {f : ∀ i, Lattice →* S i}
  {D : Set (Fin 3)} {G : Type u} [Group G] {p : PantsGroup →* G} {k : ∀ i, S i →* G}

variable (A f D p k) in
/-- The group `G` is the amalgam of the group of the pair of pants times the circle with the groups
`S i` for the tori `i` in `D`. -/
structure IsPartialNode : Prop where
  comp_eq : ∀ i ∈ D, (k i).comp (f i) = (p.comp (peripheral i)).comp (A i).hom
  eq_one : ∀ i ∉ D, k i = 1
  existsUnique : ∀ (H : Type u) [Group H] (p' : PantsGroup →* H) (k' : ∀ i, S i →* H),
    (∀ i ∈ D, (k' i).comp (f i) = (p'.comp (peripheral i)).comp (A i).hom) →
      (∀ i ∉ D, k' i = 1) → ∃! h : G →* H, h.comp p = p' ∧ ∀ i, h.comp (k i) = k' i

variable (A f D) in
/-- The amalgams exist. -/
theorem exists_isPartialNode : ∃ (G : Type u) (_ : Group G) (p : PantsGroup →* G)
    (k : ∀ i, S i →* G), IsPartialNode A f D p k := by
  let M : Option (Fin 3) → Type u := fun | none => ULift.{u} PantsGroup | some i => S i
  let _ : ∀ i, Group (M i) := fun
    | none => inferInstanceAs (Group (ULift.{u} PantsGroup))
    | some i => inferInstanceAs (Group (S i))
  let p₀ : PantsGroup →* Monoid.CoprodI M :=
    (Monoid.CoprodI.of (M := M) (i := none)).comp
      ((MulEquiv.ulift (α := PantsGroup)).symm : PantsGroup ≃* ULift.{u} PantsGroup).toMonoidHom
  let k₀ (i) : S i →* Monoid.CoprodI M := Monoid.CoprodI.of (M := M) (i := some i)
  let R : Set (Monoid.CoprodI M) :=
    {x | (∃ i ∈ D, ∃ v, x = k₀ i (f i v) * (p₀ (peripheral i ((A i).hom v)))⁻¹) ∨
      ∃ i ∉ D, ∃ y, x = k₀ i y}
  let q := QuotientGroup.mk' (Subgroup.normalClosure R)
  have hq {x} (hx : x ∈ R) : q x = 1 :=
    (QuotientGroup.eq_one_iff x).2 (Subgroup.subset_normalClosure hx)
  refine ⟨Monoid.CoprodI M ⧸ Subgroup.normalClosure R, inferInstance, q.comp p₀,
    fun i => q.comp (k₀ i), fun i hi => MonoidHom.ext fun v => ?_,
    fun i hi => MonoidHom.ext fun y => hq (.inr ⟨i, hi, y, rfl⟩), fun H _ p' k' h1 h2 => ?_⟩
  · have h1 := hq (.inl ⟨i, hi, v, rfl⟩)
    rwa [map_mul, map_inv, mul_inv_eq_one] at h1
  · let F : Monoid.CoprodI M →* H := Monoid.CoprodI.lift fun
      | none => p'.comp (MulEquiv.ulift (α := PantsGroup)).toMonoidHom | some i => k' i
    have hF1 (x) : F (p₀ x) = p' x := Monoid.CoprodI.lift_of _ _
    have hF2 (i y) : F (k₀ i y) = k' i y := Monoid.CoprodI.lift_of _ _
    have hF : Subgroup.normalClosure R ≤ F.ker := by
      refine Subgroup.normalClosure_le_normal ?_
      rintro _ (⟨i, hi, v, rfl⟩ | ⟨i, hi, y, rfl⟩)
      · have h3 := DFunLike.congr_fun (h1 i hi) v
        rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, hF1, hF2, mul_inv_eq_one]
        exact h3
      · rw [SetLike.mem_coe, MonoidHom.mem_ker, hF2, h2 i hi, MonoidHom.one_apply]
    refine ⟨QuotientGroup.lift _ F hF, ⟨MonoidHom.ext hF1, fun i => MonoidHom.ext (hF2 i)⟩,
      fun b hb => QuotientGroup.monoidHom_ext _ (Monoid.CoprodI.ext_hom _ _ fun
        | none => MonoidHom.ext fun x =>
          (DFunLike.congr_fun hb.1 x.down).trans (hF1 x.down).symm
        | some i => MonoidHom.ext fun y => (DFunLike.congr_fun (hb.2 i) y).trans (hF2 i y).symm)⟩

/-- If only solid tori are glued, the group is that of a filled piece. -/
theorem IsPartialNode.isFilled (h : IsPartialNode A f D p k)
    (hf : ∀ i ∈ D, Code.solid.IsGroup (S i) (f i)) :
    IsFilled D (fun i => (A i).meridian) p := by
  have hsurj (i) (hi : i ∈ D) : Surjective (f i) := fun x => by
    obtain ⟨e, he⟩ := hf i hi
    exact ⟨.ofAdd ![0, (e.symm x).toAdd], (he _).trans (e.apply_symm_apply x)⟩
  refine ⟨?_, le_antisymm ?_ ?_⟩
  · have hr (i) (y : S i) : k i y ∈ p.range := by
      by_cases hi : i ∈ D
      · obtain ⟨v, rfl⟩ := hsurj i hi y
        exact ⟨_, (DFunLike.congr_fun (h.comp_eq i hi) v).symm⟩
      · rw [h.eq_one i hi]
        exact one_mem _
    obtain ⟨a, ⟨h1, h2⟩, -⟩ := h.existsUnique p.range p.rangeRestrict
      (fun i => (k i).codRestrict p.range (hr i))
      (fun i hi => MonoidHom.ext fun v => Subtype.ext (DFunLike.congr_fun (h.comp_eq i hi) v))
      fun i hi => MonoidHom.ext fun v => Subtype.ext (DFunLike.congr_fun (h.eq_one i hi) v)
    have h3 : p.range.subtype.comp a = MonoidHom.id G :=
      (h.existsUnique G p k h.comp_eq h.eq_one).unique
        ⟨by rw [MonoidHom.comp_assoc, h1]; rfl, fun i => by rw [MonoidHom.comp_assoc, h2]; rfl⟩
        ⟨rfl, fun _ => rfl⟩
    intro x
    obtain ⟨y, hy⟩ := (a x).2
    exact ⟨y, hy.trans (DFunLike.congr_fun h3 x)⟩
  · set N := Subgroup.normalClosure {x | ∃ j ∈ D, x = peripheral j (A j).meridian}
    let q : PantsGroup →* ULift.{u} (PantsGroup ⧸ N) :=
      (MulEquiv.ulift (α := PantsGroup ⧸ N)).symm.toMonoidHom.comp (QuotientGroup.mk' N)
    have hq (x) : q x = 1 ↔ x ∈ N := by
      rw [← QuotientGroup.eq_one_iff x]
      exact ULift.ext_iff
    have hκ (i) : ∃ κ : S i →* ULift.{u} (PantsGroup ⧸ N),
        (i ∈ D → κ.comp (f i) = (q.comp (peripheral i)).comp (A i).hom) ∧ (i ∉ D → κ = 1) := by
      by_cases hi : i ∈ D
      · refine ⟨(f i).liftOfRightInverse _ (rightInverse_surjInv (hsurj i hi))
          ⟨(q.comp (peripheral i)).comp (A i).hom, fun v hv => ?_⟩,
          fun _ => (f i).liftOfRightInverse_comp _ _ _, fun h => absurd hi h⟩
        obtain ⟨e, he⟩ := hf i hi
        have h1 : v.toAdd 1 = 0 := e.injective (((he v).symm.trans hv).trans (map_one e).symm)
        have h2 : v = .ofAdd ![1, 0] ^ v.toAdd 0 := by
          ext j
          fin_cases j <;> simp [h1]
        have h3 : q (peripheral i (A i).meridian) = 1 :=
          (hq _).2 (Subgroup.subset_normalClosure ⟨i, hi, rfl⟩)
        rw [MonoidHom.mem_ker, h2, map_zpow]
        exact (congrArg (· ^ _) h3).trans (one_zpow _)
      · exact ⟨1, fun h => absurd h hi, fun _ => rfl⟩
    choose κ hκ hκ' using hκ
    obtain ⟨a, ⟨h1, -⟩, -⟩ := h.existsUnique _ q κ hκ hκ'
    intro x hx
    rw [← hq, ← h1, MonoidHom.comp_apply, MonoidHom.mem_ker.1 hx, map_one]
  · refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨e, he⟩ := hf i hi
    have h1 := DFunLike.congr_fun (h.comp_eq i hi) (.ofAdd ![1, 0])
    have h2 : f i (.ofAdd ![1, 0]) = 1 := (he _).trans (map_one e)
    rw [MonoidHom.comp_apply, h2, map_one] at h1
    exact h1.symm

/-- Adding one tree is an amalgam. -/
theorem IsPartialNode.exists_isAmalgam {i : Fin 3} (h : IsPartialNode A f (insert i D) p k)
    (hi : i ∉ D) {G₀ : Type u} [Group G₀] {p₀ : PantsGroup →* G₀} {k₀ : ∀ i, S i →* G₀}
    (h₀ : IsPartialNode A f D p₀ k₀) : ∃ κ : G₀ →* G, κ.comp p₀ = p ∧
      IsAmalgam ((p₀.comp (peripheral i)).comp (A i).hom) (f i) κ (k i) := by
  classical
  obtain ⟨κ, ⟨h1, h2⟩, -⟩ := h₀.existsUnique G p (Function.update k i 1) (fun j hj => by
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
    exact h.comp_eq j (Set.mem_insert_of_mem _ hj)) fun j hj => by
      rcases eq_or_ne j i with rfl | hji
      · exact Function.update_self ..
      · rw [Function.update_of_ne hji]
        exact h.eq_one j fun h => h.elim hji hj
  refine ⟨κ, h1, (h.comp_eq i (Set.mem_insert _ _)).trans (by rw [← h1]; rfl),
    fun H _ k' l' hl => ?_⟩
  have hk (j) (hj : j ≠ i) : κ.comp (k₀ j) = k j := (h2 j).trans (Function.update_of_ne hj ..)
  have hu (j) (hj : j ≠ i) : Function.update (fun j => k'.comp (k₀ j)) i l' j = k'.comp (k₀ j) :=
    Function.update_of_ne hj ..
  have hui : Function.update (fun j => k'.comp (k₀ j)) i l' i = l' := Function.update_self ..
  obtain ⟨a, ⟨h3, h4⟩, h5⟩ := h.existsUnique H (k'.comp p₀)
    (Function.update (fun j => k'.comp (k₀ j)) i l') (fun j hj => by
      rcases eq_or_ne j i with rfl | hji
      · rw [hui, hl]
        rfl
      · rw [hu j hji]
        exact congrArg k'.comp (h₀.comp_eq j (hj.resolve_left hji))) fun j hj => by
      rw [hu j fun h => hj (.inl h), h₀.eq_one j fun h => hj (.inr h)]
      exact MonoidHom.comp_one k'
  refine ⟨a, ⟨?_, (h4 i).trans hui⟩, fun b hb => h5 b ⟨?_, fun j => ?_⟩⟩
  · refine (h₀.existsUnique H (k'.comp p₀) (fun j => k'.comp (k₀ j))
      (fun j hj => congrArg k'.comp (h₀.comp_eq j hj)) fun j hj => by
        rw [h₀.eq_one j hj, MonoidHom.comp_one]).unique ⟨?_, fun j => ?_⟩ ⟨rfl, fun _ => rfl⟩
    · rw [MonoidHom.comp_assoc, h1, h3]
    · rcases eq_or_ne j i with rfl | hji
      · rw [h₀.eq_one j hi, MonoidHom.comp_one, MonoidHom.comp_one]
      · rw [MonoidHom.comp_assoc, hk j hji, h4, hu j hji]
  · rw [← h1, ← MonoidHom.comp_assoc, hb.1]
  · rcases eq_or_ne j i with rfl | hji
    · rw [hui, hb.2]
    · rw [hu j hji, ← hk j hji, ← MonoidHom.comp_assoc, hb.1]

end Partial

/-- **The group of a node** is obtained from that of the filled pair of pants times the circle by
amalgamation with the groups of those trees that have a node, one after the other. -/
theorem IsNodeGroup.induction {A : Fin 3 → Gluing} {c : Fin 3 → Option Code} {G : Type u} [Group G]
    {p : PantsGroup →* G} (h : IsNodeGroup A c G p)
    {motive : ∀ (W : Type u) [Group W], (PantsGroup →* W) → Prop}
    (filled : ∀ (W : Type u) [Group W] (p : PantsGroup →* W),
      IsFilled (solidSlots c) (fun i => (A i).meridian) p → motive W p)
    (attach : ∀ (i : Fin 3) (s : Code), c i = some s → s ≠ .solid →
      ∀ (W S W' : Type u) [Group W] [Group S] [Group W'] (p : PantsGroup →* W) (f : Lattice →* S)
        (k : W →* W') (l : S →* W'), motive W p → s.IsGroup S f →
          IsAmalgam ((p.comp (peripheral i)).comp (A i).hom) f k l → motive W' (k.comp p)) :
    motive G p := by
  obtain ⟨S, _, f, k, hS, hc, hk, hu⟩ := h
  let D : Set (Fin 3) := {i | c i ≠ none}
  have hF : solidSlots c ⊆ D := fun i hi h => Option.some_ne_none _ (hi.symm.trans h)
  have key : ∀ (W : Type u) [Group W] (p : PantsGroup →* W) (k : ∀ i, S i →* W),
      IsPartialNode A f (D \ solidSlots c ∪ solidSlots c) p k → motive W p := by
    refine Set.Finite.induction_on_subset (motive := fun E _ => ∀ (W : Type u) [Group W]
      (p : PantsGroup →* W) (k : ∀ i, S i →* W), IsPartialNode A f (E ∪ solidSlots c) p k →
        motive W p) _ (Set.toFinite _) (fun W _ p k h => ?_) fun {i E} hi hE hiE ih W _ p k h => ?_
    · rw [Set.empty_union] at h
      exact filled W p (h.isFilled fun i hi => hc i _ hi)
    · obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 hi.1
      obtain ⟨W₀, _, p₀, k₀, h₀⟩ := exists_isPartialNode A f (E ∪ solidSlots c)
      rw [Set.insert_union] at h
      obtain ⟨κ, rfl, hκ⟩ := h.exists_isAmalgam (fun h => h.elim hiE hi.2) h₀
      exact attach i s hs (fun h => hi.2 (hs.trans (congrArg some h))) W₀ (S i) W p₀ (f i) κ (k i)
        (ih W₀ p₀ k₀ h₀) (hc i s hs) hκ
  rw [Set.sdiff_union_of_subset hF] at key
  refine key G p k
    ⟨hk, fun i hi => MonoidHom.ext fun x => ?_, fun H _ p' k' hk' _ => hu H p' k' hk'⟩
  have := hS i (not_not.1 hi)
  rw [Subsingleton.elim x 1, map_one, map_one]

end FurtherProofs.GraphManifold
