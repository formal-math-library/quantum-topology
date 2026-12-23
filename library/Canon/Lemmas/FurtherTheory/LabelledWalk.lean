/-
The rank of the group of the closed walks in a labelled graph.
-/
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Logic.Equiv.Fintype

/-!
# The group of a labelled graph

Let the edges of a finite graph be labelled by letters so that no two edges with one letter begin,
or end, at one vertex.  The words of the closed walks at a vertex form a subgroup of the free group.
When it is free of rank `n`, the component of the vertex has `n - 1` edges more than vertices.

Route: Stallings' theorem that such a graph has the subgroup for its fundamental group.  Departure:
instead of a spanning tree, the homomorphisms to the group of order two are counted.  A weight of
two values on the edges gives a homomorphism and, along chosen walks, a value at every other vertex;
and these determine it.

## Main definitions

* `FurtherTheory.LabelledWalk`: the words of the walks.
* `FurtherTheory.LabelledWalk.loops`: the group of the closed walks at a vertex.

## Main results

* `FurtherTheory.LabelledWalk.ncard_edges_add_one`
-/

open Function Set

namespace FurtherTheory

variable {V E ι : Type*}

/-- The words of the walks in the graph whose edge `e` runs from `src e` to `tgt e` and has the
letter `lab e`. -/
inductive LabelledWalk (src tgt : E → V) (lab : E → ι) : V → V → FreeGroup ι → Prop
  | refl (v) : LabelledWalk src tgt lab v v 1
  | edge (e) : LabelledWalk src tgt lab (src e) (tgt e) (FreeGroup.of (lab e))
  | symm {v w g} : LabelledWalk src tgt lab v w g → LabelledWalk src tgt lab w v g⁻¹
  | trans {u v w g h} : LabelledWalk src tgt lab u v g → LabelledWalk src tgt lab v w h →
      LabelledWalk src tgt lab u w (g * h)

namespace LabelledWalk

variable {src tgt : E → V} {lab : E → ι}

variable (src tgt lab) in
/-- The words of the closed walks at a vertex. -/
def loops (v : V) : Subgroup (FreeGroup ι) where
  carrier := {g | LabelledWalk src tgt lab v v g}
  mul_mem' := .trans
  one_mem' := .refl v
  inv_mem' := .symm

/-- A vertex at the end of a walk is at its beginning or on an edge. -/
theorem eq_or_mem_range {u v : V} {g : FreeGroup ι} (h : LabelledWalk src tgt lab u v g) :
    v = u ∨ u ∈ range src ∪ range tgt ∧ v ∈ range src ∪ range tgt := by
  induction h with
  | refl v => exact Or.inl rfl
  | edge e => exact Or.inr ⟨Or.inl ⟨e, rfl⟩, Or.inr ⟨e, rfl⟩⟩
  | symm _ ih => exact ih.imp Eq.symm And.symm
  | trans _ _ ih ih' =>
    rcases ih with rfl | ih
    · exact ih'
    · exact ih'.elim (fun h => Or.inr (h ▸ ih)) fun h => Or.inr ⟨ih.1, h.2⟩

/-- When no two edges with one letter begin, or end, at one vertex, weights of the edges add up
along walks to a function of the end and the word. -/
theorem exists_weight [Finite E] (hs : ∀ e e', lab e = lab e' → src e = src e' → e = e')
    (ht : ∀ e e', lab e = lab e' → tgt e = tgt e' → e = e') {A : Type*} [Group A] [Finite A]
    (w : E → A) : ∃ W : V → FreeGroup ι → A, (∀ v, W v 1 = 1) ∧
      (∀ e, W (tgt e) (FreeGroup.of (lab e)) = w e) ∧
      (∀ {u v g}, LabelledWalk src tgt lab u v g → W u g⁻¹ = (W v g)⁻¹) ∧
      ∀ {u v x g h}, LabelledWalk src tgt lab u v g → LabelledWalk src tgt lab v x h →
        W x (g * h) = W v g * W x h := by
  have hσ : ∀ i, ∃ σ : Equiv.Perm (V × A), ∀ b : {e // lab e = i} × A,
      σ (tgt b.1, b.2) = (src b.1, w b.1 * b.2) := fun i => by
    refine Equiv.Perm.exists_extending_pair _ _ (fun b b' h => ?_) fun b b' h => ?_
    · obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      exact Prod.ext (Subtype.ext (ht _ _ (b.1.2.trans b'.1.2.symm) h₁)) h₂
    · obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      have e := Subtype.ext (hs _ _ (b.1.2.trans b'.1.2.symm) h₁)
      exact Prod.ext e (mul_left_cancel (e ▸ h₂))
  choose σ hσ using hσ
  let ρ := FreeGroup.lift σ
  have key : ∀ {u v g}, LabelledWalk src tgt lab u v g → ∃ c, ∀ a, ρ g (v, a) = (u, c * a) := by
    intro u v g h
    induction h with
    | refl v => exact ⟨1, fun a => by simp⟩
    | edge e => exact ⟨w e, fun a => by simpa [ρ] using hσ (lab e) (⟨e, rfl⟩, a)⟩
    | @symm v w g _ ih =>
      obtain ⟨c, hc⟩ := ih
      exact ⟨c⁻¹, fun a => by rw [map_inv, Equiv.Perm.inv_eq_iff_eq, hc, mul_inv_cancel_left]⟩
    | trans _ _ ih ih' =>
      obtain ⟨c, hc⟩ := ih
      obtain ⟨d, hd⟩ := ih'
      exact ⟨c * d, fun a => by rw [map_mul, Equiv.Perm.mul_apply, hd, hc, mul_assoc]⟩
  have hval : ∀ {u v g}, LabelledWalk src tgt lab u v g → ∀ a,
      ρ g (v, a) = (u, (ρ g (v, 1)).2 * a) := fun h a => by
    obtain ⟨c, hc⟩ := key h
    rw [hc, hc, mul_one]
  refine ⟨fun v g => (ρ g (v, 1)).2, fun v => by simp, fun e => ?_, fun {u v g} h => ?_,
    fun {u v x g h} h₁ h₂ => ?_⟩
  · simpa [ρ] using congrArg Prod.snd (hσ (lab e) (⟨e, rfl⟩, 1))
  · refine eq_inv_of_mul_eq_one_right ?_
    have := hval h (ρ g⁻¹ (u, 1)).2
    have h' := hval h.symm 1
    rw [mul_one] at h'
    rw [← h', ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one] at this
    exact (congrArg Prod.snd this).symm
  · have h := hval h₂ 1
    rw [mul_one] at h
    show (ρ (g * _) (x, 1)).2 = _
    rw [map_mul, Equiv.Perm.mul_apply, h, hval h₁]

/-- **When the closed walks at a vertex have a free group of rank `n`, the component of the vertex
has `n - 1` edges more than vertices.** -/
theorem ncard_edges_add_one [Finite E]
    (hs : ∀ e e', lab e = lab e' → src e = src e' → e = e')
    (ht : ∀ e e', lab e = lab e' → tgt e = tgt e' → e = e') {v₀ : V} {n : ℕ}
    (φ : loops src tgt lab v₀ ≃* FreeGroup (Fin n)) :
    {e | ∃ g, LabelledWalk src tgt lab v₀ (src e) g}.ncard + 1 =
      {v | ∃ g, LabelledWalk src tgt lab v₀ v g}.ncard + n := by
  classical
  obtain ⟨A, _, _, hA⟩ : ∃ (A : Type) (_ : Group A) (_ : Finite A), Nat.card A = 2 :=
    ⟨Multiplicative (ZMod 2), inferInstance, inferInstanceAs (Finite (ZMod 2)), Nat.card_zmod 2⟩
  let Q := {v | ∃ g, LabelledWalk src tgt lab v₀ v g}
  let Q' := {e | ∃ g, LabelledWalk src tgt lab v₀ (src e) g}
  have hQf : Q.Finite := (((finite_range src).union (finite_range tgt)).insert v₀).subset
    fun v ⟨_, h⟩ => h.eq_or_mem_range.imp id And.right
  have := (hQf.subset (sdiff_subset (t := {v₀}))).to_subtype
  -- the chosen walks
  obtain ⟨p, hp₀, hp⟩ : ∃ p : V → FreeGroup ι, p v₀ = 1 ∧
      ∀ v ∈ Q, LabelledWalk src tgt lab v₀ v (p v) := by
    choose! p hp using fun v (h : v ∈ Q) => h
    refine ⟨update p v₀ 1, update_self .., fun v hv => ?_⟩
    by_cases h : v = v₀
    · rw [h, update_self]
      exact .refl v₀
    · rw [update_of_ne h]
      exact hp v hv
  have hsrc : ∀ e : Q', src e ∈ Q := fun e => e.2
  have htgt : ∀ e : Q', tgt e ∈ Q := fun e => ⟨_, (hp _ (hsrc e)).trans (.edge _)⟩
  choose W hW₁ hWe hWi hWm using fun w : Q' → A =>
    exists_weight hs ht fun e => if h : e ∈ Q' then w ⟨e, h⟩ else 1
  let T : (Q' → A) → (loops src tgt lab v₀ →* A) × (↥(Q \ {v₀}) → A) := fun w =>
    (MonoidHom.mk' (fun g => W w v₀ g) fun g h => hWm w g.2 h.2, fun v => W w v (p v))
  -- the loop of an edge
  let l : Q' → FreeGroup ι := fun e => p (src e) * FreeGroup.of (lab e) * (p (tgt e))⁻¹
  have hl : ∀ e, l e ∈ loops src tgt lab v₀ := fun e =>
    ((hp _ (hsrc e)).trans (.edge _)).trans (hp _ (htgt e)).symm
  have hWl : ∀ w e, W w v₀ (l e) =
      W w (src e) (p (src e)) * w e * (W w (tgt e) (p (tgt e)))⁻¹ := fun w e => by
    rw [hWm w ((hp _ (hsrc e)).trans (.edge _)) (hp _ (htgt e)).symm,
      hWm w (hp _ (hsrc e)) (.edge _), hWe, hWi w (hp _ (htgt e)), dif_pos e.2]
  have hT : Bijective T := by
    refine ⟨fun w w' h => funext fun e => ?_, fun ⟨f, c⟩ => ?_⟩
    · obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      have hv : ∀ v ∈ Q, W w v (p v) = W w' v (p v) := fun v hv => by
        by_cases h₀ : v = v₀
        · rw [h₀, hp₀, hW₁, hW₁]
        · exact congrFun h₂ ⟨v, hv, h₀⟩
      have he : W w v₀ (l e) = W w' v₀ (l e) := DFunLike.congr_fun h₁ ⟨l e, hl e⟩
      rw [hWl, hWl, hv _ (hsrc e), hv _ (htgt e)] at he
      exact mul_left_cancel (mul_right_cancel he)
    · let F : FreeGroup ι → A := fun g =>
        if h : g ∈ loops src tgt lab v₀ then f ⟨g, h⟩ else 1
      have hF : ∀ g (h : g ∈ loops src tgt lab v₀), F g = f ⟨g, h⟩ := fun g h => dif_pos h
      have hFm : ∀ {g h}, g ∈ loops src tgt lab v₀ → h ∈ loops src tgt lab v₀ →
          F (g * h) = F g * F h := fun {g h} hg hh => by
        rw [hF _ hg, hF _ hh, hF _ (mul_mem hg hh), ← map_mul]
        rfl
      let d : V → A := fun v => if h : v ∈ Q \ {v₀} then c ⟨v, h⟩ else 1
      have hd₀ : d v₀ = 1 := dif_neg fun h => h.2 rfl
      let w : Q' → A := fun e => (d (src e))⁻¹ * F (l e) * d (tgt e)
      have hmem : ∀ {u v g}, LabelledWalk src tgt lab u v g → u ∈ Q →
          v ∈ Q ∧ p u * g * (p v)⁻¹ ∈ loops src tgt lab v₀ := fun h hu => by
        have hv : _ ∈ Q := ⟨_, (hp _ hu).trans h⟩
        exact ⟨hv, ((hp _ hu).trans h).trans (hp _ hv).symm⟩
      have key : ∀ {u v g}, LabelledWalk src tgt lab u v g → u ∈ Q →
          W w v g = (d u)⁻¹ * F (p u * g * (p v)⁻¹) * d v := by
        intro u v g h
        induction h with
        | refl v =>
          intro _
          rw [hW₁, mul_one, mul_inv_cancel, hF 1 (one_mem _), show f ⟨1, _⟩ = 1 from map_one f]
          simp
        | edge e =>
          intro he
          rw [hWe, dif_pos (show e ∈ Q' from he)]
        | symm h ih =>
          intro hu
          obtain ⟨hv, hg⟩ := hmem h.symm hu
          have hg' := (hmem h hv).2
          rw [hWi w h, ih hv, mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc, hF _ hg, hF _ hg',
            ← map_inv]
          congr 3
          refine Subtype.ext ?_
          simp [mul_assoc]
        | @trans u v x g h₀ h h' ih ih' =>
          intro hu
          obtain ⟨hv, hg⟩ := hmem h hu
          rw [hWm w h h', ih hu, ih' hv, show p u * (g * h₀) * (p x)⁻¹ =
            p u * g * (p v)⁻¹ * (p v * h₀ * (p x)⁻¹) by simp [mul_assoc],
            hFm hg (hmem h' hv).2]
          generalize F (p u * g * (p v)⁻¹) = a, F (p v * h₀ * (p x)⁻¹) = b
          simp [mul_assoc]
      refine ⟨w, Prod.ext (MonoidHom.ext fun g => ?_) (funext fun v => ?_)⟩
      · show W w v₀ g = f g
        rw [key g.2 ⟨1, .refl v₀⟩, hp₀, hd₀]
        simp [hF g.1 g.2]
      · show W w v (p v) = c v
        rw [key (hp _ v.2.1) ⟨1, .refl v₀⟩, hp₀, hd₀, one_mul, mul_inv_cancel, hF 1 (one_mem _),
          show f ⟨1, _⟩ = 1 from map_one f, inv_one, one_mul, one_mul]
        exact dif_pos v.2
  -- counting
  have hQ := ncard_sdiff_singleton_add_one (s := Q) ⟨1, .refl v₀⟩ hQf
  have h := Nat.card_congr (Equiv.ofBijective T hT)
  rw [Nat.card_prod, Nat.card_congr (φ.monoidHomCongrLeftEquiv.trans FreeGroup.lift.symm),
    Nat.card_fun, Nat.card_fun, Nat.card_fun, hA, Nat.card_fin, ← pow_add, Nat.card_coe_set_eq,
    Nat.card_coe_set_eq] at h
  have := Nat.pow_right_injective le_rfl h
  show Q'.ncard + 1 = Q.ncard + n
  omega

end LabelledWalk

end FurtherTheory
