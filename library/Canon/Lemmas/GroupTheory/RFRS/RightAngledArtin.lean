import Canon.GroupTheory.RightAngledArtinGroup
import Canon.Lemmas.GroupTheory.RFRS.Chain
import Canon.Lemmas.GroupTheory.RightAngledArtinGroup.Words

/-!
# Right-angled Artin groups are RFRS

The right-angled Artin group of a graph on `V` embeds in a right-angled Coxeter group on two
copies `r`, `s` of `V` by sending `v` to `s v * r v` (Davis and Januszkiewicz). Colouring both
copies of `v` by `v` is proper, and the image is in the even subgroup, so it inherits the chain.

## Main results

* `SimpleGraph.RightAngledArtinGroup.exists_coxeter_embedding`
* `SimpleGraph.RightAngledArtinGroup.hasRationalChain`
* `Group.HasRationalChain.exists_normal_of_hom`: a group with a finite-index subgroup embedded in
  such a group has a normal finite-index subgroup with a rational chain.
-/

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- The graph on two copies of the vertices: the second copy is complete, two vertices of the
first are adjacent as in the graph, and the copies of different vertices are adjacent across. -/
def doubledGraph : SimpleGraph (V ⊕ V) :=
  SimpleGraph.fromRel fun p q =>
    match p, q with
    | .inl u, .inl v => G.Adj u v
    | .inl u, .inr v => u ≠ v
    | .inr u, .inl v => u ≠ v
    | .inr u, .inr v => u ≠ v

theorem doubledGraph_colour {p q : V ⊕ V} (h : G.doubledGraph.Adj p q) :
    Sum.elim id id p ≠ Sum.elim id id q := by
  obtain ⟨-, h | h⟩ := h <;> rcases p with u | u <;> rcases q with v | v <;>
    simp only [Sum.elim_inl, Sum.elim_inr, id]
  exacts [h.ne, h, h, h, h.ne.symm, h.symm, h.symm, h.symm]

namespace RightAngledArtinGroup

open Classical in
/-- The value of the generator, or of its inverse, selected by a parity. -/
noncomputable def signedGenerator (v : V) (m : ZMod 2) : G.RightAngledArtinGroup :=
  if m = 0 then G.artinGenerator v else (G.artinGenerator v)⁻¹

open Classical in
/-- One Coxeter generator acting on the pairs of an element of the Artin group and a parity at
each vertex. -/
noncomputable def coxeterStep :
    V ⊕ V → G.RightAngledArtinGroup × (V → ZMod 2) → G.RightAngledArtinGroup × (V → ZMod 2)
  | .inl v, (g, e) => (signedGenerator G v (e v) * g, e + Pi.single v 1)
  | .inr v, (g, e) => (g, e + Pi.single v 1)

theorem coxeterStep_coxeterStep (p : V ⊕ V) (x : G.RightAngledArtinGroup × (V → ZMod 2)) :
    coxeterStep G p (coxeterStep G p x) = x := by
  classical
  obtain ⟨g, e⟩ := x
  have h2 : ∀ v, e + Pi.single v 1 + Pi.single v (1 : ZMod 2) = e := fun v => by
    rw [add_assoc, ← Pi.single_add, show (1 + 1 : ZMod 2) = 0 from rfl, Pi.single_zero, add_zero]
  rcases p with v | v <;> simp only [coxeterStep, h2, Prod.mk.injEq, and_true]
  simp only [Pi.add_apply, Pi.single_eq_same, signedGenerator, ← mul_assoc]
  obtain h | h := (by decide : ∀ m : ZMod 2, m = 0 ∨ m = 1) (e v) <;>
    simp [h, show (1 + 1 : ZMod 2) = 0 from rfl]

theorem coxeterStep_comm {p q : V ⊕ V} (h : G.doubledGraph.Adj p q)
    (x : G.RightAngledArtinGroup × (V → ZMod 2)) :
    coxeterStep G p (coxeterStep G q x) = coxeterStep G q (coxeterStep G p x) := by
  classical
  obtain ⟨g, e⟩ := x
  have hne := G.doubledGraph_colour h
  rcases p with u | u <;> rcases q with v | v <;> simp only [Sum.elim_inl, Sum.elim_inr, id] at hne <;>
    simp only [coxeterStep, Pi.add_apply, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne.symm,
      add_zero, Prod.mk.injEq, add_right_comm, and_true]
  have hadj : G.Adj u v := by
    obtain ⟨-, h | h⟩ := h
    exacts [h, h.symm]
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  have hc := commute_artinGenerator G hadj
  unfold signedGenerator
  split_ifs
  exacts [hc.eq, hc.inv_right.eq, hc.inv_left.eq, hc.inv_inv.eq]

/-- The Coxeter group of the doubled graph contains the Artin group in its even subgroup, and acts
so that this is detected at one point. -/
theorem exists_coxeter_embedding : ∃ f : G.RightAngledArtinGroup →*
    G.doubledGraph.evenSubgroup (Sum.elim id id), Function.Injective f := by
  classical
  set cs := G.doubledGraph.coxeterMatrix.toCoxeterSystem
  have hrel : ∀ r ∈ G.edgeCommutators,
      FreeGroup.lift (fun v => cs.simple (.inr v) * cs.simple (.inl v)) r = 1 := by
    rintro r ⟨u, v, huv, rfl⟩
    have hadj : ∀ p q, Sum.elim id id p = u → Sum.elim id id q = v →
        G.doubledGraph.Adj p q := by
      intro p q hp hq
      refine ⟨fun h => huv.ne (by rw [← hp, ← hq, h]), Or.inl ?_⟩
      rcases p with p | p <;> rcases q with q | q <;> simp only [Sum.elim_inl, Sum.elim_inr, id] at hp hq
        <;> subst hp hq
      exacts [huv, huv.ne, huv.ne, huv.ne]
    have hc := ((G.doubledGraph.commute_simple (hadj (.inr u) (.inr v) rfl rfl)).mul_right
      (G.doubledGraph.commute_simple (hadj (.inr u) (.inl v) rfl rfl))).mul_left
      ((G.doubledGraph.commute_simple (hadj (.inl u) (.inr v) rfl rfl)).mul_right
      (G.doubledGraph.commute_simple (hadj (.inl u) (.inl v) rfl rfl)))
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [hc.eq, mul_inv_cancel_right, mul_inv_cancel]
  let f : G.RightAngledArtinGroup →* G.doubledGraph.coxeterMatrix.Group :=
    PresentedGroup.toGroup hrel
  have hf : ∀ v, f (G.artinGenerator v) = cs.simple (.inr v) * cs.simple (.inl v) :=
    fun v => PresentedGroup.toGroup.of hrel
  let act : G.doubledGraph.coxeterMatrix.Group →*
      Equiv.Perm (G.RightAngledArtinGroup × (V → ZMod 2)) :=
    G.doubledGraph.coxeterLift
      (fun p => Function.Involutive.toPerm _ (coxeterStep_coxeterStep G p))
      (fun p => Equiv.ext (coxeterStep_coxeterStep G p))
      fun _ _ h => Equiv.ext (coxeterStep_comm G h)
  have hact : ∀ p x, act (cs.simple p) x = coxeterStep G p x := by
    intro p x
    erw [coxeterLift_simple]
    rfl
  have key : ∀ x : G.RightAngledArtinGroup,
      (∀ g, act (f x) (g, 0) = (x * g, 0)) ∧
        f x ∈ G.doubledGraph.evenSubgroup (Sum.elim id id) := by
    intro x
    have hgen : Subgroup.closure (Set.range G.artinGenerator) = ⊤ :=
      PresentedGroup.closure_range_of _
    have hx : x ∈ Subgroup.closure (Set.range G.artinGenerator) := by
      rw [hgen]; exact Subgroup.mem_top x
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨v, rfl⟩ := hx
      refine ⟨fun g => ?_, ?_⟩
      · rw [hf, map_mul, Equiv.Perm.mul_apply, hact, hact]
        have : Pi.single (M := fun _ : V => ZMod 2) v 1 + Pi.single v 1 = 0 := by
          rw [← Pi.single_add, show (1 + 1 : ZMod 2) = 0 from rfl, Pi.single_zero]
        simp [coxeterStep, signedGenerator, this]
      · rw [hf, mem_evenSubgroup]
        intro k
        rw [map_mul, colourSign, coxeterLift_simple, coxeterLift_simple]
        exact Int.units_mul_self _
    | one => exact ⟨fun g => by simp, by simp⟩
    | mul a b _ _ iha ihb =>
      refine ⟨fun g => ?_, by rw [map_mul]; exact mul_mem iha.2 ihb.2⟩
      rw [map_mul, map_mul, Equiv.Perm.mul_apply, ihb.1, iha.1, mul_assoc]
    | inv a _ ih =>
      refine ⟨fun g => ?_, by rw [map_inv]; exact inv_mem ih.2⟩
      rw [map_inv, map_inv, Equiv.Perm.inv_eq_iff_eq, ih.1, mul_inv_cancel_left]
  refine ⟨f.codRestrict _ fun x => (key x).2, fun a b h => ?_⟩
  have h' : f a = f b := congrArg Subtype.val h
  have := (key a).1 1
  rw [h', (key b).1 1] at this
  simpa using (congrArg Prod.fst this).symm

/-- A finitely generated right-angled Artin group has a rational chain: it is RFRS. -/
theorem hasRationalChain [Finite V] : Group.HasRationalChain G.RightAngledArtinGroup :=
  let ⟨_, hf⟩ := exists_coxeter_embedding G
  (G.doubledGraph.hasRationalChain_evenSubgroup _ fun _ _ h => G.doubledGraph_colour h).of_injective
    hf

end RightAngledArtinGroup

end SimpleGraph

/-- A group with a finite-index subgroup that embeds in a group with a rational chain has a normal
finite-index subgroup with such a chain. -/
theorem Group.HasRationalChain.exists_normal_of_hom {Γ A : Type*} [Group Γ] [Group A]
    (hA : Group.HasRationalChain A) {H : Subgroup Γ} [H.FiniteIndex] {f : H →* A}
    (hf : Function.Injective f) :
    ∃ K : Subgroup Γ, K ≤ H ∧ K.Normal ∧ K.FiniteIndex ∧ Group.HasRationalChain K :=
  ⟨H.normalCore, H.normalCore_le, inferInstance, inferInstance,
    hA.of_injective (f := f.comp (Subgroup.inclusion H.normalCore_le))
      (hf.comp (Subgroup.inclusion_injective _))⟩
