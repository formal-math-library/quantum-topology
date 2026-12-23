import Canon.Lemmas.FiniteTypeFoundations.Diagrams.ContractStruts
import Canon.Lemmas.LMO.SymmetrisedForest

/-!
# Closing up graphs

The legs of a graph are glued in pairs, so that a graph without legs is left and every circle
counts `δ`. Gluing some of the legs first and the others afterwards is gluing them at once, an edge
without vertices between two glued legs can be taken away, and two forks at glued legs cancel.

## Main definitions and results

* `FurtherNotions.GraphCoproduct.close`: closing up along a pairing of the legs.
* `FurtherNotions.GraphCoproduct.close_contract`: closing up in two steps.
* `FurtherNotions.GraphCoproduct.exists_close_union_eq_of_strut`: taking away an edge without vertices.
* `FurtherNotions.GraphCoproduct.close_union_eq_zero_of_vertex`: two legs of a symmetric element that
  are glued to one vertex leave nothing.
-/

noncomputable section

open Jacobi

namespace FurtherNotions.GraphCoproduct

variable {R : Type*} [CommRing R] (δ : R)

section Close

variable {L M : Type*} [DecidableEq L] [Fintype L] [DecidableEq M] [Fintype M]

/-- A map that pairs up all the legs. -/
def IsPairing (m : L → L) : Prop := ∀ l, m (m l) = l ∧ m l ≠ l

/-- Closing up an element: its legs are glued in pairs, and every circle counts `δ`. -/
def close (m : L → L) (hm : IsPairing m) : Space R L →ₗ[R] Space R Empty :=
  Space.relabelLegs R (LMO.noLegs m fun l => (hm l).2) ∘ₗ
    Space.contract R δ m fun l => (hm l).1

variable {δ}

omit [DecidableEq L] [Fintype L] [DecidableEq M] [Fintype M] in
/-- Renaming the legs of a pairing. -/
theorem IsPairing.of_equiv {m : L → L} (hm : IsPairing m) (e : L ≃ M) {m' : M → M}
    (h : ∀ l, m' (e l) = e (m l)) : IsPairing m' := fun x => by
  obtain ⟨l, rfl⟩ := e.surjective x
  rw [h, h, (hm l).1]
  exact ⟨rfl, fun h' => (hm l).2 (e.injective h')⟩

omit [DecidableEq L] [Fintype L] in
/-- The legs left alone by a partial gluing are paired up by the whole gluing. -/
theorem IsPairing.exists_restrict {m : L → L} (hm : IsPairing m) {m₁ : L → L}
    (h₁ : ∀ l, m₁ (m₁ l) = l) (h : ∀ l, m₁ l ≠ l → m l = m₁ l) :
    ∃ m₂ : {l // m₁ l = l} → {l // m₁ l = l}, IsPairing m₂ ∧ ∀ x, m x.1 = (m₂ x).1 := by
  have hfix : ∀ x : {l // m₁ l = l}, m₁ (m x.1) = m x.1 := fun x => by
    by_contra hx
    have h2 := congrArg m₁ ((hm x.1).1.symm.trans (h _ hx))
    rw [x.2, h₁] at h2
    exact (hm x.1).2 h2.symm
  exact ⟨fun x => ⟨m x.1, hfix x⟩, fun x => ⟨Subtype.ext (hm x.1).1,
    fun hx => (hm x.1).2 (congrArg Subtype.val hx)⟩, fun _ => rfl⟩

/-- Closing up does not depend on the names of the legs. -/
theorem close_relabelLegs (e : L ≃ M) {m : L → L} {m' : M → M} (hm : IsPairing m)
    (hm' : IsPairing m') (h : ∀ l, m' (e l) = e (m l)) (x : Space R L) :
    close δ m' hm' (Space.relabelLegs R e x) = close δ m hm x := by
  rw [close, LinearMap.comp_apply, Space.contract_relabelLegs R δ e (fun l => (hm l).1)
    (fun l => (hm' l).1) h, LMO.relabelLegs_relabelLegs, close, LinearMap.comp_apply]
  congr 2
  exact Subsingleton.elim _ _

/-- Closing up after gluing some of the legs is closing up at once. -/
theorem close_contract {m₁ : L → L} (h₁ : ∀ l, m₁ (m₁ l) = l) {m₂ : {l : L // m₁ l = l} → _}
    (h₂ : IsPairing m₂) {m : L → L} (hm : IsPairing m) (hm₁ : ∀ l, m₁ l ≠ l → m l = m₁ l)
    (hm₂ : ∀ x, m x.1 = (m₂ x).1) (x : Space R L) :
    close δ m₂ h₂ (Space.contract R δ m₁ h₁ x) = close δ m hm x := by
  obtain rfl : m = FiniteTypeFoundations.joinInv m₁ m₂ := funext fun l => by
    by_cases h : m₁ l = l
    · exact (hm₂ ⟨l, h⟩).trans (FiniteTypeFoundations.joinInv_of_fixed m₁ m₂ ⟨l, h⟩).symm
    · exact (hm₁ l h).trans (FiniteTypeFoundations.joinInv_of_ne m₁ m₂ h).symm
  rw [close, LinearMap.comp_apply, FiniteTypeFoundations.contract_contract δ h₁ fun x => (h₂ x).1,
    LMO.relabelLegs_relabelLegs, close, LinearMap.comp_apply]
  congr 2
  exact Subsingleton.elim _ _

section Struts

open FiniteTypeFoundations

variable {K : Type*} [DecidableEq K] [Fintype K] (e : K ↪ L)

omit [Fintype L] [DecidableEq K] in
/-- A gluing that glues the legs `e k` to first ends of struts. -/
theorem eq_strutMatching {J : L ⊕ (K ⊕ K) → L ⊕ (K ⊕ K)} (hJ : IsPairing J)
    (h₁ : ∀ k, J (Sum.inl (e k)) = Sum.inr (Sum.inl k)) (z : L ⊕ (K ⊕ K))
    (hz : strutMatching e z ≠ z) : J z = strutMatching e z := by
  rcases z with l | k | k
  · by_cases h : ∃ k, e k = l
    · obtain ⟨k, rfl⟩ := h
      rw [h₁, strutMatching_inl_apply]
    · exact absurd (strutMatching_inl_of_not_exists e h) hz
  · exact (congrArg J (h₁ k)).symm.trans (hJ _).1
  · exact absurd rfl hz

/-- Struts put between legs and what they are glued to change nothing. -/
theorem close_union_struts {m : L → L} (hm : IsPairing m) {J : L ⊕ (K ⊕ K) → L ⊕ (K ⊕ K)}
    (hJ : IsPairing J) (h₁ : ∀ k, J (Sum.inl (e k)) = Sum.inr (Sum.inl k))
    (h₂ : ∀ l, J (strutLeg e l).1 = (strutLeg e (m l)).1) (x : Space R L) :
    close δ J hJ (Space.union R x ((strutsGraph K).cls R)) = close δ m hm x := by
  let f := Equiv.ofBijective _ (strutLeg_bijective e)
  let m₂ : {z // strutMatching e z = z} → {z // strutMatching e z = z} := fun z => f (m (f.symm z))
  have hf : ∀ l, m₂ (f l) = f (m l) := fun l => by simp only [m₂, Equiv.symm_apply_apply]
  have hm₂ : IsPairing m₂ := hm.of_equiv f hf
  rw [← close_contract (strutMatching_strutMatching e) hm₂ hJ (eq_strutMatching e hJ h₁)
    fun z => ?_, contract_union_struts, close_relabelLegs f hm hm₂ hf]
  obtain ⟨l, rfl⟩ := f.surjective z
  rw [hf]
  exact h₂ l

omit [Fintype L] in
/-- Struts can be put between any legs and what they are glued to. -/
theorem exists_isPairing_struts {m : L → L} (hm : IsPairing m) :
    ∃ J : L ⊕ (K ⊕ K) → L ⊕ (K ⊕ K), IsPairing J ∧
      (∀ k, J (Sum.inl (e k)) = Sum.inr (Sum.inl k)) ∧
        ∀ l, J (strutLeg e l).1 = (strutLeg e (m l)).1 := by
  let f := Equiv.ofBijective _ (strutLeg_bijective e)
  let m₂ : {z // strutMatching e z = z} → {z // strutMatching e z = z} := fun z => f (m (f.symm z))
  have hf : ∀ l, m₂ (f l) = f (m l) := fun l => by simp only [m₂, Equiv.symm_apply_apply]
  have hm₂ : IsPairing m₂ := hm.of_equiv f hf
  refine ⟨joinInv (strutMatching e) m₂, fun z => ⟨joinInv_joinInv (strutMatching_strutMatching e)
    (fun x => (hm₂ x).1) z, ?_⟩, fun k => ?_, fun l => ?_⟩
  · by_cases h : strutMatching e z = z
    · exact fun h' => (hm₂ ⟨z, h⟩).2 (Subtype.ext ((joinInv_of_fixed _ m₂ ⟨z, h⟩).symm.trans h'))
    · rw [joinInv_of_ne _ _ h]
      exact h
  · rw [joinInv_of_ne _ _ (by rw [strutMatching_inl_apply]; exact Sum.inr_ne_inl),
      strutMatching_inl_apply]
  · exact (joinInv_of_fixed _ m₂ (strutLeg e l)).trans (congrArg Subtype.val (hf l))

omit [Fintype L] [DecidableEq K] in
/-- Struts between legs and what they are glued to can be taken away. -/
theorem exists_isPairing_of_struts {J : L ⊕ (K ⊕ K) → L ⊕ (K ⊕ K)}
    (hJ : IsPairing J) (h₁ : ∀ k, J (Sum.inl (e k)) = Sum.inr (Sum.inl k)) :
    ∃ m : L → L, IsPairing m ∧ ∀ l, J (strutLeg e l).1 = (strutLeg e (m l)).1 := by
  let f := Equiv.ofBijective _ (strutLeg_bijective e)
  obtain ⟨m₂, hm₂, h⟩ := hJ.exists_restrict (strutMatching_strutMatching e)
    (eq_strutMatching e hJ h₁)
  have hf : ∀ z, f.symm (m₂ (f (f.symm z))) = f.symm (m₂ z) := fun z => by
    rw [f.apply_symm_apply]
  refine ⟨fun l => f.symm (m₂ (f l)), hm₂.of_equiv f.symm hf, fun l => ?_⟩
  exact (h (f l)).trans (congrArg Subtype.val (f.apply_symm_apply _).symm)

end Struts

/-- A fork grafted at one of two glued legs or at the other gives opposite closures. -/
theorem close_graft_add {L : Type*} [DecidableEq L] [Fintype L] {m : L ⊕ Unit → L ⊕ Unit}
    (hm : IsPairing m) {l₁ l₂ : L} (hne : l₁ ≠ l₂) (h : m (Sum.inl l₁) = Sum.inl l₂)
    (x : Space R L) :
    close δ m hm (Space.graft R l₁ x) = - close δ m hm (Space.graft R l₂ x) := by
  rw [eq_neg_iff_add_eq_zero, close, LinearMap.comp_apply, LinearMap.comp_apply, ← map_add,
    Space.contract_graft_add R δ m _ hne h, map_zero]

end Close

section Graphs

open FiniteTypeFoundations Diagram

variable (R) in
/-- A graph in which an edge joins two legs is the disjoint union of this edge and a graph on the
other legs. -/
theorem exists_eq_union_strut {k : ℕ} {M : Type} [DecidableEq M] [Fintype M]
    (G : Diagram (Fin k) M) {p q : M} (h : G.pair (Sum.inr p) = Sum.inr q) :
    ∃ (g : {l // Equiv.swap p q l = l} ⊕ (Unit ⊕ Unit) ≃ M)
      (G' : Diagram (Fin k) {l // Equiv.swap p q l = l}), g (Sum.inr (Sum.inl ())) = p ∧
        Space.of R k G = Space.relabelLegs R g
          (Space.union R (Space.of R k G') ((strutsGraph Unit).cls R)) := by
  have hpq : p ≠ q := fun e => G.pair_ne (Sum.inr p) (by rw [h, e])
  have hq : G.pair (Sum.inr q) = Sum.inr p := by rw [← h, G.pair_pair]
  have hout : ∀ l : {l // Equiv.swap p q l = l}, l.1 ≠ p ∧ l.1 ≠ q := by
    refine fun l => ⟨fun e => hpq ?_, fun e => hpq ?_⟩ <;> have h' := l.2 <;> rw [e] at h'
    · rw [← h', Equiv.swap_apply_left]
    · rw [← h', Equiv.swap_apply_right]
  let g : {l // Equiv.swap p q l = l} ⊕ (Unit ⊕ Unit) ≃ M :=
    Equiv.ofBijective (Sum.elim Subtype.val (Sum.elim (fun _ => p) fun _ => q)) (by
      constructor
      · rintro (l | _ | _) (l' | _ | _) e
        · exact congrArg Sum.inl (Subtype.ext e)
        · exact absurd e (hout l).1
        · exact absurd e (hout l).2
        · exact absurd e.symm (hout l').1
        · rfl
        · exact absurd e hpq
        · exact absurd e.symm (hout l').2
        · exact absurd e.symm hpq
        · rfl
      · intro l
        by_cases hp : l = p
        · exact ⟨Sum.inr (Sum.inl ()), hp.symm⟩
        by_cases hq : l = q
        · exact ⟨Sum.inr (Sum.inr ()), hq.symm⟩
        · exact ⟨Sum.inl ⟨l, Equiv.swap_apply_of_ne_of_ne hp hq⟩, rfl⟩)
  let G' := G.glue (Equiv.swap p q) (G.glueValid_of_involutive (Equiv.swap_apply_self p q))
  refine ⟨g, G', rfl, ?_⟩
  rw [← cls_fin k G', Space.union_cls_cls, Space.relabelLegs_cls,
    ← cls_relabel _ (Equiv.sumEmpty (Fin k) (Fin 0)), relabelLegs, relabel, map_map, cls_fin]
  refine congrArg (Space.of R k) (Diagram.ext fun y => ?_)
  obtain ⟨x, rfl⟩ := ((legEquiv (Fin k ⊕ Fin 0) g).trans
    (vertexEquiv M (Equiv.sumEmpty (Fin k) (Fin 0)))).surjective y
  rw [map_pair_apply]
  obtain ⟨z | z, rfl⟩ := (sumEquiv (Fin k) (Fin 0) _ _).surjective x
  · have hΦ : ∀ w, (legEquiv (Fin k ⊕ Fin 0) g).trans
        (vertexEquiv M (Equiv.sumEmpty (Fin k) (Fin 0))) (sumEquiv (Fin k) (Fin 0) _ _
          (Sum.inl w)) = glueIncl (Equiv.swap p q) w := by
      rintro (⟨v, i⟩ | l) <;> rfl
    have hfix : legMap (Equiv.swap p q) (G.pair (glueIncl (Equiv.swap p q) z)) =
        G.pair (glueIncl (Equiv.swap p q) z) := by
      have hz := legMap_glueIncl (Equiv.swap p q) z
      rcases hw : G.pair (glueIncl (Equiv.swap p q) z) with a | l
      · rfl
      · rw [pair_eq_iff] at hw
        rw [hw] at hz
        refine congrArg Sum.inr (Equiv.swap_apply_of_ne_of_ne ?_ ?_)
        · rintro rfl
          rw [h] at hz
          exact hpq ((Equiv.swap_apply_right l q).symm.trans (Sum.inr_injective hz))
        · rintro rfl
          rw [hq] at hz
          exact hpq ((Sum.inr_injective hz).symm.trans (Equiv.swap_apply_left p l))
    rw [sum_pair_inl, hΦ, hΦ, glueIncl_glue_pair, glueEnd, chase_of_fixed _ _ _ hfix]
  · rw [sum_pair_inr]
    rcases z with ⟨v, _⟩ | _ | _
    · exact v.elim0
    · exact h
    · exact hq

/-- If a leg is glued to the end of an edge without vertices, this edge can be taken away. -/
theorem exists_close_union_eq_of_strut {α M : Type} [DecidableEq α] [Fintype α]
    [DecidableEq M] [Fintype M] {m : α ⊕ M → α ⊕ M} (hm : IsPairing m) {l : α} {k : ℕ}
    (G : Diagram (Fin k) M) {p q : M} (hp : m (Sum.inl l) = Sum.inr p)
    (h : G.pair (Sum.inr p) = Sum.inr q) :
    ∃ (m' : α ⊕ {b // Equiv.swap p q b = b} → α ⊕ {b // Equiv.swap p q b = b})
      (hm' : IsPairing m') (G' : Diagram (Fin k) {b // Equiv.swap p q b = b}),
        ∀ x : Space R α, close δ m hm (Space.union R x (Space.of R k G)) =
          close δ m' hm' (Space.union R x (Space.of R k G')) := by
  obtain ⟨g, G', hg, hG⟩ := exists_eq_union_strut R G h
  let F := (Equiv.sumAssoc α _ _).trans (Equiv.sumCongr (Equiv.refl α) g)
  have hF : ∀ z, m (F z) = F (F.symm (m (F z))) := fun z => (F.apply_symm_apply _).symm
  have hJ : IsPairing fun z => F.symm (m (F z)) := hm.of_equiv F.symm fun z => by
    rw [F.apply_symm_apply]
  let e : Unit ↪ α ⊕ {b // Equiv.swap p q b = b} := ⟨fun _ => Sum.inl l, fun _ _ _ => rfl⟩
  have h₁ : ∀ k : Unit, F.symm (m (F (Sum.inl (e k)))) = Sum.inr (Sum.inl k) := fun k => by
    rw [F.symm_apply_eq]
    exact hp.trans (congrArg Sum.inr hg.symm)
  obtain ⟨m', hm', h'⟩ := exists_isPairing_of_struts e hJ h₁
  refine ⟨m', hm', G', fun x => ?_⟩
  rw [hG, Space.union_relabelLegs_right, ← Space.union_assoc, LMO.relabelLegs_relabelLegs,
    close_relabelLegs F hJ hm hF, close_union_struts e hm' hJ h₁ h']

/-- If two legs of a symmetric element are glued to two legs at one vertex, nothing is left. -/
theorem close_union_eq_zero_of_vertex [Algebra ℚ R] {α M : Type*} [DecidableEq α]
    [Fintype α] [DecidableEq M] [Fintype M] {m : α ⊕ M → α ⊕ M} (hm : IsPairing m) {x : Space R α}
    {l l' : α} (hx : Space.relabelLegs R (Equiv.swap l l') x = x) {k : ℕ} (G : Diagram (Fin k) M)
    {p p' : M} (hp : m (Sum.inl l) = Sum.inr p) (hp' : m (Sum.inl l') = Sum.inr p') {v : Fin k}
    {i i' : Fin 3} (hi : i ≠ i') (hv : G.pair (Sum.inl (v, i)) = Sum.inr p)
    (hv' : G.pair (Sum.inl (v, i')) = Sum.inr p') :
    close δ m hm (Space.union R x (Space.of R k G)) = 0 := by
  have hinj : m.Injective := Function.Involutive.injective fun l => (hm l).1
  have h₁ : Equiv.Perm.sumCongr (Equiv.swap l l') (Equiv.swap p p') =
      Equiv.swap (Sum.inl l) (Sum.inl l') * Equiv.swap (Sum.inr p) (Sum.inr p') := by
    rw [← Equiv.Perm.sumCongr_swap_one, ← Equiv.Perm.sumCongr_one_swap, Equiv.Perm.sumCongr_mul,
      mul_one, one_mul]
  have h₂ : Equiv.Perm.sumCongr (Equiv.swap l l') (Equiv.swap p p') =
      Equiv.swap (Sum.inr p) (Sum.inr p') * Equiv.swap (Sum.inl l) (Sum.inl l') := by
    rw [← Equiv.Perm.sumCongr_swap_one, ← Equiv.Perm.sumCongr_one_swap, Equiv.Perm.sumCongr_mul,
      mul_one, one_mul]
  have hE : ∀ z, m (Equiv.Perm.sumCongr (Equiv.swap l l') (Equiv.swap p p') z) =
      Equiv.Perm.sumCongr (Equiv.swap l l') (Equiv.swap p p') (m z) := fun z => by
    conv_lhs => rw [h₁]
    rw [h₂, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hinj.map_swap, hinj.map_swap, hp, hp', ← hp,
      ← hp', (hm _).1, (hm _).1]
  let : Module ℚ (Space R Empty) := Module.compHom _ (algebraMap ℚ R)
  have : IsAddTorsionFree (Space R Empty) := .of_module_rat _
  refine self_eq_neg.1 ?_
  conv_lhs => rw [← close_relabelLegs _ hm hm hE]
  rw [Equiv.Perm.sumCongr, ← Space.union_relabelLegs, hx, ← cls_fin,
    cls_relabelLegs_swap R G hi hv hv', map_neg, map_neg]

end Graphs

end FurtherNotions.GraphCoproduct
