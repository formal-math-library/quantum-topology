/-
Groups acting on marked sets, and the numbers of their maps to finite ones.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.FiniteGroups.ExtensionCount
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Set.Finite.Powerset

/-!
# Groups acting on marked sets

A marking of a set `W` with an action of a group `X` consists of equivariant operations `W → W`,
an invariant colouring, and maps `W → X` which are equivariant for conjugation.  A graph with an
action of `X` is such a set (its vertices and flags), and so is the set of all isomorphisms from a
fixed group to conjugates of a subgroup of `X`.

Let groups `L i` be mapped to `X`, and sets `M i` to `W`.  An extension of homomorphisms `L i → G`
and maps `M i → E` to a marked set `E` over a finite group `G` is a map of marked sets with elements
of `G` which carry the given data to its restrictions.  If all finite data have as many extensions
to `W` as to another marked set `V`, they also have as many extensions with a given image.

## Main definitions

* `UniversalPairing.Marking`: the markings.
* `UniversalPairing.IsMarkedMap`: the maps of marked sets.
* `UniversalPairing.MarkedExtensions`: the extensions.
* `UniversalPairing.Marking.Sub`: the marked subsets over subgroups.

## Main results

* `UniversalPairing.card_markedRange_eq`: the numbers of extensions with a given image agree.
-/

open Function

namespace UniversalPairing

/-- A marking of a set `W` on which a group `X` acts: equivariant operations, elements of the group
which are conjugated by the action, and an invariant colouring. -/
structure Marking (O Q C X W : Type*) [Group X] [MulAction X W] where
  /-- The operations. -/
  op : O → W → W
  /-- The elements of the group that belong to a point. -/
  val : Q → W → X
  /-- The colours. -/
  col : W → C
  op_smul (o : O) (x : X) (w : W) : op o (x • w) = x • op o w
  val_smul (q : Q) (x : X) (w : W) : val q (x • w) = x * val q w * x⁻¹
  col_smul (x : X) (w : W) : col (x • w) = col w

variable {O Q C ι : Type*} {L M : ι → Type*} [∀ i, Group (L i)] {X W Y V G E : Type*} [Group X]
  [MulAction X W] [Group Y] [MulAction Y V] [Group G] [MulAction G E]

/-- Maps of marked sets over a homomorphism of groups. -/
structure IsMarkedMap (A : Marking O Q C X W) (B : Marking O Q C G E) (ρ : X →* G) (φ : W → E) :
    Prop where
  map_smul x w : φ (x • w) = ρ x • φ w
  map_op o w : φ (A.op o w) = B.op o (φ w)
  map_val q w : ρ (A.val q w) = B.val q (φ w)
  map_col w : B.col (φ w) = A.col w

theorem IsMarkedMap.comp {A : Marking O Q C X W} {B : Marking O Q C Y V} {D : Marking O Q C G E}
    {ρ : X →* Y} {φ : W → V} {σ : Y →* G} {ψ : V → E} (h : IsMarkedMap B D σ ψ)
    (h' : IsMarkedMap A B ρ φ) : IsMarkedMap A D (σ.comp ρ) (ψ ∘ φ) where
  map_smul x w := (congrArg ψ (h'.map_smul x w)).trans (h.map_smul _ _)
  map_op o w := (congrArg ψ (h'.map_op o w)).trans (h.map_op _ _)
  map_val q w := (congrArg σ (h'.map_val q w)).trans (h.map_val _ _)
  map_col w := (h.map_col _).trans (h'.map_col w)

/-- The extensions of homomorphisms `σ i : L i → G` and maps `μ i : M i → E` to a marked set: a
homomorphism and a map of marked sets over it, with elements of `G` which carry the given data to
its restrictions. -/
structure IsMarkedExtension (A : Marking O Q C X W) (a : ∀ i, L i →* X) (m : ∀ i, M i → W)
    (B : Marking O Q C G E) (σ : ∀ i, L i →* G) (μ : ∀ i, M i → E)
    (f : (X →* G) × (ι → G) × (W → E)) : Prop extends IsMarkedMap A B f.1 f.2.2 where
  map_hom i c : f.1 (a i c) = f.2.1 i * σ i c * (f.2.1 i)⁻¹
  map_mark i t : f.2.2 (m i t) = f.2.1 i • μ i t

/-- The set of all extensions. -/
def MarkedExtensions (A : Marking O Q C X W) (a : ∀ i, L i →* X) (m : ∀ i, M i → W)
    (B : Marking O Q C G E) (σ : ∀ i, L i →* G) (μ : ∀ i, M i → E) :
    Set ((X →* G) × (ι → G) × (W → E)) :=
  {f | IsMarkedExtension A a m B σ μ f}

namespace Marking

/-- The marked subsets: a subgroup and a set that is stable under it and under the operations, and
whose elements of the group lie in the subgroup. -/
def Sub (B : Marking O Q C G E) : Type _ :=
  {s : Subgroup G × Set E // (∀ k ∈ s.1, ∀ e ∈ s.2, k • e ∈ s.2) ∧
    (∀ o, ∀ e ∈ s.2, B.op o e ∈ s.2) ∧ ∀ q, ∀ e ∈ s.2, B.val q e ∈ s.1}

variable {B : Marking O Q C G E}

instance : PartialOrder B.Sub := inferInstanceAs (PartialOrder (Subtype _))

instance [Finite G] [Finite E] : Finite B.Sub :=
  have : Finite (Subgroup G) := .of_injective _ SetLike.coe_injective
  inferInstanceAs (Finite (Subtype _))

namespace Sub

/-- The subgroup. -/
def group (s : B.Sub) : Subgroup G := s.1.1

/-- The subset. -/
def carrier (s : B.Sub) : Set E := s.1.2

theorem smul_mem (s : B.Sub) {k : G} (hk : k ∈ s.group) {e : E} (he : e ∈ s.carrier) :
    k • e ∈ s.carrier :=
  s.2.1 k hk e he

instance (s : B.Sub) : MulAction s.group s.carrier where
  smul k e := ⟨(k : G) • (e : E), s.smul_mem k.2 e.2⟩
  one_smul e := Subtype.ext (one_smul G (e : E))
  mul_smul k l e := Subtype.ext (mul_smul (k : G) (l : G) (e : E))

@[simp]
theorem coe_smul (s : B.Sub) (k : s.group) (e : s.carrier) :
    ((k • e : s.carrier) : E) = (k : G) • (e : E) :=
  rfl

/-- The marking of a marked subset. -/
def marking (s : B.Sub) : Marking O Q C s.group s.carrier where
  op o e := ⟨B.op o e, s.2.2.1 o e e.2⟩
  val q e := ⟨B.val q e, s.2.2.2 q e e.2⟩
  col e := B.col e
  op_smul o k e := Subtype.ext (B.op_smul o k e)
  val_smul q k e := Subtype.ext (B.val_smul q k e)
  col_smul k e := B.col_smul k e

end Sub

end Marking

open Marking

variable {A : Marking O Q C X W} {a : ∀ i, L i →* X} {m : ∀ i, M i → W} {B : Marking O Q C G E}
  {σ : ∀ i, L i →* G} {μ : ∀ i, M i → E}

/-- The image of an extension. -/
def markedRange (f : MarkedExtensions A a m B σ μ) : B.Sub :=
  ⟨(f.1.1.range, Set.range f.1.2.2), by
    rintro _ ⟨x, rfl⟩ _ ⟨w, rfl⟩
    exact ⟨x • w, f.2.map_smul x w⟩, by
    rintro o _ ⟨w, rfl⟩
    exact ⟨A.op o w, f.2.map_op o w⟩, by
    rintro q _ ⟨w, rfl⟩
    exact ⟨A.val q w, f.2.map_val q w⟩⟩

variable (a m σ μ) in
/-- The extensions with image in a marked subset are extensions of data in the subset. -/
def markedLeEquiv (A : Marking O Q C X W) (s : B.Sub) :
    {f : MarkedExtensions A a m B σ μ // markedRange f ≤ s} × (ι → s.group) ≃
      Σ g : {g : ι → G // (∀ i c, g i * σ i c * (g i)⁻¹ ∈ s.group) ∧
          ∀ i t, g i • μ i t ∈ s.carrier},
        MarkedExtensions A a m s.marking (fun i => conjTo s.group (σ i) (g.1 i) (g.2.1 i))
          fun i t => ⟨g.1 i • μ i t, g.2.2 i t⟩ where
  toFun f := ⟨⟨fun i => (f.2 i : G)⁻¹ * f.1.1.1.2.1 i, fun i c => by
      have h := f.1.1.2.map_hom i c
      have h' : f.1.1.1.1 (a i c) ∈ s.group := f.1.2.1 ⟨_, rfl⟩
      rw [h] at h'
      have := s.group.mul_mem (s.group.mul_mem (s.group.inv_mem (f.2 i).2) h') (f.2 i).2
      convert this using 1
      group, fun i t => by
      have h := f.1.1.2.map_mark i t
      have h' : f.1.1.1.2.2 (m i t) ∈ s.carrier := f.1.2.2 ⟨_, rfl⟩
      rw [h] at h'
      rw [mul_smul]
      exact s.smul_mem (s.group.inv_mem (f.2 i).2) h'⟩,
    ⟨(f.1.1.1.1.codRestrict s.group fun x => f.1.2.1 ⟨x, rfl⟩, f.2,
      fun w => ⟨f.1.1.1.2.2 w, f.1.2.2 ⟨w, rfl⟩⟩),
      { map_smul x w := Subtype.ext (f.1.1.2.map_smul x w)
        map_op o w := Subtype.ext (f.1.1.2.map_op o w)
        map_val q w := Subtype.ext (f.1.1.2.map_val q w)
        map_col w := f.1.1.2.map_col w
        map_hom i c := Subtype.ext <| (f.1.1.2.map_hom i c).trans <| by
          simp only [Subgroup.coe_mul, coe_conjTo, InvMemClass.coe_inv]
          group
        map_mark i t := Subtype.ext <| by
          have h := f.1.1.2.map_mark i t
          simp only [Sub.coe_smul, h, mul_smul, smul_inv_smul] }⟩⟩
  invFun f := (⟨⟨(s.group.subtype.comp f.2.1.1, fun i => f.2.1.2.1 i * f.1.1 i,
      fun w => f.2.1.2.2 w),
      { map_smul x w := congrArg Subtype.val (f.2.2.map_smul x w)
        map_op o w := congrArg Subtype.val (f.2.2.map_op o w)
        map_val q w := congrArg Subtype.val (f.2.2.map_val q w)
        map_col w := f.2.2.map_col w
        map_hom i c := by
          have h := congrArg Subtype.val (f.2.2.map_hom i c)
          simp only [Subgroup.coe_mul, coe_conjTo, InvMemClass.coe_inv] at h
          simp only [MonoidHom.comp_apply, Subgroup.subtype_apply, h]
          group
        map_mark i t := by
          have h := congrArg Subtype.val (f.2.2.map_mark i t)
          exact h.trans (mul_smul _ _ _).symm }⟩, by
      refine ⟨?_, ?_⟩
      · rintro _ ⟨x, rfl⟩
        exact (f.2.1.1 x).2
      · rintro _ ⟨w, rfl⟩
        exact (f.2.1.2.2 w).2⟩, f.2.1.2.1)
  left_inv f := by
    refine Prod.ext (Subtype.ext (Subtype.ext (Prod.ext (MonoidHom.ext fun x => rfl)
      (Prod.ext (funext fun i => ?_) rfl)))) rfl
    exact mul_inv_cancel_left _ _
  right_inv f := by
    obtain ⟨⟨g, hg⟩, ⟨ρ, h, φ⟩, hρ⟩ := f
    have key : ∀ (g' : ι → G) (hg' : (∀ i c, g' i * σ i c * (g' i)⁻¹ ∈ s.group) ∧
          ∀ i t, g' i • μ i t ∈ s.carrier) (e : g' = g)
        (hρ' : (ρ, h, φ) ∈ MarkedExtensions A a m s.marking
          (fun i => conjTo s.group (σ i) (g' i) (hg'.1 i)) fun i t => ⟨g' i • μ i t, hg'.2 i t⟩),
        (⟨⟨g', hg'⟩, ⟨(ρ, h, φ), hρ'⟩⟩ : Σ g : {g : ι → G //
            (∀ i c, g i * σ i c * (g i)⁻¹ ∈ s.group) ∧ ∀ i t, g i • μ i t ∈ s.carrier},
          MarkedExtensions A a m s.marking (fun i => conjTo s.group (σ i) (g.1 i) (g.2.1 i))
            fun i t => ⟨g.1 i • μ i t, g.2.2 i t⟩) = ⟨⟨g, hg⟩, ⟨(ρ, h, φ), hρ⟩⟩ := by
      rintro g' hg' rfl hρ'
      rfl
    exact key _ _ (funext fun i => inv_mul_cancel_left _ _) _

section Finite

/-- A marked set with finitely many orbits has finitely many extensions of given finite data. -/
theorem finite_markedExtensions [Finite ι] [Finite G] [Finite E] [Finite (X →* G)]
    [Finite (MulAction.orbitRel.Quotient X W)] (A : Marking O Q C X W) :
    Finite (MarkedExtensions A a m B σ μ) := by
  refine .of_injective (β := (X →* G) × (ι → G) × (MulAction.orbitRel.Quotient X W → E))
    (fun f => (f.1.1, f.1.2.1, fun o => f.1.2.2 o.out)) fun f f' h => ?_
  obtain ⟨h₁, h₂, h₃⟩ : f.1.1 = f'.1.1 ∧ f.1.2.1 = f'.1.2.1 ∧ _ := by simpa using h
  refine Subtype.ext (Prod.ext h₁ (Prod.ext h₂ (funext fun w => ?_)))
  obtain ⟨x, hx⟩ : ∃ x : X, x • (Quotient.mk (MulAction.orbitRel X W) w).out = w :=
    MulAction.orbitRel_apply.1 ((MulAction.orbitRel X W).symm (Quotient.mk_out w))
  rw [← hx, f.2.map_smul, f'.2.map_smul, h₁]
  exact congrArg _ (congrFun h₃ (Quotient.mk (MulAction.orbitRel X W) w))

theorem card_markedRange_le_eq_sum [Fintype B.Sub] [DecidableLE B.Sub]
    [Finite (MarkedExtensions A a m B σ μ)] (s : B.Sub) :
    Nat.card {f : MarkedExtensions A a m B σ μ // markedRange f ≤ s} =
      ∑ t with t ≤ s, Nat.card {f : MarkedExtensions A a m B σ μ // markedRange f = t} := by
  rw [← Finset.sum_coe_sort, ← Nat.card_sigma]
  refine Nat.card_congr
    { toFun := fun f => ⟨⟨markedRange f.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, f.2⟩⟩, f.1, rfl⟩
      invFun := fun f => ⟨f.2.1, f.2.2.trans_le (Finset.mem_filter.1 f.1.2).2⟩
      left_inv := fun f => rfl
      right_inv := ?_ }
  rintro ⟨⟨t, ht⟩, f, hf⟩
  change markedRange f = t at hf
  subst hf
  rfl

variable [Finite ι] [Finite G] [Finite E] [Finite (X →* G)] [Finite (Y →* G)]
  [Finite (MulAction.orbitRel.Quotient X W)] [Finite (MulAction.orbitRel.Quotient Y V)]
  {A' : Marking O Q C Y V} {b : ∀ i, L i →* Y} {n : ∀ i, M i → V}

/-- When all data in a marked subset have the same number of extensions to two marked sets, so have
the data in the whole set, for extensions with image in the subset. -/
theorem card_markedRange_le_eq (σ : ∀ i, L i →* G) (μ : ∀ i, M i → E) (s : B.Sub)
    (h : ∀ (τ : ∀ i, L i →* s.group) (ν : ∀ i, M i → s.carrier),
      Nat.card (MarkedExtensions A a m s.marking τ ν) =
        Nat.card (MarkedExtensions A' b n s.marking τ ν)) :
    Nat.card {f : MarkedExtensions A a m B σ μ // markedRange f ≤ s} =
      Nat.card {f : MarkedExtensions A' b n B σ μ // markedRange f ≤ s} := by
  have := finite_monoidHom_subgroup (X := X) s.group
  have := finite_monoidHom_subgroup (X := Y) s.group
  let := Fintype.ofFinite {g : ι → G // (∀ i c, g i * σ i c * (g i)⁻¹ ∈ s.group) ∧
    ∀ i t, g i • μ i t ∈ s.carrier}
  refine Nat.eq_of_mul_eq_mul_right (Nat.card_pos : 0 < Nat.card (ι → s.group)) ?_
  have hA := fun τ ν => finite_markedExtensions (a := a) (m := m) (B := s.marking) (σ := τ)
    (μ := ν) A
  have hA' := fun τ ν => finite_markedExtensions (a := b) (m := n) (B := s.marking) (σ := τ)
    (μ := ν) A'
  rw [← Nat.card_prod, ← Nat.card_prod, Nat.card_congr (markedLeEquiv a m σ μ A s),
    Nat.card_congr (markedLeEquiv b n σ μ A' s), Nat.card_sigma, Nat.card_sigma]
  exact Finset.sum_congr rfl fun g _ => h _ _

/-- **The numbers of extensions with a given image agree** when all data in marked subsets have the
same number of extensions to two marked sets. -/
theorem card_markedRange_eq
    (h : ∀ (s : B.Sub) (τ : ∀ i, L i →* s.group) (ν : ∀ i, M i → s.carrier),
      Nat.card (MarkedExtensions A a m s.marking τ ν) =
        Nat.card (MarkedExtensions A' b n s.marking τ ν)) (σ : ∀ i, L i →* G) (μ : ∀ i, M i → E)
    (s : B.Sub) :
    Nat.card {f : MarkedExtensions A a m B σ μ // markedRange f = s} =
      Nat.card {f : MarkedExtensions A' b n B σ μ // markedRange f = s} := by
  classical
  let := Fintype.ofFinite B.Sub
  have := finite_markedExtensions (a := a) (m := m) (B := B) (σ := σ) (μ := μ) A
  have := finite_markedExtensions (a := b) (m := n) (B := B) (σ := σ) (μ := μ) A'
  refine congrFun (eq_of_sum_le_eq
    (s := fun t => Nat.card {f : MarkedExtensions A a m B σ μ // markedRange f = t})
    (t := fun t => Nat.card {f : MarkedExtensions A' b n B σ μ // markedRange f = t})
    fun t => ?_) s
  rw [← card_markedRange_le_eq_sum, ← card_markedRange_le_eq_sum]
  exact card_markedRange_le_eq σ μ t (h t)

end Finite

end UniversalPairing
