import Canon.Lemmas.Covering.OrbitCount

/-!
# Orbit sums along the fibres of an equivariant map

Let a group `Γ` act on a set `A` and a group `Γ₂` on a set `A₂`, and let `π : A → A₂` be a map
with `π (g • a) = φ g • π a` for a homomorphism `φ : Γ →* Γ₂`.  The preimage under `φ` of the
stabiliser of a point `b` of `A₂` acts on the fibre of `π` over `b`.  The sum over the orbits of
an invariant function divided by the order of the stabiliser is the integral of the function for
the measure of the action groupoid, in which an orbit has the mass `1 / #stabilizer`.  This file
shows that the integral over `A` is the sum, over the orbits of the base, of the integrals over
the fibres.  The groups may be infinite; only the number of orbits of `Γ` on `A` is finite.

## Main results

* `MulAction.finite_orbitRel_quotient_fibre`: a fibre has finitely many orbits under the
  preimage of the stabiliser of its base point.
* `MulAction.card_stabilizer_fibre`: a point of a fibre has as many stabilising elements in the
  preimage of the stabiliser of the base point as in the whole group.
* `MulAction.finsum_orbit_eq_finsum_finsum_fibre`: the integral over `A` is the sum, over the
  orbits of the base, of the integrals over the fibres, each acted on by the preimage of the
  stabiliser of its base point.
-/

open Function

/-- A sum over a finite type is the sum, over the values of a map, of the sums over its
fibres. -/
theorem finsum_eq_finsum_finsum_mem_preimage {α β M : Type*} [AddCommMonoid M] [Finite α]
    (ρ : α → β) (f : α → M) : ∑ᶠ a, f a = ∑ᶠ b, ∑ᶠ a ∈ ρ ⁻¹' {b}, f a := by
  have hU : (⋃ b ∈ Set.range ρ, ρ ⁻¹' {b}) = Set.univ :=
    Set.eq_univ_of_forall fun a => Set.mem_biUnion (Set.mem_range_self a) rfl
  have hsupp : support (fun b => ∑ᶠ a ∈ ρ ⁻¹' {b}, f a) ⊆ Set.range ρ := by
    intro b hb
    by_contra hb'
    refine hb ?_
    have hempty : ρ ⁻¹' {b} = ∅ :=
      Set.eq_empty_of_forall_notMem fun a ha => hb' ⟨a, ha⟩
    simp only [hempty]
    exact finsum_mem_empty
  have hdisj : (Set.range ρ).PairwiseDisjoint fun b => ρ ⁻¹' {b} := by
    intro b _ b' _ hbb'
    exact Set.disjoint_left.2 fun a ha ha' => hbb' (ha.symm.trans ha')
  calc ∑ᶠ a, f a = ∑ᶠ a ∈ ⋃ b ∈ Set.range ρ, ρ ⁻¹' {b}, f a := by rw [hU, finsum_mem_univ]
    _ = ∑ᶠ b ∈ Set.range ρ, ∑ᶠ a ∈ ρ ⁻¹' {b}, f a :=
      finsum_mem_biUnion hdisj (Set.finite_range ρ) fun b _ => Set.toFinite _
    _ = ∑ᶠ b, ∑ᶠ a ∈ ρ ⁻¹' {b}, f a := by
      rw [finsum_mem_def, Set.indicator_eq_self.2 hsupp]

namespace MulAction

variable {Γ Γ₂ A A₂ : Type*} [Group Γ] [Group Γ₂]

section Fibre

variable [MulAction Γ A] [MulAction Γ₂ A₂] (φ : Γ →* Γ₂) (π : A → A₂)
  (hπ : ∀ (g : Γ) (a : A), π (g • a) = φ g • π a)

/-- The action of the preimage of the stabiliser of a point `b` on the fibre over `b` of an
equivariant map. -/
@[reducible]
def fibreMulAction (b : A₂) : MulAction ((stabilizer Γ₂ b).comap φ) {a : A // π a = b} where
  smul g a := ⟨(g : Γ) • a.1, by rw [hπ, a.2]; exact g.2⟩
  one_smul a := Subtype.ext (one_smul Γ a.1)
  mul_smul g h a := Subtype.ext (mul_smul (g : Γ) (h : Γ) a.1)

include hπ in
/-- An element of the group that carries a point of the fibre over `b` into that fibre lies in
the preimage of the stabiliser of `b`. -/
theorem mem_comap_stabilizer_of_smul_mem_fibre {b : A₂} {g : Γ} {a : A} (ha : π a = b)
    (hga : π (g • a) = b) : g ∈ (stabilizer Γ₂ b).comap φ := by
  rw [Subgroup.mem_comap, mem_stabilizer_iff]
  calc φ g • b = φ g • π a := by rw [ha]
    _ = π (g • a) := (hπ g a).symm
    _ = b := hga

variable [∀ b : A₂, MulAction ((stabilizer Γ₂ b).comap φ) {a : A // π a = b}]
  (hfib : ∀ (b : A₂) (g : (stabilizer Γ₂ b).comap φ) (a : {a : A // π a = b}),
    ((g • a : {a : A // π a = b}) : A) = (g : Γ) • (a : A))

include hπ hfib in
/-- Two points of a fibre lie in one orbit of the preimage of the stabiliser of the base point
exactly when they lie in one orbit of the whole group. -/
theorem mem_orbit_fibre_iff {b : A₂} (a a' : {a : A // π a = b}) :
    a' ∈ orbit ((stabilizer Γ₂ b).comap φ) a ↔ (a' : A) ∈ orbit Γ (a : A) := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨(g : Γ), (hfib b g a).symm⟩
  · rintro ⟨g, hg⟩
    have hg' : g • (a : A) = a' := hg
    refine ⟨⟨g, mem_comap_stabilizer_of_smul_mem_fibre φ π hπ a.2 (hg' ▸ a'.2)⟩,
      Subtype.ext ?_⟩
    change ((_ • a : {a : A // π a = b}) : A) = a'
    rw [hfib]
    exact hg'

include hπ hfib in
/-- The orbits on a fibre of an equivariant map, under the preimage of the stabiliser of the base
point, inject into the orbits of the total space: there are finitely many if the total space
has finitely many orbits. -/
theorem finite_orbitRel_quotient_fibre [Finite (orbitRel.Quotient Γ A)] (b : A₂) :
    Finite (orbitRel.Quotient ((stabilizer Γ₂ b).comap φ) {a : A // π a = b}) := by
  refine Finite.of_injective
    (fun e : orbitRel.Quotient ((stabilizer Γ₂ b).comap φ) {a : A // π a = b} =>
      (Quotient.mk'' (e.out : A) : orbitRel.Quotient Γ A)) fun e e' h => ?_
  have h' : ((e.out : {a : A // π a = b}) : A) ∈ orbit Γ ((e'.out : {a : A // π a = b}) : A) :=
    Quotient.exact' h
  rw [← Quotient.out_eq' e, ← Quotient.out_eq' e']
  exact Quotient.sound' ((mem_orbit_fibre_iff φ π hπ hfib _ _).2 h')

include hfib in
/-- The stabiliser of a point of a fibre, in the preimage of the stabiliser of the base point,
is finite if its stabiliser in the whole group is. -/
theorem finite_stabilizer_fibre (b : A₂) (a : {a : A // π a = b})
    (h : Finite (stabilizer Γ (a : A))) :
    Finite (stabilizer ((stabilizer Γ₂ b).comap φ) a) := by
  refine Finite.of_injective
    (fun g : stabilizer ((stabilizer Γ₂ b).comap φ) a =>
      (⟨((g : (stabilizer Γ₂ b).comap φ) : Γ), by
        rw [mem_stabilizer_iff, ← hfib, mem_stabilizer_iff.1 g.2]⟩ : stabilizer Γ (a : A)))
    fun g g' hgg' => ?_
  have h' : ((g : (stabilizer Γ₂ b).comap φ) : Γ) = ((g' : (stabilizer Γ₂ b).comap φ) : Γ) :=
    congrArg (fun x : stabilizer Γ (a : A) => (x : Γ)) hgg'
  exact Subtype.ext (Subtype.ext h')

include hπ hfib in
/-- A point of a fibre has as many stabilising elements in the preimage of the stabiliser of the
base point as in the whole group. -/
theorem card_stabilizer_fibre (b : A₂) (a : {a : A // π a = b}) :
    Nat.card (stabilizer ((stabilizer Γ₂ b).comap φ) a) = Nat.card (stabilizer Γ (a : A)) := by
  refine Nat.card_congr
    { toFun := fun g => ⟨((g : (stabilizer Γ₂ b).comap φ) : Γ), by
        rw [mem_stabilizer_iff, ← hfib, mem_stabilizer_iff.1 g.2]⟩
      invFun := fun g => ⟨⟨(g : Γ), mem_comap_stabilizer_of_smul_mem_fibre φ π hπ a.2
        ((mem_stabilizer_iff.1 g.2).symm ▸ a.2)⟩, by
        rw [mem_stabilizer_iff]
        refine Subtype.ext ?_
        rw [hfib]
        exact mem_stabilizer_iff.1 g.2⟩
      left_inv := fun g => rfl
      right_inv := fun g => rfl }

include hπ hfib in
/-- **Integration along the fibres of an equivariant map.**  Let `Γ` act on `A` with finitely
many orbits and `Γ₂` on `A₂`, let `φ : Γ →* Γ₂` be a surjective homomorphism and `π : A → A₂` a
map with `π (g • a) = φ g • π a`.  For every `Γ`-invariant function `F`, the sum of
`F / #stabilizer` over the orbits of `Γ` on `A` is the sum, over the orbits of `Γ₂` on `A₂` with
chosen points `b`, of the sums of `F / #stabilizer` over the orbits on the fibre over `b` of the
preimage of the stabiliser of `b`. -/
theorem finsum_orbit_eq_finsum_finsum_fibre (K : Type*) [Field K] [CharZero K]
    (hφ : Surjective φ) [Finite (orbitRel.Quotient Γ A)]
    (F : A → K) (hF : ∀ (g : Γ) (a : A), F (g • a) = F a)
    (r : orbitRel.Quotient Γ A → A) (hr : LeftInverse Quotient.mk'' r)
    (r₂ : orbitRel.Quotient Γ₂ A₂ → A₂) (hr₂ : LeftInverse Quotient.mk'' r₂)
    (r' : ∀ b : A₂, orbitRel.Quotient ((stabilizer Γ₂ b).comap φ) {a : A // π a = b} →
      {a : A // π a = b})
    (hr' : ∀ b, LeftInverse Quotient.mk'' (r' b)) :
    ∑ᶠ c, F (r c) / (Nat.card (stabilizer Γ (r c)) : K) =
      ∑ᶠ d, ∑ᶠ e, F (r' (r₂ d) e).1 /
        (Nat.card (stabilizer ((stabilizer Γ₂ (r₂ d)).comap φ) (r' (r₂ d) e)) : K) := by
  -- the weight of an orbit may be computed at any of its points
  have hw : ∀ a : A,
      F (r (Quotient.mk'' a)) / (Nat.card (stabilizer Γ (r (Quotient.mk'' a))) : K) =
        F a / (Nat.card (stabilizer Γ a) : K) := by
    intro a
    obtain ⟨g, hg⟩ : r (Quotient.mk'' a) ∈ orbit Γ a := Quotient.exact' (hr (Quotient.mk'' a))
    have hg' : r (Quotient.mk'' a) = g • a := hg.symm
    rw [Nat.card_congr (stabilizerEquivStabilizer hg').symm.toEquiv, hg', hF]
  -- the orbit of the base under an orbit of the total space
  let ρ : orbitRel.Quotient Γ A → orbitRel.Quotient Γ₂ A₂ :=
    Quotient.map' π (by
      rintro a a' ⟨g, rfl⟩
      exact ⟨φ g, (hπ g a').symm⟩)
  rw [finsum_eq_finsum_finsum_mem_preimage ρ]
  refine finsum_congr fun d => ?_
  have hbd : (Quotient.mk'' (r₂ d) : orbitRel.Quotient Γ₂ A₂) = d := hr₂ d
  -- the orbits over `d` are the orbits on the fibre over `r₂ d`
  let j : orbitRel.Quotient ((stabilizer Γ₂ (r₂ d)).comap φ) {a : A // π a = r₂ d} →
      orbitRel.Quotient Γ A := fun e => Quotient.mk'' (r' (r₂ d) e : A)
  have hj : Injective j := by
    intro e e' h
    have h' : ((r' (r₂ d) e : {a : A // π a = r₂ d}) : A) ∈
        orbit Γ ((r' (r₂ d) e' : {a : A // π a = r₂ d}) : A) := Quotient.exact' h
    rw [← hr' (r₂ d) e, ← hr' (r₂ d) e']
    exact Quotient.sound' ((mem_orbit_fibre_iff φ π hπ hfib _ _).2 h')
  have hrange : Set.range j = ρ ⁻¹' {d} := by
    ext c
    constructor
    · rintro ⟨e, rfl⟩
      exact (congrArg Quotient.mk'' (r' (r₂ d) e).2).trans hbd
    · intro hc
      induction c using Quotient.inductionOn' with
      | h a =>
        have hc' : (Quotient.mk'' (π a) : orbitRel.Quotient Γ₂ A₂) = d := hc
        obtain ⟨g₂, hg₂⟩ : r₂ d ∈ orbit Γ₂ (π a) := Quotient.exact' (hbd.trans hc'.symm)
        obtain ⟨g, rfl⟩ := hφ g₂
        have ha' : π (g • a) = r₂ d := (hπ g a).trans hg₂
        have h1 : r' (r₂ d) (Quotient.mk'' ⟨g • a, ha'⟩) ∈
            orbit ((stabilizer Γ₂ (r₂ d)).comap φ) (⟨g • a, ha'⟩ : {a : A // π a = r₂ d}) :=
          Quotient.exact' (hr' (r₂ d) (Quotient.mk'' ⟨g • a, ha'⟩))
        obtain ⟨k, hk⟩ := (mem_orbit_fibre_iff φ π hπ hfib _ _).1 h1
        exact ⟨Quotient.mk'' ⟨g • a, ha'⟩, Quotient.sound' ⟨k * g, (mul_smul k g a).trans hk⟩⟩
  rw [← hrange, finsum_mem_range hj]
  refine finsum_congr fun e => ?_
  rw [hw, card_stabilizer_fibre φ π hπ hfib]

end Fibre

end MulAction
