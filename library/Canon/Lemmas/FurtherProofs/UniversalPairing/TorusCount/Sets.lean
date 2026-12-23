/-
Bare tori and pairs of fibre classes, and sets that describe them in a part of a manifold.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Flats
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusCount.Orbits

/-!
# Bare tori and pairs of fibre classes

The tori between the pieces of a closed three-manifold are of three kinds: those that meet no fibre
class, one or two of them.  This file has the numbers of those of the first and of the last kind, up
to conjugation.  When the manifold is cut along a surface, these numbers are sums over the parts.
The sets which are counted there are described by the group of a part and its action on the edges,
the lifted components of the surface.

## Main definitions

* `UniversalPairing.PowerClass.Commutes`: classes with commuting members.
* `UniversalPairing.fibrePairs`: pairs of different fibre classes that commute.
* `UniversalPairing.bareTorusNumber`, `UniversalPairing.fibrePairNumber`: the numbers.
* `UniversalPairing.edgeMarks`: fibre classes, and classes that meet three edges.
* `UniversalPairing.innerTori`, `UniversalPairing.innerPairs`: the objects inside a part.
* `UniversalPairing.thinPairs`, `UniversalPairing.thickPairs`: the objects that cross the surface.

## Main results

* `UniversalPairing.bareTorusNumber_congr`, `UniversalPairing.fibrePairNumber_congr`: isomorphic
  groups have the same numbers.
-/

open MulAction Function

noncomputable section

namespace UniversalPairing

attribute [local instance] conjSubgroup

variable {G Γ : Type*} [Group G] [Group Γ]

namespace PowerClass

variable {c d : PowerClass G}

/-- **Classes with commuting members.** -/
def Commutes (c d : PowerClass G) : Prop :=
  ∃ x y, mk x = c ∧ mk y = d ∧ Commute x y

/-- Members of commuting classes have commuting powers. -/
theorem Commutes.exists_zpow {x y : G} (h : (mk x).Commutes (mk y)) :
    ∃ m n : ℤ, m ≠ 0 ∧ n ≠ 0 ∧ Commute (x ^ m) (y ^ n) := by
  obtain ⟨x', y', hx, hy, hxy⟩ := h
  obtain ⟨m', m, hm', hm, e⟩ := mk_eq_mk.1 hx
  obtain ⟨n', n, hn', hn, e'⟩ := mk_eq_mk.1 hy
  exact ⟨m, n, hm, hn, by rw [← e, ← e']; exact hxy.zpow_zpow m' n'⟩

theorem Commutes.symm (h : c.Commutes d) : d.Commutes c := by
  obtain ⟨x, y, hx, hy, h⟩ := h
  exact ⟨y, x, hy, hx, h.symm⟩

theorem Commutes.map (h : c.Commutes d) (f : G →* Γ) : (c.map f).Commutes (d.map f) := by
  obtain ⟨x, y, rfl, rfl, h⟩ := h
  exact ⟨f x, f y, rfl, rfl, h.map f⟩

theorem Commutes.of_map {f : G →* Γ} (hf : Injective f) (h : (c.map f).Commutes (d.map f)) :
    c.Commutes d := by
  obtain ⟨x, rfl⟩ := mk_surjective c
  obtain ⟨y, rfl⟩ := mk_surjective d
  obtain ⟨m, n, hm, hn, e⟩ := Commutes.exists_zpow h
  rw [← map_zpow, ← map_zpow] at e
  exact ⟨x ^ m, y ^ n, mk_zpow x hm, mk_zpow y hn, e.of_map hf⟩

end PowerClass

variable (G) in
/-- **Pairs of fibre classes**: different fibre classes with commuting members. -/
def fibrePairs : Set (PowerClass G × PowerClass G) :=
  {c | IsFibreClass c.1 ∧ IsFibreClass c.2 ∧ c.1 ≠ c.2 ∧ c.1.Commutes c.2}

/-- Isomorphisms keep the pairs of fibre classes. -/
theorem map_mem_fibrePairs (e : G ≃* Γ) {c : PowerClass G × PowerClass G} :
    c.map (PowerClass.map e.toMonoidHom) (PowerClass.map e.toMonoidHom) ∈ fibrePairs Γ ↔
      c ∈ fibrePairs G :=
  and_congr (isFibreClass_map_equiv_iff e) (and_congr (isFibreClass_map_equiv_iff e) (and_congr
    (PowerClass.map_injective (f := e.toMonoidHom) e.injective).ne_iff
    ⟨.of_map (f := e.toMonoidHom) e.injective, fun h => h.map _⟩))

/-- The action keeps the pairs of fibre classes. -/
theorem smul_mem_fibrePairs {c : PowerClass G × PowerClass G} (hc : c ∈ fibrePairs G) (g : G) :
    g • c ∈ fibrePairs G :=
  (map_mem_fibrePairs (MulAut.conj g)).2 hc

variable (G) in
/-- **The number of bare tori** of a group, up to conjugation. -/
def bareTorusNumber : ℕ := (orbit G '' {P : Subgroup G | IsBareTorus P}).ncard

variable (G) in
/-- **The number of pairs of fibre classes** of a group, up to conjugation. -/
def fibrePairNumber : ℕ := (orbit G '' fibrePairs G).ncard

/-- Isomorphic groups have the same number of bare tori. -/
theorem bareTorusNumber_congr (e : G ≃* Γ) : bareTorusNumber G = bareTorusNumber Γ := by
  have h : {P : Subgroup Γ | IsBareTorus P} =
      Subgroup.map e.toMonoidHom '' {P : Subgroup G | IsBareTorus P} := by
    refine subset_antisymm (fun P hP => ⟨P.map e.symm.toMonoidHom, hP.map e.symm, ?_⟩) (by
      rintro _ ⟨P, hP, rfl⟩
      exact hP.map e)
    rw [Subgroup.map_map]
    convert P.map_id
    ext x
    simp
  rw [bareTorusNumber, bareTorusNumber, h]
  exact (ncard_image_orbit_map e.surjective
    (Subgroup.map_injective (f := e.toMonoidHom) e.injective)
    (map_smul_subgroup e.toMonoidHom) _).symm

/-- Isomorphic groups have the same number of pairs of fibre classes. -/
theorem fibrePairNumber_congr (e : G ≃* Γ) : fibrePairNumber G = fibrePairNumber Γ := by
  have hinj := PowerClass.map_injective (f := e.toMonoidHom) e.injective
  have h : fibrePairs Γ = Prod.map (PowerClass.map e.toMonoidHom) (PowerClass.map e.toMonoidHom) ''
      fibrePairs G := by
    have hsurj : Surjective (PowerClass.map e.toMonoidHom) := fun c => by
      obtain ⟨x, rfl⟩ := PowerClass.mk_surjective c
      obtain ⟨x, rfl⟩ := e.surjective x
      exact ⟨.mk x, rfl⟩
    refine subset_antisymm (fun c hc => ?_) ?_
    · obtain ⟨c, rfl⟩ := hsurj.prodMap hsurj c
      exact ⟨c, (map_mem_fibrePairs e).1 hc, rfl⟩
    · rintro _ ⟨c, hc, rfl⟩
      exact (map_mem_fibrePairs e).2 hc
  rw [fibrePairNumber, fibrePairNumber, h]
  exact (ncard_image_orbit_map e.surjective (hinj.prodMap hinj) (fun g c =>
    Prod.ext (PowerClass.map_smul _ g c.1) (PowerClass.map_smul _ g c.2)) _).symm

section Edges

variable (G) (E : Type*) [MulAction G E]

/-- **The marks of a group with edges**: the fibre classes, and the classes that meet the
stabilisers of three edges. -/
def edgeMarks : Set (PowerClass G) :=
  {c | IsFibreClass c ∨ c ≠ .mk 1 ∧ ∃ a b x : E, a ≠ b ∧ a ≠ x ∧ b ≠ x ∧
    c.Meets (stabilizer G a) ∧ c.Meets (stabilizer G b) ∧ c.Meets (stabilizer G x)}

/-- **The inner tori**: flats that meet no mark and fix no edge. -/
def innerTori : Set (Subgroup G) :=
  {P | IsFlat P ∧ (∀ c ∈ edgeMarks G E, ¬ c.Meets P) ∧ ∀ a : E, ¬ P ≤ stabilizer G a}

/-- **The thin pairs of edges**: their common stabiliser is commutative and not trivial, and meets
the stabiliser of no other edge. -/
def thinPairs : Set (Subgroup G) :=
  {K | K ≠ ⊥ ∧ (∀ x ∈ K, ∀ y ∈ K, Commute x y) ∧ ∃ a b : E, a ≠ b ∧
    stabilizer G a ⊓ stabilizer G b = K ∧ ∀ x, x ≠ a → x ≠ b → K ⊓ stabilizer G x = ⊥}

/-- **The inner pairs**: different commuting marks that meet no common edge. -/
def innerPairs : Set (PowerClass G × PowerClass G) :=
  {c | c.1 ∈ edgeMarks G E ∧ c.2 ∈ edgeMarks G E ∧ c.1 ≠ c.2 ∧ c.1.Commutes c.2 ∧
    ∀ a : E, ¬ (c.1.Meets (stabilizer G a) ∧ c.2.Meets (stabilizer G a))}

/-- **The thick pairs of edges** with a mark: their common stabiliser is large, and the mark meets
it. -/
def thickPairs : Set (PowerClass G × Subgroup G) :=
  {c | c.1 ∈ edgeMarks G E ∧ c.1.Meets c.2 ∧ IsLarge c.2 ∧
    ∃ a b : E, a ≠ b ∧ stabilizer G a ⊓ stabilizer G b = c.2}

end Edges

end UniversalPairing
