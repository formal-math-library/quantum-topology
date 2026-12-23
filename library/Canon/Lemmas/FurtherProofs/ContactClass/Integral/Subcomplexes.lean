/-
Isomorphisms of the homology of hat complexes that restrict to subcomplexes.
-/
import Canon.Lemmas.HeegaardFloer.PolynomialHomology
import Canon.Lemmas.FurtherProofs.ContactClass.Pinned.Classes

/-!
# Isomorphisms that restrict to subcomplexes

The homology of a subcomplex need not embed in the homology of the complex.  An isomorphism between
the homology of two hat complexes *restricts* to families of sets of generators on either side when
the subcomplexes on these sets have isomorphic homology too, compatibly with it and with the
inclusions.  The isomorphisms of the subcomplexes are given by relations between their cycles, so
such isomorphisms can be inverted and composed.

## Main definitions

* `FurtherProofs.ContactClass.cyclesOn c T`, `FurtherProofs.ContactClass.boundariesOn c T`: the
  cycles on the generators in `T`, and the boundaries of chains on them.
* `FurtherProofs.ContactClass.HasClass v h`: the cycle `v` has the class `h`.
* `FurtherProofs.ContactClass.RestrictsTo T T' F`: the isomorphism `F` restricts to subcomplexes.

## Main results

* `FurtherProofs.ContactClass.RestrictsTo.refl`, `FurtherProofs.ContactClass.RestrictsTo.symm`,
  `FurtherProofs.ContactClass.RestrictsTo.trans`: these isomorphisms form a groupoid.
* `FurtherProofs.ContactClass.restrictsTo_of_inducesOnHomology`: chain maps.
-/

open FloerAnalysis HeegaardFloer
open scoped Polynomial

noncomputable section

namespace FurtherProofs.ContactClass

variable {R : Type*} [CommRing R] {G G' G'' ι κ : Type*} {c : G → G → ℤ → R}
  {c' : G' → G' → ℤ → R} {c'' : G'' → G'' → ℤ → R}

variable (R) in
/-- The chains of the hat complex on the generators in `T`. -/
abbrev chainsOn (T : Set G) : Submodule R (G × Flavour.hat.levels →₀ R) :=
  Finsupp.supported R R {p | p.1 ∈ T}

/-- The cycles of the hat complex on the generators in `T`. -/
def cyclesOn (c : G → G → ℤ → R) (T : Set G) : Submodule R (G × Flavour.hat.levels →₀ R) :=
  chainsOn R T ⊓ LinearMap.ker (levelDifferential c Flavour.hat.levels)

/-- The boundaries of the chains on the generators in `T`. -/
def boundariesOn (c : G → G → ℤ → R) (T : Set G) : Submodule R (G × Flavour.hat.levels →₀ R) :=
  (chainsOn R T).map (levelDifferential c Flavour.hat.levels)

/-- The chain `v` is a cycle of the class `h`. -/
def HasClass (v : G × Flavour.hat.levels →₀ R) (h : levelHomology c Flavour.hat.levels) : Prop :=
  ∃ hv : Module.AEval'.of (lowerLevel R G Flavour.hat.levels) v ∈
      stableCycles (lowerLevel R G Flavour.hat.levels) (levelDifferential c Flavour.hat.levels),
    Submodule.Quotient.mk ⟨_, hv⟩ = h

/-- The isomorphism `F` of the homology of two hat complexes *restricts* to the subcomplexes on the
generators in `T i` and `T' i`: relations between their cycles, which grow with `i` and follow `F`,
give isomorphisms of their homology. -/
def RestrictsTo [Preorder ι] (T : ι → Set G) (T' : ι → Set G')
    (F : levelHomology c Flavour.hat.levels ≃ₗ[R[X]] levelHomology c' Flavour.hat.levels) : Prop :=
  ∃ ρ : ι → Submodule R ((G × Flavour.hat.levels →₀ R) × (G' × Flavour.hat.levels →₀ R)),
    Monotone ρ ∧ ∀ i, (∀ v ∈ cyclesOn c (T i), ∃ w, (v, w) ∈ ρ i) ∧
      (∀ w ∈ cyclesOn c' (T' i), ∃ v, (v, w) ∈ ρ i) ∧
      ∀ v w, (v, w) ∈ ρ i → v ∈ cyclesOn c (T i) ∧ w ∈ cyclesOn c' (T' i) ∧
        (v ∈ boundariesOn c (T i) ↔ w ∈ boundariesOn c' (T' i)) ∧
        ∀ h, HasClass v h ↔ HasClass w (F h)

/-- On the hat chains the endomorphism `U` vanishes, so it commutes with the differential. -/
theorem commute_lowerLevel_hat (c : G → G → ℤ → R) :
    Commute (lowerLevel R G Flavour.hat.levels) (levelDifferential c Flavour.hat.levels) := by
  have h : lowerLevel R G Flavour.hat.levels = 0 := by
    refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
    have h1 : (p.2 : ℤ) - 1 ∉ Flavour.hat.levels := fun h => by
      have h2 : (p.2 : ℤ) = 0 := p.2.2
      have h3 : (p.2 : ℤ) - 1 = 0 := h
      omega
    simp [lowerLevel, h1]
  rw [h]
  exact Commute.zero_left _

theorem HasClass.cycle {v : G × Flavour.hat.levels →₀ R} {h : levelHomology c Flavour.hat.levels}
    (hv : HasClass v h) : levelDifferential c Flavour.hat.levels v = 0 :=
  (PolynomialHomology.mem_stableCycles (commute_lowerLevel_hat c)).1 hv.1

theorem exists_hasClass {v : G × Flavour.hat.levels →₀ R}
    (hv : levelDifferential c Flavour.hat.levels v = 0) :
    ∃ h : levelHomology c Flavour.hat.levels, HasClass v h :=
  ⟨_, (PolynomialHomology.mem_stableCycles (commute_lowerLevel_hat c)).2 hv, rfl⟩

theorem HasClass.unique {v : G × Flavour.hat.levels →₀ R} {h h' : levelHomology c Flavour.hat.levels}
    (hv : HasClass v h) (hv' : HasClass v h') : h = h' :=
  hv.2.symm.trans hv'.2

/-- Cycles have the same class exactly when they differ by a boundary. -/
theorem HasClass.iff_of_cycle {v w : G × Flavour.hat.levels →₀ R}
    {h : levelHomology c Flavour.hat.levels} (hv : HasClass v h)
    (hw : levelDifferential c Flavour.hat.levels w = 0) :
    HasClass w h ↔ w - v ∈ LinearMap.range (levelDifferential c Flavour.hat.levels) := by
  have hU := commute_lowerLevel_hat c
  have hv0 := hv.cycle
  obtain ⟨hv, rfl⟩ := hv
  refine ⟨fun ⟨hw, he⟩ => ?_, fun hb => ⟨(PolynomialHomology.mem_stableCycles hU).2 hw,
    PolynomialHomology.cycleClass_eq hU (hv := hw) (hw := hv0) hb⟩⟩
  have h1 := (Submodule.Quotient.eq _).1 he
  rw [Submodule.submoduleOf, Submodule.mem_comap] at h1
  exact (PolynomialHomology.mem_span_range hU).1 (by simpa [map_sub] using h1)

section Groupoid

variable [Preorder ι] {T : ι → Set G} {T' : ι → Set G'} {T'' : ι → Set G''}
  {F : levelHomology c Flavour.hat.levels ≃ₗ[R[X]] levelHomology c' Flavour.hat.levels}
  {F' : levelHomology c' Flavour.hat.levels ≃ₗ[R[X]] levelHomology c'' Flavour.hat.levels}

theorem chainsOn_mono {T U : Set G} (h : T ⊆ U) : chainsOn R T ≤ chainsOn R U :=
  Finsupp.supported_mono fun _ hp => h hp

theorem cyclesOn_mono {T U : Set G} (h : T ⊆ U) : cyclesOn c T ≤ cyclesOn c U :=
  inf_le_inf_right _ (chainsOn_mono h)

theorem boundariesOn_mono {T U : Set G} (h : T ⊆ U) : boundariesOn c T ≤ boundariesOn c U :=
  Submodule.map_mono (chainsOn_mono h)

/-- The identity restricts to all subcomplexes. -/
theorem RestrictsTo.refl (hT : Monotone T) : RestrictsTo (c := c) T T (.refl _ _) :=
  ⟨fun i => (cyclesOn c (T i)).map (LinearMap.prod .id .id), fun i j hij =>
    Submodule.map_mono (cyclesOn_mono (hT hij)), fun i =>
    ⟨fun v hv => ⟨v, v, hv, rfl⟩, fun v hv => ⟨v, v, hv, rfl⟩, fun _ _ ⟨v, hv, e⟩ => by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨hv, hv, .rfl, fun _ => .rfl⟩⟩⟩

theorem RestrictsTo.symm (h : RestrictsTo T T' F) : RestrictsTo T' T F.symm := by
  obtain ⟨ρ, hρ, h⟩ := h
  refine ⟨fun i => (ρ i).comap (LinearEquiv.prodComm R _ _).toLinearMap, fun i j hij =>
    Submodule.comap_mono (hρ hij), fun i => ⟨(h i).2.1, (h i).1, fun w v hwv => ?_⟩⟩
  obtain ⟨h1, h2, h3, h4⟩ := (h i).2.2 v w hwv
  exact ⟨h2, h1, h3.symm, fun a => by rw [h4, F.apply_symm_apply]⟩

/-- **Isomorphisms that restrict to subcomplexes compose.** -/
theorem RestrictsTo.trans (h : RestrictsTo T T' F) (h' : RestrictsTo T' T'' F') :
    RestrictsTo T T'' (F.trans F') := by
  obtain ⟨ρ, hρ, h⟩ := h
  obtain ⟨σ, hσ, h'⟩ := h'
  refine ⟨fun i =>
    { carrier := {p | ∃ u, (p.1, u) ∈ ρ i ∧ (u, p.2) ∈ σ i}
      add_mem' := fun ⟨u, h1, h2⟩ ⟨v, h3, h4⟩ => ⟨u + v, add_mem h1 h3, add_mem h2 h4⟩
      zero_mem' := ⟨0, zero_mem _, zero_mem _⟩
      smul_mem' := fun r _ ⟨u, h1, h2⟩ => ⟨r • u, (ρ i).smul_mem r h1, (σ i).smul_mem r h2⟩ },
    fun i j hij p ⟨u, h1, h2⟩ => ⟨u, hρ hij h1, hσ hij h2⟩, fun i => ⟨fun v hv => ?_, fun w hw => ?_,
      fun v w ⟨u, h1, h2⟩ => ?_⟩⟩
  · obtain ⟨u, hu⟩ := (h i).1 v hv
    obtain ⟨w, hw⟩ := (h' i).1 u ((h i).2.2 _ _ hu).2.1
    exact ⟨w, u, hu, hw⟩
  · obtain ⟨u, hu⟩ := (h' i).2.1 w hw
    obtain ⟨v, hv⟩ := (h i).2.1 u ((h' i).2.2 _ _ hu).1
    exact ⟨v, u, hv, hu⟩
  · obtain ⟨h3, -, h4, h5⟩ := (h i).2.2 _ _ h1
    obtain ⟨-, h6, h7, h8⟩ := (h' i).2.2 _ _ h2
    exact ⟨h3, h6, h4.trans h7, fun a => (h5 a).trans (h8 _)⟩

/-- An isomorphism that restricts to a family restricts to every part of it. -/
theorem RestrictsTo.comp (h : RestrictsTo T T' F) [Preorder κ] {j : κ → ι} (hj : Monotone j) :
    RestrictsTo (T ∘ j) (T' ∘ j) F :=
  let ⟨ρ, hρ, h⟩ := h
  ⟨ρ ∘ j, hρ.comp hj, fun i => h (j i)⟩

/-- **Chain maps.**  An isomorphism that is induced by a chain map restricts to the subcomplexes
between which the map induces isomorphisms: it keeps them, chains there whose images are boundaries
there are boundaries there, and all cycles there are images up to boundaries there. -/
theorem restrictsTo_of_inducesOnHomology
    {φ : (G × Flavour.hat.levels →₀ R) →ₗ[R] (G' × Flavour.hat.levels →₀ R)}
    (hφ : InducesOnHomology φ F.toLinearMap) (hT : Monotone T) (hT' : Monotone T')
    (hm : ∀ i, ∀ v ∈ chainsOn R (T i), φ v ∈ chainsOn R (T' i))
    (hi : ∀ i, ∀ v ∈ cyclesOn c (T i), φ v ∈ boundariesOn c' (T' i) → v ∈ boundariesOn c (T i))
    (hs : ∀ i, ∀ w ∈ cyclesOn c' (T' i), ∃ v ∈ cyclesOn c (T i), w - φ v ∈ boundariesOn c' (T' i)) :
    RestrictsTo T T' F := by
  have hd : ∀ v, φ (levelDifferential c Flavour.hat.levels v) =
      levelDifferential c' Flavour.hat.levels (φ v) := LinearMap.congr_fun hφ.1
  have hcyc : ∀ i, ∀ v ∈ cyclesOn c (T i), φ v ∈ cyclesOn c' (T' i) := fun i v hv =>
    ⟨hm i v hv.1, ((hd v).symm.trans (congrArg φ hv.2)).trans (map_zero φ)⟩
  have hbd : ∀ i, ∀ v ∈ boundariesOn c (T i), φ v ∈ boundariesOn c' (T' i) := fun i v hv => by
    obtain ⟨b, hb, rfl⟩ := hv
    exact ⟨φ b, hm i b hb, (hd b).symm⟩
  have hcl : ∀ v h, HasClass v h → HasClass (φ v) (F h) := fun v _ ⟨hv, e⟩ => by
    obtain ⟨hv', e'⟩ := hφ.2.2 v hv
    exact ⟨hv', e'.symm.trans (congrArg F e)⟩
  refine ⟨fun i =>
    { carrier := {p | p.1 ∈ cyclesOn c (T i) ∧ p.2 ∈ cyclesOn c' (T' i) ∧
        p.2 - φ p.1 ∈ boundariesOn c' (T' i)}
      add_mem' := fun {p q} hp hq => ⟨add_mem hp.1 hq.1, add_mem hp.2.1 hq.2.1, by
        have := add_mem hp.2.2 hq.2.2
        rwa [sub_add_sub_comm, ← map_add] at this⟩
      zero_mem' := ⟨zero_mem _, zero_mem _, by simp⟩
      smul_mem' := fun r p hp => ⟨Submodule.smul_mem _ r hp.1, Submodule.smul_mem _ r hp.2.1, by
        have := Submodule.smul_mem _ r hp.2.2
        rwa [smul_sub, ← map_smul] at this⟩ },
    fun i j hij p ⟨h1, h2, h3⟩ => ⟨cyclesOn_mono (hT hij) h1, cyclesOn_mono (hT' hij) h2,
      boundariesOn_mono (hT' hij) h3⟩, fun i =>
    ⟨fun v hv => ⟨φ v, hv, hcyc i v hv, by simp⟩, fun w hw => ?_, fun v w ⟨h2, h3, h1⟩ => ?_⟩⟩
  · obtain ⟨v, hv, h1⟩ := hs i w hw
    exact ⟨v, hv, hw, h1⟩
  · refine ⟨h2, h3, ⟨fun h4 => ?_, fun h4 => hi i v h2 ?_⟩, fun h => ?_⟩
    · simpa using add_mem h1 (hbd i v h4)
    · simpa using sub_mem h4 h1
    · obtain ⟨h', h4⟩ := exists_hasClass (c := c) h2.2
      have h5 : HasClass w (F h') := ((hcl v h' h4).iff_of_cycle h3.2).2
        (LinearMap.map_le_range h1)
      exact ⟨fun h6 => h4.unique h6 ▸ h5, fun h6 => F.injective (h5.unique h6) ▸ h4⟩

end Groupoid

end FurtherProofs.ContactClass

end
