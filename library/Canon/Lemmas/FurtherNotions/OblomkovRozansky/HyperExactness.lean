/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.HyperQuasiIso
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Module.LocalizedModule.Exact

/-!
# Short exact sequences of periodic complexes and the hypercohomology

A short exact sequence of periodic complexes gives exact sequences of cochains in each degree, as
localisation is exact and the cochains are sums of weight vectors.  So the hypercohomology of the
middle complex is made of that of the others, where these live in even parity only.

## Main results

* `FurtherNotions.OblomkovRozansky.IsShortExact.nonempty_hypercohomology_equiv`: the hypercohomology of
  the middle complex.
-/

noncomputable section

open CategoryTheory MatrixFactorization OblomkovRozansky OblomkovRozansky.PeriodicComplex

namespace FurtherNotions.OblomkovRozansky

variable {n : ℕ} {A B C : PeriodicComplex n} {i : A ⟶ B} {p : B ⟶ C}

/-- The middle space of a short exact sequence. -/
theorem nonempty_equiv_prod {K V W X : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup X] [Module K X] {f : V →ₗ[K] W} {g : W →ₗ[K] X}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    Nonempty (W ≃ₗ[K] V × X) := by
  obtain ⟨s, hs⟩ := g.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hg)
  exact ⟨(hfg.splitSurjectiveEquiv hf ⟨s, hs⟩).1⟩

/-- A short exact sequence of periodic complexes. -/
structure IsShortExact (i : A ⟶ B) (p : B ⟶ C) : Prop where
  injective : Function.Injective i.linear
  exact : Function.Exact i.linear p.linear
  surjective : Function.Surjective p.linear

section Classes

variable {P : PeriodicComplex n} {q t : ℤ} {ε : ZMod 2} {x : P.Cochain}

theorem add_add_one (ε : ZMod 2) : ε + 1 + 1 = ε := by
  rw [add_assoc, show (1 : ZMod 2) + 1 = 0 from rfl, add_zero]

theorem coverProjection_differential (hx : x ∈ P.gradedCochains q t ε) :
    (P.coverProjection * P.hyperDifferential) x = P.hyperDifferential x :=
  coverProjection_hyperDifferential fun T => (hx ∅ T).1 rfl

theorem hyperDifferential_mem (hx : x ∈ P.gradedCochains q t ε) :
    P.hyperDifferential x ∈ P.gradedCochains q (t + 1) (ε + 1) :=
  coverProjection_differential hx ▸ P.coverProjection_hyperDifferential_mem_gradedCochains hx

/-- A cochain is a cycle of its degree if the total differential kills it. -/
theorem mem_hyperCycles_iff :
    x ∈ P.hyperCycles q t ε ↔ x ∈ P.gradedCochains q t ε ∧ P.hyperDifferential x = 0 :=
  and_congr_right fun hx => LinearMap.mem_ker.trans (coverProjection_differential hx ▸ Iff.rfl)

theorem mem_hyperBoundaries_iff : x ∈ P.hyperBoundaries q t ε ↔
    ∃ y ∈ P.gradedCochains q (t - 1) (ε + 1), P.hyperDifferential y = x :=
  exists_congr fun _ => and_congr_right fun hy => coverProjection_differential hy ▸ Iff.rfl

/-- A cycle has the class zero if it is the differential of a cochain. -/
theorem mk_eq_zero_iff (c : P.hyperCycles q t ε) :
    (Submodule.Quotient.mk c : P.Hypercohomology q t ε) = 0 ↔
      ∃ y ∈ P.gradedCochains q (t - 1) (ε + 1), P.hyperDifferential y = c :=
  (Submodule.Quotient.mk_eq_zero _).trans mem_hyperBoundaries_iff

theorem map_mk_eq_zero_iff {Q : PeriodicComplex n} (f : P ⟶ Q) (c : P.hyperCycles q t ε) :
    hypercohomologyMap f q t ε (Submodule.Quotient.mk c) = 0 ↔
      ∃ y ∈ Q.gradedCochains q (t - 1) (ε + 1), Q.hyperDifferential y = cochainMap f c :=
  mk_eq_zero_iff _

/-- A cycle is the differential of a cochain if its class is zero. -/
theorem exists_hyperDifferential_eq [Subsingleton (P.Hypercohomology q t ε)]
    (hx : x ∈ P.gradedCochains q t ε) (hd : P.hyperDifferential x = 0) :
    ∃ y ∈ P.gradedCochains q (t - 1) (ε + 1), P.hyperDifferential y = x :=
  (mk_eq_zero_iff ⟨x, mem_hyperCycles_iff.2 ⟨hx, hd⟩⟩).1 (Subsingleton.elim _ _)

end Classes

namespace IsShortExact

variable (h : IsShortExact i p)
include h

theorem cochainMap_injective : Function.Injective (cochainMap i) := fun _ _ e =>
  funext fun J => funext fun T => IsLocalizedModule.map_injective
    (Submonoid.powers (coverFunction J)) (A.toLocal J) (B.toLocal J) i.linear h.injective
      (congrFun (congrFun e J) T)

/-- A cochain of the last complex comes from one of the same degree. -/
theorem exists_cochainMap_eq {q t : ℤ} {ε : ZMod 2} {z : C.Cochain}
    (hz : z ∈ C.gradedCochains q t ε) : ∃ y ∈ B.gradedCochains q t ε, cochainMap p y = z := by
  choose y hy using fun J T => IsLocalizedModule.map_surjective
    (Submonoid.powers (coverFunction J)) (B.toLocal J) (C.toLocal J) p.linear h.surjective (z J T)
  have e : cochainMap p y = z := funext fun J => funext fun T => hy J T
  exact ⟨_, homogeneousProjection_mem q t ε y, by
    rw [cochainMap_homogeneousProjection, e, homogeneousProjection_of_mem hz]⟩

/-- A cochain of the middle complex without image comes from one of the same degree. -/
theorem exists_cochainMap_eq_of_zero {q t : ℤ} {ε : ZMod 2} {y : B.Cochain}
    (hy : y ∈ B.gradedCochains q t ε) (h0 : cochainMap p y = 0) :
    ∃ x ∈ A.gradedCochains q t ε, cochainMap i x = y := by
  choose x hx using fun J T => (IsLocalizedModule.map_exact (Submonoid.powers (coverFunction J))
    (A.toLocal J) (B.toLocal J) (C.toLocal J) i.linear p.linear h.exact (y J T)).1
      (congrFun (congrFun h0 J) T)
  have e : cochainMap i x = y := funext fun J => funext fun T => hx J T
  exact ⟨_, homogeneousProjection_mem q t ε x, by
    rw [cochainMap_homogeneousProjection, e, homogeneousProjection_of_mem hy]⟩

theorem cochainMap_cochainMap (x : A.Cochain) : cochainMap p (cochainMap i x) = 0 :=
  funext fun J => funext fun T => (IsLocalizedModule.map_exact
    (Submonoid.powers (coverFunction J)) (A.toLocal J) (B.toLocal J) (C.toLocal J) i.linear
      p.linear h.exact (cochainMap i x J T)).2 ⟨x J T, rfl⟩

variable (q t : ℤ) (ε : ZMod 2)

theorem surjective_hypercohomologyMap [Subsingleton (A.Hypercohomology q (t + 1) (ε + 1))] :
    Function.Surjective (hypercohomologyMap p q t ε) := fun z => by
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨hc, hc'⟩ := mem_hyperCycles_iff.1 c.2
  obtain ⟨b, hb, hbc⟩ := h.exists_cochainMap_eq hc
  obtain ⟨a, ha, hab⟩ := h.exists_cochainMap_eq_of_zero (hyperDifferential_mem hb) (by
    rw [cochainMap_hyperDifferential, hbc, hc'])
  obtain ⟨a', ha', rfl⟩ := exists_hyperDifferential_eq ha (h.cochainMap_injective (by
    rw [cochainMap_hyperDifferential, hab, hyperDifferential_hyperDifferential, map_zero]))
  rw [add_sub_cancel_right, add_add_one] at ha'
  refine ⟨Submodule.Quotient.mk ⟨b - cochainMap i a', mem_hyperCycles_iff.2
    ⟨sub_mem hb (cochainMap_mem_gradedCochains i ha'), ?_⟩⟩,
    congrArg Submodule.Quotient.mk (Subtype.ext ?_)⟩
  · rw [map_sub, ← cochainMap_hyperDifferential, hab, sub_self]
  · show cochainMap p (b - cochainMap i a') = c
    rw [map_sub, h.cochainMap_cochainMap, hbc, sub_zero]

theorem injective_hypercohomologyMap [Subsingleton (C.Hypercohomology q (t - 1) (ε + 1))] :
    Function.Injective (hypercohomologyMap i q t ε) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨b, hb, hab⟩ := (map_mk_eq_zero_iff i a).1 hz
  obtain ⟨c, hc, hbc⟩ := exists_hyperDifferential_eq (cochainMap_mem_gradedCochains p hb) (by
    rw [← cochainMap_hyperDifferential, hab, h.cochainMap_cochainMap])
  obtain ⟨b', hb', rfl⟩ := h.exists_cochainMap_eq hc
  have hDb' := hyperDifferential_mem hb'
  rw [sub_add_cancel, add_add_one] at hDb'
  obtain ⟨a', ha', e⟩ := h.exists_cochainMap_eq_of_zero (sub_mem hb hDb') (by
    rw [map_sub, cochainMap_hyperDifferential, hbc, sub_self])
  refine (mk_eq_zero_iff a).2 ⟨a', ha', h.cochainMap_injective ?_⟩
  rw [cochainMap_hyperDifferential, e, map_sub, hyperDifferential_hyperDifferential, sub_zero, hab]

theorem exact_hypercohomologyMap :
    Function.Exact (hypercohomologyMap i q t ε) (hypercohomologyMap p q t ε) := fun z => by
  constructor
  · intro hz
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨hb, hb'⟩ := mem_hyperCycles_iff.1 b.2
    obtain ⟨c, hc, hbc⟩ := (map_mk_eq_zero_iff p b).1 hz
    obtain ⟨y, hy, rfl⟩ := h.exists_cochainMap_eq hc
    have hDy := hyperDifferential_mem hy
    rw [sub_add_cancel, add_add_one] at hDy
    obtain ⟨a, ha, e⟩ := h.exists_cochainMap_eq_of_zero (sub_mem hb hDy) (by
      rw [map_sub, cochainMap_hyperDifferential, hbc, sub_self])
    have ha' : A.hyperDifferential a = 0 := h.cochainMap_injective (by
      rw [cochainMap_hyperDifferential, e, map_sub, hyperDifferential_hyperDifferential, hb',
        sub_zero, map_zero])
    refine ⟨Submodule.Quotient.mk ⟨a, mem_hyperCycles_iff.2 ⟨ha, ha'⟩⟩, (sub_eq_zero.1 ?_).symm⟩
    refine (mk_eq_zero_iff (b - _)).2 ⟨y, hy, ?_⟩
    show B.hyperDifferential y = b - cochainMap i a
    rw [e, sub_sub_cancel]
  · rintro ⟨x, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (map_mk_eq_zero_iff p _).2 ⟨0, zero_mem _, by
      rw [map_zero]
      exact (h.cochainMap_cochainMap a.1).symm⟩

/-- **The hypercohomology of the middle complex** of a short exact sequence is that of the two other
complexes, if these have none in odd parity. -/
theorem nonempty_hypercohomology_equiv (hA : ∀ q t, Subsingleton (A.Hypercohomology q t 1))
    (hC : ∀ q t, Subsingleton (C.Hypercohomology q t 1)) :
    Nonempty (B.Hypercohomology q t ε ≃ₗ[ℂ]
      A.Hypercohomology q t ε × C.Hypercohomology q t ε) := by
  obtain rfl | rfl := (by decide : ∀ ε : ZMod 2, ε = 0 ∨ ε = 1) ε
  · have : Subsingleton (A.Hypercohomology q (t + 1) (0 + 1)) := hA q (t + 1)
    have : Subsingleton (C.Hypercohomology q (t - 1) (0 + 1)) := hC q (t - 1)
    exact nonempty_equiv_prod (h.injective_hypercohomologyMap q t 0)
      (h.exact_hypercohomologyMap q t 0) (h.surjective_hypercohomologyMap q t 0)
  · have := hA q t
    have := hC q t
    have hex := h.exact_hypercohomologyMap q t 1
    have : Subsingleton (B.Hypercohomology q t 1) := ⟨fun x y => by
      obtain ⟨a, rfl⟩ := (hex x).1 (Subsingleton.elim _ _)
      obtain ⟨b, rfl⟩ := (hex y).1 (Subsingleton.elim _ _)
      rw [Subsingleton.elim a b]⟩
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩

end IsShortExact

end FurtherNotions.OblomkovRozansky
