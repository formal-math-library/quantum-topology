/-
The maps from the quantum group of a product of general linear groups to those of the factors.
-/
import Canon.Lemmas.QuantumGroup.DatumProjection
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.FullVector
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.VertexDatum

/-!
# The quantum group of `∏ GL_(d v)` and those of its factors

* `FurtherNotions.QuiverTensor.vertexHom d q v`: the map of Lusztig's quantum group of the product to
  that of `GL_(d v)`; it keeps the generators at `v` and kills those at the other vertices.
-/

noncomputable section

open QuantumGroup QuantumGroup.ReductiveDatum QuantumGroup.QuiverFrobenius
open FurtherProofs.QuiverAzumaya

namespace FurtherNotions.QuiverTensor

variable {V : Type*} (d : V → ℕ) (v : V)

/-- A coordinate at a vertex as a coordinate of the product. -/
def slot (a : Fin (d v)) : Σ v, Fin (d v) := ⟨v, a⟩

theorem slot_injective : Function.Injective (slot d v) := fun _ _ h => eq_of_heq (Sigma.mk.inj h).2

/-- The weights at a vertex as weights of the product. -/
def vertexWeights : (Fin (d v) → ℤ) →+ ((Σ v, Fin (d v)) → ℤ) :=
  Function.ExtendByZero.hom ℤ (slot d v)

theorem vertexWeights_slot (x : Fin (d v) → ℤ) (a : Fin (d v)) :
    vertexWeights d v x (slot d v a) = x a :=
  (slot_injective d v).extend_apply _ _ a

variable {v} in
theorem vertexWeights_of_ne (x : Fin (d v) → ℤ) {s : Σ v, Fin (d v)} (h : s.1 ≠ v) :
    vertexWeights d v x s = 0 :=
  Function.extend_apply' _ _ _ fun ⟨_, ha⟩ => h (congrArg Sigma.fst ha).symm

variable [DecidableEq V]

theorem vertexWeights_single (a : Fin (d v)) :
    vertexWeights d v (Pi.single a 1) = Pi.single (slot d v a) 1 := by
  funext s
  by_cases h : s.1 = v
  · obtain ⟨w, b⟩ := s
    subst h
    refine (vertexWeights_slot d w _ b).trans ?_
    rw [Pi.single_apply, Pi.single_apply]
    exact if_congr (slot_injective d w).eq_iff.symm rfl rfl
  · rw [vertexWeights_of_ne d _ h, Pi.single_eq_of_ne fun hb => h (congrArg Sigma.fst hb)]

theorem vertexWeights_root (r : Fin (d v - 1)) :
    vertexWeights d v ((gl (d v)).root r) = vertexRoot d ⟨v, r⟩ := by
  rw [gl_root, map_sub, vertexWeights_single, vertexWeights_single]
  rfl

/-- The simple root at `v` of a simple root of the product, if it has one. -/
def vertexIndex (p : Σ v, Fin (d v - 1)) : Option (Fin (d v - 1)) :=
  if h : p.1 = v then some (Fin.cast (by rw [h]) p.2) else none

variable {d v} in
theorem vertexIndex_eq_some {p : Σ v, Fin (d v - 1)} {r : Fin (d v - 1)} :
    vertexIndex d v p = some r ↔ p = ⟨v, r⟩ := by
  obtain ⟨w, p⟩ := p
  by_cases h : w = v
  · subst h
    simp [vertexIndex]
  · simp [vertexIndex, h]

variable {d v} in
theorem vertexIndex_eq_none {p : Σ v, Fin (d v - 1)} : vertexIndex d v p = none ↔ p.1 ≠ v := by
  simp [vertexIndex]

variable [Fintype V]

theorem coroot_vertexWeights (r : Fin (d v - 1)) (x : Fin (d v) → ℤ) :
    (vertexDatum d).coroot ⟨v, r⟩ (vertexWeights d v x) = (gl (d v)).coroot r x :=
  congrArg₂ (· - ·) (vertexWeights_slot d v x (lowIdx r)) (vertexWeights_slot d v x (highIdx r))

theorem coroot_vertexWeights_of_ne {p : Σ v, Fin (d v - 1)} (h : p.1 ≠ v) (x : Fin (d v) → ℤ) :
    (vertexDatum d).coroot p (vertexWeights d v x) = 0 :=
  (congrArg₂ (· - ·) (vertexWeights_of_ne d x h) (vertexWeights_of_ne d x h)).trans (sub_self 0)

/-- The projection from the product to the group at a vertex. -/
def vertexProjection :
    DatumProjection (vertexDatum d).latticeDatum (gl (d v)).latticeDatum where
  index := vertexIndex d v
  lattice := (vertexWeights d v).compHom'
  index_inj h h' := (vertexIndex_eq_some.1 h).trans (vertexIndex_eq_some.1 h').symm
  d_eq _ := rfl
  cartan_eq {p p' r r'} h h' := by
    obtain rfl := vertexIndex_eq_some.1 h
    obtain rfl := vertexIndex_eq_some.1 h'
    rw [← (vertexDatum d).coroot_root, ← (gl (d v)).coroot_root, ← coroot_vertexWeights d v,
      vertexWeights_root]
    rfl
  root_eq {p r} h := by
    obtain rfl := vertexIndex_eq_some.1 h
    exact AddMonoidHom.ext fun x => congrArg (1 • ·) (coroot_vertexWeights d v r x)
  root_eq_zero {p} h := AddMonoidHom.ext fun x =>
    (congrArg (1 • ·) (coroot_vertexWeights_of_ne d v (vertexIndex_eq_none.1 h) x)).trans
      (smul_zero 1)
  pairing_eq {p r} h μ := by
    obtain rfl := vertexIndex_eq_some.1 h
    exact congrArg μ (vertexWeights_root d v r)

variable (q : ℂˣ)

/-- The map from Lusztig's quantum group of `∏ GL_(d v)` to that of the factor at `v`. -/
def vertexHom : RestrictedUq (vertexDatum d).latticeDatum ℂ q →ₐc[ℂ]
    RestrictedUq (gl (d v)).latticeDatum ℂ q :=
  RestrictedUq.mapProjection (vertexProjection d v) ℂ q

theorem vertexHom_E_self (r : Fin (d v - 1)) (n : ℕ) :
    vertexHom d v q (RestrictedUq.E _ ℂ q ⟨v, r⟩ n) = RestrictedUq.E _ ℂ q r n := by
  rw [vertexHom, RestrictedUq.mapProjection_E,
    show (vertexProjection d v).index ⟨v, r⟩ = some r from vertexIndex_eq_some.2 rfl,
    Option.elim_some]

theorem vertexHom_F_self (r : Fin (d v - 1)) (n : ℕ) :
    vertexHom d v q (RestrictedUq.F _ ℂ q ⟨v, r⟩ n) = RestrictedUq.F _ ℂ q r n := by
  rw [vertexHom, RestrictedUq.mapProjection_F,
    show (vertexProjection d v).index ⟨v, r⟩ = some r from vertexIndex_eq_some.2 rfl,
    Option.elim_some]

variable {v} in
theorem vertexHom_E_of_ne {p : Σ v, Fin (d v - 1)} (h : p.1 ≠ v) (n : ℕ) :
    vertexHom d v q (RestrictedUq.E _ ℂ q p n) = if n = 0 then 1 else 0 := by
  rw [vertexHom, RestrictedUq.mapProjection_E, show (vertexProjection d v).index p = none from
    vertexIndex_eq_none.2 h, Option.elim_none]

variable {v} in
theorem vertexHom_F_of_ne {p : Σ v, Fin (d v - 1)} (h : p.1 ≠ v) (n : ℕ) :
    vertexHom d v q (RestrictedUq.F _ ℂ q p n) = if n = 0 then 1 else 0 := by
  rw [vertexHom, RestrictedUq.mapProjection_F, show (vertexProjection d v).index p = none from
    vertexIndex_eq_none.2 h, Option.elim_none]

theorem vertexHom_kBinomial_self (r : Fin (d v - 1)) (c : ℤ) (t : ℕ) :
    vertexHom d v q (RestrictedUq.kBinomial _ ℂ q ⟨v, r⟩ c t) =
      RestrictedUq.kBinomial _ ℂ q r c t := by
  rw [vertexHom, RestrictedUq.mapProjection_kBinomial,
    show (vertexProjection d v).index ⟨v, r⟩ = some r from vertexIndex_eq_some.2 rfl,
    Option.elim_some]

variable {v} in
theorem vertexHom_kBinomial_of_ne {p : Σ v, Fin (d v - 1)} (h : p.1 ≠ v) (c : ℤ) (t : ℕ) :
    vertexHom d v q (RestrictedUq.kBinomial _ ℂ q p c t) =
      qBinomialInt (q ^ (vertexDatum d).cartan.d p) c t • 1 := by
  rw [vertexHom, RestrictedUq.mapProjection_kBinomial,
    show (vertexProjection d v).index p = none from vertexIndex_eq_none.2 h, Option.elim_none]

theorem vertexHom_K (μ : ((Σ v, Fin (d v)) → ℤ) →+ ℤ) :
    vertexHom d v q (RestrictedUq.K _ ℂ q μ) = RestrictedUq.K _ ℂ q (μ.comp (vertexWeights d v)) :=
  RestrictedUq.mapProjection_K (vertexProjection d v) μ

end FurtherNotions.QuiverTensor

end
