import Canon.Lemmas.KnotFloer.SurgeryFormula.CyclicCone
import Canon.Published3.KnotFloer.LabelledCone

/-!
# Cyclic cones are mapping cones with labelled copies

The proof of the surgery formula describes the cone of the second map of a surgery triangle on any
basis `X`, by the places of the labelled complexes in it
(`KnotFloer.SurgeryFormula.CyclicCone`).  For complexes and chain maps the laws say exactly that the
places are a bijection from the basis of the official cone, `Published3.labelledCone`, with the
labels of the copies modulo `m`, that this bijection carries the differential to that of the
official cone, and that the variable is that of the labelled complexes.

## Main result

* `Published3.Links.CyclicCone.isLawful_iff`
-/

noncomputable section

open Finsupp Set KnotFloer.SurgeryFormula

namespace Published3.Links.CyclicCone

section Cone

variable {ι κ β : Type*} {α : ι → Type*} (τ σ : ι → κ)
  {dA : ∀ s, Module.End (ZMod 2) (α s →₀ ZMod 2)} {dB : Module.End (ZMod 2) (β →₀ ZMod 2)}
  {v h : ∀ s, (α s →₀ ZMod 2) →ₗ[ZMod 2] (β →₀ ZMod 2)} (hA : ∀ s, dA s ∘ₗ dA s = 0)
  (hB : dB ∘ₗ dB = 0) (hv : ∀ s, v s ∘ₗ dA s = dB ∘ₗ v s) (hh : ∀ s, h s ∘ₗ dA s = dB ∘ₗ h s)

/-- The differential of a cone on a source. -/
private theorem labelledCone_source (s : ι) (u : α s →₀ ZMod 2) :
    (labelledCone τ σ hA hB hv hh).1 (mapDomain (fun a => .inl ⟨s, a⟩) u) =
      mapDomain (fun a => .inl ⟨s, a⟩) (dA s u) + mapDomain (fun b => .inr (τ s, b)) (v s u) +
        mapDomain (fun b => .inr (σ s, b)) (h s u) := by
  have key : (labelledCone τ σ hA hB hv hh).1 ∘ₗ
      lmapDomain (ZMod 2) (ZMod 2) (fun a => .inl ⟨s, a⟩) =
        lmapDomain (ZMod 2) (ZMod 2) (fun a => .inl ⟨s, a⟩) ∘ₗ dA s +
          lmapDomain (ZMod 2) (ZMod 2) (fun b => .inr (τ s, b)) ∘ₗ v s +
            lmapDomain (ZMod 2) (ZMod 2) (fun b => .inr (σ s, b)) ∘ₗ h s :=
    Finsupp.lhom_ext' fun a => LinearMap.ext_ring (by simp [labelledCone])
  exact DFunLike.congr_fun key u

/-- The differential of a cone on a copy of the target. -/
private theorem labelledCone_copy (t : κ) (u : β →₀ ZMod 2) :
    (labelledCone τ σ hA hB hv hh).1 (mapDomain (fun b => .inr (t, b)) u) =
      mapDomain (fun b => .inr (t, b)) (dB u) := by
  have key : (labelledCone τ σ hA hB hv hh).1 ∘ₗ
      lmapDomain (ZMod 2) (ZMod 2) (fun b => .inr (t, b)) =
        lmapDomain (ZMod 2) (ZMod 2) (fun b => .inr (t, b)) ∘ₗ dB :=
    Finsupp.lhom_ext' fun a => LinearMap.ext_ring (by simp [labelledCone])
  exact DFunLike.congr_fun key u

end Cone

variable {X β : Type*} {α : ℤ → Type*} (P : CyclicCone X β α)

/-- The official cone of the complexes and chain maps of a cyclic cone. -/
abbrev cone (hA : ∀ k, P.dA k ∘ₗ P.dA k = 0) (hB : P.dB ∘ₗ P.dB = 0)
    (hv : ∀ k, P.v k ∘ₗ P.dA k = P.dB ∘ₗ P.v k) (hh : ∀ k, P.h k ∘ₗ P.dA k = P.dB ∘ₗ P.h k) :
    Module.End (ZMod 2) ((Σ k : Ico P.a (P.a + P.N), α k) ⊕ ZMod P.m.natAbs × β →₀ ZMod 2) :=
  (labelledCone (ι := Ico P.a (P.a + P.N)) (κ := ZMod P.m.natAbs) (fun k => (k : ℤ))
    (fun k => (k + P.step : ℤ)) (fun k => hA k) hB (fun k => hv k) fun k => hh k).1

variable {P} in
/-- An endomorphism is carried to the differential of the official cone exactly when it has the
values of this differential on the labelled complexes. -/
theorem forall_mapDomain_iff (hA : ∀ k, P.dA k ∘ₗ P.dA k = 0) (hB : P.dB ∘ₗ P.dB = 0)
    (hv : ∀ k, P.v k ∘ₗ P.dA k = P.dB ∘ₗ P.v k) (hh : ∀ k, P.h k ∘ₗ P.dA k = P.dB ∘ₗ P.h k)
    {e : (Σ k : Ico P.a (P.a + P.N), α k) ⊕ ZMod P.m.natAbs × β ≃ X}
    (eA : ∀ k p, e (.inl ⟨k, p⟩) = P.placeA k p)
    (eB : ∀ (t : ℤ) q, e (.inr (t, q)) = P.placeB t q) :
    (∀ z, P.δ (mapDomain e z) = mapDomain e (cone P hA hB hv hh z)) ↔
      (∀ k ∈ Ico P.a (P.a + P.N), ∀ u, P.δ (P.inclA k u) =
        P.inclA k (P.dA k u) + P.inclB k (P.v k u) + P.inclB (k + P.step) (P.h k u)) ∧
        ∀ t u, P.δ (P.inclB t u) = P.inclB t (P.dB u) := by
  have iA (k : Ico P.a (P.a + P.N)) (u : α k →₀ ZMod 2) :
      mapDomain e (mapDomain (fun p => .inl ⟨k, p⟩) u) = P.inclA k u := by
    rw [← mapDomain_comp]
    exact congrArg (mapDomain · u) (funext (eA k))
  have iB (t : ℤ) (u : β →₀ ZMod 2) :
      mapDomain e (mapDomain (fun q => .inr ((t : ZMod P.m.natAbs), q)) u) = P.inclB t u := by
    rw [← mapDomain_comp]
    exact congrArg (mapDomain · u) (funext (eB t))
  have cA (k : Ico P.a (P.a + P.N)) (u : α k →₀ ZMod 2) :=
    labelledCone_source (ι := Ico P.a (P.a + P.N)) (κ := ZMod P.m.natAbs) (fun k => (k : ℤ))
      (fun k => (k + P.step : ℤ)) (fun k => hA k) hB (fun k => hv k) (fun k => hh k) k u
  have cB (t : ℤ) (u : β →₀ ZMod 2) :=
    labelledCone_copy (ι := Ico P.a (P.a + P.N)) (κ := ZMod P.m.natAbs) (fun k => (k : ℤ))
      (fun k => (k + P.step : ℤ)) (fun k => hA k) hB (fun k => hv k) (fun k => hh k) t u
  refine ⟨fun H => ⟨fun k hk u => ?_, fun t u => ?_⟩, fun H z => ?_⟩
  · have := H (mapDomain (fun p => .inl ⟨⟨k, hk⟩, p⟩) u)
    rwa [iA, cone, cA, mapDomain_add, mapDomain_add, iA, iB, iB] at this
  · have := H (mapDomain (fun q => .inr ((t : ZMod P.m.natAbs), q)) u)
    rwa [iB, cone, cB, iB] at this
  · induction z using Finsupp.induction_linear with
    | zero => simp
    | add y w hy hw => simp only [mapDomain_add, map_add, hy, hw]
    | single x c =>
      rcases x with ⟨k, p⟩ | ⟨t, q⟩
      · have h1 := cA k (single p c)
        have h2 := iA k (single p c)
        rw [mapDomain_single] at h1 h2
        rw [h1, h2, H.1 k k.2, mapDomain_add, mapDomain_add, iA, iB, iB]
      · obtain ⟨t, rfl⟩ := ZMod.intCast_surjective t
        have h1 := cB t (single q c)
        have h2 := iB t (single q c)
        rw [mapDomain_single] at h1 h2
        rw [h1, h2, H.2, iB]

/-- **Cyclic cones.**  A cyclic cone of complexes and chain maps obeys its laws exactly when it is
an official cone on another basis: the sources have the labels in `[a, a + N)`, the copies of the
target have labels modulo `m`, with `N = m + step`, and the source with the label `k` is mapped to
the copies with the labels `k` and `k + step`.  The variable is then that of the labelled
complexes. -/
theorem isLawful_iff (hA : ∀ k, P.dA k ∘ₗ P.dA k = 0) (hB : P.dB ∘ₗ P.dB = 0)
    (hv : ∀ k, P.v k ∘ₗ P.dA k = P.dB ∘ₗ P.v k) (hh : ∀ k, P.h k ∘ₗ P.dA k = P.dB ∘ₗ P.h k) :
    P.IsLawful ↔ 0 < P.m ∧ P.N = P.m + P.step ∧
      (∃ e : (Σ k : Ico P.a (P.a + P.N), α k) ⊕ ZMod P.m.natAbs × β ≃ X,
        (∀ k p, e (.inl ⟨k, p⟩) = P.placeA k p) ∧ (∀ (t : ℤ) q, e (.inr (t, q)) = P.placeB t q) ∧
          ∀ z, P.δ (mapDomain e z) = mapDomain e (cone P hA hB hv hh z)) ∧
        (∀ k ∈ Ico P.a (P.a + P.N), ∀ u, P.U (P.inclA k u) = P.inclA k (P.UA k u)) ∧
          ∀ t u, P.U (P.inclB t u) = P.inclB t (P.UB u) := by
  constructor
  · intro L
    have : NeZero P.m.natAbs := ⟨Int.natAbs_ne_zero.2 L.pos.ne'⟩
    have eB : ∀ t : ℤ, P.placeB ((t : ZMod P.m.natAbs).cast : ℤ) = P.placeB t := fun t =>
      L.placeB_congr <| Int.natAbs_dvd.1 <|
        (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (ZMod.intCast_zmod_cast _).symm
    let f : (Σ k : Ico P.a (P.a + P.N), α k) ⊕ ZMod P.m.natAbs × β → X :=
      Sum.elim (fun p => P.placeA p.1 p.2) fun q => P.placeB q.1.cast q.2
    have hf : Function.Bijective f := by
      refine ⟨?_, fun x => ?_⟩
      · rintro (⟨k, p⟩ | ⟨t, q⟩) (⟨k', p'⟩ | ⟨t', q'⟩) h
        · obtain ⟨h1, h2⟩ := L.placeA_inj k k.2 k' k'.2 p p' h
          obtain rfl : k = k' := Subtype.ext h1
          rw [eq_of_heq h2]
        · exact (L.placeA_ne_placeB k k.2 _ p q' h).elim
        · exact (L.placeA_ne_placeB k' k'.2 _ p' q h.symm).elim
        · obtain ⟨h1, rfl⟩ := L.placeB_inj _ _ q q' h
          have h2 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 (Int.natAbs_dvd.2 h1)
          rw [ZMod.intCast_zmod_cast, ZMod.intCast_zmod_cast] at h2
          exact congrArg (fun t => Sum.inr (t, q)) h2.symm
      · rcases L.exhaust x with ⟨k, hk, p, rfl⟩ | ⟨t, q, rfl⟩
        · exact ⟨.inl ⟨⟨k, hk⟩, p⟩, rfl⟩
        · exact ⟨.inr (t, q), congrFun (eB t) q⟩
    exact ⟨L.pos, L.N_eq, ⟨.ofBijective f hf, fun _ _ => rfl, fun t q => congrFun (eB t) q,
      (forall_mapDomain_iff hA hB hv hh (fun _ _ => rfl) fun t q => congrFun (eB t) q).2
        ⟨L.δ_inclA, L.δ_inclB⟩⟩, L.U_inclA, L.U_inclB⟩
  · rintro ⟨hm, hN, ⟨e, eA, eB, hδ⟩, hU⟩
    rw [forall_mapDomain_iff hA hB hv hh eA eB] at hδ
    exact {
      pos := hm
      N_eq := hN
      periodic := fun t => funext fun q => by
        rw [← eB, ← eB, (ZMod.intCast_eq_intCast_iff_dvd_sub t (t + P.m) _).2]
        exact Int.natAbs_dvd.2 ⟨1, by ring⟩
      placeA_inj := fun k hk k' hk' p p' h => by
        have := e.injective ((eA ⟨k, hk⟩ p).trans (h.trans (eA ⟨k', hk'⟩ p').symm))
        simpa using this
      placeB_inj := fun t t' q q' h => by
        have := e.injective ((eB t q).trans (h.trans (eB t' q').symm))
        rw [Sum.inr.injEq, Prod.mk.injEq] at this
        exact ⟨Int.natAbs_dvd.1 ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 this.1.symm), this.2⟩
      placeA_ne_placeB := fun k hk t p q h =>
        nomatch e.injective ((eA ⟨k, hk⟩ p).trans (h.trans (eB t q).symm))
      exhaust := fun x => by
        obtain ⟨⟨k, p⟩ | ⟨t, q⟩, rfl⟩ := e.surjective x
        · exact .inl ⟨k, k.2, p, (eA k p).symm⟩
        · obtain ⟨t, rfl⟩ := ZMod.intCast_surjective t
          exact .inr ⟨t, q, (eB t q).symm⟩
      δ_inclA := hδ.1
      δ_inclB := hδ.2
      U_inclA := hU.1
      U_inclB := hU.2 }

end Published3.Links.CyclicCone
