/-
Maps to the tautological bundle from unordered linear forms.
-/
import Canon.Lemmas.GromovWitten.ChernClass.Frames.Linear
import Canon.Lemmas.GromovWitten.FrameBundle.Classify
import Canon.Lemmas.GromovWitten.FrameBundle.Orbibundle

/-!
# Maps to the tautological bundle

An unordered family of linear forms on the fibres of a complex vector bundle, without a common zero,
is a map to the tautological bundle over the subspaces of `ℂ^κ` up to the permutations of `κ`.

## Main definitions

* `GromovWitten.permRep κ`: the permutations of `κ` act on the families of numbers.

## Main results

* `GromovWitten.IsOrbibundleAtlas.exists_frameMap`: the map to the tautological bundle.
-/

open Set Function Topology

noncomputable section

namespace GromovWitten

/-- The permutations of `κ` act on the families of numbers indexed by `κ`. -/
def permRep (κ : Type) [Fintype κ] : Equiv.Perm κ →* ((κ → ℂ) ≃L[ℂ] (κ → ℂ)) where
  toFun σ := (LinearEquiv.funCongrLeft ℂ ℂ σ⁻¹).toContinuousLinearEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

variable {V B κ : Type} [TopologicalSpace V] [TopologicalSpace B] [MulAction ℂ V] [Fintype κ]
  {r : ℕ} {ι : Type} {U : ι → Type} [∀ i, TopologicalSpace (U i)] {p : C(V, B)}
  {φ : ∀ i, C(U i, B)} {ψ : ∀ i, C(U i × (Fin r → ℂ), V)}

/-- Permuted families agree up to their order. -/
theorem mk_permRep (σ : Equiv.Perm κ) (a : κ → ℂ) :
    Unordered.mk (permRep κ σ a) = Unordered.mk a :=
  (Unordered.mk_eq_mk_iff.2 ⟨σ⁻¹, rfl⟩).symm

/-- Families of numbers that agree up to their order. -/
theorem exists_permRep_eq {a b : κ → ℂ} (h : Unordered.mk a = Unordered.mk b) :
    ∃ σ, permRep κ σ a = b := by
  obtain ⟨σ, hσ⟩ := Unordered.mk_eq_mk_iff.1 h
  exact ⟨σ⁻¹, hσ⟩

omit [MulAction ℂ V] in
/-- Unordered linear forms, in some order. -/
theorem IsFibrewiseLinear.isFormFamily {f : C(V, Unordered κ)} (hf : IsFibrewiseLinear ψ f) :
    IsFormFamily (permRep κ) ψ fun x => Quotient.out (f x) where
  eventually x N hN := by
    have h := Unordered.isOpenQuotientMap_mk.isOpenMap.image_mem_nhds hN
    rw [show Unordered.mk (Quotient.out (f x)) = f x from Quotient.out_eq _] at h
    filter_upwards [f.continuous.continuousAt.preimage_mem_nhds h] with x' hx'
    obtain ⟨a, ha, hx'⟩ := hx'
    obtain ⟨σ, rfl⟩ := exists_permRep_eq ((Quotient.out_eq (f x')).trans hx'.symm)
    exact ⟨σ, ha⟩
  linear i u := by
    obtain ⟨A, -, hA⟩ := hf i u
    exact ⟨LinearMap.toContinuousLinearMap A, fun y =>
      exists_permRep_eq ((Quotient.out_eq _).trans (hA y))⟩

namespace IsOrbibundleAtlas

variable (h : IsOrbibundleAtlas p φ ψ)

include h

/-- Every vector lies in a chart. -/
theorem exists_eq (x : V) : ∃ i u y, ψ i (u, y) = x := by
  obtain ⟨i, u, hu⟩ := h.exists_mem_range (p x)
  obtain ⟨⟨u, y⟩, hx⟩ := (h.isOrbibundleChart i).2.2.1.symm.subset ⟨u, hu⟩
  exact ⟨i, u, y, hx⟩

/-- The projection of a complex vector bundle is open. -/
theorem isOpenQuotientMap : IsOpenQuotientMap p := by
  refine ⟨fun b => ?_, p.continuous, fun O hO => ?_⟩
  · obtain ⟨i, u, rfl⟩ := h.exists_mem_range b
    exact ⟨ψ i (u, 0), (h.isOrbibundleChart i).2.2.2.1 u 0⟩
  · convert isOpen_iUnion fun i => (h.isOrbibundleChart i).1 _
      (isOpenMap_fst _ (hO.preimage (ψ i).continuous)) using 1
    ext b
    rw [mem_iUnion]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, u, y, rfl⟩ := h.exists_eq x
      exact ⟨i, u, ⟨(u, y), hx, rfl⟩, ((h.isOrbibundleChart i).2.2.2.1 u y).symm⟩
    · rintro ⟨i, _, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨ψ i q, hq, (h.isOrbibundleChart i).2.2.2.1 q.1 q.2⟩

/-- Multiples of vectors in a chart. -/
theorem smul_eq (a : ℂ) (i : ι) (u : U i) (y : Fin r → ℂ) : a • ψ i (u, y) = ψ i (u, a • y) :=
  ((h.isOrbibundleChart i).2.2.2.2.1 a u y).symm

/-- A fibre has one zero vector. -/
theorem zero_smul_eq_of_eq {x x' : V} (hx : p x = p x') : (0 : ℂ) • x = (0 : ℂ) • x' := by
  obtain ⟨i, u, y, rfl⟩ := h.exists_eq x
  obtain ⟨j, v, z, rfl⟩ := h.exists_eq x'
  rw [(h.isOrbibundleChart i).2.2.2.1, (h.isOrbibundleChart j).2.2.2.1] at hx
  obtain ⟨A, hA⟩ := h.exists_linearEquiv i j u v hx
  rw [h.smul_eq, h.smul_eq, zero_smul, zero_smul, hA, map_zero]

/-- **Unordered linear forms** without a common zero are a map to the tautological bundle. -/
theorem exists_frameMap {f : C(V, Unordered κ)} (hf : IsFibrewiseLinear ψ f) :
    ∃ (F : C(V, FrameSpace (permRep κ) r Unit)) (F₀ : C(B, FrameSpace (permRep κ) r Empty)),
      (∀ (a : ℂ) x, F (a • x) = (frameBundle (permRep κ) r).scale a (F x)) ∧
      (∀ x, (frameBundle (permRep κ) r).scale 0 (F x) = F x → (0 : ℂ) • x = x) ∧
      (∀ x, (frameBundle (permRep κ) r).proj (F x) = F₀ (p x)) ∧
      ∀ i u (A : InjectiveMap (κ → ℂ) r), (∀ y, f (ψ i (u, y)) = .mk (A.1 y)) →
        ∀ y, F (ψ i (u, y)) = .mk _ A fun _ => y := by
  have hL := hf.isFormFamily
  obtain ⟨Φ, hΦ⟩ := hL.exists_classifyingMap (O := univ) (fun x _ hx => by
    obtain ⟨i, u, y, rfl⟩ := h.exists_eq x
    obtain ⟨A, hA, hAf⟩ := hf i u
    obtain ⟨σ, hσ⟩ := exists_permRep_eq ((Quotient.out_eq _).trans (hAf y))
    rw [hx, map_zero] at hσ
    rw [h.smul_eq, hA ((map_zero A).trans hσ).symm, smul_zero]) h.isOrbibundleChart
      h.exists_linearEquiv fun x _ => h.exists_eq x
  let F : C(V, FrameSpace (permRep κ) r Unit) := Φ.comp ⟨fun x => ⟨x, mem_univ _⟩, by fun_prop⟩
  have hF (i) (u : U i) (A : InjectiveMap (κ → ℂ) r) (hA : ∀ y, f (ψ i (u, y)) = .mk (A.1 y))
      (y) : F (ψ i (u, y)) = .mk _ A fun _ => y := by
    obtain ⟨σ, hσ⟩ := exists_forall_rho_eq (permRep κ) (F := hL.fibreMap i u) (F' := A.1)
      fun y => exists_permRep_eq (by
        obtain ⟨τ, hτ⟩ := hL.exists_rho_eq i u y
        rw [← hτ, mk_permRep]
        exact (Quotient.out_eq _).trans (hA y))
    exact (hΦ i u y trivial trivial).trans (FrameSpace.mk_eq_mk_iff.2 ⟨σ, 1, hσ, fun _ => rfl⟩)
  have hF' (x) : ∃ i u y, ∃ A : InjectiveMap (κ → ℂ) r, ψ i (u, y) = x ∧
      ∀ a : ℂ, F (a • x) = .mk _ A fun _ => a • y := by
    obtain ⟨i, u, y, rfl⟩ := h.exists_eq x
    obtain ⟨A, hA, hAf⟩ := hf i u
    exact ⟨i, u, y, ⟨LinearMap.toContinuousLinearMap A, hA⟩, rfl, fun a => by
      rw [h.smul_eq, hF i u ⟨LinearMap.toContinuousLinearMap A, hA⟩ hAf]⟩
  have hs' (a : ℂ) (A : InjectiveMap (κ → ℂ) r) (y : Fin r → ℂ) :
      (frameBundle (permRep κ) r).scale a (.mk _ A fun _ => y) = .mk _ A fun _ => a • y :=
    congrArg (FrameSpace.mk _ A) (funext fun _ => Fintype.sum_unique _)
  have hs (a : ℂ) (x) : F (a • x) = (frameBundle (permRep κ) r).scale a (F x) := by
    obtain ⟨i, u, y, A, -, hA⟩ := hF' x
    rw [hA, ← one_smul ℂ x, hA, hs', one_smul]
  let f₀ : C(V, FrameSpace (permRep κ) r Empty) := (frameBundle (permRep κ) r).proj.comp F
  have h0 (x) : f₀ x = f₀ ((0 : ℂ) • x) := by
    obtain ⟨i, u, y, A, -, hA⟩ := hF' x
    change (frameBundle (permRep κ) r).proj (F x) = (frameBundle (permRep κ) r).proj (F _)
    rw [← one_smul ℂ x, hA, smul_smul, hA]
    exact congrArg (FrameSpace.mk _ A) (Subsingleton.elim _ _)
  have hf₀ : FactorsThrough f₀ p := fun x x' hx =>
    (h0 x).trans ((congrArg f₀ (h.zero_smul_eq_of_eq hx)).trans (h0 x').symm)
  have hq : IsQuotientMap p := h.isOpenQuotientMap.isQuotientMap
  refine ⟨F, hq.lift f₀ hf₀, hs, fun x hx => ?_,
    fun x => (DFunLike.congr_fun (hq.lift_comp f₀ hf₀) x).symm, hF⟩
  obtain ⟨i, u, y, A, rfl, hA⟩ := hF' x
  rw [← one_smul ℂ (ψ i (u, y)), ← hs, smul_smul, mul_one, hA, hA] at hx
  obtain ⟨σ, B, -, hB⟩ := FrameSpace.mk_eq_mk_iff.1 hx
  have hy := hB ()
  rw [zero_smul, map_zero, one_smul] at hy
  rw [h.smul_eq, ← hy, smul_zero]

end IsOrbibundleAtlas

end GromovWitten
