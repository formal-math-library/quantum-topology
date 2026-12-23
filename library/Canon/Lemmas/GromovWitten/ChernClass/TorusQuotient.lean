/-
The lines of an orbibundle as the quotient of its vectors by the multiplicative group.
-/
import Canon.Lemmas.GromovWitten.ChernClass.LinearSlice
import Canon.Lemmas.GromovWitten.ChernClass.Relation
import Canon.Lemmas.StableMappingClass.Recon.Gysin.PsiClasses

/-!
# The lines of an orbibundle

The vectors other than zero of an orbibundle of weights one, up to scalars, have linear slices with
finite groups.  So the homotopy quotient of the vectors has the cohomology of the space of lines.

## Main results

* `GromovWitten.Orbibundle.isTorusQuotient_nonzero`.
* `GromovWitten.Orbibundle.isChernClasses_iff`.
-/

open AlgebraicTopology Set Topology StableMappingClass.Recon StableMappingClass.Moduli Polynomial

noncomputable section

namespace GromovWitten

/-- A slice in a vector space of finite dimension is one in coordinates. -/
theorem exists_slice_of_finiteDimensional {ι P X M Γ : Type} [TopologicalSpace P]
    [TopologicalSpace X] [MulAction (ι → ℂˣ) P] (p : C(P, X)) (x : X) [NormedAddCommGroup M]
    [NormedSpace ℂ M] [FiniteDimensional ℂ M] [Group Γ] [Finite Γ] (F : Γ →* (M →L[ℂ] M))
    (χ : Γ →* (ι → ℂˣ)) {B : Set M} (hB : IsOpen B) (hF : ∀ γ, ∀ v ∈ B, F γ v ∈ B) (s : C(↥B, P))
    (hx : x ∈ range (p ∘ s)) (ho : IsOpenMap fun a : (ι → ℂˣ) × ↥B => a.1 • s a.2)
    (h : ∀ (t : ι → ℂˣ) (b b' : ↥B), t • s b = s b' ↔ ∃ γ, F γ b.1 = b'.1 ∧ χ γ = t) :
    ∃ (d : ℕ) (Γ : Type) (_ : Group Γ) (_ : Finite Γ)
      (act : Γ →* ((Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ))) (χ : Γ →* (ι → ℂˣ)) (B : Set (Fin d → ℂ)),
      IsOpen B ∧ (∀ γ, ∀ v ∈ B, act γ v ∈ B) ∧ ∃ s : C(↥B, P), x ∈ range (p ∘ s) ∧
        IsOpenMap (fun a : (ι → ℂˣ) × ↥B => a.1 • s a.2) ∧
        ∀ (t : ι → ℂˣ) (b b' : ↥B), t • s b = s b' ↔ ∃ γ, act γ b.1 = b'.1 ∧ χ γ = t := by
  let θ : M ≃L[ℂ] (Fin (Module.finrank ℂ M) → ℂ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let F' : Γ →* ((Fin (Module.finrank ℂ M) → ℂ) →L[ℂ] (Fin (Module.finrank ℂ M) → ℂ)) :=
    { toFun := fun γ => (θ : M →L[ℂ] _).comp ((F γ).comp (θ.symm : _ →L[ℂ] M))
      map_one' := by
        rw [map_one]
        ext v
        simp
      map_mul' := fun γ γ' => by
        rw [map_mul]
        ext v
        simp }
  let j : ↥(θ.symm ⁻¹' B) ≃ₜ ↥B := θ.symm.toHomeomorph.subtype fun _ => Iff.rfl
  have hF' : ∀ γ v, θ.symm (F' γ v) = F γ (θ.symm v) := fun γ v => θ.symm_apply_apply _
  refine ⟨_, Γ, ‹_›, ‹_›, (ContinuousLinearEquiv.unitsEquiv ℂ _).toMonoidHom.comp F'.toHomUnits, χ,
    θ.symm ⁻¹' B, hB.preimage θ.symm.continuous, fun γ v hv => ?_, s.comp j, ?_,
    ho.comp (IsOpenMap.id.prodMap j.isOpenMap), fun t b b' => (h t (j b) (j b')).trans
      (exists_congr fun γ => and_congr_left fun _ => ?_)⟩
  · exact mem_of_eq_of_mem (s := B) (hF' γ v) (hF γ _ hv)
  · obtain ⟨b, hb⟩ := hx
    exact ⟨j.symm b, (congrArg (p ∘ s) (j.apply_symm_apply b)).trans hb⟩
  · exact (Eq.congr_left (hF' γ b.1)).symm.trans θ.symm.injective.eq_iff

namespace Orbibundle

attribute [local instance] nonzeroSeqAction

variable {D m : ℕ} {B : Type} [TopologicalSpace B] {chart : B → OrbifoldChart D B}
  {w : Fin (m + 1) → ℕ} (E : Orbibundle chart w)

/-- The action of the scalars in a chart, for weights one. -/
theorem weightScale_one {v : ℕ} {w : Fin v → ℕ} (hw : ∀ i, w i = 1) (t : ℂ) (y : Fin v → ℂ) :
    weightScale w t y = t • y :=
  funext fun i => by rw [weightScale, hw, pow_one, Pi.smul_apply, smul_eq_mul]

/-- **The vectors other than zero of an orbibundle of weights one** have linear slices for the
action of the scalars. -/
theorem isTorusQuotient_nonzero (hw : ∀ i, w i = 1) {X : Type} [TopologicalSpace X]
    (q : C(↥E.nonzero, X)) (ho : IsOpenMap q) (hs : Function.Surjective q)
    (hq : ∀ a b, q a = q b ↔ ∃ t : Unit → ℂˣ, t • a = b) : IsTorusQuotient (ι := Unit) q := by
  refine ⟨ho, hs, hq, fun x => ?_⟩
  obtain ⟨⟨x, hx⟩, rfl⟩ := hs x
  let e := E.chartAt (E.proj x)
  obtain ⟨y₀, hy₀⟩ := E.exists_eq x
  have hy : y₀ ≠ 0 := fun h => hx ((congrArg (· ∈ range E.zero) hy₀).mp
    ((E.toFun_mem_range_zero e.zero_mem).2 h))
  obtain ⟨l, hl, hinv⟩ := exists_invariant_functional (ρ := e.rep) hy
  obtain ⟨N, hN, h0N, hNs, hNf⟩ := exists_slice_nhds hy hl hinv
  have := finite_lineStabilizer (ρ := e.rep) hy
  let F : lineStabilizer e.rep y₀ →*
      (((Fin D → ℂ) × l.ker) →L[ℂ] ((Fin D → ℂ) × l.ker)) :=
    { toFun := fun a => ((chart (E.proj x)).act a.1.2 : (Fin D → ℂ) →L[ℂ] (Fin D → ℂ)).prodMap
        (kernelRep e.rep l hinv a)
      map_one' := ContinuousLinearMap.ext fun v => Prod.ext
        (DFunLike.congr_fun (map_one (chart (E.proj x)).act) v.1)
        (DFunLike.congr_fun (map_one (kernelRep e.rep l hinv)) v.2)
      map_mul' := fun a b => ContinuousLinearMap.ext fun v => Prod.ext
        (DFunLike.congr_fun (map_mul (chart (E.proj x)).act a.1.2 b.1.2) v.1)
        (DFunLike.congr_fun (map_mul (kernelRep e.rep l hinv) a b) v.2) }
  let S : Set ((Fin D → ℂ) × l.ker) := {q | q.1 ∈ e.source ∧ q.2.1 ∈ N}
  have hS : IsOpen S := (e.isOpen_source.preimage continuous_fst).inter
    (hN.preimage (continuous_subtype_val.comp continuous_snd))
  have hl1 : ∀ z : l.ker, l (y₀ + z) = 1 := fun z => by
    rw [map_add, hl, show l z.1 = 0 from z.2, add_zero]
  let s : C(↥S, ↥E.nonzero) :=
    ⟨fun b => ⟨e.toFun (b.1.1, y₀ + b.1.2), fun h => by
      have h1 := hl1 b.1.2
      rw [(E.toFun_mem_range_zero b.2.1).1 h, map_zero] at h1
      exact zero_ne_one h1⟩,
    (e.continuousOn.comp_continuous (by fun_prop) fun b => ⟨b.2.1, mem_univ _⟩).subtype_mk _⟩
  let g : (Unit → ℂˣ) × ↥S → (Fin D → ℂ) × (Fin (m + 1) → ℂ) := fun a =>
    (a.2.1.1, (a.1 () : ℂ) • (y₀ + a.2.1.2.1))
  have hsg : ∀ a : (Unit → ℂˣ) × ↥S, (a.1 • s a.2).1 = e.toFun (g a) := fun a =>
    (E.scale_apply _ _ a.2.2.1 _ _).trans (by rw [weightScale_one hw])
  refine exists_slice_of_finiteDimensional q _ F
    { toFun := fun a _ => a.1.1, map_one' := rfl, map_mul' := fun _ _ => rfl } hS
    (fun a b hb => ⟨e.act_mem _ _ hb.1, hNs a.1 a.2 _ hb.2⟩) s ⟨⟨0, e.zero_mem, h0N⟩, ?_⟩ ?_ ?_
  · refine congrArg q (Subtype.ext ?_)
    change e.toFun (0, y₀ + 0) = x
    rw [add_zero]
    exact hy₀
  · have hg : IsOpenMap g := by
      let r : (Unit → ℂˣ) × (Fin D → ℂ) × l.ker ≃ₜ (Fin D → ℂ) × ℂˣ × l.ker :=
        { toFun := fun a => (a.2.1, a.1 (), a.2.2)
          invFun := fun a => (fun _ => a.2.1, a.1, a.2.2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact (IsOpenMap.id.prodMap (isOpenMap_smul_slice hl)).comp
        (r.isOpenMap.comp (IsOpenMap.id.prodMap hS.isOpenMap_subtype_val))
    intro O hO
    have h1 := (e.isOpen_image (g '' O) (by
      rintro _ ⟨a, -, rfl⟩
      exact ⟨a.2.2.1, mem_univ _⟩) (hg O hO)).preimage
        (continuous_subtype_val : Continuous fun z : ↥E.nonzero => z.1)
    convert h1 using 1
    ext z
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨_, ⟨a, ha, rfl⟩, (hsg a).symm⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, h⟩
      exact ⟨a, ha, Subtype.ext ((hsg a).trans h)⟩
  · intro t b b'
    have h1 : ∀ a ∈ lineStabilizer e.rep y₀, ∀ z,
        scaledRep e.rep a (y₀ + z) = y₀ + scaledRep e.rep a z := fun a ha z => by
      rw [map_add, show scaledRep e.rep a y₀ = y₀ from ha]
    have h2 : ∀ γ y, e.rep γ ((t () : ℂ) • y) = scaledRep e.rep (t (), γ) y := fun γ y =>
      map_smul (e.rep γ) _ _
    refine Subtype.ext_iff.trans ?_
    rw [hsg (t, b)]
    refine (e.eq_iff _ b.2.1 _ b'.2.1 _ _).trans ⟨fun ⟨γ, h3, h4⟩ => ?_, fun ⟨a, h3, h4⟩ => ?_⟩
    · rw [h2] at h4
      have ha := hNf (t (), γ) _ b.2.2 _ b'.2.2 b.1.2.2 b'.1.2.2 h4
      rw [h1 _ ha] at h4
      exact ⟨⟨_, ha⟩, Prod.ext h3 (Subtype.ext (add_left_cancel h4)), rfl⟩
    · subst h4
      refine ⟨a.1.2, congrArg Prod.fst h3, (h2 _ _).trans ((h1 _ a.2 _).trans ?_)⟩
      exact congrArg (y₀ + ·) (congrArg (fun q => q.2.1) h3)

/-- The map to the space of lines is open. -/
theorem isOpenMap_toCompletion (V : Type) [MulAction ℂ V] [TopologicalSpace V]
    [ContinuousSMul ℂ V] : IsOpenMap (CompletionCone.toCompletion V) := by
  intro O hO
  rw [← (CompletionCone.isQuotientMap_toCompletion V).isOpen_preimage,
    show CompletionCone.toCompletion V ⁻¹' (CompletionCone.toCompletion V '' O) =
      ⋃ t : Unit → ℂˣ, (t • ·) ⁻¹' O by
    ext q
    simp only [mem_preimage, mem_image, mem_iUnion]
    exact ⟨fun ⟨z, hz, h⟩ => (CompletionCone.toCompletion_eq_iff.1 h.symm).imp fun _ ht =>
        mem_of_eq_of_mem ht hz,
      fun ⟨t, ht⟩ => ⟨_, ht, (CompletionCone.toCompletion_eq_iff.2 ⟨t, rfl⟩).symm⟩⟩]
  exact isOpen_iUnion fun t => hO.preimage (continuous_const_smul t)

/-- The homotopy quotient of the cone has the cohomology of the projective completion. -/
theorem bijective_map_borelToCompletion (hw : ∀ i, w i = 1) (n : ℕ) : Function.Bijective
    (singularCohomologyB.map ℂ ℂ n (CompletionCone.borelToCompletion E.Total)) := by
  have h : IsTorusQuotient (ι := Unit) ((CompletionCone.toCompletion E.Total).comp
      (E.coneHomeomorph : C(↥E.addLine.nonzero, CompletionCone E.Total))) := by
    refine E.addLine.isTorusQuotient_nonzero (fun i => ?_) _
      ((isOpenMap_toCompletion _).comp E.coneHomeomorph.isOpenMap)
      (Quot.mk_surjective.comp E.coneHomeomorph.surjective) fun a b => ?_
    · induction i using Fin.addCases with
      | left i => rw [Fin.append_left, hw]
      | right i => rw [Fin.append_right]
    · refine CompletionCone.toCompletion_eq_iff.trans (exists_congr fun t => ?_)
      exact (Eq.congr_left (E.coneHomeomorph_smul t a)).symm.trans
        E.coneHomeomorph.injective.eq_iff
  have h' := h.of_homeomorph E.coneHomeomorph (Homeomorph.refl _) E.coneHomeomorph_smul
  convert h'.bijective_map_proj n using 3
  ext z
  obtain ⟨a, rfl⟩ := Quotient.mk_surjective z
  exact congrArg (CompletionCone.toCompletion E.Total) (E.coneHomeomorph.apply_symm_apply a.1).symm

/-- **The Chern classes of an orbibundle** of weights one are the coefficients of its equivariant
Euler class. -/
theorem isChernClasses_iff [CompactSpace B] [Nonempty B] [T2Space B] (hw : ∀ i, w i = 1)
    {c : ℕ → ComplexCohomology B} : IsChernClasses E.proj (m + 1) c ↔ (∀ j, m + 1 < j → c j = 0) ∧
      E.eulerPolynomial = ∑ j ∈ Finset.range (m + 2), C (c j) * X ^ (m + 1 - j) :=
  isChernClasses_iff_of_bijective hw (E.bijective_map_borelToCompletion hw)

end Orbibundle

end GromovWitten
