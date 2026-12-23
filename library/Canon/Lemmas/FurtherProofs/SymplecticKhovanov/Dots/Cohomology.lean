/-
The cohomology of a complex with operators.
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Circles.Same

/-!
# Spaces with dots as cohomology

A graded complex with operators of degree two that commute with its differential has a space with
dots as its cohomology, and this space is unique.

## Main definitions

* `SeidelSmith.DottedSpace.IsClassMap V C d q`: `q` gives the classes of the cycles of a complex.
* `SeidelSmith.DottedSpace.IsDot V d q p X`: the operator `X` becomes the dot `p` of the classes.

## Main results

* `SeidelSmith.DottedSpace.exists_isClassMap`: the cohomology exists.
* `SeidelSmith.DottedSpace.IsClassMap.isSame`: isomorphic complexes.
-/

open Function Module

namespace SeidelSmith

attribute [local instance] DottedSpace.addCommGroup DottedSpace.module

namespace DottedSpace

variable {F : Type} [Field F]

variable {M N : Type*} [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]

/-- The space `V` is the cohomology of the complex with the parts `C` and the differential `d`, and
`q` gives the classes of the cycles. -/
structure IsClassMap (V : DottedSpace F) (C : ℤ → Submodule F M) (d : M →ₗ[F] M)
    (q : M →ₗ[F] V.carrier) : Prop where
  mem_part_iff : ∀ k v, v ∈ V.part k ↔ ∃ z ∈ C k, d z = 0 ∧ q z = v
  eq_zero_iff : ∀ z, d z = 0 → (q z = 0 ↔ z ∈ LinearMap.range d)

/-- The operator `X` on a complex becomes the dot `p` of the classes of cycles. -/
def IsDot (V : DottedSpace F) (d : M →ₗ[F] M) (q : M →ₗ[F] V.carrier) (p : ℕ) (X : M →ₗ[F] M) :
    Prop :=
  ∀ z, d z = 0 → d (X z) = 0 ∧ q (X z) = V.dot p (q z)

variable {V W : DottedSpace F} {C : ℤ → Submodule F M} {d X X' : M →ₗ[F] M} {q : M →ₗ[F] V.carrier}
  {C' : ℤ → Submodule F N} {d' : N →ₗ[F] N} {q' : N →ₗ[F] W.carrier} {s : ℤ}

/-- Every element is the class of a cycle. -/
theorem IsClassMap.exists_cycle (h : V.IsClassMap C d q) (v : V.carrier) :
    ∃ z, d z = 0 ∧ q z = v := by
  have h1 : ⨆ k, V.part k ≤ (LinearMap.ker d).map q := iSup_le fun k v hv =>
    let ⟨z, _, hz, hv⟩ := (h.mem_part_iff k v).1 hv
    ⟨z, hz, hv⟩
  exact h1 (V.isInternal.submodule_iSup_eq_top ▸ Submodule.mem_top)

theorem IsClassMap.finite [Module.Finite F M] (h : V.IsClassMap C d q) :
    Module.Finite F V.carrier :=
  .of_surjective q fun v => (h.exists_cycle v).imp fun _ h => h.2

/-- A map of complexes that commutes with the operators up to boundaries gives a map of
cohomology. -/
theorem IsClassMap.exists_map (h : V.IsClassMap C d q) (h' : W.IsClassMap C' d' q')
    (f : M →ₗ[F] N) (hf : ∀ z, d z = 0 → d' (f z) = 0) (hb : ∀ z, f (d z) ∈ LinearMap.range d')
    (hdeg : ∀ k, ∀ z ∈ C k, f z ∈ C' (k + s))
    (hX : ∀ p, ∃ X X', V.IsDot d q p X ∧ W.IsDot d' q' p X' ∧
      ∀ z, d z = 0 → f (X z) - X' (f z) ∈ LinearMap.range d') :
    ∃ g : V.carrier →ₗ[F] W.carrier, (∀ z, d z = 0 → g (q z) = q' (f z)) ∧
      (∀ k, ∀ x ∈ V.part k, g x ∈ W.part (k + s)) ∧ ∀ p x, g (V.dot p x) = W.dot p (g x) := by
  let r : LinearMap.ker d →ₗ[F] V.carrier := q.domRestrict _
  have hr : Surjective r := fun v => let ⟨z, hz, hv⟩ := h.exists_cycle v; ⟨⟨z, hz⟩, hv⟩
  let φ := (LinearMap.ker r).liftQ ((q' ∘ₗ f).domRestrict (LinearMap.ker d)) fun z hz => by
    obtain ⟨w, hw⟩ := (h.eq_zero_iff z.1 z.2).1 hz
    exact (h'.eq_zero_iff _ (hf z.1 z.2)).2 (hw ▸ hb w)
  let g := φ ∘ₗ (r.quotKerEquivOfSurjective hr).symm.toLinearMap
  have hg : ∀ z, d z = 0 → g (q z) = q' (f z) := fun z hz => by
    have h1 : (r.quotKerEquivOfSurjective hr).symm (q z) = Submodule.Quotient.mk ⟨z, hz⟩ :=
      (LinearEquiv.symm_apply_eq _).2 rfl
    exact (congrArg φ h1).trans (Submodule.liftQ_apply _ _ _)
  refine ⟨g, hg, fun k v hv => ?_, fun p v => ?_⟩
  · obtain ⟨z, hzk, hz, rfl⟩ := (h.mem_part_iff k v).1 hv
    exact (h'.mem_part_iff _ _).2 ⟨f z, hdeg k z hzk, hf z hz, (hg z hz).symm⟩
  · obtain ⟨z, hz, rfl⟩ := h.exists_cycle v
    obtain ⟨X, X', hp, hp', hX⟩ := hX p
    obtain ⟨h1, h2⟩ := hp z hz
    obtain ⟨h3, h4⟩ := hp' (f z) (hf z hz)
    rw [← h2, hg _ h1, hg z hz, ← h4, ← sub_eq_zero, ← map_sub]
    exact (h'.eq_zero_iff _ (by rw [map_sub, hf _ h1, h3, sub_zero])).2 (hX z hz)

/-- **Isomorphic complexes** have isomorphic cohomology. -/
theorem IsClassMap.isSame (h : V.IsClassMap C d q) (h' : W.IsClassMap C' d' q') (e : M ≃ₗ[F] N)
    (he : ∀ z, e (d z) = d' (e z)) (hdeg : ∀ k, ∀ z ∈ C k, e z ∈ C' (k + s))
    (hX : ∀ p, ∃ X X', V.IsDot d q p X ∧ W.IsDot d' q' p X' ∧
      ∀ z, d z = 0 → e (X z) - X' (e z) ∈ LinearMap.range d') : V.IsSame W s := by
  have hf : ∀ z, d z = 0 → d' (e z) = 0 := fun z hz => by rw [← he, hz, map_zero]
  obtain ⟨g, hg, hg'⟩ := h.exists_map h' e.toLinearMap hf (fun z => ⟨e z, (he z).symm⟩) hdeg hX
  refine ⟨.ofBijective g ⟨(injective_iff_map_eq_zero g).2 fun v hv => ?_, fun w => ?_⟩, hg'⟩
  · obtain ⟨z, hz, rfl⟩ := h.exists_cycle v
    obtain ⟨w, hw⟩ := (h'.eq_zero_iff _ (hf z hz)).1 ((hg z hz).symm.trans hv)
    exact (h.eq_zero_iff z hz).2 ⟨e.symm w, e.injective (by rw [he, e.apply_symm_apply]; exact hw)⟩
  · obtain ⟨z, hz, rfl⟩ := h'.exists_cycle w
    have h1 : d (e.symm z) = 0 := e.injective (by rw [he, e.apply_symm_apply, hz, map_zero])
    exact ⟨q (e.symm z), (hg _ h1).trans (congrArg q' (e.apply_symm_apply z))⟩

/-- **The cohomology exists.** -/
theorem exists_isClassMap {M : Type} [AddCommGroup M] [Module F M] {C : ℤ → Submodule F M}
    {d : M →ₗ[F] M} {X : ℕ → M →ₗ[F] M} (hC : DirectSum.IsInternal C)
    (hd : ∀ k, ∀ z ∈ C k, d z ∈ C (k + 1)) (hX : ∀ p, X p ∘ₗ d = d ∘ₗ X p)
    (hXd : ∀ p k, ∀ z ∈ C k, X p z ∈ C (k + 2)) :
    ∃ (V : DottedSpace F) (q : M →ₗ[F] V.carrier),
      V.IsClassMap C d q ∧ ∀ p, V.IsDot d q p (X p) := by
  classical
  let _ := hC.chooseDecomposition
  let c (k : ℤ) : M →ₗ[F] M := (C k).subtype ∘ₗ DirectSum.component F ℤ (fun k => C k) k ∘ₗ
    (DirectSum.decomposeLinearEquiv C).toLinearMap
  have hc : ∀ k, ∀ z ∈ C k, c k z = z := fun k z hz => DirectSum.decompose_of_mem_same _ hz
  have hc' : ∀ j k, j ≠ k → ∀ z ∈ C j, c k z = 0 := fun j k hjk z hz =>
    DirectSum.decompose_of_mem_ne _ hz hjk
  have hcd : ∀ k z, c (k + 1) (d z) = d (c k z) := fun k z => by
    induction z using DirectSum.Decomposition.inductionOn C with
    | zero => simp
    | @homogeneous j z =>
      obtain rfl | hj := eq_or_ne j k
      · rw [hc _ _ z.2, hc _ _ (hd _ _ z.2)]
      · rw [hc' _ _ hj _ z.2, hc' (j + 1) _ (by omega) _ (hd _ _ z.2), map_zero]
    | add z w hz hw => simp only [map_add, hz, hw]
  have hcb : ∀ k, ∀ z ∈ LinearMap.range d, c k z ∈ LinearMap.range d := by
    rintro k _ ⟨w, rfl⟩
    exact ⟨c (k - 1) w, by rw [← hcd, sub_add_cancel]⟩
  let B : Submodule F (LinearMap.ker d) := (LinearMap.range d).comap (LinearMap.ker d).subtype
  have hB : ∀ z : LinearMap.ker d, B.mkQ z = 0 ↔ z.1 ∈ LinearMap.range d := fun z =>
    Submodule.Quotient.mk_eq_zero _
  let part (k : ℤ) : Submodule F (LinearMap.ker d ⧸ B) :=
    ((C k).comap (LinearMap.ker d).subtype).map B.mkQ
  have hpart : DirectSum.IsInternal part := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨fun k => Submodule.disjoint_def.2 ?_, eq_top_iff.2 ?_⟩
    · rintro _ ⟨z, hz, rfl⟩ h
      have h1 : ⨆ j, ⨆ (_ : j ≠ k), part j ≤
          ((LinearMap.range d).comap (c k ∘ₗ (LinearMap.ker d).subtype)).map B.mkQ :=
        iSup₂_le fun j hj => Submodule.map_mono fun w hw => by
          rw [Submodule.mem_comap, LinearMap.comp_apply, hc' j k hj _ hw]
          exact Submodule.zero_mem _
      obtain ⟨w, hw, hwz⟩ := h1 h
      rw [← sub_eq_zero, ← map_sub, hB] at hwz
      have h2 := hcb k _ hwz
      have h3 : c k (w - z).1 = c k w.1 - z.1 :=
        (map_sub (c k) w.1 z.1).trans (by rw [hc k z.1 hz])
      rw [h3] at h2
      exact (hB z).2 (by simpa using (LinearMap.range d).sub_mem hw h2)
    · rintro v -
      obtain ⟨z, rfl⟩ := B.mkQ_surjective v
      have h1 : z = ∑ k ∈ (DirectSum.decompose C z.1).support,
          ⟨c k z.1, by rw [LinearMap.mem_ker, ← hcd, z.2, map_zero]⟩ := Subtype.ext (by
        rw [AddSubmonoidClass.coe_finsetSum]
        exact (DirectSum.sum_support_decompose C z.1).symm)
      rw [h1, map_sum]
      exact Submodule.sum_mem _ fun k _ =>
        Submodule.mem_iSup_of_mem k ⟨_, SetLike.coe_mem (DirectSum.decompose C z.1 k), rfl⟩
  have hXk : ∀ p z, d z = 0 → d (X p z) = 0 := fun p z hz => by
    have h := LinearMap.congr_fun (hX p) z
    simp only [LinearMap.comp_apply, hz, map_zero] at h
    exact h.symm
  let Y (p : ℕ) : End F (LinearMap.ker d) := (X p).restrict fun z hz => hXk p z hz
  have hY : ∀ p, B ≤ B.comap (Y p) := by
    rintro p z ⟨w, hw⟩
    exact ⟨X p w, (LinearMap.congr_fun (hX p) w).symm.trans (congrArg (X p) hw)⟩
  obtain ⟨q, hq⟩ := (B.mkQ).exists_extend
  have hq : ∀ z (hz : d z = 0), q z = B.mkQ ⟨z, hz⟩ := fun z hz => LinearMap.congr_fun hq ⟨z, hz⟩
  refine ⟨⟨LinearMap.ker d ⧸ B, part, fun p => B.mapQ B (Y p) (hY p), hpart, ?_⟩, q,
    ⟨fun k v => ?_, fun z hz => ?_⟩, fun p z hz => ⟨hXk p z hz, ?_⟩⟩
  · rintro p k _ ⟨z, hz, rfl⟩
    exact ⟨Y p z, hXd p k _ hz, rfl⟩
  · constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, z.2, hq _ z.2⟩
    · rintro ⟨z, hz, h, rfl⟩
      exact ⟨⟨z, h⟩, hz, (hq z h).symm⟩
  · rw [hq z hz]
    exact hB _
  · rw [hq z hz]
    exact hq _ _

end DottedSpace

end SeidelSmith
