/-
The homology of the quotients of a complex by two homotopic relations.
-/
import Canon.Grid.MinusHomology
import Mathlib.Algebra.Algebra.Basic
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Quotients by homotopic relations

Let `d` be a differential on a module `C` over a commutative ring, and let `a` and `b` be elements
of the ring whose multiplications on `C` are homotopic.  If both are injective modulo an invariant
submodule `J`, then the quotients of `C` by `J + a C` and by `J + b C` have isomorphic homology.

## Main results

* `Published3.exists_linearEquiv_endHomology_mapQ`: the isomorphism.
-/

namespace Published3

open Grid

variable {R C : Type*} [CommRing R] [AddCommGroup C] [Module R C]

/-- One direction of the comparison: the class of `z`, with `d z - a q` in `J`, goes to the class of
`z - H q`. -/
private theorem exists_mapQ_map {d H : Module.End R C} {a b : R} {J K K' : Submodule R C}
    (hK : ∀ c, c ∈ K ↔ ∃ q, c - a • q ∈ J) (hK' : ∀ c, c ∈ K' ↔ ∃ q, c - b • q ∈ J)
    (hKd : K ≤ K.comap d) (hK'd : K' ≤ K'.comap d) (hdd : ∀ c, d (d c) = 0)
    (hJd : J ≤ J.comap d) (hJH : J ≤ J.comap H)
    (hH : ∀ c, d (H c) + H (d c) = (a - b) • c) (ha : ∀ c, a • c ∈ J → c ∈ J) :
    ∃ F : endHomology (K.mapQ K d hKd) →ₗ[R] endHomology (K'.mapQ K' d hK'd),
      ∀ (z q : C), d z - a • q ∈ J → ∀ hz : K.mapQ K d hKd (Submodule.Quotient.mk z) = 0,
        ∃ hz' : K'.mapQ K' d hK'd (Submodule.Quotient.mk (z - H q)) = 0,
          d (z - H q) - b • q ∈ J ∧
          F (Submodule.Quotient.mk ⟨Submodule.Quotient.mk z, hz⟩) =
            Submodule.Quotient.mk ⟨Submodule.Quotient.mk (z - H q), hz'⟩ := by
  have hdq : ∀ z q, d z - a • q ∈ J → d q ∈ J := fun z q h => by
    refine ha _ ?_
    have h1 := hJd h
    rw [Submodule.mem_comap, map_sub, hdd, zero_sub, map_smul] at h1
    exact neg_mem_iff.1 h1
  have hb : ∀ z q, d z - a • q ∈ J → d (z - H q) - b • q ∈ J := fun z q h => by
    have h2 : d (z - H q) - b • q = (d z - a • q) + H (d q) := by
      have h3 : d (H q) = (a - b) • q - H (d q) := eq_sub_of_add_eq (hH q)
      rw [map_sub, h3, sub_smul]
      abel
    rw [h2]
    exact J.add_mem h (hJH (hdq z q h))
  have hcyc : ∀ z q, d z - a • q ∈ J → K.mapQ K d hKd (Submodule.Quotient.mk z) = 0 :=
    fun z q h => by
      rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero, hK]
      exact ⟨q, h⟩
  have hcyc' : ∀ z q, d z - a • q ∈ J →
      K'.mapQ K' d hK'd (Submodule.Quotient.mk (z - H q)) = 0 := fun z q h => by
    rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero, hK']
    exact ⟨q, hb z q h⟩
  let W : Submodule R (C × C) :=
    J.comap (d ∘ₗ LinearMap.fst R C C - a • LinearMap.snd R C C)
  have hWz : ∀ w : W, d w.1.1 - a • w.1.2 ∈ J := fun w => w.2
  let π : W →ₗ[R] endHomology (K.mapQ K d hKd) :=
    Submodule.mkQ _ ∘ₗ (K.mkQ ∘ₗ LinearMap.fst R C C ∘ₗ W.subtype).codRestrict _
      fun w => hcyc _ _ (hWz w)
  let g : W →ₗ[R] endHomology (K'.mapQ K' d hK'd) :=
    Submodule.mkQ _ ∘ₗ (K'.mkQ ∘ₗ (LinearMap.fst R C C - H ∘ₗ LinearMap.snd R C C) ∘ₗ
      W.subtype).codRestrict _ fun w => hcyc' _ _ (hWz w)
  have hsurj : Function.Surjective π := by
    intro y
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have h := hy
    rw [LinearMap.mem_ker, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero, hK] at h
    obtain ⟨q, hq⟩ := h
    exact ⟨⟨(z, q), hq⟩, rfl⟩
  have hker : LinearMap.ker π ≤ LinearMap.ker g := by
    rintro ⟨⟨z, q⟩, hw⟩ hπ
    replace hw : d z - a • q ∈ J := hw
    have h : K.mkQ z ∈ LinearMap.range (K.mapQ K d hKd) := by
      have h0 : (Submodule.mkQ _) (⟨K.mkQ z, hcyc z q hw⟩ : LinearMap.ker (K.mapQ K d hKd)) =
          (0 : endHomology (K.mapQ K d hKd)) := LinearMap.mem_ker.1 hπ
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
      exact h0
    obtain ⟨y, hy⟩ := h
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [Submodule.mapQ_apply, Submodule.mkQ_apply, eq_comm, Submodule.Quotient.eq, hK] at hy
    obtain ⟨e, he⟩ := hy
    -- `z = d u + a e` modulo `J`, hence `q = d e` modulo `J`
    have hq : q - d e ∈ J := by
      refine ha _ ?_
      have h1 := J.sub_mem (hJd he) hw
      rw [map_sub, map_sub, hdd, sub_zero, map_smul] at h1
      have h2 : a • (q - d e) = d z - a • d e - (d z - a • q) := by
        rw [smul_sub]
        abel
      rwa [h2]
    refine (Submodule.Quotient.mk_eq_zero _).2 ⟨K'.mkQ (u + H e), ?_⟩
    change K'.mapQ K' d hK'd (Submodule.Quotient.mk (u + H e)) = K'.mkQ (z - H q)
    rw [Submodule.mapQ_apply, Submodule.mkQ_apply, eq_comm, Submodule.Quotient.eq, hK']
    refine ⟨e, ?_⟩
    have h3 : d (H e) = (a - b) • e - H (d e) := eq_sub_of_add_eq (hH e)
    have h4 : z - H q - d (u + H e) - b • e = (z - d u - a • e) - H (q - d e) := by
      rw [map_add d, h3, map_sub, sub_smul]
      abel
    rw [h4]
    exact J.sub_mem he (hJH hq)
  refine ⟨(LinearMap.ker π).liftQ g hker ∘ₗ
    (π.quotKerEquivOfSurjective hsurj).symm.toLinearMap,
    fun z q h hz => ⟨hcyc' z q h, hb z q h, ?_⟩⟩
  have hπ : Submodule.Quotient.mk ⟨Submodule.Quotient.mk z, hz⟩ =
      π.quotKerEquivOfSurjective hsurj (Submodule.Quotient.mk ⟨(z, q), h⟩) :=
    (LinearMap.quotKerEquivOfSurjective_apply_mk π hsurj ⟨(z, q), h⟩).symm
  rw [LinearMap.comp_apply, hπ, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rfl

/-- **Quotients by homotopic relations.**  Let `H` be a homotopy between the multiplications by `a`
and by `b` on a complex `C`, and let both be injective modulo a submodule `J` that the differential
and `H` preserve.  Then the homologies of the quotients by `J + a C` and by `J + b C` are
isomorphic. -/
theorem exists_linearEquiv_endHomology_mapQ {d H : Module.End R C} {a b : R}
    {J K K' : Submodule R C} (hK : ∀ c, c ∈ K ↔ ∃ q, c - a • q ∈ J)
    (hK' : ∀ c, c ∈ K' ↔ ∃ q, c - b • q ∈ J) (hKd : K ≤ K.comap d) (hK'd : K' ≤ K'.comap d)
    (hdd : ∀ c, d (d c) = 0) (hJd : J ≤ J.comap d) (hJH : J ≤ J.comap H)
    (hH : ∀ c, d (H c) + H (d c) = (a - b) • c) (ha : ∀ c, a • c ∈ J → c ∈ J)
    (hb : ∀ c, b • c ∈ J → c ∈ J) :
    Nonempty (endHomology (K.mapQ K d hKd) ≃ₗ[R] endHomology (K'.mapQ K' d hK'd)) := by
  obtain ⟨A, hA⟩ := exists_mapQ_map hK hK' hKd hK'd hdd hJd hJH hH ha
  obtain ⟨B, hB⟩ := exists_mapQ_map (H := -H) hK' hK hK'd hKd hdd hJd
    (fun c hc => J.neg_mem (hJH hc))
    (fun c => by
      rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg, ← neg_add, hH, ← neg_smul, neg_sub]) hb
  have hBA : B ∘ₗ A = LinearMap.id := LinearMap.ext fun y => by
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have h := hy
    rw [LinearMap.mem_ker, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero, hK] at h
    obtain ⟨q, hq⟩ := h
    obtain ⟨h1, h2, e1⟩ := hA z q hq hy
    obtain ⟨h3, -, e2⟩ := hB _ q h2 h1
    rw [LinearMap.comp_apply, e1, e2, LinearMap.id_apply]
    congr 2
    simp
  have hAB : A ∘ₗ B = LinearMap.id := LinearMap.ext fun y => by
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have h := hy
    rw [LinearMap.mem_ker, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero, hK'] at h
    obtain ⟨q, hq⟩ := h
    obtain ⟨h1, h2, e1⟩ := hB z q hq hy
    obtain ⟨h3, -, e2⟩ := hA _ q h2 h1
    rw [LinearMap.comp_apply, e1, e2, LinearMap.id_apply]
    congr 2
    simp
  exact ⟨LinearEquiv.ofLinearMap A B hAB hBA⟩

end Published3
