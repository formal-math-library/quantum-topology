/-
A differential with small homology is exact on one of many parts.
-/
import Canon.HeegaardFloer.Holomorphic.HatComplex

/-!
# A differential with small homology

A differential on the vector space over a finite set respects disjoint subsets.  If its homology has
a smaller dimension than the number of the subsets, then it is exact on one of them.

## Main results

* `FurtherNotions.SteinFillable.exists_exact_of_projections`: commuting projections.
* `FurtherNotions.SteinFillable.exists_exact_of_finrank_lt`: disjoint subsets of the basis.
-/

open Finsupp Function HeegaardFloer

namespace FurtherNotions.SteinFillable

/-- A differential that commutes with many projections is exact on the image of one of them. -/
theorem exists_exact_of_projections {V ι : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Module.Finite (ZMod 2) V] [Fintype ι] {D : V →ₗ[ZMod 2] V} {P : ι → V →ₗ[ZMod 2] V}
    (hD : ∀ i v, P i (D v) = D (P i v)) (hP : ∀ {i j v}, i ≠ j → P i v = v → P j v = 0)
    (hT : Module.finrank (ZMod 2) (differentialHomology D) < Fintype.card ι) :
    ∃ i, ∀ v, P i v = v → D v = 0 → v ∈ LinearMap.range D := by
  by_contra! h
  choose v hv h0 hr using h
  let Q := (LinearMap.range D).comap (LinearMap.ker D).subtype
  let u (i : ι) : LinearMap.ker D := ⟨v i, h0 i⟩
  have h1 : LinearIndependent (ZMod 2) fun i => Q.mkQ (u i) := by
    refine Fintype.linearIndependent_iff.2 fun c hc j => by_contra fun hj => ?_
    have h2 : Q.mkQ (∑ i, c i • u i) = 0 := by simpa only [map_sum, map_smul] using hc
    obtain ⟨w, hw⟩ : ∑ i, c i • u i ∈ Q := (Submodule.Quotient.mk_eq_zero Q).1 h2
    refine hr j ⟨P j w, ?_⟩
    rw [← hD, hw, Submodule.subtype_apply, Submodule.coe_sum, map_sum]
    refine (Finset.sum_eq_single j (fun i _ hi => ?_) (by simp)).trans ?_
    · rw [Submodule.coe_smul, map_smul, hP hi (hv i), smul_zero]
    · rw [Submodule.coe_smul, map_smul, hv, (by decide : ∀ c : ZMod 2, c ≠ 0 → c = 1) _ hj,
        one_smul]
  exact hT.not_ge h1.fintype_card_le_finrank

/-- **One of many parts is exact.** -/
theorem exists_exact_of_finrank_lt {X ι : Type*} [Finite X] [Fintype ι]
    {D : (X →₀ ZMod 2) →ₗ[ZMod 2] (X →₀ ZMod 2)} {G : ι → Set X} (hdis : Pairwise (Disjoint on G))
    (hG : ∀ i x z, (x ∈ G i ↔ z ∉ G i) → D (single x 1) z = 0)
    (hT : Module.finrank (ZMod 2) (differentialHomology D) < Fintype.card ι) :
    ∃ i, ∀ v ∈ supported (ZMod 2) (ZMod 2) (G i), D v = 0 → v ∈ LinearMap.range D := by
  classical
  let P (i : ι) : (X →₀ ZMod 2) →ₗ[ZMod 2] (X →₀ ZMod 2) :=
    (supported (ZMod 2) (ZMod 2) (G i)).subtype ∘ₗ restrictDom (ZMod 2) (ZMod 2) (G i)
  have hP (i : ι) (w : X →₀ ZMod 2) (z : X) : P i w z = if z ∈ G i then w z else 0 :=
    filter_apply (· ∈ G i) w z
  have hD (i : ι) : P i ∘ₗ D = D ∘ₗ P i := by
    refine lhom_ext' fun x => LinearMap.ext_ring (ext fun z => ?_)
    have h1 : P i (single x 1) = if x ∈ G i then single x 1 else 0 := by
      split_ifs with h
      · exact filter_single_of_pos _ h
      · exact filter_single_of_neg _ h
    simp only [LinearMap.comp_apply, lsingle_apply, hP, h1]
    by_cases h2 : x ∈ G i <;> by_cases h3 : z ∈ G i <;> simp [h2, h3, hG i x z]
  obtain ⟨i, hi⟩ := exists_exact_of_projections (P := P) (fun i => DFunLike.congr_fun (hD i))
    (fun {i j w} h hw => ext fun z => by
      rw [← hw, hP, hP]
      split_ifs with h1 h2
      exacts [(Set.disjoint_left.1 (hdis h) h2 h1).elim, rfl, rfl]) hT
  exact ⟨i, fun v hv => hi v (ext fun z => (hP i v z).trans (ite_eq_left_iff.2 fun hz =>
    (notMem_support_iff.1 fun hz' => hz (hv hz')).symm))⟩

end FurtherNotions.SteinFillable
