/-
The top generator is the highest class of the complex of torsion generators.
-/
import Canon.FloerAnalysis.Naturality.TopGenerator
import Canon.Lemmas.FurtherTheory.FloerNaturality.TopClass.TopLevels
import Canon.Lemmas.FloerAnalysis.Flavours.SpinBlocks

/-!
# The complex of torsion generators

On the levels `i ≤ 0` the differential keeps the torsion generators and the other ones apart.  So a
chain represents the top generator exactly when it gives the highest class of the complex of
torsion generators.

## Main results

* `FurtherTheory.FloerNaturality.levelDifferential_ofBlock`,
  `FurtherTheory.FloerNaturality.toBlock_levelDifferential`: the differential on a block.
* `FurtherTheory.FloerNaturality.isTopGenerator_iff`: the criterion.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FloerNaturality

section Block

variable {R G : Type*} [CommRing R] {c : G → G → ℤ → R} {S : Set G} {L : Set ℤ}

/-- A chain on a part, included, is no other chain on it. -/
theorem ofBlock_injective : Function.Injective (ofBlock (R := R) S L) :=
  Function.LeftInverse.injective (toBlock_ofBlock S)

/-- The differential of a chain on a part that the counts respect. -/
theorem levelDifferential_ofBlock (hS : RespectsBlock c S S) (v : S × L →₀ R) :
    levelDifferential c L (ofBlock S L v) =
      ofBlock S L (levelDifferential (restrictCoeff c S S) L v) := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p r =>
    have e : ofBlock S L (Finsupp.single p r) = Finsupp.single ((p.1 : G), p.2) r :=
      Finsupp.mapDomain_single
    simp only [e, levelDifferential, Finsupp.linearCombination_single, map_smul]
    congr 1
    refine Eq.trans ?_ ((ofBlock (R := R) S L).toAddMonoidHom.map_finsum_of_injective
      ofBlock_injective _).symm
    let ι : S × L → G × L := fun q => (q.1, q.2)
    have hι : Function.Injective ι := Subtype.val_injective.prodMap Function.injective_id
    have hF : ∀ q : G × L, Finsupp.single q (c p.1 q.1 ((p.2 : ℤ) - q.2)) ≠ 0 → q ∈ range ι :=
      fun q hq => ⟨(⟨q.1, (hS p.1 q.1 _ fun h0 => hq (by rw [h0, Finsupp.single_zero])).1 p.1.2⟩,
        q.2), rfl⟩
    rw [← finsum_mem_univ, finsum_mem_inter_support_eq _ univ (range ι) (by
      ext q
      simp only [univ_inter, mem_inter_iff, Function.mem_support]
      exact ⟨fun h => ⟨hF q h, h⟩, And.right⟩), finsum_mem_range hι]
    exact finsum_congr fun q => (Finsupp.mapDomain_single (f := ι)).symm

/-- Reading off the part of a chain commutes with the differential, when the counts respect the
part. -/
theorem toBlock_levelDifferential (hS : RespectsBlock c S S) (v : G × L →₀ R) :
    toBlock S L (levelDifferential c L v) =
      levelDifferential (restrictCoeff c S S) L (toBlock S L v) := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p r =>
    by_cases hp : p.1 ∈ S
    · have e : ofBlock S L (Finsupp.single ((⟨p.1, hp⟩ : S), p.2) r) = Finsupp.single p r :=
        Finsupp.mapDomain_single
      rw [← e, levelDifferential_ofBlock hS, toBlock_ofBlock, toBlock_ofBlock]
    · have e : toBlock S L (Finsupp.single p r) = 0 := Finsupp.ext fun q => by
        have h : ((q.1 : G), q.2) ≠ p := fun h => hp (h ▸ q.1.2)
        rw [toBlock_apply, Finsupp.single_eq_of_ne h, Finsupp.coe_zero, Pi.zero_apply]
      rw [e, map_zero]
      simp only [levelDifferential, Finsupp.linearCombination_single, map_smul]
      refine smul_eq_zero_of_right r (finsum_induction (fun w => toBlock S L w = 0) (map_zero _)
        (fun x y hx hy => by rw [map_add, hx, hy, add_zero]) fun q => Finsupp.ext fun q' => ?_)
      rw [toBlock_apply, Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_apply]
      split_ifs with h
      · exact hS.eq_zero_of_notMem _ hp (h ▸ q'.1.2)
      · rfl

/-- A chain on a part bounds exactly when it bounds there. -/
theorem ofBlock_mem_range_iff (hS : RespectsBlock c S S) (v : S × L →₀ R) :
    ofBlock S L v ∈ LinearMap.range (levelDifferential c L) ↔
      v ∈ LinearMap.range (levelDifferential (restrictCoeff c S S) L) := by
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨toBlock S L u, by rw [← toBlock_levelDifferential hS, hu, toBlock_ofBlock]⟩
  · rintro ⟨u, rfl⟩
    exact ⟨ofBlock S L u, levelDifferential_ofBlock hS u⟩

end Block

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {z : S}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

variable (a b z J) in
/-- The counts of discs between torsion generators. -/
abbrev torsionCount (x y : {y : ↥(torus a ∩ torus b) | IsTorsionGenerator a b z y}) : ℤ → ZMod 2 :=
  levelCount SymmetricProductSpace.mk a b z J (x.1 : SymmetricProductSpace S d) y.1

/-- A homogeneous chain of torsion generators is one on the block of these. -/
theorem isHomogeneousTorsion_iff {M : ↥(torus a ∩ torus b) → ℤ} {e : ℤ}
    {v : ↥(torus a ∩ torus b) × ↥(Iic (0 : ℤ)) →₀ ZMod 2} :
    IsHomogeneousTorsion a b z M e v ↔
      ∃ u ∈ degreeChains (ZMod 2) (Iic 0)
        (fun x : {y : ↥(torus a ∩ torus b) | IsTorsionGenerator a b z y} => M x.1) e,
        ofBlock _ _ u = v := by
  constructor
  · intro h
    refine ⟨toBlock _ _ v, (Finsupp.mem_supported' _ _).2 fun p hp => ?_, Finsupp.ext fun p => ?_⟩
    · rw [toBlock_apply]
      by_contra hne
      exact hp (h _ (Finsupp.mem_support_iff.2 hne)).2
    · by_cases hp : IsTorsionGenerator a b z p.1
      · exact Finsupp.mapDomain_apply (Subtype.val_injective.prodMap Function.injective_id) _
          ((⟨p.1, hp⟩ : {y : ↥(torus a ∩ torus b) | IsTorsionGenerator a b z y}), p.2)
      · have h0 : v p = 0 := by_contra fun hne => hp (h p (Finsupp.mem_support_iff.2 hne)).1
        refine (Finsupp.mapDomain_of_notMem_range _ p ?_).trans h0.symm
        rintro ⟨q, rfl⟩
        exact hp q.1.2
  · rintro ⟨u, hu, rfl⟩ p hp
    classical
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hp)
    refine ⟨q.1.2, ?_⟩
    by_contra hne
    exact Finsupp.mem_support_iff.1 hq ((Finsupp.mem_supported' _ _).1 hu q hne)

/-- **The top generator is the highest class of the complex of torsion generators**, when these are
in one structure. -/
theorem isTopGenerator_iff
    (hS : RespectsBlock (fun x y : ↥(torus a ∩ torus b) =>
      levelCount SymmetricProductSpace.mk a b z J (x : SymmetricProductSpace S d) y)
      {y | IsTorsionGenerator a b z y} {y | IsTorsionGenerator a b z y})
    {θ : ↥(torus a ∩ torus b) × ↥(Iic (0 : ℤ)) →₀ ZMod 2} :
    IsTopGenerator a b z J θ ↔
      (∀ y y', IsTorsionGenerator a b z y → IsTorsionGenerator a b z y' →
        AreInOneSpinClass a b z y y') ∧
      ∃ (M : ↥(torus a ∩ torus b) → ℤ) (e : ℤ) (u : _ →₀ ZMod 2), IsTorsionDegree a b z M ∧
        IsTopCycle (torsionCount a b z J) (fun x => M x.1) (Iic 0) e u ∧ ofBlock _ _ u = θ := by
  have hd := levelDifferential_ofBlock (L := Iic (0 : ℤ)) hS
  have hr := ofBlock_mem_range_iff (L := Iic (0 : ℤ)) hS
  have h0 : ∀ u, nonPositiveDifferential a b z J (ofBlock _ _ u) = 0 ↔
      levelDifferential (torsionCount a b z J) (Iic 0) u = 0 := fun u =>
    ⟨fun h => ofBlock_injective (((hd u).symm.trans h).trans (map_zero _).symm),
      fun h => (hd u).trans ((congrArg _ h).trans (map_zero _))⟩
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨M, e, hM, hθ, hθ0, hθr, huniq, habove⟩
    obtain ⟨u, hu, rfl⟩ := isHomogeneousTorsion_iff.1 hθ
    refine ⟨M, e, u, hM, ⟨hu, (h0 u).1 hθ0, fun h => hθr ((hr u).2 h), fun v hv hv0 => ?_,
      fun k hk v hv hv0 => (hr v).1 (habove k _ hk (isHomogeneousTorsion_iff.2 ⟨v, hv, rfl⟩)
        ((h0 v).2 hv0))⟩, rfl⟩
    rcases huniq _ (isHomogeneousTorsion_iff.2 ⟨v, hv, rfl⟩) ((h0 v).2 hv0) with h | h
    · exact ⟨0, by rw [zero_smul, sub_zero]; exact (hr v).1 h⟩
    · exact ⟨1, by rw [one_smul]; exact (hr _).1 (by rwa [map_sub])⟩
  · rintro ⟨M, e, u, hM, hu, rfl⟩
    refine ⟨M, e, hM, isHomogeneousTorsion_iff.2 ⟨u, hu.mem_degreeChains, rfl⟩,
      (h0 u).2 hu.differential_eq_zero, fun h => hu.notMem_range ((hr u).1 h), fun θ' hθ' h => ?_,
      fun k θ' hk hθ' h => ?_⟩
    · obtain ⟨v, hv, rfl⟩ := isHomogeneousTorsion_iff.1 hθ'
      obtain ⟨r, hvr⟩ := hu.exists_sub_mem_range v hv ((h0 v).1 h)
      rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) r with rfl | rfl
      · exact .inl ((hr v).2 (by rwa [zero_smul, sub_zero] at hvr))
      · exact .inr (by rw [← map_sub]; exact (hr _).2 (by rwa [one_smul] at hvr))
    · obtain ⟨v, hv, rfl⟩ := isHomogeneousTorsion_iff.1 hθ'
      exact (hr v).2 (hu.mem_range_of_lt k hk v hv ((h0 v).1 h))

end FurtherTheory.FloerNaturality

end
