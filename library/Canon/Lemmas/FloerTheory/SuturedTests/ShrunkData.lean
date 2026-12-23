/-
Data for nearly symmetric structures from data whose open set only misses the tori.
-/
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath
import Canon.Lemmas.SymmetricProduct.Topology
import Canon.Sutured.Floer

/-!
# An open set with closure off the tori

The source asks that the open set of nearly symmetric data miss the two tori; the data here ask it
of its closure.  For compact curves this costs nothing: the open set can be shrunk to one that
still contains the diagonal, the tuples with a marked point and those with a point near the ends,
and every structure that was nearly symmetric for the larger set is so for the smaller one.

## Main results

* `FarFloer.Sutured.exists_data_shrink`: the shrunk data.
-/

open scoped Manifold ContDiff Topology
open Set Function HeegaardFloer

noncomputable section

namespace FarFloer.Sutured

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}

/-- A structure that is nearly symmetric for an open set is nearly symmetric for every smaller
one that still contains the diagonal. -/
theorem isNearlySymmetricPathFor_mono {V' : Set (SymmetricProductSpace S d)}
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V') (hle : V' ⊆ V)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk V' g J := by
  refine ⟨hJ.1, fun s hs x hx => hJ.2.1 s hs x (hle hx), fun s hs p hp v w hv hw => ?_⟩
  by_cases hpV : SymmetricProductSpace.mk p ∈ V
  · exact (ComplexStructurePath.isNearlySymmetricPathFor_smul_I hdiag g).2.2 s hs p hp v w hv
      (hw.trans (hJ.2.1 s hs _ hpV _))
  · exact hJ.2.2 s hs p hpV v w hv hw

/-- Data in the sense of the source on a surface with compact curves, with a marked point in
every region and standard near the ends, shrink to data whose open set has closure off the tori,
and keep all their structures. -/
theorem exists_data_shrink (ha : ∀ k, IsCompact (a k)) (hb : ∀ k, IsCompact (b k))
    (hex : ∃ J, IsNearlySymmetric a b B V g J) (hB : MeetsEveryRegion a b B)
    (hK : ∃ K : Set S, IsCompact K ∧
      ∀ p : Fin d → S, (∃ k, p k ∉ K) → SymmetricProductSpace.mk p ∈ V) :
    ∃ T : Sutured.SurfaceFloerData a b, T.marked = B ∧ T.metric = g ∧ T.nearDiagonal ⊆ V ∧
      ∀ J, IsNearlySymmetric a b B V g J → J ∈ T.structures := by
  obtain ⟨J₀, ⟨⟨hfin, hBd, hVo, hdiag, hBV, hVT, hg⟩, hJ₀⟩⟩ := hex
  obtain ⟨K, hKc, hKV⟩ := hK
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace ℂ S
  have : LocallyCompactSpace (SymmetricProductSpace S d) :=
    ChartedSpace.locallyCompactSpace (Fin d → ℂ) _
  obtain ⟨K₀, hK₀, hCK⟩ := exists_compact_superset
    (isCompact_iUnion fun k : Fin d => (ha k).union (hb k))
  set F : Set (Fin d → S) := {p | ¬ Injective p} ∪ {p | ∃ k, p k ∈ B} with hFdef
  have hFV : SymmetricProductSpace.mk '' F ⊆ V := by
    rw [hFdef, image_union]
    exact union_subset hdiag hBV
  have hF : IsClosed (SymmetricProductSpace.mk '' F) := by
    have hsym : SymmetricProductSpace.mk ⁻¹' (SymmetricProductSpace.mk '' F) = F := by
      refine Subset.antisymm ?_ (subset_preimage_image _ _)
      rintro p ⟨q, hq, he⟩
      obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff q p).1 he
      rcases hq with hq | ⟨k, hk⟩
      · exact Or.inl fun h => hq ((Injective.of_comp_iff' q σ.bijective).1 h)
      · exact Or.inr ⟨σ.symm k, by simpa using hk⟩
    rw [← SymmetricProductSpace.isQuotientMap_mk.isClosed_preimage, hsym]
    refine IsClosed.union ?_ ?_
    · have : {p : Fin d → S | ¬ Injective p} =
          ⋃ (i : Fin d) (j : Fin d) (_ : i ≠ j), {p | p i = p j} := by
        ext p
        simp only [Injective, not_forall, mem_ofPred_eq, mem_iUnion, exists_prop]
        exact exists_congr fun i => exists_congr fun j => and_comm
      rw [this]
      exact isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j =>
        isClosed_iUnion_of_finite fun _ => isClosed_eq (continuous_apply i) (continuous_apply j)
    · rw [ofPred_exists]
      exact isClosed_iUnion_of_finite fun k => hfin.isClosed.preimage (continuous_apply k)
  set O : Set (SymmetricProductSpace S d) := {x | ∀ y ∈ SymmetricProductSpace.points x,
    y ∈ interior K₀}
  have htorus : ∀ {c : Fin d → Set S}, (∀ k, IsCompact (c k)) → IsCompact (torus c) := fun hc => by
    have h := (isCompact_univ_pi hc).image
      (SymmetricProductSpace.mk : C(Fin d → S, _)).continuous
    convert h using 1
    rw [torus, torus.model]
    congr 1
    ext p
    simp
  have hsep : torus a ∪ torus b ⊆ (SymmetricProductSpace.mk '' F)ᶜ ∩ O := by
    refine fun x hx => ⟨fun h => disjoint_left.1 hVT (hFV h) hx, ?_⟩
    have key : ∀ c : Fin d → Set S, (∀ k, c k ⊆ a k ∪ b k) → x ∈ torus c → x ∈ O := by
      rintro c hc ⟨p, hp, rfl⟩
      show p ∈ SymmetricProductSpace.mk ⁻¹' O
      rw [SymmetricProductSpace.preimage_mk_setOf_forall_mem]
      exact fun k => hCK (mem_iUnion.2 ⟨k, hc k (hp k)⟩)
    exact hx.elim (key a fun _ => subset_union_left) (key b fun _ => subset_union_right)
  obtain ⟨L, hL, hTL, hLU⟩ := exists_compact_between ((htorus ha).union (htorus hb))
    (hF.isOpen_compl.inter (SymmetricProductSpace.isOpen_setOf_forall_mem isOpen_interior)) hsep
  have hle : V \ L ⊆ V := sdiff_subset
  have hdiag' : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V \ L :=
    fun x hx => ⟨hdiag hx, fun h => (hLU h).1 (image_mono subset_union_left hx)⟩
  have hdata : IsNearlySymmetric.Data SymmetricProductSpace.mk a b B (V \ L) g := by
    refine ⟨hfin, hBd, hVo.sdiff hL.isClosed, hdiag', fun x hx => ⟨hBV hx, fun h => ?_⟩,
      hVT.mono_left hle, hg⟩
    exact (hLU h).1 (image_mono subset_union_right hx)
  have hmem : ∀ J, IsNearlySymmetric a b B V g J → IsNearlySymmetric a b B (V \ L) g J :=
    fun J hJ => ⟨hdata, isNearlySymmetricPathFor_mono hdiag' hle hJ.2⟩
  refine ⟨{ marked := B
            nearDiagonal := V \ L
            metric := g
            exists_isNearlySymmetric := ⟨J₀, hmem J₀
              ⟨⟨hfin, hBd, hVo, hdiag, hBV, hVT, hg⟩, hJ₀⟩⟩
            meetsEveryRegion := hB
            exists_compact := ⟨K ∪ K₀, hKc.union hK₀, fun p ⟨k, hk⟩ =>
              ⟨hKV p ⟨k, fun h => hk (Or.inl h)⟩, fun h => hk (Or.inr (interior_subset ?_))⟩⟩
            disjoint_closure := ?_ }, rfl, rfl, hle, hmem⟩
  · have h2 := (hLU h).2
    change p ∈ SymmetricProductSpace.mk ⁻¹' O at h2
    rw [SymmetricProductSpace.preimage_mk_setOf_forall_mem] at h2
    exact h2 k
  · refine Disjoint.mono_left (closure_minimal (fun x hx h => hx.2 (interior_subset h))
      isOpen_interior.isClosed_compl) ?_
    exact disjoint_left.2 fun x hx h => hx (hTL h)

end FarFloer.Sutured
