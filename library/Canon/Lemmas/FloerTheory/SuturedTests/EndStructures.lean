/-
The structures of Floer data of a surface are the nearly symmetric ones, standard near the ends.
-/
import Canon.Lemmas.FloerTheory.SuturedTests.ShrunkData

/-!
# Nearly symmetric structures that are standard near the ends

The data of `Sutured.SurfaceFloerData` ask more of their open set than the source does: it contains
the tuples with a point near the ends of the surface, and its closure misses the tori.  On compact
curves the structures that they allow are exactly the source's nearly symmetric ones that are
standard near the ends.  A closed surface has no ends, so there they are all of the source's.

## Main results

* `FarFloer.Sutured.exists_mem_structures_iff`: the structures of the data.
-/

open scoped Manifold ContDiff Topology
open Set Function HeegaardFloer

noncomputable section

namespace FarFloer.Sutured

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {B : Set S}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {J : EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}

/-- A structure nearly symmetric for an open set that only misses the tori, and standard near the
ends, is one for an open set that contains the tuples near the ends. -/
theorem exists_isNearlySymmetric_of_standard (ha : ∀ k, IsCompact (a k))
    (hb : ∀ k, IsCompact (b k)) {V : Set (SymmetricProductSpace S d)}
    (hJ : IsNearlySymmetric a b B V g J) {K : Set S} (hK : IsCompact K)
    (h : ∀ p : Fin d → S, (∃ k, p k ∉ K) →
      ∀ v : Fin d → ℂ, J (SymmetricProductSpace.mk p) v = Complex.I • v) :
    ∃ W : Set (SymmetricProductSpace S d), IsNearlySymmetric a b B W g J ∧
      ∃ L : Set S, IsCompact L ∧
        ∀ p : Fin d → S, (∃ k, p k ∉ L) → SymmetricProductSpace.mk p ∈ W := by
  obtain ⟨⟨hfin, hBd, hVo, hdiag, hBV, hVT, hg⟩, hJ1, hJ2, hJ3⟩ := hJ
  have hL : IsCompact (K ∪ ⋃ k, a k ∪ b k) :=
    hK.union (isCompact_iUnion fun k => (ha k).union (hb k))
  set L : Set S := K ∪ ⋃ k, a k ∪ b k
  set O : Set (SymmetricProductSpace S d) := {x | ∃ p : Fin d → S, (∃ k, p k ∉ L) ∧
    SymmetricProductSpace.mk p = x}
  have hO : IsOpen O := by
    have : O = SymmetricProductSpace.mk '' ⋃ k, (fun p : Fin d → S => p k) ⁻¹' Lᶜ := by
      ext x
      simp [O]
    exact this ▸ SymmetricProductSpace.isOpenMap_mk _
      (isOpen_iUnion fun k => hL.isClosed.isOpen_compl.preimage (continuous_apply k))
  refine ⟨V ∪ O, ⟨⟨hfin, hBd, hVo.union hO, hdiag.trans subset_union_left,
    hBV.trans subset_union_left, ?_, hg⟩, hJ1, ?_, fun s hs p hp => hJ3 s hs p fun hV =>
      hp (Or.inl hV)⟩, L, hL, fun p hp => Or.inr ⟨p, hp, rfl⟩⟩
  · refine disjoint_union_left.2 ⟨hVT, disjoint_left.2 ?_⟩
    rintro _ ⟨p, ⟨k, hk⟩, rfl⟩ hx
    have key : ∀ c : Fin d → Set S, (∀ k, c k ⊆ L) → SymmetricProductSpace.mk p ∉ torus c := by
      rintro c hc ⟨q, hq, he⟩
      obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff q p).1 he
      exact hk (hc _ (hq _))
    exact hx.elim (key a fun k x hx => Or.inr (mem_iUnion.2 ⟨k, Or.inl hx⟩))
      (key b fun k x hx => Or.inr (mem_iUnion.2 ⟨k, Or.inr hx⟩))
  · rintro s hs x (hx | ⟨p, ⟨k, hk⟩, rfl⟩)
    · exact hJ2 s hs x hx
    · exact h p ⟨k, fun hk' => hk (Or.inl hk')⟩

/-- **The structures of the data are the source's, standard near the ends**: for compact curves,
marked points `B` and a metric `g`, a structure is one of such data with `B` and `g` exactly when
every region has a marked point, the structure is nearly symmetric for an open set that misses the
two tori, and it is the complex structure of the symmetric product at every tuple with a point
outside a compact part of the surface. -/
theorem exists_mem_structures_iff (ha : ∀ k, IsCompact (a k)) (hb : ∀ k, IsCompact (b k)) :
    (∃ T : Sutured.SurfaceFloerData a b, T.marked = B ∧ T.metric = g ∧ J ∈ T.structures) ↔
      MeetsEveryRegion a b B ∧ (∃ V, IsNearlySymmetric a b B V g J) ∧
        ∃ K : Set S, IsCompact K ∧ ∀ p : Fin d → S, (∃ k, p k ∉ K) →
          ∀ v : Fin d → ℂ, J (SymmetricProductSpace.mk p) v = Complex.I • v := by
  constructor
  · rintro ⟨T, rfl, rfl, hT⟩
    obtain ⟨K, hK, h⟩ := T.exists_compact
    exact ⟨T.meetsEveryRegion, ⟨_, hT⟩, K, hK, fun p hp v =>
      hT.2.2.1 0 ⟨le_rfl, zero_le_one⟩ _ (h p hp) v⟩
  · rintro ⟨hB, ⟨V, hV⟩, K, hK, h⟩
    obtain ⟨W, hW, hL⟩ := exists_isNearlySymmetric_of_standard ha hb hV hK h
    obtain ⟨T, h1, h2, -, h3⟩ := exists_data_shrink ha hb ⟨J, hW⟩ hB hL
    exact ⟨T, h1, h2, h3 J hW⟩

end FarFloer.Sutured
