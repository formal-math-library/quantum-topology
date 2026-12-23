import Canon.Lemmas.Skein.CollarAction
import Canon.Published2.Collar.BoundaryCollar

/-!
# Collars of the boundary: the parts above a height

A collar of the boundary of a manifold fills the manifold above every height, up to a compact set,
and runs out of every compact set.  These two properties characterise the collars of the boundary
among the orientation-preserving open embeddings of the thickened surface.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Published2.Collar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' ∞ M] {oF : Manifold.Orientation I F} {o : Manifold.Orientation I' M}
  {e : F × ℝ → M}

namespace IsBoundaryCollar

/-- The surface of a collar of the boundary is compact. -/
theorem compactSpace (h : IsBoundaryCollar oF o e) : CompactSpace F := by
  have hc : e '' {p | p.2 = 0} = (e '' {p | 0 < p.2})ᶜ ∩ e '' {p | 0 ≤ p.2} := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨?_, p, (show p.2 = 0 from hp).ge, rfl⟩
      rintro ⟨q, hq, hqp⟩
      rw [h.1.2.1 hqp] at hq
      exact (show (0 : ℝ) < p.2 from hq).ne' hp
    · rintro ⟨hp', p, hp, rfl⟩
      exact ⟨p, le_antisymm (not_lt.1 fun hlt => hp' ⟨p, hlt, rfl⟩) hp, rfl⟩
  have h0 : IsCompact {p : F × ℝ | p.2 = 0} :=
    h.1.isOpenEmbedding.isInducing.isCompact_iff.2 (hc ▸ h.2.inter_right h.1.2.2.2)
  refine ⟨?_⟩
  convert h0.image continuous_fst using 1
  ext x
  simp

/-- Above every height, a collar of the boundary is all of the manifold but for a compact set. -/
theorem isCompact_compl (h : IsBoundaryCollar oF o e) (t : ℝ) :
    IsCompact (e '' {p | t < p.2})ᶜ := by
  have := h.compactSpace
  have hopen : IsOpen (e '' {p : F × ℝ | t < p.2}) :=
    h.1.1.isOpenMap _ (isOpen_lt continuous_const continuous_snd)
  have hJ : IsCompact (e '' (univ ×ˢ Icc 0 t)) :=
    (isCompact_univ.prod isCompact_Icc).image h.1.1.contMDiff.continuous
  refine (h.2.union hJ).of_isClosed_subset hopen.isClosed_compl fun x hx => ?_
  by_cases hx' : x ∈ e '' {p | 0 < p.2}
  · obtain ⟨p, hp, rfl⟩ := hx'
    exact Or.inr ⟨p, ⟨mem_univ _, le_of_lt hp, not_lt.1 fun hlt => hx ⟨p, hlt, rfl⟩⟩, rfl⟩
  · exact Or.inl hx'

/-- A collar of the boundary runs out of every compact set. -/
theorem exists_disjoint (h : IsBoundaryCollar oF o e) {K : Set M} (hK : IsCompact K) :
    ∃ t : ℝ, Disjoint K (e '' {p | t < p.2}) := by
  obtain ⟨T, hT⟩ := h.1.exists_height_bound hK
  refine ⟨T, disjoint_left.2 ?_⟩
  rintro _ hx ⟨p, hp, rfl⟩
  exact lt_asymm (hT p hx) hp

end IsBoundaryCollar

/-- **The parts of a collar above a height.**  An orientation-preserving open embedding of the
thickened surface is a collar of the boundary exactly when its part above every height has compact
complement and these parts leave every compact set. -/
theorem isBoundaryCollar_iff [T2Space M] [LocallyCompactSpace M] [CompactSpace F] :
    IsBoundaryCollar oF o e ↔
      (IsLocalDiffeomorph (I.prod 𝓘(ℝ, ℝ)) I' ∞ e ∧ Injective e ∧
        (Skein.thickenedOrientation oF).Preserves o e) ∧
      (∀ t : ℝ, IsCompact (e '' {p | t < p.2})ᶜ) ∧
      ∀ K : Set M, IsCompact K → ∃ t : ℝ, Disjoint K (e '' {p | t < p.2}) := by
  refine ⟨fun h => ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1⟩, h.isCompact_compl, fun _ => h.exists_disjoint⟩,
    fun ⟨⟨h₁, h₂, h₃⟩, h₄, h₅⟩ => ⟨⟨h₁, h₂, h₃, ?_⟩, h₄ 0⟩⟩
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
  obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds x
  obtain ⟨t, ht⟩ := h₅ K hK
  have hI : IsClosed (e '' (univ ×ˢ Icc 0 t)) :=
    ((isCompact_univ.prod isCompact_Icc).image h₁.contMDiff.continuous).isClosed
  have hxI : x ∉ e '' (univ ×ˢ Icc 0 t) := by
    rintro ⟨p, hp, rfl⟩
    exact hx ⟨p, hp.2.1, rfl⟩
  filter_upwards [hxK, hI.isOpen_compl.mem_nhds hxI] with y hy hy'
  rintro ⟨p, hp, rfl⟩
  exact hy' ⟨p, ⟨mem_univ _, hp, not_lt.1 fun hlt => disjoint_left.1 ht hy ⟨p, hlt, rfl⟩⟩, rfl⟩

end Published2.Collar
