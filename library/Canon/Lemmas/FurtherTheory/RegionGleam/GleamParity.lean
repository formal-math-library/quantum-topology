/-
The gleam and the number of Möbius circles of a line field.
-/
import Canon.Lemmas.FurtherTheory.RegionGleam.BoundarySwaps
import Canon.Lemmas.FurtherTheory.RegionGleam.ParitySum

/-!
# The parity of the gleam

Twice the gleam has the parity of the number of boundary circles with a Möbius band of lines:
on a triangulated cut-open surface both count, modulo two, the sides of the boundary along which
chosen points of the pairs change over.

## Main results

* `FurtherTheory.RegionGleam.TriangleCharts.eventually_swappedSides_eq`: the two descriptions of
  the swapped sides agree.
* `FurtherTheory.RegionGleam.exists_gleam_sub_mobiusCount`: the gleam minus half the number of
  Möbius circles is an integer.
-/

noncomputable section

open Set Filter Topology Geometry Geometry.SimplicialComplex

namespace FurtherTheory.RegionGleam

open HandleCalculus HandleCalculus.LineField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] {k : ℕ}
  {W : SimplicialComplex ℝ E} {ω : W.Orientation 4} {X : Set E} {x₀ : E}
  {C : SimplicialComplex ℝ (Fin k → ℝ)} {f : (Fin k → ℝ) → E}
  {P : (Fin k → ℝ) → ℝ → Sym2 E} {S : Finset (Fin k → ℝ)} {c : (Fin k → ℝ) → ℝ}

/-- For short times the sides counted by the exponents are the swapped sides of the boundary. -/
theorem TriangleCharts.eventually_swappedSides_eq
    (TC : TriangleCharts ω X C f (fun _ : Bool => P) S (fun _ => c))
    (hP : ∀ z ∈ (C.boundary 2).space,
      IsPushOffAt W.space X C.space (C.boundary 2).space f P z) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ e : (Fin k → ℝ) → E,
      (∀ z ∈ (C.boundary 2).space, {z} ∈ TC.K.faces → e z ∈ P z s) →
        (↑(TC.swappedSides s e) : Set (Finset (Fin k → ℝ))) =
          {d | d ∈ boundarySides TC.isSurface ∧
            FurtherTheory.RegionGleam.IsSwappedSide P s e d} := by
  classical
  set V₀ : Finset (Fin k → ℝ) := TC.triangles.biUnion id
  have hiff : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ i ∈ V₀ ×ˢ V₀ ×ˢ V₀,
      ({i.1, i.2.1, i.2.2} : Finset (Fin k → ℝ)) ∈ TC.triangles → i.1 ≠ i.2.1 →
      segment ℝ i.1 i.2.1 ⊆ (C.boundary 2).space →
      ∀ e : (Fin k → ℝ) → E, e i.1 ∈ P i.1 s → e i.2.1 ∈ P i.2.1 s →
        (FurtherTheory.RegionGleam.IsSwappedSide P s e {i.1, i.2.1} ↔
          Xor (TC.chart {i.1, i.2.1, i.2.2} (TC.fst true {i.1, i.2.1, i.2.2} (i.1, s)) = e i.1)
            (TC.chart {i.1, i.2.1, i.2.2} (TC.fst true {i.1, i.2.1, i.2.2} (i.2.1, s)) =
              e i.2.1)) := by
    refine (V₀ ×ˢ V₀ ×ˢ V₀).eventually_all.2 fun i _ => ?_
    by_cases hi : ({i.1, i.2.1, i.2.2} : Finset (Fin k → ℝ)) ∈ TC.triangles ∧ i.1 ≠ i.2.1 ∧
        segment ℝ i.1 i.2.1 ⊆ (C.boundary 2).space
    · exact (TC.eventually_isSwappedSide_iff true hP hi.1 hi.2.1 hi.2.2).mono fun s hs _ _ _ => hs
    · exact Eventually.of_forall fun s h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hi
  filter_upwards [hiff] with s hs e he
  have hend : ∀ {v w y}, ({v, w, y} : Finset (Fin k → ℝ)) ∈ TC.triangles →
      v ∈ (C.boundary 2).space → e v ∈ P v s := fun {v w y} ht hv =>
    he v hv (TC.K.down_closed (TC.mem_triangles.1 ht).1
      (Finset.singleton_subset_iff.2 (Finset.mem_insert_self v _)) (Finset.singleton_nonempty v))
  have key : ∀ {v w y}, ({v, w, y} : Finset (Fin k → ℝ)) ∈ TC.triangles → v ≠ w →
      v ∈ (C.boundary 2).space → w ∈ (C.boundary 2).space →
      segment ℝ v w ⊆ (C.boundary 2).space →
      (FurtherTheory.RegionGleam.IsSwappedSide P s e {v, w} ↔
        ¬(TC.chart {v, w, y} (TC.fst true {v, w, y} (v, s)) = e v ↔
          TC.chart {v, w, y} (TC.fst true {v, w, y} (w, s)) = e w)) := by
    intro v w y ht h1 hv hw hseg
    have hV : ∀ z ∈ ({v, w, y} : Finset (Fin k → ℝ)), z ∈ V₀ := fun z hz =>
      Finset.mem_biUnion.2 ⟨_, ht, hz⟩
    have ht' : ({w, v, y} : Finset (Fin k → ℝ)) ∈ TC.triangles := by
      rwa [show ({w, v, y} : Finset (Fin k → ℝ)) = {v, w, y} by ext z; simp; tauto]
    rw [hs (v, w, y) (by simp [hV]) ht h1 hseg e (hend ht hv) (hend ht' hw), xor_iff_not_iff]
  ext d
  constructor
  · intro hd
    obtain ⟨-, v, w, y, rfl, h1, hfil, hne⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hd)
    have ht : ({v, w, y} : Finset (Fin k → ℝ)) ∈ TC.triangles :=
      (Finset.mem_filter.1 (hfil.symm ▸ Finset.mem_singleton_self _ :
        ({v, w, y} : Finset (Fin k → ℝ)) ∈ TC.triangles.filter fun t => v ∈ t ∧ w ∈ t)).1
    rcases TC.side_cases ht h1 with ⟨hv, hw, hseg, -⟩ | ⟨-, y', n1, n2, n3, -, hfil'⟩
    · have hvw : ({v, w} : Finset (Fin k → ℝ)) ∈ TC.K.faces :=
        TC.K.down_closed (TC.mem_triangles.1 ht).1 (by intro z; simp; tauto)
          (Finset.insert_nonempty _ _)
      exact ⟨mem_boundarySides.2 ⟨TC.boundary_face _ hvw (by simp [hv, hw]),
        Finset.card_pair h1⟩, (key ht h1 hv hw hseg).2 hne⟩
    · have hcard := congrArg Finset.card (hfil.symm.trans hfil')
      rw [Finset.card_singleton, Finset.card_pair fun e' => ?_] at hcard
      · exact absurd hcard (by norm_num)
      · have : y' ∈ ({v, w, y} : Finset (Fin k → ℝ)) := e' ▸ by simp
        simp [n1, n2, n3] at this
  · rintro ⟨hd, hsw⟩
    obtain ⟨hdb, hd2⟩ := mem_boundarySides.1 hd
    obtain ⟨v, w, h1, rfl⟩ := Finset.card_eq_two.1 hd2
    obtain ⟨-, u, hu, hdu, hu2, huniq⟩ := hdb
    obtain rfl := Finset.eq_of_subset_of_card_le hdu (by rw [hu2, Finset.card_pair h1])
    obtain ⟨t, ⟨htf, hvt, ht3⟩, -⟩ := huniq
    obtain ⟨y, hy⟩ : ∃ y, t \ {v, w} = {y} := Finset.card_eq_one.1 (by
      rw [Finset.card_sdiff_of_subset hvt, ht3, Finset.card_pair h1])
    have hteq : t = {v, w, y} := by
      rw [← Finset.sdiff_union_of_subset hvt, hy]
      ext z; simp; tauto
    subst hteq
    have ht := TC.mem_triangles.2 ⟨htf, ht3⟩
    have hB : ∀ z ∈ segment ℝ v w, z ∈ (C.boundary 2).space := fun z hz =>
      TC.boundary_eq ▸ mem_space_iff.2
        ⟨_, (mem_boundarySides.1 hd).1, by rwa [Finset.coe_pair, convexHull_pair]⟩
    have hv := hB v (left_mem_segment ℝ v w)
    have hw := hB w (right_mem_segment ℝ v w)
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨_, ht,
      Finset.mem_powersetCard.2 ⟨hvt, hd2⟩⟩, v, w, y, rfl, h1, ?_, (key ht h1 hv hw hB).1 hsw⟩)
    rcases TC.side_cases ht h1 with ⟨-, -, -, hfil⟩ | ⟨hint, -⟩
    exacts [hfil, absurd hint (by simp [hv, hw])]

/-- **The parity of the gleam.**  The gleam minus half the number of boundary circles with a
Möbius band of lines is an integer. -/
theorem exists_gleam_sub_mobiusCount
    (hW : W.IsCombinatorialManifoldWithBoundary 4)
    (hX : IsFlatSimpleSubpolyhedron X W.space) (L : RegionLineField ω X (regionAt X x₀)) :
    ∃ n : ℤ, L.gleam - (L.mobiusCount : ℝ) / 2 = n := by
  classical
  have h := isCutSurface L
  have hexp : ∀ x ∈ L.singular, HasExponentAt ω X L.surface L.map L.pair x (L.index x) :=
    fun x hx => by
      obtain ⟨g₀, N₀, r, hg₀, hpos, hr, hfree, hdisc, hev⟩ := L.hasIndexAt x hx
      exact hasExponentAt_of_hev h (L.singular_interior hx).2 hg₀ hpos hr hfree hdisc hev
        L.isPushOffAt
  obtain ⟨TC⟩ := exists_triangleCharts (J := Bool) (P := fun _ => L.pair) (c := fun _ => L.index)
    hW hX h L.singular_interior (fun _ => L.isPushOffAt) fun _ => hexp
  have hB : ∀ z ∈ (L.surface.boundary 2).space,
      IsPushOffAt W.space X L.surface.space (L.surface.boundary 2).space L.map L.pair z :=
    fun z hz => L.isPushOffAt z (IsCutSurface.boundary_subset hz) fun hzS =>
      (L.singular_interior hzS).2 hz
  obtain ⟨s, h1, h2, h3⟩ := ((TC.eventually_sum_exponents h L.singular_interior L.isPushOffAt).and
    ((TC.eventually_swappedSides_eq hB).and (TC.eventually_swaps_eq_mobius true hB))).exists
  set e : (Fin L.ambientDim → ℝ) → E := fun z => (L.pair z s).out.1
  have he : ∀ z, e z ∈ L.pair z s := fun z => Sym2.out_fst_mem _
  obtain ⟨n, hn⟩ := h1 e fun z _ _ => he z
  have h2' := h3 e fun z _ _ => he z
  rw [← h2 e fun z _ _ => he z, Set.ncard_coe_finset] at h2'
  have hmob : ((TC.swappedSides s e).card : ZMod 2) = (L.mobiusCount : ZMod 2) := h2'
  obtain ⟨m, hm⟩ : ∃ m : ℤ, ((TC.swappedSides s e).card : ℤ) = L.mobiusCount + 2 * m := by
    have := (ZMod.natCast_eq_natCast_iff' _ _ 2).1 hmob
    exact ⟨(((TC.swappedSides s e).card : ℤ) - L.mobiusCount) / 2, by omega⟩
  refine ⟨n + m, ?_⟩
  have hm' : ((TC.swappedSides s e).card : ℝ) = (L.mobiusCount : ℝ) + 2 * (m : ℝ) := by
    exact_mod_cast hm
  rw [show L.gleam = ∑ x ∈ L.singular, L.index x from rfl, hn, hm']
  push_cast
  ring

end FurtherTheory.RegionGleam

end
