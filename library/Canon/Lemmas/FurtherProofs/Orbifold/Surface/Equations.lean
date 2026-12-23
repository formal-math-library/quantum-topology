/-
Local equations of links and surfaces which are given as sets.
-/
import Canon.Lemmas.Manifold.EquationSystem.Extend
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.ConeComap
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Ground
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.SurfaceMoves

/-!
# Local equations of links and surfaces

A link in a closed 3-manifold, or a surface in its product with the line, may be given as a set
which is a submanifold near each of its points.  It has local equations, with given ones near the
closed set where all links are the same and all surfaces stand still.

## Main definition

* `FurtherProofs.Orbifold.Ground.IsTrack`: surfaces which stand still early and late.

## Main results

* `FurtherProofs.Orbifold.ConeStructure.exists_agreeSet`: submanifolds with given local equations
  on some parts.
* `FurtherProofs.Orbifold.Ground.exists_coneStructure`: equations of links.
* `FurtherProofs.Orbifold.Ground.exists_isTrack`: equations of surfaces.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open SingularCube (IsSubmanifoldAt IsSurface)

namespace ConeStructure

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {K : Type*}
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [FiniteDimensional ℝ F] [J.Boundaryless] [IsManifold J ∞ M] [T2Space M]
  [SigmaCompactSpace M] in
theorem isSubmanifoldAt (C : ConeStructure J M) (x : M) : IsSubmanifoldAt J C.zeros x := by
  obtain ⟨k, hk⟩ := C.exists_mem_source x
  refine ⟨C.equation k, ?_, C.isEquationSystem.surjective hk⟩
  filter_upwards [(C.isEquationSystem.isOpen k).mem_nhds hk, C.eventually_contMDiffAt hk] with
    y hy h using ⟨h, (C.isEquationSystem.eq_zero_iff hy).symm⟩

/-- **Submanifolds with given local equations** on some parts of the manifold. -/
theorem exists_agreeSet {Z : Set M} (hZ : ∀ x, IsSubmanifoldAt J Z x) {κ : Type} [Finite κ]
    {C : κ → ConeStructure J M} {A O : κ → Set M} (hA : ∀ k, IsClosed (A k))
    (hO : ∀ k, IsOpen (O k)) (hAO : ∀ k, A k ⊆ O k) (hZC : ∀ k, ∀ x ∈ O k, x ∈ Z ↔ x ∈ (C k).zeros)
    (hC : Pairwise fun k l => O k ∩ O l ⊆ (C k).agreeSet (C l))
    (hK : IsCompact (interior (⋃ k, A k))ᶜ) :
    ∃ E : ConeStructure J M, E.zeros = Z ∧ ∀ k, A k ⊆ (C k).agreeSet E := by
  have hZc : IsClosed Z := isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => by
    obtain ⟨g, hg, -⟩ := hZ x
    filter_upwards [hg, hg.self_of_nhds.1.continuousAt.eventually_ne
      (mt hg.self_of_nhds.2.2 hx)] with y hy hy0 using mt hy.2.1 hy0)
  have h : IsEquationSystem J Z (fun i : Σ k, (C k).Index => O i.1 ∩ (C i.1).source i.2)
      fun i => (C i.1).equation i.2 :=
    { isOpen := fun i => (hO i.1).inter ((C i.1).isEquationSystem.isOpen i.2)
      contMDiffOn := fun i => ((C i.1).isEquationSystem.contMDiffOn i.2).mono inter_subset_right
      eq_zero_iff := fun {i x} hx =>
        ((C i.1).isEquationSystem.eq_zero_iff hx.2).trans (hZC i.1 x hx.1).symm
      surjective := fun {i x} hx hxZ =>
        (C i.1).isEquationSystem.surjective hx.2 ((hZC i.1 x hx.1).1 hxZ)
      isConformalAt := fun {i j x} hx hx' => by
        obtain ⟨k, i⟩ := i
        obtain ⟨l, j⟩ := j
        rcases eq_or_ne l k with rfl | hlk
        · exact (C l).isEquationSystem.isConformalAt hx.2 hx'.2
        · exact isConformalAt_of_mem_agreeSet (hC hlk ⟨hx'.1, hx.1⟩) hx'.2 hx.2 }
  obtain ⟨b, W, g, hg, hZW, hgW⟩ := h.exists_of_isCompact hZc (isClosed_iUnion_of_finite hA)
    (fun x hx => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 hx.2
      obtain ⟨i, hi⟩ := (C k).exists_mem_source x
      exact mem_iUnion.2 ⟨⟨k, i⟩, hAO k hk, hi⟩) (hK.inter_left hZc) fun x hx => by
    obtain ⟨g, hg, hs⟩ := hZ x
    exact ⟨g, hg, hs hx.1⟩
  refine ⟨hg.coneStructure hZc hZW, rfl, fun k x hx => ?_⟩
  obtain ⟨i, hi⟩ := (C k).exists_mem_source x
  by_cases hxZ : x ∈ Z
  · refine ⟨i, some (.inl ⟨k, i⟩), hi,
      (hgW ⟨k, i⟩).2.2 ⟨⟨hxZ, mem_iUnion.2 ⟨k, hx⟩⟩, hAO k hx, hi⟩, ?_⟩
    show IsConformalAt J (g (.inl ⟨k, i⟩)) _ x
    rw [(hgW ⟨k, i⟩).1]
    exact .refl _ x
  · exact ⟨i, none, hi, hxZ, .of_ne_zero (.of_forall fun _ => contMDiffAt_const)
      ((C k).eventually_contMDiffAt hi) one_ne_zero fun h0 =>
        hxZ ((hZC k x (hAO k hx)).2 (((C k).isEquationSystem.eq_zero_iff hi).1 h0))⟩

end ConeStructure

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

theorem surjective_mfderiv_snd (p : ℝ × Y) :
    Surjective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) Prod.snd p) :=
  fun v => ⟨(0, v), by rw [mfderiv_snd]; rfl⟩

namespace ConeStructure

variable {C : ConeStructure (𝓡 3) Y} {E E' : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y)}
  {p : ℝ × Y}

/-- Where a surface stands still its points are those of the link. -/
theorem mem_zeros_iff_of_mem_stillSet (h : p ∈ C.stillSet E) : p ∈ E.zeros ↔ p.2 ∈ C.zeros :=
  (mem_zeros_iff_of_mem_agreeSet ((stillSet_eq surjective_mfderiv_snd).le h)).symm

theorem mem_stillSet_trans (h : p ∈ C.stillSet E) (h' : p ∈ E.agreeSet E') : p ∈ C.stillSet E' :=
  mem_agreeSet_trans ((stillSet_eq surjective_mfderiv_snd).le h) h'

/-- Surfaces which stand still over a link do so over each link with the same equations. -/
theorem mem_stillSet_of_mem_agreeSet {C' : ConeStructure (𝓡 3) Y} (h : p.2 ∈ C.agreeSet C')
    (h' : p ∈ C'.stillSet E) : p ∈ C.stillSet E := by
  obtain ⟨k, l, hk, hl, h⟩ := h
  obtain ⟨m, n, hm, hn, h'⟩ := h'
  exact ⟨k, n, hk, hn,
    h'.trans (((C'.isEquationSystem.isConformalAt hm hl).trans h).comp contMDiff_snd)⟩

end ConeStructure

variable [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {G : Ground Y}

namespace Ground

/-- **Local equations of a link** which is that of the ground near the region. -/
theorem exists_coneStructure {L O : Set Y} (hL : ∀ y, IsSubmanifoldAt (𝓡 3) L y) (hO : IsOpen O)
    (hGO : closure G.region ⊆ O) (hLO : ∀ y ∈ O, y ∈ L ↔ y ∈ G.link.zeros) :
    ∃ C : ConeStructure (𝓡 3) Y, C.zeros = L ∧ closure G.region ⊆ G.link.agreeSet C := by
  obtain ⟨C, hC, h1⟩ := ConeStructure.exists_agreeSet hL (κ := Unit) (C := fun _ => G.link)
    (fun _ => isClosed_closure) (fun _ => hO) (fun _ => hGO) (fun _ => hLO) Subsingleton.pairwise
    isOpen_interior.isClosed_compl.isCompact
  exact ⟨C, hC, h1 ()⟩

variable (G)

/-- Up to the time `a` the surface `E` is the link `C`, and from the time `b` on the link `C'`.
Over a neighbourhood of the region it stands still at all times. -/
structure IsTrack (E : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y)) (a b : ℝ)
    (C C' : ConeStructure (𝓡 3) Y) : Prop where
  region : univ ×ˢ closure G.region ⊆ G.link.stillSet E
  early : Iic a ×ˢ univ ⊆ C.stillSet E
  late : Ici b ×ˢ univ ⊆ C'.stillSet E

variable {G}

/-- **Local equations of a surface.** -/
theorem exists_isTrack {O : Set Y} (hO : IsOpen O) (hGO : closure G.region ⊆ O)
    {D : Set (ℝ × Y)} {a b : ℝ} {L L' : Set Y} (hD : IsSurface O G.link.zeros D a b L L')
    {C C' : ConeStructure (𝓡 3) Y} (hC : C.zeros = L) (hC' : C'.zeros = L')
    (hGC : closure G.region ⊆ G.link.agreeSet C) (hGC' : closure G.region ⊆ G.link.agreeSet C') :
    ∃ E, G.IsTrack E a b C C' ∧ ∀ p, p.1 ∈ Icc a b → (p ∈ E.zeros ↔ p ∈ D) := by
  have hab := hD.lt
  obtain ⟨δ, hδ, hδab, hδL, hδL'⟩ : ∃ δ > 0, δ ≤ (b - a) / 2 ∧
      (∀ t, |t - a| < δ → ∀ y, (t, y) ∈ D ↔ y ∈ L) ∧
        ∀ t, |t - b| < δ → ∀ y, (t, y) ∈ D ↔ y ∈ L' := by
    obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.1 hD.eventually_left
    obtain ⟨ε', hε', h2⟩ := Metric.eventually_nhds_iff.1 hD.eventually_right
    exact ⟨min (min ε ε') ((b - a) / 2), lt_min (lt_min hε hε') (half_pos (sub_pos.2 hab)),
      min_le_right _ _, fun t ht => h1 (ht.trans_le ((min_le_left _ _).trans (min_le_left _ _))),
      fun t ht => h2 (ht.trans_le ((min_le_left _ _).trans (min_le_right _ _)))⟩
  -- the surface stands still before `a` and after `b`
  let Z : Set (ℝ × Y) := {p | (max a (min b p.1), p.2) ∈ D}
  have hZD {p : ℝ × Y} (hp : p.1 ∈ Icc a b) : p ∈ Z ↔ p ∈ D := by
    show (max a (min b p.1), p.2) ∈ D ↔ p ∈ D
    rw [min_eq_right hp.2, max_eq_right hp.1]
  have hZL {p : ℝ × Y} (hp : p.1 < a + δ) : p ∈ Z ↔ p.2 ∈ C.zeros := by
    rw [hC]
    refine hδL _ ?_ p.2
    rw [abs_of_nonneg (sub_nonneg.2 (le_max_left _ _)), sub_lt_iff_lt_add']
    exact max_lt (by linarith) ((min_le_right _ _).trans_lt hp)
  have hZL' {p : ℝ × Y} (hp : b - δ < p.1) : p ∈ Z ↔ p.2 ∈ C'.zeros := by
    rw [hC']
    refine hδL' _ ?_ p.2
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (max_le hab.le (min_le_left _ _))), sub_lt_comm]
    exact lt_max_of_lt_right (lt_min (by linarith) hp)
  have hZG {p : ℝ × Y} (hp : p.2 ∈ O) : p ∈ Z ↔ p.2 ∈ G.link.zeros :=
    hD.mem_iff (p := (max a (min b p.1), p.2)) ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩ hp
  let E (C : ConeStructure (𝓡 3) Y) : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y) :=
    C.comap contMDiff_snd surjective_mfderiv_snd
  have hE {C C' : ConeStructure (𝓡 3) Y} {p : ℝ × Y} (h : p.2 ∈ C.agreeSet C') :
      p ∈ (E C).agreeSet (E C') := by
    obtain ⟨k, l, hk, hl, h⟩ := h
    exact ⟨k, l, hk, hl, h.comp (φ := (Prod.snd : ℝ × Y → Y)) contMDiff_snd⟩
  have h1 : IsOpen {p : ℝ × Y | p.1 < a + δ} := isOpen_lt continuous_fst continuous_const
  have h2 : IsOpen {p : ℝ × Y | b - δ < p.1} := isOpen_lt continuous_const continuous_fst
  have hZ (p : ℝ × Y) : IsSubmanifoldAt (𝓘(ℝ, ℝ).prod (𝓡 3)) Z p := by
    rcases lt_or_ge p.1 (a + δ) with h4 | h4
    · exact ((E C).isSubmanifoldAt p).congr (mem_of_superset (h1.mem_nhds h4)
        fun q hq => (hZL hq).symm)
    rcases lt_or_ge (b - δ) p.1 with h5 | h5
    · exact ((E C').isSubmanifoldAt p).congr (mem_of_superset (h2.mem_nhds h5)
        fun q hq => (hZL' hq).symm)
    have h6 : p.1 ∈ Ioo a b := ⟨by linarith, by linarith⟩
    refine (hD.isSubmanifoldAt (Ioo_subset_Icc_self h6)).congr ?_
    filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds h6] with q hq
      using (hZD (Ioo_subset_Icc_self hq)).symm
  have h3 : IsOpen (O ∩ G.link.agreeSet C ∩ G.link.agreeSet C') :=
    (hO.inter (G.link.isOpen_agreeSet C)).inter (G.link.isOpen_agreeSet C')
  let A : Fin 3 → Set (ℝ × Y) := ![Iic a ×ˢ univ, Ici b ×ˢ univ, univ ×ˢ closure G.region]
  have hA : (interior (⋃ k, A k))ᶜ ⊆ Icc a b ×ˢ univ := fun p hp => by
    refine ⟨⟨?_, ?_⟩, trivial⟩ <;> by_contra h4 <;> refine hp (mem_interior_iff_mem_nhds.2 ?_)
    · filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds (not_le.1 h4)] with q hq
        using mem_iUnion.2 ⟨0, hq.le, trivial⟩
    · filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds (not_le.1 h4)] with q hq
        using mem_iUnion.2 ⟨1, hq.le, trivial⟩
  obtain ⟨E', hE', h4⟩ := ConeStructure.exists_agreeSet hZ (C := ![E C, E C', E G.link]) (A := A)
    (O := ![{p | p.1 < a + δ}, {p | b - δ < p.1},
      Prod.snd ⁻¹' (O ∩ G.link.agreeSet C ∩ G.link.agreeSet C')])
    (fun
      | 0 => isClosed_Iic.prod isClosed_univ
      | 1 => isClosed_Ici.prod isClosed_univ
      | 2 => isClosed_univ.prod isClosed_closure)
    (fun
      | 0 => h1
      | 1 => h2
      | 2 => h3.preimage continuous_snd)
    (fun
      | 0 => fun p hp => (hp.1 : p.1 ≤ a).trans_lt (lt_add_of_pos_right a hδ)
      | 1 => fun p hp => (sub_lt_self b hδ).trans_le hp.1
      | 2 => fun p hp => ⟨⟨hGO hp.2, hGC hp.2⟩, hGC' hp.2⟩)
    (fun
      | 0 => fun p hp => hZL hp
      | 1 => fun p hp => hZL' hp
      | 2 => fun p hp => hZG hp.1.1)
    (fun
      | 0, 0, h => (h rfl).elim
      | 0, 1, _ => fun p hp => by
        have h4 : p.1 < a + δ := hp.1
        have h5 : b - δ < p.1 := hp.2
        linarith
      | 0, 2, _ => fun p hp => hE (ConeStructure.agreeSet_comm.le hp.2.1.2)
      | 1, 0, _ => fun p hp => by
        have h4 : b - δ < p.1 := hp.1
        have h5 : p.1 < a + δ := hp.2
        linarith
      | 1, 1, h => (h rfl).elim
      | 1, 2, _ => fun p hp => hE (ConeStructure.agreeSet_comm.le hp.2.2)
      | 2, 0, _ => fun p hp => hE hp.1.1.2
      | 2, 1, _ => fun p hp => hE hp.1.2
      | 2, 2, h => (h rfl).elim)
    ((isCompact_Icc.prod isCompact_univ).of_isClosed_subset isOpen_interior.isClosed_compl hA)
  exact ⟨E', ⟨h4 2, h4 0, h4 1⟩, fun p hp => by rw [hE', hZD hp]⟩

end Ground

end FurtherProofs.Orbifold
