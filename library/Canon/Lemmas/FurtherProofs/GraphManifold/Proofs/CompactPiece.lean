/-
The compact piece of an open piece between incompressible tori.
-/
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Lemmas.FurtherProofs.GraphManifold.CollarTree
import Canon.Manifold3.GeometricDecomposition.Proofs.SeifertPiece
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.TopBandFamily

/-!
# The compact piece of an open Seifert piece

Let incompressible tori bound an open piece of a closed irreducible manifold, and let a closed set
lie behind each of them.  The closure of the piece is the piece of a family of bands that lie just
behind the tori, so it is a compact manifold with these tori as its boundary; a Seifert fibration of
the open piece extends to it.

## Main results

* `GraphManifold.HasEnds.exists_bands`: disjoint bands that begin at the tori.
* `GraphManifold.HasEnds.nonempty_seifertFibration`
-/

open Topology Manifold3 Set Function
open NormalSurfaces.TorusUniqueness
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.GraphManifold

variable {X K J : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] [TopologicalSpace K]
  [CompactSpace K] [Finite J] {P : Set X} {c : J → K × ℝ → X} {W : J → Set X}

/-- A reparametrisation of the line by the heights over `-ε` that takes `-1` to `0`. -/
theorem exists_isOpenEmbedding_height {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : ℝ → ℝ, IsOpenEmbedding ψ ∧ StrictMono ψ ∧ ψ (-1) = 0 ∧ ∀ s, -ε < ψ s := by
  refine ⟨fun s => ε * Real.exp (s + 1) + -ε,
    (affineHomeomorph ε (-ε) hε.ne').isOpenEmbedding.comp
      (Real.isOpenEmbedding_exp.comp (Homeomorph.addRight 1).isOpenEmbedding),
    fun s t h => ?_, by simp, fun s => ?_⟩
  · have := Real.exp_lt_exp.2 (add_lt_add_left h 1)
    nlinarith
  · have := mul_pos hε (Real.exp_pos (s + 1))
    linarith

namespace HasEnds

variable (h : HasEnds P c W)

include h

omit [T2Space X] [CompactSpace X] [CompactSpace K] [Finite J] in
/-- The closed piece consists of the open piece and of the sets at its ends. -/
theorem mem_compl_interior_iff (x : X) :
    x ∈ (⋃ j, interior (W j))ᶜ ↔ x ∈ P ∨ ∃ j k, c j (k, 0) = x := by
  have hP : x ∈ P ↔ ∀ j, x ∉ W j := by
    rw [← notMem_compl_iff, h.compl_eq, mem_iUnion, not_exists]
  simp only [mem_compl_iff, mem_iUnion, not_exists, h.interior_eq]
  refine ⟨fun hx => or_iff_not_imp_left.2 fun hxP => ?_, ?_⟩
  · obtain ⟨j, hj⟩ := not_forall_not.1 (mt hP.2 hxP)
    obtain ⟨k, hk⟩ := not_not.1 fun hk => hx j ⟨hj, hk⟩
    exact ⟨j, k, hk⟩
  · rintro (hx | ⟨j, k, rfl⟩) i ⟨hi, hk⟩
    · exact hP.1 hx i hi
    · obtain rfl : i = j := by_contra fun hij =>
        disjoint_left.1 (h.pairwise_disjoint hij) hi ((h.mem_iff j _).2 le_rfl)
      exact hk ⟨k, rfl⟩

/-- **Bands behind the ends.**  There are disjoint open collars that agree with the ends up to the
height; the level `-1` is the level `0` of the end. -/
theorem exists_bands : ∃ (b : J → K × ℝ → X) (ψ : J → ℝ → ℝ), (∀ j, IsOpenEmbedding (b j)) ∧
    Pairwise (Disjoint on fun j => range (b j)) ∧
    (∀ j, Continuous (ψ j) ∧ StrictMono (ψ j) ∧ ψ j (-1) = 0) ∧
    ∀ j k s, b j (k, s) = c j (k, ψ j s) := by
  have hnhds : Pairwise (Disjoint on fun j => 𝓝ˢ (W j)) := fun i j hij =>
    (SeparatedNhds.of_isCompact_isCompact (h.isClosed i).isCompact (h.isClosed j).isCompact
      (h.pairwise_disjoint hij)).disjoint_nhdsSet
  obtain ⟨U, hU, hUd⟩ := hnhds.exists_mem_filter_of_disjoint
  have hε : ∀ j, ∃ ε > 0, ∀ k s, -ε < s → c j (k, s) ∈ U j := fun j => by
    obtain ⟨O, hO, hWO, hOU⟩ := mem_nhdsSet_iff_exists.1 (hU j)
    obtain ⟨u, v, -, hv, hu, h0, huv⟩ := generalized_tube_lemma (isCompact_univ (X := K))
      (isCompact_singleton (x := (0 : ℝ))) (hO.preimage (h.isOpenEmbedding j).continuous) (by
        rintro ⟨k, t⟩ ⟨-, rfl⟩
        exact hWO ((h.mem_iff j _).2 le_rfl))
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hv 0 (h0 rfl)
    refine ⟨ε, hε, fun k s hs => hOU ?_⟩
    rcases le_or_gt 0 s with h0 | h0
    · exact hWO ((h.mem_iff j _).2 h0)
    · exact huv (show (k, s) ∈ u ×ˢ v from ⟨hu trivial, hball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
        constructor <;> linarith)⟩)
  choose ε hε hc using hε
  choose ψ hψ hmono h1 hgt using fun j => exists_isOpenEmbedding_height (hε j)
  exact ⟨fun j => c j ∘ Prod.map id (ψ j), ψ,
    fun j => (h.isOpenEmbedding j).comp (IsOpenEmbedding.id.prodMap (hψ j)),
    fun i j hij => (hUd hij).mono (range_subset_iff.2 fun p => hc i _ _ (hgt i p.2))
      (range_subset_iff.2 fun p => hc j _ _ (hgt j p.2)),
    fun j => ⟨(hψ j).continuous, hmono j, h1 j⟩, fun _ _ _ => rfl⟩

omit [T2Space X] [CompactSpace X] [CompactSpace K] in
/-- **The closed piece is a component of the space cut along bands behind the ends.** -/
theorem connectedComponentIn_cut (hP : IsPreconnected P) {b : J → K × ℝ → X} {ψ : J → ℝ → ℝ}
    (hb : ∀ j, IsOpenEmbedding (b j)) (hψ : ∀ j, Continuous (ψ j) ∧ StrictMono (ψ j) ∧ ψ j (-1) = 0)
    (hbc : ∀ j k s, b j (k, s) = c j (k, ψ j s)) {x : X} (hx : x ∈ P) :
    connectedComponentIn (⋃ j, b j '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ x =
      (⋃ j, interior (W j))ᶜ := by
  have hW : ∀ j k s, b j (k, s) ∈ interior (W j) ↔ -1 < s := fun j k s => by
    rw [h.interior_eq, hbc, mem_sdiff, h.mem_iff, ← (hψ j).2.1.lt_iff_lt, (hψ j).2.2,
      lt_iff_le_and_ne]
    refine and_congr_right fun _ => not_congr ⟨fun ⟨k', hk⟩ => ?_, fun h0 => ⟨k, by rw [h0]⟩⟩
    exact (Prod.mk.inj ((h.isOpenEmbedding j).injective hk)).2
  have hV : IsPreconnected (⋃ j, interior (W j))ᶜ := by
    refine hP.subset_closure (fun y hy => (h.mem_compl_interior_iff y).2 (.inl hy)) fun y hy => ?_
    obtain hy | ⟨j, k, rfl⟩ := (h.mem_compl_interior_iff y).1 hy
    · exact subset_closure hy
    · have hc : Continuous fun s : ℝ => c j (k, s) :=
        (h.isOpenEmbedding j).continuous.comp (by fun_prop)
      have h1 : Filter.Tendsto (fun s : ℝ => c j (k, s)) (𝓝[<] 0) (𝓝 (c j (k, 0))) :=
        (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      exact mem_closure_of_tendsto h1 (eventually_mem_nhdsWithin.mono fun s (hs : s < 0) =>
        (h.mem_or j (k, s)).resolve_right fun h' => hs.not_ge ((h.mem_iff j _).1 h'))
  have hxV := (h.mem_compl_interior_iff x).2 (.inl hx)
  have hcut : (⋃ j, interior (W j))ᶜ ⊆ (⋃ j, b j '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ :=
    compl_subset_compl.2 (iUnion_mono fun j => by
      rintro _ ⟨⟨k, s⟩, hs, rfl⟩
      exact (hW j k s).2 hs.1)
  have hdis : ∀ y ∈ (⋃ j, interior (W j))ᶜ, y ∉ ⋃ j, W j \ b j '' {p | p.2 < 1} := by
    intro y hyV hy
    obtain ⟨j, hj, hyb⟩ := mem_iUnion.1 hy
    obtain ⟨k, hk⟩ := not_not.1 fun hk => hyV (mem_iUnion.2 ⟨j, h.interior_eq j ▸ ⟨hj, hk⟩⟩)
    exact hyb ⟨(k, -1), show (-1 : ℝ) < 1 by norm_num, by rw [hbc, (hψ j).2.2, ← hk]⟩
  refine Subset.antisymm ((isPreconnected_iff_subset_of_disjoint_closed.1
    isPreconnected_connectedComponentIn _ (⋃ j, W j \ b j '' {p | p.2 < 1})
    (isOpen_iUnion fun _ => isOpen_interior).isClosed_compl (isClosed_iUnion_of_finite fun j =>
      (h.isClosed j).sdiff ((hb j).isOpenMap _ (isOpen_Iio.preimage continuous_snd)))
    ((connectedComponentIn_subset _ _).trans fun y hy => ?_) ?_).resolve_right fun h' => ?_)
    (hV.subset_connectedComponentIn hxV hcut)
  · refine or_iff_not_imp_left.2 fun hyV => ?_
    obtain ⟨j, hj⟩ := mem_iUnion.1 (not_not.1 hyV)
    refine mem_iUnion.2 ⟨j, interior_subset hj, ?_⟩
    rintro ⟨⟨k, s⟩, hs, rfl⟩
    exact hy (mem_iUnion.2 ⟨j, _, ⟨(hW j k s).1 hj, hs⟩, rfl⟩)
  · exact eq_empty_of_forall_notMem fun y hy => hdis y hy.2.1 hy.2.2
  · exact hdis x hxV (h' (mem_connectedComponentIn (hcut hxV)))

end HasEnds

/-- The levels of a collar of an incompressible torus are incompressible. -/
theorem injective_map_level {Y : Type*} [TopologicalSpace Y] {c : (Circle × Circle) × ℝ → Y}
    (hc : IsOpenEmbedding c) (h : IsPi1Injective (range fun k => c (k, 0)))
    {f : C(Circle × Circle, Y)} {t : ℝ} (hf : ∀ k, f k = c (k, t)) (k : Circle × Circle) :
    Injective (FundamentalGroup.map f k) := by
  let level : C(Circle × Circle, Y) := ⟨fun k => c (k, 0), hc.continuous.comp (by fun_prop)⟩
  refine Canon.fundamentalGroup_map_injective_of_homotopic (f := level) ⟨{
    toFun := fun u => c (u.2, (u.1 : ℝ) * t)
    continuous_toFun := hc.continuous.comp (by fun_prop)
    map_zero_left := fun k => by simp [level]
    map_one_left := fun k => by simp [hf] }⟩
    (injective_map_of_isPi1Injective_range (f := level)
      (hc.isEmbedding.comp (isEmbedding_prodMkLeft 0)) h k)

/-- **The compact piece of an open piece.**  If the open piece between incompressible tori of an
irreducible manifold is Seifert fibred, then so is its closure. -/
theorem HasEnds.nonempty_seifertFibration {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ConnectedSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) 1 Y] (hor : Manifold.IsOrientableB (𝓡 3) Y) (hirr : IsIrreducible Y)
    {J : Type} [Finite J] [Nonempty J] {P : Set Y} {c : J → (Circle × Circle) × ℝ → Y}
    {W : J → Set Y} (h : HasEnds P c W) (hP : IsConnected P)
    (hinj : ∀ j, IsPi1Injective (range fun k => c j (k, 0))) (S : SeifertFibration P) :
    Nonempty (SeifertFibration ↥(⋃ j, interior (W j))ᶜ) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have hTM : TopManifold.IsTopologicalManifold 3 Y := .of_chartedSpace_euclideanSpace
  have hint : Canon.manifoldInterior 3 Y = univ := eq_univ_of_forall fun x =>
    ⟨chartAt (EuclideanSpace ℝ (Fin 3)) x, mem_chart_source _ x⟩
  have hor' := Bridge.isOrientableManifold_of_isOrientableB (n := 3) hor
  obtain ⟨cs, -⟩ := Manifold3.exists_smoothStructure_halfSpace hTM
  obtain ⟨b, ψ, hb, hbd, hψ, hbc⟩ := h.exists_bands
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin J
  let F : TopBandFamily Y :=
    { n := n
      band := b ∘ e.symm
      isOpenEmbedding := fun _ => hb _
      pairwise_disjoint := fun _ _ hij => hbd (e.symm.injective.ne hij)
      range_subset_interior := fun _ => hint ▸ subset_univ _
      isPi1Injective := fun i => Canon.isPi1Injective_range
        ((hb (e.symm i)).isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))) fun k q hq =>
          Path.Homotopic.Quotient.eq.1 ((Canon.fundamentalGroup_map_injective_iff _ k).1
            (injective_map_level (h.isOpenEmbedding _) (hinj _)
              (f := ⟨fun k => b (e.symm i) (k, 0), (hb _).continuous.comp (by fun_prop)⟩)
              (fun k => hbc _ k 0) k) _ (Path.Homotopic.Quotient.eq.2 hq)) }
  obtain ⟨x, hx⟩ := hP.nonempty
  have hcut : F.cut = (⋃ j, b j '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ :=
    congrArg compl (e.symm.surjective.iUnion_comp fun j => b j '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})
  have hpiece : F.piece x = (⋃ j, interior (W j))ᶜ := by
    rw [TopBandFamily.piece, hcut, h.connectedComponentIn_cut hP.isPreconnected hb hψ hbc hx]
  have hmem : ∀ y, y ∈ F.piece x ↔ y ∈ P ∨ ∃ j k, c j (k, 0) = y := fun y => by
    rw [hpiece, h.mem_compl_interior_iff]
  have hxc : x ∈ F.cut := F.piece_subset x ((hmem x).2 (.inl hx))
  have hPc : ∀ j k, c j (k, 0) ∉ P := fun j k hk =>
    (h.compl_eq.symm.subset (mem_iUnion.2 ⟨j, (h.mem_iff j _).2 le_rfl⟩) : _ ∉ P) hk
  have hc : ∀ j, Continuous fun k => c j (k, 0) := fun j =>
    (h.isOpenEmbedding j).continuous.comp (by fun_prop)
  let E : Set ↥(F.piece x) := {y | ∃ j k, c j (k, 0) = y}
  have hEb : E ⊆ Canon.manifoldBoundary 3 ↥(F.piece x) := by
    rintro ⟨_, hy⟩ ⟨j, k, rfl⟩
    rw [F.manifoldBoundary_piece hxc]
    exact .inl (mem_iUnion.2 ⟨e j, (k, -1), .inr rfl, by simp [F, hbc, (hψ j).2.2]⟩)
  have hX : IsBorderedPiece ↥(F.piece x) := by
    refine ⟨isCompact_iff_compactSpace.1 (F.isClosed_piece hxc).isCompact,
      isConnected_iff_connectedSpace.1 ⟨⟨x, F.mem_piece hxc⟩, F.isPreconnected_piece x⟩,
      F.isOrientableManifold_piece hxc hor', F.isIrreducible_piece hxc (hirr.toOther hTM), ?_⟩
    obtain ⟨j⟩ := ‹Nonempty J›
    let f : C(Circle × Circle, ↥(F.piece x)) :=
      ⟨fun k => ⟨c j (k, 0), (hmem _).2 (.inr ⟨j, k, rfl⟩)⟩, (hc j).subtype_mk _⟩
    exact ⟨f, (f.continuous.isClosedEmbedding fun k l hkl => congrArg Prod.fst
        ((h.isOpenEmbedding j).injective (congrArg Subtype.val hkl))).isEmbedding,
      fun k => hEb ⟨j, k, rfl⟩, fun k => Canon.fundamentalGroup_map_injective_of_comp
        (g := (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(F.piece x), Y)))
        (injective_map_level (h.isOpenEmbedding j) (hinj j) (fun _ => rfl) k)⟩
  rw [← hpiece]
  have := hX.compactSpace
  have := hX.connectedSpace
  have hE : IsClosed E := by
    convert (isClosed_iUnion_of_finite fun j => (isCompact_range (hc j)).isClosed).preimage
      (continuous_subtype_val (p := (· ∈ F.piece x))) using 1
    ext y
    simp [E]
  exact SeifertInterior.nonempty_seifertFibration_of_compl hX hE hEb (S.map
    { toFun := fun y => ⟨⟨y, (hmem y).2 (.inl y.2)⟩, fun ⟨j, k, hk⟩ => hPc j k (hk ▸ y.2)⟩
      invFun := fun y => ⟨y, ((hmem y).1 y.1.2).resolve_right y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop })

end FurtherProofs.GraphManifold

end
