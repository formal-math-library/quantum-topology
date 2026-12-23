/-
Bands parallel to the tori in the boundary of a three-manifold.
-/
import Canon.Lemmas.FundamentalGroup.LoopBasis
import Canon.Lemmas.FurtherProofs.UniversalPairing.OuterPieces.Proofs.BoundaryPart
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.CollarExtension
import Canon.Lemmas.TopManifold.CollarRestriction
import Canon.Manifold3.GeometricDecomposition.Proofs.ChamberFamily

/-!
# Bands parallel to the boundary

A family of bands about tori in a three-manifold with boundary `S` gets a further band for each
torus of `S`, in a thin collar of this torus.  Then the piece at a torus of `S` is a collar, and the
other pieces do not change.

## Main results

* `UniversalPairing.exists_torusBands`: the new family and the old pieces in it.
* `UniversalPairing.exists_hasTorusCollars_isGeomAtoroidal`: the pieces that meet `S`.
-/

open BordismB Function Manifold Manifold3.GeometricDecompositionExistence
open NormalSurfaces.TorusUniqueness Set Topology FieldTheoryResults.UniversalPairing

open scoped Manifold ContDiff unitInterval

noncomputable section

namespace UniversalPairing

/-- Finitely many disjoint open collars of tori form a family of bands. -/
theorem exists_topBandFamily_of_finite {X ι : Type} [TopologicalSpace X] [Finite ι]
    {b : ι → (Circle × Circle) × ℝ → X} (ho : ∀ i, IsOpenEmbedding (b i))
    (hd : Pairwise fun i j => Disjoint (range (b i)) (range (b j)))
    (hint : ∀ i, range (b i) ⊆ Canon.manifoldInterior 3 X)
    (hpi : ∀ i, Canon.IsPi1Injective (range fun k => b i (k, 0))) :
    ∃ F : TopBandFamily X, F.cut = (⋃ i, b i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ ∧
      F.ends = ⋃ i, b i '' {p | p.2 = 1 ∨ p.2 = -1} := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  exact ⟨{ n := n
           band := b ∘ e.symm
           isOpenEmbedding _ := ho _
           pairwise_disjoint _ _ hij := hd (e.symm.injective.ne hij)
           range_subset_interior _ := hint _
           isPi1Injective _ := hpi _ },
    congrArg compl (e.symm.surjective.iUnion_comp fun i => b i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}),
    e.symm.surjective.iUnion_comp fun i => b i '' {p | p.2 = 1 ∨ p.2 = -1}⟩

variable {S : ClosedOrientedManifold 2} (A : SigmaManifold S)

/-- An open and closed part of the boundary has a collar off a given closed set. -/
theorem exists_thinCollar {T : Set S.carrier} (hT : IsClopen T) {K : Set A.carrier}
    (hK : IsClosed K) (hKT : ∀ s, boundaryInclusion A s ∉ K) :
    ∃ k : C(↥(boundaryInclusion A '' T) × I, A.carrier), IsClosedEmbedding k ∧
      (∀ y, k (y, 0) = y) ∧ (∀ p, k p ∉ K) ∧ (∀ y t s, k (y, t) = boundaryInclusion A s → t = 0) ∧
      IsOpen (k '' {p | (p.2 : ℝ) < 1}) := by
  obtain ⟨a, ha, hai, ha0⟩ := A.exists_isCollar
  have hac : Continuous a := ha.contMDiff.continuous
  have hao : IsOpenMap a := ha.isOpenMap
  obtain ⟨ε, hε, hεK⟩ := exists_pos_forall_notMem (F := S.carrier)
    (c := fun p => a (halfLineMk p.2, p.1))
    (hac.comp ((continuous_halfLineMk.comp continuous_snd).prodMk continuous_fst)) hK
    fun s => by rw [ha0]; exact hKT s
  have hσ : IsEmbedding (boundaryInclusion A) := A.isBoundary_boundaryMap.2.1
  let ψ : T ≃ₜ ↥(boundaryInclusion A '' T) := hσ.homeomorphImage T
  have hψ : ∀ y, boundaryInclusion A (ψ.symm y) = y := fun y =>
    congrArg Subtype.val (ψ.apply_symm_apply y)
  let k : C(↥(boundaryInclusion A '' T) × I, A.carrier) :=
    ⟨fun p => a (halfLineMk (ε / 2 * p.2), ψ.symm p.1), hac.comp
      ((continuous_halfLineMk.comp (by fun_prop)).prodMk (by fun_prop))⟩
  have : CompactSpace ↥(boundaryInclusion A '' T) :=
    isCompact_iff_compactSpace.1 (hT.isClosed.isCompact.image (boundaryInclusion A).continuous)
  have hpos : ∀ t : I, 0 ≤ ε / 2 * (t : ℝ) := fun t => mul_nonneg (by linarith) t.2.1
  have hcoord : ∀ t : I, halfLineCoord (halfLineMk (ε / 2 * t)) = ε / 2 * t := fun t =>
    halfLineCoord_mk_of_nonneg (hpos t)
  have hki : Injective k := fun p q h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hai h)
    refine Prod.ext (ψ.symm.injective (Subtype.ext h2)) (Subtype.ext ?_)
    have h3 := congrArg halfLineCoord h1
    rw [hcoord, hcoord] at h3
    exact mul_left_cancel₀ (by linarith : ε / 2 ≠ 0) h3
  refine ⟨k, k.continuous.isClosedEmbedding hki, fun y => ?_, fun p => ?_, fun y t s h => ?_, ?_⟩
  · show a (halfLineMk (ε / 2 * (0 : ℝ)), _) = _
    rw [mul_zero, ha0]
    exact hψ y
  · refine hεK ((ψ.symm p.1 : S.carrier), ε / 2 * p.2) ?_
    rw [abs_of_nonneg (hpos _)]
    nlinarith [p.2.2.2, p.2.2.1]
  · have h1 := congrArg halfLineCoord (Prod.mk.inj (hai (h.trans (ha0 s).symm))).1
    rw [hcoord, halfLineCoord_mk_of_nonneg le_rfl] at h1
    exact Subtype.ext ((mul_eq_zero.1 h1).resolve_left (by linarith))
  · convert hao _ (((isOpen_lt continuous_halfLineCoord (continuous_const (y := ε / 2))).preimage
      continuous_fst).inter (hT.isOpen.preimage continuous_snd)) using 1
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨_, ⟨?_, (ψ.symm p.1).2⟩, rfl⟩
      show halfLineCoord (halfLineMk (ε / 2 * p.2)) < ε / 2
      rw [hcoord]
      have : (p.2 : ℝ) < 1 := hp
      nlinarith
    · rintro ⟨⟨r, s⟩, ⟨hr, hs⟩, rfl⟩
      have hr' : halfLineCoord r < ε / 2 := hr
      have hr0 := halfLineCoord_nonneg r
      refine ⟨(ψ ⟨s, hs⟩, ⟨halfLineCoord r / (ε / 2), by positivity, ?_⟩), ?_, ?_⟩
      · exact (div_le_one (by linarith)).2 hr'.le
      · exact (div_lt_one (by linarith)).2 hr'
      · show a (halfLineMk (ε / 2 * (halfLineCoord r / (ε / 2))), (ψ.symm (ψ ⟨s, hs⟩)).1) = _
        rw [mul_div_cancel₀ _ (by linarith : ε / 2 ≠ 0), halfLineMk_coord, ψ.symm_apply_apply]

/-- **Bands parallel to the boundary.** A family of bands gets a further band for each torus of the
boundary, so that the pieces at these tori are collars.  The old pieces go onto the other pieces,
and the components of the boundary which are no tori stay in place, with the classes of the paths
between them. -/
theorem exists_torusBands (hinj : ∀ s, Injective (FundamentalGroup.map (boundaryInclusion A) s))
    (F : TopBandFamily A.carrier) :
    ∃ (F' : TopBandFamily A.carrier) (h : C(F.cut, F'.cut)), IsOpenEmbedding h ∧
      F'.cut ⊆ F.cut ∧ HasTorusCollars A F' ∧
      (∀ s, ConnectedComponents.mk s ∈ nonTori S → ∀ hs : boundaryInclusion A s ∈ F.cut,
        (h ⟨_, hs⟩ : A.carrier) = boundaryInclusion A s) ∧
      ∀ {a : A.carrier} {s t : S.carrier}, ConnectedComponents.mk s ∈ nonTori S →
        ConnectedComponents.mk t ∈ nonTori S → ∀ (g : Path a (boundaryInclusion A s))
          (g' : Path a (boundaryInclusion A t)), pieceArcs F.cut g g' ⊆ pieceArcs F'.cut g g' := by
  have := secondCountableTopology_carrier A
  have hloc : LocallyConnectedSpace S.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  have hfin : Finite (ConnectedComponents S.carrier) := finite_of_compact_of_discrete
  have hXt : Canon.IsTopologicalManifoldWithBoundary 3 A.carrier :=
    Canon.isTopologicalManifoldWithBoundary_of_chartedSpace
  have hf : IsEmbedding (boundaryInclusion A) := A.isBoundary_boundaryMap.2.1
  let T : Set S.carrier := {s | ConnectedComponents.mk s ∉ nonTori S}
  have hT : IsClopen T :=
    (isClopen_discrete (nonTori S)ᶜ).preimage ConnectedComponents.continuous_coe
  -- a thin collar of the tori away from the bands
  let K : Set A.carrier := ⋃ i, F.band i '' (univ ×ˢ Icc (-2 : ℝ) 2)
  have hK : IsClosed K := isClosed_iUnion_of_finite fun i =>
    ((isCompact_univ.prod isCompact_Icc).image (F.isOpenEmbedding i).continuous).isClosed
  have hKf : ∀ s, boundaryInclusion A s ∉ K := fun s hs => by
    obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 hs
    have h := F.range_subset_interior i ⟨p, hp⟩
    rw [TopManifold.other_manifoldInterior_eq_modelInterior] at h
    exact ModelWithCorners.disjoint_interior_boundary.notMem_of_mem_left h
      (A.isBoundary_boundaryMap.2.2.1 ▸ mem_range_self s)
  obtain ⟨k, hk, hk0, hkK, hkf, hko⟩ := exists_thinCollar A hT hK hKf
  obtain ⟨g, hgc, hgi, hg1, hg2, -⟩ := exists_squeeze one_lt_two
  let θ : ℝ → I := fun r =>
    ⟨1 / 2 + g r / 4, by constructor <;> linarith [(abs_lt.1 (hg2 r)).1, (abs_lt.1 (hg2 r)).2]⟩
  have hθc : Continuous θ := (continuous_const.add (hgc.div_const 4)).subtype_mk _
  have hθi : Injective θ := fun r r' h => hgi (by
    have h' : 1 / 2 + g r / 4 = 1 / 2 + g r' / 4 := congrArg Subtype.val h
    linarith)
  have hθ1 : ∀ r ∈ Ioo (-1 : ℝ) 1, (θ r : ℝ) ∈ Ioo (1 / 4 : ℝ) (3 / 4) := fun r hr => by
    show 1 / 2 + g r / 4 ∈ _
    rw [hg1 r (abs_lt.2 hr).le]
    constructor <;> linarith [hr.1, hr.2]
  have hθ2 : ∀ t : I, (t : ℝ) ∈ Ioo (1 / 4 : ℝ) (3 / 4) → ∃ r ∈ Ioo (-1 : ℝ) 1, θ r = t :=
    fun t ht => by
      have hr : 4 * (t : ℝ) - 2 ∈ Ioo (-1 : ℝ) 1 := by constructor <;> linarith [ht.1, ht.2]
      refine ⟨_, hr, Subtype.ext ?_⟩
      show 1 / 2 + g (4 * t - 2) / 4 = t
      rw [hg1 _ (abs_lt.2 hr).le]
      ring
  -- the bands
  let τ (c : {c : ConnectedComponents S.carrier // c ∉ nonTori S}) :
    connectedComponent (Quotient.out c.1) ≃ₜ Circle × Circle := (not_isEmpty_iff.1 c.2).some
  have hmk : ∀ c κ, ConnectedComponents.mk ((τ c).symm κ : S.carrier) = c.1 := fun c κ =>
    (ConnectedComponents.coe_eq_coe'.2 ((τ c).symm κ).2).trans (Quotient.out_eq _)
  let μ (c : {c : ConnectedComponents S.carrier // c ∉ nonTori S}) (κ : Circle × Circle) :
    ↥(boundaryInclusion A '' T) :=
    ⟨boundaryInclusion A ((τ c).symm κ), mem_image_of_mem _ fun h => c.2 (hmk c κ ▸ h)⟩
  have hμc : ∀ c, Continuous (μ c) := fun c => by fun_prop
  have hμi : ∀ {c c' κ κ'}, μ c κ = μ c' κ' → c = c' ∧ κ = κ' := fun {c c' κ κ'} h => by
    have h1 := hf.injective (congrArg Subtype.val h)
    obtain rfl : c = c' := Subtype.ext (by rw [← hmk c κ, ← hmk c' κ', h1])
    exact ⟨rfl, (τ c).symm.injective (Subtype.ext h1)⟩
  have hμs : ∀ y, ∃ c κ, μ c κ = y := fun ⟨y, s, hs, hy⟩ => by
    let c : {c : ConnectedComponents S.carrier // c ∉ nonTori S} := ⟨ConnectedComponents.mk s, hs⟩
    refine ⟨c, τ c ⟨s, ConnectedComponents.coe_eq_coe'.1 (Quotient.out_eq c.1).symm⟩,
      Subtype.ext ?_⟩
    simp [μ, hy]
  let b : Fin F.n ⊕ {c : ConnectedComponents S.carrier // c ∉ nonTori S} →
      (Circle × Circle) × ℝ → A.carrier :=
    Sum.elim (fun i => F.band i ∘ Prod.map id g) fun c p => k (μ c p.1, θ p.2)
  have hb : ∀ i, IsOpenEmbedding (b i) ∧ range (b i) ⊆ Canon.manifoldInterior 3 A.carrier := by
    refine fun i => isOpenEmbedding_torusLine hXt ?_ ?_
    · rcases i with i | c
      · exact (F.isOpenEmbedding i).continuous.comp (by fun_prop)
      · exact k.continuous.comp (((hμc c).comp continuous_fst).prodMk (hθc.comp continuous_snd))
    · rcases i with i | c
      · exact (F.isOpenEmbedding i).injective.comp (injective_id.prodMap hgi)
      · intro p q h
        obtain ⟨h1, h2⟩ := Prod.mk.inj (hk.injective h)
        exact Prod.ext (hμi h1).2 (hθi h2)
  have hbK : ∀ i (p : (Circle × Circle) × ℝ), F.band i (p.1, g p.2) ∈ K := fun i p => mem_iUnion.2
    ⟨i, _, ⟨mem_univ _, (abs_lt.1 (hg2 _)).1.le, (abs_lt.1 (hg2 _)).2.le⟩, rfl⟩
  obtain ⟨F', hcut, -⟩ := exists_topBandFamily_of_finite (fun i => (hb i).1) (fun i j hij => by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    rcases i with i | c <;> rcases j with j | c'
    · exact disjoint_left.1 (F.pairwise_disjoint fun h => hij (congrArg _ h)) ⟨_, rfl⟩ ⟨_, hq⟩
    · exact hkK _ (mem_of_eq_of_mem hq (hbK i p))
    · exact hkK _ (mem_of_eq_of_mem hq.symm (hbK j q))
    · exact hij (congrArg _ (hμi (Prod.mk.inj (hk.injective hq)).1).1.symm)) (fun i => (hb i).2)
    (fun i => by
      rcases i with i | c
      · exact (congrArg (fun r => range fun κ => F.band i (κ, r)) (hg1 0 (by simp))) ▸
          F.isPi1Injective i
      · let l : C(Circle × Circle, S.carrier) := ⟨fun κ => (τ c).symm κ, by fun_prop⟩
        have hl : IsEmbedding l := IsEmbedding.subtypeVal.comp (τ c).symm.isEmbedding
        have hlr : IsClopen (range l) := by
          rw [show range l = connectedComponent (Quotient.out c.1) from
            ((τ c).symm.surjective.range_comp Subtype.val).trans Subtype.range_coe]
          exact ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
        let m : C(Circle × Circle, A.carrier) := ⟨fun κ => k (μ c κ, θ 0), by fun_prop⟩
        have hm : ((boundaryInclusion A).comp l).Homotopic m := ⟨{
          toFun p := k (μ c p.2, p.1 * θ 0)
          continuous_toFun := by fun_prop
          map_zero_left κ := by simp [hk0, μ, l]
          map_one_left κ := by simp [m] }⟩
        have hmi : ∀ κ, Injective (FundamentalGroup.map m κ) := fun κ =>
          Canon.fundamentalGroup_map_injective_of_homotopic hm fun u v huv => by
            simp only [Canon.fundamentalGroup_map_comp_apply] at huv
            exact (FundamentalGroup.map_bijective_of_isClopen_range l hl hlr κ).1 (hinj _ huv)
        exact Canon.isPi1Injective_range ((hb (.inr c)).1.isEmbedding.comp
          (isEmbedding_prodMkLeft (0 : ℝ))) fun κ q hq => Path.Homotopic.Quotient.eq.1
            ((Canon.fundamentalGroup_map_injective_iff m κ).1 (hmi κ) _
              (Path.Homotopic.Quotient.eq.2 hq)))
  have hmem : ∀ x, x ∈ F'.cut ↔ x ∈ F.cut ∧ ∀ y t, k (y, t) = x →
      (t : ℝ) ∉ Ioo (1 / 4 : ℝ) (3 / 4) := fun x => by
    rw [hcut]
    simp only [TopBandFamily.cut, mem_compl_iff, mem_iUnion, not_exists]
    constructor
    · refine fun h => ⟨fun i ⟨p, hp, hpx⟩ => h (.inl i) ⟨p, hp, ?_⟩, fun y t hyt ht => ?_⟩
      · exact (congrArg (fun r => F.band i (p.1, r)) (hg1 _ (abs_lt.2 hp).le)).trans hpx
      · obtain ⟨r, hr, rfl⟩ := hθ2 t ht
        obtain ⟨c, κ, rfl⟩ := hμs y
        exact h (.inr c) ⟨(κ, r), hr, hyt⟩
    · rintro ⟨h1, h2⟩ (i | c) ⟨p, hp, rfl⟩
      · exact h1 i ⟨p, hp, (congrArg (fun r => F.band i (p.1, r)) (hg1 _ (abs_lt.2 hp).le)).symm⟩
      · exact h2 _ _ rfl (hθ1 _ hp)
  have hkcut : ∀ p, k p ∈ F.cut := fun p => by
    simp only [TopBandFamily.cut, mem_compl_iff, mem_iUnion, not_exists]
    rintro i ⟨q, hq, hqp⟩
    exact hkK p (hqp ▸ mem_iUnion.2
      ⟨i, q, ⟨mem_univ _, by linarith [hq.1], by linarith [hq.2]⟩, rfl⟩)
  -- the push away from the boundary
  obtain ⟨G, hG', hG⟩ := TopManifold.exists_collarPush_map hk hko
    ⟨fun p => ⟨p.1 + (1 - p.2) * (3 / 4 * (1 - p.1)), by
      have h1 := mul_nonneg (sub_nonneg.2 p.2.2.2) (sub_nonneg.2 p.1.2.2)
      have h2 := mul_nonneg p.2.2.1 (sub_nonneg.2 p.1.2.2)
      constructor <;> linarith [p.1.2.1, p.1.2.2]⟩, by fun_prop⟩
    fun _ => Subtype.ext (by simp)
  have hG1 : ∀ x, G (x, 1) = x := fun x => by
    by_cases hx : x ∈ range k
    · obtain ⟨p, rfl⟩ := hx
      exact (hG' p.1 p.2 1).trans (congrArg (fun t => k (p.1, t)) (Subtype.ext (by simp)))
    · exact hG x hx 1
  have hGk : ∀ q (t : I), G (k (q, t), 0) = k (q, ⟨(3 + t) / 4, by
      constructor <;> linarith [t.2.1, t.2.2]⟩) := fun q t =>
    (hG' q t 0).trans (congrArg (fun t => k (q, t)) (Subtype.ext (by
      show (t : ℝ) + (1 - 0) * (3 / 4 * (1 - t)) = _
      ring)))
  have hks : ∀ s, ConnectedComponents.mk s ∈ nonTori S → boundaryInclusion A s ∉ range k := by
    rintro s hs ⟨⟨⟨_, s', hs1, rfl⟩, u⟩, hu⟩
    obtain rfl := hkf _ _ _ hu
    rw [hk0] at hu
    exact hs1 (hf.injective hu ▸ hs)
  have hGcut : ∀ x ∈ F.cut, G (x, 0) ∈ F'.cut := fun x hx => by
    by_cases hxr : x ∈ range k
    · obtain ⟨⟨q, t⟩, rfl⟩ := hxr
      rw [hGk, hmem]
      refine ⟨hkcut _, fun y u e hu => ?_⟩
      obtain rfl := (Prod.mk.inj (hk.injective e)).2
      have h2 : (3 + (t : ℝ)) / 4 < 3 / 4 := hu.2
      linarith [t.2.1]
    · rw [hG x hxr, hmem]
      exact ⟨hx, fun y t e => (hxr ⟨_, e⟩).elim⟩
  let h : C(F.cut, F'.cut) := ⟨fun x => ⟨G (x, 0), hGcut x x.2⟩, by fun_prop⟩
  have hh : ∀ x, (h x : A.carrier) = G (x, 0) := fun x => rfl
  have hhi : Injective h := fun x x' e => by
    have e' : G (x, 0) = G (x', 0) := congrArg Subtype.val e
    refine Subtype.ext ?_
    by_cases hx : (x : A.carrier) ∈ range k <;> by_cases hx' : (x' : A.carrier) ∈ range k
    · obtain ⟨⟨q, t⟩, hq⟩ := hx
      obtain ⟨⟨q', t'⟩, hq'⟩ := hx'
      rw [← hq, ← hq', hGk, hGk] at e'
      obtain ⟨h1, h2⟩ := Prod.mk.inj (hk.injective e')
      have h3 : (3 + (t : ℝ)) / 4 = (3 + (t' : ℝ)) / 4 := congrArg Subtype.val h2
      rw [← hq, ← hq', h1, Subtype.ext (by linarith : (t : ℝ) = t')]
    · obtain ⟨⟨q, t⟩, hq⟩ := hx
      rw [← hq, hGk, hG _ hx'] at e'
      exact (hx' ⟨_, e'⟩).elim
    · obtain ⟨⟨q, t⟩, hq⟩ := hx'
      rw [← hq, hGk, hG _ hx] at e'
      exact (hx ⟨_, e'.symm⟩).elim
    · rwa [hG _ hx, hG _ hx'] at e'
  have : CompactSpace F.cut := isCompact_iff_compactSpace.1 F.isClosed_cut.isCompact
  have hC : IsClosed (k '' {p | (p.2 : ℝ) ≤ 1 / 4}) :=
    hk.isClosedMap _ (isClosed_le (by fun_prop) continuous_const)
  have hhr : range h = {x : F'.cut | (x : A.carrier) ∈ k '' {p | (p.2 : ℝ) ≤ 1 / 4}}ᶜ := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩ ⟨⟨y, t⟩, ht, hyt⟩
      have ht' : (t : ℝ) ≤ 1 / 4 := ht
      rw [hh] at hyt
      by_cases hz : (z : A.carrier) ∈ range k
      · obtain ⟨⟨q, u⟩, hq⟩ := hz
        rw [← hq, hGk] at hyt
        have h3 : (t : ℝ) = (3 + (u : ℝ)) / 4 :=
          congrArg Subtype.val (Prod.mk.inj (hk.injective hyt)).2
        linarith [u.2.1]
      · exact hz ⟨_, hyt.trans (hG _ hz _)⟩
    · intro hx
      obtain ⟨h1, h2⟩ := (hmem _).1 x.2
      by_cases hxr : (x : A.carrier) ∈ range k
      · obtain ⟨⟨y, t⟩, hyt⟩ := hxr
        have h3 : 1 / 4 < (t : ℝ) := not_le.1 fun h => hx ⟨_, h, hyt⟩
        have h4 : 3 / 4 ≤ (t : ℝ) := not_lt.1 fun h => h2 y t hyt ⟨h3, h⟩
        refine ⟨⟨k (y, ⟨4 * t - 3, by linarith, by linarith [t.2.2]⟩), hkcut _⟩, Subtype.ext ?_⟩
        rw [hh, hGk, ← hyt]
        exact congrArg (fun t => k (y, t)) (Subtype.ext (by simp))
      · exact ⟨⟨x, h1⟩, Subtype.ext (hG _ hxr _)⟩
  refine ⟨F', h, ⟨(h.continuous.isClosedEmbedding hhi).isEmbedding, ?_⟩,
    fun x hx => ((hmem x).1 hx).1, ?_, fun s hs _ => hG _ (hks s hs) 0, ?_⟩
  · rw [hhr]
    exact (hC.preimage continuous_subtype_val).isOpen_compl
  · intro s t hs p
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    have hγcut : ∀ u, (γ u : A.carrier) ∈ F'.cut := fun u => by
      obtain ⟨s, hs⟩ := mem_iUnion.1 (γ u).2
      exact F'.piece_subset _ hs
    have hγ : {u | (γ u : A.carrier) ∈ k '' {p | (p.2 : ℝ) ≤ 1 / 4}} = univ := by
      refine IsClopen.eq_univ ⟨hC.preimage (by fun_prop), ?_⟩ ⟨0, ?_⟩
      · convert (TopManifold.isOpen_image_collar_lt hk hko (a := 3 / 4) (by norm_num)).preimage
          (continuous_subtype_val.comp γ.continuous) using 1
        ext u
        constructor
        · rintro ⟨p, hp, e⟩
          have hp' : (p.2 : ℝ) ≤ 1 / 4 := hp
          exact ⟨p, show (p.2 : ℝ) < 3 / 4 by linarith, e⟩
        · rintro ⟨p, hp, e⟩
          exact ⟨p, not_lt.1 fun h => ((hmem _).1 (hγcut u)).2 p.1 p.2 e ⟨h, hp⟩, e⟩
      · refine ⟨(⟨_, mem_image_of_mem _ hs⟩, 0), by norm_num, (hk0 _).trans ?_⟩
        exact congrArg Subtype.val γ.source.symm
    have hγr : ∀ u, (γ u : A.carrier) ∈ range k := fun u =>
      image_subset_range _ _ (hγ.ge (mem_univ u))
    let δ : C(I, ↥(boundaryInclusion A '' T) × I) :=
      ⟨fun u => hk.isEmbedding.toHomeomorph.symm ⟨γ u, hγr u⟩, by fun_prop⟩
    have hδ : ∀ u, k (δ u) = γ u := fun u =>
      congrArg Subtype.val (hk.isEmbedding.toHomeomorph.apply_symm_apply ⟨γ u, hγr u⟩)
    have hδ4 : ∀ u, ((δ u).2 : ℝ) ≤ 1 / 4 := fun u => by
      obtain ⟨p, hp, e⟩ := hγ.ge (mem_univ u)
      rwa [hk.injective ((hδ u).trans e.symm)]
    have hδ0 : ∀ u s, (γ u : A.carrier) = boundaryInclusion A s →
        (δ u).2 = 0 ∧ (δ u).1 = boundaryInclusion A s := fun u s e => by
      have h0 := hkf _ _ _ ((hδ u).trans e)
      exact ⟨h0, by rw [← hk0, ← h0]; exact (hδ u).trans e⟩
    have hs0 := hδ0 0 s (congrArg Subtype.val γ.source)
    have ht0 := hδ0 1 t (congrArg Subtype.val γ.target)
    let ψ := hf.homeomorphImage T
    have hψ : ∀ y, boundaryInclusion A (ψ.symm y) = y := fun y =>
      congrArg Subtype.val (ψ.apply_symm_apply y)
    let β : Path s t :=
      { toFun u := ψ.symm (δ u).1
        continuous_toFun := by fun_prop
        source' := hf.injective ((hψ _).trans hs0.2)
        target' := hf.injective ((hψ _).trans ht0.2) }
    let E : C(I × I, A.carrier) := ⟨fun p => k ((δ p.2).1, p.1 * (δ p.2).2), by fun_prop⟩
    have hE0 : ∀ p : I × I, p.1 * (δ p.2).2 = 0 → E p = boundaryInclusion A (β p.2) := fun p h =>
      (congrArg (fun t => k ((δ p.2).1, t)) h).trans ((hk0 _).trans (hψ _).symm)
    have hE : ∀ p, E p ∈ F'.piece (boundaryInclusion A s) := fun p => by
      refine (isPreconnected_range E.continuous).subset_connectedComponentIn ⟨(0, 0), ?_⟩ ?_
        ⟨p, rfl⟩
      · rw [hE0 _ (zero_mul _), β.source]
      · rintro _ ⟨p, rfl⟩
        refine (hmem _).2 ⟨hkcut _, fun y u e hu => ?_⟩
        have h1 : (u : ℝ) = p.1 * (δ p.2).2 := congrArg Subtype.val (Prod.mk.inj (hk.injective e)).2
        have h2 := mul_le_of_le_one_left (δ p.2).2.2.1 p.1.2.2
        linarith [hu.1, hδ4 p.2]
    refine ⟨β, pathArrow_eq ⟨{
      toFun p := ⟨E p, mem_iUnion.2 ⟨s, hE p⟩⟩
      continuous_toFun := by fun_prop
      map_zero_left u := Subtype.ext (hE0 (0, u) (zero_mul _))
      map_one_left u := Subtype.ext ?_
      prop' := ?_ }⟩⟩
    · show k ((δ u).1, 1 * (δ u).2) = γ u
      rw [one_mul]
      exact hδ u
    · rintro r u (rfl | rfl)
      · exact Subtype.ext (hE0 (r, 0) (by rw [hs0.1, mul_zero]))
      · exact Subtype.ext (hE0 (r, 1) (by rw [ht0.1, mul_zero]))
  · rintro a s t hs ht g g' _ ⟨η, hη, rfl⟩
    let η' : Path (boundaryInclusion A s) (boundaryInclusion A t) :=
      { toFun u := G (η u, 0)
        continuous_toFun := by fun_prop
        source' := by rw [η.source, hG _ (hks s hs)]
        target' := by rw [η.target, hG _ (hks t ht)] }
    have h1 : η'.Homotopic η := ⟨{
      toFun p := G (η p.2, p.1)
      continuous_toFun := by fun_prop
      map_zero_left _ := rfl
      map_one_left _ := hG1 _
      prop' := ?_ }⟩
    · exact ⟨η', fun u => hGcut _ (hη u), congrArg FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.eq.2 (.hcomp (.refl _) (h1.symm.hcomp (.refl _))))⟩
    · rintro r u (rfl | rfl)
      · exact (congrArg (fun x => G (x, r)) η.source).trans
          ((hG _ (hks s hs) r).trans η'.source.symm)
      · exact (congrArg (fun x => G (x, r)) η.target).trans
          ((hG _ (hks t ht) r).trans η'.target.symm)

variable {A}

/-- **The pieces that meet the boundary.** If they are geometrically atoroidal where the boundary is
no torus, this stays so for a family of bands with collars at the tori of the boundary, and the
classes of the paths between the other components of the boundary stay the same. -/
theorem exists_hasTorusCollars_isGeomAtoroidal
    (hinj : ∀ s, Injective (FundamentalGroup.map (boundaryInclusion A) s))
    {F : TopBandFamily A.carrier} (hF : ∀ v : OuterPiece A F, IsGeomAtoroidal v.1) :
    ∃ F' : TopBandFamily A.carrier, F'.cut ⊆ F.cut ∧ HasTorusCollars A F' ∧
      (∀ v : OuterPiece A F', IsGeomAtoroidal v.1) ∧
      ∀ {a : A.carrier} {s t : S.carrier}, ConnectedComponents.mk s ∈ nonTori S →
        ConnectedComponents.mk t ∈ nonTori S → ∀ (g : Path a (boundaryInclusion A s))
          (g' : Path a (boundaryInclusion A t)), pieceArcs F.cut g g' ⊆ pieceArcs F'.cut g g' := by
  obtain ⟨F', h, hh, hsub, hT, h0, harc⟩ := exists_torusBands A hinj F
  refine ⟨F', hsub, hT, ?_, harc⟩
  rintro ⟨_, i, rfl⟩
  have hs := boundaryInclusion_mem_cut A F (Quotient.out i.1)
  obtain ⟨e, -⟩ := exists_homeomorph_component_of_isOpenEmbedding F.isClosed_cut.isCompact hh hs
  have hi : ConnectedComponents.mk (Quotient.out i.1) = i.1 := Quotient.out_eq i.1
  rw [h0 _ (by rw [hi]; exact i.2) hs] at e
  exact (hF (outerPiece A F i)).of_homeomorph e

end UniversalPairing
