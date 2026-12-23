/-
Cocycles of the pieces of a three-manifold that is cut along tori.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.L2.TorusExtension
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.TopBandFamily

/-!
# Cocycles of the pieces of a three-manifold

A three-manifold is cut along finitely many collared tori that are injective on fundamental groups.
The cocycles of the fundamental group of a piece, with values in the functions on a finite quotient
`G` of the fundamental group of the manifold, that extend to the manifold are given by few linear
equations: their number, divided by the order of `G`, is as small as one likes for all deep `G`.

## Main results

* `Canon.ProfiniteBoundary.exists_finset_linearMap_extension_piece`
-/

open Set Function FundamentalGroup Topology NormalSurfaces.TorusUniqueness
open scoped Manifold

namespace Canon.ProfiniteBoundary

variable {X ι' : Type} [TopologicalSpace X]

/-- The sign of a side of a band. -/
private noncomputable def side (b : Bool) : ℝ := if b then 1 else -1

private theorem abs_side (b : Bool) : |side b| = 1 := by cases b <;> simp [side]

private theorem side_ne_zero (b : Bool) : side b ≠ 0 := fun h => by simpa [h] using abs_side b

/-- The band beyond its middle, on one side. -/
private noncomputable def halfBand (S : TopBandFamily X) (a : Fin S.n × Bool)
    (p : (Circle × Circle) × ℝ) : X := S.band a.1 (p.1, side a.2 * Real.exp p.2)

section

variable (S : TopBandFamily X)

private theorem band_mem_cut {i : Fin S.n} {p : (Circle × Circle) × ℝ} :
    S.band i p ∈ S.cut ↔ 1 ≤ |p.2| := by
  simp only [TopBandFamily.cut, mem_compl_iff, mem_iUnion, not_exists]
  constructor
  · intro h
    by_contra hlt
    exact h i ⟨p, abs_lt.1 (not_le.1 hlt), rfl⟩
  · rintro h j ⟨q, hq, hqp⟩
    obtain rfl : j = i := by_contra fun hij =>
      disjoint_left.1 (S.pairwise_disjoint hij) ⟨q, rfl⟩ ⟨p, hqp.symm⟩
    rw [(S.isOpenEmbedding j).injective hqp] at hq
    exact not_lt.2 h (abs_lt.2 hq)

private theorem isOpenEmbedding_halfBand (a : Fin S.n × Bool) :
    IsOpenEmbedding (halfBand S a) :=
  (S.isOpenEmbedding a.1).comp (IsOpenEmbedding.id.prodMap
    ((Homeomorph.mulLeft₀ (side a.2) (side_ne_zero a.2)).isOpenEmbedding.comp
      Real.isOpenEmbedding_exp))

private theorem disjoint_halfBand {a b : Fin S.n × Bool} (hab : a ≠ b) :
    Disjoint (range (halfBand S a)) (range (halfBand S b)) := by
  rw [disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  by_cases h : a.1 = b.1
  · obtain ⟨i, s⟩ := a
    obtain ⟨j, t⟩ := b
    obtain rfl : i = j := h
    have h1 := congrArg Prod.snd ((S.isOpenEmbedding i).injective hq)
    have h2 := Real.exp_pos p.2
    have h3 := Real.exp_pos q.2
    cases s <;> cases t <;> simp only [side] at h1 <;>
      first | exact hab rfl | (norm_num at h1; linarith)
  · exact disjoint_left.1 (S.pairwise_disjoint h) ⟨_, rfl⟩ ⟨_, hq⟩

/-- A half band whose end meets a piece lies in the piece beyond the end. -/
private theorem halfBand_mem_piece {x : X} {a : Fin S.n × Bool} {k : Circle × Circle}
    (ha : halfBand S a (k, 0) ∈ S.piece x) (p : (Circle × Circle) × ℝ) :
    halfBand S a p ∈ S.piece x ↔ 0 ≤ p.2 := by
  have hcut : ∀ p, halfBand S a p ∈ S.cut ↔ 0 ≤ p.2 := fun p => by
    rw [halfBand, band_mem_cut, abs_mul, abs_side, one_mul, abs_of_pos (Real.exp_pos _),
      Real.one_le_exp_iff]
  refine ⟨fun h => (hcut p).1 (S.piece_subset x h), fun hp => ?_⟩
  have h1 : IsPreconnected (halfBand S a '' (univ ×ˢ Ici (0 : ℝ))) :=
    (isPreconnected_univ.prod isPreconnected_Ici).image _
      (isOpenEmbedding_halfBand S a).continuous.continuousOn
  have h2 := h1.subset_connectedComponentIn (F := S.cut)
    (mem_image_of_mem (halfBand S a) (show (k, (0 : ℝ)) ∈ univ ×ˢ Ici (0 : ℝ) by simp))
    (image_subset_iff.2 fun q hq => (hcut q).2 hq.2)
  rw [TopBandFamily.piece, connectedComponentIn_eq ha]
  exact h2 ⟨p, by simpa using hp, rfl⟩

end

/-- **Cocycles of the pieces of a three-manifold cut along tori.** Those that extend to cocycles
which are coboundaries on given commutative subgroups of the piece, and outside the piece, are
given by few linear equations. -/
theorem exists_finset_linearMap_extension_piece [Finite ι'] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace (EuclideanHalfSpace 3) X] (S : TopBandFamily X)
    {x : X} (hx : x ∈ S.cut) {x₀ : S.piece x}
    {ψ : ι' → Multiplicative ℤ × Multiplicative ℤ →* FundamentalGroup (S.piece x) x₀}
    (hψ : ∀ i, Injective (ψ i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Finset (FundamentalGroup X x₀), 1 ∉ E ∧ ∀ {G : Type} [Group G] [Finite G]
      (f : FundamentalGroup X x₀ →* G), (∀ c ∈ E, f c ≠ 1) →
        ∃ (n : ℕ) (Φ : (FundamentalGroup (S.piece x) x₀ → G → ℝ) →ₗ[ℝ] Fin n → ℝ),
          n ≤ ε * Nat.card G ∧
          ∀ z, IsCocycle (f.comp (map ⟨Subtype.val, continuous_subtype_val⟩ x₀)) z → Φ z = 0 →
            ∃ z' : FundamentalGroup X x₀ → G → ℝ, IsCocycle f z' ∧
              (∀ c, z' (map ⟨Subtype.val, continuous_subtype_val⟩ x₀ c) = z c) ∧
              (∀ i, IsCoboundaryOn f z'
                (range fun c => map ⟨Subtype.val, continuous_subtype_val⟩ x₀ (ψ i c))) ∧
              ∀ (y : ↥(S.piece x)ᶜ) (γ : Path (y : X) x₀), IsCoboundaryOn f z' (range fun ℓ =>
                fundamentalGroupMulEquivOfPath γ
                  (map ⟨Subtype.val, continuous_subtype_val⟩ y ℓ)) := by
  have hman := S.isTopologicalManifoldWithBoundary_piece hx
  have := hman.locallyPathConnectedSpace
  have : ConnectedSpace (S.piece x) :=
    isConnected_iff_connectedSpace.1 ⟨⟨x, S.mem_piece hx⟩, S.isPreconnected_piece x⟩
  have : PathConnectedSpace (S.piece x) := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  -- the half bands that end at the piece
  let ι := {a : Fin S.n × Bool // halfBand S a ((1, 1), 0) ∈ S.piece x}
  have hhP : ∀ (j : ι) p, halfBand S j.1 p ∈ S.piece x ↔ 0 ≤ p.2 := fun j =>
    halfBand_mem_piece S j.2
  let e : ι → C(Circle × Circle, S.piece x) := fun j =>
    ⟨fun k => ⟨halfBand S j.1 (k, 0), (hhP j (k, 0)).2 le_rfl⟩,
      ((isOpenEmbedding_halfBand S j.1).continuous.comp (by fun_prop)).subtype_mk _⟩
  refine exists_finset_linearMap_extension (h := fun j : ι => halfBand S j.1)
    (fun j => isOpenEmbedding_halfBand S j.1)
    (fun i j hij => disjoint_halfBand S fun h => hij (Subtype.ext h)) hhP (fun y hy hyr => ?_)
    (S.isClosed_piece hx) (S.isPi1Injective_piece x x₀) (e := e) (fun j k => rfl) (fun j => ?_)
    hψ hε
  · -- off the ends a piece is a neighbourhood
    have hends : y ∉ S.ends := fun hy' => by
      obtain ⟨i, ⟨k, t⟩, ht, rfl⟩ := mem_iUnion.1 hy'
      obtain ⟨b, hb⟩ : ∃ b, side b = t := by
        rcases ht with ht | ht
        exacts [⟨true, ht.symm⟩, ⟨false, ht.symm⟩]
      have hk : halfBand S (i, b) (k, 0) = S.band i (k, t) := by simp [halfBand, hb]
      exact hyr ⟨(i, b), (halfBand_mem_piece S (hk ▸ hy) _).2 le_rfl⟩ ⟨(k, 0), hk⟩
    obtain ⟨c, hc, -, hcut, hce, -⟩ := S.exists_collar
    rw [← hcut] at hx
    rw [← hce] at hends
    rw [TopBandFamily.piece, ← hcut] at hy ⊢
    exact mem_nhds_piece S.isCompact_middle hc hx hy hends
  · -- the ends are injective
    refine Canon.fundamentalGroup_map_injective_of_comp
      (g := (⟨Subtype.val, continuous_subtype_val⟩ : C(S.piece x, X)))
      (Canon.fundamentalGroup_map_injective_of_homotopic ⟨?_⟩ (injective_map_of_isPi1Injective_range
        (f := ⟨fun k => S.band j.1.1 (k, 0), (S.isOpenEmbedding _).continuous.comp (by fun_prop)⟩)
        ((S.isOpenEmbedding _).isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ)))
        (S.isPi1Injective _) _))
    exact
      { toFun := fun u => S.band j.1.1 (u.2, (u.1 : ℝ) * side j.1.2)
        continuous_toFun := (S.isOpenEmbedding _).continuous.comp (by fun_prop)
        map_zero_left := fun k => by simp
        map_one_left := fun k => by simp [e, halfBand] }

end Canon.ProfiniteBoundary
