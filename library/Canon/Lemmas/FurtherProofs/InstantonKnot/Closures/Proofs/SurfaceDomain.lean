/-
Domains of closed surfaces that are bounded by circles.
-/
import Canon.Lemmas.BordismPresentation.Markings.Proofs.CollaredType
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.CircleBand
import Canon.Lemmas.SkeinStructure.Guts.FrontierAnnuli
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Lemmas.Surface.TypeBoundary
import Canon.Lemmas.Surface.TypeEuler
import Canon.Lemmas.TopManifold.Double
import Canon.Lemmas.Topology.FinitePieces
import Canon.Surface.Basic.Witnesses.TorusNotSphere

/-!
# Domains of closed surfaces

A connected closed domain of a closed surface whose frontier consists of disjoint circles is a
compact surface with these circles for boundary.

## Main results

* `InstantonKnot.exists_isOfType_of_frontier`: its type, and the Euler characteristic of what lies
  outside.
* `InstantonKnot.isOfType_compl_band`: the outside of a band.
-/

open Function Set Topology AlgebraicTopology Surface

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {S : Type} [TopologicalSpace S] {g n : ℕ}

theorem isPlanarAt_of_isOfType (hS : IsOfType S g 0 0) (x : S) : IsPlanarAt x :=
  not_not.1 fun hx => (hS.topManifold_boundary_eq_setOf_not_isPlanarAt.symm.trans
    (hS.topManifold_boundary_eq_empty_iff.2 rfl)).subset hx

/-- A compact surface in a closed one is the closure of its interior, and its boundary is its
frontier. -/
theorem frontier_range_of_isEmbedding {T : Type} [TopologicalSpace T] {h : ℕ}
    (hS : IsOfType S g 0 0) (hT : IsOfType T h n 0) {j : T → S} (hj : IsEmbedding j) :
    interior (range j) = j '' (TopManifold.boundary 2 T)ᶜ ∧
      frontier (range j) = j '' TopManifold.boundary 2 T ∧
      closure (interior (range j)) = range j := by
  have := hS.t2Space
  have := hT.compactSpace
  have hC := (isCompact_range hj.continuous).isClosed
  have hp : ∀ t, IsPlanarAt (hj.toHomeomorph t) ↔ t ∉ TopManifold.boundary 2 T := fun t => by
    rw [isPlanarAt_homeomorph_iff, hT.topManifold_boundary_eq_setOf_not_isPlanarAt]
    exact not_not.symm
  have h1 : interior (range j) = j '' (TopManifold.boundary 2 T)ᶜ := by
    rw [← image_isPlanarAt_eq_interior fun x _ => isPlanarAt_of_isOfType hS x]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨t, rfl⟩ := hj.toHomeomorph.surjective y
      exact ⟨t, (hp t).1 hy, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨_, (hp t).2 ht, rfl⟩
  refine ⟨h1, ?_, (closure_minimal interior_subset hC).antisymm ?_⟩
  · rw [hC.frontier_eq, h1, ← image_univ, ← image_sdiff hj.injective, ← compl_eq_univ_sdiff,
      compl_compl]
  · rw [h1, ← image_univ, ← (TopManifold.dense_compl_boundary_of_forall_exists_chart
      hT.isTopologicalManifold.exists_halfSpace_chart).closure_eq]
    exact image_closure_subset_closure_image hj.continuous

/-- A circle embedded in a closed surface is the middle circle of a band. -/
theorem exists_band_of_isEmbedding (hS : IsOfType S g 0 0) {γ : Circle → S} (hγ : IsEmbedding γ) :
    ∃ β : Circle × ℝ → S, IsOpenEmbedding β ∧ ∀ u, β (u, 0) = γ u := by
  obtain ⟨e⟩ := hS.nonempty_homeomorph_standard
  obtain ⟨β, hβ, h⟩ := exists_band_of_circle (standardOrientation g) (e.isEmbedding.comp hγ)
  exact ⟨e.symm ∘ β, e.symm.isOpenEmbedding.comp hβ, fun u => by simp [h]⟩

/-- **Domains of closed surfaces.**  A connected domain bounded by `n` circles has a type, and the
Euler characteristics of the domain and of its outside add up. -/
theorem exists_isOfType_of_frontier (hS : IsOfType S g 0 0) {C : Set S} (hC : IsClosed C)
    (hcon : IsConnected C) (hreg : closure (interior C) = C) {γ : Fin n → Circle → S}
    (hγ : ∀ i, IsEmbedding (γ i))
    (hd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)))
    (hfr : frontier C = ⋃ i, range (γ i)) :
    ∃ h : ℕ, IsOfType C h n 0 ∧ Subtype.val '' TopManifold.boundary 2 C = frontier C ∧
      eulerCharacteristic ↥(closure Cᶜ) = 2 * h + n - 2 * g := by
  have := hS.t2Space
  have := hS.compactSpace
  choose β hβ hβ0 using fun i => exists_band_of_isEmbedding hS (hγ i)
  obtain ⟨c, hc, hc0⟩ := SkeinStructure.Guts.exists_isCollaredPiece hC hreg β hβ
    (by simpa only [hβ0] using hd) (by simpa only [hβ0] using hfr)
  obtain ⟨e⟩ := hS.nonempty_homeomorph_standard
  -- the type, in the standard surface
  have hi : ∀ i : Fin n, IsOpenEmbedding fun p : Circle × ℝ => ((i, p.1), p.2) := fun i =>
    .of_continuous_injective_isOpenMap (by fun_prop)
      (fun p q h => by simpa [Prod.ext_iff] using h) fun V hV => by
        rw [show (fun p : Circle × ℝ => ((i, p.1), p.2)) '' V =
            {q | q.1.1 = i} ∩ (fun q => (q.1.2, q.2)) ⁻¹' V by
          ext ⟨⟨j, z⟩, t⟩
          simp [eq_comm, and_comm]]
        exact ((isOpen_discrete {i}).preimage (by fun_prop)).inter (hV.preimage (by fun_prop))
  have hκ : ∀ i, IsOpenEmbedding fun p : Circle × ℝ => e (c ((i, p.1), -p.2)) := fun i =>
    e.isOpenEmbedding.comp (hc.flip.isOpenEmbedding.comp (hi i))
  have hκd : Pairwise fun i j : Fin n => Disjoint
      (range fun p : Circle × ℝ => e (c ((i, p.1), -p.2)))
      (range fun p : Circle × ℝ => e (c ((j, p.1), -p.2))) := fun i j hij => disjoint_left.2 <| by
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact hij (congrArg (fun r => r.1.1) (hc.isOpenEmbedding.injective (e.injective hq))).symm
  obtain ⟨h, m, hm, -⟩ := BordismPresentation.Markings.exists_isOfType_of_collars
    (Y := standard g) (fun y => by
      obtain ⟨d, hd⟩ := StandardModel.exists_chart g y
      exact ⟨d.trans
        Complex.orthonormalBasisOneI.repr.toHomeomorph.symm.toOpenPartialHomeomorph, hd, trivial⟩)
    (Canon.isOrientableManifold_of_manifoldOrientation (standardOrientation g).toOther) hκ hκd
    (hC.isCompact.image e.continuous) (hcon.image e e.continuous.continuousOn)
    (fun i p => by rw [e.injective.mem_set_image, hc.mem_iff, neg_nonpos]) (by
      rintro _ ⟨x, hx, rfl⟩
      by_cases hxi : x ∈ interior C
      · exact Or.inl ((e.image_interior C).subset (mem_image_of_mem e hxi))
      · obtain ⟨⟨i, z⟩, hz⟩ := hc.frontier_eq.subset ⟨subset_closure hx, hxi⟩
        exact Or.inr ⟨i, z, by simpa using congrArg e hz⟩)
  replace hm := hm.of_homeomorph (e.isEmbedding.homeomorphImage C).symm
  have hnp := image_not_isPlanarAt_eq_frontier hC fun x _ => isPlanarAt_of_isOfType hS x
  -- the number of circles
  have hmn : m = n := by
    obtain ⟨D, P, hD, hDd, hDP, -, ⟨u⟩⟩ := id hm
    have h1 := card_connectedComponents_not_isPlanarAt_of_homeomorph D (P : Set (standard h))
      (StandardModel.exists_chart h) (fun j => (hD j).continuous) (fun j => (hD j).injective)
      hDd P.finite_toSet hDP u
    have hγc := fun i => isCompact_range (hγ i).continuous
    have v : {x : C // ¬ IsPlanarAt x} ≃ₜ ↥(⋃ i, range (γ i)) :=
      (IsEmbedding.subtypeVal.homeomorphImage {x : C | ¬ IsPlanarAt x}).trans
        (.setCongr (hnp.trans hfr))
    rw [FinitePieces.card_connectedComponents_congr v,
      FinitePieces.card_connectedComponents (fun i => isConnected_range (hγ i).continuous)
        (fun i => (hγc i).isClosed) hd, Nat.card_fin] at h1
    exact h1.symm
  subst hmn
  refine ⟨h, hm, by rwa [hm.topManifold_boundary_eq_setOf_not_isPlanarAt], ?_⟩
  -- the Euler characteristic
  obtain ⟨⟨N, fS⟩, hχS⟩ := hS.eulerCharacteristic_eq_of_compact
  obtain ⟨-, hχC⟩ := hm.eulerCharacteristic_eq_of_compact
  obtain ⟨f, hf⟩ := Manifold.eulerCharacteristic_circle_prod_eq_zero
    (isHomologyFinite_of_contractibleSpace (X := PUnit.{1}))
  obtain ⟨f₃, hχ⟩ := (f.of_homeomorph (Homeomorph.prodPUnit Circle)).fin_prod m
  rw [← eulerCharacteristic_eq_of_homeomorph (Homeomorph.prodPUnit Circle), hf, mul_zero] at hχ
  have key := hc.eulerCharacteristic_add (fS.mono (le_max_left N _)) (f₃.mono (le_max_right N _))
  rw [hχ, hχS, hχC] at key
  push_cast at key
  linarith

/-- **Outside a band.**  A closed surface without an open band whose core does not separate it has
genus one less and two boundary circles. -/
theorem isOfType_compl_band (hS : IsOfType S g 0 0) {β : Circle × ℝ → S} (hβ : IsOpenEmbedding β)
    (hconn : IsConnected (range fun u : Circle => β (u, 0))ᶜ) :
    ∃ k, k + 1 = g ∧ IsOfType ↥(β '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ k 2 0 := by
  have := hS.t2Space
  set O := β '' (univ ×ˢ Ioo (-1 : ℝ) 1) with hO
  have hOo : IsOpen O := hβ.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
  have hmem : ∀ p : Circle × ℝ, β p ∈ O ↔ |p.2| < 1 := fun p => by
    simp [hO, hβ.injective.mem_set_image, abs_lt]
  have hK : IsClosed (β '' (univ ×ˢ Icc (-1 : ℝ) 1)) :=
    ((isCompact_univ.prod isCompact_Icc).image hβ.continuous).isClosed
  -- the outside is a retract of the complement of the core
  have hcon : IsConnected Oᶜ := by
    let f : ℝ → ℝ := fun t => t / |t| * max |t| 1
    have hf : ∀ t, 1 ≤ |t| → f t = t := fun t ht => by
      simp only [f, max_eq_left ht]
      exact div_mul_cancel₀ t (by linarith)
    let r : S → S := extend β (fun p => β (p.1, f p.2)) id
    have hr : ∀ p, r (β p) = β (p.1, f p.2) := hβ.injective.extend_apply _ _
    have hr' : ∀ x ∉ range β, r x = x := fun x hx => extend_apply' _ _ _ hx
    have hrK : ∀ x ∉ β '' (univ ×ˢ Icc (-1 : ℝ) 1), r x = x := fun x hx => by
      by_cases h : x ∈ range β
      · obtain ⟨p, rfl⟩ := h
        rw [hr, hf]
        exact (not_le.1 fun h => hx ⟨p, ⟨mem_univ _, abs_le.1 h⟩, rfl⟩).le
      · exact hr' x h
    convert hconn.image r fun x hx => ContinuousAt.continuousWithinAt ?_ using 1
    · ext x
      constructor
      · intro hx
        refine ⟨x, ?_, ?_⟩
        · rintro ⟨u, rfl⟩
          exact hx ((hmem _).2 (by simp))
        · by_cases h : x ∈ range β
          · obtain ⟨p, rfl⟩ := h
            rw [hr, hf _ (not_lt.1 (mt (hmem p).2 hx))]
          · exact hr' x h
      · rintro ⟨x, hx, rfl⟩ h
        by_cases h1 : x ∈ range β
        · obtain ⟨⟨u, t⟩, rfl⟩ := h1
          have ht : t ≠ 0 := fun h0 => hx ⟨u, by rw [h0]⟩
          rw [hr, hmem, abs_mul, abs_div, abs_abs, div_self (abs_ne_zero.2 ht), one_mul] at h
          exact absurd (le_max_right |t| 1) (not_le.2 ((le_abs_self _).trans_lt h))
        · rw [hr' x h1] at h
          exact h1 (image_subset_range _ _ h)
    · by_cases h : x ∈ range β
      · obtain ⟨⟨u, t⟩, rfl⟩ := h
        have ht : |t| ≠ 0 := abs_ne_zero.2 fun h0 => hx ⟨u, by rw [h0]⟩
        refine hβ.continuousAt_iff.1 ?_
        rw [show r ∘ β = fun p => β (p.1, f p.2) from funext hr]
        refine hβ.continuous.continuousAt.comp (continuousAt_fst.prodMk ?_)
        exact ((continuousAt_snd.div continuousAt_snd.abs ht).mul
          (continuousAt_snd.abs.max continuousAt_const))
      · exact continuousAt_id.congr ((Filter.eventually_of_mem (hK.isOpen_compl.mem_nhds
          fun h' => h (image_subset_range _ _ h')) hrK).mono fun _ h' => h'.symm)
  have hcl : closure O = β '' (univ ×ˢ Icc (-1 : ℝ) 1) := by
    refine (closure_minimal (image_mono (prod_mono_right Ioo_subset_Icc_self)) hK).antisymm ?_
    have := image_closure_subset_closure_image hβ.continuous (s := univ ×ˢ Ioo (-1 : ℝ) 1)
    rwa [closure_prod_eq, closure_univ, closure_Ioo (by norm_num)] at this
  let σ : Fin 2 → ℝ := ![1, -1]
  have hσ : ∀ t : ℝ, |t| = 1 ↔ ∃ i, σ i = t := fun t => by
    simp [σ, Fin.exists_fin_two, abs_eq, eq_comm]
  have hfr : frontier Oᶜ = ⋃ i, range fun u : Circle => β (u, σ i) := by
    rw [frontier_compl, hOo.frontier_eq, hcl]
    ext x
    simp only [mem_sdiff, mem_iUnion, mem_range]
    constructor
    · rintro ⟨⟨⟨u, t⟩, ⟨-, ht⟩, rfl⟩, h⟩
      obtain ⟨i, hi⟩ := (hσ t).1 ((abs_le.2 ht).antisymm (not_lt.1 (mt (hmem (u, t)).2 h)))
      exact ⟨i, u, by rw [hi]⟩
    · rintro ⟨i, u, rfl⟩
      have h := (hσ (σ i)).2 ⟨i, rfl⟩
      exact ⟨⟨_, ⟨mem_univ _, abs_le.1 h.le⟩, rfl⟩, fun h' => h.not_lt ((hmem _).1 h')⟩
  have hreg : closure (interior Oᶜ) = Oᶜ := by
    refine (closure_minimal interior_subset hOo.isClosed_compl).antisymm fun x hx => ?_
    by_cases h : x ∈ closure O
    · rw [hcl] at h
      obtain ⟨⟨u, t⟩, -, rfl⟩ := h
      refine closure_mono (interior_maximal ?_ (hβ.isOpenMap (univ ×ˢ (Metric.closedBall 0 1)ᶜ)
        (isOpen_univ.prod Metric.isClosed_closedBall.isOpen_compl)))
        (image_closure_subset_closure_image hβ.continuous ⟨(u, t), ?_, rfl⟩)
      · rintro _ ⟨p, ⟨-, hp⟩, rfl⟩ h
        exact hp (mem_closedBall_zero_iff.2 ((hmem p).1 h).le)
      · rw [closure_prod_eq, closure_compl, interior_closedBall _ one_ne_zero]
        exact ⟨subset_closure (mem_univ u), mt mem_ball_zero_iff.1 (mt (hmem (u, t)).2 hx)⟩
    · exact subset_closure (interior_compl.symm.subset h)
  have hd : Pairwise fun i j => Disjoint (range fun u : Circle => β (u, σ i))
      (range fun u : Circle => β (u, σ j)) := fun i j hij => disjoint_left.2 <| by
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    have h : σ j = σ i := congrArg Prod.snd (hβ.injective hv)
    fin_cases i <;> fin_cases j <;> first | exact hij rfl | norm_num [σ] at h
  obtain ⟨k, hk, -, hχ⟩ := exists_isOfType_of_frontier hS hOo.isClosed_compl hcon hreg
    (fun i => ((hβ.continuous.comp (by fun_prop)).isClosedEmbedding
      fun u v h => congrArg Prod.fst (hβ.injective h)).isEmbedding) hd hfr
  refine ⟨k, ?_, hk⟩
  let e : Circle × ↥(Icc (-1 : ℝ) 1) ≃ₜ ↥(β '' (univ ×ˢ Icc (-1 : ℝ) 1)) :=
    (((Homeomorph.Set.univ Circle).symm.prodCongr (Homeomorph.refl _)).trans
      (Homeomorph.Set.prod univ _).symm).trans (hβ.isEmbedding.homeomorphImage _)
  rw [compl_compl, hcl, ← eulerCharacteristic_eq_of_homeomorph e,
    (Manifold.eulerCharacteristic_circle_prod_eq_zero
      (isHomologyFinite_of_convex (convex_Icc (-1 : ℝ) 1))).2] at hχ
  push_cast at hχ
  omega

end FurtherProofs.InstantonKnot
