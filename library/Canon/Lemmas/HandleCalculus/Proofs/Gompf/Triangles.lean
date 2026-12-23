/-
Four-manifolds over a triangulated one: the triangles.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.CircleMove
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.FibreSurgery
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.SurgeredFibre
import Canon.Lemmas.SimplyConnectedFour.Proofs.Relative.SystemGood
import Canon.Lemmas.Surface.TypeEuler

/-!
# The triangles

Let a four-manifold over the triangulated four-manifold `N` be standard over the edges and regular
over the triangles.  If good circles cut its part over each triangle into a planar piece, then the
surgeries on these circles make all these parts discs, and the manifold can be made standard over
the triangles.

## Main results

* `HandleCalculus.Gompf.exists_isMoveOver_triangles`
-/

open Set Function Filter Topology Metric AlgebraicTopology
open HandleCalculus.Wall (ClosedFour CircleModel SphereModel IsCircleTube squash squash_zero
  thinCircle)
open FurtherTheorems.StableTheory (FourOver)
open SimplyConnectedFour (circleCores circleCores_thin)
open EulerVect (carrier)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {M N : ClosedFour} {T : TriangulationB N.carrier}

/-- The circles are in the interiors of the triangles. -/
theorem IsGoodCut.carrier_eq {f : M.carrier → N.carrier} {s : T.Simplex 2} {g : ℕ}
    {V : Fin g → CircleModel → M.carrier} (h : IsGoodCut f (T.simplex s.1) V) (i : Fin g)
    (θ : Circle) : carrier T (f (V i (0, θ))) = s.1 := by
  obtain ⟨φ, hφ, hφD, δ, -, hV⟩ := h.exists_tube
  obtain ⟨x, hx⟩ := (hV i θ).self_of_nhds
  rw [hx, map_zero, squash_zero]
  exact carrier_eq_of_injective (c := fun x => φ (x, 0))
    (hφ.isLocalDiffeomorph.contMDiff.continuous.comp (.prodMk_left 0))
    (fun x x' h => congrArg Prod.fst (hφ.injective h)) (fun x => (hφD _).2 rfl) x

/-- A triangle that contains an interior point of another triangle is the same one. -/
theorem eq_of_subset_carrier {s t : T.Simplex 2} {y : N.carrier} (hs : s.1 ⊆ carrier T y)
    (ht : y ∈ T.simplex t.1) : s = t :=
  Subtype.ext (Finset.eq_of_subset_of_card_le
    (hs.trans (EulerVect.mem_simplex_iff_carrier_subset.1 ht)) (by rw [s.2.2, t.2.2]))

/-- **Disjoint thin tubes of good circles over all triangles.** -/
theorem exists_fibreCircles {f : C(M.carrier, N.carrier)} (h : ∀ t : T.Simplex 2, ∃ (g : ℕ)
      (V : Fin g → CircleModel → M.carrier), IsGoodCut f (T.simplex t.1) V) :
    ∃ (n : ℕ) (τ : Fin n → T.Simplex 2) (r : Fin n → ℝ) (ψ : Fin n → CellModel 2 2 → N.carrier)
      (x : Fin n → CircleModel → EuclideanSpace ℝ (Fin 2)) (U : Fin n → CircleModel → M.carrier),
      (∀ i, 0 < r i ∧ (∃ h : IsCircleTube M (U i), h.IsGoodNull) ∧
        IsFibreCircle f (τ i) (r i) (ψ i) (x i) (U i)) ∧
      (Pairwise fun i j => Disjoint (range (U i)) (range (U j))) ∧
      ∀ t, Surface.IsOfType ↥(f ⁻¹' T.simplex t.1) (Nat.card {i | τ i = t}) 1 0 ∧
        IsPreconnected (f ⁻¹' T.simplex t.1 \ circleCores U) := by
  choose g V hV using h
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ t, Fin (g t))
  let V' : Fin n → CircleModel → M.carrier := fun i => V (e.symm i).1 (e.symm i).2
  have hVe : ∀ a, V' (e a) = V a.1 a.2 := fun a =>
    congrArg (fun b : Σ t, Fin (g t) => V b.1 b.2) (e.symm_apply_apply a)
  have hVc : ∀ i, Continuous (V' i) := fun i =>
    ((hV _).isCircleTube _).isOpenEmbedding.continuous
  have hK : ∀ i, IsCompact (range fun θ => V' i (0, θ)) := fun i =>
    isCompact_range ((hVc i).comp (.prodMk_right 0))
  have hd : Pairwise fun i j => Disjoint (𝓝ˢ (range fun θ => V' i (0, θ)))
      (𝓝ˢ (range fun θ => V' j (0, θ))) := fun i j hij => by
    refine separatedNhds_iff_disjoint.1 (.of_isCompact_isCompact (hK i) (hK j) ?_)
    have key : ∀ a b : Σ t, Fin (g t), a ≠ b →
        Disjoint (range fun θ => V a.1 a.2 (0, θ)) (range fun θ => V b.1 b.2 (0, θ)) := by
      rintro ⟨t, a⟩ ⟨t', b⟩ hab
      refine disjoint_left.2 fun z ⟨θ, hθ⟩ ⟨θ', hθ'⟩ => ?_
      obtain rfl : t = t' := Subtype.ext (((hV t).carrier_eq a θ).symm.trans
        ((congrArg (fun z => carrier T (f z)) (hθ.trans hθ'.symm)).trans ((hV t').carrier_eq b θ')))
      exact disjoint_left.1 ((hV t).disjoint fun h => hab (congrArg _ h)) ⟨θ, hθ⟩ ⟨θ', hθ'⟩
    exact key _ _ (e.symm.injective.ne hij)
  obtain ⟨O, hO, hOd⟩ := hd.exists_mem_filter_of_disjoint
  have h1 : ∀ i, ∃ (r : ℝ) (ψ : CellModel 2 2 → N.carrier)
      (x : CircleModel → EuclideanSpace ℝ (Fin 2)), 0 < r ∧ r < 1 ∧
      (∃ h : IsCircleTube M (thinCircle r (V' i)), h.IsGoodNull) ∧
      range (thinCircle r (V' i)) ⊆ interior (O i) ∧
      IsFibreCircle f (e.symm i).1 r ψ x (thinCircle r (V' i)) := fun i =>
    (hV _).exists_isFibreCircle _ isOpen_interior fun θ =>
      subset_interior_iff_mem_nhdsSet.2 (hO i) (mem_range_self θ)
  choose r ψ x hr _ hg hrO hx using h1
  refine ⟨n, fun i => (e.symm i).1, r, ψ, x, fun i => thinCircle (r i) (V' i),
    fun i => ⟨hr i, hg i, hx i⟩, fun i j hij => (hOd hij).mono
      ((hrO i).trans interior_subset) ((hrO j).trans interior_subset), fun t => ⟨?_, ?_⟩⟩
  · convert (hV t).isOfType
    exact (Nat.card_congr ((e.symm.subtypeEquiv fun i => Iff.rfl).trans
      (Equiv.sigmaSubtype t))).trans (Nat.card_fin _)
  · rw [circleCores_thin]
    convert (hV t).isPreconnected using 1
    ext z
    refine and_congr_right fun hz => not_congr ?_
    simp only [circleCores, mem_iUnion]
    constructor
    · rintro ⟨i, θ, rfl⟩
      obtain ⟨a, rfl⟩ := e.surjective i
      rw [hVe] at hz ⊢
      obtain rfl : a.1 = t := eq_of_subset_carrier ((hV _).carrier_eq _ θ).ge hz
      exact ⟨a.2, θ, rfl⟩
    · rintro ⟨a, θ, rfl⟩
      exact ⟨e ⟨t, a⟩, θ, by rw [hVe]⟩

/-- A map that is standard at an interior point of a triangle is regular there. -/
theorem isRegularOver_of_isStandardAt (hT : T.IsOfClass (𝓡∂ 4) ∞) {f : C(M.carrier, N.carrier)}
    {s : T.Simplex 2} {y : M.carrier} (hy : carrier T (f y) = s.1) (h : IsStandardAt f (f y)) :
    IsRegularOver f (T.simplex s.1) y := by
  obtain ⟨φ, h1, -, h3, h4, -⟩ := exists_isCellTube_simplex hT s (l := 2) rfl (U := {f y}ᶜ)
    isOpen_compl_singleton fun x hx hxy => hx.ne (hxy ▸ hy)
  obtain ⟨p, -, hp⟩ := (h4 (EulerVect.mem_simplex_iff_carrier_subset.2 hy.le)).resolve_left
    fun h => h rfl
  have h5 : IsStandardOver f {f y} := fun q hq => hq ▸ h
  exact ⟨φ, h1, h3, ⟨p, hp⟩, h5.eventually_contMDiffAt rfl,
    h1.surjective_mfderiv (h5.isLocalDiffeomorphAt rfl) ⟨p, hp⟩⟩

/-- **The triangles.**  Let the manifold be standard over the edges, and let good circles cut its
part over each triangle into a planar piece.  Then a change off the edges makes it standard over the
triangles. -/
theorem exists_isMoveOver_triangles (hT : T.IsOfClass (𝓡∂ 4) ∞) {A : FourOver N.carrier}
    (hA : IsAdmissible A) (hs : IsStandardOver A.map (skeleton T 2))
    (h : ∀ t : T.Simplex 2, ∃ (g : ℕ) (V : Fin g → CircleModel → A.space.carrier),
      IsGoodCut A.map (T.simplex t.1) V) :
    ∃ B, IsMoveOver (skeleton T 2)ᶜ A B ∧ IsStandardOver B.map (skeleton T 3) := by
  have hreg := fun t => (h t).choose_spec.choose_spec.isRegularOver
  obtain ⟨n, τ, r, ψ, x, U, hU, hUd, hUt⟩ := exists_fibreCircles h
  choose hr hU hx using hU
  choose hU hg using hU
  obtain ⟨B, G, K, hB, hst, hK, hBU, hBG, hBK, -⟩ := hA.exists_circleMoves hUd hg
    (H := fun i => fibreHomotopy (r i) (ψ i) (x i))
    (ψ := fun i s => ψ i (0, planePart (squash (r i) s))) fun i => (hx i).isCoreHomotopy (hr i)
  -- the map changes over compact parts of the open triangles
  choose C hC hCs hCU hCH hC0 using fun i => (hx i).exists_isCompact_values
  have hCG : ∀ i q, B.map (G i q) ∈ C i := fun i q => by
    by_cases hq : q.2 = 0
    · rw [show B.map (G i q) = _ from hBG i q.1 q.2 (by rw [hq, norm_zero]; norm_num)]
      exact hC0 i _
    · obtain ⟨a, ha, θ, haθ⟩ := HandleCalculus.Wall.exists_meridian_coords hq
      rw [← haθ, ← hK.map_tube i a ha θ, hBU i _ ha]
      exact hCH i _
  have hm : IsMoveOver (⋃ i, C i) A B := isMoveOver_of_surgery hB hst hK
    (fun i p _ => mem_iUnion.2 ⟨i, hCU i p⟩)
    (fun i p hp _ => mem_iUnion.2 ⟨i, by rw [hBU i p hp]; exact hCH i _⟩)
    (fun i s => mem_iUnion.2 ⟨i, hCG i _⟩) hBK
  have hCk : (⋃ i, C i) ⊆ (skeleton T 2)ᶜ := iUnion_subset fun i q hq hk => by
    have h1 := Finset.card_le_card (hCs i q hq)
    rw [(τ i).2.2] at h1
    exact absurd (h1.trans hk) (by omega)
  have hBs : IsStandardOver B.map (skeleton T 2) :=
    hm.isStandardOver (isCompact_iUnion hC).isClosed (disjoint_right.2 hCk) hs
  suffices hd : ∀ t : T.Simplex 2, IsDiscOver B.map (T.simplex t.1) by
    obtain ⟨B', h1, h2⟩ := exists_isMoveOver_of_isDiscOver hT hB hBs hd
    exact ⟨B', (hm.mono hCk).trans h1, h2⟩
  -- the part over one triangle
  intro t
  set D := T.simplex t.1
  have hJ : ∀ i ∉ {i | τ i = t}, (∀ p, A.map (U i p) ∉ D) ∧ ∀ q, B.map (G i q) ∉ D := fun i hi =>
    ⟨fun p hp => hi (eq_of_subset_carrier (hCs i _ (hCU i p)) hp),
      fun q hq => hi (eq_of_subset_carrier (hCs i _ (hCG i q)) hq)⟩
  have hJG : ∀ i ∈ {i | τ i = t}, ∀ q, B.map (G i q) ∈ D ↔ planePart q.1 = 0 := by
    rintro i rfl
    exact (hx i).apply_sphere_mem_iff (hr i) (hK.map_tube i) (hBU i) (hBG i)
  obtain ⟨h3, h4⟩ := (hUt t).1.eulerCharacteristic_eq_of_compact
  obtain ⟨h5, h6, h7⟩ := surgery_preimage hK hJ (by
    rintro i rfl
    exact (hx i).apply_mem_iff (hr i)) hJG
    (fun z hz => hBK z fun i hi => hz i (image_subset_range _ _ hi))
    (isConnected_iff_connectedSpace.2 (hUt t).1.connectedSpace).nonempty h3 (hUt t).2
  rw [h4] at h7
  have h8 : eulerCharacteristic ↥(B.map ⁻¹' D) = 1 := by
    rw [h7]
    ring
  refine ⟨fun y hy => ?_, ⟨?_, h5⟩, h6, h8⟩
  · by_cases hyG : ∃ i q, G i q = y
    · obtain ⟨i, q, rfl⟩ := hyG
      obtain rfl : τ i = t := eq_of_subset_carrier (hCs i _ (hCG i q)) hy
      exact .inr ((hx i).isRegularOver_sphere (hr i) (hU i) (hK.isSphereTube i)
        (fun p hp => hK.isLocalDiffeomorphAt _ (hK.notMem_circleCores i hp)) (hK.map_tube i) (hBU i)
        (hBG i) ((hJG i rfl q).1 hy))
    obtain ⟨z, hz, rfl⟩ := hK.image_eq.superset (show y ∈ (SimplyConnectedFour.sphereCores G)ᶜ from
      fun hc => by
        obtain ⟨i, s, hs⟩ := mem_iUnion.1 hc
        exact hyG ⟨i, _, hs⟩)
    have hzU : ∀ i, z ∉ range (U i) := by
      rintro i ⟨⟨a, θ⟩, rfl⟩
      exact hyG ⟨i, _, (hK.map_tube i a (fun h0 => hz (mem_iUnion.2 ⟨i, θ, by rw [h0]⟩)) θ).symm⟩
    have he : B.map ∘ K =ᶠ[𝓝 z] A.map := by
      have h1 : IsClosed (⋃ i, U i '' (closedBall 0 1 ×ˢ univ)) :=
        isClosed_iUnion_of_finite fun i => (((isCompact_closedBall _ _).prod isCompact_univ).image
          (hU i).isOpenEmbedding.continuous).isClosed
      filter_upwards [h1.isOpen_compl.mem_nhds (x := z) fun hc => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 hc
        exact hzU i (image_subset_range _ _ hi)] with w hw
      exact hBK w fun i hi => hw (mem_iUnion.2
        ⟨i, image_mono (prod_mono_left ball_subset_closedBall) hi⟩)
    have hzD : A.map z ∈ D := he.eq_of_nhds ▸ hy
    have hr : IsRegularOver A.map D z → IsRegularOver B.map D (K z) := fun h =>
      h.of_comp (hK.isLocalDiffeomorphAt z hz) he
    rcases (EulerVect.mem_simplex_iff_carrier_subset.1 hzD).eq_or_ssubset with h9 | h9
    · exact .inr (hr ((hreg t z hzD).elim (isRegularOver_of_isStandardAt hT h9) id))
    · refine .inl (hBs _ ?_)
      rw [← show A.map z = B.map (K z) from he.eq_of_nhds.symm]
      exact Nat.lt_succ_iff.1 ((Finset.card_lt_card h9).trans_eq t.2.2)
  · by_contra h0
    have : IsEmpty ↥(B.map ⁻¹' D) := isEmpty_coe_sort.2 (not_nonempty_iff_eq_empty.1 h0)
    rw [eulerCharacteristic_of_isEmpty] at h8
    exact zero_ne_one h8

end HandleCalculus.Gompf
