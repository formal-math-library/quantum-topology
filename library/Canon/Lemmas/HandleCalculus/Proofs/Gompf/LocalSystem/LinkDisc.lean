/-
The linking form of a cycle of triangles of a four-manifold on the discs across it.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.FundamentalChain
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.LocalSystem.CommonCycle
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.LocalSystem.LinkForm
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.SimplexTube

/-!
# The linking form on discs

Every compact part of an open triangle of a smooth triangulation of a closed four-manifold lies in a
chart in which the triangle is flat.  The linking form of a cycle of triangles has the value `1` on
every disc across the cycle in every chart in which the cycle is flat.

## Main results

* `HandleCalculus.Gompf.exists_flatChart`: the charts.
* `HandleCalculus.Gompf.exists_isLinkForm_disc`: the linking form.
-/

open Finsupp Set Filter Topology
open EulerVect (carrier)
open HandleCalculus.Wall (ClosedFour)
open Canon (SingularSimplex TwistedChains EdgeTwist chainBoundary twistedWithin)
open Canon.EdgeTwist (subdivisions)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {N : ClosedFour} {T : TriangulationB N.carrier}

/-- **Flat charts about the open triangles** of a smooth triangulation. -/
theorem exists_flatChart (hT : T.IsOfClass (𝓡∂ 4) ∞) (s : T.Simplex 2) {K : Set N.carrier}
    (hK : IsClosed K) (hKs : ∀ x ∈ K, carrier T x = s.1) :
    ∃ j : C(EuclideanSpace ℝ (Fin 2) × ℂ, N.carrier), IsOpenEmbedding j ∧ K ⊆ range j ∧
      (∀ p, s.1 ⊆ carrier T (j p)) ∧
      ∀ z : T.Simplex 2 → ZMod 2, z s ≠ 0 → ∀ p, j p ∈ cycleBody z ↔ p.2 = 0 := by
  obtain ⟨φ, hφ, hφs, hφ0, hsφ, -⟩ := exists_isCellTube_simplex hT s (show 2 + 2 = 4 from rfl)
    hK.isOpen_compl fun x hx hxK => hx.ne (hKs x hxK)
  have he : IsOpenEmbedding φ :=
    hφ.isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective hφ.injective
  let e : EuclideanSpace ℝ (Fin 2) × ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    (Homeomorph.refl _).prodCongr Complex.orthonormalBasisOneI.repr.toHomeomorph
  refine ⟨⟨φ ∘ e, he.continuous.comp e.continuous⟩, he.comp e.isOpenEmbedding, fun x hx => ?_,
    fun p => hφs _, fun z hz p => ?_⟩
  · rcases hsφ (EulerVect.mem_simplex_iff_carrier_subset.2 (hKs x hx).le) with h | ⟨p, -, rfl⟩
    · exact absurd hx h
    · exact ⟨e.symm p, congrArg φ (e.apply_symm_apply p)⟩
  · have h1 : (e p).2 = 0 ↔ p.2 = 0 := Complex.orthonormalBasisOneI.repr.map_eq_zero_iff
    rw [← h1, ← hφ0]
    refine ⟨fun h => ?_, fun h => ⟨s, hz, EulerVect.mem_simplex_iff_carrier_subset.1 h⟩⟩
    exact EulerVect.mem_simplex_iff_carrier_subset.2 (carrier_eq_of_subset h (hφs _)).1.le

/-- Capping with the fundamental chain is a duality at every compact set. -/
theorem isAcyclicOn_capTheory_of_isCompact {K : Set N.carrier} (hK : IsCompact K)
    (hμ : (EdgeTwist.trivial N.carrier (ZMod 2)).boundary 3 (fundamentalChain N (ZMod 2)) ∈
      twistedWithin (ZMod 2) ∅ 3) :
    ((EdgeTwist.trivial (univ : Set N.carrier) (ZMod 2)).capTheory (fundamentalChain N (ZMod 2))
      isOpen_univ hμ).IsAcyclicOn K := by
  have hX := isTopologicalManifoldWithBoundary_carrier N
  have h0 := Canon.manifoldBoundary_eq_empty_iff.2 (manifoldInterior_carrier N)
  refine EdgeTwist.capTheory_isAcyclicOn _ isOpen_univ hμ hX.exists_local_coordinates
    (fun x hx => EdgeTwist.isAcyclicOn_singleton_of_isLocalGenerator _ isOpen_univ hμ
      hX.hasConvexNhds hx (hX.not_isOpen_singleton x) (fun k hk => ?_)
        (isLocalGenerator_fundamentalChain N (ZMod 2) x)) hK
  rw [← h0]
  exact hX.isRelAcyclicAbove_singleton x hk

/-- **The linking form of a cycle of triangles.**  Near a cycle of triangles of a smooth
triangulation there is a form on the chains of degree two which vanishes on boundaries and off the
cycle and has the value `1` on all discs across the cycle. -/
theorem exists_isLinkForm_disc (hT : T.IsOfClass (𝓡∂ 4) ∞) {z : T.Simplex 2 →₀ ZMod 2}
    (hz : (constantSystem N.carrier).simplexBdry T 1 z = 0) :
    ∃ u, IsLinkForm (cycleBody z) u ∧
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {j : C(E × ℂ, N.carrier)},
        IsOpenEmbedding j → (∀ p, j p ∈ cycleBody z ↔ p.2 = 0) → ∀ {p : E × ℂ}, p.2 ≠ 0 →
          u (single (disc j p) 1) = 1 := by
  have hμ : (EdgeTwist.trivial N.carrier (ZMod 2)).boundary 3 (fundamentalChain N (ZMod 2)) ∈
      twistedWithin (ZMod 2) ∅ 3 := by
    rw [boundary_fundamentalChain]
    exact zero_mem _
  -- the part of a triangle where its dual cochain is not locally zero is compact
  let G : T.Simplex 2 → Set N.carrier := fun s => {x | ∃ U ∈ 𝓝 x,
    ∀ σ : SingularSimplex N.carrier 2, range σ ⊆ U → dualCochain s σ = 0}
  have hG : ∀ s, IsOpen (G s) := fun s => isOpen_iff_mem_nhds.2 fun x ⟨U, hU, hU'⟩ =>
    mem_of_superset (interior_mem_nhds.2 hU) fun y hy => ⟨U, mem_interior_iff_mem_nhds.1 hy, hU'⟩
  have hsG : ∀ s, ∀ x ∈ cycleBody z ∩ (G s)ᶜ, carrier T x = s.1 := by
    rintro s x ⟨hx, hxG⟩
    obtain ⟨U, hU, hU'⟩ := exists_mem_nhds_nearSets (T := T) x
    refine (carrier_eq_of_subset hx (by_contra fun hs => hxG ⟨U, hU, fun σ hσ => ?_⟩)).1
    exact dualCochain_eq_zero hU' (mem_of_mem_nhds hU) hs hσ
  choose i hi hiG his hiz using fun s => exists_flatChart hT s
    ((isClosed_cycleBody z).inter (hG s).isClosed_compl) (hsG s)
  have hcoc : ∀ s : T.Simplex 2, ∀ x ∈ cycleBody z, ∃ U ∈ 𝓝 x, ∀ σ : SingularSimplex N.carrier 3,
      range σ ⊆ U → (EdgeTwist.trivial N.carrier (ZMod 2)).coboundary 2 (dualCochain s) σ = 0 :=
    fun s x hx => by
      obtain ⟨U, hU, hU'⟩ := exists_mem_nhds_nearSets (T := T) x
      exact ⟨U, hU, fun σ hσ => coboundary_dualCochain hU' (mem_of_mem_nhds hU)
        (card_carrier_le hx) s hσ⟩
  obtain ⟨r, ⟨u, hu, hus⟩, hdec, hbd⟩ := ((eventually_exists_isLinkForm hμ hz
    (isAcyclicOn_capTheory_of_isCompact (isClosed_cycleBody z).isCompact hμ)).and
      ((eventually_all.2 fun s => eventually_cap_mem (show 1 + 1 + 2 = 3 + 1 from rfl)
        (isClosed_cycleBody z) (hi s).isOpen_range (φ := dualCochain s)
        (fun x hx hxi => by_contra fun h => hxi (hiG s ⟨hx, h⟩)) _).and
          (eventually_all.2 fun s => eventually_boundary_cap_mem (k := 2) (m := 1)
            (isClosed_cycleBody z) (hcoc s) hμ))).exists
  have hdisc : ∀ s, z s ≠ 0 → ∀ p : EuclideanSpace ℝ (Fin 2) × ℂ, p.2 ≠ 0 →
      u (single (disc (i s) p) 1) = 1 := fun s hs p hp => by
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 (hdec s)
    refine hu.disc_eq_one (hiz s z hs) (hi s).isEmbedding hx ?_ ?_ hp
    · rw [← add_sub_cancel_right x y, hxy, map_sub]
      exact sub_mem (hbd s) (EdgeTwist.boundary_mem_within _ hy)
    · rwa [← add_sub_cancel_right x y, hxy, map_sub, hu.eq_zero_of_mem y hy, sub_zero, hus]
  refine ⟨u, hu, fun {E} _ _ {j} hj hjP {p} hp => ?_⟩
  obtain ⟨s, hs, hxs⟩ := (hjP 0).2 rfl
  obtain ⟨_, ⟨q, rfl⟩, hq⟩ := exists_mem_carrier_eq s.2.1
    (EulerVect.mem_simplex_iff_carrier_subset.2 hxs) hj.isOpen_range ⟨0, rfl⟩
  have hqP : j q ∈ cycleBody z := ⟨s, hs, hq.le⟩
  have h0P : i s 0 ∈ cycleBody z := (hiz s z hs 0).2 rfl
  obtain ⟨i', hi', hi'K, -, hi'z⟩ := exists_flatChart hT s (K := {j q, i s 0})
    (toFinite _).isClosed (by
      rintro x (rfl | rfl)
      exacts [hq, (carrier_eq_of_subset h0P (his s 0)).1])
  obtain ⟨a, ha⟩ := hi'K (mem_insert _ _)
  obtain ⟨b, hb⟩ := hi'K (mem_insert_of_mem _ rfl)
  have h1 : ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℂ).2 ≠ 0 := one_ne_zero
  exact hu.disc_eq_one_of_common hjP (hi'z z hs) hj hi'.isEmbedding ha.symm ((hjP q).1 hqP) h1
    (hu.disc_eq_one_of_common (hi'z z hs) (hiz s z hs) hi' (hi s).isEmbedding hb
      ((hi'z z hs b).1 (hb ▸ h0P)) h1 (hdisc s hs _ h1) h1) hp

end HandleCalculus.Gompf
