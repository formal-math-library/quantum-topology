/-
The part of a regular map over the triangles of a triangulation has dimension two.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.Covered
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.Handles
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.JoinFibres
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.Tetrahedra

/-!
# The part over the triangles

The triangles of a smooth triangulation of a closed four-manifold are covered by countably many
smooth images of the plane, and so is the part of a map over them, if the map is standard or regular
at its points.

## Main results

* `HandleCalculus.Gompf.isCoveredBy_skeleton`: the triangles.
* `HandleCalculus.Gompf.isCoveredBy_preimage_skeleton`: the part over the triangles.
-/

open Set Function Filter Topology
open HandleCalculus.Wall (ClosedFour)
open EulerVect (carrier mem_simplex_iff_carrier_subset)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {M N : ClosedFour} {T : TriangulationB N.carrier}

/-- The triangles are covered by smooth images of the plane. -/
theorem isCoveredBy_skeleton (hT : T.IsOfClass (𝓡∂ 4) ∞) :
    IsCoveredBy (EuclideanSpace ℝ (Fin 2)) (𝓡∂ 4) (skeleton T 3) := by
  have h : IsCoveredBy (EuclideanSpace ℝ (Fin 2)) (𝓡∂ 4)
      (⋃ i : Σ k : Fin 3, T.Simplex k, range fun w : EuclideanSpace ℝ (Fin 2) =>
        simplexDisc i.2 (WithLp.toLp 2 fun j => w (Fin.castLE (Nat.le_of_lt_succ i.1.2) j))) := by
    refine .iUnion fun i => .range ((contMDiff_simplexDisc hT).comp
      (ContDiff.contMDiff (contDiff_euclidean.2 fun j => ?_)))
    exact (EuclideanSpace.proj (Fin.castLE _ j) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  refine h.mono fun x hx => ?_
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero
    (EulerVect.carrier_nonempty (T := T) x).card_pos.ne'
  have hk3 : k < 3 := Nat.lt_of_succ_le (hk ▸ hx)
  let s : T.Simplex k := ⟨carrier T x, EulerVect.carrier_mem_faces x, hk⟩
  refine mem_iUnion.2 ⟨⟨⟨k, hk3⟩, s⟩, WithLp.toLp 2 fun j =>
    if h : (j : ℕ) < k then logCoords s x ⟨j, h⟩ else 0, ?_⟩
  refine Eq.trans ?_ (simplexDisc_logCoords (s := s) rfl)
  exact congrArg (simplexDisc s) (PiLp.ext fun j => dif_pos j.2)

/-- **The part over the triangles is covered by smooth images of the plane.** -/
theorem isCoveredBy_preimage_skeleton (hT : T.IsOfClass (𝓡∂ 4) ∞) {f : C(M.carrier, N.carrier)}
    (hs : IsStandardOver f (skeleton T 2))
    (hr : ∀ (s : T.Simplex 2) (y : M.carrier), f y ∈ T.simplex s.1 →
      IsStandardAt f (f y) ∨ IsRegularOver f (T.simplex s.1) y) :
    IsCoveredBy (EuclideanSpace ℝ (Fin 2)) (𝓡∂ 4) (f ⁻¹' skeleton T 3) := by
  refine .of_forall_mem_nhds ((isClosed_skeleton T 3).preimage f.continuous).isCompact
    fun y hy => ?_
  have hst : IsStandardAt f (f y) → ∃ W ∈ 𝓝 y,
      IsCoveredBy (EuclideanSpace ℝ (Fin 2)) (𝓡∂ 4) (W ∩ f ⁻¹' skeleton T 3) := fun h => by
    have : Nonempty M.carrier := ⟨y⟩
    obtain ⟨U, hU, hyU, hfU⟩ := IsStandardOver.exists_isOpen f.continuous (A := {f y})
      fun q hq => mem_singleton_iff.1 hq ▸ h
    obtain ⟨g, -, hgf, hg⟩ := hfU.exists_inverse hU
    refine ⟨f ⁻¹' U, (hU.preimage f.continuous).mem_nhds (hyU rfl),
      ((isCoveredBy_skeleton hT).image hU fun q hq =>
        (hg q hq).1.contMDiffAt.contMDiffWithinAt).mono fun x hx => ?_⟩
    exact ⟨f x, ⟨hx.2, hx.1⟩, hgf x hx.1⟩
  rcases (show (carrier T (f y)).card ≤ 3 from hy).lt_or_eq with hlt | heq
  · exact hst (hs _ (Nat.lt_succ_iff.1 hlt))
  let s : T.Simplex 2 := ⟨carrier T (f y), EulerVect.carrier_mem_faces _, heq⟩
  rcases hr s y (mem_simplex_iff_carrier_subset.2 subset_rfl) with h | ⟨ψ, hψ, hψs, hyψ, hf, hd⟩
  · exact hst h
  -- a regular point inside a triangle
  have hn : ∀ᶠ z in 𝓝 y, ContMDiffAt (𝓡∂ 4) (𝓡 2) ∞ (fun z => (invFun ψ (f z)).2) z := by
    filter_upwards [hf, (hψ.isOpen_range.preimage f.continuous).mem_nhds hyψ] with z hz hzψ
    exact contMDiffAt_snd.comp z (hψ.contMDiffAt_invFun_comp hz hzψ)
  obtain ⟨c, hc, -, -, hcy⟩ := exists_disc_of_surjective_mfderiv (k := 2)
    BoundarylessManifold.isInteriorPoint hn hd (by simp) Filter.univ_mem
  have hzero : ∀ z, f z ∈ range ψ → f z ∈ T.simplex s.1 → (invFun ψ (f z)).2 = 0 := by
    rintro z ⟨p, hp⟩ hz
    rw [← hp, leftInverse_invFun hψ.injective]
    exact (hψs p).1 (hp ▸ hz)
  refine ⟨{z | (invFun ψ (f z)).2 = (invFun ψ (f y)).2 → z ∈ range c} ∩ (f ⁻¹' range ψ ∩
    f ⁻¹' {x | s.1 ⊆ carrier T x}), Filter.inter_mem hcy (Filter.inter_mem
      ((hψ.isOpen_range.preimage f.continuous).mem_nhds hyψ)
      (((EulerVect.isOpen_setOf_subset_carrier _).preimage f.continuous).mem_nhds
        (Finset.Subset.refl _))), (IsCoveredBy.range hc).mono ?_⟩
  rintro z ⟨⟨h1, h2, h3⟩, hz⟩
  have h4 : carrier T (f z) = s.1 := (Finset.eq_of_subset_of_card_le h3 (by
    rw [s.2.2]
    exact hz)).symm
  refine h1 ?_
  rw [hzero z h2 (mem_simplex_iff_carrier_subset.2 h4.subset),
    hzero y hyψ (mem_simplex_iff_carrier_subset.2 subset_rfl)]

end HandleCalculus.Gompf
