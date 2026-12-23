/-
The deformed domains of the gluing setting as unions of quasidiscs, and their distances.
-/
import Canon.Lemmas.Kleinian.Gluing.Translates
import Canon.Lemmas.Kleinian.Teichmueller.DomainTiling
import Canon.Lemmas.Kleinian.Teichmueller.Product
import Canon.Lemmas.Kleinian.Teichmueller.QuasidiscExistence

/-!
# The deformed domains of the gluing setting

In the setting of the gluing map each deformed domain is the disjoint union of the images of the
translates of the discs, and these are quasidiscs if the discs are.  So in the product of the
spaces a small coefficient whose functionals on the differentials have norm at most `b` moves a
point by at most `b + η ‖μ‖`.

## Main results

* `Kleinian.Gluing.Setup.exists_quasidiscs`: the quasidiscs of a deformed domain.
* `Kleinian.Gluing.Setup.eventually_dist_param_pi_le`: the bound on the distance.
-/

noncomputable section

open Complex Filter Function Hyperbolic MeasureTheory Metric Set Topology
open scoped MatrixGroups OnePoint
open MeasurableRiemann Kleinian.Deformation Kleinian.Teichmueller Kleinian.Skinning
  Kleinian.PoincareSeries Kleinian.QuadraticDifferential

namespace Kleinian.Gluing.Setup

variable {I J : Type*} {S : Setup I J}

/-- A translate of a disc, in the plane, is the Möbius image of the disc. -/
theorem preimage_translate (hS : S.IsValid) {j : J}
    {g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ} (hg : g ∈ (S.frame (S.piece j)).group) :
    (∀ w ∈ S.disc j, (S.chart j * g).out⁻¹ 1 0 * w + (S.chart j * g).out⁻¹ 1 1 ≠ 0) ∧
      ((↑) : ℂ → OnePoint ℂ) ⁻¹' S.translate j g =
        moebiusMap (S.chart j * g).out⁻¹ '' S.disc j := by
  set m := (S.chart j * g).out
  have hden : ∀ w ∈ S.disc j, m⁻¹ 1 0 * w + m⁻¹ 1 1 ≠ 0 := fun w hw => by
    refine denom_ne_zero_of_ne_infty fun e => ?_
    refine notMem_boundary_of_mem_translate hS hg (u := ∞) ?_ (S.frame _).infty_mem
    rw [← e]
    refine ⟨w, hw, ?_⟩
    show _ = sphereMoebius _ _
    rw [sphereMoebius_eq_out, ← moebiusAtInfinity_mul, mul_inv_cancel, moebiusAtInfinity_one]
  refine ⟨hden, subset_antisymm (fun z hz => ?_) ?_⟩
  · obtain ⟨hd, hz'⟩ := S.coe_mem_translate.1 hz
    exact ⟨_, hz', (moebiusMap_inv_apply hd).2⟩
  · rintro _ ⟨w, hw, rfl⟩
    have h := moebiusMap_inv_apply (hden w hw)
    rw [inv_inv] at h
    refine S.coe_mem_translate.2 ⟨h.1, ?_⟩
    show moebiusMap m _ ∈ _
    rw [h.2]
    exact hw

variable [Countable J]

/-- **The quasidiscs of a deformed domain.** -/
theorem exists_quasidiscs (hS : S.IsValid) (hQ : ∀ j, Nonempty (QuasidiscChart (S.disc j))) (i : I)
    (x : Deformation (S.frame i)) :
    ∃ P : Set (Set ℂ), P.Countable ∧ (∀ U ∈ P, Nonempty (QuasidiscChart U)) ∧
      P.Pairwise Disjoint ∧ ⋃₀ P = x.domain := by
  have := hS.countable i
  set V : J × (S.frame i).group → Set ℂ := fun p => ((↑) : ℂ → OnePoint ℂ) ⁻¹' S.translate p.1 p.2
  refine ⟨(fun p => x.map '' V p) '' {p | S.piece p.1 = i},
    ((to_countable _).image _), ?_, ?_, ?_⟩
  · rintro _ ⟨⟨j, g⟩, hj, rfl⟩
    obtain ⟨c⟩ := hQ j
    obtain rfl : S.piece j = i := hj
    obtain ⟨hden, he⟩ := preimage_translate hS g.2
    obtain ⟨c'⟩ := c.nonempty_moebiusMap_image hden
    obtain ⟨d, hd, hx⟩ := x.exists_bound
    simp only [V, he]
    exact c'.nonempty_image (tanh_nonneg hd) (Real.tanh_lt_one d) hx
  · rintro _ ⟨⟨j, g⟩, hj, rfl⟩ _ ⟨⟨k, h⟩, hk, rfl⟩ hne
    rw [Set.disjoint_image_iff x.map.injective, Set.disjoint_left]
    intro z hz hz'
    refine hne ?_
    obtain rfl : S.piece j = i := hj
    simp only [V, translate_eq_of_nonempty_inter hS (Eq.symm hk) g.2 h.2
      ⟨(z : OnePoint ℂ), hz, hz'⟩]
  · ext z
    obtain ⟨w, rfl⟩ := x.map.surjective z
    have hz : x.map w ∈ x.domain ↔ (w : OnePoint ℂ) ∉ (S.frame i).boundary := by
      show (x.map w : OnePoint ℂ) ∉ _ ↔ _
      rw [← onePointCongr_coe, x.map.onePointCongr.injective.mem_set_image]
    rw [hz]
    constructor
    · rintro ⟨_, ⟨⟨j, g⟩, hj, rfl⟩, hw⟩
      obtain rfl : S.piece j = i := hj
      exact notMem_boundary_of_mem_translate hS g.2 (x.map.injective.mem_set_image.1 hw)
    · intro hw
      obtain ⟨j, hj, g, hg, hmem⟩ := hS.cover i _ hw
      exact ⟨_, ⟨(j, ⟨g, hg⟩), hj, rfl⟩, mem_image_of_mem _ hmem⟩

omit [Countable J] in
/-- The invariant sets are closed. -/
theorem isClosed_boundary (hS : S.IsValid) (i : I) : IsClosed (S.frame i).boundary := by
  rw [← isOpen_compl_iff]
  have : (S.frame i).boundaryᶜ =
      ⋃ p ∈ {p : J × (S.frame i).group | S.piece p.1 = i}, S.translate p.1 p.2 := by
    ext u
    simp only [mem_compl_iff, mem_iUnion₂, mem_ofPred_eq, exists_prop]
    constructor
    · intro hu
      obtain ⟨j, hj, g, hg, hmem⟩ := hS.cover i u hu
      exact ⟨(j, ⟨g, hg⟩), hj, hmem⟩
    · rintro ⟨⟨j, g⟩, hj, hmem⟩
      obtain rfl : S.piece j = i := hj
      exact notMem_boundary_of_mem_translate hS g.2 hmem
  rw [this]
  exact isOpen_biUnion fun p _ => S.isOpen_translate hS _ _

/-- **The infinitesimal distance in the product.** -/
theorem eventually_dist_param_pi_le [Fintype I] (hS : S.IsValid)
    (hQ : ∀ j, Nonempty (QuasidiscChart (S.disc j))) (x : ∀ i, Space (S.frame i))
    {F : I → Set ℂ} (hF : ∀ i, IsTiling (fun b : (x i).rep.deformedGroup => planeMap b)
      (x i).rep.domain (F i)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ μ in 𝓝 (0 : ∀ i, coefficientSpace (x i).rep), ∀ b : ℝ, 0 ≤ b →
      (∀ i, ∀ φ ∈ invariantDifferentials (fun b : (x i).rep.deformedGroup => planeMap b)
        (x i).rep.domain (F i),
        ‖∫ z in F i, ((μ : ∀ i, coefficientSpace (x i).rep) i : Lp ℂ ⊤ (volume : Measure ℂ)) z
          * φ z‖ ≤ b * mass φ (F i)) →
      dist (fun i => param (x i).rep (μ i)) x ≤ b + η * ‖μ‖ := by
  have key : ∀ i, ∀ᶠ v in 𝓝 (0 : coefficientSpace (x i).rep), ∀ b : ℝ, 0 ≤ b →
      (∀ φ ∈ invariantDifferentials (fun b : (x i).rep.deformedGroup => planeMap b)
        (x i).rep.domain (F i),
        ‖∫ z in F i, ((v : coefficientSpace (x i).rep) : Lp ℂ ⊤ (volume : Measure ℂ)) z * φ z‖ ≤
          b * mass φ (F i)) →
      dist (param (x i).rep v) (x i) ≤ b + η * ‖v‖ := fun i => by
    have := hS.countable i
    obtain ⟨P, hPc, hPQ, hPd, hPU⟩ := exists_quasidiscs hS hQ i (x i).rep
    have := hPc.to_subtype
    simpa only [Space.mk_rep] using eventually_dist_param_le_planeMap (x := (x i).rep)
      (U := fun U : P => (U : Set ℂ)) (fun U => (hPQ U U.2).some)
      (fun U V h => hPd U.2 V.2 (Subtype.coe_ne_coe.2 h))
      (by rw [← hPU, sUnion_eq_iUnion]) (hS.null i) (hF i) hη
  filter_upwards [eventually_all.2 fun i =>
    ((continuous_apply i).tendsto (0 : ∀ i, coefficientSpace (x i).rep)).eventually (key i)]
    with μ hμ b hb hpair
  refine (dist_pi_le_iff (by positivity)).2 fun i => (hμ i b hb (hpair i)).trans ?_
  gcongr
  exact norm_le_pi_norm μ i

end Kleinian.Gluing.Setup
