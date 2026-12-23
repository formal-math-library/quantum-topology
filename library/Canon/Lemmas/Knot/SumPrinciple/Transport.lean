/-
The sum principle along a presented sphere.
-/
import Canon.Lemmas.Knot.ConeOpen
import Canon.Lemmas.Knot.SumPrinciple.FlatMaster
import Canon.Lemmas.Knot.SumPrinciple.FlatPresentation
import Canon.Lemmas.Knot.SumPrinciple.PresentedSphere
import Canon.Lemmas.Knot.SumPrinciple.Transversal
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The sum principle along a presented sphere

Let `S` be a presented sphere of `ℝ³` (`Knot.IsPresentedSphere`) and `j` a knot that meets `S`
exactly at the parameters with `cos t = 0`, transversally: it has a framed chart
(`Knot.IsFramedChart`).  A *closing circle* of `j` is a trivial knot `w` that agrees with `j`
near these parameters and meets `S` only there; the closures of `j` along `w` are the knot that
follows `j` where `cos t ≤ 0` and `w` elsewhere, and the knot that follows `w` where `cos t ≤ 0`
and `j` elsewhere.

* `Knot.exists_closures_of_isPresentedSphere`: the two closures are knots.
* `Knot.isConnectedSum_of_isPresentedSphere`: `j` is a connected sum of its two closures.

All of this is read off the flat model: a flat presentation of the sphere
(`Knot.IsPresentedSphere.exists_flat`) carries the knots to knots that cross the plane `x = 0`,
where the statements are those of `Canon.Lemmas.Knot.SumPrinciple.FlatMaster`.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory

namespace Knot

/-- The image of a differentiable curve of `ℝ³` is a null set. -/
theorem volume_range_eq_zero_of_differentiable {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : Differentiable ℝ γ) : volume (Set.range γ) = 0 := by
  set Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x => γ (x 0) with hΦ
  have hΦd : Differentiable ℝ Φ :=
    hγ.comp (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiable
  set e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (1 : Fin 3) (1 : ℝ) with he
  have he0 : e ≠ 0 := by
    intro h0
    have h1 : e 1 = 1 := by simp [he]
    rw [h0] at h1
    simp at h1
  have hdet : ∀ x, (fderiv ℝ Φ x).det = 0 := by
    intro x
    rw [ContinuousLinearMap.det, LinearMap.det_eq_zero_iff_ker_ne_bot]
    intro hker
    have hline : HasDerivAt (fun s : ℝ => x + s • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
    have h1 : HasDerivAt (fun s : ℝ => Φ (x + s • e)) (fderiv ℝ Φ x e) 0 := by
      have hd : HasFDerivAt Φ (fderiv ℝ Φ x) (x + (0 : ℝ) • e) := by
        rw [zero_smul, add_zero]
        exact (hΦd x).hasFDerivAt
      exact hd.comp_hasDerivAt 0 hline
    have heq : (fun s : ℝ => Φ (x + s • e)) = fun _ => Φ x := by
      funext s
      simp [hΦ, he]
    rw [heq] at h1
    have h2 : fderiv ℝ Φ x e = 0 := h1.unique (hasDerivAt_const 0 _)
    have h3 : e ∈ LinearMap.ker ((fderiv ℝ Φ x : EuclideanSpace ℝ (Fin 3) →L[ℝ]
        EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := h2
    rw [hker] at h3
    exact he0 ((Submodule.mem_bot ℝ).1 h3)
  have hrange : Set.range γ = Φ '' Set.univ := by
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨EuclideanSpace.single (0 : Fin 3) t, trivial, by simp [hΦ]⟩
    · rintro ⟨x, -, rfl⟩
      exact ⟨x 0, rfl⟩
  rw [hrange]
  exact addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (fun x _ => (hΦd x).hasFDerivAt.hasFDerivWithinAt) fun x _ => hdet x

/-- The union of the images of finitely many knots of `ℝ³` has dense complement. -/
theorem dense_compl_iUnion_range {n : ℕ}
    (L : Fin n → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    Dense (⋃ i, Set.range (L i 0))ᶜ := by
  rw [← interior_eq_empty_iff_dense_compl]
  exact Measure.interior_eq_empty_of_null (μ := volume) (measure_iUnion_null fun i =>
    volume_range_eq_zero_of_differentiable ((L i).contDiff 0 |>.differentiable (by simp)))

/-- A presented sphere is an infinite set. -/
theorem IsPresentedSphere.infinite {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : IsPresentedSphere S) : S.Infinite := by
  obtain ⟨O, -, ⟨p₀, hp₀⟩, hH⟩ := hS
  obtain ⟨H, -, hHS, -, -⟩ := hH p₀ hp₀
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  set e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ) with he₀
  have hn : ‖e₀‖ = 1 := by simp [he₀]
  have hne : e₀ ≠ -e₀ := by
    intro h
    have h1 : e₀ 0 = (-e₀) 0 := by rw [← h]
    simp [he₀] at h1
    linarith
  rw [← hHS]
  exact ((isPreconnected_sphere hrank 0 1).infinite_of_nontrivial
    ⟨e₀, by simp [hn], -e₀, by simp [hn], hne⟩).image H.injective.injOn

/-- A parameter with `cos t = 0` is `π / 2` or `3π / 2` up to a multiple of the period. -/
theorem apply_eq_or_eq_of_cos_eq_zero (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) {t : ℝ}
    (ht : Real.cos t = 0) : L 0 t = L 0 (Real.pi / 2) ∨ L 0 t = L 0 (3 * Real.pi / 2) := by
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 ht
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
  · left
    have h1 : t = Real.pi / 2 + m * (2 * Real.pi) := by
      rw [hk]
      push_cast
      ring
    rw [h1]
    exact (L.periodic 0).int_mul m _
  · right
    have h1 : t = 3 * Real.pi / 2 + m * (2 * Real.pi) := by
      rw [hk]
      push_cast
      ring
    rw [h1]
    exact (L.periodic 0).int_mul m _

/-- Finitely many knots that meet a presented sphere only at the parameters with `cos t = 0` do
not cover the sphere. -/
theorem IsPresentedSphere.not_subset_iUnion_range {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : IsPresentedSphere S) {n : ℕ} (L : Fin n → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (hL : ∀ i t, L i 0 t ∈ S → Real.cos t = 0) : ¬S ⊆ ⋃ i, Set.range (L i 0) := by
  intro hsub
  have hfin : (⋃ i, ({L i 0 (Real.pi / 2), L i 0 (3 * Real.pi / 2)} :
      Set (EuclideanSpace ℝ (Fin 3)))).Finite := Set.finite_iUnion fun i => Set.toFinite _
  refine hS.infinite (hfin.subset fun x hx => ?_)
  obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 (hsub hx)
  refine Set.mem_iUnion.2 ⟨i, ?_⟩
  rcases apply_eq_or_eq_of_cos_eq_zero (L i) (hL i t hx) with h | h
  · exact Or.inl h
  · exact Or.inr h

/-- **Flat copies of knots at a presented sphere.**  Given finitely many knots that meet a
presented sphere `S` only at the parameters with `cos t = 0`, there are a map `G` and two points
`a`, `b` such that `G` is smooth and injective off `a` and `b`, sends exactly the points of the
plane `x = 0` into `S`, every knot in the union of the given knots is the image under `G` of an
isotopic knot, which meets the plane exactly where the given knot meets `S`, and the image
under `G` of a knot that misses `a` and `b` is a knot isotopic to it. -/
theorem IsPresentedSphere.exists_flat_copies {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : IsPresentedSphere S) {n : ℕ} (fam : Fin n → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (hfam : ∀ i t, fam i 0 t ∈ S → Real.cos t = 0) :
    ∃ (G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (a b : EuclideanSpace ℝ (Fin 3)),
      ContDiffOn ℝ ∞ G {a, b}ᶜ ∧ Set.InjOn G {a, b}ᶜ ∧
      (∀ x ∉ ({a, b} : Set (EuclideanSpace ℝ (Fin 3))), G x ∈ S ↔ x 0 = 0) ∧
      (∀ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, (∀ t, ∃ i s, L 0 t = fam i 0 s) →
        ∃ k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
          (∀ t, k 0 t ∉ ({a, b} : Set (EuclideanSpace ℝ (Fin 3)))) ∧
          (∀ t, G (k 0 t) = L 0 t) ∧ L.IsotopicB k ∧ ∀ t, (k 0 t) 0 = 0 ↔ L 0 t ∈ S) ∧
      ∀ k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
        (∀ t, k 0 t ∉ ({a, b} : Set (EuclideanSpace ℝ (Fin 3)))) →
        ∃ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, (∀ t, L 0 t = G (k 0 t)) ∧
          L.IsotopicB k := by
  obtain ⟨G, a, b, hGs, hGi, hGd, hGS, -, hiso, hlift⟩ :=
    hS.exists_flat (dense_compl_iUnion_range fam) (hS.not_subset_iUnion_range fam hfam)
  have hopen : IsOpen ({a, b}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) :=
    (Set.toFinite _).isClosed.isOpen_compl
  refine ⟨G, a, b, hGs, hGi, hGS, fun L hL => ?_, fun k hk => ?_⟩
  · obtain ⟨k, hka, hkG⟩ := hlift 1 L fun i t => by
      rw [Subsingleton.elim i 0]
      obtain ⟨i', s, hs⟩ := hL t
      exact Set.mem_iUnion.2 ⟨i', s, hs.symm⟩
    refine ⟨k, fun t => hka 0 t, fun t => hkG 0 t, hiso 1 k L hka fun i t => (hkG i t).symm,
      fun t => ?_⟩
    rw [← hkG 0 t]
    exact (hGS _ (hka 0 t)).symm
  · have hk' : ∀ (i : Fin 1) t, k i t ∈ ({a, b}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) := fun i t => by
      rw [Subsingleton.elim i 0]
      exact hk t
    obtain ⟨L, hL⟩ := Link.exists_eq_comp_of_injOn hopen hGs hGi (fun x hx => (hGd x hx).ne') k hk'
    exact ⟨L, fun t => hL 0 t, hiso 1 k L hk' hL⟩

/-- A knot with a framed chart at `S` meets `S` exactly at the parameters with `cos t = 0`. -/
theorem IsFramedChart.mem_iff {S : Set (EuclideanSpace ℝ (Fin 3))}
    {j : ℝ → EuclideanSpace ℝ (Fin 3)}
    {τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hτ : IsFramedChart S j τ) (t : ℝ) :
    j t ∈ S ↔ Real.cos t = 0 := by
  obtain ⟨-, -, -, hτS, ⟨η, hη, hτj⟩, hjS⟩ := hτ
  refine ⟨hjS t, fun h => ?_⟩
  rw [hτj t (by rw [h, abs_zero]; exact hη)]
  exact (hτS _).2 h

/-- **Transversality in a flat copy.**  If the knot `j` has a framed chart at `S`, and `k` is a
knot with `G ∘ k = j` for a map `G` that is smooth off two points and sends exactly the points
of the plane `x = 0` into `S`, then `k` crosses the plane transversally at the parameters with
`cos t = 0`. -/
theorem deriv_apply_zero_ne_zero_of_isFramedChart {S : Set (EuclideanSpace ℝ (Fin 3))}
    {G τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {a b : EuclideanSpace ℝ (Fin 3)} (hGs : ContDiffOn ℝ ∞ G {a, b}ᶜ)
    (hGS : ∀ x ∉ ({a, b} : Set (EuclideanSpace ℝ (Fin 3))), G x ∈ S ↔ x 0 = 0)
    {j k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hτ : IsFramedChart S (j 0) τ)
    (hka : ∀ t, k 0 t ∉ ({a, b} : Set (EuclideanSpace ℝ (Fin 3))))
    (hkG : ∀ t, G (k 0 t) = j 0 t) (t : ℝ) (ht : Real.cos t = 0) :
    deriv (fun s => (k 0 s) 0) t ≠ 0 := by
  obtain ⟨hτc, -, hτd, hτS, ⟨η, hη, hτj⟩, -⟩ := hτ
  have hopen : IsOpen ({a, b}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) :=
    (Set.toFinite _).isClosed.isOpen_compl
  have hnear : ∀ᶠ s in 𝓝 t, |Real.cos s| < η := by
    have hopen' : IsOpen {s : ℝ | |Real.cos s| < η} :=
      isOpen_lt (continuous_abs.comp Real.continuous_cos) continuous_const
    exact hopen'.mem_nhds (show |Real.cos t| < η by rw [ht, abs_zero]; exact hη)
  refine deriv_apply_zero_ne_zero_of_flattening (G := G) (τ := τ) (S := S) (γ := k 0)
    (c := unknotCurve) hτc.contDiffAt (hτd _).ne'
    ((hGs.contDiffAt (hopen.mem_nhds (hka t))).differentiableAt (by simp)) ?_
    (Filter.Eventually.of_forall hτS) ((k.contDiff 0).differentiable (by simp) t)
    (contDiff_unknotCurve.differentiable (by simp) t) ?_ ht ?_
  · filter_upwards [hopen.mem_nhds (hka t)] with y hy
    exact hGS y hy
  · filter_upwards [hnear] with s hs
    rw [hkG s, hτj s hs]
  · have hfun : (fun s => (unknotCurve s) 0) = Real.cos := funext unknotCurve_apply_zero
    rw [hfun, Real.deriv_cos]
    intro h0
    have h1 := Real.sin_sq_add_cos_sq t
    rw [ht, neg_eq_zero.1 h0] at h1
    norm_num at h1

variable {S : Set (EuclideanSpace ℝ (Fin 3))}
  {j j' w w' κ₁ κ₂ κ₁' κ₂' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
  {τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {ε ε' δ : ℝ}

/-- **Closures along a presented sphere exist.**  A knot `j` with a framed chart at a presented
sphere `S` and a knot `w` that agrees with `j` near the two crossings and meets `S` only there
can be cut at the crossings and glued crosswise. -/
theorem exists_closures_of_isPresentedSphere (hS : IsPresentedSphere S)
    (hτ : IsFramedChart S (j 0) τ) (hε : 0 < ε) (hjw : ∀ t, |Real.cos t| < ε → j 0 t = w 0 t)
    (hwS : ∀ t, w 0 t ∈ S → Real.cos t = 0) :
    ∃ κ₁ κ₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ t, κ₁ 0 t = if Real.cos t ≤ 0 then j 0 t else w 0 t) ∧
      ∀ t, κ₂ 0 t = if Real.cos t ≤ 0 then w 0 t else j 0 t := by
  have hjS := hτ.mem_iff
  have hwS' : ∀ t, w 0 t ∈ S ↔ Real.cos t = 0 := fun t => ⟨hwS t, fun h => by
    rw [← hjw t (by rw [h, abs_zero]; exact hε)]
    exact (hjS t).2 h⟩
  obtain ⟨G, a, b, hGs, hGi, hGS, hcopy, hpush⟩ := hS.exists_flat_copies ![j, w] (fun i t => by
    fin_cases i
    · exact (hjS t).1
    · exact hwS t)
  obtain ⟨k, hka, hkG, -, hkS⟩ := hcopy j fun t => ⟨0, t, rfl⟩
  obtain ⟨v, hva, hvG, -, hvS⟩ := hcopy w fun t => ⟨1, t, rfl⟩
  have hkv : ∀ t, |Real.cos t| < ε → k 0 t = v 0 t := fun t ht =>
    hGi (hka t) (hva t) (by rw [hkG, hvG, hjw t ht])
  obtain ⟨c₁, c₂, hc₁, hc₂⟩ := exists_closures_of_transverse k v hε hkv
    (fun t => (hkS t).trans (hjS t)) (fun t => (hvS t).trans (hwS' t))
    (deriv_apply_zero_ne_zero_of_isFramedChart hGs hGS hτ hka hkG _ Real.cos_pi_div_two)
  obtain ⟨κ₁, hκ₁, -⟩ := hpush c₁ fun t => by
    rw [hc₁ t]
    split_ifs
    · exact hka t
    · exact hva t
  obtain ⟨κ₂, hκ₂, -⟩ := hpush c₂ fun t => by
    rw [hc₂ t]
    split_ifs
    · exact hva t
    · exact hka t
  refine ⟨κ₁, κ₂, fun t => ?_, fun t => ?_⟩
  · rw [hκ₁ t, hc₁ t]
    split_ifs
    · exact hkG t
    · exact hvG t
  · rw [hκ₂ t, hc₂ t]
    split_ifs
    · exact hvG t
    · exact hkG t

/-- **The sum principle.**  Let `j` be a knot with a framed chart at a presented sphere `S`, so
that `j` crosses `S` transversally at the two parameters with `cos t = 0` and nowhere else, and
let `w` be a trivial knot that agrees with `j` near the two crossings and meets `S` only there.
Then `j` is a connected sum of its two closures along `w`. -/
theorem isConnectedSum_of_isPresentedSphere (hS : IsPresentedSphere S)
    (hτ : IsFramedChart S (j 0) τ) (hε : 0 < ε) (hjw : ∀ t, |Real.cos t| < ε → j 0 t = w 0 t)
    (hwS : ∀ t, w 0 t ∈ S → Real.cos t = 0) (hwu : w.IsotopicB unknot)
    (hκ₁ : ∀ t, κ₁ 0 t = if Real.cos t ≤ 0 then j 0 t else w 0 t)
    (hκ₂ : ∀ t, κ₂ 0 t = if Real.cos t ≤ 0 then w 0 t else j 0 t) : IsConnectedSum κ₁ κ₂ j := by
  have hjS := hτ.mem_iff
  have hwS' : ∀ t, w 0 t ∈ S ↔ Real.cos t = 0 := fun t => ⟨hwS t, fun h => by
    rw [← hjw t (by rw [h, abs_zero]; exact hε)]
    exact (hjS t).2 h⟩
  obtain ⟨G, a, b, hGs, hGi, hGS, hcopy, -⟩ := hS.exists_flat_copies ![j, w] (fun i t => by
    fin_cases i
    · exact (hjS t).1
    · exact hwS t)
  obtain ⟨k, hka, hkG, hjk, hkS⟩ := hcopy j fun t => ⟨0, t, rfl⟩
  obtain ⟨v, hva, hvG, hwv, hvS⟩ := hcopy w fun t => ⟨1, t, rfl⟩
  obtain ⟨c₁, hc₁a, hc₁G, hκc₁, -⟩ := hcopy κ₁ fun t => by
    rw [hκ₁ t]
    split_ifs
    · exact ⟨0, t, rfl⟩
    · exact ⟨1, t, rfl⟩
  obtain ⟨c₂, hc₂a, hc₂G, hκc₂, -⟩ := hcopy κ₂ fun t => by
    rw [hκ₂ t]
    split_ifs
    · exact ⟨1, t, rfl⟩
    · exact ⟨0, t, rfl⟩
  have hkv : ∀ t, |Real.cos t| < ε → k 0 t = v 0 t := fun t ht =>
    hGi (hka t) (hva t) (by rw [hkG, hvG, hjw t ht])
  have hc₁ : ∀ t, c₁ 0 t = if Real.cos t ≤ 0 then k 0 t else v 0 t := by
    intro t
    split_ifs with h
    · exact hGi (hc₁a t) (hka t) (by rw [hc₁G, hκ₁ t, if_pos h, hkG])
    · exact hGi (hc₁a t) (hva t) (by rw [hc₁G, hκ₁ t, if_neg h, hvG])
  have hc₂ : ∀ t, c₂ 0 t = if Real.cos t ≤ 0 then v 0 t else k 0 t := by
    intro t
    split_ifs with h
    · exact hGi (hc₂a t) (hva t) (by rw [hc₂G, hκ₂ t, if_pos h, hvG])
    · exact hGi (hc₂a t) (hka t) (by rw [hc₂G, hκ₂ t, if_neg h, hkG])
  exact (isConnectedSum_of_transverse (fun t => (hkS t).trans (hjS t))
    (deriv_apply_zero_ne_zero_of_isFramedChart hGs hGS hτ hka hkG) hε hkv
    (fun t => (hvS t).trans (hwS' t)) (hwv.symm.trans hwu) hc₁ hc₂).congr hκc₁.symm hκc₂.symm
    hjk.symm

end Knot
