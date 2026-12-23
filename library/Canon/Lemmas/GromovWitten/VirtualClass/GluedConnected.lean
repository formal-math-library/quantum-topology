/-
Locally constant functions on a glued curve.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.CapSide
import Canon.Lemmas.GromovWitten.VirtualClass.GluedMap

/-!
# The components of a glued curve

A locally constant function on a curve that is glued from two polar maps is given by locally
constant functions on their curves which agree at the poles.

## Main results

* `GromovWitten.IsGlued.exists_sides`, `GromovWitten.IsGlued.exists_of_sides`
-/

open Function Set OnePoint Manifold Filter Topology StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

/-- The annulus of the roots is connected. -/
theorem isPreconnected_rootRing (m : ℕ) (R : ℝ) : IsPreconnected (rootRing m R) := by
  have h : Complex.exp '' (Complex.exp ⁻¹' rootRing m R) = rootRing m R :=
    image_preimage_eq_of_subset fun u hu => ⟨Complex.log u, Complex.exp_log hu.2.2⟩
  rw [← h]
  refine IsPreconnected.image (Convex.isPreconnected ?_) _ Complex.continuous_exp.continuousOn
  have h' : Complex.exp ⁻¹' rootRing m R =
      Complex.reLm ⁻¹' {x | Real.exp x ^ m < R ∧ Real.exp (-x) ^ m < R} := by
    ext w
    simp [rootRing, rootDisc, Complex.norm_exp, Real.exp_neg]
  rw [h']
  refine (ordConnected_iff.2 ?_).convex.linear_preimage _
  rintro x hx y hy - z hz
  refine ⟨lt_of_le_of_lt ?_ hy.1, lt_of_le_of_lt ?_ hx.2⟩
  · gcongr
    exact hz.2
  · gcongr
    exact hz.1

/-- The disc of the roots is convex. -/
theorem convex_rootDisc (m : ℕ) (R : ℝ) : Convex ℝ (rootDisc m R) := by
  simpa [rootDisc] using
    ((convexOn_norm (E := ℂ) convex_univ).pow (fun _ _ => norm_nonneg _) m).convex_lt R

variable {n : ℕ} {μ : Fin n → ℕ} {C : NodalCurve 0} {f : C.carrier → OnePoint ℂ} {P Q : PolarMap μ}
  {R : ℝ} {D : Fin n → ℂ → P.curve.carrier} {E : Fin n → ℂ → Q.curve.carrier}
  {j : P.curve.carrier → C.carrier} {k : Q.curve.carrier → C.carrier}

/-- The image of an open set under a local diffeomorphism is open. -/
theorem isOpen_image_of_isLocalDiffeomorphAt {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] {φ : X → Y} {S : Set X} (hS : IsOpen S)
    (h : ∀ x ∈ S, IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω φ x) : IsOpen (φ '' S) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  have h' : IsLocalDiffeomorphOn 𝓘(ℂ) 𝓘(ℂ) ω φ S := fun x => h x x.2
  rw [← h'.isLocalHomeomorphOn.map_nhds_eq hx]
  exact image_mem_map (hS.mem_nhds hx)

/-- A locally constant function over a disc extends to the whole polar map. -/
theorem PolarMap.IsRoots.exists_extend (hD : P.IsRoots R D) (hR : 1 < R)
    {G : P.curve.carrier → Bool} (hG : ContinuousOn G {x | P.toFun x ∈ sphereDisc R}) :
    ∃ A : P.curve.carrier → Bool, Continuous A ∧ (∀ x, P.toFun x ∈ sphereDisc R → A x = G x) ∧
      ∀ i, ∀ u ∈ rootDisc (μ i) R, A (D i u) = G (D i 1) := by
  classical
  have hmem {i u} (hu : u ∈ rootDisc (μ i) R) (h : P.toFun (D i u) ∈ sphereDisc R) :
      u ∈ rootRing (μ i) R := by
    rw [hD.toFun_apply i u hu, sphereInv_coe_pow_mem (hD.pos hR i).ne'] at h
    exact ⟨hu, h.2, h.1⟩
  have hmem' {i u} (hu : u ∈ rootRing (μ i) R) : P.toFun (D i u) ∈ sphereDisc R := by
    rw [hD.toFun_apply i u hu.1, sphereInv_coe_pow_mem (hD.pos hR i).ne']
    exact ⟨hu.2.2, hu.2.1⟩
  have h1 (i) : (1 : ℂ) ∈ rootRing (μ i) R := by simp [rootRing, rootDisc, hR]
  have hGc {i u} (hu : u ∈ rootRing (μ i) R) : G (D i u) = G (D i 1) :=
    (isPreconnected_rootRing (μ i) R).constant (f := fun u => G (D i u)) (hG.comp (fun u hu =>
      (hD.isLocalDiffeomorphAt i u hu.1).contMDiffAt.continuousAt.continuousWithinAt)
        fun u hu => hmem' hu) hu (h1 i)
  let A : P.curve.carrier → Bool := fun x =>
    if h : ∃ i, x ∈ D i '' rootDisc (μ i) R then G (D h.choose 1) else G x
  have hAD {i u} (hu : u ∈ rootDisc (μ i) R) : A (D i u) = G (D i 1) := by
    have h : ∃ k, D i u ∈ D k '' rootDisc (μ k) R := ⟨i, u, hu, rfl⟩
    have hi : h.choose = i := by
      by_contra hne
      exact disjoint_left.1 (hD.disjoint hne) h.choose_spec ⟨u, hu, rfl⟩
    simp only [A, dif_pos h, hi]
  have hAG {x} (hx : P.toFun x ∈ sphereDisc R) : A x = G x := by
    by_cases h : ∃ i, x ∈ D i '' rootDisc (μ i) R
    · obtain ⟨i, u, hu, rfl⟩ := h
      rw [hAD hu, hGc (hmem hu hx)]
    · exact dif_neg h
  refine ⟨A, continuous_iff_continuousAt.2 fun x => ?_, fun x => hAG, fun i u => hAD⟩
  rcases mem_sphereDisc_or hR (P.toFun x) with hx | hx
  · have hn := (P.isOpen_preimage R).mem_nhds hx
    exact (hG.continuousAt hn).congr_of_eventuallyEq (eventually_of_mem hn fun y hy => hAG hy)
  · obtain ⟨i, hi⟩ := hD.exists_apply_eq x hx
    have hn := (isOpen_image_of_isLocalDiffeomorphAt (isOpen_rootDisc (μ i) R)
      (hD.isLocalDiffeomorphAt i)).mem_nhds hi
    refine (continuousAt_const (y := G (D i 1))).congr_of_eventuallyEq (eventually_of_mem hn ?_)
    rintro _ ⟨u, hu, rfl⟩
    exact hAD hu

/-- The branches of a polar map lie over the disc. -/
theorem PolarMap.IsRoots.mem_sphereDisc_of_mem (hD : P.IsRoots R D) (hR : 1 < R)
    {z : Sym2 P.curve.carrier} (hz : z ∈ P.curve.nodePairs) {x : P.curve.carrier} (hx : x ∈ z) :
    P.toFun x ∈ sphereDisc R := by
  obtain ⟨l, rfl⟩ := hz
  obtain ⟨b, rfl⟩ : ∃ b, P.curve.branch (l, b) = x := by
    rcases Sym2.mem_iff.1 hx with rfl | rfl
    exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
  exact (mem_sphereDisc_or hR _).resolve_right (hD.toFun_branch _)

/-- **A locally constant function on a glued curve** gives such functions on the two sides, and they
agree at the poles. -/
theorem IsGlued.exists_sides (h : IsGlued f P Q R D E j k) (hR : 1 < R) (hD : P.IsRoots R D)
    (hE : Q.IsRoots R E) {F : C.carrier → Bool} (hF : Continuous F)
    (hFn : ∀ z ∈ C.nodePairs, ∀ x ∈ z, ∀ y ∈ z, F x = F y) :
    ∃ (A : P.curve.carrier → Bool) (B : Q.curve.carrier → Bool), Continuous A ∧ Continuous B ∧
      (∀ z ∈ P.curve.nodePairs, ∀ x ∈ z, ∀ y ∈ z, A x = A y) ∧
      (∀ z ∈ Q.curve.nodePairs, ∀ x ∈ z, ∀ y ∈ z, B x = B y) ∧
      (∀ x, P.toFun x ∈ sphereDisc R → A x = F (j x)) ∧
      (∀ x, Q.toFun x ∈ sphereDisc R → B x = F (k x)) ∧
      ∀ i, A (P.curve.mark i) = B (Q.curve.mark i) := by
  obtain ⟨A, hA, hAj, hAD⟩ := hD.exists_extend hR (G := F ∘ j) (hF.comp_continuousOn fun x hx =>
    (h.isLocalDiffeomorphAt_left x hx).contMDiffAt.continuousAt.continuousWithinAt)
  obtain ⟨B, hB, hBk, hBE⟩ := hE.exists_extend hR (G := F ∘ k) (hF.comp_continuousOn fun x hx =>
    (h.isLocalDiffeomorphAt_right x hx).contMDiffAt.continuousAt.continuousWithinAt)
  have h0 (i) : (0 : ℂ) ∈ rootDisc (μ i) R := zero_mem_rootDisc hR
  have h1 (i) : (1 : ℂ) ∈ rootDisc (μ i) R := by simp [rootDisc, hR]
  refine ⟨A, B, hA, hB, fun z hz x hx y hy => ?_, fun z hz x hx y hy => ?_, hAj, hBk, fun i => ?_⟩
  · rw [hAj x (hD.mem_sphereDisc_of_mem hR hz hx), hAj y (hD.mem_sphereDisc_of_mem hR hz hy)]
    exact hFn (Sym2.map j z) (h.nodePairs_eq ▸ .inl ⟨z, hz, rfl⟩) _ (Sym2.mem_map.2 ⟨x, hx, rfl⟩) _
      (Sym2.mem_map.2 ⟨y, hy, rfl⟩)
  · rw [hBk x (hE.mem_sphereDisc_of_mem hR hz hx), hBk y (hE.mem_sphereDisc_of_mem hR hz hy)]
    exact hFn (Sym2.map k z) (h.nodePairs_eq ▸ .inr ⟨z, hz, rfl⟩) _ (Sym2.mem_map.2 ⟨x, hx, rfl⟩) _
      (Sym2.mem_map.2 ⟨y, hy, rfl⟩)
  · have := h.apply_root i 1 (h1 i) (by simpa using h1 i) one_ne_zero
    rw [inv_one] at this
    rw [← hD.apply_zero, ← hE.apply_zero, hAD i 0 (h0 i), hBE i 0 (h0 i), comp_apply, comp_apply,
      this]

/-- A locally constant function is constant on the discs of the roots. -/
theorem PolarMap.IsRoots.apply_eq_mark (hD : P.IsRoots R D) (hR : 1 < R)
    {A : P.curve.carrier → Bool} (hA : Continuous A) {i : Fin n} {u : ℂ}
    (hu : u ∈ rootDisc (μ i) R) : A (D i u) = A (P.curve.mark i) := by
  rw [← hD.apply_zero]
  exact (convex_rootDisc (μ i) R).isPreconnected.constant (f := fun u => A (D i u))
    (hA.comp_continuousOn fun u hu =>
      (hD.isLocalDiffeomorphAt i u hu).contMDiffAt.continuousAt.continuousWithinAt) hu
        (zero_mem_rootDisc hR)

/-- **Where the two sides meet**, a point lies on the discs of the roots at one pole. -/
theorem IsGlued.exists_root (h : IsGlued f P Q R D E j k) (hR : 1 < R) (hD : P.IsRoots R D)
    (hE : Q.IsRoots R E) {x : P.curve.carrier} {y : Q.curve.carrier}
    (hx : P.toFun x ∈ sphereDisc R) (hy : Q.toFun y ∈ sphereDisc R) (hxy : j x = k y) :
    ∃ i, ∃ u ∈ rootRing (μ i) R, D i u = x ∧ E i u⁻¹ = y := by
  have hy' : sphereInv (Q.toFun y) ∈ sphereDisc R := by
    rwa [← h.apply_right y hy, ← hxy, h.apply_left x hx]
  obtain ⟨i, w, hw, rfl⟩ := hE.exists_apply_eq y hy'
  have h0 := (hD.pos hR i).ne'
  rw [hE.toFun_apply i w hw, sphereInv_coe_pow_mem h0] at hy
  refine ⟨i, w⁻¹, ⟨hy.2, by rwa [inv_inv], inv_ne_zero hy.1⟩, ?_, by rw [inv_inv]⟩
  refine h.bijOn_left.injOn ?_ hx ?_
  · rw [mem_ofPred, hD.toFun_apply i _ hy.2, sphereInv_coe_pow_mem h0, inv_inv]
    exact ⟨inv_ne_zero hy.1, hw⟩
  · rw [h.apply_root i w⁻¹ hy.2 (by rwa [inv_inv]) (inv_ne_zero hy.1), inv_inv, hxy]

/-- **Locally constant functions on the two sides** that agree at the poles form such a function on
the glued curve. -/
theorem IsGlued.exists_of_sides (h : IsGlued f P Q R D E j k) (hR : 1 < R) (hD : P.IsRoots R D)
    (hE : Q.IsRoots R E) {A : P.curve.carrier → Bool} {B : Q.curve.carrier → Bool}
    (hA : Continuous A) (hB : Continuous B)
    (hAn : ∀ z ∈ P.curve.nodePairs, ∀ x ∈ z, ∀ y ∈ z, A x = A y)
    (hBn : ∀ z ∈ Q.curve.nodePairs, ∀ x ∈ z, ∀ y ∈ z, B x = B y)
    (hAB : ∀ i, A (P.curve.mark i) = B (Q.curve.mark i)) :
    ∃ F : C.carrier → Bool, Continuous F ∧ (∀ z ∈ C.nodePairs, ∀ x ∈ z, ∀ y ∈ z, F x = F y) ∧
      (∀ x, P.toFun x ∈ sphereDisc R → F (j x) = A x) ∧
      ∀ x, Q.toFun x ∈ sphereDisc R → F (k x) = B x := by
  classical
  have hAB' {x y} (hx : P.toFun x ∈ sphereDisc R) (hy : Q.toFun y ∈ sphereDisc R)
      (hxy : j x = k y) : A x = B y := by
    obtain ⟨i, u, hu, rfl, rfl⟩ := h.exists_root hR hD hE hx hy hxy
    rw [hD.apply_eq_mark hR hA hu.1, hE.apply_eq_mark hR hB hu.2.1, hAB]
  have hex (y) (hy : f y ∉ sphereDisc R) : ∃ x, Q.toFun x ∈ sphereDisc R ∧ k x = y :=
    h.bijOn_right.surjOn ((mem_sphereDisc_or hR (f y)).resolve_left hy)
  let F : C.carrier → Bool := fun y => if hy : f y ∈ sphereDisc R
    then A (h.bijOn_left.surjOn hy).choose else B (hex y hy).choose
  have hFj {x} (hx : P.toFun x ∈ sphereDisc R) : F (j x) = A x := by
    have hy : f (j x) ∈ sphereDisc R := by rwa [h.apply_left x hx]
    have hc := (h.bijOn_left.surjOn hy).choose_spec
    simp only [F, dif_pos hy, h.bijOn_left.injOn hc.1 hx hc.2]
  have hFk {x} (hx : Q.toFun x ∈ sphereDisc R) : F (k x) = B x := by
    by_cases hy : f (k x) ∈ sphereDisc R
    · have hc := (h.bijOn_left.surjOn hy).choose_spec
      simp only [F, dif_pos hy]
      exact hAB' hc.1 hx hc.2
    · have hc := (hex _ hy).choose_spec
      simp only [F, dif_neg hy, h.bijOn_right.injOn hc.1 hx hc.2]
  have hjn : IsLocalDiffeomorphOn 𝓘(ℂ) 𝓘(ℂ) ω j {x | P.toFun x ∈ sphereDisc R} := fun x =>
    h.isLocalDiffeomorphAt_left x x.2
  have hkn : IsLocalDiffeomorphOn 𝓘(ℂ) 𝓘(ℂ) ω k {x | Q.toFun x ∈ sphereDisc R} := fun x =>
    h.isLocalDiffeomorphAt_right x x.2
  refine ⟨F, continuous_iff_continuousAt.2 fun y => ?_, fun z hz => ?_, fun x => hFj,
    fun x => hFk⟩
  · by_cases hy : f y ∈ sphereDisc R
    · obtain ⟨x, hx, rfl⟩ := h.bijOn_left.surjOn hy
      rw [ContinuousAt, ← hjn.isLocalHomeomorphOn.map_nhds_eq hx, tendsto_map'_iff, hFj hx]
      exact hA.continuousAt.congr' (eventually_of_mem ((P.isOpen_preimage R).mem_nhds hx)
        fun x hx => (hFj hx).symm)
    · obtain ⟨x, hx, rfl⟩ := hex y hy
      rw [ContinuousAt, ← hkn.isLocalHomeomorphOn.map_nhds_eq hx, tendsto_map'_iff, hFk hx]
      exact hB.continuousAt.congr' (eventually_of_mem ((Q.isOpen_preimage R).mem_nhds hx)
        fun x hx => (hFk hx).symm)
  · rw [h.nodePairs_eq] at hz
    rcases hz with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ <;> intro x hx y hy <;>
      obtain ⟨x, hx', rfl⟩ := Sym2.mem_map.1 hx <;> obtain ⟨y, hy', rfl⟩ := Sym2.mem_map.1 hy
    · rw [hFj (hD.mem_sphereDisc_of_mem hR hz hx'), hFj (hD.mem_sphereDisc_of_mem hR hz hy')]
      exact hAn z hz x hx' y hy'
    · rw [hFk (hE.mem_sphereDisc_of_mem hR hz hx'), hFk (hE.mem_sphereDisc_of_mem hR hz hy')]
      exact hBn z hz x hx' y hy'

end GromovWitten
