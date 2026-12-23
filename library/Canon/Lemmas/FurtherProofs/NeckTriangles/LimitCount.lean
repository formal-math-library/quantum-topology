/-
The multiplicities of the limits of triangles outside shrinking squares.
-/
import Canon.Lemmas.FurtherProofs.NeckTriangles.Crossings
import Canon.Lemmas.FurtherProofs.NeckTriangles.EndChains
import Canon.Lemmas.FurtherProofs.NeckTriangles.GoodPoints

/-!
# The multiplicities of the limits

Let maps that are triangles outside shrinking squares converge to a holomorphic triangle and to
discs in windows at its vertices.  If off the squares they meet the divisor of each point of an open
set in a region at most `b` times, then the multiplicities of the limits in this region sum to at
most `b`.

## Main results

* `FurtherProofs.NeckTriangles.eventually_exists_triangle_crossing`: crossings of the triangle.
* `FurtherProofs.NeckTriangles.eventually_exists_disc_crossing`: crossings of the discs.
* `FurtherProofs.NeckTriangles.add_sum_le_of_limits`: the count.
* `FurtherProofs.NeckTriangles.exists_forall_crossing_near`: without discs all crossings are near
  those of the triangle.
-/

open Complex Filter Set Metric HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open SymmetricProductSpace (points)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.NeckTriangles

open FamilySpace (Family)

/-! ### Multiplicities in a region -/

section Region

variable {N : ℕ} {D : MultiDiagram N} {w₀ p : D.Surface}
  (hp : p ∈ connectedComponentIn (⋃ a, familySet D.curve a)ᶜ w₀) {n : ℤ}

include hp

/-- A class of triangles has one multiplicity in each region. -/
theorem isTriangleMultiplicity_of_mem_connectedComponentIn {i j l : Fin N}
    {x y v : SymmetricProductSpace D.Surface D.d}
    {ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v} (hn : IsTriangleMultiplicity w₀ ψ n) :
    IsTriangleMultiplicity p ψ n := by
  have hsub := connectedComponentIn_subset (⋃ a, familySet D.curve a)ᶜ w₀
  have hw₀ := connectedComponentIn_nonempty_iff.1 ⟨p, hp⟩
  have hoff : ∀ {q}, q ∈ (⋃ a, familySet D.curve a)ᶜ → ∀ a k, q ∉ (range ∘ D.curve a) k :=
    fun hq a k => D.notMem_circle hq a k
  obtain ⟨u, rfl⟩ := Quot.exists_rep ψ
  refine (isTriangleMultiplicity_mk_iff (hoff (hsub hp) i) (hoff (hsub hp) j) (hoff (hsub hp) l)
    u.2).2 (HasDiscWinding.of_isPreconnected SymmetricProductSpace.isQuotientMap_mk
      SymmetricProductSpace.mk_eq_mk_iff (MultiplicityUnique.continuousOn_diskExtension u.1)
      isPreconnected_connectedComponentIn (fun q hq => (triangle_boundary_off (hoff (hsub hq) i)
        (hoff (hsub hq) j) (hoff (hsub hq) l) u.2).2) (mem_connectedComponentIn hw₀) hp
      ((isTriangleMultiplicity_mk_iff (hoff hw₀ i) (hoff hw₀ j) (hoff hw₀ l) u.2).1 hn))

/-- So has a class of discs. -/
theorem hasClassMultiplicity_of_mem_connectedComponentIn {i j : Fin N}
    {x y : SymmetricProductSpace D.Surface D.d}
    {φ : WhitneyClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) x y}
    (hn : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve i) (range ∘ D.curve j)
      w₀ φ n) :
    HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve i) (range ∘ D.curve j)
      p φ n := by
  have hw₀ := connectedComponentIn_nonempty_iff.1 ⟨p, hp⟩
  have hcl : ∀ a k, IsClosed ((range ∘ D.curve a) k) := fun a k =>
    (isCompact_range ((D.isCurveFamily_curve a).continuous k)).isClosed
  have hsub : (⋃ a, familySet D.curve a)ᶜ ⊆ (⋃ k, (range ∘ D.curve i) k ∪ (range ∘ D.curve j) k)ᶜ :=
    fun q hq h => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 h
      exact hk.elim (D.notMem_circle hq i k) (D.notMem_circle hq j k)
  exact CLS.hasClassMultiplicity_of_mem_connectedComponentIn (hcl i) (hcl j) (hsub hw₀)
    (connectedComponentIn_mono _ hsub hp) hn

end Region

/-! ### Crossings of the limits -/

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D} {i j l : Fin N}
  {Jab Jbc Jac : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
  {T : ℝ} {J : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hfam : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T J)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W} (he : Topology.IsInducing e)
  {ι₁ ι₂ : Type*} {Z₁ : ℕ → ι₁ → ℝ × ℝ} {Z₂ : ℕ → ι₂ → ℝ × ℝ} {δ : ℕ → ℝ} {ε c A : ℝ}
  {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
  {f : ℕ → ℂ → SymmetricProductSpace D.Surface D.d}
  (hf : ∀ n, IsTriangleOffSquares e J ε c A (δ n) (Z₁ n) (Z₂ n) x y v (f n))

include hfam he hf in
/-- **Crossings of the limit triangle are approached** by crossings off the squares. -/
theorem eventually_exists_triangle_crossing
    {U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} {F : Set ℂ} (hF : F.Finite)
    (hlim : TendstoLocallyUniformlyOn (fun n z => e (f n z)) (fun z => e (diskExtension U z)) atTop
      (ball 0 1 \ F))
    {q : D.Surface} (hfin : {z ∈ ball (0 : ℂ) 1 | q ∈ points (diskExtension U z)}.Finite)
    {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1 \ F) (hq : q ∈ points (diskExtension U z₀))
    (hV : diskExtension U z₀ ∈ Δ.nearDiagonal)
    (hav : ∃ s > 0, ∀ᶠ n in atTop, closedBall z₀ s ⊆ goodPoints ε c (δ n) (Z₁ n) (Z₂ n)) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∀ᶠ n in atTop, ∃ z ∈ closedBall z₀ ρ, z ∈ goodPoints ε c (δ n) (Z₁ n) (Z₂ n) ∧
      q ∈ points (f n z) := by
  obtain ⟨s, hs, hev⟩ := hav
  have hJ : ∀ z ∈ ball (0 : ℂ) 1, _ := fun z hz =>
    (hfam.2.1 z (mem_puncturedTriangle_of_mem_ball hz)).1.2
  refine eventually_exists_mem_points_of_limit he Δ.data_conditions.1
    ((isOpen_ball.sdiff hF.isClosed).mem_nhds hz₀)
    ((StripDisc.continuousOn_diskExtension (u := U)).mono
      (sdiff_subset.trans ball_subset_closedBall)) hlim hq hV ?_ hs hev (fun n z hz => ?_) hρ
  · filter_upwards [((hfin.subset (sdiff_subset (t := {z₀}))).isClosed.isOpen_compl).mem_nhds
      (show z₀ ∈ ({z ∈ ball (0 : ℂ) 1 | q ∈ points (diskExtension U z)} \ {z₀})ᶜ by simp),
      isOpen_ball.mem_nhds hz₀.1] with z hz hzb hqz
    by_contra hne
    exact hz ⟨⟨hzb, hqz⟩, hne⟩
  · obtain ⟨hsm, heq⟩ := (hf n).contMDiffAt_and_equation
      (fun z hz => (hJ z hz).1.1 0 ⟨le_rfl, zero_le_one⟩) hz
    exact ⟨hsm.mdifferentiableAt (by simp), fun hzV => heq.trans
      ((hJ z hz.1).2.1 0 ⟨le_rfl, zero_le_one⟩ _ hzV _)⟩

omit [NormedSpace ℝ W] in
include hfam he in
/-- **Crossings of the limit discs are approached** by crossings off the squares. -/
theorem eventually_exists_disc_crossing {r : ℂ} (hr : ‖r‖ = 1)
    {T₀ T₁ : Set (SymmetricProductSpace D.Surface D.d)} {O : ℕ → Set (ℝ × ℝ)}
    (hv : ∀ n, IsStripSolution T₀ T₁ (fun p => J (discChart r (p.1 + p.2 * I))) (O n)
      (cornerForm r (f n)))
    {τ : ℕ → ℝ} {B : Set (ℝ × ℝ)} (hB : B.Finite)
    {d : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hlim : TendstoLocallyUniformlyOn
      (fun n z => e (Bubble.shiftTime (cornerForm r (f n)) (τ n) z)) (fun z => e (stripForm d z))
      atTop (Icc (0 : ℝ) 1 ×ˢ univ \ B))
    {q : D.Surface}
    (hfin : {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | q ∈ points (stripForm d z)}.Finite)
    {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (hzB : z₀ ∉ B)
    (hq : q ∈ points (stripForm d z₀)) (hV : stripForm d z₀ ∈ Δ.nearDiagonal)
    (hav : ∃ s > 0, ∀ᶠ n in atTop, ∀ z ∈ closedBall z₀ s, (z.1, z.2 + τ n) ∈ O n) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∀ᶠ n in atTop, ∃ z ∈ closedBall z₀ ρ, z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∧
      (z.1, z.2 + τ n) ∈ O n ∧ q ∈ points (cornerForm r (f n) (z.1, z.2 + τ n)) := by
  set Ω : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) with hΩ
  have hΩo : IsOpen Ω := isOpen_Ioo.prod isOpen_univ
  set Φ := Complex.equivRealProdCLM with hΦ
  obtain ⟨s, hs, hev⟩ := hav
  obtain ⟨s', hs', hsub⟩ := nhds_basis_closedBall.mem_iff.1
    (inter_mem (hΩo.mem_nhds hz₀) (closedBall_mem_nhds z₀ hs))
  have hball : ∀ {t : ℝ}, ∀ w ∈ closedBall (Φ.symm z₀) t, Φ w ∈ closedBall z₀ t := fun w hw => by
    simpa [hΦ] using Bubble.equivRealProd_mem_closedBall hw
  have hJ : ∀ z ∈ ball (0 : ℂ) 1, ∀ p ∈ Δ.nearDiagonal, ∀ ξ : Fin D.d → ℂ, J z p ξ = I • ξ :=
    fun z hz => (hfam.2.1 z (mem_puncturedTriangle_of_mem_ball hz)).1.2.2.1 0 ⟨le_rfl, zero_le_one⟩
  have hz' : Φ (Φ.symm z₀) = z₀ := Φ.apply_symm_apply z₀
  have key := eventually_exists_mem_points_of_limit he Δ.data_conditions.1
    (v := fun n => Bubble.shiftTime (cornerForm r (f n)) (τ n) ∘ Φ) (g := stripForm d ∘ Φ)
    (Q := Φ ⁻¹' (Ω \ B)) (z₀ := Φ.symm z₀) (q := q)
    (O := fun n => {w | Φ w ∈ Ω ∧ ((Φ w).1, (Φ w).2 + τ n) ∈ O n})
    (Φ.continuous.continuousAt.preimage_mem_nhds (by
      rw [hz']
      exact (hΩo.sdiff hB.isClosed).mem_nhds ⟨hz₀, hzB⟩))
    ((StripDisc.continuousOn_stripForm d).comp Φ.continuous.continuousOn fun w hw =>
      ⟨Ioo_subset_Icc_self hw.1.1, mem_univ _⟩)
    (hlim.comp Φ (fun w hw => ⟨⟨Ioo_subset_Icc_self hw.1.1, mem_univ _⟩, hw.2⟩)
      Φ.continuous.continuousOn) (by rwa [Function.comp_apply, hz'])
    (by rwa [Function.comp_apply, hz']) ?_ hs' (hev.mono fun n hn w hw =>
      ⟨(hsub (hball w hw)).1, hn _ (hsub (hball w hw)).2⟩) (fun n w hw => ?_) hρ
  · exact key.mono fun n ⟨w, hw, hwO, hqw⟩ => ⟨Φ w, hball w hw, hwO.1, hwO.2, hqw⟩
  · have hmem : (({z ∈ Ω | q ∈ points (stripForm d z)} \ {z₀})ᶜ ∩ Ω) ∈ 𝓝 (Φ (Φ.symm z₀)) := by
      rw [hz']
      exact inter_mem ((hfin.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp))
        (hΩo.mem_nhds hz₀)
    filter_upwards [Φ.continuous.continuousAt.preimage_mem_nhds hmem] with w hw hqw
    by_contra hne
    exact hw.1 ⟨⟨hw.2, hqw⟩, fun h => hne (by rw [← mem_singleton_iff.1 h, Φ.symm_apply_apply])⟩
  · have hsol := (hv n).translate_preimage (τ n)
    have hadd : ∀ p : ℝ × ℝ, p + ((0 : ℝ), τ n) = (p.1, p.2 + τ n) := fun p =>
      Prod.ext (add_zero _) rfl
    simp only [hadd] at hsol
    obtain ⟨hd, hCR⟩ := Bubble.mdifferentiableAt_comp_equivRealProd hsol ⟨hw.2, hw.1⟩
    exact ⟨hd, fun hwV => hCR fun ξ => hJ _ (mem_ball_zero_iff.2 (norm_discChart_lt hr
      (by simpa [hΦ] using hw.1.1))) _ hwV ξ⟩

variable {κ : Type*} {h : κ → C(SymmetricProductSpace D.Surface D.d, Circle)}
  {G : ℕ → κ → C(closedBall (0 : ℂ) 1, Circle)}

omit [NormedSpace ℝ W] in
include hfam he in
/-- The same for the discs at a vertex, when the maps solve the equation far out off the squares. -/
theorem eventually_exists_crossing_of_endLimits {a b : Fin N}
    {P : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p} {r : ℂ}
    (hr : ‖r‖ = 1) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {O : ℕ → Set (ℝ × ℝ)} {x₀ x₁ : D.Generator a b}
    (L : EndLimits Δ e P r σ f O h G x₀ x₁) {T₀ T₁ : Set (SymmetricProductSpace D.Surface D.d)}
    {Q : ℕ → Set (ℝ × ℝ)}
    (hv : ∀ n, IsStripSolution T₀ T₁ (fun p => J (discChart r (p.1 + p.2 * I))) (Q n)
      (cornerForm r (f n))) {R : ℝ}
    (hQ : ∀ n, ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), R ≤ σ * p.2 → p ∈ O n → p ∈ Q n)
    (k : Fin L.size) {q : D.Surface}
    (hfin : {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | q ∈ points (stripForm (L.disc k) z)}.Finite)
    {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (hzB : z₀ ∉ L.points k)
    (hq : q ∈ points (stripForm (L.disc k) z₀)) (hV : stripForm (L.disc k) z₀ ∈ Δ.nearDiagonal)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ n in atTop, ∃ z ∈ closedBall z₀ ρ, z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∧
      R ≤ σ * (z.2 + L.time n k) ∧ (z.1, z.2 + L.time n k) ∈ O n ∧
      q ∈ points (cornerForm r (f n) (z.1, z.2 + L.time n k)) := by
  obtain ⟨s, hs, hev⟩ := L.avoids k z₀ hzB
  obtain ⟨s', hs', hsub⟩ := nhds_basis_closedBall.mem_iff.1
    (inter_mem ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz₀) (closedBall_mem_nhds z₀ hs))
  have hfar := eventually_forall_le_mul_add hσ (L.moves k) z₀ s R
  have hO : ∀ᶠ n in atTop, ∀ z ∈ closedBall z₀ s', (z.1, z.2 + L.time n k) ∈ Q n := by
    filter_upwards [hev, hfar] with n h1 h2 z hz
    exact hQ n _ ⟨(hsub hz).1.1, mem_univ _⟩ (h2 z (hsub hz).2) (h1 z (hsub hz).2)
  filter_upwards [eventually_exists_disc_crossing hfam he hr hv (L.finite k) (L.tendsto k) hfin hz₀
    hzB hq hV ⟨s', hs', hO⟩ (lt_min hρ hs), hev, hfar] with n ⟨z, hz, hzΩ, _, hqz⟩ h1 h2
  have hzs := closedBall_subset_closedBall (min_le_right _ _) hz
  exact ⟨z, closedBall_subset_closedBall (min_le_left _ _) hz, hzΩ, h2 z hzs, h1 z hzs, hqz⟩

include hfam he hf in
/-- **The count.**  If the maps meet the divisor of each point of a nonempty open set in the region
of a marked point at most `b` times off the squares, the multiplicities there of the limit triangle
and of the discs at its vertices sum to at most `b`. -/
theorem add_sum_le_of_limits {x' : D.Generator i j} {y' : D.Generator j l} {v' : D.Generator i l}
    (L₁ : EndLimits Δ e Jab 1 (-1) f (fun n => farFrom (Z₁ n) (δ n)) h G x x')
    (L₂ : EndLimits Δ e Jbc (-I) (-1) f (fun n => farFrom (Z₂ n) (δ n)) h G y y')
    (L₃ : EndLimits Δ e Jac 1 1 f (fun n => farFrom (Z₁ n) (δ n)) h G v' v)
    {U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} {c₀ : D.TriClass x' y' v'}
    (hU : U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J c₀) {F : Set ℂ} (hF : F.Finite)
    (hlim : TendstoLocallyUniformlyOn (fun n z => e (f n z)) (fun z => e (diskExtension U z)) atTop
      (ball 0 1 \ F))
    (hav : ∀ z ∈ ball (0 : ℂ) 1 \ F, ∃ s > 0, ∀ᶠ n in atTop,
      closedBall z s ⊆ goodPoints ε c (δ n) (Z₁ n) (Z₂ n))
    {w₀ : D.Surface} {P : Set D.Surface} (hPo : IsOpen P) (hPne : P.Nonempty)
    (hPw : P ⊆ connectedComponentIn (⋃ a, familySet D.curve a)ᶜ w₀)
    (hPV : ∀ p ∈ P, ∀ q : Fin D.d → D.Surface, (∃ k, q k = p) →
      SymmetricProductSpace.mk q ∈ Δ.nearDiagonal) {b : ℕ}
    (hb : ∀ q ∈ P, ∀ n, {z ∈ goodPoints ε c (δ n) (Z₁ n) (Z₂ n) | q ∈ points (f n z)}.Finite ∧
      {z ∈ goodPoints ε c (δ n) (Z₁ n) (Z₂ n) | q ∈ points (f n z)}.ncard ≤ b)
    {n₀ : ℤ} (hn₀ : IsTriangleMultiplicity w₀ c₀ n₀) {n₁ : Fin L₁.size → ℤ} {n₂ : Fin L₂.size → ℤ}
    {n₃ : Fin L₃.size → ℤ}
    (hn₁ : ∀ k, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve i)
      (range ∘ D.curve j) w₀ (Quot.mk _ ⟨L₁.disc k, L₁.whitney k⟩) (n₁ k))
    (hn₂ : ∀ k, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve j)
      (range ∘ D.curve l) w₀ (Quot.mk _ ⟨L₂.disc k, L₂.whitney k⟩) (n₂ k))
    (hn₃ : ∀ k, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve i)
      (range ∘ D.curve l) w₀ (Quot.mk _ ⟨L₃.disc k, L₃.whitney k⟩) (n₃ k)) :
    n₀ + ∑ k, n₁ k + ∑ k, n₂ k + ∑ k, n₃ k ≤ b := by
  classical
  set Ω : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ univ with hΩ
  have hV := Δ.data_conditions.1
  -- a point of the region off the values at the points of concentration, regular for the limits
  set E : Set D.Surface := (⋃ z ∈ F, {p | p ∈ points (diskExtension U z)}) ∪
    ((⋃ k, ⋃ z ∈ L₁.points k, {p | p ∈ points (stripForm (L₁.disc k) z)}) ∪
      ((⋃ k, ⋃ z ∈ L₂.points k, {p | p ∈ points (stripForm (L₂.disc k) z)}) ∪
        ⋃ k, ⋃ z ∈ L₃.points k, {p | p ∈ points (stripForm (L₃.disc k) z)})) with hE
  have hEf : E.Finite := (hF.biUnion fun z _ => Multiset.finite_toSet _).union
    ((finite_iUnion fun k => (L₁.finite k).biUnion fun z _ => Multiset.finite_toSet _).union
      ((finite_iUnion fun k => (L₂.finite k).biUnion fun z _ => Multiset.finite_toSet _).union
        (finite_iUnion fun k => (L₃.finite k).biUnion fun z _ => Multiset.finite_toSet _)))
  obtain ⟨P', hP'o, hP'ne, -, hP'⟩ := Bubble.exists_isPreconnected_closure_avoid hPo hPne hEf
  have hoff : ∀ p ∈ P', p ∉ ⋃ a, familySet D.curve a := fun p hp =>
    connectedComponentIn_subset _ _ (hPw (hP' (subset_closure hp)).1)
  let ι := Fin L₁.size ⊕ Fin L₂.size ⊕ Fin L₃.size
  set pa : ι → Fin N := Sum.elim (fun _ => i) (Sum.elim (fun _ => j) fun _ => i)
  set pb : ι → Fin N := Sum.elim (fun _ => j) (Sum.elim (fun _ => l) fun _ => l)
  set da : ι → SymmetricProductSpace D.Surface D.d := Sum.elim (fun k => L₁.node k.castSucc)
    (Sum.elim (fun k => L₂.node k.castSucc) fun k => L₃.node k.castSucc)
  set db : ι → SymmetricProductSpace D.Surface D.d := Sum.elim (fun k => L₁.node k.succ)
    (Sum.elim (fun k => L₂.node k.succ) fun k => L₃.node k.succ)
  set du : ι → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) :=
    Sum.elim L₁.disc (Sum.elim L₂.disc L₃.disc)
  have hdw : ∀ k, IsWhitneyDisk (torus (range ∘ D.curve (pa k))) (torus (range ∘ D.curve (pb k)))
      (da k) (db k) (du k) := fun k => by
    rcases k with k | k | k
    exacts [L₁.whitney k, L₂.whitney k, L₃.whitney k]
  obtain ⟨q, hqP', hregU, hregd⟩ := Δ.exists_mem_le_ncard_triangle_and_discs hfam hU hdw
    (φ := fun k => Quot.mk _ ⟨du k, hdw k⟩) (fun k => rfl) (fun k => by
      rcases k with k | k | k
      exacts [L₁.holo k, L₂.holo k, L₃.holo k]) hP'o hP'ne hoff
  have hqP := (hP' (subset_closure hqP')).1
  have hqE := (hP' (subset_closure hqP')).2
  have hqoff : ∀ a k, q ∉ (range ∘ D.curve a) k := fun a k => D.notMem_circle (hoff q hqP') a k
  have hqV : ∀ p : SymmetricProductSpace D.Surface D.d, q ∈ points p → p ∈ Δ.nearDiagonal :=
    fun p hp => by
      obtain ⟨t, rfl⟩ := SymmetricProductSpace.mk_surjective p
      exact hPV q hqP t (SymmetricProductSpace.mem_points_mk.1 hp)
  -- the crossings of the limits
  have hm₀ := isTriangleMultiplicity_of_mem_connectedComponentIn (hPw hqP) hn₀
  have hfin₀ := (Δ.finite_and_ncard_le_of_triangle hfam hU (hoff q hqP') (hPV q hqP) hm₀).1
  have hfin₁ : ∀ k, {z ∈ Ω | q ∈ points (stripForm (L₁.disc k) z)}.Finite := fun k =>
    (Bubble.finite_and_ncard_preimage_le hV (hqoff i) (hqoff j) (hPV q hqP)
      (hasClassMultiplicity_of_mem_connectedComponentIn (hPw hqP) (hn₁ k)) (L₁.whitney k) rfl
      (L₁.holo k)).1
  have hfin₂ : ∀ k, {z ∈ Ω | q ∈ points (stripForm (L₂.disc k) z)}.Finite := fun k =>
    (Bubble.finite_and_ncard_preimage_le hV (hqoff j) (hqoff l) (hPV q hqP)
      (hasClassMultiplicity_of_mem_connectedComponentIn (hPw hqP) (hn₂ k)) (L₂.whitney k) rfl
      (L₂.holo k)).1
  have hfin₃ : ∀ k, {z ∈ Ω | q ∈ points (stripForm (L₃.disc k) z)}.Finite := fun k =>
    (Bubble.finite_and_ncard_preimage_le hV (hqoff i) (hqoff l) (hPV q hqP)
      (hasClassMultiplicity_of_mem_connectedComponentIn (hPw hqP) (hn₃ k)) (L₃.whitney k) rfl
      (L₃.holo k)).1
  set A₀ : Set (ℝ × ℝ) := {z ∈ Ω | q ∈ points (cornerForm 1 (diskExtension U) z)} with hA₀
  have hinj : InjOn (fun z : ℝ × ℝ => discChart 1 (z.1 + z.2 * I)) Ω := fun z hz z' hz' h => by
    rw [← discCoord_discChart norm_one hz, ← discCoord_discChart norm_one hz']
    exact congrArg _ h
  have himage : (fun z : ℝ × ℝ => discChart 1 (z.1 + z.2 * I)) '' A₀ =
      {z ∈ ball (0 : ℂ) 1 | q ∈ points (diskExtension U z)} := by
    refine Subset.antisymm ?_ fun ζ hζ => ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨mem_ball_zero_iff.2 (norm_discChart_lt norm_one (by simpa using hz.1.1)), hz.2⟩
    · exact ⟨discCoord 1 ζ, ⟨discCoord_mem norm_one hζ.1, by
        rw [cornerForm, discChart_discCoord norm_one hζ.1]
        exact hζ.2⟩, discChart_discCoord norm_one hζ.1⟩
  have hcard₀ : A₀.ncard = {z ∈ ball (0 : ℂ) 1 | q ∈ points (diskExtension U z)}.ncard := by
    rw [← himage, (hinj.mono fun z hz => hz.1).ncard_image]
  have hmain := sum_ncard_le_of_vertex_windows L₁.drift L₂.drift L₃.drift L₁.moves L₂.moves
    L₃.moves (hb q hqP) (A := Sum.elim (fun o => o.elim A₀ (Sum.elim
      (fun k => {z ∈ Ω | q ∈ points (stripForm (L₁.disc k) z)})
      fun k => {z ∈ Ω | q ∈ points (stripForm (L₃.disc k) z)}))
      fun k => {z ∈ Ω | q ∈ points (stripForm (L₂.disc k) z)}) (fun a => ?_) (fun a => ?_)
    fun a z hz ρ hρ => ?_
  · rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_sum_type] at hmain
    simp only [Sum.elim_inl, Sum.elim_inr, Option.elim_none, Option.elim_some] at hmain
    have hmain' : _ ≤ (b : ℤ) := Int.ofNat_le.2 hmain
    push_cast at hmain'
    rw [hcard₀] at hmain'
    have e₀ := hregU n₀ hm₀
    have e₁ := Finset.sum_le_sum (s := Finset.univ) fun (k : Fin L₁.size) _ =>
      hregd (Sum.inl k) _ (hasClassMultiplicity_of_mem_connectedComponentIn (hPw hqP) (hn₁ k))
    have e₂ := Finset.sum_le_sum (s := Finset.univ) fun (k : Fin L₂.size) _ =>
      hregd (Sum.inr (Sum.inl k)) _
        (hasClassMultiplicity_of_mem_connectedComponentIn (hPw hqP) (hn₂ k))
    have e₃ := Finset.sum_le_sum (s := Finset.univ) fun (k : Fin L₃.size) _ =>
      hregd (Sum.inr (Sum.inr k)) _
        (hasClassMultiplicity_of_mem_connectedComponentIn (hPw hqP) (hn₃ k))
    simp only [du, Sum.elim_inl, Sum.elim_inr] at e₁ e₂ e₃
    linarith
  · rcases a with (_ | k | k) | k
    exacts [Finite.of_finite_image (himage ▸ hfin₀) (hinj.mono fun z hz => hz.1), hfin₁ k, hfin₃ k,
      hfin₂ k]
  · rcases a with (_ | k | k) | k <;> exact fun z hz => hz.1
  -- they are approached by crossings off the squares
  have hdist : ∀ p : ℝ × ℝ, ε + 1 ≤ |p.2| → ε < dist p 0 := fun p hp => by
    refine lt_of_lt_of_le ?_ (le_max_right (dist p.1 0) (dist p.2 0))
    rw [Real.dist_eq, sub_zero]
    exact (lt_add_of_pos_right _ zero_lt_one).trans_le hp
  rcases a with (_ | k | k) | k
  · have hζ : discChart 1 (z.1 + z.2 * I) ∈ ball (0 : ℂ) 1 \ F :=
      ⟨mem_ball_zero_iff.2 (norm_discChart_lt norm_one (by simpa using hz.1.1)),
        fun h => hqE (Or.inl (mem_iUnion₂.2 ⟨_, h, hz.2⟩))⟩
    have hnhds := isOpen_ball.mem_nhds hζ.1
    obtain ⟨ρ', hρ', hsub⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem hnhds
      (((continuousOn_discCoord norm_one).continuousAt hnhds).preimage_mem_nhds
        (t := closedBall z ρ) (by
          rw [discCoord_discChart norm_one hz.1]
          exact closedBall_mem_nhds z hρ)))
    refine (eventually_exists_triangle_crossing hfam he hf hF hlim hfin₀ hζ hz.2 (hqV _ hz.2)
      (hav _ hζ) hρ').mono fun n ⟨w, hw, hwg, hqw⟩ => ⟨discCoord 1 w, (hsub hw).2, ?_⟩
    simp only [windowTurn, windowTime, Sum.elim_inl, Option.elim_none, add_zero]
    rw [discChart_discCoord norm_one hwg.1]
    exact ⟨hwg, hqw⟩
  · refine (eventually_exists_crossing_of_endLimits hfam he norm_one (Or.inr rfl) L₁
      (fun n => (hf n).upper) (R := ε + 1) (fun n p hp hR hO => ⟨Or.inl hp.1.1, hdist p ?_, hO⟩) k
      (hfin₁ k) hz.1 (fun h => hqE (Or.inr (Or.inl (mem_iUnion.2 ⟨k, mem_iUnion₂.2
        ⟨z, h, hz.2⟩⟩)))) hz.2 (hqV _ hz.2) hρ).mono fun n ⟨w, hw, hwΩ, hR, hO, hqw⟩ =>
      ⟨w, hw, discChart_one_mem_goodPoints (p := (w.1, w.2 + L₁.time n k)) ⟨hwΩ.1, mem_univ _⟩
        ⟨hdist _ ?_, hO⟩, hqw⟩
    · linarith [neg_le_abs p.2]
    · linarith [neg_le_abs (w.2 + L₁.time n k)]
  · refine (eventually_exists_crossing_of_endLimits hfam he norm_one (Or.inl rfl) L₃
      (fun n => (hf n).upper) (R := ε + 1) (fun n p hp hR hO => ⟨Or.inl hp.1.1, hdist p ?_, hO⟩) k
      (hfin₃ k) hz.1 (fun h => hqE (Or.inr (Or.inr (Or.inr (mem_iUnion.2 ⟨k, mem_iUnion₂.2
        ⟨z, h, hz.2⟩⟩))))) hz.2 (hqV _ hz.2) hρ).mono fun n ⟨w, hw, hwΩ, hR, hO, hqw⟩ =>
      ⟨w, hw, discChart_one_mem_goodPoints (p := (w.1, w.2 + L₃.time n k)) ⟨hwΩ.1, mem_univ _⟩
        ⟨hdist _ ?_, hO⟩, hqw⟩
    · linarith [le_abs_self p.2]
    · linarith [le_abs_self (w.2 + L₃.time n k)]
  · refine (eventually_exists_crossing_of_endLimits hfam he (by simp) (Or.inr rfl) L₂
      (fun n => (hf n).corner) (R := c + 1) (fun n p hp hR hO => ⟨show p.2 < -c by linarith, hO⟩) k
      (hfin₂ k) hz.1 (fun h => hqE (Or.inr (Or.inr (Or.inl (mem_iUnion.2 ⟨k, mem_iUnion₂.2
        ⟨z, h, hz.2⟩⟩))))) hz.2 (hqV _ hz.2) hρ).mono fun n ⟨w, hw, hwΩ, hR, hO, hqw⟩ =>
      ⟨w, hw, discChart_neg_I_mem_goodPoints (p := (w.1, w.2 + L₂.time n k)) ⟨hwΩ.1, mem_univ _⟩
        ⟨show w.2 + L₂.time n k < -c by linarith, hO⟩, hqw⟩

include hfam he hf in
/-- **All crossings are near those of the limit.**  Let the limit triangle have multiplicity `b` at
a marked point.  Each nonempty open set in its region has a point `q` such that sets of at most `b`
points of the plane that contain the crossings with the divisor of `q` off the squares tend to the
crossings of the limit. -/
theorem exists_forall_crossing_near {x' y' v' : SymmetricProductSpace D.Surface D.d}
    {U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x' y' v'}
    (hU : U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ) {F : Set ℂ} (hF : F.Finite)
    (hlim : TendstoLocallyUniformlyOn (fun n z => e (f n z)) (fun z => e (diskExtension U z)) atTop
      (ball 0 1 \ F))
    (hav : ∀ z ∈ ball (0 : ℂ) 1 \ F, ∃ s > 0, ∀ᶠ n in atTop,
      closedBall z s ⊆ goodPoints ε c (δ n) (Z₁ n) (Z₂ n))
    {w₀ : D.Surface} {b : ℕ} (hb : IsTriangleMultiplicity w₀ ψ b) {P : Set D.Surface}
    (hPo : IsOpen P) (hPne : P.Nonempty)
    (hPw : P ⊆ connectedComponentIn (⋃ a, familySet D.curve a)ᶜ w₀)
    (hPV : ∀ p ∈ P, ∀ q : Fin D.d → D.Surface, (∃ k, q k = p) →
      SymmetricProductSpace.mk q ∈ Δ.nearDiagonal) {C : ℕ → D.Surface → Set ℂ}
    (hC : ∀ q ∈ P, ∀ n, (C n q).Finite ∧ (C n q).ncard ≤ b ∧
      {z ∈ goodPoints ε c (δ n) (Z₁ n) (Z₂ n) | q ∈ points (f n z)} ⊆ C n q) :
    ∃ q ∈ P, ∀ ρ > 0, ∀ᶠ n in atTop, ∀ z ∈ C n q, ∃ z₀ ∈ ball (0 : ℂ) 1 \ F,
      q ∈ points (diskExtension U z₀) ∧ dist z z₀ < ρ := by
  classical
  obtain ⟨P', hP'o, hP'ne, -, hP'⟩ := Bubble.exists_isPreconnected_closure_avoid hPo hPne
    (hF.biUnion (t := fun z => {p | p ∈ points (diskExtension U z)}) fun z _ =>
      Multiset.finite_toSet _)
  have hoff : ∀ p ∈ P', p ∉ ⋃ a, familySet D.curve a := fun p hp =>
    connectedComponentIn_subset _ _ (hPw (hP' (subset_closure hp)).1)
  obtain ⟨q, hqP', hreg, -⟩ := Δ.exists_mem_le_ncard_triangle_and_discs hfam hU (ι := Empty)
    (a := fun o => o.elim) (b := fun o => o.elim) (x' := fun o => o.elim) (y' := fun o => o.elim)
    (φ := fun o => o.elim) (u' := fun o => o.elim) (fun o => o.elim) (fun o => o.elim)
    (fun o => o.elim) hP'o hP'ne hoff
  have hqP := (hP' (subset_closure hqP')).1
  have hm := isTriangleMultiplicity_of_mem_connectedComponentIn (hPw hqP) hb
  set A := {z ∈ ball (0 : ℂ) 1 | q ∈ points (diskExtension U z)} with hA
  have hfin : A.Finite :=
    (Δ.finite_and_ncard_le_of_triangle hfam hU (hoff q hqP') (hPV q hqP) hm).1
  have hbA : b ≤ A.ncard := Int.ofNat_le.1 (hreg b hm)
  have hAF : ∀ z ∈ A, z ∈ ball (0 : ℂ) 1 \ F := fun z hz => ⟨hz.1, fun h =>
    (hP' (subset_closure hqP')).2 (mem_iUnion₂.2 ⟨z, h, hz.2⟩)⟩
  refine ⟨q, hqP, fun ρ hρ => ?_⟩
  -- small discs about the crossings of the limit
  obtain ⟨r, ⟨hsep, hrρ⟩, hr⟩ : ∃ r : ℝ, ((∀ z ∈ A, ∀ z' ∈ A, z ≠ z' → 2 * r < dist z z') ∧
      r < ρ) ∧ 0 < r := by
    have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z ∈ A, ∀ z' ∈ A, z ≠ z' → 2 * r < dist z z' :=
      (eventually_all_finite hfin).2 fun z _ => (eventually_all_finite hfin).2 fun z' _ => by
        by_cases hne : z = z'
        · exact Eventually.of_forall fun r h => absurd hne h
        · filter_upwards [Ioo_mem_nhdsGT (half_pos (dist_pos.2 hne))] with r hr _
          linarith [hr.2]
    exact ((h1.and (mem_of_superset (Ioo_mem_nhdsGT hρ) fun r hr => hr.2)).and
      self_mem_nhdsWithin).exists
  filter_upwards [(eventually_all_finite hfin).2 fun z hz =>
    eventually_exists_triangle_crossing hfam he hf hF hlim hfin (hAF z hz) hz.2 (by
      obtain ⟨t, ht⟩ := SymmetricProductSpace.mk_surjective (diskExtension U z)
      rw [← ht]
      exact hPV q hqP t (SymmetricProductSpace.mem_points_mk.1 (ht.symm ▸ hz.2)))
      (hav z (hAF z hz)) hr] with n hn
  choose! ζ hζ hζg hqζ using hn
  obtain ⟨hCf, hCb, hCs⟩ := hC q hqP n
  have hinj : InjOn ζ A := fun z hz z' hz' h => by
    by_contra hne
    have h1 := mem_closedBall.1 (hζ z hz)
    have h2 := mem_closedBall.1 (hζ z' hz')
    rw [← h] at h2
    linarith [hsep z hz z' hz' hne, dist_triangle_left z z' (ζ z)]
  have himage : ζ '' A = C n q := eq_of_subset_of_ncard_le
    (image_subset_iff.2 fun z hz => hCs ⟨hζg z hz, hqζ z hz⟩)
    (by rw [hinj.ncard_image]; exact hCb.trans hbA) hCf
  intro z hz
  obtain ⟨z₀, hz₀, rfl⟩ := himage ▸ hz
  exact ⟨z₀, hAF z₀ hz₀, hz₀.2, (mem_closedBall.1 (hζ z₀ hz₀)).trans_lt hrρ⟩

end FurtherProofs.NeckTriangles

end
