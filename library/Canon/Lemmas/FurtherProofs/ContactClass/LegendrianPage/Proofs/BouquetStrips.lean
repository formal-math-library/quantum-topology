/-
A Legendrian bouquet lies in the page of an open book with Legendrian dual loops.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.LegendrianPage.Proofs.FullBook
import Canon.Lemmas.FurtherProofs.ContactClass.LegendrianPage.Proofs.ReachesBinding
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.GraySlides
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.MovedStrips
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.Realisation
import Canon.Lemmas.FurtherProofs.ContactClass.Straight.ContactBook

/-!
# Strips for a Legendrian bouquet

A bouquet of Legendrian loops lies in a page of an open book that supports the contact structure.
The loops belong to the dual loops of strips of the page.  All dual loops are Legendrian for another
form adapted to the book, and an isotopy that slides the bouquet along itself carries this form to
the given structure.

## Main results

* `FurtherProofs.ContactClass.IsBouquet.exists_isStripBook`: the open book with its strips and
  dual loops.
-/

open Set Function Filter Topology ContactClass Manifold3 GaugeAnalysis.ContactExistence
open FarFloer.Contact
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {w : M}

/-- In a space of dimension three, a one-form that vanishes on a plane in the kernel of a map that
is not zero vanishes on the whole kernel. -/
theorem apply_eq_zero_of_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : Module.finrank ℝ E = 3) {A : ℂ →L[ℝ] E} (hA : Injective A) {D : E →L[ℝ] ℂ} (hD : D ≠ 0)
    (hDA : ∀ z, D (A z) = 0) {a : E [⋀^Fin 1]→L[ℝ] ℝ} (haA : ∀ z, a ![A z] = 0) {v : E}
    (hv : D v = 0) : a ![v] = 0 := by
  by_contra h0
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  let T : ℂ × ℝ →ₗ[ℝ] E := A.toLinearMap.coprod (LinearMap.toSpanSingleton ℝ E v)
  have hT : Injective T := (injective_iff_map_eq_zero T).2 fun ⟨z, t⟩ h1 => by
    have h2 : A z + t • v = 0 := h1
    have h3 := congrArg (GrayTrick.toLinear a) h2
    rw [map_add, map_smul, map_zero, GrayTrick.toLinear_apply, GrayTrick.toLinear_apply, haA,
      zero_add, smul_eq_mul] at h3
    obtain rfl : t = 0 := (mul_eq_zero.1 h3).resolve_right h0
    rw [zero_smul, add_zero] at h2
    rw [(injective_iff_map_eq_zero A).1 hA z h2]
    rfl
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := T) (by
    rw [Module.finrank_prod, hE, Complex.finrank_real_complex, Module.finrank_self])).1 hT
  refine hD (ContinuousLinearMap.ext fun x => ?_)
  obtain ⟨⟨z, t⟩, rfl⟩ := hs x
  show D (A z + t • v) = 0
  rw [map_add, map_smul, hDA, hv, smul_zero, add_zero]

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] [IsManifold (𝓡 3) ∞ M] in
/-- Smooth curves that agree on the unit interval have the same velocity there. -/
theorem mfderiv_eq_of_eqOn_Icc {f g : ℝ → M} (hf : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ f)
    (hg : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ g) (h : ∀ u ∈ Icc (0 : ℝ) 1, f u = g u) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) f u = mfderiv 𝓘(ℝ, ℝ) (𝓡 3) g u := by
  have h1 : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) u :=
    (uniqueDiffOn_Icc zero_lt_one u hu).uniqueMDiffWithinAt
  exact (mfderivWithin_eq_mfderiv h1 (hf.mdifferentiable (by simp) u)).symm.trans
    ((mfderivWithin_congr h (h u hu)).trans
      (mfderivWithin_eq_mfderiv h1 (hg.mdifferentiable (by simp) u)))

/-- **A Legendrian bouquet lies in the page of an open book with Legendrian dual loops.**  The loops
of the bouquet are some of the dual loops, with another parameter.  All of them are Legendrian for a
form adapted to the book that is a multiple of the given one. -/
theorem IsBouquet.exists_isStripBook {κ : Type} [Finite κ] [Nonempty κ] {K : κ → ℝ → M} {χ : ℂ → M}
    {a : κ × Bool → ℂ} (hα : IsContactForm o α) (hK : IsBouquet w K)
    (hleg : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, α (K k u) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K k) u (1 : ℝ)] = 0)
    (hχ : IsStar K χ a) (hplane : ∀ z, α (χ 0) ![mfderiv 𝓘(ℝ, ℂ) (𝓡 3) χ 0 z] = 0) :
    ∃ (n d : ℕ) (L : Knot.Link (𝓡 3) M n) (T : Knot.Tube L) (π : M → ℂ) (δ : ℝ)
      (F : Fin d → ℝ × ℝ → M) (g : Fin d → ℝ → M)
      (β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (i : κ → Fin d) (ρ : κ → ℝ → ℝ),
      IsStripBook o T π δ F ∧ (∀ x ∈ L.carrier, π x = 0) ∧
      (∀ j, w ∉ F j '' (Icc 0 1 ×ˢ Icc (-1) 1)) ∧ IsDualLoops π L F w g ∧
      IsContactForm o β ∧ IsSupportingOpenBook.IsAdapted o L π β ∧
      (∀ x, ∃ r : ℝ, 0 < r ∧ ∀ v : TangentSpace (𝓡 3) x, β x ![v] = r * α x ![v]) ∧
      (∀ j, IsLegendrianCurve β (g j)) ∧ (∀ v, dC π w v = 0 → β w ![v] = 0) ∧ Injective i ∧
      ∀ k, ContDiff ℝ ∞ (ρ k) ∧ (∀ u, 0 < deriv (ρ k) u) ∧ ρ k 0 = 0 ∧ ρ k 1 = 1 ∧
        ∀ u ∈ Icc (0 : ℝ) 1, g (i k) u = K k (ρ k u) := by
  classical
  obtain ⟨B, H, K', χ', hH, hpos, hBα, hKK', hK', hKd, hKp, hχ', hχπ, htan⟩ :=
    hK.exists_openBook hα hleg hχ hplane
  -- the angle is zero on the binding
  let L := B.binding
  let π : M → ℂ := fun q => if q ∈ ⋃ i, range (L i) then 0 else B.proj q
  have hπ : ∀ q ∉ ⋃ i, range (L i), π q = B.proj q := fun q hq => if_neg hq
  have hB := isOpenBook_congr B.isOpenBook hπ
  have hα₁ : IsContactForm o fun y => (H y)⁻¹ • α y := by
    obtain ⟨-, -, A, -, hA, -, h1⟩ := ContactOpenBook.isContactIsotopic_smul hα
      (hH.inv₀ fun x => (hpos x).ne') fun x => inv_pos.2 (hpos x)
    exact h1 ▸ hA 1
  have hα₁' := isAdapted_congr hBα hπ
  have hp : ∀ k u, π (K' k u) = -1 := fun k u => (hπ _ (hKp k u).2).trans (hKp k u).1
  -- the loops in the page
  have hP : IsPageBouquet π L w K' :=
    { contMDiff := hK'.contMDiff
      mfderiv_ne_zero := hKd
      mem_page := fun k u => ⟨hp k u, (hKp k u).2⟩
      apply_zero := hK'.apply_zero
      apply_one := hK'.apply_one
      eq_of_eq := hK'.eq_of_eq
      exists_star := ⟨χ', a, hχ', by
        have h1 : ∀ᶠ z in 𝓝 0, χ' z ∉ ⋃ i, range (L i) := by
          refine hχ'.contMDiffAt.self_of_nhds.continuousAt.eventually
            (L.isClosed_carrier.isOpen_compl.mem_nhds ?_)
          rw [hχ'.apply_zero hK', ← hK'.apply_zero (Classical.arbitrary κ)]
          exact (hKp _ 0).2
        filter_upwards [h1, hχπ] with z h2 h3 using (hπ _ h2).trans h3⟩ }
  have hcast : ∀ (η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) {x y : M} (_ : x = y)
      (v : Space3), η x ![(v : TangentSpace (𝓡 3) x)] = η y ![(v : TangentSpace (𝓡 3) y)] := by
    rintro η x _ rfl v
    rfl
  have hleg' : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1,
      (fun y => (H y)⁻¹ • α y) (K' k u) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K' k) u (1 : ℝ)] = 0 :=
    fun k u hu => by
    have h1 := mfderiv_eq_of_eqOn_Icc (hK'.contMDiff k) (hK.contMDiff k) (hKK' k) hu
    have h2 : α (K' k u) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K' k) u (1 : ℝ)] = 0 := by
      refine (hcast α (hKK' k u hu) _).trans (Eq.trans ?_ (hleg k u hu))
      rw [h1]
      rfl
    show (H (K' k u))⁻¹ • α (K' k u) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K' k) u (1 : ℝ)] = 0
    rw [h2, smul_zero]
  -- the page is tangent to the contact plane
  have hwL : χ 0 ∉ ⋃ i, range (L i) := by
    rw [hχ.apply_zero hK, ← hK'.apply_zero (Classical.arbitrary κ)]
    exact (hKp _ 0).2
  have hwα : ∀ v, dC π w v = 0 → α w ![v] = 0 := by
    rw [← hχ.apply_zero hK]
    have h1 : π =ᶠ[𝓝 (χ 0)] B.proj := by
      filter_upwards [L.isClosed_carrier.isOpen_compl.mem_nhds hwL] with y hy using hπ y hy
    refine fun v hv => apply_eq_zero_of_injective (E := Space3) finrank_euclideanSpace_fin
      hχ.injective_mfderiv (D := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π (χ 0)) (hB.1 _ hwL).2.2 (fun z => ?_)
      hplane hv
    rw [h1.mfderiv_eq]
    exact htan z
  -- dual loops that are Legendrian for another adapted form
  obtain ⟨d, T, δ, F, g₀, i, hS, hwF, hg₀, hi, hgK⟩ := hP.exists_isStripBook hB
    (hP.reachesBinding hB hα₁ hα₁' hleg')
  have : Nonempty (Fin d) := ‹Nonempty κ›.map i
  obtain ⟨β, g, hβ, hβ', hg, hgg, hgβ, hβw⟩ := exists_isAdapted_isLegendrianCurve hB hα₁ hα₁'
    hS.preservesOrientation hS.apply_tube hS.isStripSystem hg₀
  have hgK' : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, g (i k) u = K' k u := fun k u hu =>
    (hgg _ u hu).trans (congrFun (hgK k) u)
  -- an isotopy carries this form to the given one
  obtain ⟨ψ, hψ, hψr, hslide⟩ := exists_isotopy_slidesAlong hB hβ hβ' hα₁ hα₁'
  have hs : ∀ k, SlidesAlong ψ (K' k) 0 1 := fun k => by
    refine hslide (K' k) 0 1 zero_le_one (.of_forall fun u => ⟨hK'.contMDiff k u, hKd k u⟩)
      (fun u hu => ⟨(hKp k u).2, ?_, ?_, hleg' k u hu⟩) fun u hu => ?_
    · have h1 := mfderiv_comp_apply u ((hB.1 _ (hKp k u).2).1.mdifferentiableAt (by simp))
        ((hK'.contMDiff k).mdifferentiableAt (by simp)) (1 : ℝ)
      rw [show π ∘ K' k = fun _ => -1 from funext (hp k), mfderiv_const] at h1
      exact h1.symm
    · refine (hcast β (hgK' k u hu).symm _).trans (Eq.trans ?_ ((hgβ (i k)).apply_eq_zero u))
      rw [mfderiv_eq_of_eqOn_Icc (hK'.contMDiff k) (hg.contMDiff (i k))
        (fun u hu => (hgK' k u hu).symm) hu]
      rfl
    · rw [show K' k u = w by
        rcases hu with rfl | rfl
        exacts [hK'.apply_zero k, hK'.apply_one k]]
      refine fun v hv => ⟨hβw v hv, ?_⟩
      show (H w)⁻¹ • α w ![v] = 0
      rw [hwα v hv, smul_zero]
  choose ρ hρ hρd hρ0 hρ1 hρK using fun k => hs k 1
  -- the open book is moved by the isotopy
  set Φ := ψ 1
  have hΦ : o.Preserves o Φ := o.preserves_of_diffeomorph_family ψ hψ.1 hψ.2.1 1
  have hΦs : o.Preserves o Φ.symm := hΦ.of_inverse Φ.apply_symm_apply
    (Φ.contMDiff.mdifferentiable (by simp)) (Φ.symm.contMDiff.mdifferentiable (by simp))
  have hΦw : Φ w = w := by
    have k := Classical.arbitrary κ
    have h1 := hρK k 0 ⟨le_rfl, zero_le_one⟩
    rwa [hρ0, hK'.apply_zero] at h1
  have hmem := mem_iUnion_range_mapDiffeo (L := L) Φ
  have hd : ∀ x (v : TangentSpace (𝓡 3) x), mfderiv (𝓡 3) (𝓡 3) Φ.symm (Φ x)
      (mfderiv (𝓡 3) (𝓡 3) Φ x v) = v := fun x v => by
    have h1 := mfderiv_comp_apply x (Φ.symm.contMDiff.mdifferentiable (by simp) _)
      (Φ.contMDiff.mdifferentiable (by simp) x) v
    rw [show Φ.symm ∘ Φ = id from funext Φ.symm_apply_apply, mfderiv_id] at h1
    exact h1.symm
  have hpull : ∀ y (u : TangentSpace (𝓡 3) y), Manifold.pullback (𝓡 3) (𝓡 3) Φ.symm β (Φ y)
      ![mfderiv (𝓡 3) (𝓡 3) Φ y u] = β y ![u] := fun y u => by
    rw [Manifold.pullback_apply]
    refine Eq.trans (congrArg _ (funext fun j => ?_)) (hcast β (Φ.symm_apply_apply y) u)
    fin_cases j
    exact hd y u
  refine ⟨_, d, L.mapDiffeo Φ, T.mapDiffeo Φ, π ∘ Φ.symm, δ, fun j => Φ ∘ F j, fun j => Φ ∘ g j,
    Manifold.pullback (𝓡 3) (𝓡 3) Φ.symm β, i, ρ, hS.mapDiffeo Φ hΦ,
    fun x hx => if_pos ((hmem x).1 hx), fun j hj => ?_, ?_, isContactForm_pullback hβ
      Φ.symm.contMDiff hΦs, isAdapted_pullback hB Φ.symm.contMDiff hΦs
        (fun i t => Φ.symm_apply_apply _) (fun y hy => ⟨fun hc => hy ((hmem y).2 hc), rfl⟩) hβ.1
          hβ',
    fun x => ?_, fun j => (hgβ j).comp fun x => ⟨1, one_pos, fun v => ?_⟩, fun v hv => ?_, hi,
    fun k => ⟨hρ k, hρd k, hρ0 k, hρ1 k, fun u hu => ?_⟩⟩
  · obtain ⟨p, hp, h1⟩ := hj
    exact hwF j ⟨p, hp, Φ.injective (h1.trans hΦw.symm)⟩
  · have h1 := hg.mapDiffeo Φ
    rwa [hΦw] at h1
  · obtain ⟨y, rfl⟩ := Φ.surjective x
    obtain ⟨r, hr, h1⟩ := hψr y
    refine ⟨r⁻¹ * (H (Φ y))⁻¹, mul_pos (inv_pos.2 hr) (inv_pos.2 (hpos _)), fun v => ?_⟩
    obtain ⟨u, rfl⟩ := (Φ.mfderivToContinuousLinearEquiv (by simp) y).surjective v
    refine (hpull y u).trans ?_
    rw [mul_assoc, eq_inv_mul_iff_mul_eq₀ hr.ne']
    exact (h1 u).symm
  · exact (hpull x v).trans (one_mul _).symm
  · have h1 : ∀ v : TangentSpace (𝓡 3) (Φ w), dC (π ∘ Φ.symm) (Φ w) v = 0 →
        Manifold.pullback (𝓡 3) (𝓡 3) Φ.symm β (Φ w) ![v] = 0 := fun v hv => by
      obtain ⟨u, rfl⟩ := (Φ.mfderivToContinuousLinearEquiv (by simp) w).surjective v
      have h2 := mfderiv_comp_apply w (g := π ∘ Φ.symm) (I'' := 𝓘(ℝ, ℂ))
        (((isOpenBook_mapDiffeo hB Φ hΦ).1 _ fun hc => hwL (by
          rw [hχ.apply_zero hK, ← Φ.symm_apply_apply w]
          exact (hmem _).1 hc)).1.mdifferentiableAt (by simp))
        (Φ.contMDiff.mdifferentiable (by simp) w) u
      rw [show (π ∘ Φ.symm) ∘ Φ = π from funext fun y => congrArg π (Φ.symm_apply_apply y)] at h2
      exact (hpull w u).trans (hβw u (h2.trans hv))
    rw [hΦw] at h1
    exact h1 v hv
  · have h1 := (strictMono_of_deriv_pos (hρd k)).monotone
    show Φ (g (i k) u) = _
    rw [hgK' k u hu, hρK k u hu]
    exact hKK' k _ ⟨(hρ0 k).ge.trans (h1 hu.1), (h1 hu.2).trans (hρ1 k).le⟩

end FurtherProofs.ContactClass

end
