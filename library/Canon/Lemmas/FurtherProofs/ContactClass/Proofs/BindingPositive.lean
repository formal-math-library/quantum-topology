/-
The Liouville form of a page is positive along the tubes near the binding.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.AdaptedForms
import Canon.Lemmas.FurtherProofs.ContactClass.BandedLiouville
import Canon.Lemmas.FurtherProofs.ContactClass.BandedPage

/-!
# The Liouville form near the binding

A page of an open book meets the tubes about the binding in half planes.  In such a half plane the
Liouville form of the page, as a disc with bands, is positive on the direction of the binding: on
the binding this holds since the differential of the form is positive on the page, and near the
binding by compactness.

## Main results

* `ContactClass.BandedPlane.IsLiouville.exists_pos_tube`.
-/

open Set Function Filter Module Manifold3 GaugeAnalysis.ContactExistence FarFloer.Contact
open scoped Manifold ContDiff ComplexConjugate Topology

noncomputable section

namespace ContactClass

section HalfPlane

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsManifold (𝓡 2) ∞ Y] {σ : EuclideanHalfSpace 2 → Y}

/-- The values of a smooth form on the derivatives of a smooth map of a half plane are
continuous. -/
theorem continuous_halfPlane_apply {k : ℕ} {η : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin k]→L[ℝ] ℝ}
    (hη : Manifold.IsSmoothForm (𝓡 2) η) (hσ : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ σ)
    (u : Fin k → EuclideanSpace ℝ (Fin 2)) :
    Continuous fun x => η (σ x) fun i => mfderiv (𝓡∂ 2) (𝓡 2) σ x (u i) := by
  have h1 := ((Manifold.isSmoothForm_modelSpace_iff (𝓡∂ 2) _).1
    (hη.pullback hσ)).continuousOn.comp_continuous (𝓡∂ 2).continuous mem_range_self
  have h2 := (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 2)) ℝ u).continuous.comp h1
  exact h2.congr fun x => congrArg (fun y => η (σ y) fun i => mfderiv (𝓡∂ 2) (𝓡 2) σ y (u i))
    ((𝓡∂ 2).left_inv x)

variable {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {B : BandedPlane e Y}
  {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ}

/-- Let a half plane be mapped to the disc with bands, its boundary to the zeros of the height.  If
the map preserves the orientation, the Liouville form is positive on the boundary. -/
theorem BandedPlane.IsLiouville.apply_pos_halfPlane (hlam : B.IsLiouville lam)
    (hσ : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ σ) (h0 : ∀ x, 0 ≤ B.height (σ x))
    {u v : EuclideanSpace ℝ (Fin 2)} (hu : u 0 = 0) (hv : 0 ≤ v 0)
    (hpos : ∀ x, 0 < x.1 0 → x.1 0 ≤ 1 → 0 < Manifold.extDeriv (𝓡 2) lam (σ x)
      ![mfderiv (𝓡∂ 2) (𝓡 2) σ x u, mfderiv (𝓡∂ 2) (𝓡 2) σ x v])
    {x : EuclideanHalfSpace 2} (hx : x.1 0 = 0) (hb : B.height (σ x) = 0)
    (hne : Manifold.extDeriv (𝓡 2) lam (σ x)
      ![mfderiv (𝓡∂ 2) (𝓡 2) σ x u, mfderiv (𝓡∂ 2) (𝓡 2) σ x v] ≠ 0) :
    0 < lam (σ x) ![mfderiv (𝓡∂ 2) (𝓡 2) σ x u] := by
  let η := Manifold.extDeriv (𝓡 2) lam
  -- the differential of the form is positive up to the boundary
  have hav : 0 < η (σ x) ![mfderiv (𝓡∂ 2) (𝓡 2) σ x u, mfderiv (𝓡∂ 2) (𝓡 2) σ x v] := by
    refine lt_of_le_of_ne ?_ hne.symm
    let c : ℝ → EuclideanHalfSpace 2 := fun s => ⟨x.1 + s ^ 2 • EuclideanSpace.single 0 (1 : ℝ), by
      simp [hx, sq_nonneg]⟩
    have hc : Continuous c := Continuous.subtype_mk (by fun_prop) _
    have hD : ∀ x, η (σ x) (fun i => mfderiv (𝓡∂ 2) (𝓡 2) σ x (![u, v] i)) =
        η (σ x) ![mfderiv (𝓡∂ 2) (𝓡 2) σ x u, mfderiv (𝓡∂ 2) (𝓡 2) σ x v] := fun x =>
      congrArg _ (funext fun i => by fin_cases i <;> rfl)
    have h1 := ((continuous_halfPlane_apply hlam.isSmoothForm.extDeriv hσ ![u, v]).comp
      hc).tendsto 0
    rw [comp_apply, show c 0 = x from Subtype.ext (by simp [c])] at h1
    refine (ge_of_tendsto (h1.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))) ?_).trans_eq (hD x)
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Icc_mem_nhds (neg_lt_zero.2 one_pos) one_pos)] with s hs hs1
    refine (hpos (c s) ?_ ?_).le.trans_eq (hD _).symm
    · simpa [c, hx] using sq_pos_of_ne_zero hs
    · simpa [c, hx] using abs_le.2 hs1
  -- the height grows inwards and does not change along the boundary
  have hd := (HasMFDerivAt.comp x (B.contMDiff_height.mdifferentiable (by simp) (σ x)).hasMFDerivAt
    ((hσ x).mdifferentiableAt (by simp)).hasMFDerivAt).2
  have hmin : IsLocalMinOn (writtenInExtChartAt (𝓡∂ 2) 𝓘(ℝ, ℝ) x (B.height ∘ σ)) (range (𝓡∂ 2))
      (extChartAt (𝓡∂ 2) x x) := by
    refine IsMinOn.localize (isMinOn_iff.2 fun z _ => ?_)
    have h1 : writtenInExtChartAt (𝓡∂ 2) 𝓘(ℝ, ℝ) x (B.height ∘ σ) (extChartAt (𝓡∂ 2) x x) =
        B.height (σ x) := congrArg (fun y => B.height (σ y)) (extChartAt_to_inv x)
    rw [h1, hb]
    exact h0 _
  have hcone : ∀ w : EuclideanSpace ℝ (Fin 2), 0 ≤ w 0 →
      w ∈ posTangentConeAt (range (𝓡∂ 2)) (extChartAt (𝓡∂ 2) x x) := fun w hw => by
    refine mem_posTangentConeAt_of_frequently_mem (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [range_modelWithCornersEuclideanHalfSpace, Manifold.extChartAt_halfSpace_self]
    simpa [hx] using mul_nonneg (le_of_lt (mem_Ioi.1 ht)) hw
  let θ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := mfderiv (𝓡 2) 𝓘(ℝ, ℝ) B.height (σ x)
  have h1 : θ (mfderiv (𝓡∂ 2) (𝓡 2) σ x u) = 0 :=
    hmin.hasFDerivWithinAt_eq_zero (y := u) hd (hcone _ hu.ge) (hcone _ (by simp [hu]))
  have h2 : 0 ≤ θ (mfderiv (𝓡∂ 2) (𝓡 2) σ x v) :=
    hmin.hasFDerivWithinAt_nonneg (y := v) hd (hcone _ hv)
  have h3 : θ (mfderiv (𝓡∂ 2) (𝓡 2) σ x v) ≠ 0 := fun h3 => by
    have hli : LinearIndependent ℝ (![mfderiv (𝓡∂ 2) (𝓡 2) σ x u, mfderiv (𝓡∂ 2) (𝓡 2) σ x v] :
        Fin 2 → EuclideanSpace ℝ (Fin 2)) := by
      by_contra h
      exact hne ((η (σ x)).toAlternatingMap.map_linearDependent _ h)
    obtain ⟨w, hw⟩ := B.surjective_mfderiv_height hb (1 : ℝ)
    have hle : ⊤ ≤ LinearMap.ker θ.toLinearMap := by
      rw [← hli.span_eq_top_of_card_eq_finrank' (by simp), Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      fin_cases k
      exacts [h1, h3]
    have h4 : θ w = 0 := LinearMap.mem_ker.1 (hle Submodule.mem_top)
    exact one_ne_zero (α := ℝ) (hw.symm.trans h4)
  refine hlam.apply_pos hb (n := -mfderiv (𝓡∂ 2) (𝓡 2) σ x v) ?_ h1 ?_
  · exact lt_of_eq_of_lt (map_neg θ _) (neg_lt_zero.2 (h2.lt_of_ne h3.symm))
  · generalize mfderiv (𝓡∂ 2) (𝓡 2) σ x u = a, mfderiv (𝓡∂ 2) (𝓡 2) σ x v = b at hav ⊢
    have h4 := (η (σ x)).toAlternatingMap.map_swap ![a, b] (i := 0) (j := 1) (by decide)
    have h5 := (η (σ x)).toMultilinearMap.cons_smul ![a] (-1) b
    rw [show ![a, b] ∘ Equiv.swap 0 1 = ![b, a] from funext fun i => by fin_cases i <;> rfl] at h4
    rw [neg_one_smul, neg_one_smul] at h5
    exact hav.trans_eq (h5.trans (neg_eq_iff_eq_neg.2 h4)).symm

end HalfPlane

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space3 M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L}
  {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P] {j : P → M}

/-- A page meets a tube about the binding in a half plane. -/
theorem exists_halfPlane_page
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ))
    (hj : ContMDiff (𝓡∂ 2) (𝓡 3) ∞ j)
    (hjr : range j = (⋃ i, range (L i)) ∪ {x | π x = -1})
    (hjl : ∀ {E H Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
      {J : ModelWithCorners ℝ E H} [TopologicalSpace Z] [ChartedSpace H Z] {g : Z → P}
      {s : Set Z}, ContMDiffOn J (𝓡 3) ∞ (j ∘ g) s → ContMDiffOn J (𝓡∂ 2) ∞ g s) (i : Fin n) :
    ∃ κ : EuclideanHalfSpace 2 → P, ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ κ ∧
      (∀ x, j (κ x) = T i (x.1 1, -(x.1 0 : ℂ))) ∧
      ∀ x (u : EuclideanSpace ℝ (Fin 2)),
        mfderiv (𝓡∂ 2) (𝓡 3) j (κ x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) κ x u) =
          (show Space3 from mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (x.1 1, -(x.1 0 : ℂ))
            (u 1, -(u 0 : ℂ))) := by
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℂ :=
    (EuclideanSpace.proj 1).prod (-(Complex.ofRealCLM.comp (EuclideanSpace.proj 0)))
  have hA : ∀ v : EuclideanSpace ℝ (Fin 2), A v = (v 1, -(v 0 : ℂ)) := fun v => by simp [A]
  have hex : ∀ x : EuclideanHalfSpace 2, ∃ p, j p = T i (A x.1) := fun x => by
    refine hjr.ge ?_
    rw [hA]
    rcases x.2.eq_or_lt with h | h
    · refine Or.inl (mem_iUnion.2 ⟨i, x.1 1, ?_⟩)
      rw [← T.core, ← h, Complex.ofReal_zero, neg_zero]
    · have h1 : (x.1 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h.ne'
      refine Or.inr ((hπ i _ _ (neg_ne_zero.2 h1)).trans ?_)
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg h.le, neg_div, div_self h1]
  choose κ hκ using hex
  have hm : ContMDiff (𝓡∂ 2) (𝓡 3) ∞ (j ∘ κ) := by
    rw [show j ∘ κ = T i ∘ A ∘ (𝓡∂ 2) from funext hκ]
    exact (T.contMDiff_self i).comp (A.contDiff.contMDiff.comp (𝓡∂ 2).contMDiff)
  have hκs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ κ := contMDiffOn_univ.1 (hjl hm.contMDiffOn)
  refine ⟨κ, hκs, fun x => (hκ x).trans (congrArg (T i) (hA x.1)), fun x u => ?_⟩
  refine (mfderiv_comp_apply x ((hj _).mdifferentiableAt (by simp))
    ((hκs x).mdifferentiableAt (by simp)) u).symm.trans ?_
  rw [show j ∘ κ = T i ∘ A ∘ (𝓡∂ 2) from funext hκ]
  have h2 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℂ) (A ∘ (𝓡∂ 2)) x A :=
    HasMFDerivAt.comp x A.hasFDerivAt.hasMFDerivAt (𝓡∂ 2).hasMFDerivAt
  have h3 := HasMFDerivAt.comp x ((T.contMDiff_self i (A x.1)).mdifferentiableAt
    (by simp)).hasMFDerivAt h2
  refine (congrArg (fun D : EuclideanSpace ℝ (Fin 2) →L[ℝ] Space3 => D u) h3.mfderiv).trans ?_
  exact congrArg₂ (fun p v : ℝ × ℂ => (show Space3 from mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p v))
    (hA x.1) (hA u)

/-- The derivatives of a tube have the period of the tube. -/
theorem mfderiv_tube_add_int_mul (T : Knot.Tube L) (i : Fin n) (k : ℤ) (t : ℝ) (w : ℂ)
    (u : ℝ × ℂ) :
    (show Space3 from mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t + k * (2 * Real.pi), w) u) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, w) u := by
  let c : ℝ × ℂ := (k * (2 * Real.pi), 0)
  have h1 : T i ∘ (fun q => q + c) = T i :=
    funext fun q => T.apply_eq_iff.2 ⟨rfl, by simp [c], k, by simp [c]⟩
  have h2 : HasFDerivAt (fun q : ℝ × ℂ => q + c) (ContinuousLinearMap.id ℝ (ℝ × ℂ)) (t, w) :=
    (hasFDerivAt_id _).add_const _
  have h3 := HasMFDerivAt.comp (t, w) ((T.contMDiff_self i ((t, w) + c)).mdifferentiableAt
    (by simp)).hasMFDerivAt h2.hasMFDerivAt
  rw [h1, show (t, w) + c = (t + k * (2 * Real.pi), w) by simp [c]] at h3
  exact (congrArg (fun D : ℝ × ℂ →L[ℝ] Space3 => D u) h3.mfderiv).symm

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y] {B : BandedPlane e Y}
  {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ} {φ : P → Y}

/-- The Liouville form is positive along the tubes near the binding. -/
theorem BandedPlane.IsLiouville.exists_pos_tube (hlam : B.IsLiouville lam)
    (hB : IsSupportingOpenBook.IsOpenBook o L π) (hT : T.PreservesOrientation o)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ))
    (hj : ContMDiff (𝓡∂ 2) (𝓡 3) ∞ j) (hji : Injective j)
    (hj' : ∀ p, Injective (mfderiv (𝓡∂ 2) (𝓡 3) j p))
    (hjr : range j = (⋃ i, range (L i)) ∪ {x | π x = -1})
    (hjl : ∀ {E H Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
      {J : ModelWithCorners ℝ E H} [TopologicalSpace Z] [ChartedSpace H Z] {g : Z → P}
      {s : Set Z}, ContMDiffOn J (𝓡 3) ∞ (j ∘ g) s → ContMDiffOn J (𝓡∂ 2) ∞ g s)
    (hφ : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ φ) (hφ0 : ∀ p, 0 ≤ B.height (φ p))
    (hφb : ∀ p, B.height (φ p) = 0 ↔ j p ∈ ⋃ i, range (L i))
    (hφp : ∀ p, j p ∉ ⋃ i, range (L i) → ∀ (a b : TangentSpace (𝓡∂ 2) p)
      (c : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) (j p))),
      c.orientation = o.toFun (j p) → frame c 0 = mfderiv (𝓡∂ 2) (𝓡 3) j p a →
      frame c 1 = mfderiv (𝓡∂ 2) (𝓡 3) j p b →
      0 < (conj (π (j p)) * dC π (j p) (frame c 2)).im → 0 < Manifold.extDeriv (𝓡 2) lam (φ p)
        ![mfderiv (𝓡∂ 2) (𝓡 2) φ p a, mfderiv (𝓡∂ 2) (𝓡 2) φ p b])
    (hφn : ∀ p, ∀ a b : TangentSpace (𝓡∂ 2) p, LinearIndependent ℝ ![a, b] →
      Manifold.extDeriv (𝓡 2) lam (φ p)
        ![mfderiv (𝓡∂ 2) (𝓡 2) φ p a, mfderiv (𝓡∂ 2) (𝓡 2) φ p b] ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ i (t r : ℝ), 0 ≤ r → r ≤ ρ → ∀ p, j p = T i (t, -(r : ℂ)) →
      ∀ a : TangentSpace (𝓡∂ 2) p, mfderiv (𝓡∂ 2) (𝓡 3) j p a =
        (show Space3 from mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, -(r : ℂ)) ((1 : ℝ), (0 : ℂ))) →
        0 < lam (φ p) ![mfderiv (𝓡∂ 2) (𝓡 2) φ p a] := by
  suffices h : ∀ i, ∀ᶠ r : ℝ in 𝓝[≥] 0, ∀ t : ℝ, ∀ p, j p = T i (t, -(r : ℂ)) →
      ∀ a : TangentSpace (𝓡∂ 2) p, mfderiv (𝓡∂ 2) (𝓡 3) j p a =
        (show Space3 from mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, -(r : ℂ)) ((1 : ℝ), (0 : ℂ))) →
        0 < lam (φ p) ![mfderiv (𝓡∂ 2) (𝓡 2) φ p a] by
    obtain ⟨ρ, hρ, h1⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 (eventually_all.2 h)
    exact ⟨ρ, hρ, fun i t r hr hr' => h1 ⟨hr, hr'⟩ i t⟩
  intro i
  obtain ⟨κ, hκ, hjκ, hdκ⟩ := exists_halfPlane_page hπ hj hjr hjl i
  have hσ : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ (φ ∘ κ) := hφ.comp hκ
  have hdσ : ∀ x (u : EuclideanSpace ℝ (Fin 2)), mfderiv (𝓡∂ 2) (𝓡 2) (φ ∘ κ) x u =
      mfderiv (𝓡∂ 2) (𝓡 2) φ (κ x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) κ x u) := fun x u =>
    mfderiv_comp_apply x ((hφ _).mdifferentiableAt (by simp)) ((hκ x).mdifferentiableAt (by simp)) u
  let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  -- off the binding the half plane is positive
  have hpos : ∀ x : EuclideanHalfSpace 2, 0 < x.1 0 → x.1 0 ≤ 1 →
      0 < Manifold.extDeriv (𝓡 2) lam (φ (κ x))
        ![mfderiv (𝓡∂ 2) (𝓡 2) (φ ∘ κ) x u, mfderiv (𝓡∂ 2) (𝓡 2) (φ ∘ κ) x v] := by
    intro x h0 h1
    have hw : -(x.1 0 : ℂ) ≠ 0 := neg_ne_zero.2 (Complex.ofReal_ne_zero.2 h0.ne')
    obtain ⟨b, hb, hbe⟩ := exists_tube_frame hT i (x.1 1, -(x.1 0 : ℂ)) hw
    obtain ⟨X, -, hX, hXπ⟩ := exists_turningField hB.1 hπ
    have hnot := notMem_iUnion_range_of_ne_zero T i (x.1 1) hw
    rw [← hjκ x] at hnot
    have h2 := hφp (κ x) hnot (mfderiv (𝓡∂ 2) (𝓡∂ 2) κ x u)
      (x.1 0 • mfderiv (𝓡∂ 2) (𝓡∂ 2) κ x v) b ?_ ?_ ?_ ?_
    · rw [map_smul, ← hdσ, ← hdσ] at h2
      generalize mfderiv (𝓡∂ 2) (𝓡 2) (φ ∘ κ) x u = a, mfderiv (𝓡∂ 2) (𝓡 2) (φ ∘ κ) x v = b at h2 ⊢
      have h3 := (Manifold.extDeriv (𝓡 2) lam (φ (κ x))).toMultilinearMap.map_update_smul
        ![a, 0] 1 (x.1 0) b
      have h4 : ∀ c, Function.update ![a, 0] 1 c = ![a, c] := fun c =>
        funext fun k => by fin_cases k <;> rfl
      rw [h4, h4] at h3
      exact (mul_pos_iff_of_pos_left h0).1 (h2.trans_eq h3)
    · exact hb.trans (congrArg (fun y => (show Orientation ℝ Space3 _ from o.toFun y))
        (hjκ x).symm)
    · refine (congrFun hbe 0).trans (Eq.trans ?_ (hdκ x _).symm)
      simp [u]
    · refine (congrFun hbe 1).trans (Eq.trans ?_ (map_smul _ _ _).symm)
      refine Eq.trans ?_ (congrArg (fun u : Space3 => x.1 0 • u) (hdκ x _).symm)
      refine Eq.trans ?_ (map_smul _ _ _)
      have h3 : ((0 : ℝ), -(x.1 0 : ℂ)) = x.1 0 • (v 1, -(v 0 : ℂ)) := by simp [v]
      exact congrArg (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (x.1 1, -(x.1 0 : ℂ))) h3
    · have h3 := turningVelocity_eq T i (x.1 1, -(x.1 0 : ℂ))
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h3
      have h4 : frame b 2 = X (j (κ x)) := by
        refine (congrFun hbe 2).trans (h3.symm.trans ((hX i _ ?_).symm.trans ?_))
        · simpa [abs_of_pos h0] using h1
        · exact congrArg (fun y => (show Space3 from X y)) (hjκ x).symm
      have h5 : conj (π (j (κ x))) * dC π (j (κ x)) (X (j (κ x))) = Complex.I := by
        refine (congrArg (conj (π (j (κ x))) * ·) (hXπ _ hnot)).trans ?_
        rw [mul_left_comm, Complex.conj_mul', (hB.1 _ hnot).2.1]
        simp
      refine one_pos.trans_eq (Eq.trans ?_ (congrArg (fun a : TangentSpace (𝓡 3) (j (κ x)) =>
        (conj (π (j (κ x))) * dC π (j (κ x)) a).im) h4).symm)
      rw [h5, Complex.I_im]
  -- so the form is positive on the binding
  have hbd : ∀ x : EuclideanHalfSpace 2, x.1 0 = 0 →
      0 < lam (φ (κ x)) ![mfderiv (𝓡∂ 2) (𝓡 2) (φ ∘ κ) x u] := by
    intro x hx
    refine hlam.apply_pos_halfPlane hσ (fun x => hφ0 _) (by simp [u]) (by simp [v]) hpos hx
      ((hφb _).2 ?_) ?_
    · rw [hjκ, hx, Complex.ofReal_zero, neg_zero, T.core]
      exact mem_iUnion.2 ⟨i, mem_range_self _⟩
    · rw [hdσ, hdσ]
      refine hφn (κ x) _ _ (LinearIndependent.pair_iff.2 fun s t h => ?_)
      let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        mfderiv (𝓡∂ 2) (𝓡∂ 2) κ x
      have h1 : D (s • u + t • v) = 0 := by
        rw [map_add, map_smul, map_smul]
        exact h
      have h3 : ((s, -(t : ℂ)) : ℝ × ℂ) = 0 := by
        refine Eq.trans (by simp [u, v]) ((injective_iff_map_eq_zero _).1
          (T.mfderiv_self_injective i _) _ ((hdκ x (s • u + t • v)).symm.trans ?_))
        exact (congrArg (mfderiv (𝓡∂ 2) (𝓡 3) j (κ x)) h1).trans (map_zero _)
      exact ⟨congrArg Prod.fst h3, by simpa using congrArg Prod.snd h3⟩
  -- and near it
  let c : ℝ → ℝ → EuclideanHalfSpace 2 := fun r t => ⟨!₂[max r 0, t], le_max_right _ _⟩
  have hc : Continuous fun p : ℝ × ℝ => c p.1 p.2 := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have hf := (continuous_halfPlane_apply hlam.isSmoothForm hσ ![u]).comp hc
  have hev : ∀ᶠ r : ℝ in 𝓝 0, ∀ t ∈ Icc 0 (2 * Real.pi),
      0 < lam (φ (κ (c r t))) fun k => mfderiv (𝓡∂ 2) (𝓡 2) (φ ∘ κ) (c r t) (![u] k) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    refine hf.continuousAt.eventually (lt_mem_nhds ((hbd (c 0 t) (max_self 0)).trans_eq ?_))
    exact congrArg _ (funext fun k => by fin_cases k; rfl)
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with r hr hr0 t p hp a ha
  obtain ⟨k, t', ht', rfl⟩ : ∃ k : ℤ, ∃ t' ∈ Icc 0 (2 * Real.pi), t' + k * (2 * Real.pi) = t :=
    ⟨toIcoDiv Real.two_pi_pos 0 t, toIcoMod Real.two_pi_pos 0 t,
      Ico_subset_Icc_self (by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 t), by
        simp [← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul]⟩
  have hct : ((c r t').1 1, -((c r t').1 0 : ℂ)) = (t', -(r : ℂ)) := by
    simp [c, max_eq_left (mem_Ici.1 hr0)]
  obtain rfl : p = κ (c r t') := hji <| by
    rw [hp, hjκ, hct, T.apply_eq_iff]
    exact ⟨rfl, rfl, k, by ring⟩
  obtain rfl : a = mfderiv (𝓡∂ 2) (𝓡∂ 2) κ (c r t') u := hj' _ <| by
    refine ha.trans ((mfderiv_tube_add_int_mul T i k t' _ _).trans
      (Eq.trans ?_ (hdκ _ _).symm))
    exact congrArg₂ (fun q u : ℝ × ℂ => (show Space3 from mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) q u))
      hct.symm (by simp [u])
  rw [← hdσ]
  exact (hr t' ht').trans_eq (congrArg _ (funext fun k => by fin_cases k; rfl))

end ContactClass
