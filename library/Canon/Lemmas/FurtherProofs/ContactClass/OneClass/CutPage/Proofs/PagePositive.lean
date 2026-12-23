/-
Coordinates of a page that keep its orientation.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.BindingSurgery.ForwardField
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.StripOrientation
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.ExplicitPage

/-!
# Coordinates of a page that keep its orientation

Coordinates of a page in a disc with bands keep the orientation if they do so at one point.  They do
so in the middle of a strip that lies along a band.

## Main results

* `FurtherProofs.ContactClass.pos_of_pos`: one point decides.
* `FurtherProofs.ContactClass.IsStripBook.exists_pos`: the orientation on a strip.
-/

open Set Function Filter Module Manifold3 GaugeAnalysis.ContactExistence FarFloer.Contact
  FarFloer.Contact.BandedDisc ContactClass
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

/-- **A form that an immersion pulls back to one that is positive somewhere is positive**, on a
connected oriented surface. -/
theorem pos_of_pos {P : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]
    [IsManifold (𝓡∂ 2) ∞ P] [PreconnectedSpace P] {o : Manifold.Orientation (𝓡∂ 2) P} {Y : Type*}
    [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]
    {φ : P → Y} (hφ : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ φ)
    (hφ' : ∀ p, Injective (mfderiv (𝓡∂ 2) (𝓡 2) φ p))
    {Ω : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 2]→L[ℝ] ℝ} (hΩ : Manifold.IsSmoothForm (𝓡 2) Ω)
    (h0 : ∀ p, Ω (φ p) ≠ 0) {p₀ : P}
    {A₀ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡∂ 2) p₀)}
    (hA₀ : A₀.orientation = o.toFun p₀)
    (hpos : 0 < Ω (φ p₀) fun i => mfderiv (𝓡∂ 2) (𝓡 2) φ p₀
      (A₀ (finCongr finrank_euclideanSpace_fin.symm i))) (p : P)
    (A : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡∂ 2) p))
    (hA : A.orientation = o.toFun p) :
    0 < Ω (φ p) fun i => mfderiv (𝓡∂ 2) (𝓡 2) φ p
      (A (finCongr finrank_euclideanSpace_fin.symm i)) := by
  set α := Manifold.pullback (𝓡∂ 2) (𝓡 2) φ Ω with hα
  have hα0 : ∀ x, α x ≠ 0 := fun x h => h0 x <| by
    have hs : Surjective (mfderiv (𝓡∂ 2) (𝓡 2) φ x) :=
      (LinearMap.injective_iff_surjective (f := (show EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2) from mfderiv (𝓡∂ 2) (𝓡 2) φ x).toLinearMap)).1 (hφ' x)
    ext v
    choose w hw using fun i => hs (v i)
    obtain rfl := funext hw
    exact DFunLike.congr_fun h w
  let o' := Manifold.Orientation.ofForm (𝓡∂ 2) finrank_euclideanSpace_fin.symm α
    (hΩ.pullback hφ).continuousInCharts hα0
  have key : ∀ (x : P) (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
      (TangentSpace (𝓡∂ 2) x)), b.orientation = o'.toFun x ↔ 0 < Ω (φ x) fun i =>
        mfderiv (𝓡∂ 2) (𝓡 2) φ x (b (finCongr finrank_euclideanSpace_fin.symm i)) := fun x b =>
    Basis.orientation_eq_rayOfNeZero_iff _ _ _
  rcases Manifold.Orientation.eq_or_eq_neg o o' with h | h
  · exact (key p A).1 (h ▸ hA)
  · have h1 := (key p₀ A₀).2 hpos
    rw [hA₀, h] at h1
    exact absurd h1.symm (Ray.ne_neg_self _)

/-- The rectangle across a band keeps the orientation. -/
theorem pos_fderiv_stripCoord {d : ℕ} (hd : 0 < d) :
    0 < (fderiv ℝ (stripCoord d) (1 / 2, 0) (1, 0)).re *
      (fderiv ℝ (stripCoord d) (1 / 2, 0) (0, 1)).im -
      (fderiv ℝ (stripCoord d) (1 / 2, 0) (1, 0)).im *
        (fderiv ℝ (stripCoord d) (1 / 2, 0) (0, 1)).re := by
  have h : HasFDerivAt (stripCoord d) _ ((1 / 2 : ℝ), (0 : ℝ)) :=
    ((contDiffAt_stripCoord d (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have him : ∀ w, (fderiv ℝ (stripCoord d) (1 / 2, 0) w).im = w.2 / 4 := fun w => by
    have h1 := DFunLike.congr_fun ((Complex.imCLM.hasFDerivAt.comp _ h).unique
      (((4 : ℝ)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.congr_of_eventuallyEq
        (Eventually.of_forall fun p => by simp [stripCoord, div_eq_inv_mul]))) w
    simpa [div_eq_inv_mul] using h1
  have hre : (fderiv ℝ (stripCoord d) (1 / 2, 0) (1, 0)).re = 2 * halfWidth d 0 := by
    have h2 : HasDerivAt (fun s : ℝ => ((s, 0) : ℝ × ℝ)) (1, 0) (1 / 2) :=
      (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
    have h3 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (1 / 2 : ℝ)
      (h.comp_hasDerivAt (1 / 2 : ℝ) h2)
    have h4 : HasDerivAt (fun s : ℝ => (2 * s - 1) * halfWidth d (0 / 4)) (2 * halfWidth d 0)
        (1 / 2) := by
      simpa using (((hasDerivAt_id (1 / 2 : ℝ)).const_mul 2).sub_const 1).mul_const (halfWidth d 0)
    exact h3.unique h4
  rw [him, him, hre]
  have := halfWidth_pos hd 0
  simpa

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {n d : ℕ} {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L}
  {π : M → ℂ} {δ : ℝ} {F : Fin d → ℝ × ℝ → M}

/-- A positive triple is a positive frame. -/
theorem IsPositiveTriple.exists_basis {x : M} {u v w : TangentSpace (𝓡 3) x}
    (h : IsPositiveTriple o x u v w) :
    ∃ c : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) x),
      c.orientation = o.toFun x ∧ frame c = ![u, v, w] := by
  obtain ⟨b, hb, hpos⟩ := h
  obtain ⟨hli, hsp⟩ := b.is_basis_iff_det.2 hpos.ne'.isUnit
  let c := (Basis.mk hli hsp.ge).reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)
  have hc : frame c = ![u, v, w] := funext fun i => by simp [frame, c]
  refine ⟨c, ?_, hc⟩
  rw [← hb, eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_reindex]
  exact lt_of_lt_of_eq hpos (congrArg b.det hc.symm)

/-- **Coordinates in which a strip lies along a band keep the orientation of the page** in the
middle of the strip. -/
theorem IsStripBook.exists_pos [T2Space M] [CompactSpace M] (h : IsStripBook o T π δ F) (i : Fin d)
    {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]
    [IsManifold (𝓡∂ 2) ∞ P] {j : P → M} (hjs : ContMDiff (𝓡∂ 2) (𝓡 3) ∞ j)
    (hjr : range j = (⋃ i, range (L i)) ∪ {q | π q = -1})
    (hjl : ∀ {E H Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
      {J : ModelWithCorners ℝ E H} [TopologicalSpace Z] [ChartedSpace H Z] {g : Z → P} {s : Set Z},
      ContMDiffOn J (𝓡 3) ∞ (j ∘ g) s → ContMDiffOn J (𝓡∂ 2) ∞ g s)
    {oP : Manifold.Orientation (𝓡∂ 2) P}
    (hoP : ∀ p, j p ∉ ⋃ i, range (L i) → ∀ (A : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
        (TangentSpace (𝓡∂ 2) p)) (c : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) (j p))),
      c.orientation = o.toFun (j p) →
      frame c 0 = mfderiv (𝓡∂ 2) (𝓡 3) j p (A (finCongr finrank_euclideanSpace_fin.symm 0)) →
      frame c 1 = mfderiv (𝓡∂ 2) (𝓡 3) j p (A (finCongr finrank_euclideanSpace_fin.symm 1)) →
      0 < (conj (π (j p)) * dC π (j p) (frame c 2)).im → A.orientation = oP.toFun p)
    {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y] {B : BandedPlane e Y}
    {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ} (hlam : B.IsLiouville lam) {φ : P → Y}
    (hφ : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ φ)
    (hφF : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-(3 / 4) : ℝ) (3 / 4), ∀ p, j p = F i q →
      φ p = B.strip i (stripCoord d q)) :
    ∃ (p : P) (A : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡∂ 2) p)),
      A.orientation = oP.toFun p ∧ 0 < Manifold.extDeriv (𝓡 2) lam (φ p) fun i =>
        mfderiv (𝓡∂ 2) (𝓡 2) φ p (A (finCongr finrank_euclideanSpace_fin.symm i)) := by
  have hS := h.isStripSystem
  set O : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo (-(3 / 4)) (3 / 4) with hO
  have hOo : IsOpen O := isOpen_Ioo.prod isOpen_Ioo
  have hO1 : O ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := prod_mono_right (Ioo_subset_Ioo (by norm_num)
    (by norm_num))
  have hq₀ : ((1 / 2 : ℝ), (0 : ℝ)) ∈ O := by constructor <;> norm_num
  have hpage : ∀ q ∈ O, π (F i q) = -1 ∧ F i q ∉ ⋃ j, range (L j) := fun q hq =>
    hS.mem_page i q ⟨(hO1 hq).1, Ioo_subset_Icc_self (hO1 hq).2⟩
  have hr : ∀ q ∈ O, F i q ∈ range j := fun q hq => hjr.superset (Or.inr (hpage q hq).1)
  have : Nonempty P := ⟨(hr _ hq₀).choose⟩
  let g : ℝ × ℝ → P := fun q => invFun j (F i q)
  have hg : ∀ q ∈ O, j (g q) = F i q := fun q hq => invFun_eq (hr q hq)
  have hgs : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ g (1 / 2, 0) :=
    (hjl (((hS.contMDiffOn i).mono hO1).congr hg)).contMDiffAt (hOo.mem_nhds hq₀)
  have hj : ∀ w, mfderiv (𝓡∂ 2) (𝓡 3) j (g (1 / 2, 0))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) g (1 / 2, 0) w) =
        (show Space3 from mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (F i) (1 / 2, 0) w) := fun w => by
    have h1 : j ∘ g =ᶠ[𝓝 (1 / 2, 0)] F i := eventually_of_mem (hOo.mem_nhds hq₀) hg
    rw [← mfderiv_comp_apply _ (hjs.mdifferentiableAt (by simp)) (hgs.mdifferentiableAt (by simp)),
      h1.mfderiv_eq]
    rfl
  have hφg : φ ∘ g =ᶠ[𝓝 (1 / 2, 0)] B.strip i ∘ stripCoord d :=
    eventually_of_mem (hOo.mem_nhds hq₀) fun q hq => hφF q ⟨Ioo_subset_Icc_self hq.1,
      Ioo_subset_Icc_self hq.2⟩ _ (hg q hq)
  have hd : 0 < d := Fin.pos i
  have hsc : DifferentiableAt ℝ (stripCoord d) (1 / 2, 0) :=
    (contDiffAt_stripCoord d (by norm_num)).differentiableAt (by simp)
  have hband := stripCoord_mem hd (p := (1 / 2, 0)) (by constructor <;> norm_num) (by norm_num)
  have hφw : ∀ w, mfderiv (𝓡∂ 2) (𝓡 2) φ (g (1 / 2, 0))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) g (1 / 2, 0) w) =
        (show EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (B.strip i)
          (stripCoord d (1 / 2, 0)) (fderiv ℝ (stripCoord d) (1 / 2, 0) w)) := fun w => by
    have h1 := (hφ.mdifferentiableAt (x := g (1 / 2, 0)) (by simp)).hasMFDerivAt.comp _
      (hgs.mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 := ((B.isLocalDiffeomorphAt_strip i _ hband.1).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp _ hsc.hasFDerivAt.hasMFDerivAt
    exact DFunLike.congr_fun (hasMFDerivAt_unique h1 (h2.congr_of_eventuallyEq hφg)) w
  have hx := hpage _ hq₀
  obtain ⟨v, hv⟩ : ∃ v, 0 < (conj (π (F i (1 / 2, 0))) * dC π (F i (1 / 2, 0)) v).im := by
    obtain ⟨l, hl⟩ := exists_linear_im_conj (I := 𝓡 3) π (F i (1 / 2, 0))
    obtain ⟨v, hv⟩ : ∃ v, l v ≠ 0 := by
      by_contra! h0
      exact (h.isOpenBook.1 _ hx.2).2.2 (ContinuousLinearMap.ext fun v =>
        dC_eq_zero_of_im_eq_zero h.isOpenBook hx.2 ((hl v).trans (h0 v)))
    rcases hv.lt_or_gt with h1 | h1
    · exact ⟨-v, (neg_pos.2 h1).trans_eq ((map_neg l v).symm.trans (hl (-v)).symm)⟩
    · exact ⟨v, h1.trans_eq (hl v).symm⟩
  have key : ∀ x, x = j (g (1 / 2, 0)) → ∀ u w v : TangentSpace (𝓡 3) x,
      IsPositiveTriple o x u w v → 0 < (conj (π x) * dC π x v).im → ∀ a b,
      u = (show Space3 from mfderiv (𝓡∂ 2) (𝓡 3) j (g (1 / 2, 0)) a) →
      w = (show Space3 from mfderiv (𝓡∂ 2) (𝓡 3) j (g (1 / 2, 0)) b) →
      ∃ A : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡∂ 2) _),
        A.orientation = oP.toFun (g (1 / 2, 0)) ∧
        A (finCongr finrank_euclideanSpace_fin.symm 0) = a ∧
        A (finCongr finrank_euclideanSpace_fin.symm 1) = b := by
    rintro _ rfl u w v h1 h2 a b rfl rfl
    obtain ⟨c, hc, hc'⟩ := h1.exists_basis
    have h3 := congrFun hc'
    obtain ⟨A, rfl, rfl⟩ := exists_basis_apply (linearIndependent_of_frame c
      (f := (mfderiv (𝓡∂ 2) (𝓡 3) j (g (1 / 2, 0))).toLinearMap) (h3 0) (h3 1))
    exact ⟨A, hoP _ (hg _ hq₀ ▸ hx.2) A c hc (h3 0) (h3 1) (by rw [h3]; exact h2), rfl, rfl⟩
  obtain ⟨A, hA, hA0, hA1⟩ := key _ (hg _ hq₀).symm _ _ v (h.isPositiveTriple i (hO1 hq₀) hv) hv _ _
    (hj (1, 0)).symm (hj (0, 1)).symm
  refine ⟨_, A, hA, ?_⟩
  have key' : ∀ y, y = B.strip i (stripCoord d (1 / 2, 0)) → ∀ a b : EuclideanSpace ℝ (Fin 2),
      a = (show EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (B.strip i)
        (stripCoord d (1 / 2, 0)) (fderiv ℝ (stripCoord d) (1 / 2, 0) (1, 0))) →
      b = (show EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (B.strip i)
        (stripCoord d (1 / 2, 0)) (fderiv ℝ (stripCoord d) (1 / 2, 0) (0, 1))) →
      0 < Manifold.extDeriv (𝓡 2) lam y ![a, b] := by
    rintro _ rfl _ _ rfl rfl
    exact (pos_fderiv_stripCoord hd).trans_eq (hlam.extDeriv_strip i hband.1
      (by simp [stripCoord]; norm_num) _ _).symm
  refine (key' _ hφg.self_of_nhds _ _ (hφw (1, 0)) (hφw (0, 1))).trans_eq
    (congrArg (Manifold.extDeriv (𝓡 2) lam (φ (g (1 / 2, 0)))) (funext fun k => ?_))
  fin_cases k
  · exact congrArg (mfderiv (𝓡∂ 2) (𝓡 2) φ (g (1 / 2, 0))) hA0.symm
  · exact congrArg (mfderiv (𝓡∂ 2) (𝓡 2) φ (g (1 / 2, 0))) hA1.symm

end FurtherProofs.ContactClass
