/-
A variation is exact exactly when its periods are coboundaries on all loops.
-/
import Canon.Lemmas.Covering.Existence
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.Periods
import Canon.Lemmas.Gauge.AdjointDeriv
import Canon.Lemmas.Gauge.PrincipalDivision

/-!
# Exact variations and their periods

At a connection with horizontal sections a function `ξ` on the total space that is equivariant
exhibits a variation as exact as soon as its compositions with the horizontal sections are
primitives of the variation.  Hence a variation is exact exactly when its periods on the loops at
every point are coboundaries for the adjoint of the transport.

## Main results

* `ChernSimons.SurfaceBundle.IsHorizontalSection.exists_split`: the group coordinate over a
  horizontal section and the resulting splitting of the tangent vectors.
* `ChernSimons.SurfaceBundle.IsHorizontalSection.apply_eq_exact`,
  `ChernSimons.SurfaceBundle.isExactVariation_of_primitives`: the criterion for exactness.
* `ChernSimons.SurfaceBundle.IsPeriods.isExactVariation_iff`: exactness in terms of the periods.
-/

open Bundle MulOpposite Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.SurfaceBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] {P : SurfaceBundle I G} {A : P.Connection} {a : P.Variation}
  {U : Set P.surface.carrier} {s q : P.surface.carrier → P.bundle.E}
  {τ : PathTransport P.surface.carrier G}
  {z : ∀ ⦃x y : P.surface.carrier⦄, Path x y → E}

omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] in
/-- Near every point of a horizontal section the total space has a smooth group coordinate over
it, and a tangent vector is a translate of a velocity of the section plus a vertical vector. -/
theorem IsHorizontalSection.exists_split (hs : P.IsHorizontalSection A U s)
    {x : P.surface.carrier} (hx : x ∈ U) :
    ∃ (W : Set P.surface.carrier) (k : P.bundle.E → G), IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      ContMDiffOn P.IQ I ∞ k (P.bundle.proj ⁻¹' W) ∧
      (∀ p, P.bundle.proj p ∈ W → op (k p) • s (P.bundle.proj p) = p) ∧
      ∀ p, P.bundle.proj p ∈ W → ∀ w : TangentSpace P.IQ p, ∃ η : GroupLieAlgebra I G,
        (w : P.EQ) =
          @id P.EQ (mfderiv P.IQ P.IQ (fun p' : P.bundle.E => op (k p) • p') (s (P.bundle.proj p))
            (mfderiv (𝓡 2) P.IQ s (P.bundle.proj p)
              (mfderiv P.IQ (𝓡 2) P.bundle.proj p w))) +
            @id P.EQ (mfderiv I P.IQ (fun g : G => op g • p) 1 η) := by
  obtain ⟨e, hxe, he, hesm, -⟩ := P.isSmooth.exists_trivialization x
  have hπ : ContMDiff P.IQ (𝓡 2) ∞ P.bundle.proj := P.isSmooth.contMDiff_proj
  set W := U ∩ e.baseSet with hW
  have hWo : IsOpen W := hs.1.inter e.open_baseSet
  have hWpre : IsOpen (P.bundle.proj ⁻¹' W) := hWo.preimage P.bundle.continuous_proj
  have hmem : ∀ p : P.bundle.E, P.bundle.proj p ∈ W →
      p ∈ e.source ∧ s (P.bundle.proj p) ∈ e.source := fun p hp =>
    ⟨e.mem_source.2 hp.2, e.mem_source.2 (by rw [hs.2.2.1 _ hp.1]; exact hp.2)⟩
  let k : P.bundle.E → G := fun p => (e (s (P.bundle.proj p))).2⁻¹ * (e p).2
  have hcoord : ∀ p, P.bundle.proj p ∈ W → op (k p) • s (P.bundle.proj p) = p := by
    intro p hp
    obtain ⟨g, hg⟩ := P.bundle.exists_smul_eq (p := s (P.bundle.proj p)) (q := p)
      (hs.2.2.1 _ hp.1)
    have h := he _ (hmem p hp).2 g
    rw [hg] at h
    show op ((e (s (P.bundle.proj p))).2⁻¹ * (e p).2) • s (P.bundle.proj p) = p
    rw [h, inv_mul_cancel_left, hg]
  have hks : ContMDiffOn P.IQ I ∞ k (P.bundle.proj ⁻¹' W) :=
    ((contMDiff_snd.comp_contMDiffOn hesm).comp
      ((hs.2.1.comp hπ.contMDiffOn (fun p hp => hp.1)) : ContMDiffOn P.IQ P.IQ ∞
        (fun p => s (P.bundle.proj p)) (P.bundle.proj ⁻¹' W))
      (fun p hp => (hmem p hp).2)).inv.mul
        ((contMDiff_snd.comp_contMDiffOn hesm).mono fun p hp => (hmem p hp).1)
  refine ⟨W, k, hWo, ⟨hx, hxe⟩, inter_subset_left, hks, hcoord, fun p hp w => ?_⟩
  have hA : ContMDiff (P.IQ.prod I) P.IQ ∞ (fun z : P.bundle.E × G => op z.2 • z.1) :=
    P.isSmooth.contMDiff_smul
  have hsd : MDifferentiableAt P.IQ P.IQ (fun p => s (P.bundle.proj p)) p :=
    ((hs.2.1.contMDiffAt (hs.1.mem_nhds hp.1)).comp p hπ.contMDiffAt).mdifferentiableAt (by simp)
  have hkd : MDifferentiableAt P.IQ I k p :=
    (hks.contMDiffAt (hWpre.mem_nhds hp)).mdifferentiableAt (by simp)
  have hev : (fun z : P.bundle.E × G => op z.2 • z.1) ∘ (fun p => (s (P.bundle.proj p), k p))
      =ᶠ[𝓝 p] id := by
    filter_upwards [hWpre.mem_nhds hp] with p' hp' using hcoord p' hp'
  have e1 := mfderiv_comp_apply_of_eq (g := fun z : P.bundle.E × G => op z.2 • z.1)
    (f := fun p => (s (P.bundle.proj p), k p)) p (hA.mdifferentiableAt (by simp))
    (hsd.prodMk hkd) rfl w
  rw [hev.mfderiv_eq, mfderiv_id, mfderiv_prodMk hsd hkd] at e1
  have e2 := mfderiv_prod_eq_add_apply (I := P.IQ) (I' := I) (I'' := P.IQ)
    (f := fun z : P.bundle.E × G => op z.2 • z.1) (p := (s (P.bundle.proj p), k p))
    (v := ((mfderiv P.IQ P.IQ (fun p => s (P.bundle.proj p)) p w : P.EQ),
      (mfderiv P.IQ I k p w : E)))
    (hA.mdifferentiableAt (by simp))
  have e3 : (mfderiv P.IQ P.IQ (fun p => s (P.bundle.proj p)) p w : P.EQ) =
      (mfderiv (𝓡 2) P.IQ s (P.bundle.proj p)
        (mfderiv P.IQ (𝓡 2) P.bundle.proj p w) : P.EQ) :=
    mfderiv_comp_apply p ((hs.2.1.contMDiffAt (hs.1.mem_nhds hp.1)).mdifferentiableAt (by simp))
      (hπ.mdifferentiableAt (by simp)) w
  refine ⟨(mfderiv I I (fun g : G => (k p)⁻¹ * g) (k p) (mfderiv P.IQ I k p w) : E), ?_⟩
  have e4 := mfderiv_comp_apply_of_eq (g := fun g : G => op g • p)
    (f := fun g : G => (k p)⁻¹ * g) (k p)
    ((P.isSmooth.contMDiff_smul.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt
      (by simp))
    ((contMDiff_mul_left (I := I) (n := ∞)).mdifferentiableAt (by simp))
    (inv_mul_cancel (k p)) (mfderiv P.IQ I k p w : E)
  rw [show ((fun g : G => op g • p) ∘ fun g : G => (k p)⁻¹ * g) =
      fun g : G => op g • s (P.bundle.proj p) from funext fun g => by
    show op ((k p)⁻¹ * g) • p = _
    conv_lhs => arg 2; rw [← hcoord p hp]
    rw [smul_smul, ← op_mul, mul_inv_cancel_left]] at e4
  rw [← e3, ← e4]
  exact e1.trans e2

omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] in
/-- The adjoint of a product inverse. -/
theorem adjoint_inv_mul_apply (g g' : G) (v : E) :
    adE I (g * g')⁻¹ v = adE I g'⁻¹ (adE I g⁻¹ v) := by
  rw [mul_inv_rev, adjoint_mul_apply]

omit [IsTopologicalGroup G] in
/-- A function on the part of the total space over a horizontal section that is equivariant and
composes with the section to a primitive of a variation exhibits the variation as exact there. -/
theorem IsHorizontalSection.apply_eq_exact (hs : P.IsHorizontalSection A U s)
    {ξ : P.bundle.E → GroupLieAlgebra I G}
    (hξ : ContMDiffOn P.IQ 𝓘(ℝ, E) ∞ (fun p => @id E (ξ p)) (P.bundle.proj ⁻¹' U))
    (heq : ∀ (g : G) p, P.bundle.proj p ∈ U → ξ (op g • p) = LieGroup.adjoint I G g⁻¹ (ξ p))
    (hf : P.IsPrimitiveAlong a U s fun y => @id E (ξ (s y))) {p : P.bundle.E}
    (hp : P.bundle.proj p ∈ U) (w : TangentSpace P.IQ p) :
    a.1 p w = @id (GroupLieAlgebra I G) (mfderiv P.IQ 𝓘(ℝ, E) (fun p => @id E (ξ p)) p w) +
      ⁅A.1 p w, ξ p⁆ := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨W, k, -, hxW, hWU, -, hcoord, hsplit⟩ := hs.exists_split hp
  obtain ⟨η, hw⟩ := hsplit p hxW w
  set b := P.bundle.proj p with hb
  let v : TangentSpace (𝓡 2) b := mfderiv P.IQ (𝓡 2) P.bundle.proj p w
  let u : TangentSpace P.IQ (s b) := mfderiv (𝓡 2) P.IQ s b v
  let u₁ : P.EQ := mfderiv P.IQ P.IQ (fun p' : P.bundle.E => op (k p) • p') (s b) u
  let u₂ : P.EQ := mfderiv I P.IQ (fun g : G => op g • p) 1 η
  let F : P.EQ →L[ℝ] E := mfderiv P.IQ 𝓘(ℝ, E) (fun p' => @id E (ξ p')) p
  let LA : P.EQ →L[ℝ] E := A.1 p
  let La : P.EQ →L[ℝ] E := a.1 p
  have hR : MDifferentiable P.IQ P.IQ (fun p' : P.bundle.E => op (k p) • p') :=
    (P.isSmooth.contMDiff_smul.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable
      (by simp)
  have hξd : ∀ p', P.bundle.proj p' ∈ U →
      MDifferentiableAt P.IQ 𝓘(ℝ, E) (fun p' => @id E (ξ p')) p' := fun p' hp' =>
    (hξ.contMDiffAt ((hs.1.preimage P.bundle.continuous_proj).mem_nhds hp')).mdifferentiableAt
      (by simp)
  have hsb : P.bundle.proj (s b) ∈ U := by rw [hs.2.2.1 b hp]; exact hp
  -- the variation
  have a1 : La u₁ = adE I (k p)⁻¹ (a.1 (s b) u : E) :=
    (congrArg (fun p' => (a.1 p' : P.EQ →L[ℝ] E) u₁) (hcoord p hxW).symm).trans
      (variation_equivariant a (k p) (s b) u)
  have a2 : La u₂ = 0 := variation_vertical a p η
  -- the connection
  have A1 : LA u₁ = 0 :=
    (congrArg (fun p' => (A.1 p' : P.EQ →L[ℝ] E) u₁) (hcoord p hxW).symm).trans
      ((A.2.equivariant (k p) (s b) u).trans
        ((congrArg _ (hs.2.2.2 b hp v)).trans (map_zero (LieGroup.adjoint I G (k p)⁻¹))))
  have A2 : LA u₂ = η := A.2.vertical p η
  -- the derivative of the function
  have F1 : F u₁ = adE I (k p)⁻¹ (a.1 (s b) u : E) := by
    have h1 : (mfderiv P.IQ 𝓘(ℝ, E) (fun p' => @id E (ξ p')) (s b) u : E) =
        (a.1 (s b) u : E) := by
      refine Eq.trans ?_ (hf.2 b hp v)
      exact (mfderiv_comp_apply b (hξd (s b) hsb)
        ((hs.2.1.contMDiffAt (hs.1.mem_nhds hp)).mdifferentiableAt (by simp)) v).symm
    have e := mfderiv_comp_apply_of_eq (g := fun p' => @id E (ξ p'))
      (f := fun p' : P.bundle.E => op (k p) • p') (s b) (hξd p hp) (hR (s b)) (hcoord p hxW) u
    have hc : (fun p' => @id E (ξ p')) ∘ (fun p' : P.bundle.E => op (k p) • p') =ᶠ[𝓝 (s b)]
        (adE I (k p)⁻¹) ∘ fun p' => @id E (ξ p') := by
      filter_upwards [(hs.1.preimage P.bundle.continuous_proj).mem_nhds hsb] with p' hp'
      exact heq (k p) p' hp'
    rw [hc.mfderiv_eq] at e
    have e' := mfderiv_comp_apply (g := (adE I (k p)⁻¹ : E →L[ℝ] E))
      (f := fun p' => @id E (ξ p')) (s b)
      (ContinuousLinearMap.differentiableAt _).mdifferentiableAt (hξd (s b) hsb) u
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at e'
    exact e.symm.trans (e'.trans (congrArg (adE I (k p)⁻¹) h1))
  have F2 : F u₂ = @id E (-(⁅η, ξ p⁆ : GroupLieAlgebra I G)) := by
    have e := mfderiv_comp_apply_of_eq (g := fun p' => @id E (ξ p'))
      (f := fun g : G => op g • p) 1 (hξd p hp)
      ((P.isSmooth.contMDiff_smul.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt
        (by simp)) (by simp) η
    have hc : (fun p' => @id E (ξ p')) ∘ (fun g : G => op g • p) =
        fun g : G => @id E (LieGroup.adjoint I G g⁻¹ (ξ p)) := funext fun g => heq g p hp
    rw [hc] at e
    exact e.symm.trans (LieGroup.mfderiv_adjoint_inv_apply I η (ξ p))
  have hadd : ∀ L : P.EQ →L[ℝ] E, L w = L u₁ + L u₂ := fun L =>
    (congrArg L hw).trans (map_add L u₁ u₂)
  have hA : A.1 p w = η :=
    (hadd LA).trans (((congrArg₂ (· + ·) A1 A2)).trans (zero_add _))
  show La w = F w + @id E (⁅A.1 p w, ξ p⁆ : GroupLieAlgebra I G)
  rw [hadd La, hadd F, a1, a2, F1, F2, hA, add_zero]
  exact (neg_add_cancel_right (adE I (k p)⁻¹ (a.1 (s b) u : E))
    (@id E (⁅η, ξ p⁆ : GroupLieAlgebra I G))).symm

omit [IsTopologicalGroup G] in
/-- An equivariant function whose compositions with horizontal sections are primitives of a
variation exhibits it as exact. -/
theorem isExactVariation_of_primitives (ξ : P.bundle.E → GroupLieAlgebra I G)
    (hξ : ContMDiff P.IQ 𝓘(ℝ, E) ∞ fun p => @id E (ξ p))
    (heq : ∀ (g : G) p, ξ (op g • p) = LieGroup.adjoint I G g⁻¹ (ξ p))
    (hloc : ∀ x, ∃ U s, x ∈ U ∧ P.IsHorizontalSection A U s ∧
      P.IsPrimitiveAlong a U s fun y => @id E (ξ (s y))) :
    P.IsExactVariation A a := by
  refine ⟨ξ, hξ, heq, fun p w => ?_⟩
  obtain ⟨U, s, hxU, hs, hf⟩ := hloc (P.bundle.proj p)
  exact hs.apply_eq_exact hξ.contMDiffOn (fun g p' _ => heq g p') hf hxU w

omit [IsTopologicalGroup G] in
/-- The periods are coboundaries on all loops exactly when the variation is exact. -/
theorem IsPeriods.isExactVariation_iff (hz : P.IsPeriods A a q τ z)
    (hq : ∀ x, P.bundle.proj (q x) = x) (hτ : P.IsFlatTransport A q τ)
    (hloc : ∀ x, ∃ U s f, x ∈ U ∧ P.IsHorizontalSection A U s ∧ P.IsPrimitiveAlong a U s f) :
    P.IsExactVariation A a ↔
      ∀ x, ∃ v : E, ∀ p : Path x x, z p = adE I (τ.toFun p) v - v := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  constructor
  · rintro ⟨ξ, hξ, heq, hd⟩ x
    refine ⟨ξ (q x), fun p => hz.eq_of_forall_nhds
      (w := fun b c p => adE I (τ.toFun p) (@id E (ξ (q c))) - @id E (ξ (q b)))
          (fun b c p p' hp => by
        rw [τ.map_homotopic hp]) (fun b c d p p' => by
        rw [τ.map_trans, adjoint_mul_apply, map_sub]; abel) (fun y => ?_) p⟩
    obtain ⟨U, s, -, hyU, hs, -⟩ := hloc y
    obtain ⟨g, hg⟩ := exists_coord hq hs.2.2.1
    refine ⟨U, hs.1.mem_nhds hyU, fun b c δ hδ => ?_⟩
    have hb : b ∈ U := by simpa using hδ 0
    have hc : c ∈ U := by simpa using hδ 1
    have hprim : P.IsPrimitiveAlong a U s fun y => @id E (ξ (s y)) := by
      refine ⟨hξ.comp_contMDiffOn hs.2.1, fun y' hy' v => ?_⟩
      refine (mfderiv_comp_apply y' (hξ.mdifferentiableAt (by simp))
        ((hs.2.1.contMDiffAt (hs.1.mem_nhds hy')).mdifferentiableAt (by simp)) v).trans ?_
      have h := hd (s y') (mfderiv (𝓡 2) P.IQ s y' v)
      rw [hs.2.2.2 y' hy' v] at h
      exact (h.trans ((congrArg₂ (· + ·) rfl (zero_lie (ξ (s y')))).trans (add_zero _))).symm
    rw [hz.eq_sub hs hprim g hg δ hδ]
    have hs' : ∀ y' ∈ U, (@id E (ξ (s y'))) = adE I (g y')⁻¹ (@id E (ξ (q y'))) := fun y' hy' => by
      rw [← hg y' hy']
      exact heq _ _
    rw [hs' b hb, hs' c hc, map_sub, ← adjoint_mul_apply, ← adjoint_mul_apply, mul_inv_cancel,
      adjoint_one_apply, hτ hs g hg δ hδ, inv_inv]
  · intro hco
    choose v hv using hco
    let base : P.surface.carrier → P.surface.carrier := fun x =>
      (Quotient.mk (pathSetoid P.surface.carrier) x).out
    have hjoin : ∀ x, Joined (base x) x := fun x =>
      Quotient.mk_out (s := pathSetoid P.surface.carrier) x
    have hbase : ∀ b c, Joined b c → base b = base c := fun b c h =>
      congrArg Quotient.out (Quotient.sound (s := pathSetoid P.surface.carrier) h)
    let σ : P.surface.carrier → E := fun y =>
      adE I (τ.toFun (hjoin y).somePath)⁻¹ (z (hjoin y).somePath + v (base y))
    have hσ : ∀ (b c : P.surface.carrier) (p : Path b c),
        z p = adE I (τ.toFun p) (σ c) - σ b := by
      intro b c p
      have key : ∀ (x₀ x₁ : P.surface.carrier), x₀ = x₁ → ∀ (cb : Path x₀ b) (cc : Path x₁ c),
          z p = adE I (τ.toFun p) (adE I (τ.toFun cc)⁻¹ (z cc + v x₁)) -
            adE I (τ.toFun cb)⁻¹ (z cb + v x₀) := by
        rintro x₀ _ rfl cb cc
        have h := hv x₀ ((cb.trans p).trans cc.symm)
        have hzr : z (Path.refl x₀) = 0 := by
          have h0 := hz.trans (Path.refl x₀) (Path.refl x₀)
          rw [hz.homotopic ⟨(Path.Homotopy.reflTrans _)⟩, τ.map_refl, adjoint_one_apply] at h0
          exact left_eq_add.1 h0
        have hsymm : z cc + adE I (τ.toFun cc) (z cc.symm) = 0 := by
          rw [← hz.trans, ← hzr]
          exact hz.homotopic (Nonempty.map Path.Homotopy.symm ⟨Path.Homotopy.reflTransSymm cc⟩)
        have hτsymm : τ.toFun cc.symm = (τ.toFun cc)⁻¹ := eq_inv_of_mul_eq_one_right <| by
          rw [← τ.map_trans, ← τ.map_refl x₀]
          exact τ.map_homotopic
            (Nonempty.map Path.Homotopy.symm ⟨Path.Homotopy.reflTransSymm cc⟩)
        simp only [hz.trans, τ.map_trans, hτsymm] at h
        have hcs : z cc.symm = -adE I (τ.toFun cc)⁻¹ (z cc) := by
          rw [← map_neg, ← eq_neg_of_add_eq_zero_right hsymm, ← adjoint_mul_apply, inv_mul_cancel,
            adjoint_one_apply]
        rw [hcs, map_neg, adjoint_mul_apply, adjoint_mul_apply, adjoint_mul_apply] at h
        have h' := congrArg (adE I (τ.toFun cb)⁻¹) h
        simp only [map_add, map_sub, map_neg, ← adjoint_mul_apply, inv_mul_cancel,
          inv_mul_cancel_left, adjoint_one_apply] at h' ⊢
        rw [eq_sub_iff_add_eq] at h'
        rw [eq_sub_iff_add_eq]
        linear_combination (norm := abel) h'
      exact key _ _ (hbase b c ⟨p⟩) _ _
    choose κ hκ using fun p : P.bundle.E =>
      P.bundle.exists_smul_eq (p := q (P.bundle.proj p)) (q := p) (hq _)
    let ξ : P.bundle.E → GroupLieAlgebra I G := fun p => adE I (κ p)⁻¹ (σ (P.bundle.proj p))
    have hκ' : ∀ {g : G} {x} {p : P.bundle.E}, op g • q x = p → ξ p = adE I g⁻¹ (σ x) := by
      intro g x p hgp
      have hx : P.bundle.proj p = x := by rw [← hgp, P.bundle.proj_smul, hq]
      have : κ p = g := P.bundle.smul_left_injective (q x) (by
        show op (κ p) • q x = op g • q x
        rw [hgp, ← hx, hκ])
      show adE I (κ p)⁻¹ (σ (P.bundle.proj p)) = _
      rw [this, hx]
    have heq : ∀ (g : G) p, ξ (op g • p) = LieGroup.adjoint I G g⁻¹ (ξ p) := fun g p => by
      rw [hκ' (g := κ p * g) (x := P.bundle.proj p) (by rw [op_mul, mul_smul, hκ]),
        adjoint_inv_mul_apply]
      rfl
    have hlocal : ∀ x, ∃ U s f, x ∈ U ∧ P.IsHorizontalSection A U s ∧
        P.IsPrimitiveAlong a U s f ∧ ∀ y ∈ U, f y = ξ (s y) := by
      intro x
      have : LocallyPathConnectedSpace P.surface.carrier :=
        ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
      obtain ⟨U, s, f, hxU, hs, hf⟩ := hloc x
      obtain ⟨g, hg⟩ := exists_coord hq hs.2.2.1
      have hWU : pathComponentIn U x ⊆ U := pathComponentIn_subset
      have hWo : IsOpen (pathComponentIn U x) := hs.1.pathComponentIn x
      refine ⟨pathComponentIn U x, s, fun y => f y + (adE I (g x)⁻¹ (σ x) - f x),
        mem_pathComponentIn_self hxU, hs.mono hWU hWo, ⟨(hf.1.mono hWU).add contMDiffOn_const,
          fun y hy w => ?_⟩, fun y hy => ?_⟩
      · rw [← hf.2 y (hWU hy) w]
        exact congrArg (fun T : _ →L[ℝ] E => T w)
          ((((hf.1.contMDiffAt (hs.1.mem_nhds (hWU hy))).mdifferentiableAt (by simp)).hasMFDerivAt
            |>.add (hasMFDerivAt_const _ _)).mfderiv.trans (add_zero _))
      · have hj : JoinedIn U x y := hy
        set γ := hj.somePath
        have hγ : ∀ t, γ t ∈ U := hj.somePath_mem
        have h := (hz.eq_sub hs hf g hg γ hγ).symm.trans (hσ x y γ)
        rw [hτ hs g hg γ hγ, inv_inv] at h
        have h' := congrArg (adE I (g x)⁻¹) h
        simp only [map_sub, ← adjoint_mul_apply, inv_mul_cancel_left, inv_mul_cancel,
          adjoint_one_apply] at h'
        have hgoal : f y + (adE I (g x)⁻¹ (σ x) - f x) = adE I (g y)⁻¹ (σ y) := by
          linear_combination (norm := abel) h'
        exact hgoal.trans (hκ' (hg y (hWU hy))).symm
    refine isExactVariation_of_primitives ξ (fun p => ?_) heq fun x => ?_
    · obtain ⟨U, s, f, hxU, hs, hf, hfξ⟩ := hlocal (P.bundle.proj p)
      obtain ⟨W, k, hWo, hxW, hWU, hk, hcoord, -⟩ := hs.exists_split hxU
      refine ((((LieGroup.contMDiff_adjoint_apply I).comp_contMDiffOn
        (hk.inv.prodMk ((hf.1.comp P.isSmooth.contMDiff_proj.contMDiffOn
          fun p' hp' => hWU hp')))).congr fun p' hp' => ?_).contMDiffAt
        ((hWo.preimage P.bundle.continuous_proj).mem_nhds hxW))
      show @id E (ξ p') = @id E (LieGroup.adjoint I G (k p')⁻¹ (f (P.bundle.proj p')))
      rw [hfξ _ (hWU hp'), ← heq, hcoord p' hp']
    · obtain ⟨U, s, f, hxU, hs, hf, hfξ⟩ := hlocal x
      exact ⟨U, s, hxU, hs, hf.1.congr fun y hy => (hfξ y hy).symm, fun y hy w =>
        (congrArg (fun T : _ →L[ℝ] E => T w) (EventuallyEq.mfderiv_eq
          (f := f) (f₁ := fun y' => @id E (ξ (s y')))
          (eventuallyEq_of_mem (hs.1.mem_nhds hy) fun y' hy' => (hfξ y' hy').symm))).trans
            (hf.2 y hy w)⟩

end ChernSimons.SurfaceBundle
