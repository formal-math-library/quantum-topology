/-
Horizontal sections and the transport of a flat connection on a surface bundle.
-/
import Canon.Lemmas.ChernSimons.VariationFamilies
import Canon.Lemmas.Covering.TransportPatch
import Canon.Lemmas.Gauge.ConnectionPullback
import Canon.Lemmas.Manifold.MFDerivZero

/-!
# The transport of a flat connection

A horizontal section of a connection over an open set is a smooth section whose velocities the
connection kills; two of them differ by a locally constant element of the group.  With a point
`q x` chosen in every fibre, with no regularity, horizontal sections near every point therefore
patch to a path transport with values in the group: a path from `b` to `c` has value `τ` when its
horizontal lift from `q b` ends at `q c · τ⁻¹`.

## Main definitions and results

* `ChernSimons.SurfaceBundle.IsHorizontalSection`, `IsPrimitiveAlong`: horizontal sections and
  the primitives of a variation along them.
* `ChernSimons.SurfaceBundle.IsFlatTransport`: the transport of a connection.
* `ChernSimons.SurfaceBundle.exists_isFlatTransport`, `IsFlatTransport.unique`: existence and
  uniqueness.
-/

open Bundle MulOpposite Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.SurfaceBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] (P : SurfaceBundle I G)

/-- The section `s` over the open set `U` is smooth and the connection `A` kills its velocities. -/
def IsHorizontalSection (A : P.Connection) (U : Set P.surface.carrier)
    (s : P.surface.carrier → P.bundle.E) : Prop :=
  IsOpen U ∧ ContMDiffOn (𝓡 2) P.IQ ∞ s U ∧ (∀ y ∈ U, P.bundle.proj (s y) = y) ∧
    ∀ y ∈ U, ∀ v, A.1 (s y) (mfderiv (𝓡 2) P.IQ s y v) = 0

/-- The function `f` is a primitive on `U` of the pullback of the variation `a` by `s`. -/
def IsPrimitiveAlong (a : P.Variation) (U : Set P.surface.carrier)
    (s : P.surface.carrier → P.bundle.E) (f : P.surface.carrier → E) : Prop :=
  ContMDiffOn (𝓡 2) 𝓘(ℝ, E) ∞ f U ∧ ∀ y ∈ U, ∀ v,
    mfderiv (𝓡 2) 𝓘(ℝ, E) f y v = (a.1 (s y) (mfderiv (𝓡 2) P.IQ s y v) : E)

/-- The path transport `τ` is the transport of `A` read from the points `q`: where a horizontal
section is `q · g`, the inverse of `g` is a potential of `τ`. -/
def IsFlatTransport (A : P.Connection) (q : P.surface.carrier → P.bundle.E)
    (τ : PathTransport P.surface.carrier G) : Prop :=
  ∀ ⦃U : Set P.surface.carrier⦄ ⦃s : P.surface.carrier → P.bundle.E⦄,
    P.IsHorizontalSection A U s → ∀ g : P.surface.carrier → G,
      (∀ y ∈ U, op (g y) • q y = s y) → τ.IsPotentialOn U fun y => (g y)⁻¹

variable {P} {A : P.Connection} {U V : Set P.surface.carrier}
  {s s' : P.surface.carrier → P.bundle.E} {q : P.surface.carrier → P.bundle.E}

omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] in
/-- A horizontal section restricts to a smaller open set. -/
theorem IsHorizontalSection.mono (hs : P.IsHorizontalSection A U s) (hVU : V ⊆ U)
    (hV : IsOpen V) : P.IsHorizontalSection A V s :=
  ⟨hV, hs.2.1.mono hVU, fun y hy => hs.2.2.1 y (hVU hy), fun y hy => hs.2.2.2 y (hVU hy)⟩

omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- The group coordinate of a section over chosen points. -/
theorem exists_coord (hq : ∀ x, P.bundle.proj (q x) = x) (hs : ∀ y ∈ U, P.bundle.proj (s y) = y) :
    ∃ g : P.surface.carrier → G, ∀ y ∈ U, op (g y) • q y = s y := by
  classical
  exact ⟨fun y => if h : y ∈ U then
    (P.bundle.exists_smul_eq (p := q y) (q := s y) ((hq y).trans (hs y h).symm)).choose else 1,
    fun y hy => by
      simp only [dif_pos hy]
      exact (P.bundle.exists_smul_eq (p := q y) (q := s y)
        ((hq y).trans (hs y hy).symm)).choose_spec⟩

omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] in
/-- Two horizontal sections differ by a locally constant element of the group. -/
theorem IsHorizontalSection.eventually_eq (hs : P.IsHorizontalSection A U s)
    (hs' : P.IsHorizontalSection A V s') {g : P.surface.carrier → G}
    (hg : ∀ y ∈ U ∩ V, op (g y) • s y = s' y) {x : P.surface.carrier} (hx : x ∈ U ∩ V) :
    ∀ᶠ y in 𝓝 x, g y = g x := by
  obtain ⟨e, hxe, he, hesm, -⟩ := P.isSmooth.exists_trivialization x
  set W := U ∩ V ∩ e.baseSet with hW
  have hWo : IsOpen W := (hs.1.inter hs'.1).inter e.open_baseSet
  have hmem : ∀ y ∈ W, s y ∈ e.source ∧ s' y ∈ e.source := fun y hy =>
    ⟨e.mem_source.2 (by rw [hs.2.2.1 y hy.1.1]; exact hy.2),
      e.mem_source.2 (by rw [hs'.2.2.1 y hy.1.2]; exact hy.2)⟩
  have heq : ∀ y ∈ W, g y = (e (s y)).2⁻¹ * (e (s' y)).2 := fun y hy => by
    rw [← hg y hy.1, he _ (hmem y hy).1, inv_mul_cancel_left]
  have hgs : ContMDiffOn (𝓡 2) I ∞ g W :=
    ((((contMDiff_snd.comp_contMDiffOn hesm).comp (hs.2.1.mono fun y hy => hy.1.1)
      fun y hy => (hmem y hy).1).inv).mul
      ((contMDiff_snd.comp_contMDiffOn hesm).comp (hs'.2.1.mono fun y hy => hy.1.2)
        fun y hy => (hmem y hy).2)).congr heq
  have hgd : ∀ y ∈ W, MDifferentiableAt (𝓡 2) I g y := fun y hy =>
    (hgs.contMDiffAt (hWo.mem_nhds hy)).mdifferentiableAt (by simp)
  have hzero : ∀ y ∈ W, mfderiv (𝓡 2) I g y = 0 := by
    intro y hy
    have hsd : MDifferentiableAt (𝓡 2) P.IQ s y :=
      (hs.2.1.contMDiffAt (hs.1.mem_nhds hy.1.1)).mdifferentiableAt (by simp)
    have hA : ContMDiff (P.IQ.prod I) P.IQ ∞ (fun z : P.bundle.E × G => op z.2 • z.1) :=
      P.isSmooth.contMDiff_smul
    have hev : (fun z : P.bundle.E × G => op z.2 • z.1) ∘ (fun w => (s w, g w)) =ᶠ[𝓝 y] s' := by
      filter_upwards [hWo.mem_nhds hy] with w hw using hg w hw.1
    refine ContinuousLinearMap.ext fun v => ?_
    have e1 := mfderiv_comp_apply_of_eq (g := fun z : P.bundle.E × G => op z.2 • z.1)
      (f := fun w => (s w, g w)) y (hA.mdifferentiableAt (by simp)) (hsd.prodMk (hgd y hy)) rfl v
    rw [hev.mfderiv_eq, mfderiv_prodMk hsd (hgd y hy)] at e1
    have e2 := mfderiv_prod_eq_add_apply (I := P.IQ) (I' := I) (I'' := P.IQ)
      (f := fun z : P.bundle.E × G => op z.2 • z.1) (p := (s y, g y))
      (v := ((mfderiv (𝓡 2) P.IQ s y v : P.EQ), (mfderiv (𝓡 2) I g y v : E)))
      (hA.mdifferentiableAt (by simp))
    let L : P.EQ →L[ℝ] E := A.1 (op (g y) • s y)
    have e3 : (mfderiv (𝓡 2) P.IQ s' y v : P.EQ) =
        (mfderiv P.IQ P.IQ (fun p : P.bundle.E => op (g y) • p) (s y)
            (mfderiv (𝓡 2) P.IQ s y v) : P.EQ) +
          (mfderiv I P.IQ (fun z : G => op z • s y) (g y) (mfderiv (𝓡 2) I g y v) : P.EQ) :=
      e1.trans e2
    have t1 : L (mfderiv P.IQ P.IQ (fun p : P.bundle.E => op (g y) • p) (s y)
        (mfderiv (𝓡 2) P.IQ s y v) : P.EQ) = 0 := by
      refine (A.2.equivariant (g y) (s y) (mfderiv (𝓡 2) P.IQ s y v)).trans ?_
      rw [hs.2.2.2 y hy.1.1 v]
      exact map_zero (LieGroup.adjoint I G (g y)⁻¹)
    have t2 : L (mfderiv I P.IQ (fun z : G => op z • s y) (g y) (mfderiv (𝓡 2) I g y v) : P.EQ) =
        (mfderiv I I (fun z : G => (g y)⁻¹ * z) (g y) (mfderiv (𝓡 2) I g y v) : E) :=
      A.2.apply_mfderiv_orbit (s y) (g y) (mfderiv (𝓡 2) I g y v)
    have t0 : L (mfderiv (𝓡 2) P.IQ s' y v : P.EQ) = 0 :=
      (congrArg (fun p => (A.1 p : P.EQ →L[ℝ] E) (mfderiv (𝓡 2) P.IQ s' y v)) (hg y hy.1)).trans
        (hs'.2.2.2 y hy.1.2 v)
    replace t0 : (mfderiv I I (fun z : G => (g y)⁻¹ * z) (g y) (mfderiv (𝓡 2) I g y v) : E) = 0 :=
      (((map_add L _ _).trans (congrArg₂ (· + ·) t1 t2)).trans (zero_add _)).symm.trans
        ((congrArg L e3).symm.trans t0)
    have e4 := mfderiv_comp_apply_of_eq (g := fun z : G => g y * z)
      (f := fun z : G => (g y)⁻¹ * z) (g y)
      ((contMDiff_mul_left (I := I) (n := ∞)).mdifferentiableAt (by simp))
      ((contMDiff_mul_left (I := I) (n := ∞)).mdifferentiableAt (by simp))
      (inv_mul_cancel (g y)) (mfderiv (𝓡 2) I g y v)
    rw [show ((fun z : G => g y * z) ∘ fun z : G => (g y)⁻¹ * z) = id from
      funext fun z => mul_inv_cancel_left _ _, mfderiv_id] at e4
    exact e4.trans ((congrArg _ t0).trans (map_zero _))
  set φ := extChartAt I (g x) with hφ
  set W' := W ∩ g ⁻¹' φ.source with hW'
  have hW'o : IsOpen W' :=
    hgs.continuousOn.isOpen_inter_preimage hWo (isOpen_extChartAt_source _)
  have hxW' : x ∈ W' := ⟨⟨hx, hxe⟩, mem_extChartAt_source _⟩
  have hφd : ∀ y ∈ W', MDifferentiableAt I 𝓘(ℝ, E) φ (g y) := fun y hy =>
    mdifferentiableAt_extChartAt (by rw [← extChartAt_source I]; exact hy.2)
  have h := Manifold.eventually_eq_of_mfderiv_eq_zero (I := 𝓡 2) hW'o (s := φ ∘ g)
    (fun y hy => (hφd y hy).comp y (hgd y hy.1))
    (fun y hy => by
      rw [mfderiv_comp y (hφd y hy) (hgd y hy.1), hzero y hy.1]
      exact ContinuousLinearMap.comp_zero _) hxW'
  filter_upwards [h, hW'o.mem_nhds hxW'] with y hy hyW
  exact φ.injOn hyW.2 (mem_extChartAt_source _) hy

omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] in
/-- The group coordinates of two horizontal sections over chosen points have a locally constant
quotient. -/
theorem IsHorizontalSection.eventually_coord (hs : P.IsHorizontalSection A U s)
    (hs' : P.IsHorizontalSection A V s') {g g' : P.surface.carrier → G}
    (hg : ∀ y ∈ U, op (g y) • q y = s y) (hg' : ∀ y ∈ V, op (g' y) • q y = s' y)
    {x : P.surface.carrier} (hx : x ∈ U ∩ V) :
    ∀ᶠ y in 𝓝 x, (g y)⁻¹ * g' y = (g x)⁻¹ * g' x :=
  hs.eventually_eq hs' (g := fun y => (g y)⁻¹ * g' y) (fun y hy => by
    rw [← hg y hy.1, ← hg' y hy.2, smul_smul, ← op_mul, mul_inv_cancel_left]) hx

omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] in
/-- A connection with horizontal sections near every point has a transport. -/
theorem exists_isFlatTransport (hq : ∀ x, P.bundle.proj (q x) = x)
    (hloc : ∀ x, ∃ U s, x ∈ U ∧ P.IsHorizontalSection A U s) :
    ∃ τ, P.IsFlatTransport A q τ := by
  choose U s hxU hs using hloc
  choose g hg using fun x => exists_coord hq (hs x).2.2.1
  have hquot : ∀ (i : P.surface.carrier) {V : Set P.surface.carrier}
      {s' : P.surface.carrier → P.bundle.E} {g' : P.surface.carrier → G},
      P.IsHorizontalSection A V s' → (∀ y ∈ V, op (g' y) • q y = s' y) → ∀ x ∈ V ∩ U i,
      ∀ᶠ y in 𝓝 x, (g' y)⁻¹ * ((g i y)⁻¹)⁻¹ = (g' x)⁻¹ * ((g i x)⁻¹)⁻¹ :=
    fun i V s' g' hs' hg' x hx => by
      simpa only [inv_inv] using hs'.eventually_coord (hs i) hg' (hg i) hx
  obtain ⟨τ, hτ⟩ := PathTransport.exists_forall_isPotentialOn U (fun i => (hs i).1)
    (fun x => ⟨x, hxU x⟩) (fun i y => (g i y)⁻¹) fun i j x hx =>
      hquot i (hs j) (hg j) x ⟨hx.2, hx.1⟩
  exact ⟨τ, fun V s' hs' g' hg' => PathTransport.isPotentialOn_of_cover (fun i => (hs i).1)
    (fun x => ⟨x, hxU x⟩) hτ hs'.1 fun i x hx =>
      (hquot i hs' hg' x hx).filter_mono nhdsWithin_le_nhds⟩

omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] in
/-- A connection with horizontal sections near every point has only one transport. -/
theorem IsFlatTransport.unique {τ τ' : PathTransport P.surface.carrier G}
    (hτ : P.IsFlatTransport A q τ) (hτ' : P.IsFlatTransport A q τ')
    (hq : ∀ x, P.bundle.proj (q x) = x)
    (hloc : ∀ x, ∃ U s, x ∈ U ∧ P.IsHorizontalSection A U s) : τ = τ' := by
  choose U s hxU hs using hloc
  choose g hg using fun x => exists_coord hq (hs x).2.2.1
  exact PathTransport.eq_of_forall_isPotentialOn (fun i => (hs i).1) (fun x => ⟨x, hxU x⟩)
    (fun i => hτ (hs i) (g i) (hg i)) fun i => hτ' (hs i) (g i) (hg i)

end ChernSimons.SurfaceBundle
