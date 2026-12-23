/-
Gauge transformations glued from horizontal sections.
-/
import Canon.Lemmas.ChernSimons.Prequantum.Gauge
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.FlatSections
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.PeriodExact
import Canon.Lemmas.Gauge.PrincipalDivision

/-!
# Gluing gauge transformations

A connection is determined on an open set by a horizontal section over it, so a gauge
transformation pulls one connection back to another as soon as it carries horizontal sections to
horizontal sections.  On a cover with horizontal sections of two families of connections, constants
that intertwine the changes of sections therefore glue to a family of gauge transformations
between the families, as smooth in the parameter as the sections and the constants.

## Main results

* `ChernSimons.SurfaceBundle.contMDiffWithinAt_of_smul_eq`: the quotient of two smooth maps to the
  total space over the same map to the base is smooth.
* `ChernSimons.SurfaceBundle.IsPullback.isHorizontalSection_comp`: gauge transformations carry
  horizontal sections to horizontal sections.
* `ChernSimons.SurfaceBundle.exists_gaugeFamily_of_sections`: the gluing.
-/

open Bundle MulOpposite Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace ChernSimons.SurfaceBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] {P : SurfaceBundle I G}

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The quotient of two smooth maps to the total space over the same map to the base is smooth. -/
theorem contMDiffWithinAt_of_smul_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H' M] {f f' : M → P.bundle.E} {g : M → G} {S : Set M}
    {z : M} (hf : ContMDiffWithinAt J P.IQ ∞ f S z) (hf' : ContMDiffWithinAt J P.IQ ∞ f' S z)
    (hz : z ∈ S) (hg : ∀ w ∈ S, op (g w) • f w = f' w) : ContMDiffWithinAt J I ∞ g S z := by
  obtain ⟨e, hze, he, hesm, -⟩ := P.isSmooth.exists_trivialization (P.bundle.proj (f z))
  have hsm : ∀ p ∈ e.source, ContMDiffAt P.IQ I ∞ (fun p => (e p).2) p := fun p hp =>
    contMDiffAt_snd.comp p (hesm.contMDiffAt (e.open_source.mem_nhds hp))
  have hp : f z ∈ e.source := e.mem_source.2 hze
  have hp' : f' z ∈ e.source := e.mem_source.2 (by rw [← hg z hz, P.bundle.proj_smul]; exact hze)
  refine ((((hsm _ hp).comp_contMDiffWithinAt z hf).inv).mul
    ((hsm _ hp').comp_contMDiffWithinAt z hf')).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hf.continuousWithinAt.preimage_mem_nhdsWithin (e.open_source.mem_nhds hp),
      self_mem_nhdsWithin] with w hw hwS
    simp only [Pi.mul_apply, Function.comp_apply]
    rw [← hg w hwS, he _ hw, inv_mul_cancel_left]
  · simp only [Pi.mul_apply, Function.comp_apply]
    rw [← hg z hz, he _ hp, inv_mul_cancel_left]

variable {A A' : P.Connection} {U : Set P.surface.carrier}
  {s : P.surface.carrier → P.bundle.E}

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- Connections with a common horizontal section agree over its domain. -/
theorem IsHorizontalSection.eq_of_proj_mem (hs : P.IsHorizontalSection A U s)
    (hs' : P.IsHorizontalSection A' U s) {q : P.bundle.E} (hq : P.bundle.proj q ∈ U) :
    A.1 q = A'.1 q := by
  obtain ⟨W, k, -, hqW, -, -, hcoord, hsplit⟩ := hs.exists_split hq
  refine ContinuousLinearMap.ext fun w => ?_
  obtain ⟨η, hw⟩ := hsplit q hqW w
  have hval : ∀ B : P.Connection, P.IsHorizontalSection B U s → B.1 q w = η := fun B hB => by
    let L : P.EQ →L[ℝ] E := B.1 q
    refine (congrArg L hw).trans ((map_add L _ _).trans
      ((congrArg₂ (fun c d : E => c + d) ?_ (B.2.vertical q η)).trans (zero_add (η : E))))
    refine (PrincipalBundle.form_apply_congr B.1 (hcoord q hqW).symm _).trans ?_
    refine (B.2.equivariant (k q) (s (P.bundle.proj q)) _).trans ?_
    rw [hB.2.2.2 _ hq]
    exact map_zero (LieGroup.adjoint I G (k q)⁻¹)
  exact (hval A hs).trans (hval A' hs').symm

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- A gauge transformation pulls back the value on the velocity of a section to the value on the
velocity of its image. -/
theorem IsPullback.apply_mfderiv {φ : P.Gauge} (h : P.IsPullback φ A' A) {y : P.surface.carrier}
    (hs : MDifferentiableAt (𝓡 2) P.IQ s y) (v : TangentSpace (𝓡 2) y) :
    A'.1 (s y) (mfderiv (𝓡 2) P.IQ s y v) =
      A.1 (φ.toDiffeomorph (s y)) (mfderiv (𝓡 2) P.IQ (fun x => φ.toDiffeomorph (s x)) y v) := by
  refine (congrArg (fun l : TangentSpace P.IQ (s y) →L[ℝ] GroupLieAlgebra I G =>
    l (mfderiv (𝓡 2) P.IQ s y v)) (congrFun h (s y))).trans ?_
  exact congrArg (fun c : P.EQ => A.1 (φ.toDiffeomorph (s y)) c) (mfderiv_comp_apply_of_eq
    (g := φ.toDiffeomorph) (f := s) y (φ.toDiffeomorph.mdifferentiable (by simp) _) hs rfl v).symm

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- Gauge transformations carry horizontal sections of `φ^*A` to horizontal sections of `A`. -/
theorem IsPullback.isHorizontalSection_comp {φ : P.Gauge} (h : P.IsPullback φ A' A)
    (hs : P.IsHorizontalSection A' U s) :
    P.IsHorizontalSection A U fun y => φ.toDiffeomorph (s y) :=
  ⟨hs.1, φ.toDiffeomorph.contMDiff.comp_contMDiffOn hs.2.1,
    fun y hy => (φ.proj_apply _).trans (hs.2.2.1 y hy), fun y hy v =>
      (h.apply_mfderiv ((hs.2.1.contMDiffAt (hs.1.mem_nhds hy)).mdifferentiableAt (by simp))
        v).symm.trans (hs.2.2.2 y hy v)⟩

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type*}

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- Equivariant maps over the identity with prescribed values on the sections of a cover. -/
private theorem exists_glue {U : ι → Set P.surface.carrier} (hU : ∀ i, IsOpen (U i))
    (hcov : ∀ y, ∃ i, y ∈ U i) {s s' : ι → V × P.surface.carrier → P.bundle.E}
    (hs : ∀ i, ContMDiffOn (𝓘(ℝ, V).prod (𝓡 2)) P.IQ ∞ (s i) (univ ×ˢ U i))
    (hs' : ∀ i, ContMDiffOn (𝓘(ℝ, V).prod (𝓡 2)) P.IQ ∞ (s' i) (univ ×ˢ U i))
    (hproj : ∀ i v, ∀ y ∈ U i, P.bundle.proj (s' i (v, y)) = y) {O : Set V} (hO : IsOpen O)
    {k : V → ι → G} (hk : ∀ i, ContMDiffOn 𝓘(ℝ, V) I ∞ (fun v => k v i) O)
    (hsol : ∀ v ∈ O, ∀ i j, ∀ y ∈ U i ∩ U j, ∀ b : G, op b • s' i (v, y) = s' j (v, y) →
      op (k v i * b) • s i (v, y) = op (k v j) • s j (v, y)) :
    ∃ f : V → P.bundle.E → P.bundle.E,
      ContMDiffOn (𝓘(ℝ, V).prod P.IQ) P.IQ ∞ (fun z : V × P.bundle.E => f z.1 z.2)
        (O ×ˢ univ) ∧
      ∀ v ∈ O, ∀ i q, P.bundle.proj q ∈ U i → ∀ h : G, op h • s' i (v, P.bundle.proj q) = q →
        f v q = op (k v i * h) • s i (v, P.bundle.proj q) := by
  classical
  choose c hc using hcov
  set pr := P.bundle.proj
  have hcoord : ∀ i v q, pr q ∈ U i → ∃ h : G, op h • s' i (v, pr q) = q := fun i v q hq =>
    P.bundle.exists_smul_eq (hproj i v _ hq)
  let h : ι → V × P.bundle.E → G := fun i z =>
    if hz : pr z.2 ∈ U i then (hcoord i z.1 z.2 hz).choose else 1
  have hh : ∀ i z, pr z.2 ∈ U i → op (h i z) • s' i (z.1, pr z.2) = z.2 := fun i z hz => by
    simp only [h, dif_pos hz]
    exact (hcoord i z.1 z.2 hz).choose_spec
  let f : V → P.bundle.E → P.bundle.E := fun v q =>
    op (k v (c (pr q)) * h (c (pr q)) (v, q)) • s (c (pr q)) (v, pr q)
  have hspec : ∀ v ∈ O, ∀ i q, pr q ∈ U i → ∀ a : G, op a • s' i (v, pr q) = q →
      f v q = op (k v i * a) • s i (v, pr q) := by
    intro v hv i q hq a ha
    set j := c (pr q)
    obtain ⟨b, hb⟩ := P.bundle.exists_smul_eq (p := s' i (v, pr q)) (q := s' j (v, pr q))
      ((hproj i v _ hq).trans (hproj j v _ (hc _)).symm)
    have hab : b * h j (v, q) = a := P.bundle.smul_left_injective (s' i (v, pr q)) (by
      simp only []
      rw [ha, op_mul, mul_smul, hb]
      exact hh j (v, q) (hc _))
    show op (k v j * h j (v, q)) • s j (v, pr q) = _
    rw [op_mul, mul_smul, ← hsol v hv i j (pr q) ⟨hq, hc _⟩ b hb, ← mul_smul, ← op_mul, mul_assoc,
      hab]
  refine ⟨f, fun z hz => ?_, hspec⟩
  obtain ⟨v, q⟩ := z
  obtain ⟨hv, -⟩ := hz
  set i := c (pr q)
  have hpre : IsOpen (O ×ˢ (pr ⁻¹' U i)) := hO.prod ((hU i).preimage P.bundle.continuous_proj)
  have hmem : (v, q) ∈ O ×ˢ (pr ⁻¹' U i) := ⟨hv, hc _⟩
  have hp : ∀ (t : ι → V × P.surface.carrier → P.bundle.E),
      ContMDiffOn (𝓘(ℝ, V).prod (𝓡 2)) P.IQ ∞ (t i) (univ ×ˢ U i) →
      ContMDiffOn (𝓘(ℝ, V).prod P.IQ) P.IQ ∞ (fun z : V × P.bundle.E => t i (z.1, pr z.2))
        (O ×ˢ (pr ⁻¹' U i)) := fun t ht =>
    ht.comp (contMDiff_fst.prodMk (P.isSmooth.contMDiff_proj.comp contMDiff_snd)).contMDiffOn
      fun z hz => ⟨trivial, hz.2⟩
  have hhs : ContMDiffWithinAt (𝓘(ℝ, V).prod P.IQ) I ∞ (h i) (O ×ˢ (pr ⁻¹' U i)) (v, q) :=
    contMDiffWithinAt_of_smul_eq (hp s' (hs' i) _ hmem) contMDiffWithinAt_snd hmem
      fun z hz => hh i z hz.2
  have hks : ContMDiffWithinAt (𝓘(ℝ, V).prod P.IQ) I ∞ (fun z : V × P.bundle.E => k z.1 i)
      (O ×ˢ (pr ⁻¹' U i)) (v, q) :=
    (hk i v hv).comp (v, q) contMDiffWithinAt_fst fun z hz => hz.1
  have hF := P.isSmooth.contMDiff_smul.contMDiffAt.comp_contMDiffWithinAt (v, q)
    ((hp s (hs i) _ hmem).prodMk (hks.mul hhs))
  refine ContMDiffAt.contMDiffWithinAt
    ((hF.contMDiffAt (hpre.mem_nhds hmem)).congr_of_eventuallyEq ?_)
  filter_upwards [hpre.mem_nhds hmem] with z hz
  exact hspec z.1 hz.1 i z.2 hz.2 _ (hh i z hz.2)

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- **Gluing.** Constants that intertwine the changes of horizontal sections of two families of
connections on a cover give a family of gauge transformations pulling one family back to the
other, smooth where the constants are, with the constants as its values on the sections. -/
theorem exists_gaugeFamily_of_sections {γ γ' : V → P.Connection}
    {U : ι → Set P.surface.carrier} (hcov : ∀ y, ∃ i, y ∈ U i)
    {s s' : ι → V × P.surface.carrier → P.bundle.E}
    (hs : ∀ i, ContMDiffOn (𝓘(ℝ, V).prod (𝓡 2)) P.IQ ∞ (s i) (univ ×ˢ U i))
    (hsh : ∀ i v, P.IsHorizontalSection (γ v) (U i) fun y => s i (v, y))
    (hs' : ∀ i, ContMDiffOn (𝓘(ℝ, V).prod (𝓡 2)) P.IQ ∞ (s' i) (univ ×ˢ U i))
    (hsh' : ∀ i v, P.IsHorizontalSection (γ' v) (U i) fun y => s' i (v, y))
    {O : Set V} (hO : IsOpen O) {k : V → ι → G}
    (hk : ∀ i, ContMDiffOn 𝓘(ℝ, V) I ∞ (fun v => k v i) O)
    (hsol : ∀ v ∈ O, ∀ i j, ∀ y ∈ U i ∩ U j, ∀ b : G, op b • s' i (v, y) = s' j (v, y) →
      op (k v i * b) • s i (v, y) = op (k v j) • s j (v, y)) :
    ∃ φ : V → P.Gauge,
      ContMDiffOn (𝓘(ℝ, V).prod P.IQ) P.IQ ∞
        (fun z : V × P.bundle.E => (φ z.1).toDiffeomorph z.2) (O ×ˢ univ) ∧
      (∀ v ∈ O, P.IsPullback (φ v) (γ' v) (γ v)) ∧
      ∀ v ∈ O, ∀ i, ∀ y ∈ U i, (φ v).toDiffeomorph (s' i (v, y)) = op (k v i) • s i (v, y) := by
  classical
  have hU : ∀ i, IsOpen (U i) := fun i => (hsh i 0).1
  have hproj : ∀ i v, ∀ y ∈ U i, P.bundle.proj (s i (v, y)) = y := fun i v y hy =>
      (hsh i v).2.2.1 y hy
  have hproj' : ∀ i v, ∀ y ∈ U i, P.bundle.proj (s' i (v, y)) = y := fun i v y hy =>
      (hsh' i v).2.2.1 y hy
  obtain ⟨f, hf, hfs⟩ := exists_glue hU hcov hs hs' hproj' hO hk hsol
  obtain ⟨f', hf', hfs'⟩ := exists_glue (k := fun v i => (k v i)⁻¹) hU hcov hs' hs hproj hO
    (fun i => (hk i).inv) fun v hv i j y hy a ha => by
      obtain ⟨b, hb⟩ := P.bundle.exists_smul_eq (p := s' i (v, y)) (q := s' j (v, y))
        ((hproj' i v y hy.1).trans (hproj' j v y hy.2).symm)
      have h1 : k v i * b = a * k v j := P.bundle.smul_left_injective (s i (v, y)) (by
        simp only []
        rw [hsol v hv i j y hy b hb, ← ha, ← mul_smul, ← op_mul])
      rw [← hb, ← mul_smul, ← op_mul, show a = k v i * b * (k v j)⁻¹ by
        rw [h1, mul_inv_cancel_right], mul_assoc, inv_mul_cancel_left]
  have hfacts : ∀ {t t' : ι → V × P.surface.carrier → P.bundle.E} {m : V → ι → G}
      {F : V → P.bundle.E → P.bundle.E}, (∀ i v, ∀ y ∈ U i, P.bundle.proj (t i (v, y)) = y) →
      (∀ i v, ∀ y ∈ U i, P.bundle.proj (t' i (v, y)) = y) →
      (∀ v ∈ O, ∀ i q, P.bundle.proj q ∈ U i → ∀ h : G, op h • t' i (v, P.bundle.proj q) = q →
        F v q = op (m v i * h) • t i (v, P.bundle.proj q)) →
      ∀ v ∈ O, ∀ q, P.bundle.proj (F v q) = P.bundle.proj q ∧ ∀ g : G,
          F v (op g • q) = op g • F v q := by
    intro t t' m F ht ht' hF v hv q
    obtain ⟨i, hi⟩ := hcov (P.bundle.proj q)
    obtain ⟨h, hh⟩ := P.bundle.exists_smul_eq (ht' i v _ hi)
    refine ⟨by rw [hF v hv i q hi h hh, P.bundle.proj_smul, ht i v _ hi], fun g => ?_⟩
    rw [hF v hv i q hi h hh, hF v hv i (op g • q) (by rwa [P.bundle.proj_smul]) (h * g)
      (by rw [P.bundle.proj_smul, op_mul, mul_smul, hh]), P.bundle.proj_smul, ← mul_assoc,
      op_mul, mul_smul]
  have hinv : ∀ {t t' : ι → V × P.surface.carrier → P.bundle.E} {m : V → ι → G}
      {F F' : V → P.bundle.E → P.bundle.E}, (∀ i v, ∀ y ∈ U i, P.bundle.proj (t i (v, y)) = y) →
      (∀ i v, ∀ y ∈ U i, P.bundle.proj (t' i (v, y)) = y) →
      (∀ v ∈ O, ∀ i q, P.bundle.proj q ∈ U i → ∀ h : G, op h • t' i (v, P.bundle.proj q) = q →
        F v q = op (m v i * h) • t i (v, P.bundle.proj q)) →
      (∀ v ∈ O, ∀ i q, P.bundle.proj q ∈ U i → ∀ h : G, op h • t i (v, P.bundle.proj q) = q →
        F' v q = op ((m v i)⁻¹ * h) • t' i (v, P.bundle.proj q)) →
      ∀ v ∈ O, ∀ q, F' v (F v q) = q := by
    intro t t' m F F' ht ht' hF hF' v hv q
    obtain ⟨i, hi⟩ := hcov (P.bundle.proj q)
    obtain ⟨h, hh⟩ := P.bundle.exists_smul_eq (ht' i v _ hi)
    have hp := (hfacts ht ht' hF v hv q).1
    rw [hF' v hv i (F v q) (by rwa [hp]) (m v i * h) (by rw [hp, hF v hv i q hi h hh]), hp,
      inv_mul_cancel_left, hh]
  have hslice : ∀ {F : V → P.bundle.E → P.bundle.E},
      ContMDiffOn (𝓘(ℝ, V).prod P.IQ) P.IQ ∞ (fun z : V × P.bundle.E => F z.1 z.2) (O ×ˢ univ) →
      ∀ v ∈ O, ContMDiff P.IQ P.IQ ∞ (F v) := fun hF v hv q =>
    (hF.contMDiffAt ((hO.prod isOpen_univ).mem_nhds ⟨hv, trivial⟩)).comp q
      (f := fun p : P.bundle.E => (v, p)) (contMDiff_const.prodMk contMDiff_id).contMDiffAt
  let φ : V → P.Gauge := fun v =>
    if hv : v ∈ O then
      { toDiffeomorph :=
          { toFun := f v
            invFun := f' v
            left_inv := hinv hproj hproj' hfs hfs' v hv
            right_inv := hinv (m := fun v i => (k v i)⁻¹) hproj' hproj hfs'
              (fun v hv i q hi h hh => by rw [inv_inv]; exact hfs v hv i q hi h hh) v hv
            contMDiff_toFun := hslice hf v hv
            contMDiff_invFun := hslice hf' v hv }
        proj_apply := fun q => (hfacts hproj hproj' hfs v hv q).1
        map_smul := fun g q => (hfacts hproj hproj' hfs v hv q).2 g }
    else gaugeRefl P
  have hφ : ∀ v ∈ O, ∀ q, (φ v).toDiffeomorph q = f v q := fun v hv q => by
    simp only [φ, dif_pos hv]
    rfl
  have hval : ∀ v ∈ O, ∀ i, ∀ y ∈ U i,
      (φ v).toDiffeomorph (s' i (v, y)) = op (k v i) • s i (v, y) := fun v hv i y hy => by
    rw [hφ v hv, hfs v hv i (s' i (v, y)) (by rwa [hproj' i v y hy]) 1
      (by rw [hproj' i v y hy, op_one, one_smul]), hproj' i v y hy, mul_one]
  refine ⟨φ, hf.congr fun z hz => hφ z.1 hz.1 z.2, fun v hv => funext fun q => ?_, hval⟩
  obtain ⟨B, hB⟩ := exists_isPullback (φ v) (γ v)
  obtain ⟨i, hi⟩ := hcov (P.bundle.proj q)
  have hBh : P.IsHorizontalSection B (U i) fun y => s' i (v, y) := by
    refine ⟨hU i, (hsh' i v).2.1, hproj' i v, fun y hy w => ?_⟩
    have hd := ((hsh' i v).2.1.contMDiffAt ((hU i).mem_nhds hy)).mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hev : (fun x => (φ v).toDiffeomorph (s' i (v, x))) =ᶠ[𝓝 y]
        fun x => op (k v i) • s i (v, x) := by
      filter_upwards [(hU i).mem_nhds hy] with x hx using hval v hv i x hx
    rw [hB.apply_mfderiv hd, hev.mfderiv_eq]
    exact (PrincipalBundle.form_apply_congr (γ v).1 (hval v hv i y hy) _).trans
      (((hsh i v).smul (k v i)).2.2.2 y hy w)
  exact ((hsh' i v).eq_of_proj_mem hBh hi).trans (congrFun hB q)

end ChernSimons.SurfaceBundle
