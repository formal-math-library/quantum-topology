import Canon.Geometry.Manifold.DifferentialOperator
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.ChartChange

/-!
# The powers of a positive line bundle as vector bundles

A positive line bundle is given by its charts and by holomorphic frames over them, and the sections
of its powers are functions on the circle bundle. The changes of frames are the changes of
coordinates of a smooth real vector bundle with fibre `ℂ`, and its smooth sections are the smooth
sections of the power. So the theory of differential operators on vector bundles applies.

## Main definitions

* `FurtherTheory.Faithful.PositiveLine.lineCore`: the vector bundle.
* `FurtherTheory.Faithful.PositiveLine.LineSections`: its smooth sections.
* `FurtherTheory.Faithful.PositiveLine.lineEquiv`: they are the smooth sections of the power.
-/

open Filter Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.Faithful.PositiveLine

variable {n m : ℕ} {M P : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  (L : PositiveLine n m M P) (k : ℕ)

/-- The change of coefficients of sections of the `k`-th power. -/
def lineChange (x y p : M) : ℂ :=
  (L.frame x (L.lift p) / L.frame y (L.lift p)) ^ k

/-- The changes of coefficients are smooth. -/
theorem contMDiffOn_lineChange (x y : M) : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℂ) ∞ (L.lineChange k x y)
    ((L.chart x).source ∩ (L.chart y).source) := by
  obtain ⟨G, hGd, hG⟩ := L.exists_frame_change y x
  have h1 := (StableMappingClass.Moduli.contDiffOn_of_differentiableOn
    ((L.chart y).symm.trans (L.chart x)).open_source hGd).restrict_scalars ℝ
  have h2 : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℂ) ∞ (fun p => G (L.chart y p) ^ k)
      ((L.chart x).source ∩ (L.chart y).source) :=
    (h1.pow k).contMDiffOn.comp ((L.contMDiffOn_chart y).mono Set.inter_subset_right)
      fun p hp => L.mem_source_change hp.2 hp.1
  refine h2.congr fun p hp => ?_
  have h3 := hG (L.lift p) (by rw [proj_lift]; exact hp.2) (by rw [proj_lift]; exact hp.1)
  rw [proj_lift] at h3
  rw [lineChange, h3, mul_div_cancel_right₀]
  exact L.frame_ne_zero y _ (by rw [proj_lift]; exact hp.2)

/-- The `k`-th power of the line bundle, as a real vector bundle. -/
def lineCore : VectorBundleCore ℝ M ℂ M where
  baseSet x := (L.chart x).source
  isOpen_baseSet x := (L.chart x).open_source
  indexAt := id
  mem_baseSet_at := L.mem_source
  coordChange x y p := ContinuousLinearMap.mul ℝ ℂ (L.lineChange k x y p)
  coordChange_self x p hp v := by
    have h := L.frame_ne_zero x (L.lift p) (by rwa [proj_lift])
    simp [lineChange, div_self h]
  continuousOn_coordChange x y :=
    (ContinuousLinearMap.mul ℝ ℂ).continuous.comp_continuousOn
      (L.contMDiffOn_lineChange k x y).continuousOn
  coordChange_comp x y z p hp v := by
    have h := L.frame_ne_zero y (L.lift p) (by rw [proj_lift]; exact hp.1.2)
    simp only [lineChange, ContinuousLinearMap.mul_apply', ← mul_assoc, ← mul_pow]
    congr 2
    field_simp

instance : (L.lineCore k).IsContMDiff (𝓡 n) ∞ :=
  ⟨fun x y => (ContinuousLinearMap.mul ℝ ℂ).contMDiff.comp_contMDiffOn
    (L.contMDiffOn_lineChange k x y)⟩

/-- The smooth sections of the vector bundle. -/
abbrev LineSections : Type _ :=
  ↥(contMDiffSections (𝓡 n) ℝ ℂ (L.lineCore k).Fiber)

variable {k}

/-- The coefficient of a section at a point of the chart. -/
theorem coeff_chart (f : P → ℂ) {x p : M} (hp : p ∈ (L.chart x).source) :
    L.coeff k f x (L.chart x p) = f (L.lift p) / L.frame x (L.lift p) ^ k := by
  rw [coeff, (L.chart x).left_inv hp]

/-- The change of coefficients can be read at every point over a point. -/
theorem lineChange_proj {x y : M} {q : P} (hx : L.proj q ∈ (L.chart x).source)
    (hy : L.proj q ∈ (L.chart y).source) :
    L.lineChange k x y (L.proj q) * L.frame y q ^ k = L.frame x q ^ k := by
  obtain ⟨G, -, hG⟩ := L.exists_frame_change x y
  have hx' : L.proj (L.lift (L.proj q)) ∈ (L.chart x).source := by rwa [proj_lift]
  have h1 := hG (L.lift (L.proj q)) hx' (by rwa [proj_lift])
  have h2 := L.frame_ne_zero x _ hx'
  have h3 := frame_change_ne_zero hG (L.mem_source_change hx hy)
  rw [proj_lift] at h1
  rw [lineChange, h1, hG q hx hy, ← mul_pow]
  congr 1
  field_simp

/-- Smoothness of a section of the vector bundle by its coefficient in a chart. -/
theorem contMDiffAt_section_iff {s : M → ℂ} {x p : M} (hp : p ∈ (L.chart x).source) :
    ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, ℂ)) ∞
        (fun q => Bundle.TotalSpace.mk' ℂ (E := (L.lineCore k).Fiber) q (s q)) p ↔
      ContMDiffAt (𝓡 n) 𝓘(ℝ, ℂ) ∞ (fun q => L.lineChange k q x q * s q) p := by
  have : MemTrivializationAtlas ((L.lineCore k).localTriv x) := ⟨⟨x, rfl⟩⟩
  exact Bundle.Trivialization.contMDiffAt_section_iff ((L.lineCore k).localTriv x) hp

variable (k)

/-- The section of the `k`-th power with the given coefficients. -/
def ofLine (s : M → ℂ) (q : P) : ℂ :=
  s (L.proj q) * L.frame (L.proj q) q ^ k

theorem coeff_ofLine (s : M → ℂ) {x p : M} (hp : p ∈ (L.chart x).source) :
    L.coeff k (L.ofLine k s) x (L.chart x p) = L.lineChange k p x p * s p := by
  rw [L.coeff_chart _ hp, ofLine, proj_lift, lineChange, div_pow]
  ring

theorem coeff_ofLine_self (s : M → ℂ) (p : M) :
    L.coeff k (L.ofLine k s) p (L.chart p p) = s p := by
  rw [L.coeff_ofLine k s (L.mem_source p), lineChange,
    div_self (L.frame_ne_zero p _ (by rw [proj_lift]; exact L.mem_source p)), one_pow, one_mul]

theorem coeff_add (f g : P → ℂ) (x : M) (z : Fin m → ℂ) :
    L.coeff k (f + g) x z = L.coeff k f x z + L.coeff k g x z := by
  rw [coeff, coeff, coeff, Pi.add_apply, add_div]

theorem coeff_real_smul (c : ℝ) (f : P → ℂ) (x : M) (z : Fin m → ℂ) :
    L.coeff k (c • f) x z = c • L.coeff k f x z := by
  rw [coeff, coeff, Pi.smul_apply, smul_div_assoc]

theorem ofLine_mem {s : M → ℂ} (hs : ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, ℂ)) ∞
      fun p => Bundle.TotalSpace.mk' ℂ (E := (L.lineCore k).Fiber) p (s p)) :
    L.ofLine k s ∈ L.smoothSections k := by
  refine ⟨fun x q hq => ?_, fun x z hz => ContDiffAt.contDiffWithinAt ?_⟩
  · rw [L.coeff_ofLine k s hq, mul_right_comm, L.lineChange_proj (L.mem_source _) hq, ofLine,
      mul_comm]
  · have hp := (L.chart x).map_target hz
    have h1 := ((L.contMDiffAt_section_iff hp).1 (hs _)).comp z
      ((L.contMDiffOn_symm x).contMDiffAt ((L.chart x).open_target.mem_nhds hz))
    refine h1.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(L.chart x).open_target.mem_nhds hz] with w hw
    have h2 := L.coeff_ofLine k s ((L.chart x).map_target hw)
    rwa [(L.chart x).right_inv hw] at h2

/-- The smooth sections of the `k`-th power are the smooth sections of the vector bundle. -/
def lineEquiv : L.smoothSections k ≃ₗ[ℝ] L.LineSections k where
  toFun f := ⟨fun p => L.coeff k f.1 p (L.chart p p), fun p₀ => by
    have hp := L.mem_source p₀
    refine (L.contMDiffAt_section_iff hp).2 ?_
    have h1 : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℂ) ∞ (fun p => L.coeff k f.1 p₀ (L.chart p₀ p)) p₀ :=
      ((f.2.2 p₀).contDiffAt ((L.chart p₀).open_target.mem_nhds
        ((L.chart p₀).map_source hp))).contMDiffAt.comp p₀
        ((L.contMDiffOn_chart p₀).contMDiffAt ((L.chart p₀).open_source.mem_nhds hp))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(L.chart p₀).open_source.mem_nhds hp] with p hp'
    have h2 := L.frame_ne_zero p (L.lift p) (by rw [proj_lift]; exact L.mem_source p)
    rw [L.coeff_chart _ hp', L.coeff_chart _ (L.mem_source p), lineChange, div_pow]
    field_simp⟩
  map_add' f g := Subtype.ext (funext fun p => L.coeff_add k f.1 g.1 p _)
  map_smul' c f := Subtype.ext (funext fun p => L.coeff_real_smul k c f.1 p _)
  invFun s := ⟨L.ofLine k s.1, L.ofLine_mem k s.2⟩
  left_inv f := Subtype.ext (funext fun q => (f.2.1 _ q (L.mem_source _)).symm)
  right_inv s := Subtype.ext (funext fun p => L.coeff_ofLine_self k s.1 p)

end FurtherTheory.Faithful.PositiveLine
