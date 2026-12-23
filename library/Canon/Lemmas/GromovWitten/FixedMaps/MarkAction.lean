/-
The torus on the differentials with poles at marked points.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.MarkPairing
import Canon.Lemmas.GromovWitten.FixedMaps.TorusRepresentations

/-!
# The torus on differentials with poles at marked points

At the first `h` marked points of a fixed stable map discs can be joined to it.  The differentials
of its domain with values in a pulled back line bundle that may have simple poles there are a
natural representation of the torus, and so are the dual spaces.

## Main definitions

* `GromovWitten.FixedMaps.markAction`: the torus on the differentials with poles.
* `GromovWitten.FixedMaps.discMarks`: the marked points at which discs can be joined.
* `GromovWitten.FixedMaps.StableMap.IsIso.pullMarkForms`: the pull-back by an isomorphism.
* `GromovWitten.FixedMaps.AssembledMap.discResidue`: the residue at one of these points.
* `GromovWitten.FixedMaps.TendsToMarkForm`: converging differentials.
* `GromovWitten.FixedMaps.NaturalRepresentation.markObstructions`: the dual spaces.
-/

open Filter Function Set Topology RiemannSurface GromovWitten.TorusKnotBrane
  StableMappingClass.Moduli Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

section

variable {Y κ : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] [Finite κ]
  {node : κ → Y × Y} {φ : Y → OnePoint ℂ} {l : ℤ} {t : ℂ} {ξ : atlas ℂ Y → ℂ → ℂ} {S : Set Y}

/-- The torus multiplies the residues by the weight of the frame. -/
theorem hasSimpleResidue_markAction (hφ : Continuous φ) (hS : S.Finite)
    (hξ : IsTorusField node φ t ξ) (hξS : ξ ∈ vectorFieldsVanishing S) (a : ℂ)
    {θ : Bool → atlas ℂ Y → ℂ → ℂ} (hθ : θ ∈ markForms node φ l S) {b : Bool} {p : Y}
    (hp : φ p ≠ framePole b) (hpS : p ∈ branches node ∪ S) {r : ℂ}
    (hr : HasSimpleResidue (θ b) p r) :
    HasSimpleResidue (fun e => (e.1.target ∩
        e.1.symm ⁻¹' (branches node ∪ S ∪ φ ⁻¹' {framePole b})ᶜ).indicator fun z =>
      frameWeight t a l b * θ b e z - lieDerivative 1 ξ (θ b) e z) p (frameWeight t a l b * r) := by
  set e : atlas ℂ Y := ⟨chartAt ℂ p, chart_mem_atlas ℂ p⟩
  have hs : p ∈ e.1.source := mem_chart_source ℂ p
  have hfin : (branches node ∪ S).Finite := ((finite_range _).union (finite_range _)).union hS
  have h0 : ξ e (e.1 p) = 0 := hpS.elim (fun h => hξ.eq_zero e _ (e.1.map_source hs)
    (by rwa [e.1.left_inv hs])) fun h => hξS.2 p h
  have hev : ∀ᶠ z in 𝓝[≠] e.1 p, z ∈ e.1.target ∩
      e.1.symm ⁻¹' (branches node ∪ S ∪ φ ⁻¹' {framePole b})ᶜ := by
    have h1 : ∀ᶠ x in 𝓝 p, x ∉ (branches node ∪ S) \ {p} :=
      (hfin.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    have h2 := (e.1.continuousAt_symm (e.1.map_source hs)).eventually
      (p := fun x => φ x ≠ framePole b ∧ x ∉ (branches node ∪ S) \ {p})
      (by rw [e.1.left_inv hs]; exact (eventually_ne_framePole hφ hp).and h1)
    filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (e.1.open_target.mem_nhds (e.1.map_source hs))] with z hz hne hzt
    refine ⟨hzt, not_or.2 ⟨fun h => hz.2 ⟨h, fun h' => hne ?_⟩, hz.1⟩⟩
    rw [mem_singleton_iff] at h' ⊢
    rw [← h', e.1.right_inv hzt]
  have h := (hr.const_mul (frameWeight t a l b)).sub (tendsto_mul_lie (hev.mono fun z hz =>
    (analyticAt_of_mem_markForms hφ hS hθ hz.1 (fun h => hz.2 (.inl h)) fun h =>
      hz.2 (.inr h)).differentiableAt) hr ((hξ.mem_vectorFields e e).1.analyticAt
        (e.1.open_target.mem_nhds (e.1.map_source hs))) h0)
  rw [sub_zero] at h
  refine h.congr' (hev.mono fun z hz => ?_)
  refine Eq.trans ?_ (congrArg ((z - e.1 p) * ·) (indicator_of_mem hz _)).symm
  rw [lieDerivative]
  push_cast
  ring

/-- The image of a differential with poles under the torus is one. -/
theorem markAction_mem (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ) (hn : ∀ k, φ (node k).1 = φ (node k).2)
    (hS : S.Finite) (hξ : IsTorusField node φ t ξ) (hξS : ξ ∈ vectorFieldsVanishing S) (a : ℂ)
    {θ : Bool → atlas ℂ Y → ℂ → ℂ} (hθ : θ ∈ markForms node φ l S) :
    (fun b e => (e.1.target ∩
        e.1.symm ⁻¹' (branches node ∪ S ∪ φ ⁻¹' {framePole b})ᶜ).indicator fun z =>
      frameWeight t a l b * θ b e z - lieDerivative 1 ξ (θ b) e z) ∈ markForms node φ l S := by
  set P : Bool → Set Y := fun b => branches node ∪ S ∪ φ ⁻¹' {framePole b}
  set η : Bool → atlas ℂ Y → ℂ → ℂ := fun b e => (e.1.target ∩ e.1.symm ⁻¹' (P b)ᶜ).indicator
    fun z => frameWeight t a l b * θ b e z - lieDerivative 1 ξ (θ b) e z
  have hO (b : Bool) (e : atlas ℂ Y) : IsOpen (e.1.target ∩ e.1.symm ⁻¹' (P b)ᶜ) :=
    e.1.isOpen_inter_preimage_symm (((((finite_range _).union (finite_range _)).union
      hS).isClosed.union (isClosed_singleton.preimage hφ.continuous)).isOpen_compl)
  have hη {b : Bool} {e : atlas ℂ Y} {z : ℂ} (hz : z ∈ e.1.target ∩ e.1.symm ⁻¹' (P b)ᶜ) :
      η b e z = frameWeight t a l b * θ b e z - lieDerivative 1 ξ (θ b) e z :=
    indicator_of_mem hz _
  have hη' {b : Bool} {e : atlas ℂ Y} {z : ℂ} (hz : z ∉ e.1.target ∩ e.1.symm ⁻¹' (P b)ᶜ) :
      η b e z = 0 := indicator_of_notMem hz _
  have hd {b : Bool} {e : atlas ℂ Y} {z : ℂ} (hz : z ∈ e.1.target ∩ e.1.symm ⁻¹' (P b)ᶜ) :
      AnalyticAt ℂ (θ b e) z := (hθ.1 b e e).1.analyticAt ((hO b e).mem_nhds hz)
  have hξe {e : atlas ℂ Y} {z : ℂ} (hz : z ∈ e.1.target) : AnalyticAt ℂ (ξ e) z :=
    (hξ.mem_vectorFields e e).1.analyticAt (e.1.open_target.mem_nhds hz)
  have hres {b : Bool} {p : Y} (hp : φ p ≠ framePole b) (hpS : p ∈ branches node ∪ S) {r : ℂ}
      (hr : HasSimpleResidue (θ b) p r) : HasSimpleResidue (η b) p (frameWeight t a l b * r) :=
    hasSimpleResidue_markAction hφ.continuous hS hξ hξS a hθ hp hpS hr
  refine ⟨fun b e e' => ⟨fun z hz => ?_, fun z hz => hη' hz, fun z hz => ?_⟩,
    fun e z hz c hc hzc => ?_, fun b k hk => ?_, fun b x hx hb =>
      (hθ.2.2.2 b x hx hb).imp' _ fun r hr => hres hb (.inr hx) hr⟩
  · refine ((((hd hz).differentiableAt.const_mul (frameWeight t a l b)).sub
      (((hξe hz.1).mul (hd hz).deriv).differentiableAt.add
        (((hξe hz.1).deriv.differentiableAt.const_mul ((1 : ℤ) : ℂ)).mul
          (hd hz).differentiableAt))).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [(hO b e).mem_nhds hz] with w hw using hη hw
  · have hT : e.1.symm ((e'.1.symm.trans e.1) z) = e'.1.symm z := e.1.left_inv hz.2
    by_cases hS : e'.1.symm z ∈ P b
    · rw [hη' fun h => h.2 hS, hη' fun h => h.2 (show e.1.symm _ ∈ _ from hT ▸ hS), zero_mul]
    · have h1 : (e'.1.symm.trans e.1) z ∈ e.1.target ∩ e.1.symm ⁻¹' (P b)ᶜ :=
        ⟨e.1.map_source hz.2, show e.1.symm _ ∉ _ from hT ▸ hS⟩
      have h2 := lieDerivative_transition (k := 1) hξ.mem_vectorFields hz (hd h1).differentiableAt
        (by
          filter_upwards [(e'.1.symm.trans e.1).open_source.mem_nhds hz] with w hw
          rw [zpow_one]
          exact (hθ.1 b e e').2.2 w hw)
      rw [hη ⟨hz.1, hS⟩, hη h1, h2, zpow_one, (hθ.1 b e e').2.2 z hz]
      ring
  · by_cases hb : e.1.symm z ∈ branches node ∪ S
    · rw [hη' fun h => h.2 (.inl hb), hη' fun h => h.2 (.inl hb), mul_zero]
    have h0 : φ (e.1.symm z) ≠ framePole false := hzc ▸ OnePoint.coe_ne_infty c
    have h1 : φ (e.1.symm z) ≠ framePole true := hzc ▸ fun h => hc (OnePoint.coe_injective h)
    have hz0 : z ∈ e.1.target ∩ e.1.symm ⁻¹' (P false)ᶜ := ⟨hz, not_or.2 ⟨hb, h0⟩⟩
    have hz1 : z ∈ e.1.target ∩ e.1.symm ⁻¹' (P true)ᶜ := ⟨hz, not_or.2 ⟨hb, h1⟩⟩
    have hp := mdifferentiableAt_chartZero hφ h0
    have h2 := (fieldDerivative_eq hξ.mem_vectorFields hp e (e.1.map_target hz)).symm.trans
      (hξ.fieldDerivative_eq _ c hzc)
    have hp' := (differentiableAt_comp_symm hp e (e.1.map_target hz)).hasDerivAt
    rw [e.1.right_inv hz] at h2 hp'
    have hpc : ((chartZero ∘ φ) ∘ e.1.symm) z = c :=
      (congrArg chartZero hzc).trans (chartZero_coe c)
    have h3 : θ false e =ᶠ[𝓝 z] fun w => ((chartZero ∘ φ) ∘ e.1.symm) w ^ l * θ true e w := by
      filter_upwards [(hO false e).mem_nhds hz0, (hO true e).mem_nhds hz1] with w hw0 hw1
      obtain ⟨c', hc'⟩ := OnePoint.ne_infty_iff_exists.1 fun h => hw0.2 (.inr h)
      rw [hθ.2.1 e w hw0.1 c' (fun h => hw1.2 (.inr (by rw [mem_preimage, ← hc', h]; rfl)))
        hc'.symm, Function.comp_apply, Function.comp_apply, ← hc', chartZero_coe]
    have h4 := h3.deriv_eq.trans (((hasDerivAt_zpow l _ (.inl (hpc.symm ▸ hc))).comp _ hp').fun_mul
      (hd hz1).differentiableAt.hasDerivAt).deriv
    have h5 : c ^ l = c ^ (l - 1) * c := by rw [← zpow_add_one₀ hc, sub_add_cancel]
    have h6 : ((fun x => x ^ l) ∘ (chartZero ∘ φ) ∘ e.1.symm) z = c ^ l := congrArg (· ^ l) hpc
    rw [hη hz0, hη hz1, lieDerivative, lieDerivative, h4, h6, hpc, hθ.2.1 e z hz c hc hzc]
    simp only [frameWeight, if_true, Bool.false_eq_true, if_false]
    linear_combination (-l * c ^ (l - 1) * θ true e z) * h2 + (l * t * θ true e z) * h5
  · obtain ⟨r, h1, h2⟩ := hθ.2.2.1 b k hk
    refine ⟨frameWeight t a l b * r, hres hk (.inl (.inl ⟨k, rfl⟩)) h1, ?_⟩
    rw [← mul_neg]
    exact hres (hn k ▸ hk) (.inl (.inr ⟨k, rfl⟩)) h2

/-- The **torus on the differentials with poles in `S`** and with values in `φ^* O(l)`, if `a` is
the weight of the fibre of `O(l)` at `0`.  The torus leaves the points of `S` alone. -/
def markAction (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ) (hn : ∀ k, φ (node k).1 = φ (node k).2)
    (hS : S.Finite) (hξ : IsTorusField node φ t ξ) (hξS : ξ ∈ vectorFieldsVanishing S) (a : ℂ)
    (l : ℤ) : Module.End ℂ (markForms node φ l S) where
  toFun θ := ⟨_, markAction_mem hφ hn hS hξ hξS a θ.2⟩
  map_add' θ η := Subtype.ext <| funext₂ fun b e => funext fun z => by
    by_cases hz : z ∈ e.1.target ∩ e.1.symm ⁻¹' (branches node ∪ S ∪ φ ⁻¹' {framePole b})ᶜ
    · have hz' := not_or.1 hz.2
      have h := deriv_add
        (analyticAt_of_mem_markForms hφ.continuous hS θ.2 hz.1 hz'.1 hz'.2).differentiableAt
        (analyticAt_of_mem_markForms hφ.continuous hS η.2 hz.1 hz'.1 hz'.2).differentiableAt
      simp only [Submodule.coe_add, Pi.add_apply, indicator_of_mem hz, lieDerivative, h]
      ring
    · simp only [Submodule.coe_add, Pi.add_apply, indicator_of_notMem hz, add_zero]
  map_smul' c θ := Subtype.ext <| funext₂ fun b e => funext fun z => by
    by_cases hz : z ∈ e.1.target ∩ e.1.symm ⁻¹' (branches node ∪ S ∪ φ ⁻¹' {framePole b})ᶜ
    · have h : deriv (c • (θ : Bool → atlas ℂ Y → ℂ → ℂ) b e) z = _ := deriv_const_mul_field c
      simp only [Submodule.coe_smul, Pi.smul_apply, indicator_of_mem hz, lieDerivative, h,
        smul_eq_mul, RingHom.id_apply]
      ring
    · simp only [Submodule.coe_smul, Pi.smul_apply, indicator_of_notMem hz, smul_zero]

/-- The image of a differential under the torus, where its coefficient is holomorphic. -/
theorem markAction_apply (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ)
    (hn : ∀ k, φ (node k).1 = φ (node k).2) (hS : S.Finite) (hξ : IsTorusField node φ t ξ)
    (hξS : ξ ∈ vectorFieldsVanishing S) (a : ℂ) (θ : markForms node φ l S) {b : Bool}
    {e : atlas ℂ Y} {z : ℂ}
    (hz : z ∈ e.1.target ∩ e.1.symm ⁻¹' (branches node ∪ S ∪ φ ⁻¹' {framePole b})ᶜ) :
    (markAction hφ hn hS hξ hξS a l θ : Bool → atlas ℂ Y → ℂ → ℂ) b e z =
      frameWeight t a l b * (θ : Bool → atlas ℂ Y → ℂ → ℂ) b e z -
        lieDerivative 1 ξ ((θ : Bool → atlas ℂ Y → ℂ → ℂ) b) e z :=
  indicator_of_mem hz fun z => frameWeight t a l b * (θ : Bool → atlas ℂ Y → ℂ → ℂ) b e z -
    lieDerivative 1 ξ ((θ : Bool → atlas ℂ Y → ℂ → ℂ) b) e z

end

section

variable {g d h n : ℕ} {f f' : StableMap g (h + n) d}
  {H : Biholomorph f.curve.carrier f'.curve.carrier}

variable (f) in
/-- The marked points at which **discs can be joined** to the domain of a stable map: the first `h`
marked points. -/
abbrev discMarks : Set f.curve.carrier :=
  range fun j : Fin h => f.curve.mark (j.castAdd n)

theorem StableMap.IsIso.preimage_discMarks (hH : f.IsIso f' H) :
    H.toEquiv ⁻¹' discMarks f' = discMarks f := by
  ext x
  exact exists_congr fun j => (congrArg (· = _) (hH.2.1 _).symm).to_iff.trans
    H.toEquiv.injective.eq_iff

/-- The residues at two points that are glued are opposite. -/
theorem exists_opposite_markResidues {l : ℤ} {S : Set f.curve.carrier}
    {θ : Bool → atlas ℂ f.curve.carrier → ℂ → ℂ} (hθ : θ ∈ markForms f.curve.node f.toFun l S)
    {x y : f.curve.carrier} (h : s(x, y) ∈ f.curve.nodePairs) {b : Bool}
    (hb : f.toFun x ≠ framePole b) :
    ∃ r, HasSimpleResidue (θ b) x r ∧ HasSimpleResidue (θ b) y (-r) := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := Sym2.eq_iff.1 hk
  · subst h1 h2
    exact hθ.2.2.1 b k hb
  · subst h1 h2
    obtain ⟨r, h3, h4⟩ := hθ.2.2.1 b k (f.toFun_node k ▸ hb)
    exact ⟨-r, h4, by rwa [neg_neg]⟩

/-- The **pull-back of differentials** with poles at the marked points for the discs. -/
def StableMap.IsIso.pullMarkForms (hH : f.IsIso f' H) (l : ℤ) :
    markForms f'.curve.node f'.toFun l (discMarks f') →ₗ[ℂ]
      markForms f.curve.node f.toFun l (discMarks f) :=
  ((LinearMap.pi fun b => pullForm H.toEquiv ∘ₗ LinearMap.proj b) ∘ₗ
    Submodule.subtype _).codRestrict _ fun θ => by
    have := f.nonempty_carrier
    have hd := H.mdifferentiable_toFun
    have ho : IsOpenEmbedding H.toEquiv := (biholHomeomorph H).isOpenEmbedding
    have hc := f'.mdifferentiable.continuous
    refine ⟨fun b => ?_, fun e z hz c hc' hcz => ?_, fun b k hk => ?_, fun b x hx hb => ?_⟩
    · have h := pullForm_mem_formsOn ho hd (((((finite_range _).union (finite_range _)).union
        (finite_range _)).isClosed.union (isClosed_singleton.preimage hc)).isOpen_compl) (θ.2.1 b)
      have hset : H.toEquiv ⁻¹' (branches f'.curve.node ∪ discMarks f' ∪
          f'.toFun ⁻¹' {framePole b})ᶜ = (branches f.curve.node ∪ discMarks f ∪
            f.toFun ⁻¹' {framePole b})ᶜ := by
        rw [preimage_compl, preimage_union, preimage_union, hH.preimage_discMarks]
        exact congrArg (fun s => sᶜ) (congrArg₂ _ (congrArg (· ∪ _)
          (ext fun x => hH.mem_branches_iff)) (ext fun x => by
            rw [mem_preimage, mem_preimage, mem_preimage, hH.2.2]))
      exact hset ▸ h
    · obtain ⟨D, -, hD⟩ := exists_pullForm_apply ho hd (e := e) (e' := ⟨_, chart_mem_atlas ℂ _⟩)
        (e.1.map_target hz) (mem_chart_source ℂ (H.toEquiv (e.1.symm z)))
      have h1 := θ.2.2.1 ⟨_, chart_mem_atlas ℂ (H.toEquiv (e.1.symm z))⟩ _ (mem_chart_target ℂ _) c
        hc' (by rwa [(chartAt ℂ _).left_inv (mem_chart_source ℂ _), hH.2.2])
      have h2 := hD (θ.2.1 false)
      have h3 := hD (θ.2.1 true)
      rw [e.1.right_inv hz] at h2 h3
      exact h2.trans (by rw [h1, mul_assoc, ← h3]; rfl)
    · exact (exists_opposite_markResidues θ.2 (hH.1 ▸ ⟨_, ⟨k, rfl⟩, rfl⟩ :
        s(H.toEquiv (f.curve.node k).1, H.toEquiv (f.curve.node k).2) ∈ f'.curve.nodePairs)
          (b := b) (by rwa [hH.2.2])).imp fun r h =>
        ⟨h.1.pullForm ho hd (θ.2.1 b), h.2.pullForm ho hd (θ.2.1 b)⟩
    · exact (θ.2.2.2.2 b (H.toEquiv x) (hH.preimage_discMarks.ge hx) (by rwa [hH.2.2])).imp
        fun r hr => hr.pullForm ho hd (θ.2.1 b)

theorem StableMap.IsIso.coe_pullMarkForms (hH : f.IsIso f' H) {l : ℤ}
    (θ : markForms f'.curve.node f'.toFun l (discMarks f')) (b : Bool) :
    (hH.pullMarkForms l θ : Bool → atlas ℂ f.curve.carrier → ℂ → ℂ) b =
      pullForm H.toEquiv ((θ : Bool → atlas ℂ f'.curve.carrier → ℂ → ℂ) b) :=
  rfl

end

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}

namespace AssembledMap

/-- The torus leaves the marked points for the discs alone. -/
theorem torusField_mem (A : AssembledMap Γ m) (t : ℂ) :
    A.torusField t ∈ vectorFieldsVanishing (discMarks A.map) :=
  ⟨(A.isRotation t).mem.1, fun x ⟨_, hx⟩ => (A.isRotation t).mem.2 x (.inr ⟨_, hx⟩)⟩

/-- The **torus on the differentials** on an assembled map with poles at the marked points for the
discs. -/
def markAction (A : AssembledMap Γ m) (t w : ℂ) (l : ℤ) :
    Module.End ℂ (markForms A.map.curve.node A.map.toFun l (discMarks A.map)) :=
  FixedMaps.markAction A.map.mdifferentiable A.map.toFun_node (finite_range _) (A.isTorusField t)
    (A.torusField_mem t) w l

/-- The pull-back of differentials with poles respects the torus. -/
theorem Iso.markAction_pullMarkForms {A A' : AssembledMap Γ m} (I : A.Iso A') (t w : ℂ) (l : ℤ)
    (θ : markForms A'.map.curve.node A'.map.toFun l (discMarks A'.map)) :
    A.markAction t w l (I.isIso.pullMarkForms l θ) =
      I.isIso.pullMarkForms l (A'.markAction t w l θ) := by
  have := A.map.nonempty_carrier
  refine Subtype.ext (funext₂ fun b E => funext fun z => ?_)
  by_cases hz : z ∈ E.1.target ∩ E.1.symm ⁻¹'
      (branches A.map.curve.node ∪ discMarks A.map ∪ A.map.toFun ⁻¹' {framePole b})ᶜ
  · set x := I.domain.toEquiv (E.1.symm z) with hx
    set F : atlas ℂ A'.map.curve.carrier := ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩
    have hF : F.1.symm (F.1 x) = x := F.1.left_inv (mem_chart_source ℂ x)
    have hxF : F.1 x ∈ F.1.target ∩ F.1.symm ⁻¹'
        (branches A'.map.curve.node ∪ discMarks A'.map ∪ A'.map.toFun ⁻¹' {framePole b})ᶜ := by
      refine ⟨F.1.map_source (mem_chart_source ℂ x), ?_⟩
      rw [mem_preimage, hF]
      refine fun h => hz.2 (h.imp (fun h => h.imp I.isIso.mem_branches_iff.1
        fun h => I.isIso.preimage_discMarks.le h) fun h => ?_)
      rwa [mem_preimage, I.isIso.2.2] at h
    have h1 (η : atlas ℂ A'.map.curve.carrier → ℂ → ℂ) : pullForm I.domain.toEquiv η E z =
        η F (F.1 x) * deriv (F.1 ∘ I.domain.toEquiv ∘ E.1.symm) z ^ (1 : ℤ) :=
      indicator_of_mem hz.1 _
    refine (markAction_apply A.map.mdifferentiable A.map.toFun_node (finite_range _)
      (A.isTorusField t) (A.torusField_mem t) w (I.isIso.pullMarkForms l θ) hz).trans
        (Eq.trans ?_ ((h1 _).trans (congrArg (· * _) (markAction_apply A'.map.mdifferentiable
          A'.map.toFun_node (finite_range _) (A'.isTorusField t) (A'.torusField_mem t) w θ
            hxF))).symm)
    have hx' := not_or.1 hxF.2
    have h2 := tensorMap_lieDerivative (k := 1)
      (E := I.homeomorph.symm)
      (I.domain.mdifferentiable_toFun.mdifferentiableOn (s := univ)) (A'.isRotation t).mem.1
      (f := E) ⟨hz.1, by simp⟩
      (.of_forall (isTensorAt_of_mem_formsOn (θ.2.1 b)))
      (analyticAt_of_mem_markForms A'.map.mdifferentiable.continuous (finite_range _) θ.2 hxF.1
        hx'.1 hx'.2).differentiableAt
    rw [sub_mul, mul_assoc, ← h1, ← h1, I.isIso.coe_pullMarkForms,
      pullForm_eq_tensorMap I.isOpenEmbedding, pullForm_eq_tensorMap I.isOpenEmbedding, h2,
      I.tensorMap_torusField]
  · exact ((Subtype.prop (A.markAction t w l (I.isIso.pullMarkForms l θ))).1 b E E).2.1 hz |>.trans
      (((Subtype.prop (I.isIso.pullMarkForms l (A'.markAction t w l θ))).1 b E E).2.1 hz).symm

/-- The **residue of a differential at the marked point for a disc**. -/
def discResidue (A : AssembledMap Γ m) (l : ℤ) (j : Fin h) :
    markForms A.map.curve.node A.map.toFun l (discMarks A.map) →ₗ[ℂ] ℂ :=
  LinearMap.proj (⟨_, mem_range_self j⟩ : discMarks A.map) ∘ₗ markResidues _ _ _ _

end AssembledMap

variable {A : AssembledMap Γ m} {D : ℕ → AssembledMap Γ m} {l : ℤ}

/-- Differentials on assembled maps with poles at the marked points for the discs **tend to** the
differential `θ₀`: they do so on the curves at the vertices, and their coefficients at all points of
the covers but the ends converge. -/
structure TendsToMarkForm (φ : ∀ v k, (A.part v).carrier → ((D k).part v).carrier)
    (θ : ∀ k, markForms (D k).map.curve.node (D k).map.toFun l (discMarks (D k).map))
    (θ₀ : markForms A.map.curve.node A.map.toFun l (discMarks A.map)) : Prop where
  curve : ∀ v, ¬ IsPoint Γ m v → TendsToForm atTop (φ v) (range (specialPoint (A.part v)))
    (fun k => pullForm ((D k).curve v) ((θ k : Bool → _) v.isRight))
    (pullForm (A.curve v) ((θ₀ : Bool → _) v.isRight))
  cover : ∀ i, ∀ z ≠ 0, Tendsto (fun k => pullForm ((D k).cover i) ((θ k : Bool → _) false)
    ⟨chartZero, chartZero_mem_atlas⟩ z) atTop
      (𝓝 (pullForm (A.cover i) ((θ₀ : Bool → _) false) ⟨chartZero, chartZero_mem_atlas⟩ z))

/-- Linear forms on these spaces of differentials **tend to** the form `x₀`: their values at
converging differentials converge. -/
def TendsToMarkObstruction (φ : ∀ v k, (A.part v).carrier → ((D k).part v).carrier)
    (x : ∀ k, Module.Dual ℂ
      (markForms (D k).map.curve.node (D k).map.toFun (-l) (discMarks (D k).map)))
    (x₀ : Module.Dual ℂ (markForms A.map.curve.node A.map.toFun (-l) (discMarks A.map))) : Prop :=
  ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ (θ : ∀ k, markForms (D (ψ k)).map.curve.node (D (ψ k)).map.toFun
      (-l) (discMarks (D (ψ k)).map)) θ₀, TendsToMarkForm (fun v k => φ v (ψ k)) θ θ₀ →
    Tendsto (fun k => x (ψ k) (θ k)) atTop (𝓝 (x₀ θ₀))

variable (Γ m) in
/-- The **obstructions with discs** in the directions of a line bundle: the duals of the spaces of
differentials with values in `f^*O(-l)` that may have simple poles at the marked points for the
discs. -/
def NaturalRepresentation.markObstructions (t w : ℂ) (l : ℤ) : NaturalRepresentation Γ m where
  space A := Module.Dual ℂ (markForms A.map.curve.node A.map.toFun (-l) (discMarks A.map))
  action A := -(A.markAction t (-w) (-l)).dualMap
  map I := (I.isIso.pullMarkForms (-l)).dualMap
  map_action I φ := LinearMap.ext fun θ =>
    congrArg (-φ ·) (I.markAction_pullMarkForms t (-w) (-l) θ)
  TendsTo h φ φ₀ := TendsToMarkObstruction h φ φ₀

end GromovWitten.FixedMaps
