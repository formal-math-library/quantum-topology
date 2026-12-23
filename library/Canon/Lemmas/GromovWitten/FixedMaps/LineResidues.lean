/-
Residues of regular differentials with values in a pulled back line bundle.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.LinePoles
import Canon.Lemmas.GromovWitten.Hodge.Pairing

/-!
# Residues at the nodes

The regular differentials of a nodal curve with values in the pull back of `O(-l)` have residues at
the nodes.  The sections of the pull back of `O(l)` to the normalisation have at every node the
difference of their values at the two branches.  The two are orthogonal.

## Main definitions

* `GromovWitten.FixedMaps.frameAt`: a frame that is defined at a point.
* `GromovWitten.FixedMaps.lineResidues`: the residues at the nodes.
* `GromovWitten.FixedMaps.lineDifferences`: the differences of the values at the nodes.

## Main results

* `GromovWitten.FixedMaps.sum_lineResidues_mul_lineDifferences`: the residue theorem.
-/

open Filter Set Topology RiemannSurface StableMappingClass.Moduli
open scoped Manifold OnePoint

noncomputable section

namespace GromovWitten.FixedMaps

variable {Y κ κ' : Type*}

open scoped Classical in
/-- A frame of `O(l)` that is defined at the image of the point `y`: the second one over `∞`, and
the first one elsewhere. -/
def frameAt (φ : Y → OnePoint ℂ) (y : Y) : Bool :=
  decide (φ y = ∞)

theorem ne_framePole_frameAt (φ : Y → OnePoint ℂ) (y : Y) : φ y ≠ framePole (frameAt φ y) := by
  by_cases h : φ y = ∞ <;> simp [frameAt, framePole, h]

theorem frameAt_congr {φ : Y → OnePoint ℂ} {x y : Y} (h : φ x = φ y) :
    frameAt φ x = frameAt φ y := by
  rw [frameAt, frameAt, h]

variable [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {node : κ → Y × Y}
  {φ : Y → OnePoint ℂ} {l : ℤ}

variable (node φ l) in
/-- The residues at the first branches of the nodes, in a frame that is defined there. -/
def lineResidues : lineForms node φ l →ₗ[ℂ] κ → ℂ where
  toFun θ k := (θ.2.2.2 _ k (ne_framePole_frameAt φ _)).choose
  map_add' θ η := funext fun k =>
    ((θ + η).2.2.2 _ k (ne_framePole_frameAt φ _)).choose_spec.1.unique
      ((((θ.2.2.2 _ k (ne_framePole_frameAt φ _)).choose_spec.1).add
        ((η.2.2.2 _ k (ne_framePole_frameAt φ _)).choose_spec.1)).congr fun z => by simp [mul_add])
  map_smul' c θ := funext fun k =>
    ((c • θ).2.2.2 _ k (ne_framePole_frameAt φ _)).choose_spec.1.unique
      ((((θ.2.2.2 _ k (ne_framePole_frameAt φ _)).choose_spec.1).const_mul c).congr fun z => by
        simp [mul_left_comm])

omit [RiemannSurface Y] in
/-- The residues at the two branches of a node are opposite. -/
theorem hasSimpleResidue_lineResidues (θ : lineForms node φ l) (k : κ) :
    HasSimpleResidue (θ.1 (frameAt φ (node k).1)) (node k).1 (lineResidues node φ l θ k) ∧
      HasSimpleResidue (θ.1 (frameAt φ (node k).1)) (node k).2 (-lineResidues node φ l θ k) :=
  (θ.2.2.2 _ k (ne_framePole_frameAt φ _)).choose_spec

variable (node φ l) in
/-- The differences of the values of a section at the two branches of the nodes, for a section on
another curve with the same normalisation. -/
def lineDifferences (node' : κ' → Y × Y) : lineSections node' φ l →ₗ[ℂ] κ → ℂ where
  toFun v k := v.1 (frameAt φ (node k).1) (node k).1 - v.1 (frameAt φ (node k).1) (node k).2
  map_add' v w := funext fun k => by simp [add_sub_add_comm]
  map_smul' c v := funext fun k => by simp [mul_sub]

/-- **The residue theorem** for the product of a section and a regular differential. -/
theorem sum_lineResidues_mul_lineDifferences [CompactSpace Y] [Fintype κ] (hφ : Continuous φ)
    (hnode : ∀ k, φ (node k).1 = φ (node k).2)
    (hinj : Function.Injective fun p : κ × Bool => if p.2 then (node p.1).2 else (node p.1).1)
    (θ : lineForms node φ (-l)) (v : lineSections (Empty.elim : Empty → Y × Y) φ l) :
    ∑ k, lineResidues node φ (-l) θ k * lineDifferences node φ l _ v k = 0 := by
  classical
  set B : κ × Bool → Y := fun p => if p.2 then (node p.1).2 else (node p.1).1
  have hB : ∀ {x}, x ∈ branches node → x ∈ range B := by
    rintro x (⟨k, rfl⟩ | ⟨k, rfl⟩)
    exacts [⟨(k, false), rfl⟩, ⟨(k, true), rfl⟩]
  have hfin : (branches node).Finite := (finite_range _).union (finite_range _)
  -- the product, in the frame that is defined
  set η : atlas ℂ Y → ℂ → ℂ := fun e z =>
    v.1 (frameAt φ (e.1.symm z)) (e.1.symm z) * θ.1 (frameAt φ (e.1.symm z)) e z
  have hη : ∀ b (e : atlas ℂ Y), ∀ z ∈ e.1.target, φ (e.1.symm z) ≠ framePole b →
      η e z = v.1 b (e.1.symm z) * θ.1 b e z := by
    intro b e z hz hb
    have h := ne_framePole_frameAt φ (e.1.symm z)
    by_cases hbb : b = frameAt φ (e.1.symm z)
    · subst hbb
      rfl
    obtain ⟨c, hc⟩ : ∃ c : ℂ, φ (e.1.symm z) = c := by
      have h1 : φ (e.1.symm z) ≠ ∞ := fun h1 => by
        cases b <;> simp_all [framePole, frameAt]
      exact (OnePoint.ne_infty_iff_exists.1 h1).imp fun c hc => hc.symm
    have hc0 : c ≠ 0 := fun h1 => by
      cases b <;> simp_all [framePole, frameAt]
    have h1 := v.2.2.1 _ c hc0 hc
    have h2 := θ.2.2.1 e z hz c hc0 hc
    have h3 : v.1 false (e.1.symm z) * θ.1 false e z = v.1 true (e.1.symm z) * θ.1 true e z := by
      rw [h1, h2, mul_mul_mul_comm, ← zpow_add₀ hc0, add_neg_cancel, zpow_zero, one_mul]
    cases b <;> cases h4 : frameAt φ (e.1.symm z) <;> simp_all [η]
  have hev : ∀ b (e : atlas ℂ Y), ∀ z ∈ e.1.target, φ (e.1.symm z) ≠ framePole b →
      η e =ᶠ[𝓝 z] fun w => v.1 b (e.1.symm w) * θ.1 b e w := fun b e z hz hb => by
    filter_upwards [e.1.open_target.mem_nhds hz, (e.1.continuousAt_symm hz).preimage_mem_nhds
      ((isClosed_singleton.preimage hφ).isOpen_compl.mem_nhds (x := e.1.symm z) hb)] with w hw hwb
    exact hη b e w hw hwb
  have hv : ∀ b (e : atlas ℂ Y), ∀ z ∈ e.1.target, φ (e.1.symm z) ≠ framePole b →
      DifferentiableAt ℂ (fun w => v.1 b (e.1.symm w)) z := fun b e z hz hb => by
    simpa [e.1.right_inv hz, Function.comp_def] using
      differentiableAt_comp_symm ((v.2.1 b _).1 hb) e (e.1.map_target hz)
  have hsum := sum_residue_eq_zero (b := B) hinj isClopen_univ (θ := η)
    (fun e z hz hzB => by
      set b := frameAt φ (e.1.symm z)
      have hb := ne_framePole_frameAt φ (e.1.symm z)
      refine DifferentiableAt.congr_of_eventuallyEq ((hv b e z hz hb).mul
        ((θ.2.1 b e e).1.differentiableAt ((e.1.isOpen_inter_preimage_symm
          (hfin.isClosed.union (isClosed_singleton.preimage hφ)).isOpen_compl).mem_nhds
            ⟨hz, ?_⟩))) (hev b e z hz hb)
      rintro (h | h)
      exacts [hzB (hB h), hb h])
    (fun e e' z hz _ => by
      simp only [η, symm_transition e e' hz]
      rw [(θ.2.1 _ e e').2.2 z hz, mul_assoc])
    (r := fun p => if p.2 then
      -(lineResidues node φ (-l) θ p.1 * v.1 (frameAt φ (node p.1).1) (node p.1).2)
      else lineResidues node φ (-l) θ p.1 * v.1 (frameAt φ (node p.1).1) (node p.1).1) ?_
  · simp only [mem_univ, Finset.filter_true, Fintype.sum_prod_type, Fintype.sum_bool, if_true,
      Bool.false_eq_true, if_false] at hsum
    rw [← hsum]
    exact Finset.sum_congr rfl fun k _ => by
      simp only [lineDifferences, LinearMap.coe_mk, AddHom.coe_mk]
      ring
  have hres : ∀ b x r, φ x ≠ framePole b → HasSimpleResidue (θ.1 b) x r →
      HasSimpleResidue η x (r * v.1 b x) := fun b x r hb hr => by
    have ht : chartAt ℂ x x ∈ (chartMem x).1.target := mem_chart_target ℂ x
    have hxx : (chartMem x).1.symm (chartAt ℂ x x) = x :=
      (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
    have h1 := (hv b (chartMem x) _ ht (by rwa [hxx])).continuousAt.tendsto
    rw [hxx] at h1
    refine (hr.mul (h1.mono_left nhdsWithin_le_nhds)).congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hev b (chartMem x) _ ht (by rwa [hxx]))] with z hz
    rw [hz]
    ring
  rintro ⟨k, _ | _⟩
  · simpa [B] using hres _ _ _ (ne_framePole_frameAt φ _) (hasSimpleResidue_lineResidues θ k).1
  · have h := hres _ _ _ (hnode k ▸ ne_framePole_frameAt φ (node k).1)
      (hasSimpleResidue_lineResidues θ k).2
    simpa [B] using h

end GromovWitten.FixedMaps
