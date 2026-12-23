/-
Differentials with given residues at marked points.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.MarkGluing

/-!
# Differentials with given residues

Let `φ` be a map of a nodal curve to the sphere, and let a number be given at each of finitely many
smooth points.  If these numbers are orthogonal to the values of all sections of `φ^* O(l)`, they
are the residues of a differential with values in `φ^* O(-l)` and simple poles at the points.

## Main results

* `GromovWitten.FixedMaps.exists_markForms_eq`
-/

open Filter Set Topology Module RiemannSurface StableMappingClass.Moduli TopologicalRecursion
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

variable {Y κ : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
  {node : κ → Y × Y} {φ : Y → OnePoint ℂ} {l : ℤ} {s : Bool → Y → ℂ} {A D Q : Finset Y}

/-- A linear form on a subspace that vanishes where a pairing with a space of finite dimension does
is the pairing with a vector. -/
theorem exists_apply_eq_of_eq_zero {K V F : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup F] [Module K F] [FiniteDimensional K F] (W : Submodule K V)
    (p : V →ₗ[K] Dual K F) (q : V →ₗ[K] K) (h : ∀ v ∈ W, p v = 0 → q v = 0) :
    ∃ x, ∀ v ∈ W, p v x = q v := by
  obtain ⟨u, hu⟩ := (LinearMap.range_dualMap_eq_dualAnnihilator_ker (p ∘ₗ W.subtype)).ge
    ((Submodule.mem_dualAnnihilator (q ∘ₗ W.subtype)).2 fun v hv => h v v.2 hv)
  exact ⟨(evalEquiv K F).symm u, fun v hv =>
    (apply_evalEquiv_symm_apply K F (p v) u).trans (LinearMap.congr_fun hu ⟨v, hv⟩)⟩

variable (hs : IsLineFrame φ l s Q) (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ)
  (hn : ∀ k, φ (node k).1 = φ (node k).2) (hQ : Disjoint (Q : Set Y) (branches node ∪ D))
  (hA : branches node ∪ D ∪ Q ⊆ A) {r : Y → ℂ}

include hs hφ hn hQ hA in
/-- **Numbers that are orthogonal to the values of all sections** come from a differential with
poles. -/
theorem IsLineFrame.exists_germPairing_eq_sum [CompactSpace Y]
    (hr : ∀ σ ∈ lineSections node φ l, ∑ x ∈ D, r x * σ (frameAt φ x) x = 0) :
    ∃ ω : simplePoleForms A, ∀ (w : meromorphicGerms A) (L : Y → ℂ),
      (∀ x ∈ A, Tendsto (fun z => w.1 x z * s (frameAt φ x) ((chartAt ℂ x).symm z))
        (𝓝[≠] chartAt ℂ x x) (𝓝 (L x))) → (∀ k, L (node k).1 = L (node k).2) →
          germPairing A w ω = ∑ x ∈ D, r x * L x := by
  classical
  let W : Submodule ℂ (meromorphicGerms A × (Y → ℂ)) :=
    { carrier := {p | (∀ x ∈ A, Tendsto (fun z =>
          p.1.1 x z * s (frameAt φ x) ((chartAt ℂ x).symm z)) (𝓝[≠] chartAt ℂ x x) (𝓝 (p.2 x))) ∧
        ∀ k, p.2 (node k).1 = p.2 (node k).2}
      zero_mem' := ⟨fun x _ => by simp, fun _ => rfl⟩
      add_mem' := fun ⟨h1, h2⟩ ⟨h3, h4⟩ =>
        ⟨fun x hx => ((h1 x hx).add (h3 x hx)).congr fun z => (add_mul _ _ _).symm,
          fun k => congrArg₂ (· + ·) (h2 k) (h4 k)⟩
      smul_mem' := fun c _ ⟨h1, h2⟩ =>
        ⟨fun x hx => ((h1 x hx).const_mul c).congr fun z => (mul_assoc _ _ _).symm,
          fun k => congrArg (c * ·) (h2 k)⟩ }
  obtain ⟨ω, hω⟩ := exists_apply_eq_of_eq_zero W (germPairing A ∘ₗ LinearMap.fst ℂ _ (Y → ℂ))
    ((∑ x ∈ D, r x • LinearMap.proj x) ∘ₗ LinearMap.snd ℂ _ _) fun ⟨w, L⟩ ⟨hL, hLn⟩ hw => by
    obtain ⟨f, hf, hfw⟩ := exists_function_of_germPairing_eq_zero hw
    choose! H hH hH0 hfw using hfw
    choose! c hc hcQ using fun x hx => hs.exists_tendsto_mul (hH x hx) (hH0 x hx)
    have hfL : ∀ x ∈ A, Tendsto (fun y => f y * s (frameAt φ x) y) (𝓝[≠] x) (𝓝 (L x + c x)) :=
      fun x hx => by
        refine (((hL x hx).add (hc x hx)).comp (tendsto_chartAt_punctured x)).congr' ?_
        filter_upwards [(tendsto_chartAt_punctured x).eventually (hfw x hx),
          mem_nhdsWithin_of_mem_nhds ((chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x))]
          with y h1 h2
        rw [Function.comp_apply, (chartAt ℂ x).left_inv h2] at h1
        simp only [Function.comp_apply, (chartAt ℂ x).left_inv h2, h1]
        exact (add_mul _ _ _).symm
    have hsQ : ∀ {b y}, y ∉ A → φ y ≠ framePole b → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (s b) y :=
      fun hy hb => (hs.mdifferentiableAt _ _ (fun h => hy (hA (.inr h))) hb).1
    obtain ⟨σ, hσ, hσf⟩ := exists_mem_polarSections (l := l) (v := fun b y => f y * s b y) hφ hn
      A.finite_toSet finite_empty
      (fun b y hy hb => (hf y fun h => hy (.inl h)).mul (hsQ (fun h => hy (.inl h)) hb))
      (fun y z hz hy => by rw [hs.eq_zpow_mul y z hz hy, mul_left_comm])
      (fun x hx => hx.elim)
      (L := fun y => if y ∈ A then L y + c y else f y * s (frameAt φ y) y)
      (fun x hx => by rw [if_pos (Finset.mem_coe.1 hx.1)]; exact hfL x hx.1) (fun y hy => if_neg hy)
      fun k => by
        have h1 : (node k).1 ∈ A := hA (.inl (.inl (.inl ⟨k, rfl⟩)))
        have h2 : (node k).2 ∈ A := hA (.inl (.inl (.inr ⟨k, rfl⟩)))
        rw [if_pos h1, if_pos h2, hcQ _ h1 fun h => disjoint_left.1 hQ h (.inl (.inl ⟨k, rfl⟩)),
          hcQ _ h2 fun h => disjoint_left.1 hQ h (.inl (.inr ⟨k, rfl⟩))]
        exact congrArg (· + 0) (hLn k)
    have hσl : σ ∈ lineSections node φ l := by
      rw [lineSections_eq_inf hφ.continuous (empty_disjoint ∅)]
      exact ⟨hσ, hσ⟩
    rw [← hr σ hσl]
    refine (LinearMap.sum_apply _ _ _).trans
      (Finset.sum_congr rfl fun x hx => congrArg (r x * ·) ?_)
    have hxA := hA (.inl (.inr hx))
    have h1 := hfL x hxA
    rw [hcQ x hxA fun h => disjoint_left.1 hQ h (.inr hx), add_zero] at h1
    have hb := ne_framePole_frameAt φ x
    have := (tendsto_chartAt_symm_punctured x).neBot
    refine tendsto_nhds_unique h1 (((((hσ.1 _ x).1 hb).2
      (notMem_empty x)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_ne_framePole hφ.continuous hb),
      mem_of_superset (nhdsNE_of_nhdsNE_sdiff_finite univ_mem A.finite_toSet) fun _ h => h.2]
      with y h2 h3 using hσf _ y h3 h2
  exact ⟨ω, fun w L hL hLn => (hω (w, L) ⟨hL, hLn⟩).trans (LinearMap.sum_apply _ _ _)⟩

include hφ hn in
/-- **Differentials with given residues**: numbers at finitely many smooth points are the residues
of a differential with values in `φ^* O(-l)` if they are orthogonal to the values of all sections of
`φ^* O(l)`. -/
theorem exists_markForms_eq [CompactSpace Y] [Finite κ]
    (hinj : Function.Injective fun p : κ × Bool => if p.2 then (node p.1).2 else (node p.1).1)
    (hD : Disjoint (branches node) D)
    (hr : ∀ σ ∈ lineSections node φ l, ∑ x ∈ D, r x * σ (frameAt φ x) x = 0) :
    ∃ θ : markForms node φ (-l) D, ∀ x : (D : Set Y), markResidues node φ (-l) D θ x = r x := by
  classical
  have hfin : (branches node ∪ D).Finite :=
    ((finite_range _).union (finite_range _)).union D.finite_toSet
  obtain ⟨s, Q, hs, hQ⟩ := exists_isLineFrame hφ l hfin
  set A : Finset Y := hfin.toFinset ∪ Q
  have hA : branches node ∪ D ∪ Q ⊆ A := by rw [Finset.coe_union, hfin.coe_toFinset]
  obtain ⟨ω, hω⟩ := hs.exists_germPairing_eq_sum hφ hn hQ hA hr
  obtain ⟨h1, h2⟩ := hs.hasSimpleResidue_div hφ.continuous hn
    (subset_union_left.trans (subset_union_left.trans hA)) hinj hD hω
  obtain ⟨θ, hθ, hθv⟩ := hs.exists_mem_markForms hφ hn (hQ.mono_right subset_union_right) hA
    (fun x hx hxD => by
      have h3 := h1 x hx fun h => hxD (.inl h)
      rwa [if_neg fun h => hxD (.inr (Finset.mem_coe.2 h))] at h3) h2
  refine ⟨⟨θ, hθ⟩, fun x => (hasSimpleResidue_markResidues ⟨θ, hθ⟩ x).unique ?_⟩
  have h3 := h1 x (hA (.inl (.inr x.2))) (disjoint_right.1 hD x.2)
  rw [if_pos (Finset.mem_coe.1 x.2)] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_chartAt_symm_notMem A.finite_toSet x.1,
    mem_nhdsWithin_of_mem_nhds ((chartAt ℂ x.1).open_target.mem_nhds (mem_chart_target ℂ x.1)),
    ((tendsto_chartAt_symm_punctured x.1).mono_right nhdsWithin_le_nhds).eventually
      (eventually_ne_framePole hφ.continuous (ne_framePole_frameAt φ x.1))] with z h4 h5 h6
  exact congrArg _ (hθv _ (chartMem x.1) z h5 h4 h6).symm

end GromovWitten.FixedMaps
