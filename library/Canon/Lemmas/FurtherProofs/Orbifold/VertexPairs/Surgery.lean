/-
Non-degenerate flat connections over three-orbifolds which agree but for rigid parts.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.Density
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.ExactForms
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Carry
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.RigidRing
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.CarriedTerm
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.RigidFamily

/-!
# Non-degenerate connections and surgery

Open parts of a closed orbifold of dimension three are replaced by other ones, with the bundle.  Let
flat connections be rigid over all these parts and over the collars along which the new parts are
glued in, and let a perturbation of the Chern-Simons function not see the connections there.  If the
critical connections are irreducible and non-degenerate, they are so after the replacement as well.

## Main definitions

* `FurtherProofs.Orbifold.IsSurgery`: the replacement.
* `FurtherProofs.Orbifold.QuaternionBundle.ExtendsUnits`: sections of norm one extend from the
  collars.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.IsCritical.isFlatOver`: critical connections are flat where
  the perturbation does not see them.
* `FurtherProofs.Orbifold.SliceTerm.IsCarried.isRegular`: **the replacement**.
-/

open scoped Manifold Quaternion Topology
open Set Filter Function

noncomputable section

namespace FurtherProofs.Orbifold

/-- The open part `Q` of the first space is replaced by the open part `R` of the second one.  The
map `i` identifies the rest of the spaces, with collars. -/
structure IsSurgery {N N' : Type*} [TopologicalSpace N] [TopologicalSpace N']
    (i : OpenPartialHomeomorph N N') (Q : Set N) (R : Set N') : Prop where
  isOpen_left : IsOpen Q
  isOpen_right : IsOpen R
  union_eq : i.target ∪ R = univ
  mem_iff {x : N} : x ∈ i.source → (i x ∈ R ↔ x ∈ Q)

theorem IsSurgery.disjoint {N N' : Type*} [TopologicalSpace N] [TopologicalSpace N']
    {i : OpenPartialHomeomorph N N'} {Q K : Set N} {R : Set N'} (h : IsSurgery i Q R)
    (hK : K ⊆ i.source) (hKQ : Disjoint K Q) : Disjoint (i '' K) R := by
  rw [disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ hR
  exact disjoint_left.1 hKQ hx ((h.mem_iff (hK hx)).1 hR)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N' : Type*} [TopologicalSpace N'] [OrbifoldSpace I' N']

namespace QuaternionBundle

section Local

variable {n : ℕ} {T : MetricFrame I N n} {T' : MetricFrame I' N' n} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {A B a b : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
  {A' a' : N' → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {f g : N → ℍ[ℝ]} {x : N}

/-- Sections of norm one over the part of `Q` in `O` agree, off a closed set, with such sections
over all of `Q`. -/
def ExtendsUnits (F : QuaternionBundle T) (O Q : Set N) : Prop :=
  ∀ u : N → ℍ[ℝ], (∀ x ∈ O ∩ Q, F.IsSmoothAt u x ∧ ‖u x‖ = 1) → ∃ (v : N → ℍ[ℝ]) (D : Set N),
    IsClosed D ∧ D ⊆ Q ∧ Q \ D ⊆ O ∧ (∀ x ∈ Q, F.IsSmoothAt v x ∧ ‖v x‖ = 1) ∧ EqOn v u (Q \ D)

/-- Sections extend over each of finitely many disjoint parts. -/
theorem ExtendsUnits.iUnion {μ : Type*} [Finite μ] {O : Set N} {Z : μ → Set N}
    (hZ : ∀ m, IsOpen (Z m)) (hd : Pairwise (Disjoint on Z)) (h : ∀ m, F.ExtendsUnits O (Z m)) :
    F.ExtendsUnits O (⋃ m, Z m) := fun u hu => by
  choose v D hD hDZ hDO hv hvu using fun m =>
    h m u fun x hx => hu x ⟨hx.1, mem_iUnion_of_mem m hx.2⟩
  obtain ⟨w, hw⟩ := exists_eventuallyEq_iUnion hZ hd v
  refine ⟨w, ⋃ m, D m, isClosed_iUnion_of_finite hD, iUnion_mono hDZ, fun x hx => ?_,
    fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨m, hm⟩ := mem_iUnion.1 hx.1
    exact hDO m ⟨hm, fun h => hx.2 (mem_iUnion_of_mem m h)⟩
  · obtain ⟨m, hm⟩ := mem_iUnion.1 hx
    exact ⟨(hv m x hm).1.congr_of_eventuallyEq (hw m x hm),
      (hw m x hm).self_of_nhds ▸ (hv m x hm).2⟩
  · obtain ⟨m, hm⟩ := mem_iUnion.1 hx.1
    exact (hw m x hm).self_of_nhds.trans (hvu m ⟨hm, fun h => hx.2 (mem_iUnion_of_mem m h)⟩)

private theorem covExtDeriv_congr (hA : A x = B x) (ha : a =ᶠ[𝓝 x] b) (j k : Fin n) :
    F.covExtDeriv A a j k x = F.covExtDeriv B b j k x := by
  rw [covExtDeriv, covExtDeriv, MetricBundle.extDeriv, MetricBundle.extDeriv,
    MetricBundle.deriv_congr_of_eventuallyEq ha, MetricBundle.deriv_congr_of_eventuallyEq ha,
    ha.self_of_nhds, hA]

variable [I.Boundaryless] [I'.Boundaryless] {i : OpenPartialHomeomorph N N'}
  (hi : F.IsIdentification F'.toMetricBundle i) (hx : x ∈ i.source)

private theorem isSmoothAt_covForm (hA : F.IsConnection A) (hf : F.IsSmoothAt f x) :
    F.forms.IsSmoothAt (F.covForm A f) x := by
  rw [← gradient_recentre hA.1]
  exact MetricBundle.IsSmoothAt.gradient (F := (F.recentre hA.1).toMetricBundle) hf

include hi hx

private theorem covForm_comp {f : N' → ℍ[ℝ]} (hf : F'.IsDiffAt f (i x)) :
    F.covForm (A' ∘ i) (f ∘ i) x = F'.covForm A' f (i x) :=
  PiLp.ext fun k => congrArg (· + ⁅A' (i x) k, f (i x)⁆) (hi.deriv_comp hx hf k)

private theorem covExtDeriv_comp (ha : F'.forms.IsDiffAt a' (i x)) (j k : Fin n) :
    F.covExtDeriv (A' ∘ i) (a' ∘ i) j k x = F'.covExtDeriv A' a' j k (i x) :=
  congrArg (· + ⁅A' (i x) j, a' (i x) k⁆ - ⁅A' (i x) k, a' (i x) j⁆) (hi.extDeriv_comp hx ha j k)

omit [I.Boundaryless] [I'.Boundaryless] hi hx in
private theorem covForm_sub (hf : F.IsDiffAt f x) (hg : F.IsDiffAt g x) :
    F.covForm A (fun y => f y - g y) x = F.covForm A f x - F.covForm A g x := PiLp.ext fun k => by
  rw [PiLp.sub_apply, covForm_apply, covForm_apply, covForm_apply, MetricBundle.deriv_sub hf hg,
    Ring.lie_def, Ring.lie_def, Ring.lie_def]
  noncomm_ring

end Local

end QuaternionBundle

variable {T : MetricFrame I N 3} {T' : MetricFrame I' N' 3} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'}

/-- Closed one-forms in dimension three. -/
private theorem covExtDeriv_eq_zero {A a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {x : N}
    (h : ∀ k, F.covExtDeriv A a (k + 1) (k + 2) x = 0) (j k : Fin 3) :
    F.covExtDeriv A a j k x = 0 := by
  have h1 (j k : Fin 3) : F.covExtDeriv A a j k x = -F.covExtDeriv A a k j x := by
    rw [QuaternionBundle.covExtDeriv, QuaternionBundle.covExtDeriv, MetricBundle.extDeriv,
      MetricBundle.extDeriv]
    abel
  obtain rfl | ⟨l, rfl, rfl⟩ | ⟨l, rfl, rfl⟩ :
      k = j ∨ (∃ l, j = l + 1 ∧ k = l + 2) ∨ ∃ l, j = l + 2 ∧ k = l + 1 := by decide +revert
  · have := IsAddTorsionFree.of_isTorsionFree ℝ ℍ[ℝ]
    exact self_eq_neg.1 (h1 k k)
  · exact h l
  · rw [h1, h, neg_zero]

variable [I.Boundaryless] [I'.Boundaryless]

section Linear

variable {i : OpenPartialHomeomorph N N'} {Q O : Set N}
  {R : Set N'} {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {A' a' : N' → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  (h : IsSurgery i Q R) (hi : F.IsIdentification F'.toMetricBundle i) (hO : IsOpen O)
  (hOi : O ⊆ i.source) (hOQ : O ∪ Q = univ) (hAA' : ∀ x ∈ O, A x = A' (i x))
  (hR : F'.IsLocallyRigidOver R) (hA'R : F'.IsFlatOver R A')
include h hi hO hOi hOQ hAA' hR hA'R

/-- **Parallel sections** vanish on both spaces. -/
private theorem eq_zero_of_isSurgery [CompactSpace N]
    (h0 : ∀ f, F.IsTest f → F.covForm A f = 0 → f = 0) {f : N' → ℍ[ℝ]} (hf : F'.IsTest f)
    (hf' : F'.covForm A' f = 0) : f = 0 := by
  have hfR := hR.eq_zero hA'R fun y _ => ⟨hf.isSmooth.isSmoothAt y, hf.re_eq_zero y, congrFun hf' y⟩
  obtain ⟨g, hgO, hgQ⟩ := QuaternionBundle.exists_eventuallyEq (f := f ∘ i) (g := fun _ => 0) hO
    h.isOpen_left fun x hx => hfR _ ((h.mem_iff (hOi hx.1)).2 hx.2)
  have hg (x : N) : F.IsSmoothAt g x ∧ (g x).re = 0 ∧ F.covForm A g x = 0 := by
    rcases (hOQ ▸ mem_univ x : x ∈ O ∪ Q) with hx | hx
    · refine ⟨((hi.isSmoothAt_comp_iff (hOi hx)).2
        (hf.isSmooth.isSmoothAt _)).congr_of_eventuallyEq (hgO x hx), ?_, ?_⟩
      · rw [(hgO x hx).self_of_nhds]
        exact hf.re_eq_zero _
      · rw [QuaternionBundle.covForm_congr (B := A' ∘ i) (hAA' x hx) (hgO x hx),
          QuaternionBundle.covForm_comp hi (hOi hx) (hf.isSmooth.isDiffAt _), hf']
        rfl
    · refine ⟨(MetricBundle.isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq (hgQ x hx), ?_, ?_⟩
      · rw [(hgQ x hx).self_of_nhds]
        rfl
      · exact QuaternionBundle.covForm_eq_zero_of_notMem_tsupport A
          (notMem_tsupport_iff_eventuallyEq.2 (hgQ x hx))
  have hg0 := h0 g ⟨MetricBundle.isSmooth_iff.2 fun x => (hg x).1, .of_compactSpace _,
    fun x => (hg x).2.1⟩ (funext fun x => (hg x).2.2)
  funext y
  rcases (h.union_eq ▸ mem_univ y : y ∈ i.target ∪ R) with hy | hy
  · rw [← i.right_inv hy]
    rcases (hOQ ▸ mem_univ (i.symm y) : i.symm y ∈ O ∪ Q) with hx | hx
    · exact (hgO _ hx).self_of_nhds.symm.trans (congrFun hg0 _)
    · exact hfR _ ((h.mem_iff (i.map_target hy)).2 hx)
  · exact hfR y hy

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N]
  [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N'] [BorelSpace N'] [CompactSpace N]
  [T2Space N] [CompactSpace N'] [T2Space N'] {S : SliceTerm F} {S' : SliceTerm F'} {K : Set N}

/-- **Closed one-forms** are exact on both spaces. -/
private theorem exists_covForm_eq_of_isSurgery (hS : S.IsCarried S' i K) (hKQ : Disjoint K Q)
    (hQ : F.IsLocallyRigidOver Q) (hAQ : F.IsFlatOver Q A) (h1 : ∀ a, F.IsConnection a →
      (∀ x k, F.covExtDeriv A a (k + 1) (k + 2) x + S.deriv A a x k = 0) →
        ∃ f, F.IsTest f ∧ F.covForm A f = a)
    (ha' : F'.IsConnection a')
    (h0 : ∀ y k, F'.covExtDeriv A' a' (k + 1) (k + 2) y + S'.deriv A' a' y k = 0) :
    ∃ f, F'.IsTest f ∧ F'.covForm A' f = a' := by
  have hA := hAQ.1
  have hA' := hA'R.1
  have hQo := h.isOpen_left
  have hOx (x : N) : x ∈ O ∨ x ∈ Q := (hOQ ▸ mem_univ x : x ∈ O ∪ Q)
  -- the primitive over the part of `N'`
  obtain ⟨ξ, hξ⟩ := hR.exists_covForm_eq hA'R ha' fun j k y hy => covExtDeriv_eq_zero (fun k => by
    have h2 := h0 y k
    rwa [S'.deriv_eq_zero_of_notMem hS.isClosed_image hS.dependsOn_image hA' ha'
      (disjoint_right.1 (h.disjoint hS.subset hKQ) hy), PiLp.zero_apply, add_zero] at h2) j k
  -- is cut off
  obtain ⟨U, hU, hQU, hUO⟩ := normal_exists_closure_subset hQo.isClosed_compl hO fun x hx =>
    (hOx x).resolve_right hx
  obtain ⟨ψ, hψ, hψ1, hψ0, -⟩ := exists_isSmoothFunction_one_nhds I hQo.isClosed_compl
    (hQU.trans hU.interior_eq.ge)
  have hUi {x : N} (hx : ψ x ≠ 0) : x ∈ i.source :=
    hOi (hUO (subset_closure (by_contra fun h => hx (hψ0 x h))))
  set ζ : N → ℍ[ℝ] := Q.indicator fun x => ψ x • ξ (i x)
  have hζQ {x : N} (hx : x ∈ Q) : ζ x = ψ x • ξ (i x) := indicator_of_mem hx _
  have hζ0 (x : N) : (ζ x).re = 0 := by
    by_cases hx : x ∈ Q
    · rw [hζQ hx, Quaternion.re_smul, smul_eq_mul, mul_eq_zero]
      by_cases h2 : ψ x = 0
      · exact .inl h2
      · exact .inr (hξ _ ((h.mem_iff (hUi h2)).2 hx)).2.1
    · rw [show ζ x = 0 from indicator_of_notMem hx _]
      rfl
  have hζ (x : N) (hx : x ∈ Q) : F.IsSmoothAt ζ x := by
    by_cases hx' : x ∈ O
    · refine (MetricBundle.IsSmoothAt.smul (hψ.isSmoothFunctionAt x)
        ((hi.isSmoothAt_comp_iff (hOi hx')).2
          (hξ _ ((h.mem_iff (hOi hx')).2 hx)).1)).congr_of_eventuallyEq ?_
      filter_upwards [hQo.mem_nhds hx] with y hy using hζQ hy
    · refine (MetricBundle.isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq ?_
      filter_upwards [hQo.mem_nhds hx, isClosed_closure.isOpen_compl.mem_nhds fun h => hx' (hUO h)]
        with y hy hy'
      rw [hζQ hy, hψ0 y fun h => hy' (subset_closure h), zero_smul, Pi.zero_apply]
  -- and gives a closed one-form on `N`
  set V : Set N := interior {x | ψ x = 1}
  have hV : IsOpen V := isOpen_interior
  have hV1 {x : N} (hx : x ∈ V) : ψ x = 1 := interior_subset (s := {x | ψ x = 1}) hx
  have hVi {x : N} (hx : x ∈ V) : x ∈ O :=
    hUO (subset_closure (by_contra fun h => one_ne_zero ((hV1 hx).symm.trans (hψ0 x h))))
  have hVx (x : N) : x ∈ Q ∨ x ∈ V :=
    or_iff_not_imp_left.2 fun hx => mem_interior_iff_mem_nhds.2
      (eventually_nhdsSet_iff_forall.1 hψ1 x hx)
  have hζV {x : N} (hx : x ∈ Q ∩ V) : ζ =ᶠ[𝓝 x] ξ ∘ i := by
    filter_upwards [hQo.mem_nhds hx.1, hV.mem_nhds hx.2] with y hy hy'
    rw [hζQ hy, hV1 hy', one_smul, Function.comp_apply]
  obtain ⟨a, haQ, haV⟩ := QuaternionBundle.exists_eventuallyEq (f := F.covForm A ζ) (g := a' ∘ i)
    hQo hV fun x hx => by
      have hxi := hOi (hVi hx.2)
      have h2 := hξ _ ((h.mem_iff hxi).2 hx.1)
      rw [QuaternionBundle.covForm_congr (B := A' ∘ i) (hAA' x (hVi hx.2)) (hζV hx),
        QuaternionBundle.covForm_comp hi hxi h2.1.isDiffAt]
      exact h2.2.2
  have ha : F.IsConnection a := by
    refine ⟨MetricBundle.isSmooth_iff.2 fun x => ?_, fun x k => ?_⟩ <;>
      rcases hVx x with hx | hx
    · exact (QuaternionBundle.isSmoothAt_covForm hA (hζ x hx)).congr_of_eventuallyEq (haQ x hx)
    · exact ((hi.forms.isSmoothAt_comp_iff (hOi (hVi hx))).2
        (ha'.1.isSmoothAt _)).congr_of_eventuallyEq (haV x hx)
    · rw [(haQ x hx).self_of_nhds]
      exact QuaternionBundle.re_covForm A (hζ x hx).isDiffAt hζ0 k
    · rw [(haV x hx).self_of_nhds]
      exact ha'.2 _ k
  have hK {x : N} (hx : x ∈ K) : x ∈ V := (hVx x).resolve_left (disjoint_left.1 hKQ hx)
  obtain ⟨η, hη, hηa⟩ := h1 a ha fun x k => by
    rcases hVx x with hx | hx
    · rw [QuaternionBundle.covExtDeriv_congr (B := A) rfl (haQ x hx),
        QuaternionBundle.covExtDeriv_covForm (hA.1.isDiffAt x) (hζ x hx),
        hAQ.2 _ _ x hx, S.deriv_eq_zero_of_notMem hS.isClosed hS.dependsOn hA ha
          (disjoint_right.1 hKQ hx), PiLp.zero_apply, add_zero, Ring.lie_def, zero_mul, mul_zero,
        sub_zero]
    · have hxi := hOi (hVi hx)
      rw [QuaternionBundle.covExtDeriv_congr (B := A' ∘ i) (hAA' x (hVi hx)) (haV x hx),
        QuaternionBundle.covExtDeriv_comp hi hxi (ha'.1.isDiffAt _),
        ← hS.deriv_eq hA ha hA' ha' (fun y hy => (hAA' y (hVi (hK hy))).symm)
          (fun y hy => (haV y (hK hy)).self_of_nhds.symm) hxi, h0]
  -- whose primitive is the given one over `Q`
  have hηζ {x : N} (hx : x ∈ Q) : η x = ζ x := by
    refine sub_eq_zero.1 (hQ.eq_zero (f := fun x => η x - ζ x) hAQ (fun y hy => ⟨?_, ?_, ?_⟩) x hx)
    · exact (ContMDiffAt.sub (hη.isSmooth.isSmoothAt y) (hζ y hy)).congr_of_eventuallyEq
        (.of_forall fun z => map_sub _ _ _)
    · rw [Quaternion.re_sub, hη.re_eq_zero, hζ0, sub_zero]
    · rw [QuaternionBundle.covForm_sub (hη.isSmooth.isDiffAt y) (hζ y hy).isDiffAt, hηa,
        (haQ y hy).self_of_nhds, sub_self]
  have hiV : IsOpen (i '' V) := i.isOpen_image_of_subset_source hV fun x hx => hOi (hVi hx)
  have hs {x : N} (hx : x ∈ V) : (η ∘ i.symm) ∘ i =ᶠ[𝓝 x] η := by
    filter_upwards [i.open_source.mem_nhds (hOi (hVi hx))] with y hy
    exact congrArg η (i.left_inv hy)
  obtain ⟨g, hgR, hgV⟩ := QuaternionBundle.exists_eventuallyEq (f := ξ) (g := η ∘ i.symm)
    h.isOpen_right hiV (by
      rintro _ ⟨hy, x, hx, rfl⟩
      have hxQ := (h.mem_iff (hOi (hVi hx))).1 hy
      refine Eq.trans ?_ (hs hx).self_of_nhds.symm
      rw [hηζ hxQ, hζQ hxQ, hV1 hx, one_smul])
  have hg (y : N') : F'.IsSmoothAt g y ∧ (g y).re = 0 ∧ F'.covForm A' g y = a' y := by
    by_cases hy : y ∈ R
    · obtain ⟨h2, h3, h4⟩ := hξ y hy
      exact ⟨h2.congr_of_eventuallyEq (hgR y hy), (hgR y hy).self_of_nhds ▸ h3,
        (QuaternionBundle.covForm_congr rfl (hgR y hy)).trans h4⟩
    have hyi := (h.union_eq ▸ mem_univ y : y ∈ i.target ∪ R).resolve_right hy
    obtain ⟨x, hx, rfl⟩ := i.image_source_eq_target ▸ hyi
    have hxV := (hVx x).resolve_left fun h2 => hy ((h.mem_iff hx).2 h2)
    have h2 : F'.IsSmoothAt (η ∘ i.symm) (i x) := (hi.isSmoothAt_comp_iff hx).1
      ((hη.isSmooth.isSmoothAt x).congr_of_eventuallyEq (hs hxV))
    have h3 := hgV _ (mem_image_of_mem i hxV)
    refine ⟨h2.congr_of_eventuallyEq h3, h3.self_of_nhds ▸ hη.re_eq_zero _, ?_⟩
    rw [QuaternionBundle.covForm_congr (B := A') rfl h3, ← QuaternionBundle.covForm_comp hi hx
      h2.isDiffAt, QuaternionBundle.covForm_congr (B := A) (hAA' x (hVi hxV)).symm (hs hxV), hηa]
    exact (haV x hxV).self_of_nhds
  exact ⟨g, ⟨MetricBundle.isSmooth_iff.2 fun y => (hg y).1, .of_compactSpace _,
    fun y => (hg y).2.1⟩, funext fun y => (hg y).2.2⟩

end Linear

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N] [CompactSpace N]
  [T2Space N] {S : SliceTerm F} {K Q : Set N}

/-- **Critical connections are flat** where the term does not see them. -/
theorem SliceTerm.IsCritical.isFlatOver {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : S.IsCritical A)
    (hK : IsClosed K) (hS : DependsOn S.majorant.toFun K) (hKQ : Disjoint K Q) :
    F.IsFlatOver Q A := by
  refine ⟨hA.1, fun j k x hx => ?_⟩
  have h1 (i : Fin 3) : F.curvature A (i + 1) (i + 2) x = 0 := by
    have h2 := hA.2 i x
    rwa [S.toFun_eq_zero_of_notMem hK hS hA.1 (disjoint_right.1 hKQ hx), PiLp.zero_apply,
      add_zero] at h2
  obtain rfl | ⟨l, rfl, rfl⟩ | ⟨l, rfl, rfl⟩ :
      k = j ∨ (∃ l, j = l + 1 ∧ k = l + 2) ∨ ∃ l, j = l + 2 ∧ k = l + 1 := by decide +revert
  · have := IsAddTorsionFree.of_isTorsionFree ℝ ℍ[ℝ]
    exact self_eq_neg.1 (F.curvature_swap A k k x)
  · exact h1 l
  · rw [F.curvature_swap, h1, neg_zero]

variable [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N'] [BorelSpace N'] [CompactSpace N']
  [T2Space N'] {S' : SliceTerm F'} {i : OpenPartialHomeomorph N N'} {R : Set N'}

namespace SliceTerm.IsCarried

variable (hS : S.IsCarried S' i K) (hi : F.IsIdentification F'.toMetricBundle i)
  (h : IsSurgery i Q R) (hKQ : Disjoint K Q) {O : Set N} (hOi : closure O ⊆ i.source)
  (hOQ : O ∪ Q = univ) (hP : F.IsLocallyRigidOver (O ∩ Q)) (hE : F.ExtendsUnits O Q)
  {Θ : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hΘ : F.IsFlatOver Q Θ)
include hS hi h hKQ hOi hOQ hP hE hΘ

/-- **Critical connections** come from critical connections on the other orbifold. -/
private theorem exists_isCritical {A' : N' → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hA' : S'.IsCritical A') : ∃ A U, S.IsCritical A ∧ IsOpen U ∧ U ⊆ i.source ∧ U ∪ Q = univ ∧
      ∀ x ∈ U, A x = A' (i x) := by
  have hQo := h.isOpen_left
  have hOi' : O ⊆ i.source := subset_closure.trans hOi
  have hOx (x : N) : x ∈ O ∨ x ∈ Q := (hOQ ▸ mem_univ x : x ∈ O ∪ Q)
  obtain ⟨B, hB, hBA⟩ := QuaternionBundle.exists_isConnection_comp hi hA'.1 isClosed_closure hOi
  obtain ⟨u, hu⟩ := hP.exists_isTransformOver (hΘ.mono inter_subset_right) ⟨hB, fun j k x hx => by
    have h1 := (h.mem_iff (hOi' hx.1)).2 hx.2
    rw [QuaternionBundle.curvature_congr (hBA x (subset_closure hx.1)),
      QuaternionBundle.curvature_comp hi (hOi' hx.1) (hA'.1.1.isDiffAt _)]
    exact (hA'.isFlatOver hS.isClosed_image hS.dependsOn_image
      (h.disjoint hS.subset hKQ)).2 j k _ h1⟩
  obtain ⟨v, D, hD, hDQ, hDO, hv, hvu⟩ := hE u fun x hx => ⟨(hu x hx).1, (hu x hx).2.1⟩
  obtain ⟨A, hAQ, hAD⟩ := QuaternionBundle.exists_eventuallyEq (f := F.gaugeTransform v Θ) (g := B)
    hQo hD.isOpen_compl fun x hx => by
      have h1 : v =ᶠ[𝓝 x] u := by
        filter_upwards [(hQo.sdiff hD).mem_nhds hx] with y hy using hvu hy
      rw [← (hu x ⟨hDO hx, hx.1⟩).2.2]
      refine PiLp.ext fun k => ?_
      rw [QuaternionBundle.gaugeTransform_apply, QuaternionBundle.gaugeTransform_apply,
        MetricBundle.deriv_congr_of_eventuallyEq h1, h1.self_of_nhds]
  have hDx (x : N) : x ∈ Q ∨ x ∈ Dᶜ := or_iff_not_imp_left.2 fun hx hx' => hx (hDQ hx')
  have hDO' {x : N} (hx : x ∈ Dᶜ) : x ∈ O := (hOx x).elim id fun h => hDO ⟨h, hx⟩
  have hA : F.IsConnection A := by
    have h1 (x : N) (hx : x ∈ Q) := hΘ.1.isSmoothAt_gaugeTransform (u := v) (x := x) <| by
      filter_upwards [hQo.mem_nhds hx] with y hy using hv y hy
    refine ⟨MetricBundle.isSmooth_iff.2 fun x => ?_, fun x k => ?_⟩ <;> rcases hDx x with hx | hx
    · exact (h1 x hx).1.congr_of_eventuallyEq (hAQ x hx)
    · exact (hB.1.isSmoothAt x).congr_of_eventuallyEq (hAD x hx)
    · rw [(hAQ x hx).self_of_nhds]
      exact (h1 x hx).2 k
    · rw [(hAD x hx).self_of_nhds]
      exact hB.2 x k
  have hAA' {x : N} (hx : x ∈ Dᶜ) : A =ᶠ[𝓝 x] A' ∘ i :=
    (hAD x hx).trans (hBA x (subset_closure (hDO' hx)))
  refine ⟨A, Dᶜ, ⟨hA, fun k x => ?_⟩, hD.isOpen_compl, fun x hx => hOi' (hDO' hx),
    eq_univ_of_forall fun x => (hDx x).symm, fun x hx => (hAA' hx).self_of_nhds⟩
  by_cases hx : x ∈ Q
  · rw [QuaternionBundle.curvature_congr (hAQ x hx), QuaternionBundle.curvature_gaugeTransform
      (hΘ.1.1.isDiffAt x) (hv x hx).1 (norm_ne_zero_iff.1 (by simp [(hv x hx).2])), hΘ.2 _ _ x hx,
      S.toFun_eq_zero_of_notMem hS.isClosed hS.dependsOn hA (disjoint_right.1 hKQ hx)]
    simp
  · have hxD := (hDx x).resolve_left hx
    have hxi := hOi' (hDO' hxD)
    rw [QuaternionBundle.curvature_congr (hAA' hxD), QuaternionBundle.curvature_comp hi hxi
      (hA'.1.1.isDiffAt _), ← hS.toFun_eq hA hA'.1 (fun y hy => ?_) x hxi]
    · exact hA'.2 k _
    · exact (hAA' ((hDx y).resolve_left (disjoint_left.1 hKQ hy))).self_of_nhds.symm

/-- **Regular terms** are carried to regular terms. -/
theorem isRegular (hQ : F.IsLocallyRigidOver Q) (hR : F'.IsLocallyRigidOver R) (hr : S.IsRegular) :
    S'.IsRegular := by
  refine isRegular_iff.2 fun A' hA' => ?_
  obtain ⟨A, U, hA, hU, hUi, hUQ, hAA'⟩ := hS.exists_isCritical hi h hKQ hOi hOQ hP hE hΘ hA'
  obtain ⟨h1, h2⟩ := isRegular_iff.1 hr A hA
  have hA'R := hA'.isFlatOver hS.isClosed_image hS.dependsOn_image (h.disjoint hS.subset hKQ)
  exact ⟨fun f hf hf' => eq_zero_of_isSurgery h hi hU hUi hUQ hAA' hR hA'R h1 hf hf',
    fun a ha h0 => exists_covForm_eq_of_isSurgery h hi hU hUi hUQ hAA' hR hA'R hS hKQ hQ
      (hA.isFlatOver hS.isClosed hS.dependsOn hKQ) h2 ha h0⟩

end SliceTerm.IsCarried

end FurtherProofs.Orbifold
