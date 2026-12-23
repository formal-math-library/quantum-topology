/-
Holomorphic discs with one pole, and the residue there.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Bounds.TamedSolution
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Members
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.NearDiscs
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.SimpleZeros

/-!
# Discs with one pole

Let a function `f` be holomorphic on an open part of a manifold, with onto derivative and a closed
set of zeros.  Where a holomorphic disc meets the zeros the function `1 / f` has a pole along it.
Near a disc with one pole, a simple one, all holomorphic discs have one pole, near the given one and
with a residue near the given one.

## Main definitions

* `SymplecticKhovanov.planeForm e v`: the strip `v`, read in a vector space, as a function of a
  complex variable.
* `SeidelSmith.IsHolomorphicFunction J O f`: functions that are holomorphic on an open part.
* `SeidelSmith.IsPoleFunction J O f`: the function `f`.
* `SeidelSmith.HasResidue O f v a r`: the map `v` of the strip has one pole `a` with residue `r`.
* `SeidelSmith.residueAlong O f p v`: the residue of `p / f` along `v`.

## Main results

* `SeidelSmith.HasResidue.unique`: the pole and the residue are unique.
* `SeidelSmith.IsPoleFunction.eventually_exists_hasResidue`: the pole of a nearby disc.
-/

open Set Metric Filter HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace SymplecticKhovanov

/-- The strip `v`, read in the vector space, as a function of a complex variable. -/
def planeForm {X W : Type*} (e : X → W) (v : ℝ × ℝ → X) : ℂ → W :=
  (e ∘ v) ∘ Complex.equivRealProdCLM

end SymplecticKhovanov

namespace SeidelSmith

open SymplecticKhovanov

/-- The map `v` of the strip has one pole, at the inner point `a`, and its residue is `r`: the point
`a` is the only one at which `v` meets the zeros of the function `f` on `O`, and there `1 / f` has
the residue `r` along `v`. -/
structure HasResidue {X : Type*} (O : Set X) (f : X → ℂ) (v : ℝ × ℝ → X) (a r : ℂ) : Prop where
  re_mem : a.re ∈ Ioo (0 : ℝ) 1
  eq_zero_iff : ∀ z : ℂ, z.re ∈ Icc (0 : ℝ) 1 →
    (v (Complex.equivRealProdCLM z) ∈ O ∧ planeForm f v z = 0 ↔ z = a)
  ne_zero : r ≠ 0
  hasDerivAt : HasDerivAt (planeForm f v) r⁻¹ a

/-- The pole and the residue are unique. -/
theorem HasResidue.unique {X : Type*} {O : Set X} {f : X → ℂ} {v : ℝ × ℝ → X} {a a' r r' : ℂ}
    (h : HasResidue O f v a r) (h' : HasResidue O f v a' r') : a = a' ∧ r = r' := by
  obtain rfl : a = a' := (h'.eq_zero_iff a (Ioo_subset_Icc_self h.re_mem)).1
    ((h.eq_zero_iff a (Ioo_subset_Icc_self h.re_mem)).2 rfl)
  exact ⟨rfl, inv_injective (h.hasDerivAt.unique h'.hasDerivAt)⟩

open Classical in
/-- The residue of `p / f` along a map of the strip with one pole; zero for other maps. -/
def residueAlong {X : Type*} (O : Set X) (f p : X → ℂ) (v : ℝ × ℝ → X) : ℂ :=
  if h : ∃ q : ℂ × ℂ, HasResidue O f v q.1 q.2 then
    h.choose.2 * p (v (Complex.equivRealProdCLM h.choose.1)) else 0

theorem HasResidue.residueAlong_eq {X : Type*} {O : Set X} {f : X → ℂ} {v : ℝ × ℝ → X} {a r : ℂ}
    (h : HasResidue O f v a r) (p : X → ℂ) :
    residueAlong O f p v = r * p (v (Complex.equivRealProdCLM a)) := by
  have h' : ∃ q : ℂ × ℂ, HasResidue O f v q.1 q.2 := ⟨(a, r), h⟩
  obtain ⟨h1, h2⟩ := h'.choose_spec.unique h
  rw [residueAlong, dif_pos h', h1, h2]

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- On the open subset `O` the function `f` is holomorphic for the structures `J`. -/
structure IsHolomorphicFunction (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (O : Set X) (f : X → ℂ) :
    Prop where
  isOpen : IsOpen O
  contMDiffOn : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ f O
  holomorphic : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ O, ∀ v : TangentSpace 𝓘(ℝ, Fin d → ℂ) x,
    derivAt f x (J s x v) = Complex.I * derivAt f x v

/-- On the open subset `O` the function `f` is holomorphic for the structures `J`, with onto
derivative, and its zeros there are a closed subset of the manifold. -/
structure IsPoleFunction (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (O : Set X) (f : X → ℂ) :
    Prop extends IsHolomorphicFunction J O f where
  isClosed : IsClosed {x | x ∈ O ∧ f x = 0}
  surjective : ∀ x ∈ O, Function.Surjective (derivAt (E := Fin d → ℂ) f x)

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {O : Set X}
  {f : X → ℂ} {u w : C(closedBall (0 : ℂ) 1, X)} {l : Filter C(closedBall (0 : ℂ) 1, X)} {z a r : ℂ}

/-- Along a holomorphic disc the function is holomorphic. -/
theorem IsHolomorphicFunction.differentiableAt_planeForm (hf : IsHolomorphicFunction J O f)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u)
    (hz : z.re ∈ Ioo (0 : ℝ) 1) (hzO : stripForm u (Complex.equivRealProdCLM z) ∈ O) :
    DifferentiableAt ℂ (planeForm f (stripForm u)) z := by
  set q := Complex.equivRealProdCLM z with hq
  have hqs : q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨hz, mem_univ _⟩
  have hd : DifferentiableAt ℝ (f ∘ stripForm u) q :=
    (((hf.contMDiffOn.contMDiffAt (hf.isOpen.mem_nhds hzO)).comp q
      ((StripDisc.contMDiffOn_stripForm hu.1).contMDiffAt
        ((isOpen_Ioo.prod isOpen_univ).mem_nhds hqs))).mdifferentiableAt
          (by simp)).differentiableAt
  have hI := StripDisc.stripForm_equation (p := q) hJ.1 hu hf.isOpen hf.contMDiffOn
    (A := fun _ _ => (Complex.I • ContinuousLinearMap.id ℝ ℂ))
    (fun s hs x hx v => hf.holomorphic s (Ioo_subset_Icc_self hs) x hx v) hz hzO
  have h1 : HasFDerivAt (planeForm f (stripForm u)) ((fderiv ℝ (f ∘ stripForm u) q).comp
      (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)) z :=
    hd.hasFDerivAt.comp z Complex.equivRealProdCLM.hasFDerivAt
  refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨h1.differentiableAt, ?_⟩
  rw [h1.fderiv]
  have h2 : fderiv ℝ (f ∘ stripForm u) q (1, 0) =
      -(Complex.I * fderiv ℝ (f ∘ stripForm u) q (0, 1)) := eq_neg_of_add_eq_zero_left hI
  simp [h2, ← mul_assoc]

/-- **The pole of a nearby disc.**  In every small closed disc about the pole of a holomorphic disc,
on which `f` is defined, the holomorphic discs nearby have one pole, with a residue near the given
one; they have no other pole. -/
theorem IsPoleFunction.eventually_exists_hasResidue (hf : IsPoleFunction J O f)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hw : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J w)
    (hl : IsNearOff {x | x ∈ O ∧ f x = 0} w l) (h : HasResidue O f (stripForm w) a r) {R : ℝ}
    (hR : 0 < R) (hRO : ∀ z ∈ closedBall a R, z.re ∈ Ioo (0 : ℝ) 1 ∧
      stripForm w (Complex.equivRealProdCLM z) ∈ O) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in l, IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u →
      (∀ z ∈ closedBall a R, stripForm u (Complex.equivRealProdCLM z) ∈ O) ∧
      ∃ b ∈ ball a R, ∃ s, HasResidue O f (stripForm u) b s ∧ ‖b - a‖ < ε ∧ ‖s - r‖ < ε := by
  have hdiff : ∀ {u : C(closedBall (0 : ℂ) 1, X)}, IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u →
      (∀ z ∈ closedBall a R, stripForm u (Complex.equivRealProdCLM z) ∈ O) →
        DiffContOnCl ℂ (planeForm f (stripForm u)) (ball a R) := fun hu huO =>
    DifferentiableOn.diffContOnCl (by
      rw [closure_ball a hR.ne']
      exact fun z hz => (hf.differentiableAt_planeForm hJ hu (hRO z hz).1
        (huO z hz)).differentiableWithinAt)
  have hinv : ∃ ε' > 0, ε' ≤ ε ∧ ∀ c : ℂ, ‖c - r⁻¹‖ < ε' → ‖c⁻¹ - r‖ < ε := by
    obtain ⟨ε', hε', h'⟩ := Metric.continuousAt_iff.1
      (continuousAt_inv₀ (inv_ne_zero h.ne_zero)) ε hε
    refine ⟨min ε' ε, lt_min hε' hε, min_le_right _ _, fun c hc => ?_⟩
    have := h' (x := c) (by rw [dist_eq_norm]; exact hc.trans_le (min_le_left _ _))
    rwa [inv_inv, dist_eq_norm] at this
  obtain ⟨ε', hε', hεε, hinv⟩ := hinv
  obtain ⟨δ, hδ, hnear⟩ := exists_simple_zero_near hR (hdiff hw fun z hz => (hRO z hz).2)
    h.hasDerivAt (inv_ne_zero h.ne_zero) (fun z hz => by
      rw [← h.eq_zero_iff z (Ioo_subset_Icc_self (hRO z hz).1)]
      exact (and_iff_right (hRO z hz).2).symm) hε'
  have hstrip : ∀ {z : ℂ}, z.re ∈ Icc (0 : ℝ) 1 → Complex.equivRealProdCLM z ∈ strip :=
    fun hz => ⟨hz, mem_univ _⟩
  have hclose : ∀ᶠ u in l, ∀ q ∈ Complex.equivRealProdCLM '' closedBall a R,
      stripForm u q ∈ O ∧ ‖f (stripForm u q) - f (stripForm w q)‖ < δ := by
    refine hl.eventually_forall (P := fun q x => x ∈ O ∧ ‖f x - f (stripForm w q)‖ < δ)
      ((isCompact_closedBall a R).image Complex.equivRealProdCLM.continuous) ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact hstrip (Ioo_subset_Icc_self (hRO z hz).1)
    · rintro _ ⟨z, hz, rfl⟩
      have hc := hf.contMDiffOn.continuousOn.continuousAt (hf.isOpen.mem_nhds (hRO z hz).2)
      have hc' : ContinuousAt (stripForm w) (Complex.equivRealProdCLM z) :=
        (StripDisc.continuousOn_stripForm w).continuousAt (prod_mem_nhds
          (Icc_mem_nhds (hRO z hz).1.1 (hRO z hz).1.2) univ_mem)
      rw [← nhds_prod_eq]
      filter_upwards [continuousAt_snd.eventually_mem (hf.isOpen.mem_nhds (hRO z hz).2),
        ContinuousAt.eventually_lt (((hc.comp_of_eq continuousAt_snd rfl).sub
          ((hc.comp hc').comp_of_eq continuousAt_fst rfl)).norm) continuousAt_const
            (by simpa using hδ)] with p h1 h2 _
      exact ⟨h1, h2⟩
  have hopen : IsOpen (Complex.equivRealProdCLM '' ball a R) :=
    Complex.equivRealProdCLM.toHomeomorph.isOpenMap _ isOpen_ball
  have hother := hl.eventually_forall_mem_of_mem hf.isClosed hopen fun q hq hqD =>
    ⟨a, mem_ball_self hR, by
      have := (h.eq_zero_iff (Complex.equivRealProdCLM.symm q) (by
        rw [StripDisc.re_equivRealProdCLM_symm]; exact hq.1)).1 (by
          rwa [planeForm, Function.comp_apply, Function.comp_apply,
            ContinuousLinearEquiv.apply_symm_apply])
      rw [← this, ContinuousLinearEquiv.apply_symm_apply]⟩
  filter_upwards [hclose, hother] with u hu1 hu2 hu
  have huO := fun z (hz : z ∈ closedBall a R) => (hu1 _ (mem_image_of_mem _ hz)).1
  obtain ⟨b, hbε, hbR, hb0, hbd, hbd'⟩ := hnear _ (hdiff hu huO) fun z hz =>
    (hu1 _ (mem_image_of_mem _ hz)).2
  refine ⟨huO, b, hbR, (deriv (planeForm f (stripForm u)) b)⁻¹, ⟨(hRO b (ball_subset_closedBall
    hbR)).1, fun z hz => ⟨fun hz0 => ?_, ?_⟩, inv_ne_zero hbd, ?_⟩, ?_, hinv _ hbd'⟩
  · obtain ⟨z', hz', hzz⟩ := hu2 _ (hstrip hz) hz0
    obtain rfl := Complex.equivRealProdCLM.injective hzz
    exact (hb0 _ (ball_subset_closedBall hz')).1 hz0.2
  · rintro rfl
    exact ⟨huO _ (ball_subset_closedBall hbR), (hb0 _ (ball_subset_closedBall hbR)).2 rfl⟩
  · rw [inv_inv]
    exact ((hdiff hu huO).differentiableAt isOpen_ball hbR).hasDerivAt
  · exact (mem_ball_iff_norm.1 hbε).trans_le hεε

/-- The holomorphic discs near a disc with one pole have one pole, near the given one and with a
residue near the given one. -/
theorem IsPoleFunction.eventually_hasResidue (hf : IsPoleFunction J O f)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hw : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J w)
    (hl : IsNearOff {x | x ∈ O ∧ f x = 0} w l) (h : HasResidue O f (stripForm w) a r) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ u in l, IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u →
      ∃ b s, HasResidue O f (stripForm u) b s ∧ ‖b - a‖ < ε ∧ ‖s - r‖ < ε := by
  have hO : (fun z => stripForm w (Complex.equivRealProdCLM z)) ⁻¹' O ∈ 𝓝 a := by
    refine ContinuousAt.preimage_mem_nhds ?_ (hf.isOpen.mem_nhds
      ((h.eq_zero_iff a (Ioo_subset_Icc_self h.re_mem)).2 rfl).1)
    exact ContinuousAt.comp (f := Complex.equivRealProdCLM) (g := stripForm w)
      ((StripDisc.continuousOn_stripForm w).continuousAt (prod_mem_nhds
        (Icc_mem_nhds h.re_mem.1 h.re_mem.2) univ_mem))
          Complex.equivRealProdCLM.continuous.continuousAt
  obtain ⟨R, hR0, hR⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem
    ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds h.re_mem) hO)
  filter_upwards [hf.eventually_exists_hasResidue hJ hw hl h hR0 (fun z hz => hR hz) hε] with u hu
    huJ
  obtain ⟨-, b, -, s, hs⟩ := hu huJ
  exact ⟨b, s, hs⟩

end SeidelSmith
