/-
Mapping tori of surfaces as marked manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Label
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.MappingTorus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SecondSurface
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.Surgered
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Weights
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Topology.MappingTorus.Restrict
import Canon.Lemmas.TorusBundle.Existence

/-!
# Mapping tori as marked manifolds

The mapping torus of a diffeomorphism of a closed surface has a closed curve that runs straight over
points which the diffeomorphism fixes, and along a label.  The bundle dual to it is odd on the fibre
if the number of these points is odd.  A map from the surface to the circle that the diffeomorphism
keeps grades the mapping torus.

## Main results

* `InstantonKnot.exists_marked_of_diffeomorph`: mapping tori as marked manifolds.
* `InstantonKnot.isNull_of_isLabel`: the grading is dual to nothing, or to a torus on which the
  bundle is odd.
-/

open Set Topology Function
open scoped Manifold ContDiff
open InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

section General

variable {S Y : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {q : S × ℝ → Y} {θ : Y → ℂ}

/-- A closed curve under a local diffeomorphism is transverse to the fibre of a map to the circle if
it crosses it with speed. -/
theorem isTransverseCurve_range_comp [T2Space Y]
    (hq : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ q)
    (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) {β : ℝ → S × ℝ}
    (hβ : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ β)
    (hi : ∀ s t, q (β s) = q (β t) ↔ Circle.exp s = Circle.exp t)
    (h0 : ∀ t, mfderiv 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) β t (1 : ℝ) ≠ 0)
    (h1 : ∀ t, θ (q (β t)) = 1 → deriv (fun s => (θ (q (β s))).im) t ≠ 0) :
    IsTransverseCurve (𝓡 3) θ (range (q ∘ β)) := by
  let c : Circle → Y := fun z => q (β (Complex.arg z))
  have hc : c ∘ Circle.exp = q ∘ β := funext fun s => (hi _ _).2 (Circle.exp_arg _)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (q ∘ β) := hq.contMDiff.comp hβ
  have hcs : ContMDiff (𝓡 1) (𝓡 3) ∞ c := by
    rwa [← Manifold.isLocalDiffeomorph_circleExp.contMDiff_comp_iff Circle.exp_surjective, hc]
  refine ⟨1, fun _ => ⟨c, hcs⟩, fun _ => ?_, fun k l hkl => absurd (Subsingleton.elim k l) hkl, ?_,
    fun _ t => ?_⟩
  · refine (hcs.continuous.isClosedEmbedding fun z z' h => ?_).isEmbedding
    rw [← Circle.exp_arg z, ← Circle.exp_arg z']
    exact (hi _ _).1 h
  · rw [iUnion_const, ← hc]
    exact Circle.exp_surjective.range_comp c
  · change mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (c ∘ Circle.exp) t (1 : ℝ) ≠ 0 ∧ (θ ((c ∘ Circle.exp) t) = 1 →
      Manifold.angularForm (𝓡 3) θ ((c ∘ Circle.exp) t)
        (fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (c ∘ Circle.exp) t (1 : ℝ)) ≠ 0)
    rw [hc]
    refine ⟨fun h2 => h0 t (((hq (β t)).bijective_mfderiv (by simp)).injective ?_),
      fun h2 h3 => h1 t h2 ?_⟩
    · rw [mfderiv_comp t (hq.contMDiff.mdifferentiableAt (by simp))
        (hβ.mdifferentiableAt (by simp))] at h2
      exact h2.trans (map_zero _).symm
    · have h4 := Complex.imCLM.hasFDerivAt.hasMFDerivAt.comp t
        ((hθ.mdifferentiableAt (by simp) : MDifferentiableAt _ _ _ (q (β t))).hasMFDerivAt.comp t
          (hγ.mdifferentiableAt (by simp) : MDifferentiableAt _ _ _ t).hasMFDerivAt)
      have h5 : (2 * Real.pi)⁻¹ * (starRingEnd ℂ (θ (q (β t))) * (show ℂ from
        mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ (q (β t)) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (q ∘ β) t (1 : ℝ)))).im = 0 := h3
      rw [show θ (q (β t)) = 1 from h2, map_one, one_mul] at h5
      rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv]
      exact (DFunLike.congr_fun h4.mfderiv (1 : ℝ)).trans
        ((mul_eq_zero.1 h5).resolve_left (by positivity))

variable [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 3) ∞ Y] {oS : Manifold.Orientation (𝓡 2) S}
  {oY : Manifold.Orientation (𝓡 3) Y} {f : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S} {P : Set S} {e : S → ℂ}
  {η : Circle → S × ℝ} {L : Set (S × ℝ)}

/-- The points of a mapping torus on the line over a fixed point. -/
theorem apply_eq_iff_of_apply_eq (hq : Manifold3.IsMappingTorusMap oS f oY q) {p : S}
    (hp : f p = p) {t : ℝ} {x : S × ℝ} : q (p, t) = q x ↔ ∃ n : ℤ, x = (p, t + n) := by
  have h (n : ℤ) : (f.toHomeomorph ^ n) p = p :=
    MappingTorusB.zpow_apply_of_semiconj (φ' := .refl Unit) (ι := fun _ => p) (fun _ => hp) n ()
  simp only [hq.apply_eq_iff, h]

/-- A label is embedded in a mapping torus. -/
theorem IsLabel.injective_comp (hη : IsLabel P e η) (hq : Manifold3.IsMappingTorusMap oS f oY q) :
    Injective (q ∘ η) := fun z z' h => by
  have h1 : ∀ z, (η z).2 ∈ Ico (0 : ℝ) (0 + 1) := fun z => by
    obtain ⟨h, h'⟩ := hη.snd_mem z
    constructor <;> linarith
  exact hη.injective (hq.isPresentation.injOn_Ico 0 (h1 z) (h1 z') h)

/-- The line over a fixed point is a closed curve. -/
theorem isTransverseCurve_line [T2Space Y] (hq : Manifold3.IsMappingTorusMap oS f oY q)
    (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) {p : S} (hp : f p = p)
    (h1 : ∀ t, θ (q (p, t)) = 1 → deriv (fun s => (θ (q (p, s))).im) t ≠ 0) :
    IsTransverseCurve (𝓡 3) θ (range fun t => q (p, t)) := by
  have hπ : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero Real.two_pi_pos.ne'
  have hc : ContDiff ℝ ∞ fun s : ℝ => (2 * Real.pi)⁻¹ * s := contDiff_const.mul contDiff_id
  have h2 : range (q ∘ fun s : ℝ => (p, (2 * Real.pi)⁻¹ * s)) = range fun t => q (p, t) :=
    (mul_left_surjective₀ hπ).range_comp fun t => q (p, t)
  rw [← h2]
  refine isTransverseCurve_range_comp hq.isLocalDiffeomorph hθ (contMDiff_const.prodMk hc.contMDiff)
    (fun s t => ?_) (fun t h => ?_) fun t h h3 => ?_
  · rw [apply_eq_iff_of_apply_eq hq hp, eq_comm (a := Circle.exp s), Circle.exp_eq_exp]
    refine exists_congr fun n => ?_
    rw [Prod.mk.injEq]
    field_simp
    simp
  · rw [mfderiv_prodMk mdifferentiableAt_const (hc.contMDiff.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv] at h
    have h3 : deriv (fun s : ℝ => (2 * Real.pi)⁻¹ * s) t = 0 :=
      fderiv_apply_one_eq_deriv.symm.trans (congrArg Prod.snd h)
    simp at h3
  · exact h1 _ h ((smul_eq_zero.1 ((deriv_comp_mul_left (2 * Real.pi)⁻¹
      (fun s => (θ (q (p, s))).im) t).symm.trans h3)).resolve_left hπ)

/-- The lines over fixed points and a label make up a closed curve. -/
theorem isTransverseCurve_lines [T2Space Y] (hq : Manifold3.IsMappingTorusMap oS f oY q)
    (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) (hP : P.Finite) (hfP : ∀ p ∈ P, f p = p)
    (h1 : ∀ p ∈ P, ∀ t, θ (q (p, t)) = 1 → deriv (fun s => (θ (q (p, s))).im) t ≠ 0)
    (hL : L = ∅ ∨ ∃ η, IsLabel P e η ∧ L = range η ∧ ∀ t, θ (q (η (Circle.exp t))) = 1 →
      deriv (fun s => (θ (q (η (Circle.exp s)))).im) t ≠ 0) :
    IsTransverseCurve (𝓡 3) θ (q '' (P ×ˢ univ ∪ L)) := by
  have hoff : ∀ p ∈ P, ∀ t x, q (p, t) = q x → x.1 = p := fun p hp t x h => by
    obtain ⟨n, rfl⟩ := (apply_eq_iff_of_apply_eq hq (hfP p hp)).1 h
    rfl
  have h2 : IsTransverseCurve (𝓡 3) θ (q '' (P ×ˢ univ)) := by
    refine hP.induction_on_subset _ ?_ fun {p Q} hp _ hpQ ih => ?_
    · rw [empty_prod, image_empty]
      exact ⟨0, Fin.elim0, fun k => k.elim0, fun k => k.elim0, by simp, fun k => k.elim0⟩
    rw [insert_prod, image_union, image_univ, ← range_comp]
    refine isTransverseCurve_union (isTransverseCurve_line hq hθ (hfP p hp) (h1 p hp)) ih ?_
    rw [disjoint_left]
    rintro _ ⟨t, rfl⟩ ⟨x, hx, h⟩
    exact hpQ (hoff p hp t x h.symm ▸ hx.1)
  rcases hL with rfl | ⟨η, hη, rfl, h3⟩
  · rwa [union_empty]
  have h4 : range (q ∘ η ∘ Circle.exp) = q '' range η := by
    rw [← comp_assoc, Circle.exp_surjective.range_comp, range_comp]
  rw [image_union]
  refine isTransverseCurve_union h2 (h4 ▸ isTransverseCurve_range_comp hq.isLocalDiffeomorph hθ
    (hη.contMDiff.comp Manifold.isLocalDiffeomorph_circleExp.contMDiff)
      (fun s t => (hη.injective_comp hq).eq_iff) hη.mfderiv_ne_zero h3) ?_
  rw [disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨_, ⟨z, rfl⟩, h⟩
  exact hη.fst_notMem z (hoff x.1 hx.1 x.2 _ h.symm ▸ hx.1)

/-- The bundle dual to this curve is odd on the fibre of the mapping torus. -/
theorem isOddSurface_of_isMappingTorusMap [T2Space Y] {g : ℕ} (hS : Surface.IsOfType S g 0 0)
    (hq : Manifold3.IsMappingTorusMap oS f oY q) (hP : P.Finite) (ho : Odd P.ncard)
    (hfP : ∀ p ∈ P, f p = p) (hL : L = ∅ ∨ ∃ η, IsLabel P e η ∧ L = range η)
    (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ)
    (hθq : ∀ p t, θ (q (p, t)) = Complex.exp (2 * Real.pi * t * .I)) :
    IsOddSurface (q '' (P ×ˢ univ ∪ L)) θ g := by
  have h1 : ∀ p t, θ (q (p, t)) = 1 ↔ ∃ n : ℤ, t = n := fun p t => by
    rw [hθq, Complex.exp_eq_one_iff]
    refine exists_congr fun n => ?_
    rw [show 2 * Real.pi * t * Complex.I = t * (2 * Real.pi * Complex.I) by ring,
      mul_left_inj' Complex.two_pi_I_ne_zero]
    exact_mod_cast Iff.rfl
  have hlabel : ∀ {η}, IsLabel P e η → ∀ z, θ (q (η z)) ≠ 1 := fun {η} hη z h => by
    obtain ⟨n, hn⟩ := (h1 (η z).1 (η z).2).1 h
    obtain ⟨h2, h3⟩ := hη.snd_mem z
    rw [hn] at h2 h3
    have h4 : (0 : ℤ) < n := by exact_mod_cast (by linarith : (0 : ℝ) < n)
    have h5 : n < (1 : ℤ) := by exact_mod_cast (by linarith : (n : ℝ) < 1)
    omega
  have hd : ∀ p t, HasDerivAt (fun s => θ (q (p, s)))
      (θ (q (p, t)) * (2 * Real.pi * Complex.I)) t := fun p t => by
    simp only [hθq]
    simpa using (((hasDerivAt_id t).ofReal_comp.const_mul (2 * Real.pi : ℂ)).mul_const
      Complex.I).cexp
  have hfib : range (fun p => q (p, 0)) = {y | θ y = 1} := by
    refine Subset.antisymm (range_subset_iff.2 fun p => (h1 p 0).2 ⟨0, by simp⟩) fun y hy => ?_
    obtain ⟨⟨p, t⟩, ht, rfl⟩ := (hq.isPresentation.image_Ico 0).symm ▸ mem_univ y
    obtain ⟨n, rfl⟩ := (h1 p t).1 hy
    obtain ⟨h2, h3⟩ : (0 : ℝ) ≤ n ∧ (n : ℝ) < 0 + 1 := ht
    have h4 : 0 ≤ n := by exact_mod_cast h2
    have h5 : n < 0 + 1 := by exact_mod_cast h3
    obtain rfl : n = 0 := by omega
    exact ⟨p, by simp⟩
  refine ⟨⟨hθ, hq.surjective.forall.2 fun x => ?_⟩, hq.surjective.forall.2 fun x hy h => ?_,
    hS.of_homeomorph
      ((hq.isPresentation.isEmbedding_slice 0).toHomeomorph.trans (.setCongr hfib)),
    isTransverseCurve_lines (e := e) hq hθ hP hfP (fun p hp t ht => ?_)
      (hL.imp_right fun ⟨η, hη, h⟩ => ⟨η, hη, h, fun t ht => absurd ht (hlabel hη _)⟩), ?_⟩
  · rw [hθq]
    exact_mod_cast Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x.2)
  · have h2 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℂ) θ (q x) 0 :=
      h ▸ (hθ.mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 := h2.comp x.2 ((hq.mdifferentiableAt x).comp x.2
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)).hasMFDerivAt
    rw [ContinuousLinearMap.zero_comp] at h3
    have h4 : fderiv ℝ (fun s => θ (q (x.1, s))) x.2 1 = 0 :=
      DFunLike.congr_fun (mfderiv_eq_fderiv.symm.trans h3.mfderiv) (1 : ℝ)
    rw [fderiv_apply_one_eq_deriv, (hd x.1 x.2).deriv, hy, one_mul] at h4
    exact Complex.two_pi_I_ne_zero h4
  · have h2 := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hd p t)).deriv
    rw [ht, one_mul] at h2
    exact h2.trans_ne (by simp)
  · have h2 : q '' (P ×ˢ univ ∪ L) ∩ {y | θ y = 1} = (fun p => q (p, 0)) '' P := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨⟨p, t⟩, hx | hx, rfl⟩, hy⟩
        · obtain ⟨n, rfl⟩ := (h1 p t).1 hy
          exact ⟨p, hx.1, (apply_eq_iff_of_apply_eq hq (hfP p hx.1)).2 ⟨n, by simp⟩⟩
        · rcases hL with rfl | ⟨η, hη, rfl⟩
          · exact hx.elim
          · obtain ⟨z, hz⟩ := hx
            exact absurd (hz ▸ hy) (hlabel hη z)
      · rintro _ ⟨p, hp, rfl⟩
        exact ⟨⟨(p, 0), .inl ⟨hp, trivial⟩, rfl⟩, hfib ▸ mem_range_self p⟩
    rwa [h2, ncard_image_of_injective _ (hq.isPresentation.isEmbedding_slice 0).injective]

end General

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S] {oS : Manifold.Orientation (𝓡 2) S}
  {f : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S} {P : Set S} {e : S → ℂ}

/-- **Mapping tori as marked manifolds.**  The curve runs straight over the points of `P`, which
the diffeomorphism fixes, and there may be a label. -/
theorem exists_marked_of_diffeomorph {g : ℕ} (hS : Surface.IsOfType S g 0 0)
    (hf : oS.Preserves oS f) (hP : P.Finite) (ho : Odd P.ncard) (hfP : ∀ p ∈ P, f p = p)
    (he : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ e) (hn : ∀ p, ‖e p‖ = 1) (hef : ∀ p, e (f p) = e p)
    {L : Set (S × ℝ)} (hL : L = ∅ ∨ ∃ η, IsLabel P e η ∧ L = range η) :
    ∃ (A : Marked) (q : S × ℝ → A.Y), Manifold3.IsMappingTorusMap oS f A.orientation q ∧
      (∀ p t, A.surface (q (p, t)) = Complex.exp (2 * Real.pi * t * .I)) ∧
      (∀ p t, A.grading (q (p, t)) = e p) ∧ A.curve = q '' (P ×ˢ univ ∪ L) ∧ A.genus = g ∧
        IsOddSurface A.curve A.surface g := by
  obtain ⟨M, q, hq⟩ : ∃ M : BordismB.ClosedOrientedManifold 3,
      Manifold3.IsMappingTorus oS f M.orientation :=
    Manifold3.exists_closedOrientedManifold_isMappingTorus (by simp) oS hf
  obtain ⟨θ, hθ, hθq⟩ := exists_height hq
  have := hS.connectedSpace
  have : ConnectedSpace M.carrier := hq.surjective.connectedSpace hq.isPresentation.continuous
  have h := isOddSurface_of_isMappingTorusMap hS hq hP ho hfP hL hθ hθq
  obtain ⟨τ, hτ, hτq⟩ := exists_isCircleMap_of_isMappingTorusMap hq he hn hef
  exact ⟨{ h.marked M.orientation with
    grading := τ
    contMDiff_grading := hτ.contMDiff
    norm_grading := hτ.norm_eq_one }, q, hq, hθq, fun p t => hτq (p, t), rfl, rfl, h⟩

/-- The grading of a mapping torus is null if the label crosses it an odd number of times. -/
theorem isNull_of_isLabel {A : Marked} {q : S × ℝ → A.Y}
    (hq : Manifold3.IsMappingTorusMap oS f A.orientation q) (hP : P.Finite)
    (hfP : ∀ p ∈ P, f p = p) (hA : ∀ p t, A.grading (q (p, t)) = e p) {η : Circle → S × ℝ}
    (hη : IsLabel P e η) (hw : A.curve = q '' (P ×ˢ univ ∪ range η))
    (hs : (∀ p, e p ≠ 1) ∨ (IsConnected {p | e p = 1} ∧
      (∀ p, e p = 1 → p ∉ P ∧ f p = p ∧ mfderiv (𝓡 2) 𝓘(ℝ, ℂ) e p ≠ 0) ∧
        Odd {z | e (η z).1 = 1}.ncard)) :
    IsNull A.curve A.grading := by
  have hA' : ∀ a, A.grading (q a) = e a.1 := fun a => hA a.1 a.2
  refine ⟨⟨A.contMDiff_grading, A.norm_grading⟩, hs.imp
    (fun h => hq.surjective.forall.2 fun a => (hA' a).trans_ne (h _)) fun ⟨hc, hr, ho⟩ => ?_⟩
  have he : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ e :=
    (A.contMDiff_grading.comp (hq.isLocalDiffeomorph.contMDiff.comp
      (contMDiff_id.prodMk contMDiff_const))).congr fun p => (hA p 0).symm
  refine ⟨⟨A.contMDiff_grading, A.norm_grading⟩, mfderiv_ne_zero_of_isMappingTorusMap hq
    A.contMDiff_grading hA' fun p hp => (hr p hp).2.2, isOfType_torus_of_isConnected hq he
      (fun p => hA p 0 ▸ A.norm_grading _) hc (fun p hp => (hr p hp).2) hA', ?_, ?_⟩
  · rw [hw]
    refine isTransverseCurve_lines (e := e) hq A.contMDiff_grading hP hfP
      (fun p hp t ht => absurd hp (hr p ((hA p t).symm.trans ht)).1)
      (.inr ⟨η, hη, rfl, fun t ht => ?_⟩)
    simp only [hA'] at ht ⊢
    exact hη.deriv_ne_zero t ht
  · have h1 : A.curve ∩ {y | A.grading y = 1} = (q ∘ η) '' {z | e (η z).1 = 1} := by
      rw [hw]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨x, hx | ⟨z, rfl⟩, rfl⟩, hy⟩
        · exact absurd hx.1 (hr _ ((hA' x).symm.trans hy)).1
        · exact ⟨z, (hA' _).symm.trans hy, rfl⟩
      · rintro _ ⟨z, hz, rfl⟩
        exact ⟨⟨η z, .inr ⟨z, rfl⟩, rfl⟩, (hA' _).trans hz⟩
    rwa [h1, ncard_image_of_injective _ (hη.injective_comp hq)]

end FurtherProofs.InstantonKnot
