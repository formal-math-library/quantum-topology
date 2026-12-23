/-
Removing circles in which an embedded planar domain crosses levels.
-/
import Canon.Lemmas.Analysis.CircleReparametrisation
import Canon.Lemmas.Jordan.InnermostDisc
import Canon.Lemmas.Knot.LevelCircle
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Canon.Lemmas.Manifold3.DiscPush
import Canon.Lemmas.Port.Knot.PrimeSummand.Coordinates

/-!
# Removing circles of levels

An embedded planar domain in `ℂ × ℝ` crosses some levels in circles that bound discs in the domain
and, in their levels, discs off an obstacle.  A circle whose disc in the level is innermost is
removed by pushing the domain across that disc; so the domain can be changed, fixing what it has
on the obstacle, until it meets the levels nowhere else.

## Main results

* `FloerLinks.GrigsbyNi.exists_push_across_level`: pushing across a disc of a level.
* `FloerLinks.GrigsbyNi.exists_removal`: all the circles are removed.
-/

open Set Metric Topology Filter Function
open scoped ContDiff Manifold

noncomputable section

namespace FloerLinks

namespace GrigsbyNi

/-- A real function that is constant on the unit circle is stationary along the circle. -/
theorem fderiv_circle_tangent_eq_zero {h : ℂ → ℝ} {u : ℂ} {a : ℝ} (hu : u ∈ sphere (0 : ℂ) 1)
    (hd : DifferentiableAt ℝ h u) (ha : ∀ v ∈ sphere (0 : ℂ) 1, h v = a) :
    fderiv ℝ h u (Complex.I * u) = 0 := by
  have hc : HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I) * u) (Complex.I * u) 0 := by
    simpa using ((((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp).mul_const u)
  have hz : (fun t : ℝ => h (Complex.exp (t * Complex.I) * u)) = fun _ => a := funext fun t =>
    ha _ (by simpa [mem_sphere_zero_iff_norm] using hu)
  have hcomp := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hc (by simp)
  rw [Function.comp_def, hz] at hcomp
  exact hcomp.unique (hasDerivAt_const _ _)

/-- **Pushing across a disc of a level.**  Near the disc `α × {c}` the set `S` is the level `c`; an
embedded planar domain crosses the level along the rim of the planar disc `β`, which is the rim of
`α × {c}`, and meets this disc nowhere else.  Another domain agrees with it away from `β` and
meets `S` where it does, the disc `β` left out. -/
theorem exists_push_across_level {S : Set (ℂ × ℝ)} {α : ℂ → ℂ} {Oα : Set ℂ} {c : ℝ}
    (hOα : IsOpen Oα) (hα : closedBall 0 1 ⊆ Oα) (hαs : ContDiff ℝ ∞ α) (hαi : InjOn α Oα)
    (hαd : ∀ z ∈ Oα, Injective (fderiv ℝ α z)) (hαS : ∀ z ∈ Oα, (α z, c) ∈ S)
    (hSα : ∀ z ∈ Oα, ∀ᶠ p in 𝓝 (α z, c), p ∈ S → p.2 = c)
    {f : ℂ → ℂ × ℝ} {F : Set ℂ} (hF : IsCompact F) (hf : ContDiff ℝ ∞ f) (hfi : InjOn f F)
    (hfd : ∀ x ∈ F, Injective (fderiv ℝ f x))
    {β : ℂ → ℂ} {Oβ : Set ℂ} (hβ : ContDiff ℝ ∞ β) (hOβ : IsOpen Oβ)
    (hβO : closedBall 0 1 ⊆ Oβ) (hβi : InjOn β Oβ) (hβd : ∀ z ∈ Oβ, Injective (fderiv ℝ β z))
    (hβF : β '' closedBall 0 1 ⊆ interior F)
    (hrim : ∀ u ∈ sphere (0 : ℂ) 1, (α u, c) = f (β u))
    (htr : ∀ u ∈ sphere (0 : ℂ) 1, (fderiv ℝ (f ∘ β) u u).2 ≠ 0)
    (hclean : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ x ∈ F, f x = (α z, c) → z ∈ sphere (0 : ℂ) 1) :
    ∃ f' : ℂ → ℂ × ℝ, ContDiff ℝ ∞ f' ∧ InjOn f' F ∧ (∀ x ∈ F, Injective (fderiv ℝ f' x)) ∧
      (∀ x ∈ F, (f' x ∈ S ↔ f x ∈ S ∧ x ∉ β '' closedBall 0 1)) ∧
      ∀ x ∈ F, f' x ∈ S → f' =ᶠ[𝓝 x] f := by
  set K := Port.Knot.cylCoord
  set α₃ : ℂ → EuclideanSpace ℝ (Fin 3) := fun z => K.symm (α z, c)
  have hα₃ : ContDiff ℝ ∞ α₃ := K.symm.contDiff.comp (hαs.prodMk contDiff_const)
  have hα₃d : ∀ z v, fderiv ℝ α₃ z v = K.symm (fderiv ℝ α z v, 0) := fun z v => by
    rw [show α₃ = K.symm ∘ fun z => (α z, c) from rfl, K.symm.comp_fderiv,
      ((hαs.differentiable (by simp) z).hasFDerivAt.prodMk (hasFDerivAt_const c z)).fderiv]
    simp
  have hfd₃ : ∀ (g : ℂ → ℂ × ℝ) z v, fderiv ℝ (fun y => K.symm (g y)) z v =
      K.symm (fderiv ℝ g z v) := fun g z v => by
    rw [show (fun y => K.symm (g y)) = K.symm ∘ g from rfl, K.symm.comp_fderiv]
    rfl
  have hopen : ∀ W ⊆ Oα, IsOpen W → ∃ V, IsOpen V ∧ α₃ '' W = V ∩ K ⁻¹' S := by
    intro W hWO hW
    have hαW : IsOpen (α '' W) := (Manifold.contDiffOn_invFunOn_of_bijective_fderiv hW
      (hαs.contDiffOn) (hαi.mono hWO) fun x hx => ⟨hαd x (hWO hx),
        LinearMap.injective_iff_surjective (f := (fderiv ℝ α x).toLinearMap).1
          (hαd x (hWO hx))⟩).1
    refine ⟨K ⁻¹' ((α '' W) ×ˢ univ ∩ interior {p | p ∈ S → p.2 = c}),
      ((hαW.prod isOpen_univ).inter isOpen_interior).preimage K.continuous, ?_⟩
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      simp only [mem_inter_iff, mem_preimage, α₃, K.apply_symm_apply]
      exact ⟨⟨⟨mem_image_of_mem α hz, mem_univ _⟩,
        mem_interior_iff_mem_nhds.2 (hSα z (hWO hz))⟩, hαS z (hWO hz)⟩
    · rintro ⟨⟨⟨⟨z, hz, hze⟩, -⟩, hy⟩, hyS⟩
      exact ⟨z, hz, K.injective (by
        simp only [α₃, K.apply_symm_apply]
        exact Prod.ext hze (interior_subset hy hyS).symm)⟩
  obtain ⟨f', hf', hf'i, hf'd, hf'S, hf'e⟩ := Manifold3.exists_push_across_disc
    (S := K ⁻¹' S) hOα hα hα₃.contDiffOn
    (fun a ha b hb hab => hαi ha hb (Prod.mk.inj (K.symm.injective hab)).1)
    (fun z hz a b hab => hαd z hz (by
      rw [hα₃d, hα₃d] at hab
      exact (Prod.mk.inj (K.symm.injective hab)).1))
    hopen (f := fun y => K.symm (f y)) hF isOpen_univ (subset_univ F)
    (K.symm.contDiff.comp hf).contDiffOn
    (fun a ha b hb hab => hfi ha hb (K.symm.injective hab))
    (fun x hx a b hab => hfd x hx (by
      rw [hfd₃, hfd₃] at hab
      exact K.symm.injective hab))
    hβ hOβ hβO hβi hβd hβF (fun u hu => congrArg K.symm (hrim u hu))
    (fun u hu => by
      rintro ⟨v, hv⟩
      rw [hα₃d, show (fun y => K.symm (f y)) ∘ β = fun y => K.symm ((f ∘ β) y) from rfl,
        hfd₃] at hv
      exact htr u hu (congrArg Prod.snd (K.symm.injective hv)).symm)
    (by
      rintro _ ⟨⟨z, hz, rfl⟩, x, hx, hxe⟩
      exact mem_image_of_mem _ (hclean z hz x hx (K.symm.injective hxe)))
  refine ⟨fun y => K (f' y), K.contDiff.comp (contDiffOn_univ.1 hf'),
    fun a ha b hb hab => hf'i ha hb (K.injective hab), fun x hx a b hab => hf'd x hx ?_,
    fun x hx => ?_, fun x hx hxS => ?_⟩
  · rw [show (fun y => K (f' y)) = K ∘ f' from rfl, K.comp_fderiv] at hab
    exact K.injective hab
  · simpa using hf'S x hx
  · filter_upwards [hf'e x hx hxS] with y hy
    rw [hy, K.apply_symm_apply]

/-- A reparametrisation of a planar disc that matches its rim to a given circle. -/
theorem exists_matching {α₀ : ℂ → ℂ} {O : Set ℂ} (hα : ContDiff ℝ ∞ α₀) (hO : IsOpen O)
    (hαO : closedBall 0 1 ⊆ O) (hαi : InjOn α₀ O) (hαd : ∀ z ∈ O, Injective (fderiv ℝ α₀ z))
    {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g) (hgi : InjOn g (sphere 0 1))
    (hgd : ∀ u ∈ sphere (0 : ℂ) 1, fderiv ℝ g u (Complex.I * u) ≠ 0)
    (hrim : g '' sphere 0 1 = α₀ '' sphere 0 1) :
    ∃ (α : ℂ → ℂ) (O' : Set ℂ), ContDiff ℝ ∞ α ∧ IsOpen O' ∧ closedBall 0 1 ⊆ O' ∧
      InjOn α O' ∧ (∀ z ∈ O', Injective (fderiv ℝ α z)) ∧ EqOn α g (sphere 0 1) ∧
      MapsTo α (closedBall 0 1) (α₀ '' closedBall 0 1) ∧
      α '' closedBall 0 1 = Jordan.cell (g '' sphere 0 1) := by
  obtain ⟨hopen, hinvs⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv hO hα.contDiffOn hαi
    fun x hx => ⟨hαd x hx,
      LinearMap.injective_iff_surjective (f := (fderiv ℝ α₀ x).toLinearMap).1 (hαd x hx)⟩
  set r := invFunOn α₀ O
  have hr : ∀ z ∈ sphere (0 : ℂ) 1, α₀ (r (g z)) = g z ∧ r (g z) ∈ sphere (0 : ℂ) 1 ∧
      g z ∈ α₀ '' O := fun z hz => by
    obtain ⟨w, hw, hwe⟩ := hrim.subset (mem_image_of_mem g hz)
    have hwO := hαO (sphere_subset_closedBall hw)
    rw [← hwe, show r (α₀ w) = w from hαi.leftInvOn_invFunOn hwO]
    exact ⟨rfl, hw, w, hwO, rfl⟩
  set e : ℝ → ℂ := fun t => Complex.exp (t * Complex.I)
  have he : ∀ t, e t ∈ sphere (0 : ℂ) 1 := fun t => by
    rw [mem_sphere_zero_iff_norm, Complex.norm_exp_ofReal_mul_I]
  have hed : ∀ t, HasDerivAt e (Complex.I * e t) t := fun t => by
    simpa [e, mul_comm] using (((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).cexp)
  have hec : ContDiff ℝ ∞ e :=
    Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)
  set γ : ℝ → ℂ := fun t => r (g (e t))
  have hγs : ContDiff ℝ ∞ γ := contDiff_iff_contDiffAt.2 fun t =>
    ContDiffAt.comp (g := r) t (hinvs.contDiffAt (hopen.mem_nhds (hr _ (he t)).2.2))
      (hg.comp hec).contDiffAt
  obtain ⟨θ, hθs, hθi, hθn, hθd, hθe, -⟩ := Complex.exists_reparametrisation hγs
    (fun t => mem_sphere_zero_iff_norm.1 (hr _ (he t)).2.1)
    (fun t => by
      simp only [γ, e]
      rw [show ((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
        (t : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring, Complex.exp_periodic])
    (fun s t hst => by
      have h1 : g (e s) = g (e t) := by rw [← (hr _ (he s)).1, ← (hr _ (he t)).1]; exact congrArg α₀ hst
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hgi (he s) (he t) h1)
      refine ⟨k, ?_⟩
      have h5 := congrArg Complex.im hk
      simp at h5
      linarith)
    fun t ht => hgd _ (he t) (by
      have h1 : HasDerivAt (fun s => α₀ (γ s)) (fderiv ℝ α₀ (γ t) (deriv γ t)) t :=
        (hα.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
          (hγs.differentiable (by simp) t).hasDerivAt
      have h2 : HasDerivAt (fun s => g (e s)) (fderiv ℝ g (e t) (Complex.I * e t)) t :=
        (hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hed t)
      rw [ht, map_zero] at h1
      exact h2.unique (h1.congr_of_eventuallyEq
        (Eventually.of_forall fun s => ((hr _ (he s)).1).symm)))
  set α := α₀ ∘ θ
  have hball : ∀ z ∈ closedBall (0 : ℂ) 1, θ z ∈ closedBall (0 : ℂ) 1 := fun z hz =>
    mem_closedBall_zero_iff.2 ((hθn z).trans_le (mem_closedBall_zero_iff.1 hz))
  have heq : EqOn α g (sphere 0 1) := fun u hu => by
    have hu' : e u.arg = u := by
      have h1 := Complex.norm_mul_exp_arg_mul_I u
      rwa [mem_sphere_zero_iff_norm.1 hu, Complex.ofReal_one, one_mul] at h1
    show α₀ (θ u) = g u
    rw [← hu', hθe, (hr _ (he _)).1]
  have hinj : InjOn α (θ ⁻¹' O) := fun a ha b hb hab => hθi (hαi ha hb hab)
  have hsub : closedBall 0 1 ⊆ θ ⁻¹' O := fun z hz => hαO (hball z hz)
  refine ⟨α, θ ⁻¹' O, hα.comp hθs, hO.preimage hθs.continuous, hsub, hinj, fun z hz => ?_, heq,
    fun z hz => mem_image_of_mem α₀ (hball z hz), ?_⟩
  · rw [fderiv_comp z (hα.differentiable (by simp) _) (hθs.differentiable (by simp) z)]
    exact (hαd _ hz).comp (hθd z)
  · rw [Jordan.cell, ← heq.image_eq, Jordan.inside_image_sphere
      (hα.comp hθs).continuous.continuousOn (hinj.mono hsub), ← image_union, ball_union_sphere]

/-- The differential of a diffeomorphism of the plane is bijective. -/
theorem bijective_fderiv_diffeomorph (Φ : ℂ ≃ₘ[ℝ] ℂ) (z : ℂ) : Bijective (fderiv ℝ Φ z) := by
  have h : ∀ (A B : ℂ ≃ₘ[ℝ] ℂ) (w : ℂ), (∀ x, A (B x) = x) →
      (fderiv ℝ A (B w)).comp (fderiv ℝ B w) = ContinuousLinearMap.id ℝ ℂ := fun A B w hAB => by
    rw [← fderiv_comp w (A.contDiff.differentiable (by simp) _)
      (B.contDiff.differentiable (by simp) w), show A ∘ B = id from funext hAB, fderiv_id]
  refine ⟨fun a b hab => ?_, fun v => ⟨fderiv ℝ Φ.symm (Φ z) v, ?_⟩⟩
  · have h1 := h Φ.symm Φ z Φ.symm_apply_apply
    simpa [hab] using (DFunLike.congr_fun h1 a).symm.trans
      ((congrArg (fderiv ℝ Φ.symm (Φ z)) hab).trans (DFunLike.congr_fun h1 b))
  · have h1 := h Φ Φ.symm (Φ z) Φ.apply_symm_apply
    rw [Φ.symm_apply_apply] at h1
    exact DFunLike.congr_fun h1 v

/-- **All the circles are removed.**  On the compact set `F` the map `f` meets `Z` and the levels
in `L` in `E`, which it carries into `Z`, and in the disjoint circles `ψ i '' sphere 0 1`, whose
discs in `F` miss `E` and whose images bound discs in their levels off `Z`. -/
theorem exists_removal {n : ℕ} {f : ℂ → ℂ × ℝ} {F E : Set ℂ} {Z : Set (ℂ × ℝ)} {L : Finset ℝ}
    (hF : IsCompact F) (hf : ContDiff ℝ ∞ f) (hfi : InjOn f F)
    (hfd : ∀ x ∈ F, Injective (fderiv ℝ f x)) (hZ : IsClosed Z) (ψ : Fin n → ℂ ≃ₘ[ℝ] ℂ)
    (c : Fin n → ℝ) (hc : ∀ i, c i ∈ L)
    (hdis : Pairwise (Disjoint on fun i => ψ i '' sphere 0 1))
    (hfS : ∀ x ∈ F, (f x ∈ Z ∪ {p | p.2 ∈ L}) ↔ (x ∈ E ∨ ∃ i, x ∈ ψ i '' sphere 0 1))
    (hEZ : ∀ x ∈ F, x ∈ E → f x ∈ Z) (hEF : ∀ i, Disjoint E (ψ i '' closedBall 0 1))
    (hψF : ∀ i, ψ i '' closedBall 0 1 ⊆ interior F)
    (hlev : ∀ i, ∀ x ∈ ψ i '' sphere 0 1, (f x).2 = c i)
    (hreg : ∀ i, ∀ x ∈ ψ i '' sphere 0 1, fderiv ℝ (fun y => (f y).2) x ≠ 0)
    (hdisc : ∀ i, ∃ (α : ℂ → ℂ) (O : Set ℂ), ContDiff ℝ ∞ α ∧ IsOpen O ∧ closedBall 0 1 ⊆ O ∧
      InjOn α O ∧ (∀ z ∈ O, Injective (fderiv ℝ α z)) ∧
      α '' sphere 0 1 = (fun x => (f x).1) '' (ψ i '' sphere 0 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, (α z, c i) ∉ Z) :
    ∃ g : ℂ → ℂ × ℝ, ContDiff ℝ ∞ g ∧ InjOn g F ∧ (∀ x ∈ F, Injective (fderiv ℝ g x)) ∧
      (∀ x ∈ F, g x ∈ Z ∪ {p | p.2 ∈ L} ↔ x ∈ E) ∧ ∀ x ∈ F, x ∈ E → g =ᶠ[𝓝 x] f := by
  classical
  set S : Set (ℂ × ℝ) := Z ∪ {p | p.2 ∈ L}
  set C : Fin n → Set ℂ := fun i => ψ i '' sphere 0 1
  set J : Fin n → Set ℂ := fun i => (fun x => (f x).1) '' C i
  -- the circles lie in `F`, and `f` keeps them apart within each level
  have hCF : ∀ i, C i ⊆ F := fun i =>
    ((image_mono sphere_subset_closedBall).trans (hψF i)).trans interior_subset
  have hfst : ∀ i j, c i = c j → ∀ x ∈ C i, ∀ y ∈ C j, (f x).1 = (f y).1 → x = y :=
    fun i j hij x hx y hy h => hfi (hCF i hx) (hCF j hy)
      (Prod.ext h (by rw [hlev i x hx, hlev j y hy, hij]))
  -- the discs in the levels, matched to the discs in the domain
  have hα : ∀ i, ∃ (α : ℂ → ℂ) (O : Set ℂ), ContDiff ℝ ∞ α ∧ IsOpen O ∧ closedBall 0 1 ⊆ O ∧
      InjOn α O ∧ (∀ z ∈ O, Injective (fderiv ℝ α z)) ∧
      (∀ u ∈ sphere (0 : ℂ) 1, (α u, c i) = f (ψ i u)) ∧
      (∀ z ∈ O, (α z, c i) ∉ Z) ∧ α '' closedBall 0 1 = Jordan.cell (J i) := by
    intro i
    obtain ⟨α₀, O₀, hα₀, hO₀, hα₀O, hα₀i, hα₀d, hα₀s, hα₀Z⟩ := hdisc i
    have hg : ContDiff ℝ ∞ fun u => (f (ψ i u)).1 :=
      contDiff_fst.comp (hf.comp (ψ i).contDiff)
    obtain ⟨α, O, hα, hO, hαO, hαi, hαd, heq, hmaps, hcell⟩ := exists_matching hα₀ hO₀ hα₀O hα₀i
      hα₀d hg (fun a ha b hb hab => (ψ i).injective
        (hfst i i rfl _ (mem_image_of_mem _ ha) _ (mem_image_of_mem _ hb) hab))
      (fun u hu h0 => by
        have hcon : ∀ v : ℂ, v ∈ sphere (0 : ℂ) 1 → (f (ψ i v)).2 = c i := fun v hv =>
          hlev i _ (mem_image_of_mem _ hv)
        have hh : ContDiff ℝ ∞ fun v => f (ψ i v) := hf.comp (ψ i).contDiff
        have h2 : fderiv ℝ (fun v => (f (ψ i v)).2) u (Complex.I * u) = 0 :=
          fderiv_circle_tangent_eq_zero hu ((contDiff_snd.comp hh).differentiable (by simp) u) hcon
        have hd := (hh.differentiable (by simp) u).hasFDerivAt
        rw [hd.fst.fderiv] at h0
        rw [hd.snd.fderiv] at h2
        have h3 : fderiv ℝ (fun v => f (ψ i v)) u (Complex.I * u) = 0 := Prod.ext h0 h2
        rw [show (fun v => f (ψ i v)) = f ∘ ψ i from rfl, fderiv_comp u
          (hf.differentiable (by simp) _) ((ψ i).contDiff.differentiable (by simp) u)] at h3
        have h4 := (hfd _ (hCF i (mem_image_of_mem _ hu))) (h3.trans (map_zero _).symm)
        have h5 := (bijective_fderiv_diffeomorph (ψ i) u).1
        rcases mul_eq_zero.1 (h5 (h4.trans (map_zero _).symm)) with h6 | h6
        exacts [Complex.I_ne_zero h6, by simp [h6] at hu])
      (by rw [hα₀s, image_image])
    refine ⟨α, O ∩ (fun z => (α z, c i)) ⁻¹' Zᶜ, hα,
      hO.inter (hZ.isOpen_compl.preimage (hα.continuous.prodMk continuous_const)),
      fun z hz => ⟨hαO hz, ?_⟩, hαi.mono inter_subset_left, fun z hz => hαd z hz.1,
      fun u hu => Prod.ext (heq hu) (hlev i _ (mem_image_of_mem _ hu)).symm, fun z hz => hz.2, ?_⟩
    · obtain ⟨w, hw, hwe⟩ := hmaps hz
      exact fun hZm => hα₀Z w hw (by rwa [hwe])
    · rw [hcell]
      exact congrArg Jordan.cell (image_image (fun x => (f x).1) (ψ i) _).symm
  choose α O hαs hO hαO hαi hαd hαr hαZ hαc using hα
  have hJJ : ∀ i, Jordan.IsJordanCurve (J i) := fun i =>
    ⟨fun ζ : Circle => (f (ψ i ζ)).1,
      (continuous_fst.comp (hf.continuous.comp (ψ i).continuous)).comp continuous_subtype_val,
      fun a b hab => Circle.coe_injective ((ψ i).injective (hfst i i rfl _
        (mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 (Circle.norm_coe a))) _
        (mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 (Circle.norm_coe b))) hab)), by
      rw [show J i = _ from image_image (fun x => (f x).1) (ψ i) _, ← Jordan.range_coe_circle,
        ← range_comp]
      rfl⟩
  -- remove the circles one by one
  suffices key : ∀ T : Finset (Fin n), (∃ g : ℂ → ℂ × ℝ, ContDiff ℝ ∞ g ∧ InjOn g F ∧
      (∀ x ∈ F, Injective (fderiv ℝ g x)) ∧ (∀ x ∈ F, g x ∈ S ↔ x ∈ E ∨ ∃ i ∈ T, x ∈ C i) ∧
      ∀ x ∈ F, (x ∈ E ∨ ∃ i ∈ T, x ∈ C i) → g =ᶠ[𝓝 x] f) →
      ∃ g : ℂ → ℂ × ℝ, ContDiff ℝ ∞ g ∧ InjOn g F ∧ (∀ x ∈ F, Injective (fderiv ℝ g x)) ∧
        (∀ x ∈ F, g x ∈ S ↔ x ∈ E) ∧ ∀ x ∈ F, x ∈ E → g =ᶠ[𝓝 x] f from
    key Finset.univ ⟨f, hf, hfi, hfd, fun x hx => by simpa only [Finset.mem_univ, true_and] using hfS x hx,
      fun x _ _ => EventuallyEq.rfl⟩
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
  rintro ⟨g, hg, hgi, hgd, hgS, hge⟩
  rcases T.eq_empty_or_nonempty with rfl | hT
  · exact ⟨g, hg, hgi, hgd, fun x hx => by simpa using hgS x hx, fun x hx hxE => hge x hx (Or.inl hxE)⟩
  obtain ⟨i, hiT, hmin⟩ := T.exists_minimalFor (fun j => Jordan.cell (J j)) hT
  have hgf : ∀ u ∈ sphere (0 : ℂ) 1, g =ᶠ[𝓝 (ψ i u)] f := fun u hu =>
    hge _ (hCF i (mem_image_of_mem _ hu)) (Or.inr ⟨i, hiT, mem_image_of_mem _ hu⟩)
  obtain ⟨g', hg', hg'i, hg'd, hg'S, hg'e⟩ := exists_push_across_level (S := S) (hO i) (hαO i)
    (hαs i) (hαi i) (hαd i) (fun z _ => Or.inr (hc i))
    (fun z hz => by
      have h1 : ∀ᶠ p in 𝓝 (α i z, c i), p ∉ Z := hZ.isOpen_compl.eventually_mem (hαZ i z hz)
      have h2 : ∀ᶠ p : ℂ × ℝ in 𝓝 (α i z, c i), p.2 ∉ (L.erase (c i) : Set ℝ) :=
        (((L.erase (c i)).finite_toSet.isClosed.isOpen_compl).preimage continuous_snd).eventually_mem
          (show c i ∉ (L.erase (c i) : Set ℝ) by simp)
      filter_upwards [h1, h2] with p hp1 hp2 hp
      by_contra hne
      exact hp2 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, hp.resolve_left hp1⟩)))
    hF hg hgi hgd (ψ i).contDiff isOpen_univ (subset_univ _) (ψ i).injective.injOn
    (fun u _ => (bijective_fderiv_diffeomorph (ψ i) u).1)
    (hψF i) (fun u hu => (hαr i u hu).trans (hgf u hu).eq_of_nhds.symm)
    (fun u hu h0 => hreg i _ (mem_image_of_mem _ hu) (by
      have hev : g ∘ ψ i =ᶠ[𝓝 u] f ∘ ψ i :=
        (hgf u hu).comp_tendsto (ψ i).continuous.continuousAt
      rw [hev.fderiv_eq] at h0
      set G : ℂ →L[ℝ] ℝ := fderiv ℝ (fun y => (f y).2) (ψ i u) with hG
      set P : ℂ →L[ℝ] ℂ := fderiv ℝ (ψ i) u
      have hcomp : ∀ v, fderiv ℝ (fun y => (f (ψ i y)).2) u v = G (P v) := fun v => by
        exact DFunLike.congr_fun (fderiv_comp u (g := fun y => (f y).2)
          ((contDiff_snd.comp hf).differentiable (by simp) _)
          ((ψ i).contDiff.differentiable (by simp) u)) v
      have h1 : G (P u) = 0 := by
        rw [← hcomp]
        exact (DFunLike.congr_fun (((hf.comp (ψ i).contDiff).differentiable (by simp) u
          ).hasFDerivAt.snd.fderiv) u).trans h0
      have h2 : G (P (Complex.I * u)) = 0 := by
        rw [← hcomp]
        exact fderiv_circle_tangent_eq_zero hu
          ((contDiff_snd.comp (hf.comp (ψ i).contDiff)).differentiable (by simp) u)
          fun v hv => hlev i _ (mem_image_of_mem _ hv)
      have hP : Function.Surjective P := (bijective_fderiv_diffeomorph (ψ i) u).2
      refine ContinuousLinearMap.ext fun w => ?_
      obtain ⟨v, rfl⟩ := hP w
      have h3 : v = (v * (starRingEnd ℂ) u).re • u +
          (v * (starRingEnd ℂ) u).im • (Complex.I * u) := by
        have h4 : (starRingEnd ℂ) u * u = 1 := by
          rw [mul_comm, Complex.mul_conj', mem_sphere_zero_iff_norm.1 hu]
          simp
        calc v = v * (starRingEnd ℂ) u * u := by rw [mul_assoc, h4, mul_one]
          _ = _ := by
            conv_lhs => rw [← Complex.re_add_im (v * (starRingEnd ℂ) u)]
            simp only [Complex.real_smul]
            ring
      rw [h3]
      simp only [map_add, map_smul, h1, h2, smul_zero, add_zero, zero_apply]))
    (fun z hz x hx hxe => by
      have hxS : g x ∈ S := by rw [hxe]; exact Or.inr (hc i)
      have hxT := (hgS x hx).1 hxS
      rw [(hge x hx hxT).eq_of_nhds] at hxe
      rcases hxT with hxE | ⟨j, hjT, hxj⟩
      · exact absurd (hxe ▸ hEZ x hx hxE) (hαZ i z (hαO i hz))
      have hcj : c j = c i := by rw [← hlev j x hxj, hxe]
      by_cases hji : j = i
      · subst hji
        obtain ⟨u, hu, rfl⟩ := hxj
        rw [← hαr j u hu] at hxe
        exact hαi j (hαO j (sphere_subset_closedBall hu)) (hαO j hz) (Prod.mk.inj hxe).1 ▸ hu
      · exfalso
        have hmem : α i z ∈ J j := ⟨x, hxj, congrArg Prod.fst hxe⟩
        have hdj : Disjoint (J j) (J i) := disjoint_left.2 fun p ⟨a, ha, hap⟩ ⟨b, hb, hbp⟩ =>
          (disjoint_left.1 (hdis hji)) ha
            (hfst j i hcj a ha b hb (hap.trans hbp.symm) ▸ hb)
        have h1 := (hJJ i).cell_subset_inside_of_mem (hJJ j) hdj hmem
          ((hαc i).subset (mem_image_of_mem _ hz))
        have h2 : Jordan.cell (J i) ⊆ Jordan.cell (J j) := hmin hjT (h1.trans subset_union_left)
        obtain ⟨p, hp⟩ := (hJJ i).nonempty
        exact (Jordan.disjoint_inside (J i)).le_bot ⟨h1 (h2 (Or.inr hp)), hp⟩)
  set T' := T.filter fun j => Disjoint (C j) (ψ i '' closedBall 0 1)
  have hcell : ∀ k, ψ k '' closedBall 0 1 = Jordan.cell (C k) := fun k => by
    rw [Jordan.cell, Jordan.inside_image_sphere (ψ k).continuous.continuousOn
      (ψ k).injective.injOn, ← image_union, ball_union_sphere]
  have hCJ : ∀ k, Jordan.IsJordanCurve (C k) := fun k =>
    ⟨fun ζ : Circle => ψ k ζ, by fun_prop,
      fun a b hab => Circle.coe_injective ((ψ k).injective hab), by
      rw [show C k = ψ k '' sphere 0 1 from rfl, ← Jordan.range_coe_circle, ← range_comp]
      rfl⟩
  refine ih T' (Finset.filter_ssubset.2 ⟨i, hiT, fun h => ?_⟩) ⟨g', hg', hg'i, hg'd, fun x hx => ?_,
    fun x hx hxT => ?_⟩
  · exact h.le_bot ⟨mem_image_of_mem _ (show (1 : ℂ) ∈ sphere (0 : ℂ) 1 by simp),
      mem_image_of_mem _ (show (1 : ℂ) ∈ closedBall (0 : ℂ) 1 by simp)⟩
  · rw [hg'S x hx, hgS x hx]
    constructor
    · rintro ⟨h | ⟨j, hjT, hxj⟩, hxc⟩
      · exact Or.inl h
      refine Or.inr ⟨j, Finset.mem_filter.2 ⟨hjT, disjoint_left.2 fun y hyj hyc => hxc ?_⟩, hxj⟩
      by_cases hji : j = i
      · exact image_mono sphere_subset_closedBall (hji ▸ hxj)
      · rw [hcell i] at hyc ⊢
        exact Or.inl ((hCJ i).cell_subset_inside_of_mem (hCJ j) (hdis hji) hyj hyc (Or.inr hxj))
    · rintro (h | ⟨j, hj, hxj⟩)
      · exact ⟨Or.inl h, disjoint_left.1 (hEF i) h⟩
      · exact ⟨Or.inr ⟨j, (Finset.mem_filter.1 hj).1, hxj⟩,
          disjoint_left.1 (Finset.mem_filter.1 hj).2 hxj⟩
  · have h1 : (x ∈ E ∨ ∃ j ∈ T, x ∈ C j) := hxT.imp id fun ⟨j, hj, hxj⟩ =>
      ⟨j, (Finset.mem_filter.1 hj).1, hxj⟩
    have h2 : x ∉ ψ i '' closedBall 0 1 := hxT.elim (fun h => disjoint_left.1 (hEF i) h)
      fun ⟨j, hj, hxj⟩ => disjoint_left.1 (Finset.mem_filter.1 hj).2 hxj
    exact (hg'e x hx ((hg'S x hx).2 ⟨(hgS x hx).2 h1, h2⟩)).trans (hge x hx h1)

end GrigsbyNi

end FloerLinks
