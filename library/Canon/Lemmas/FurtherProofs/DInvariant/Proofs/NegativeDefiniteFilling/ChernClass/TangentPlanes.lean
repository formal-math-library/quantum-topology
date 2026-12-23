import Canon.FloerAnalysis.SpinCFour
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.ChernClass.ComplexDifferential

/-!
# The planes of an almost complex pair

An immersion `ι` of `X` in `ℝⁿ` turns the tangent space at a point off the punctures of a pair
`(J, P)` into a complex plane of `ℂⁿ`, by `v ↦ dι v - i dι (J v)`: this map is complex linear and
its real part `dι` is injective.  The planes form a family over `X ∖ P`, and the pairs of tangent
vectors of `(J, P)` are the pairs of the family, independent ones corresponding to independent
ones.

## Main definitions

* `FurtherProofs.DInvariant.FloerAnalysis.AlmostComplexPair.planeFamily`: the family of planes.
* `FurtherProofs.DInvariant.FloerAnalysis.AlmostComplexPair.pairsToPlanes`, `pairsOfPlanes`: the
  maps between the pairs. -/

open scoped Manifold ContDiff Bundle

open Set Module

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis

open _root_.FloerAnalysis

open FurtherProofs.DInvariant

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X}

namespace AlmostComplexPair

variable (S : AlmostComplexPair oX)

/-- The square of `J` is minus the identity off the punctures. -/
theorem J_J {x : X} (hx : x ∉ S.punctures) (v : TangentSpace (𝓡∂ 4) x) :
    S.J x (S.J x v) = -v :=
  (S.isAlmostComplex.2 0 (left_mem_Icc.2 zero_le_one) x hx).1 v

/-- `J` is continuous on the vectors off the punctures. -/
theorem continuousAt_J {Z : Type} [TopologicalSpace Z] {b : Z → X}
    {f : ∀ z, TangentSpace (𝓡∂ 4) (b z)} {z₀ : Z} (hP : ∀ z, b z ∉ S.punctures)
    (hf : ContinuousAt (fun z => (⟨b z, f z⟩ : TangentBundle (𝓡∂ 4) X)) z₀) :
    ContinuousAt (fun z => (⟨b z, S.J (b z) (f z)⟩ : TangentBundle (𝓡∂ 4) X)) z₀ := by
  have h1 : ContinuousAt (fun z => ((0 : ℝ), (⟨b z, f z⟩ : TangentBundle (𝓡∂ 4) X))) z₀ :=
    continuousAt_const.prodMk hf
  have h2 : ∀ z, ((0 : ℝ), (⟨b z, f z⟩ : TangentBundle (𝓡∂ 4) X)) ∈
      Icc (0 : ℝ) 1 ×ˢ (Bundle.TotalSpace.proj ⁻¹' (S.punctures : Set X)ᶜ) :=
    fun z => ⟨left_mem_Icc.2 zero_le_one, hP z⟩
  exact Filter.Tendsto.comp (S.isAlmostComplex.1 _ (h2 z₀))
    (tendsto_nhdsWithin_iff.2 ⟨h1.tendsto, Filter.Eventually.of_forall h2⟩)

variable {n : ℕ} (ι : X → EuclideanSpace ℝ (Fin n))

/-- The complexified differential for the structure of the pair. -/
@[reducible] def complexDiff (x : X) : TangentSpace (𝓡∂ 4) x →ₗ[ℝ] (Fin n → ℂ) :=
  complexifiedDiff ι (S.J x)

variable {ι}

/-- The complexified differential of an immersion is injective. -/
theorem complexDiff_injective (hinj : ∀ x, Function.Injective (mfderiv (𝓡∂ 4) (𝓡 n) ι x))
    (x : X) : Function.Injective (S.complexDiff ι x) :=
  complexifiedDiff_injective hinj

/-- The combination `z₁ v + z₂ w` for the structure of the pair. -/
@[reducible] def complexComb {x : X} (v w : TangentSpace (𝓡∂ 4) x) :
    ℂ × ℂ →ₗ[ℝ] TangentSpace (𝓡∂ 4) x :=
  combThrough (S.J x) v w

/-- Complex combinations go to complex combinations. -/
theorem complexDiff_complexComb {x : X} (hx : x ∉ S.punctures) (v w : TangentSpace (𝓡∂ 4) x)
    (z : ℂ × ℂ) :
    S.complexDiff ι x (S.complexComb v w z) =
      z.1 • S.complexDiff ι x v + z.2 • S.complexDiff ι x w :=
  complexifiedDiff_combThrough (S.J_J hx) v w z

/-- `J` of a complex combination is `i` times it. -/
theorem J_complexComb {x : X} (hx : x ∉ S.punctures) (v w : TangentSpace (𝓡∂ 4) x) (z : ℂ × ℂ) :
    S.J x (S.complexComb v w z) = S.complexComb v w (Complex.I • z) :=
  map_combThrough (S.J_J hx) v w z

/-- Vectors with independent images give coordinates of the tangent space. -/
theorem bijective_complexComb {x : X} (hx : x ∉ S.punctures) {v w : TangentSpace (𝓡∂ 4) x}
    (h : plucker (S.complexDiff ι x v) (S.complexDiff ι x w) ≠ 0) :
    Function.Bijective (S.complexComb v w) :=
  bijective_combThrough (S.J_J hx) h

/-- The complex coordinates given by two vectors with independent images. -/
def complexFrame {x : X} (hx : x ∉ S.punctures) {v w : TangentSpace (𝓡∂ 4) x}
    (h : plucker (S.complexDiff ι x v) (S.complexDiff ι x w) ≠ 0) :
    TangentSpace (𝓡∂ 4) x ≃L[ℝ] ℂ × ℂ :=
  haveI : T2Space (TangentSpace (𝓡∂ 4) x) :=
    inferInstanceAs (T2Space (EuclideanSpace ℝ (Fin 4)))
  (LinearEquiv.ofBijective (S.complexComb v w)
    (S.bijective_complexComb hx h)).toContinuousLinearEquiv.symm

/-- The inverse of the coordinates is the combination. -/
theorem complexFrame_symm_apply {x : X} (hx : x ∉ S.punctures) {v w : TangentSpace (𝓡∂ 4) x}
    (h : plucker (S.complexDiff ι x v) (S.complexDiff ι x w) ≠ 0) (z : ℂ × ℂ) :
    (S.complexFrame hx h).symm z = S.complexComb v w z := rfl

/-- The coordinates are complex linear. -/
theorem complexFrame_J {x : X} (hx : x ∉ S.punctures) {v w : TangentSpace (𝓡∂ 4) x}
    (h : plucker (S.complexDiff ι x v) (S.complexDiff ι x w) ≠ 0)
    (u : TangentSpace (𝓡∂ 4) x) :
    S.complexFrame hx h (S.J x u) = Complex.I • S.complexFrame hx h u := by
  obtain ⟨z, rfl⟩ := (S.complexFrame hx h).symm.surjective u
  rw [ContinuousLinearEquiv.apply_symm_apply]
  apply (S.complexFrame hx h).symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply, complexFrame_symm_apply, complexFrame_symm_apply,
    S.J_complexComb hx]

/-- Some two vectors of a tangent space have independent images. -/
theorem exists_plucker_ne_zero (hinj : ∀ x, Function.Injective (mfderiv (𝓡∂ 4) (𝓡 n) ι x))
    {x : X} (hx : x ∉ S.punctures) :
    ∃ v w : TangentSpace (𝓡∂ 4) x,
      plucker (S.complexDiff ι x v) (S.complexDiff ι x w) ≠ 0 :=
  exists_plucker_complexifiedDiff_ne_zero hinj (S.J_J hx)

/-- The image of a vector varies continuously. -/
theorem continuousAt_complexDiff (hι : ContMDiff (𝓡∂ 4) (𝓡 n) ∞ ι) {Z : Type}
    [TopologicalSpace Z] {b : Z → X} {f : ∀ z, TangentSpace (𝓡∂ 4) (b z)} {z₀ : Z}
    (hP : ∀ z, b z ∉ S.punctures)
    (hf : ContinuousAt (fun z => (⟨b z, f z⟩ : TangentBundle (𝓡∂ 4) X)) z₀) :
    ContinuousAt (fun z => S.complexDiff ι (b z) (f z)) z₀ :=
  continuousAt_complexifiedDiff (J := fun z => S.J (b z)) hι hf (S.continuousAt_J hP hf)

variable (ι)

/-- The family over `X ∖ P` of the images of the tangent spaces. -/
def planeFamily (hι : ContMDiff (𝓡∂ 4) (𝓡 n) ∞ ι)
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡∂ 4) (𝓡 n) ι x)) :
    PlaneFamily ↥(S.punctures : Set X)ᶜ n :=
  tangentPlanes (fun y : ↥(S.punctures : Set X)ᶜ => S.J y.1) (fun y => S.J_J y.2)
    (fun _ _ => S.continuousAt_J fun y : ↥(S.punctures : Set X)ᶜ => y.2) continuous_subtype_val
    hι hinj

variable {ι} (hι : ContMDiff (𝓡∂ 4) (𝓡 n) ∞ ι)
  (hinj : ∀ x, Function.Injective (mfderiv (𝓡∂ 4) (𝓡 n) ι x))

/-- The pairs of tangent vectors to the pairs of the family. -/
def pairsToPlanes : C(S.Pairs, (S.planeFamily ι hι hinj).Pairs) :=
  ⟨fun p => ⟨(⟨p.1.proj, p.2⟩, S.complexDiff ι p.1.proj p.1.2.1,
    S.complexDiff ι p.1.proj p.1.2.2), ⟨_, rfl⟩, ⟨_, rfl⟩⟩, by
    have h : Continuous fun p : S.Pairs =>
        (((⟨p.1.proj, p.1.2.1⟩ : TangentBundle (𝓡∂ 4) X),
          (⟨p.1.proj, p.1.2.2⟩ : TangentBundle (𝓡∂ 4) X))) :=
      (FiberBundle.Prod.isInducing_diag (EuclideanSpace ℝ (Fin 4)) (TangentSpace (𝓡∂ 4) : X → Type)
        (EuclideanSpace ℝ (Fin 4)) (TangentSpace (𝓡∂ 4) : X → Type)).continuous.comp
          continuous_subtype_val
    refine Continuous.subtype_mk ((((FiberBundle.continuous_proj _ _).comp
      (continuous_fst.comp h)).subtype_mk fun p => p.2).prodMk (Continuous.prodMk ?_ ?_)) _
    · exact continuous_iff_continuousAt.2 fun p₀ =>
        S.continuousAt_complexDiff hι (b := fun p : S.Pairs => p.1.proj)
          (f := fun p => p.1.2.1) (fun p => p.2) (continuous_fst.comp h).continuousAt
    · exact continuous_iff_continuousAt.2 fun p₀ =>
        S.continuousAt_complexDiff hι (b := fun p : S.Pairs => p.1.proj)
          (f := fun p => p.1.2.2) (fun p => p.2) (continuous_snd.comp h).continuousAt⟩

/-- The tangent vector with a given image. -/
def preimageVector (p : (S.planeFamily ι hι hinj).Vectors) : TangentSpace (𝓡∂ 4) p.1.1.1 :=
  p.2.choose

/-- The image of the tangent vector with a given image. -/
theorem complexDiff_preimageVector (p : (S.planeFamily ι hι hinj).Vectors) :
    S.complexDiff ι p.1.1.1 (S.preimageVector hι hinj p) = p.1.2 :=
  p.2.choose_spec

/-- The tangent vector varies continuously with its image. -/
theorem continuous_preimageVector :
    Continuous fun p : (S.planeFamily ι hι hinj).Vectors =>
      (⟨p.1.1.1, S.preimageVector hι hinj p⟩ : TangentBundle (𝓡∂ 4) X) := by
  set T := S.planeFamily ι hι hinj
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  obtain ⟨U, s, s', hU, hx, hs, hs', h⟩ := exists_frame_fields (fun y : ↥(S.punctures : Set X)ᶜ => S.J y.1) (fun y => S.J_J y.2)
    (fun _ _ => S.continuousAt_J fun y : ↥(S.punctures : Set X)ᶜ => y.2) continuous_subtype_val
    hι hinj p₀.1.1
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h _ hx)
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hi
  let b : T.Vectors → ↥(S.punctures : Set X)ᶜ := fun p => p.1.1
  have hπ : Continuous b := T.vectorsProj.continuous
  let σ : T.Vectors → Fin n → ℂ := fun p => S.complexDiff ι (b p).1 (s (b p))
  let σ' : T.Vectors → Fin n → ℂ := fun p => S.complexDiff ι (b p).1 (s' (b p))
  have hsc : ContinuousAt (fun p => (⟨(b p).1, s (b p)⟩ : TangentBundle (𝓡∂ 4) X)) p₀ :=
    (hs _ hx).comp (x := p₀) hπ.continuousAt
  have hsc' : ContinuousAt (fun p => (⟨(b p).1, s' (b p)⟩ : TangentBundle (𝓡∂ 4) X)) p₀ :=
    (hs' _ hx).comp (x := p₀) hπ.continuousAt
  have hσ : ContinuousAt σ p₀ := S.continuousAt_complexDiff hι (fun p => (b p).2) hsc
  have hσ' : ContinuousAt σ' p₀ := S.continuousAt_complexDiff hι (fun p => (b p).2) hsc'
  have hu : ContinuousAt (fun p : T.Vectors => p.1.2) p₀ :=
    (continuous_snd.comp continuous_subtype_val).continuousAt
  have hent : ∀ {a b : T.Vectors → Fin n → ℂ}, ContinuousAt a p₀ → ContinuousAt b p₀ →
      ContinuousAt (fun p => plucker (a p) (b p) i k) p₀ := fun ha hb =>
    ((continuousAt_pi.1 ha i).mul (continuousAt_pi.1 hb k)).sub
      ((continuousAt_pi.1 ha k).mul (continuousAt_pi.1 hb i))
  let c : T.Vectors → ℂ × ℂ := fun p =>
    (plucker p.1.2 (σ' p) i k / plucker (σ p) (σ' p) i k,
      plucker (σ p) p.1.2 i k / plucker (σ p) (σ' p) i k)
  have hc : ContinuousAt c p₀ :=
    ((hent hu hσ').div (hent hσ hσ') hk).prodMk ((hent hσ hu).div (hent hσ hσ') hk)
  have hJ := S.continuousAt_J (b := fun p => (b p).1) (fun p => (b p).2) hsc
  have hJ' := S.continuousAt_J (b := fun p => (b p).1) (fun p => (b p).2) hsc'
  have hr : ∀ {g : T.Vectors → ℂ}, ContinuousAt g p₀ →
      ContinuousAt (fun p => (g p).re) p₀ ∧ ContinuousAt (fun p => (g p).im) p₀ := fun hg =>
    ⟨Complex.continuous_re.continuousAt.comp hg, Complex.continuous_im.continuousAt.comp hg⟩
  have hcomb : ContinuousAt (fun p => (⟨(b p).1,
      S.complexComb (s (b p)) (s' (b p)) (c p)⟩ : TangentBundle (𝓡∂ 4) X)) p₀ :=
    continuousAt_tangent_add (continuousAt_tangent_add (continuousAt_tangent_add
      (continuousAt_tangent_smul (hr (continuous_fst.continuousAt.comp hc)).1 hsc)
      (continuousAt_tangent_smul (hr (continuous_fst.continuousAt.comp hc)).2 hJ))
      (continuousAt_tangent_smul (hr (continuous_snd.continuousAt.comp hc)).1 hsc'))
      (continuousAt_tangent_smul (hr (continuous_snd.continuousAt.comp hc)).2 hJ')
  refine hcomb.congr ?_
  filter_upwards [(hent hσ hσ').preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hk)] with p hp
  have hne : plucker (σ p) (σ' p) ≠ 0 := fun h0 => hp (congrFun (congrFun h0 i) k)
  obtain ⟨z, hz⟩ := (S.bijective_complexComb (b p).2 hne).2 (S.preimageVector hι hinj p)
  have hp2 : p.1.2 = z.1 • σ p + z.2 • σ' p := by
    rw [← S.complexDiff_preimageVector hι hinj p, ← hz, S.complexDiff_complexComb (b p).2]
  change Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) (b p).1 _ = Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) (b p).1 _
  rw [← hz]
  refine congrArg (fun z => Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) (b p).1 (S.complexComb (s (b p)) (s' (b p)) z)) ?_
  have hp' : plucker (σ p) (σ' p) i k ≠ 0 := hp
  refine Prod.ext ((div_eq_iff hp').2 ?_) ((div_eq_iff hp').2 ?_) <;> rw [hp2] <;>
    simp only [plucker, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

/-- The pairs of the family to the pairs of tangent vectors. -/
def pairsOfPlanes : C((S.planeFamily ι hι hinj).Pairs, S.Pairs) :=
  ⟨fun p => ⟨⟨p.1.1.1, S.preimageVector hι hinj ⟨(p.1.1, p.1.2.1), p.2.1⟩,
      S.preimageVector hι hinj ⟨(p.1.1, p.1.2.2), p.2.2⟩⟩, p.1.1.2⟩, by
    refine Continuous.subtype_mk ?_ _
    rw [(FiberBundle.Prod.isInducing_diag (EuclideanSpace ℝ (Fin 4))
      (TangentSpace (𝓡∂ 4) : X → Type) (EuclideanSpace ℝ (Fin 4))
      (TangentSpace (𝓡∂ 4) : X → Type)).continuous_iff]
    have h1 : Continuous fun p : (S.planeFamily ι hι hinj).Pairs =>
        (⟨(p.1.1, p.1.2.1), p.2.1⟩ : (S.planeFamily ι hι hinj).Vectors) := by fun_prop
    have h2 : Continuous fun p : (S.planeFamily ι hι hinj).Pairs =>
        (⟨(p.1.1, p.1.2.2), p.2.2⟩ : (S.planeFamily ι hι hinj).Vectors) := by fun_prop
    exact ((S.continuous_preimageVector hι hinj).comp h1).prodMk
      ((S.continuous_preimageVector hι hinj).comp h2)⟩

/-- The maps between the pairs compose to the identity. -/
theorem pairsToPlanes_pairsOfPlanes (p : (S.planeFamily ι hι hinj).Pairs) :
    S.pairsToPlanes hι hinj (S.pairsOfPlanes hι hinj p) = p := by
  apply Subtype.ext
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact Subtype.ext rfl
  · exact S.complexDiff_preimageVector hι hinj ⟨(p.1.1, p.1.2.1), p.2.1⟩
  · exact S.complexDiff_preimageVector hι hinj ⟨(p.1.1, p.1.2.2), p.2.2⟩

/-- The maps between the pairs compose to the identity the other way round. -/
theorem pairsOfPlanes_pairsToPlanes (q : S.Pairs) :
    S.pairsOfPlanes hι hinj (S.pairsToPlanes hι hinj q) = q := by
  have h1 : S.preimageVector hι hinj ⟨((⟨q.1.proj, q.2⟩ : ↥(S.punctures : Set X)ᶜ),
      S.complexDiff ι q.1.proj q.1.2.1), ⟨_, rfl⟩⟩ = q.1.2.1 :=
    S.complexDiff_injective hinj _ (S.complexDiff_preimageVector hι hinj _)
  have h2 : S.preimageVector hι hinj ⟨((⟨q.1.proj, q.2⟩ : ↥(S.punctures : Set X)ᶜ),
      S.complexDiff ι q.1.proj q.1.2.2), ⟨_, rfl⟩⟩ = q.1.2.2 :=
    S.complexDiff_injective hinj _ (S.complexDiff_preimageVector hι hinj _)
  apply Subtype.ext
  refine Bundle.TotalSpace.ext rfl (heq_of_eq (Prod.ext ?_ ?_))
  · exact h1
  · exact h2

/-- The map to the pairs of the family on the pairs at one point. -/
theorem pairsToPlanes_pairsAt {x : X} (hx : x ∉ S.punctures)
    (p : TangentSpace (𝓡∂ 4) x × TangentSpace (𝓡∂ 4) x) :
    (S.pairsToPlanes hι hinj (S.pairsAt x hx p)).1 =
      ((⟨x, hx⟩ : ↥(S.punctures : Set X)ᶜ), S.complexDiff ι x p.1, S.complexDiff ι x p.2) :=
  rfl

/-- The map to the pairs of the family on the zero section. -/
theorem pairsToPlanes_zeroPair (x : ↥(S.punctures : Set X)ᶜ) :
    S.pairsToPlanes hι hinj (S.zeroPair x) =
      ⟨(x, 0, 0), ⟨0, map_zero _⟩, ⟨0, map_zero _⟩⟩ := by
  apply Subtype.ext
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact Subtype.ext rfl
  · exact map_zero _
  · exact map_zero _

/-- Independent pairs of tangent vectors are those with independent images. -/
theorem mem_independentPairs_iff (p : S.Pairs) :
    p ∈ S.independentPairs ↔
      S.pairsToPlanes hι hinj p ∈ (S.planeFamily ι hι hinj).independent := by
  obtain ⟨⟨x, v, w⟩, hx⟩ := p
  change LinearIndependent ℝ ![v, S.J x v, w, S.J x w] ↔
    plucker (S.complexDiff ι x v) (S.complexDiff ι x w) ≠ 0
  refine ⟨fun h h0 => ?_, fun h => ?_⟩
  · obtain ⟨v₀, w₀, hvw⟩ := S.exists_plucker_ne_zero hinj (x := x) hx
    have hd := S.mapsTo_determinant x hx (S.complexFrame hx hvw) (S.complexFrame_J hx hvw)
      (show ((v, w) : _ × _) ∈ S.pairsAt x hx ⁻¹' S.independentPairs from h)
    refine hd ?_
    have hc : ∀ u, S.complexDiff ι x u = (S.complexFrame hx hvw u).1 • S.complexDiff ι x v₀ +
        (S.complexFrame hx hvw u).2 • S.complexDiff ι x w₀ := fun u => by
      rw [← S.complexDiff_complexComb hx, ← S.complexFrame_symm_apply hx hvw,
        ContinuousLinearEquiv.symm_apply_apply]
    rw [hc v, hc w, plucker_comb] at h0
    have h0' := (smul_eq_zero.1 h0).resolve_right hvw
    exact funext fun _ => h0'
  · refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    have h' : S.complexComb v w (⟨g 0, g 1⟩, ⟨g 2, g 3⟩) = 0 := by
      simpa [combThrough, Fin.sum_univ_four] using hg
    have hz := (S.bijective_complexComb hx h).1 (h'.trans (map_zero _).symm)
    have h1 := congrArg Prod.fst hz
    have h2 := congrArg Prod.snd hz
    intro j
    fin_cases j
    exacts [congrArg Complex.re h1, congrArg Complex.im h1, congrArg Complex.re h2,
      congrArg Complex.im h2]

/-- The map to the pairs of the family respects independence. -/
theorem mapsTo_pairsToPlanes :
    MapsTo (S.pairsToPlanes hι hinj) S.independentPairs (S.planeFamily ι hι hinj).independent :=
  fun p hp => (S.mem_independentPairs_iff hι hinj p).1 hp

/-- The map from the pairs of the family respects independence. -/
theorem mapsTo_pairsOfPlanes :
    MapsTo (S.pairsOfPlanes hι hinj) (S.planeFamily ι hι hinj).independent S.independentPairs :=
  fun p hp => (S.mem_independentPairs_iff hι hinj _).2
    (by rwa [pairsToPlanes_pairsOfPlanes])

end AlmostComplexPair

end FurtherProofs.DInvariant.FloerAnalysis

end
