/-
The scalars of two families of circles of which one has a handleslide.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Diagrams
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BasePoint.ArcNeighbourhood
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.PairIsotopy
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Slide.NormalSign
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Slide.Place
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Slide.RingSlide

/-!
# Handleslides keep the scalar

Isotopies bring a handleslide of the second family of circles to its standard place, a ring about
the circle that stays, where the scalars before and after it are compared.

## Main result

* `HasPairValue.slide`: the scalar stays in a handleslide of the second family.
-/

open Set Function CategoryTheory MonoidalCategory Manifold FloerAnalysis FloerAnalysis.MOV
open HeegaardFloer.CurveFamily
open scoped Manifold ContDiff

universe v u

namespace FurtherProofs.KuperbergFramed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H L : C} [HopfObj H] {P : Kuperberg.TypedIntegrals H L}
  {X : Canon.ClosedOrientedManifold 3}
  {F : (p : X.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {A : Stage X}
  {H₁ H₂ : Set X.carrier} {z : End (𝟙_ C)} {n : ℕ} {a b b' : Fin n → Circle → A.diagram.Surface}

/-- The ring of a slide in the surface of a stage, in the manifold. -/
theorem isRingPlace_of_isSlidePlace {h : X.carrier → ℝ} (h0 : ∀ x, h (A.map x) = 0) {m j : Fin n}
    {κ : ℂ → A.diagram.Surface} (hκ : IsSlidePlace (range ∘ a) (range ∘ b) (range ∘ b') m j κ) :
    IsRingPlace h (fun i => range (A.map ∘ a i)) (fun l => range (A.map ∘ b l))
      (range (A.map ∘ b' j)) m j (A.map ∘ κ) := by
  have hinj : Injective A.map := A.placed.isEmbedding.injective
  refine ⟨⟨hκ.isDisc.isOpen, A.placed.contMDiff.comp_contMDiffOn hκ.isDisc.contMDiffOn,
    fun v hv w hw e => hκ.isDisc.injOn hv hw (hinj e), fun v hv => ?_, fun v _ => h0 _⟩, ?_, ?_,
    fun l hm hj => ?_, ?_, fun i v hv hvi => ?_⟩
  · rw [mfderiv_comp v (A.placed.contMDiff.mdifferentiableAt (by simp))
      ((hκ.isDisc.contMDiffOn.contMDiffAt (hκ.isDisc.isOpen.mem_nhds hv)).mdifferentiableAt
        (by simp))]
    exact (A.placed.injective_mfderiv _).comp
      (BP.bijective_of_det_ne_zero (hκ.isDisc.det_pos v hv).ne').injective
  · rw [range_comp, show range (b m) = _ from hκ.circle, image_comp]
  · rw [range_comp, image_comp, ← image_inter hinj, show range (b j) ∩ _ = _ from hκ.line,
      image_comp]
  · rw [range_comp, image_comp, disjoint_image_iff hinj]
    exact hκ.disjoint l hm hj
  · rw [range_comp, range_comp, show range (b' j) = _ from hκ.graph, image_union,
      image_sdiff hinj, image_comp, image_comp]
    rfl
  · obtain ⟨T, -, hT, hTi⟩ := hκ.rays i
    obtain ⟨u, hu⟩ := hvi
    obtain ⟨w, ⟨hw, r, hr, t, ht, rfl⟩, hwv⟩ := hTi.subset ⟨⟨u, hinj hu⟩, mem_image_of_mem κ hv⟩
    obtain rfl := hκ.isDisc.injOn hw hv hwv
    refine ⟨?_, fun s hs hsv => ?_⟩
    · have h1 := mul_lt_mul_of_pos_left (hT t ht) hr
      rwa [Complex.smul_im, Complex.smul_re, smul_eq_mul, smul_eq_mul, abs_mul, abs_of_pos hr,
        ← mul_neg]
    · obtain ⟨u', hu'⟩ := (hTi.superset
        ⟨_, ⟨hsv, s * r, mul_pos hs hr, t, ht, smul_smul s r t⟩, rfl⟩).1
      exact ⟨u', congrArg A.map hu'⟩

/-- The scalar stays when the second family has a handleslide in its standard place. -/
theorem HasPairValue.slide_of_isSlidePlace (ha : IsSystem (range A.diagram.w) a)
    (hb : IsSystem (range A.diagram.w) b) (hb' : IsSystem (range A.diagram.w) b') {m j : Fin n}
    {κ : ℂ → A.diagram.Surface} (hκ : IsSlidePlace (range ∘ a) (range ∘ b) (range ∘ b') m j κ)
    (hw : Disjoint (range A.diagram.w) (closure (κ '' slideRing)))
    (hz : HasPairValue P F A H₁ H₂ (fun i => range (a i)) (fun i => range (b i)) z) :
    HasPairValue P F A H₁ H₂ (fun i => range (a i)) (fun i => range (b' i)) z := by
  obtain ⟨hH, F', h, α, β, χ, hF', hneg, hpos, hα, hβ, hpt, hL⟩ := hz
  have hinj : Injective A.map := A.placed.isEmbedding.injective
  have hclosed : Topology.IsClosedEmbedding A.map :=
    ⟨A.placed.isEmbedding, A.placed.range_eq ▸ isClosed_frontier⟩
  have h0 : ∀ x, h (A.map x) = 0 := fun x =>
    le_antisymm (hneg.le (hH.map_mem _).1) (hpos.le (hH.map_mem _).2)
  have hsurf : {p | h p = 0} = range A.map := by
    have h1 : H₁ ∩ H₂ = frontier A.side := by
      rw [A.isOpen_side.frontier_eq]
      rcases hH with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [rfl, inter_comm _ _]
    rw [A.placed.range_eq, ← h1, hneg, hpos]
    ext p
    exact le_antisymm_iff (a := h p) (b := 0)
  have hcirc : ∀ {c : Circle → A.diagram.Surface}, IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c →
      ∀ u, IsBasedCircle (𝓡 3) fun z => (A.map ∘ c) (u * z) := fun {c} hc =>
    isBasedCircle_mul (isSmoothEmbedding_of_injective_mfderiv (by simp)
      (A.placed.contMDiff.comp hc.contMDiff) (hinj.comp hc.isEmbedding.injective) fun z => by
        rw [mfderiv_comp z (A.placed.contMDiff.mdifferentiableAt (by simp))
          (hc.contMDiff.mdifferentiableAt (by simp))]
        exact (A.placed.injective_mfderiv _).comp (hc.isImmersion.injective_mfderiv (by simp) _))
  obtain ⟨-, θl, ϑl, ψl, θu, ϑu, ψu, hC, -⟩ := id hL
  -- the ring, with the right direction of the angle
  obtain ⟨c, hc, hcpos, hcκ⟩ : ∃ c : ℂ → X.carrier,
      IsRingPlace h (fun i => range (A.map ∘ a i)) (fun l => range (A.map ∘ b l))
        (range (A.map ∘ b' j)) m j c ∧
      (∀ G, IsFraming (.ofOther X.orientation) G → ∀ w : ℂ,
        w.im ∈ Ioo (-Real.log 5) (Real.log (3 / 2)) → 0 < normalDet G h (polarMap c) w) ∧
      c '' slideRing = A.map '' (κ '' slideRing) := by
    have h1 := isRingPlace_of_isSlidePlace h0 hκ
    rcases normalDet_polarMap_pos_or hC.isFraming hC.contMDiff hC.regular h1.1 with h2 | h2
    · exact ⟨_, h1, h2, image_comp _ _ _⟩
    · refine ⟨_, h1.conj, h2, (image_comp_conj _ fun v hv => conj_mem_slideRing hv).trans
        (image_comp _ _ _)⟩
  obtain ⟨x₀, hx₀, hχ₀⟩ : ∃ x₀ ∈ range A.diagram.w, A.map x₀ = χ 0 := by
    have h1 : χ 0 ∈ A.map '' range A.diagram.w := hpt ▸ mem_singleton _
    exact h1
  have hupd : ∀ l, update (fun l => range (A.map ∘ b l)) j (range (A.map ∘ b' j)) l =
      A.map '' range (b' l) := fun l => by
    by_cases hl : l = j
    · rw [hl, update_self, range_comp]
    · rw [update_of_ne hl, range_comp]
      exact congrArg (A.map '' ·) (hκ.eq l hl).symm
  have hχ : χ 0 ∉ closure (c '' slideRing) := fun h1 => by
    rw [hcκ, hclosed.closure_image_eq] at h1
    obtain ⟨x, hx, hx'⟩ := h1
    exact disjoint_left.1 hw hx₀ (hinj (hx'.trans hχ₀.symm) ▸ hx)
  have hconn : IsConnected ({p | h p = 0} \ ⋃ l,
      update (fun l => range (A.map ∘ b l)) j (range (A.map ∘ b' j)) l) := by
    simp only [hupd]
    rw [hsurf, ← image_iUnion, ← image_univ, ← image_sdiff hinj, ← compl_eq_univ_sdiff]
    refine ⟨⟨A.map x₀, mem_image_of_mem _ ?_⟩,
      hb'.isPreconnected_compl.image _ A.placed.isEmbedding.continuous.continuousOn⟩
    simp only [compl_iUnion, mem_iInter]
    exact fun l hl => disjoint_left.1 (hb'.disjoint_avoid l) hl hx₀
  obtain ⟨F₂, α', β', r, hF₂, hα', hβ', hL₂⟩ := hL.exists_slide_of_isRingPlace
    (a := fun i => A.map ∘ a i) (b := fun l => A.map ∘ b l) (fun i => hcirc (ha.1 i))
    (fun l => hcirc (hb.1 l)) (by simpa only [range_comp] using hα.symm)
    (by simpa only [range_comp] using hβ.symm) hκ.ne hc hcpos hχ hconn
  refine ⟨hH, F₂, h, α', β', _, hF'.trans hF₂, hneg, hpos, ?_, ?_, by simpa using hpt, hL₂⟩
  · simp only [hα', range_comp]
  · simp only [hβ', hupd]

attribute [local instance] Kuperberg.opHopfObj in
/-- **The scalar stays when the second family has a handleslide** off the marked point. -/
theorem HasPairValue.slide (hside : IsSide A.side) (ha : IsSystem (range A.diagram.w) a)
    (hb : IsSystem (range A.diagram.w) b) (hb' : IsSystem (range A.diagram.w) b')
    (hx : Crosses a b) (hx' : Crosses a b')
    (hs : IsSmoothHandleslide (range A.diagram.w) b b')
    (hz : HasPairValue P F A H₁ H₂ (fun i => range (a i)) (fun i => range (b i)) z) :
    HasPairValue P F A H₁ H₂ (fun i => range (a i)) (fun i => range (b' i)) z := by
  obtain ⟨a₁, b₁, b₁', m, j, κ, ha₁, hb₁, hb₁', hisoa, hbb, hisob, hx₁, hx₁', hx₂, hx₂', hκ, hw⟩ :=
    exists_isSlidePlace (finite_range A.diagram.w).isClosed ha hb hb' hs
  -- the first family moves to the place of the slide and back
  have move : ∀ {a a' b : Fin n → Circle → A.diagram.Surface}, IsSystem (range A.diagram.w) a →
      IsSystem (range A.diagram.w) a' → IsSystem (range A.diagram.w) b → Crosses a b →
      Crosses a' b → IsSmoothCircleIsotopy (range A.diagram.w) a a' →
      HasPairValue P F A H₁ H₂ (fun i => range (a i)) (fun i => range (b i)) z →
      HasPairValue P F A H₁ H₂ (fun i => range (a' i)) (fun i => range (b i)) z :=
    fun ha ha' hb hx hx' hi hz => hasPairValue_op_iff.1 ((hasPairValue_op_iff.2 hz).isotopy hside hb
      ⟨ha.1, ha.2, ha.3, crosses_symm hx⟩ ⟨ha'.1, ha'.2, ha'.3, crosses_symm hx'⟩ hi)
  have h1 := (move ha ha₁ hb hx hx₁ hisoa hz).congr rfl hbb
  have h2 := h1.slide_of_isSlidePlace ha₁ hb₁ hb₁' hκ hw
  have h3 := h2.isotopy hside ha₁ ⟨hb₁'.1, hb₁'.2, hb₁'.3, hx₂'⟩ ⟨hb'.1, hb'.2, hb'.3, hx₁'⟩ hisob
  exact move ha₁ ha hb' hx₁' hx' (isSmoothCircleIsotopy_symm hisoa) h3

end FurtherProofs.KuperbergFramed
