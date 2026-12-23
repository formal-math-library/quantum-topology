/-
The map from the split model to the model of a long neck with marked points.
-/
import Canon.Lemmas.FurtherProofs.NeckTriangles.InnerMap
import Canon.Lemmas.FurtherProofs.NeckTriangles.MarkedStructure

/-!
# The map from the split model

For small parameters the map at the outer tuples and the map at the inner tuples, where the point of
the torus is off the marked points, are together one local diffeomorphism `Θ`.  It carries the
product of a structure of the surface with the torus, scaled towards `i` near the marked points, to
every structure on the model that is that product at the outer tuples and the image of `i` at the
inner ones.

## Main results

* `FurtherProofs.NeckTriangles.eventually_exists_isSplitMap`: the map exists for every small
  parameter.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab PairBlend

section Split

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}

/-- **The split structure along a holomorphic map of the torus** to the surface of the added
point. -/
theorem splitPath_gluePoint (f : OpenPartialHomeomorph S S') {W : Set S'} (hW : IsOpen W)
    (hd : Disjoint f.target W) (hf : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f f.source)
    (hf' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f.symm f.target) {χ : S' → ℝ}
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x} (s : ℝ)
    (τ : OpenPartialHomeomorph AngleTorus S') (hτ : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω τ τ.source)
    {x : SymmetricProductSpace S d} {e : AngleTorus} (he : e ∈ τ.source)
    (hx : (x, τ e) ∈ (splitChart f hW hd).source) (v : Fin d → ℂ) (b : ℂ) :
    splitPath f hW hd χ J s (gluePoint f (x, τ e))
        (mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ)
          (fun p : SymmetricProductSpace S d × AngleTorus => gluePoint f (p.1, τ p.2)) (x, e)
          ((v, b) : (Fin d → ℂ) × ℂ)) =
      mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ)
        (fun p : SymmetricProductSpace S d × AngleTorus => gluePoint f (p.1, τ p.2)) (x, e)
        ((Scaling.scaleToI (χ (τ e)) (Scaling.modelMap (J s x)) v, Complex.I * b) :
          (Fin d → ℂ) × ℂ) := by
  have hsplit := (((contMDiffOn_splitChart (d := d) f hW hd hf hf').mdifferentiableOn
    (by simp)).mdifferentiableAt ((splitChart _ _ _).open_source.mem_nhds hx)).hasMFDerivAt
  have hnew : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) τ e (planeDeriv τ e) :=
    (((contMDiffOn_real hτ).mdifferentiableOn (by simp)).mdifferentiableAt
      (τ.open_source.mem_nhds he)).hasMFDerivAt
  have hP : HasMFDerivAt ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ))
      (fun p : SymmetricProductSpace S d × AngleTorus => (p.1, τ p.2)) (x, e)
      ((ContinuousLinearMap.fst ℝ (Fin d → ℂ) ℂ).prod
        ((planeDeriv τ e).comp (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ℂ))) :=
    (hasMFDerivAt_fst (x, e)).prodMk (hnew.comp (x, e) (hasMFDerivAt_snd (x, e)))
  have hD := ContinuousLinearMap.ext_iff.1 (HasMFDerivAt.comp (x, e) hsplit hP).mfderiv
  have hI : planeDeriv τ e (Complex.I * b) = Complex.I * planeDeriv τ e b :=
    mfderiv_mul_I τ hτ he b
  refine Eq.trans (congrArg _ (hD (v, b))) (Eq.trans ?_ (hD (_, Complex.I * b)).symm)
  refine (splitPath_apply (χ := χ) (J := J) f hW hd hf hf' s hx v (planeDeriv τ e b)).trans ?_
  rw [← hI]
  rfl

end Split

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {c c₀ : BoundaryCoordinates X 1} {r l : ℝ} {d : ℕ}

/-- The structure `J'` on the model is, at the outer tuples with a point of the torus near the
cross, the product of `J`, scaled towards `i` by `χ` of that point, with `i`. -/
def IsOuterProduct (c c₀ : BoundaryCoordinates X 1) (r : ℝ) (χ : AngleTorus → ℝ)
    (J : ∀ x : SymmetricProductSpace X d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (J' : ∀ y : SymmetricProductSpace (ModelSurface c) (d + 1),
      TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y) : Prop :=
  ∀ x ∈ outerTuples c₀ r, ∀ e ∈ crossNbhd 1, ∀ (v : Fin d → ℂ) (b : ℂ),
    J' (gluePoint (oldMap c) (x, newMap c e))
        (mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ)
          (fun p : SymmetricProductSpace X d × AngleTorus =>
            gluePoint (oldMap c) (p.1, newMap c p.2)) (x, e) ((v, b) : (Fin d → ℂ) × ℂ)) =
      mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ)
        (fun p : SymmetricProductSpace X d × AngleTorus =>
          gluePoint (oldMap c) (p.1, newMap c p.2)) (x, e)
        ((Scaling.scaleToI (χ e) (Scaling.modelMap (J x)) v, Complex.I * b) : (Fin d → ℂ) × ℂ)

/-- The map at the outer tuples carries the scaled products to each other. -/
theorem outerMap_intertwines (ht : (c₀.coord 0).target = ball 0 4) (hr : 2 * r < 4)
    {Θ : OpenPartialHomeomorph (SymmetricProductSpace (X ⊕ AngleTorus) (d + 1))
      (SymmetricProductSpace (ModelSurface c) (d + 1))}
    (hsm : ContMDiffOn 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ Θ Θ.source)
    (hs : ∀ x ∈ outerTuples c₀ r, ∀ e ∈ crossNbhd 1, sumTuple x e ∈ Θ.source)
    (hv : ∀ x ∈ outerTuples c₀ r, ∀ e ∈ crossNbhd 1,
      Θ (sumTuple x e) = gluePoint (oldMap c) (x, newMap c e)) {χ : AngleTorus → ℝ}
    {J : ∀ x : SymmetricProductSpace X d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {J' : ∀ y : SymmetricProductSpace (ModelSurface c) (d + 1),
      TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y}
    (hJ' : IsOuterProduct c c₀ r χ J J') {x : SymmetricProductSpace X d}
    (hx : x ∈ outerTuples c₀ r) {e : AngleTorus} (he : e ∈ crossNbhd 1) (v : Fin (d + 1) → ℂ) :
    mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) Θ (sumTuple x e)
        (sumStructure χ J (sumTuple x e) v) =
      J' (Θ (sumTuple x e))
        (mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) Θ (sumTuple x e) v) := by
  obtain ⟨G, hGs, hGv, hG, hG', -⟩ := exists_sumOuterChart (d := d) (c₀ := c₀) ht hr
  have hp : (x, e) ∈ G.source := hGs ▸ ⟨hx, he⟩
  have hGe : ⇑G = fun p : SymmetricProductSpace X d × AngleTorus =>
    gluePoint (sumOld X) (p.1, sumNew X p.2) := funext hGv
  have hT := hJ' x hx e he
  rw [← hv x hx e he] at hT
  rw [show sumTuple x e = G (x, e) from (hGv (x, e)).symm] at hT ⊢
  refine Manifold.mfderiv_intertwines_of_comp_eq (a := fun u : (Fin d → ℂ) × ℂ =>
      ((Scaling.scaleToI (χ e) (Scaling.modelMap (J x)) u.1, Complex.I * u.2) : (Fin d → ℂ) × ℂ))
    (b := fun u => sumStructure χ J (G (x, e)) u) (c := fun u => J' (Θ (G (x, e))) u)
    (g := fun p => gluePoint (oldMap c) (p.1, newMap c p.2))
    ((hG.mdifferentiableOn (by simp)).mdifferentiableAt (G.open_source.mem_nhds hp))
    ((hsm.mdifferentiableOn (by simp)).mdifferentiableAt
      (Θ.open_source.mem_nhds ((hGv (x, e)) ▸ hs x hx e he)))
    ((Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn G hG hG' hp).mfderivToContinuousLinearEquiv
      (by simp)).surjective ?_ (fun u => ?_) (fun u => (hT u.1 u.2).symm) v
  · filter_upwards [G.open_source.mem_nhds hp] with q hq
    rw [hGs] at hq
    exact (congrArg Θ (hGv q)).trans (hv q.1 hq.1 q.2 hq.2)
  · rw [hGe]
    exact (splitPath_gluePoint (χ := Sum.elim (fun _ => 0) χ) (J := fun _ => J) (sumOld X)
      (isOpen_range_sumInr X) (disjoint_sumOld X) (contMDiffOn_sumOld X).1 (contMDiffOn_sumOld X).2
      0 (sumNew X) (contMDiffOn_sumNew X).1 ((sumNew_spec X).2.1 ▸ mem_univ e)
      ((mem_splitChart_source _ _ _).2 ⟨fun a _ => mem_sumOld_source a, e, rfl⟩) u.1 u.2).symm

omit [ChartedSpace ℂ X] [RiemannSurface X] in
/-- The tuples of the disjoint union whose point of the torus is off a closed set form an open
set. -/
theorem exists_isOpen_sumTuple {N : Set AngleTorus} (hN : IsClosed N) :
    ∃ U : Set (SymmetricProductSpace (X ⊕ AngleTorus) (d + 1)), IsOpen U ∧
      ∀ (x : SymmetricProductSpace X d) (e : AngleTorus), sumTuple x e ∈ U ↔ e ∉ N := by
  set Z := splitChart (d := d) (sumOld X) (isOpen_range_sumInr X) (disjoint_sumOld X) with hZ
  have hc : IsClosed (Sum.inr '' N : Set (X ⊕ AngleTorus)) := IsClosedEmbedding.inr.isClosedMap N hN
  refine ⟨Z.target ∩ Z.symm ⁻¹' (Prod.snd ⁻¹' (Sum.inr '' N)ᶜ),
    Z.symm.isOpen_inter_preimage (hc.isOpen_compl.preimage continuous_snd), fun x e => ?_⟩
  have hxe : (x, Sum.inr e) ∈ Z.source :=
    (mem_splitChart_source _ _ _).2 ⟨fun a _ => mem_sumOld_source a, e, rfl⟩
  have hv : sumTuple x e = Z (x, Sum.inr e) := rfl
  rw [hv, mem_inter_iff, and_iff_right (Z.map_source hxe), mem_preimage, mem_preimage,
    Z.left_inv hxe, mem_compl_iff, Sum.inr_injective.mem_set_image]

/-- **The map from the split model exists** for every small parameter.  It carries the scaled
product of a structure that is `i` on the tuples through the disc to every structure on the model
that is that product at the outer tuples and the image of `i` at the inner ones. -/
theorem eventually_exists_isSplitMap [CompactSpace X] {B : ℝ} (hB : 0 ≤ B) {m : ℕ}
    {O : Set (SymmetricProductSpace X (m + 1))} (hO : IsOpen O)
    (hsplit : ∀ x ∈ O, ∃ (b : X) (x₃ : SymmetricProductSpace X m),
      points x = b ::ₘ points x₃ ∧ (b ∈ (c₀.coord 0).source ∧ ‖c₀.coord 0 b‖ < 1) ∧
        ∀ a ∈ points x₃, a ∈ farSide c₀) {N : Set AngleTorus} (hN : IsClosed N) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (c : BoundaryCoordinates X 1) (β : ℂ → ℝ),
      IsShrunkCoordinate c c₀ (t ^ 20) → IsNeckCutoff β B (t ^ 5) →
      ∃ Θ, IsSplitMap c₀ c O N t β Θ ∧
        ∀ (χ : AngleTorus → ℝ)
          (J : ∀ x : SymmetricProductSpace X (m + 1),
            TangentSpace 𝓘(ℝ, Fin (m + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (m + 1) → ℂ) x)
          (J' : ∀ y : SymmetricProductSpace (ModelSurface c) (m + 1 + 1),
            TangentSpace 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) y →L[ℝ]
              TangentSpace 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) y),
          (∀ x, (∃ a ∈ points x, a ∈ (c₀.coord 0).source) →
            ∀ v : Fin (m + 1) → ℂ, J x v = Complex.I • v) →
          IsOuterProduct c c₀ (t ^ 5) χ J J' →
          IsBlendStructure c c₀ (t ^ 5) (t ^ 20) β O N J' →
          ∀ y ∈ Θ.source, ∀ v : Fin (m + 1 + 1) → ℂ,
            mfderiv 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) Θ y
                (sumStructure χ J y v) =
              J' (Θ y)
                (mfderiv 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) Θ y v) := by
  obtain ⟨ε, M, hrange⟩ := exists_isPairRange hB
  set C := ε⁻¹ + M + 1 with hC
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min (1 / 8) (1 / (|C| + 1)) by positivity)]
    with t ht c β hs hβ
  obtain ⟨ht0, ht1⟩ := ht
  have ht8 : t < 1 / 8 := ht1.trans_le (min_le_left _ _)
  have htC : (|C| + 1) * t ≤ 1 := by
    have := ht1.le.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hp : ∀ n : ℕ, 1 ≤ n → t ^ n ≤ t := fun n hn => by
    simpa using pow_le_pow_of_le_one ht0.le (by linarith) hn
  have h205 : t ^ 20 = t ^ 5 * t ^ 15 := by rw [← pow_add]
  have h53 : t ^ 5 = t ^ 3 * t ^ 2 := by rw [← pow_add]
  have hsmall : 8 * t ^ 20 ≤ t ^ 5 := by
    rw [h205]; nlinarith [hp 15 (by norm_num), pow_pos ht0 5]
  have hl : 8 * t ^ 20 ≤ 1 := by linarith [hp 20 (by norm_num)]
  have hr3 : 2 * t ^ 5 ≤ t ^ 3 := by
    rw [h53]; nlinarith [hp 2 (by norm_num), pow_pos ht0 3]
  have h3 : t ^ 3 < 1 := by linarith [hp 3 (by norm_num)]
  have hscale : IsPairScale B ε M (t ^ 20 / 4) (t ^ 5) β := by
    refine ⟨hrange, by positivity, hβ, ?_, by linarith [hp 5 (by norm_num)]⟩
    have hCt : C * t ^ 15 ≤ 1 := by
      refine le_trans ?_ htC
      calc C * t ^ 15 ≤ (|C| + 1) * t ^ 15 :=
            mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left (hp 15 (by norm_num)) (by positivity)
    calc 4 * C * (t ^ 20 / 4) = t ^ 5 * (C * t ^ 15) := by ring
      _ ≤ t ^ 5 := mul_le_of_le_one_right (by positivity) hCt
  have hr4 : 2 * t ^ 5 < 4 := by linarith
  have hl4 : 4 * t ^ 20 ≤ 1 := by linarith [hs.pos]
  have h4lr : 4 * t ^ 20 ≤ t ^ 5 := by linarith [hs.pos]
  obtain ⟨Θ₁, hs₁, ht₁, hv₁, hsm₁, hsm₁', -⟩ := hs.exists_outerMap (d := m + 1) h4lr hr4
  obtain ⟨Θ₂, hs₂, ht₂, hv₂, hsm₂, hsm₂', hpts₂, hsum₂, hJ₂⟩ :=
    exists_innerMap hs hscale hsmall hl hO hsplit
  obtain ⟨U, hU, hUN⟩ := exists_isOpen_sumTuple (X := X) (d := m + 1) hN
  set π' := pinchMap c (neckFunction c₀ β (t ^ 20)) with hπ'
  have hold : ∀ x ∈ outerTuples (d := m + 1) c₀ (t ^ 5), ∀ a ∈ points x, a ∈ (oldMap c).source :=
    fun x hx a ha => hs.mem_oldMap_source fun h => by
      linarith [(notMem_disc_iff hs.target₀ hr4).1 (hx a ha) h.1, hs.pos, pow_pos ht0 5, h.2]
  have hne : ∀ e ∈ crossNbhd 1, e ∈ (newMap c).source := fun e he =>
    (mem_newMap_source_crossNbhd hs.target he).1
  have hsum₁ : ∀ x ∈ outerTuples (d := m + 1) c₀ (t ^ 5), ∀ e ∈ crossNbhd 1,
      torusSum π' (gluePoint (oldMap c) (x, newMap c e)) = e := fun x hx e he => by
    refine (torusSum_eq_self (points_gluePoint (x, newMap c e)) fun w hw => ?_).trans
      (pinchMap_newMap c _ (hne e he))
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hw
    exact hs.pinchMap_eq_center hβ h4lr (hold x hx a ha) fun ha' =>
      ((notMem_disc_iff hs.target₀ hr4).1 (hx a ha) ha').le
  -- the inner map off the marked points
  set Θ₃ := Θ₂.restrOpen U hU with hΘ₃
  have hsrc₃ : ∀ y, y ∈ Θ₃.source ↔
      ∃ x ∈ innerTuples c₀ O, ∃ e ∈ crossNbhd 1, e ∉ N ∧ y = sumTuple x e := by
    intro y
    rw [hΘ₃, OpenPartialHomeomorph.restrOpen_source, hs₂]
    constructor
    · rintro ⟨⟨⟨x, e⟩, ⟨hx, he⟩, rfl⟩, hy⟩
      exact ⟨x, hx, e, he, (hUN x e).1 hy, rfl⟩
    · rintro ⟨x, hx, e, he, heN, rfl⟩
      exact ⟨⟨(x, e), ⟨hx, he⟩, rfl⟩, (hUN x e).2 heN⟩
  have htgt₃ : ∀ y, y ∈ Θ₃.target ↔ y ∈ innerTargets c c₀ (t ^ 20) β O ∧ torusSum π' y ∉ N := by
    intro y
    constructor
    · intro hy
      obtain ⟨x, hx, e, he, heN, h⟩ := (hsrc₃ _).1 (Θ₃.map_target hy)
      have hy' : Θ₂ (sumTuple x e) = y := h ▸ Θ₃.right_inv hy
      refine ⟨ht₂ ▸ hy.1, ?_⟩
      rwa [← hy', hsum₂ x hx e he]
    · rintro ⟨hy, hyN⟩
      have hy₂ : Θ₂.symm y ∈ Θ₂.source := Θ₂.map_target (ht₂ ▸ hy)
      rw [hs₂] at hy₂
      obtain ⟨⟨x, e⟩, ⟨hx, he⟩, h⟩ := hy₂
      have hy' : Θ₂ (sumTuple x e) = y := by
        rw [show sumTuple x e = Θ₂.symm y from h]
        exact Θ₂.right_inv (ht₂ ▸ hy)
      rw [← hy', hsum₂ x hx e he] at hyN
      rw [← hy']
      exact Θ₃.map_source ((hsrc₃ _).2 ⟨x, hx, e, he, hyN, rfl⟩)
  -- the two pieces together
  have heq : ∀ y ∈ Θ₁.source, y ∈ Θ₃.source → Θ₁ y = Θ₃ y := by
    intro y hy hy'
    rw [hs₁] at hy
    obtain ⟨⟨x, e⟩, ⟨hx, he⟩, rfl⟩ := hy
    obtain ⟨x', hx', e', he', -, h⟩ := (hsrc₃ _).1 hy'
    obtain ⟨rfl, rfl⟩ := sumTuple_inj h
    exact (hv₁ _ hx _ he).trans (hv₂ _ hx' hx _ he).symm
  have himg : ∀ y ∈ Θ₁.target, y ∈ Θ₃.target → Θ₁.symm y ∈ Θ₃.source := by
    intro y hy hy'
    rw [ht₁] at hy
    obtain ⟨⟨x, e⟩, ⟨hx, he⟩, rfl⟩ := hy
    obtain ⟨⟨h2, ⟨x', hx', hxy⟩, -⟩, hyN⟩ := (htgt₃ _).1 hy'
    simp only at h2 hxy hyN ⊢
    rw [hsum₁ x hx e he] at hyN
    rw [hs.countP_innerSide_gluePoint hl4 (hold x hx) (hne e he)] at h2
    rw [hs.map_oldRetract_gluePoint hl4 (hold x hx) (hne e he)] at hxy
    have hcol : SymmetricProductSpace.map (collapseDisc c₀ 1) x = x' := by
      have := congrArg points hxy
      rw [points_appendPoint, points_appendPoint, Multiset.cons_inj_right] at this
      exact (SymmetricProductSpace.ext this).symm
    rw [show gluePoint (oldMap c) (x, newMap c e) = Θ₁ (sumTuple x e) from (hv₁ x hx e he).symm,
      Θ₁.left_inv (hs₁ ▸ mem_image_of_mem _ (mk_mem_prod hx he)), hsrc₃]
    exact ⟨x, ⟨Nat.succ_injective h2, hcol ▸ hx'⟩, e, he, hyN, rfl⟩
  have : Nonempty (SymmetricProductSpace (X ⊕ AngleTorus) (m + 1 + 1)) :=
    ⟨SymmetricProductSpace.mk fun _ => Sum.inr torusCenter⟩
  obtain ⟨Θ, hsrc, htgt, hE₁, hE₃, hsm, hsm'⟩ :=
    Manifold.exists_openPartialHomeomorph_union Θ₁ Θ₃ hsm₁ hsm₁' (hsm₂.mono inter_subset_left)
      (hsm₂'.mono inter_subset_left) heq himg
  have hout : ∀ x ∈ outerTuples c₀ (t ^ 5), ∀ e ∈ crossNbhd 1, sumTuple x e ∈ Θ.source :=
    fun x hx e he => hsrc ▸ Or.inl (hs₁ ▸ mem_image_of_mem _ (mk_mem_prod hx he))
  have hval : ∀ x ∈ outerTuples c₀ (t ^ 5), ∀ e ∈ crossNbhd 1,
      Θ (sumTuple x e) = gluePoint (oldMap c) (x, newMap c e) := fun x hx e he =>
    (hE₁ (hs₁ ▸ mem_image_of_mem _ (mk_mem_prod hx he))).trans (hv₁ x hx e he)
  -- a tuple of the domain is an outer or an inner one
  have hcases : ∀ y ∈ Θ.source, (∃ x ∈ outerTuples c₀ (t ^ 5), ∃ e ∈ crossNbhd 1,
        y = sumTuple x e) ∨
      ∃ x ∈ innerTuples c₀ O, ∃ e ∈ crossNbhd 1, e ∉ N ∧ y = sumTuple x e ∧ y ∈ Θ₃.source := by
    intro y hy
    rw [hsrc] at hy
    rcases hy with hy | hy
    · rw [hs₁] at hy
      obtain ⟨⟨x, e⟩, ⟨hx, he⟩, rfl⟩ := hy
      exact Or.inl ⟨x, hx, e, he, rfl⟩
    · obtain ⟨x, hx, e, he, heN, h⟩ := (hsrc₃ y).1 hy
      exact Or.inr ⟨x, hx, e, he, heN, h, hy⟩
  refine ⟨Θ, ⟨hsm, hsm', ?_, hout, hval, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro y hy
    rcases hcases y hy with ⟨x, -, e, he, h⟩ | ⟨x, -, e, he, -, h, -⟩ <;> exact ⟨x, e, he, h⟩
  · exact fun x hx e he heN => hsrc ▸ Or.inr ((hsrc₃ _).2 ⟨x, hx, e, he, heN, rfl⟩)
  · intro x hx e he
    rcases hcases _ he with ⟨x', hx', e', he', h⟩ | ⟨x', hx', e', he', -, -, h₃⟩
    · exact absurd ((sumTuple_inj h).1 ▸ hx') hx
    · rw [hE₃ h₃]
      exact ((htgt₃ _).1 (Θ₃.map_source h₃)).1.1
  · intro y hy q hq hcl
    have hin : oldMap c q ∉ innerSide c c₀ 1 := fun h => hcl (subset_closure h)
    rcases hcases y hy with ⟨x, hx, e, he, rfl⟩ | ⟨x, hx, e, he, -, rfl, h₃⟩
    · rw [hval x hx e he, sumTuple, points_gluePoint, points_gluePoint]
      simp only [Multiset.mem_cons, Multiset.mem_map]
      constructor
      · rintro (h | ⟨a, ha, h⟩)
        · exact absurd (h ▸ Or.inl ((newMap c).map_source (hne e he))) hin
        · exact Or.inr ⟨a, ha, congrArg Sum.inl ((oldMap c).injOn (hold x hx a ha) hq h)⟩
      · rintro (h | ⟨a, ha, h⟩)
        · exact absurd h Sum.inl_ne_inr
        · exact Or.inr ⟨a, ha, congrArg (oldMap c) (Sum.inl_injective h)⟩
    · rw [hE₃ h₃]
      exact hpts₂ _ h₃.1 q hq hin
  · intro x e hy
    rcases hcases _ hy with ⟨x', hx', e', he', h⟩ | ⟨x', hx', e', he', -, h, h₃⟩
    · obtain ⟨rfl, rfl⟩ := sumTuple_inj h
      rw [hval x hx' e he', hsum₁ x hx' e he']
    · obtain ⟨rfl, rfl⟩ := sumTuple_inj h
      rw [hE₃ h₃]
      exact hsum₂ x hx' e he'
  · intro y hy hsum
    set Φ := splitChart (d := m + 1) (outerPiece c c₀ (t ^ 3))
      (isOpen_innerSide c c₀ (t ^ 3)) (disjoint_outerPiece_innerSide c c₀ _)
    obtain ⟨⟨x, z⟩, hxz, rfl⟩ : ∃ p ∈ Φ.source, Φ p = y := ⟨_, Φ.map_target hy, Φ.right_inv hy⟩
    obtain ⟨hxs, hz⟩ := (mem_splitChart_source _ _ _).1 hxz
    have hx : x ∈ outerTuples c₀ (t ^ 5) := fun a ha =>
      (notMem_disc_iff hs.target₀ hr4).2 fun ha' => lt_of_not_ge fun hle =>
        (hs.mem_outerPiece_source (by linarith [hs.pos]) (by linarith)).1 (hxs a ha)
          ⟨ha', hle.trans hr3⟩
    have hpts : points (Φ (x, z)) = z ::ₘ (points x).map (oldMap c) := by
      rw [show Φ (x, z) = gluePoint (outerPiece c c₀ (t ^ 3)) (x, z) from rfl,
        points_gluePoint, coe_outerPiece]
    rw [torusSum_eq_self hpts fun w hw => ?_] at hsum
    · have hzT : z ∈ (newMap c).target := by
        by_contra hzT
        exact notMem_punctureDisc_of_mem_crossNbhd one_le_two hsum (image_mono
          (closedBall_subset_closedBall (show (1 / 4 : ℝ) ≤ 3 by norm_num))
          (hs.pinchMap_mem_closedBall hβ h4lr hzT))
      rw [← (newMap c).right_inv hzT, pinchMap_newMap c _ ((newMap c).map_target hzT)] at hsum
      rw [htgt, ht₁]
      refine Or.inl ⟨(x, (newMap c).symm z), ⟨hx, hsum⟩, ?_⟩
      refine SymmetricProductSpace.ext ?_
      rw [points_gluePoint, hpts, (newMap c).right_inv hzT]
    · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hw
      exact hs.pinchMap_eq_center hβ h4lr (hold x hx a ha) fun ha' =>
        ((notMem_disc_iff hs.target₀ hr4).1 (hx a ha) ha').le
  · exact fun y h2 hmap hsum => htgt ▸ Or.inr ((htgt₃ y).2 ⟨⟨h2, hmap, hsum.1⟩, hsum.2⟩)
  · intro χ J J' hJI hJo hJb y hy v
    rcases hcases y hy with ⟨x, hx, e, he, rfl⟩ | ⟨x, hx, e, he, heN, rfl, h₃⟩
    · exact outerMap_intertwines hs.target₀ hr4 hsm hout hval hJo hx he v
    · have hev : Θ =ᶠ[𝓝 (sumTuple x e)] Θ₂ := by
        filter_upwards [Θ₃.open_source.mem_nhds h₃] with z hz using hE₃ hz
      obtain ⟨b, x₃, hb, hxb, -⟩ := exists_others hsplit hx
      have hI : sumStructure χ J (sumTuple x e) v = Complex.I • v := by
        refine splitPath_apply_of_eq _ _ _ (contMDiffOn_sumOld X).1 (contMDiffOn_sumOld X).2
          (fun _ => ?_) v
        have hxe : (x, Sum.inr e) ∈ (splitChart (d := m + 1) (sumOld X) (isOpen_range_sumInr X)
            (disjoint_sumOld X)).source :=
          (mem_splitChart_source _ _ _).2 ⟨fun a _ => mem_sumOld_source a, e, rfl⟩
        rw [show sumTuple x e = splitChart (d := m + 1) (sumOld X) (isOpen_range_sumInr X)
          (disjoint_sumOld X) (x, Sum.inr e) from rfl, OpenPartialHomeomorph.left_inv _ hxe,
          show Scaling.modelMap (J x) = Scaling.mulI (Fin (m + 1) → ℂ) from
            ContinuousLinearMap.ext fun v => hJI x ⟨b, hxb ▸ Multiset.mem_cons_self _ _, hb.1⟩ v,
          Scaling.scaleToI_mulI]
      rw [hI, hev.mfderiv_eq, hev.self_of_nhds]
      exact hJ₂ N J' hJb x hx e he heN v

end FurtherProofs.NeckTriangles

end
