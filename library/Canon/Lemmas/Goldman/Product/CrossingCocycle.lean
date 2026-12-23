/-
The cocycle of the crossings with a closed curve, with values in a representation.
-/
import Canon.Lemmas.Goldman.Loops.ClassPairing
import Canon.Lemmas.Goldman.Loops.ClosedCurves
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.RepresentationTheory.Basic

/-!
# The crossing cocycle of a closed curve

Let `ρ` be a representation of the fundamental group, with the product that runs through the
first loop first, and `E` an equivariant function on the group.  At a crossing with a closed
curve `β` the loop of `β` there, moved to the base point along the prefix of the crossing path,
has a value of `E`; this weight has a potential on the universal cover, and the change of the
potential under the deck translations is a cocycle.

* `Goldman.classElem`, `Goldman.loopClassOf`: loop classes and group elements.
* `Goldman.crossingWeight`: the weight.
* `Goldman.exists_equivariantPotential`: the potential and its cocycle.
* `Goldman.apply_classBracket_eq`: the cocycle and the bracket of classes.
-/

open Set Filter Topology MulOpposite
open scoped Manifold ContDiff

noncomputable section

namespace Goldman

section Elements

variable {S : Type*} [TopologicalSpace S] {x : S}

/-- The element of the fundamental group, with the product that runs through the first loop
first, of a class of loops. -/
def classElem (a : Path.Homotopic.Quotient x x) : (FundamentalGroup S x)ᵐᵒᵖ :=
  op (FundamentalGroup.fromPath a)

/-- The class of loops of an element of the fundamental group. -/
def loopClassOf (γ : (FundamentalGroup S x)ᵐᵒᵖ) : Path.Homotopic.Quotient x x :=
  FundamentalGroup.toPath γ.unop

/-- The class of the element of a class of loops. -/
@[simp]
theorem loopClassOf_classElem (a : Path.Homotopic.Quotient x x) :
    loopClassOf (classElem a) = a :=
  rfl

/-- The element of the class of an element. -/
@[simp]
theorem classElem_loopClassOf (γ : (FundamentalGroup S x)ᵐᵒᵖ) : classElem (loopClassOf γ) = γ :=
  rfl

/-- Elements multiply as their loops compose. -/
theorem classElem_trans (a b : Path.Homotopic.Quotient x x) :
    classElem (a.trans b) = classElem a * classElem b :=
  rfl

/-- Elements multiply as their loops compose. -/
theorem loopClassOf_mul (γ δ : (FundamentalGroup S x)ᵐᵒᵖ) :
    loopClassOf (γ * δ) = (loopClassOf γ).trans (loopClassOf δ) :=
  rfl

/-- The inverse element is the reversed loop. -/
theorem loopClassOf_inv (γ : (FundamentalGroup S x)ᵐᵒᵖ) :
    loopClassOf γ⁻¹ = (loopClassOf γ).symm :=
  rfl

end Elements

section Potentials

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {E : Type*} [TopologicalSpace E]
  {V W : Type*} [AddCommGroup V] [AddCommGroup W] {o : Manifold.Orientation (𝓡 2) S}
  {q : E → S} {β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯} {F : E → Circle → V} {U : Set E} {P P' : E → V}

/-- The image of a potential under a homomorphism is a potential of the image of the weight. -/
theorem IsPotentialOn.map (h : IsPotentialOn o q β F U P) (hβ : ∀ t, circleVelocity β t ≠ 0)
    (f : V →+ W) {G : E → Circle → W} (hG : ∀ z t, β t = q z → f (F z t) = G z t) :
    IsPotentialOn o q β G U (f ∘ P) where
  eventually_eq z hz hR := (h.eventually_eq z hz hR).mono fun _ e => congrArg f e
  jump g τ hg hgc hgR htr := by
    have hj : f (crossingJump o q β F g τ) = crossingJump o q β G g τ := by
      unfold crossingJump
      rw [finsum_mem_eq_finite_toFinset_sum _ (finite_preimage o β hβ _),
        finsum_mem_eq_finite_toFinset_sum _ (finite_preimage o β hβ _), map_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [map_zsmul, hG _ _ ((finite_preimage o β hβ _).mem_toFinset.1 ht)]
    filter_upwards [h.jump g τ hg hgc hgR htr] with a ha
    filter_upwards [ha] with b hb
    rw [Function.comp_apply, Function.comp_apply, ← map_sub, hb, hj]

/-- A function that agrees with a potential off `β` is a potential. -/
theorem IsPotentialOn.congr_off (h : IsPotentialOn o q β F U P) (hβ : ∀ t, circleVelocity β t ≠ 0)
    (hq : Continuous q) (hP : ∀ z, q z ∉ range β → P' z = P z) : IsPotentialOn o q β F U P' where
  eventually_eq z hz hR := by
    filter_upwards [h.eventually_eq z hz hR, hq.continuousAt.eventually
      ((isCompact_range β.contMDiff.continuous).isClosed.isOpen_compl.mem_nhds hR)] with y hy hyR
    rw [hP y hyR, hP z hR, hy]
  jump g τ hg hgc hgR htr := by
    have hoff := eventually_notMem_range o hβ htr.1 htr.2
    filter_upwards [h.jump g τ hg hgc hgR htr,
      hoff.filter_mono (nhdsWithin_mono _ fun a ha => ne_of_lt ha)] with a ha haR
    filter_upwards [ha, hoff.filter_mono (nhdsWithin_mono _ fun b hb => ne_of_gt hb)] with b hb hbR
    rw [hP _ hbR, hP _ haR, hb]

end Potentials

section Cocycle

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {x : S}
  {k : Type*} [CommRing k] {V : Type*} [AddCommGroup V] [Module k V]

open scoped Classical in
/-- The weight of an equivariant function `E`: at a point `(y, c)` of the universal cover and a
parameter `t` with `β t = y`, the value of `E` at the loop `c β c⁻¹` from `t`. -/
def crossingWeight (β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯) (E : (FundamentalGroup S x)ᵐᵒᵖ → V)
    (z : UniversalCover S x) (t : Circle) : V :=
  if h : β t = z.1 then
    E (classElem ((z.2.trans
      (Path.Homotopic.Quotient.mk ((loopFrom β t).cast h.symm h.symm))).trans z.2.symm))
  else 0

/-- The weight at a parameter over the point. -/
theorem crossingWeight_apply (β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯)
    (E : (FundamentalGroup S x)ᵐᵒᵖ → V) (t : Circle) (c : Path.Homotopic.Quotient x (β t)) :
    crossingWeight β E (⟨β t, c⟩ : UniversalCover S x) t =
      E (classElem ((c.trans (Path.Homotopic.Quotient.mk (loopFrom β t))).trans c.symm)) :=
  dif_pos rfl

/-- The weight is locally constant on the pairs over one point. -/
theorem isWeight_crossingWeight (β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯)
    (E : (FundamentalGroup S x)ᵐᵒᵖ → V) :
    IsWeight (UniversalCover.proj : UniversalCover S x → S) β (crossingWeight β E) := by
  constructor
  rintro ⟨p, c⟩ t (ht : p = β t)
  subst ht
  have : LocallyPathConnectedSpace S :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  obtain ⟨U, hU, hpU, -, hpc, hsc⟩ :=
    (ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 2))
      S).exists_isOpen_isPathConnected (univ_mem : univ ∈ 𝓝 (β t))
  have hz : ∀ᶠ z in 𝓝 (⟨β t, c⟩ : UniversalCover S x), z ∈ UniversalCover.basicSet U c :=
    (show IsOpen (UniversalCover.basicSet U c) from TopologicalSpace.isOpen_generateFrom_of_mem
      ⟨U, β t, c, UniversalCover.isBasicOpen_of_isRelSimplyConnected hU hpc hsc, hpU, rfl⟩).mem_nhds
        ⟨Path.refl _, fun _ => hpU, (Path.Homotopic.Quotient.trans_refl _).symm⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    (hU.preimage (lineMap β t).continuous) 0 (by simpa [lineMap] using hpU)
  have ht' : ∀ᶠ t' in 𝓝 t, ∃ u, |u| < ε ∧ t * Circle.exp u = t' := by
    rw [← map_mul_circleExp_nhds t, eventually_map]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with u hu
    exact ⟨u, by simpa [Metric.mem_ball, dist_eq_norm] using hu, rfl⟩
  refine (hz.prod_nhds ht').mono ?_
  rintro ⟨⟨p', c'⟩, t'⟩ ⟨hzU, u, hu, rfl⟩ (hp' : p' = β (t * Circle.exp u))
  subst hp'
  obtain ⟨η, hη, hc'⟩ : ∃ η : Path (β t) (β (t * Circle.exp u)),
      (∀ s, η s ∈ U) ∧ c' = c.trans (Path.Homotopic.Quotient.mk η) := hzU
  have harc : ∀ s, arc β t u s ∈ U := fun s => hball (by
    rw [Metric.mem_ball, dist_eq_norm, sub_zero, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg s.2.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg u) s.2.2) hu)
  refine (crossingWeight_apply β E _ c').trans (Eq.trans ?_ (crossingWeight_apply β E t c).symm)
  refine congrArg (fun a => E (classElem a)) ?_
  subst hc'
  rw [show Path.Homotopic.Quotient.mk η = Path.Homotopic.Quotient.mk (arc β t u) from
    Path.Homotopic.Quotient.eq.2 (hsc η (arc β t u) hη harc), loopFrom_eq_arc_conj β t u,
    quotient_symm_trans]
  simp only [Path.Homotopic.Quotient.trans_assoc]

variable (ρ : Representation k (FundamentalGroup S x)ᵐᵒᵖ V)

/-- A deck translation carries the weight by the representation. -/
theorem crossingWeight_deckMap (β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯)
    {E : (FundamentalGroup S x)ᵐᵒᵖ → V} (hE : ∀ δ γ, E (δ * γ * δ⁻¹) = ρ δ (E γ))
    (δ : (FundamentalGroup S x)ᵐᵒᵖ) (z : UniversalCover S x) (t : Circle) :
    crossingWeight β E (deckMap (loopClassOf δ) z) t = ρ δ (crossingWeight β E z t) := by
  obtain ⟨y, c⟩ := z
  unfold crossingWeight deckMap
  dsimp only
  by_cases h : β t = y
  · rw [dif_pos h, dif_pos h, ← hE]
    refine congrArg E ?_
    rw [← classElem_loopClassOf (δ * _ * δ⁻¹), loopClassOf_mul, loopClassOf_mul, loopClassOf_inv,
      loopClassOf_classElem]
    refine congrArg classElem ?_
    rw [quotient_symm_trans]
    simp only [Path.Homotopic.Quotient.trans_assoc]
  · rw [dif_neg h, dif_neg h, map_zero]

variable [IsManifold (𝓡 2) ∞ S] [T2Space S] [PathConnectedSpace S]

/-- **The crossing cocycle.**  The weight of an equivariant function has a potential which the
deck translations change by the representation and a cocycle, at all points. -/
theorem exists_equivariantPotential (o : Manifold.Orientation (𝓡 2) S)
    {β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯} (hβ : ∀ t, circleVelocity β t ≠ 0)
    {E : (FundamentalGroup S x)ᵐᵒᵖ → V} (hE : ∀ δ γ, E (δ * γ * δ⁻¹) = ρ δ (E γ)) :
    ∃ (P : UniversalCover S x → V) (w : (FundamentalGroup S x)ᵐᵒᵖ → V),
      IsPotentialOn o UniversalCover.proj β (crossingWeight β E) univ P ∧
      (∀ a b, w (a * b) = w a + ρ a (w b)) ∧
      ∀ δ z, P (deckMap (loopClassOf δ) z) = w δ + ρ δ (P z) := by
  have : LocallyPathConnectedSpace S :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have hX := ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 2)) S
  have hsimp : SimplyConnectedSpace (UniversalCover S x) :=
    UniversalCover.simplyConnectedSpace hX
  have hq := (UniversalCover.isCoveringMap_proj (x₀ := x) hX).isLocalHomeomorph
  have hlpc : LocallyPathConnectedSpace (UniversalCover S x) := hq.locallyPathConnectedSpace
  obtain ⟨P₀, hP₀⟩ := exists_isPotentialOn_univ o hβ hq (isWeight_crossingWeight β E)
  have hw : ∀ δ, ∃ c : V, ∀ z : UniversalCover S x, z.1 ∉ range β →
      P₀ (deckMap (loopClassOf δ) z) = c + ρ δ (P₀ z) := fun δ => by
    obtain ⟨c, hc⟩ := (hP₀.comp (continuous_deckMap (loopClassOf δ)) (fun _ => rfl)
      fun _ _ => rfl).exists_forall_sub_eq
      (hP₀.map hβ (ρ δ).toAddMonoidHom
        (G := fun z t => crossingWeight β E (deckMap (loopClassOf δ) z) t)
        fun z t _ => (crossingWeight_deckMap ρ β hE δ z t).symm) hβ hq
    exact ⟨c, fun z hz => eq_add_of_sub_eq (hc z hz)⟩
  choose w hw using hw
  obtain ⟨z₀, -, hz₀⟩ := exists_mem_notMem_range hq β isOpen_univ
    ⟨(⟨x, Path.Homotopic.Quotient.refl x⟩ : UniversalCover S x), mem_univ _⟩
  have hdeck : ∀ (a b : (FundamentalGroup S x)ᵐᵒᵖ) (z : UniversalCover S x),
      deckMap (loopClassOf (a * b)) z = deckMap (loopClassOf a) (deckMap (loopClassOf b) z) :=
    fun a b ⟨y, c⟩ => congrArg (Sigma.mk y) (Path.Homotopic.Quotient.trans_assoc _ _ _)
  have hcoc : ∀ a b, w (a * b) = w a + ρ a (w b) := fun a b => by
    have h1 := hw (a * b) z₀ hz₀
    rw [hdeck, hw a (deckMap (loopClassOf b) z₀) hz₀, hw b z₀ hz₀, map_add, map_mul,
      Module.End.mul_apply, ← add_assoc] at h1
    exact (add_right_cancel h1).symm
  -- the same potential, equivariant also over the points of `β`
  let r : ∀ y : S, Path.Homotopic.Quotient x y := fun y =>
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x y)
  let g : UniversalCover S x → (FundamentalGroup S x)ᵐᵒᵖ := fun z =>
    classElem (z.2.trans (r z.1).symm)
  have hgz : ∀ z : UniversalCover S x, deckMap (loopClassOf (g z)) ⟨z.1, r z.1⟩ = z :=
    fun ⟨y, c⟩ => by
      refine congrArg (Sigma.mk y) ?_
      show (c.trans (r y).symm).trans (r y) = c
      rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl]
  refine ⟨fun z => w (g z) + ρ (g z) (P₀ ⟨z.1, r z.1⟩), w,
    hP₀.congr_off hβ hq.continuous fun z hz => ?_, hcoc, fun δ z => ?_⟩
  · show w (g z) + ρ (g z) (P₀ ⟨z.1, r z.1⟩) = P₀ z
    exact ((congrArg P₀ (hgz z).symm).trans (hw (g z) ⟨z.1, r z.1⟩ hz)).symm
  · obtain ⟨y, c⟩ := z
    have hg : g (deckMap (loopClassOf δ) ⟨y, c⟩) = δ * g ⟨y, c⟩ :=
      (congrArg classElem (Path.Homotopic.Quotient.trans_assoc (loopClassOf δ) c (r y).symm)).trans
        (classElem_trans _ _)
    show w (g _) + ρ (g _) (P₀ ⟨y, r y⟩) = w δ + ρ δ (w (g ⟨y, c⟩) + ρ (g ⟨y, c⟩) (P₀ ⟨y, r y⟩))
    rw [hg, hcoc, map_add, map_mul, Module.End.mul_apply, add_assoc]

variable {B : LinearMap.BilinForm k V}

/-- **The crossing cocycle and the bracket.**  If `e` is fixed by `γ`, a functional on the free
abelian group on the classes that gives to the class of `γ δ`, for `δ` in the class of `β`, the
value `B (E δ, e)` carries the bracket of the class of `γ` with `β` to the value `B (w γ, e)` of the
crossing cocycle. -/
theorem apply_classBracket_eq {o : Manifold.Orientation (𝓡 2) S}
    {β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯} (hβ : ∀ t, circleVelocity β t ≠ 0)
    {E : (FundamentalGroup S x)ᵐᵒᵖ → V} {P : UniversalCover S x → V}
    {w : (FundamentalGroup S x)ᵐᵒᵖ → V}
    (hP : IsPotentialOn o UniversalCover.proj β (crossingWeight β E) univ P)
    (hPw : ∀ δ z, P (deckMap (loopClassOf δ) z) = w δ + ρ δ (P z))
    (hB : ∀ δ u v, B (ρ δ u) (ρ δ v) = B u v) {γ : (FundamentalGroup S x)ᵐᵒᵖ} {e : V}
    (he : ρ γ e = e) (Φ : (FreeLoopClass S →₀ ℤ) →+ k)
    (hΦ : ∀ δ, freeClassOf (loopClassOf δ) = curveClass β →
      Φ (Finsupp.single (freeClassOf (loopClassOf (γ * δ))) 1) = B (E δ) e) :
    Φ (classBracket o β (freeClassOf (loopClassOf γ))) = B (w γ) e := by
  have : LocallyPathConnectedSpace S :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have hX := ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 2)) S
  have hsimp : SimplyConnectedSpace (UniversalCover S x) :=
    UniversalCover.simplyConnectedSpace hX
  have hq := (UniversalCover.isCoveringMap_proj (x₀ := x) hX).isLocalHomeomorph
  have hlpc : LocallyPathConnectedSpace (UniversalCover S x) := hq.locallyPathConnectedSpace
  set a := loopClassOf γ with ha
  obtain ⟨Q, hQ⟩ := exists_isPotentialOn_univ o hβ hq (isWeight_loopWeight β a)
  have hweight : ∀ (z : UniversalCover S x) (t : Circle), β t = z.1 →
      (B.flip e) (crossingWeight β E z t) = Φ (loopWeight β a z t) := fun z t h => by
    have hfree : freeClassOf ((z.2.symm.trans (a.trans z.2)).trans
        (Path.Homotopic.Quotient.mk ((loopFrom β t).cast h.symm h.symm))) =
        freeClassOf (loopClassOf (γ * classElem ((z.2.trans
          (Path.Homotopic.Quotient.mk ((loopFrom β t).cast h.symm h.symm))).trans z.2.symm))) := by
      rw [loopClassOf_mul, loopClassOf_classElem, ← ha]
      simp only [Path.Homotopic.Quotient.trans_assoc]
      rw [freeClassOf_trans_comm z.2.symm]
      simp only [Path.Homotopic.Quotient.trans_assoc]
    rw [crossingWeight, loopWeight, dif_pos h, dif_pos h, hfree, hΦ]
    · rfl
    · clear hfree
      obtain ⟨y, c⟩ := z
      obtain rfl : β t = y := h
      exact (freeClassOf_conj c _).trans (freeClassOf_loopFrom β t)
  obtain ⟨c, hc⟩ := (hP.map hβ (B.flip e).toAddMonoidHom
    (G := fun z t => Φ (loopWeight β a z t)) hweight).exists_forall_sub_eq
    (hQ.map hβ Φ fun _ _ _ => rfl) hβ hq
  obtain ⟨z, -, hz⟩ := exists_mem_notMem_range hq β isOpen_univ
    ⟨(⟨x, Path.Homotopic.Quotient.refl x⟩ : UniversalCover S x), mem_univ _⟩
  have h1 : B (P z) e - Φ (Q z) = c := hc z hz
  have h2 : B (P (deckMap a z)) e - Φ (Q (deckMap a z)) = c := hc (deckMap a z) hz
  rw [← classBracket_eq_sub o hβ hQ z hz, map_sub]
  have h3 : B (ρ γ (P z)) e = B (P z) e := by
    conv_lhs => rw [← he]
    exact hB γ (P z) e
  rw [ha, hPw γ z, map_add, LinearMap.add_apply, h3] at h2
  linear_combination h1 - h2

end Cocycle

end Goldman

end
