/-
The bracket of a free homotopy class with an immersed closed curve, and its values on paths.
-/
import Canon.Lemmas.Goldman.Loops.Potential
import Canon.Lemmas.Goldman.Loops.FreeClass
import Canon.Lemmas.Goldman.Loops.Prefix
import Canon.Lemmas.Covering.UniversalCoverPaths
import Canon.Lemmas.Covering.SemilocallySimplyConnected

/-!
# The bracket of a free homotopy class with a curve

For a loop class `a` the weight of a point `(x, c)` of the universal cover and a parameter `t`
over `x` is the free class of `c⁻¹ a c` followed by the loop of `β` at `t`.  The difference of its
potential between a point and its translate by `a` does not depend on the point, and depends on
`a` only through its free class: it is the bracket of the class with `β`.

* `Goldman.loopWeight`, `Goldman.pathCrossings`: the weight and the signed sum along a path.
* `Goldman.classBracket`: the bracket of a free class with an immersed curve.
* `Goldman.classBracket_eq_pathCrossings`: its value from any transversal representative.
* `Goldman.classBracket_eq_pathCrossings_add`: the value from a representative made of two paths.
-/

open Set Filter Topology
open scoped Manifold ContDiff Real
open Diagram (planeDet)

noncomputable section

namespace Goldman

/-- Reversing a product of classes of paths. -/
theorem quotient_symm_trans {S : Type*} [TopologicalSpace S] {x y z : S}
    (γ : Path.Homotopic.Quotient x y)
    (δ : Path.Homotopic.Quotient y z) : (γ.trans δ).symm = δ.symm.trans γ.symm := by
  induction γ using Path.Homotopic.Quotient.ind with | mk γ =>
  induction δ using Path.Homotopic.Quotient.ind with | mk δ =>
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm, Path.trans_symm]
  rfl

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [PathConnectedSpace S] {x₀ x₁ : S}

open scoped Classical in
/-- The weight of the loop class `a`: at a point `(x, c)` of the universal cover and a parameter
`t` with `β t = x`, the free class of `c⁻¹ a c` followed by the loop of `β` at `t`. -/
def loopWeight (β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯) (a : Path.Homotopic.Quotient x₀ x₀)
    (z : UniversalCover S x₀) (t : Circle) : FreeLoopClass S →₀ ℤ :=
  if h : β t = z.1 then
    Finsupp.single (freeClassOf (((z.2.symm.trans (a.trans z.2))).trans
      (Path.Homotopic.Quotient.mk ((loopFrom β t).cast h.symm h.symm)))) 1
  else 0

omit [IsManifold (𝓡 2) ∞ S] [PathConnectedSpace S] in
/-- Moving the point and the loop class along a path class does not change the weight. -/
theorem loopWeight_trans (β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯) (a : Path.Homotopic.Quotient x₁ x₁)
    (e : Path.Homotopic.Quotient x₀ x₁) (z : UniversalCover S x₁) (t : Circle) :
    loopWeight β ((e.trans a).trans e.symm) ⟨z.1, e.trans z.2⟩ t = loopWeight β a z t := by
  have h : (e.trans z.2).symm.trans (((e.trans a).trans e.symm).trans (e.trans z.2)) =
      z.2.symm.trans (a.trans z.2) := by
    rw [quotient_symm_trans]
    simp only [Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc e.symm e, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans, ← Path.Homotopic.Quotient.trans_assoc e.symm e,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  simp only [loopWeight, h]

omit [IsManifold (𝓡 2) ∞ S] [PathConnectedSpace S] in
/-- The weight at a parameter over the point. -/
theorem loopWeight_apply (β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯) (a : Path.Homotopic.Quotient x₀ x₀)
    (t : Circle)
    (c : Path.Homotopic.Quotient x₀ (β t)) :
    loopWeight β a (⟨β t, c⟩ : UniversalCover S x₀) t =
      Finsupp.single (freeClassOf ((c.symm.trans (a.trans c)).trans
        (Path.Homotopic.Quotient.mk (loopFrom β t)))) 1 :=
  dif_pos rfl

omit [IsManifold (𝓡 2) ∞ S] [PathConnectedSpace S] in
/-- The weight of a loop class is locally constant. -/
theorem isWeight_loopWeight (β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯) (a : Path.Homotopic.Quotient x₀ x₀) :
    IsWeight (UniversalCover.proj : UniversalCover S x₀ → S) β (loopWeight β a) := by
  constructor
  rintro ⟨p, c⟩ t (ht : p = β t)
  subst ht
  have : LocallyPathConnectedSpace S :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  obtain ⟨U, hU, hpU, -, hpc, hsc⟩ :=
    (ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 2))
      S).exists_isOpen_isPathConnected (univ_mem : univ ∈ 𝓝 (β t))
  have hz : ∀ᶠ z in 𝓝 (⟨β t, c⟩ : UniversalCover S x₀), z ∈ UniversalCover.basicSet U c :=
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
  refine (loopWeight_apply β a _ c').trans (Eq.trans ?_ (loopWeight_apply β a t c).symm)
  congr 1
  subst hc'
  rw [show Path.Homotopic.Quotient.mk η = Path.Homotopic.Quotient.mk (arc β t u) from
    Path.Homotopic.Quotient.eq.2 (hsc η (arc β t u) hη harc), loopFrom_eq_arc_conj β t u,
    quotient_symm_trans]
  set A := Path.Homotopic.Quotient.mk (arc β t u)
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [freeClassOf_trans_comm A.symm]
  simp only [Path.Homotopic.Quotient.trans_assoc]

/-- The signed sum of the weights at the crossings of the path `γ` with `β`, the path being lifted
from the class `c`. -/
def pathCrossings (o : Manifold.Orientation (𝓡 2) S) (β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯)
    (a : Path.Homotopic.Quotient x₀ x₀) {p p' : S} (γ : Path p p')
    (c : Path.Homotopic.Quotient x₀ p) : FreeLoopClass S →₀ ℤ :=
  ∑ᶠ τ ∈ {τ ∈ Ioo (0 : ℝ) 1 | γ.extend τ ∈ range β}, ∑ᶠ t ∈ β ⁻¹' {γ.extend τ},
    crossingSign o β t (pathVelocity (𝓡 2) γ.extend τ) • loopWeight β a (prefixLift γ c τ) t

variable [T2Space S]

/-- **The potential along a path.**  A potential of the weight of `a` changes along a path with
transversal crossings by the signed sum of the weights at the crossings. -/
theorem IsPotentialOn.sub_eq_pathCrossings {o : Manifold.Orientation (𝓡 2) S}
    {β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯} {a : Path.Homotopic.Quotient x₀ x₀}
    {P : UniversalCover S x₀ → (FreeLoopClass S →₀ ℤ)}
    (hP : IsPotentialOn o UniversalCover.proj β (loopWeight β a) univ P)
    (hβ : ∀ t, circleVelocity β t ≠ 0) {p p' : S} (γ : Path p p') (c : Path.Homotopic.Quotient x₀ p)
    (hp : p ∉ range β) (hp' : p' ∉ range β)
    (htr : ∀ τ ∈ Ioo (0 : ℝ) 1, γ.extend τ ∈ range β → IsTransverseAt id β γ.extend τ) :
    P ⟨p', c.trans (Path.Homotopic.Quotient.mk γ)⟩ - P ⟨p, c⟩ = pathCrossings o β a γ c := by
  have : LocallyPathConnectedSpace S :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have hq := (UniversalCover.isCoveringMap_proj (x₀ := x₀)
    (ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 2)) S)).continuous
  have e : UniversalCover.proj ∘ prefixLift γ c = γ.extend := rfl
  have h := hP.sub_eq_sum hβ hq (g := prefixLift γ c) zero_le_one
    (continuous_prefixLift γ c).continuousOn (fun _ _ => mem_univ _)
    (by rw [prefixLift_zero]; exact hp) (by rw [prefixLift_one]; exact hp')
    (fun τ hτ hR => ⟨by rw [e]; exact (htr τ hτ hR).1, fun t ht => by
      rw [e]; exact (htr τ hτ hR).2 t ht⟩)
  rw [prefixLift_zero, prefixLift_one] at h
  exact h

/-- The translation between universal covers by a class of paths. -/
def deckMap (e : Path.Homotopic.Quotient x₁ x₀) (z : UniversalCover S x₀) : UniversalCover S x₁ :=
  ⟨z.1, e.trans z.2⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [PathConnectedSpace S]
  [T2Space S] in
/-- Translations are continuous. -/
theorem continuous_deckMap (e : Path.Homotopic.Quotient x₁ x₀) :
    Continuous (deckMap e : UniversalCover S x₀ → UniversalCover S x₁) := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨U, y, c, hU, hy, rfl⟩
  refine TopologicalSpace.isOpen_generateFrom_of_mem ⟨U, y, e.symm.trans c, hU, hy, ?_⟩
  ext z
  refine exists_congr fun η => and_congr_right fun _ => ?_
  show e.trans z.2 = c.trans _ ↔ z.2 = (e.symm.trans c).trans _
  constructor <;> intro h
  · have h' := congrArg e.symm.trans h
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans] at h'
    exact h'.trans (Path.Homotopic.Quotient.trans_assoc _ _ _).symm
  · rw [h, ← Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
    rfl

open scoped Classical in
/-- The bracket of a free class with a closed curve: the change of a potential of the weight of a
representing loop class under the translation by it, and `0` when the curve is not immersed. -/
def classBracket (o : Manifold.Orientation (𝓡 2) S) (β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯)
    (x : FreeLoopClass S) : FreeLoopClass S →₀ ℤ :=
  if h : ∃ r : FreeLoopClass S →₀ ℤ, ∀ (p : S) (a : Path.Homotopic.Quotient p p) (P : _ → _),
      freeClassOf a = x → IsPotentialOn o UniversalCover.proj β (loopWeight β a) univ P →
        ∀ z : UniversalCover S p, z.1 ∉ range β → P (deckMap a z) - P z = r
  then h.choose else 0

/-- The change of a potential under the translation by its loop class is the bracket of the free
class. -/
theorem classBracket_eq_sub (o : Manifold.Orientation (𝓡 2) S)
    {β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯} (hβ : ∀ t, circleVelocity β t ≠ 0) {p₀ : S}
    {a : Path.Homotopic.Quotient p₀ p₀} {P : UniversalCover S p₀ → (FreeLoopClass S →₀ ℤ)}
    (hP : IsPotentialOn o UniversalCover.proj β (loopWeight β a) univ P)
    (z : UniversalCover S p₀) (hz : z.1 ∉ range β) :
    P (deckMap a z) - P z = classBracket o β (freeClassOf a) := by
  have : LocallyPathConnectedSpace S :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have hX := ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 2)) S
  have hsimp : SimplyConnectedSpace (UniversalCover S p₀) :=
    UniversalCover.simplyConnectedSpace hX
  have hq := (UniversalCover.isCoveringMap_proj (x₀ := p₀) hX).isLocalHomeomorph
  have hlpc : LocallyPathConnectedSpace (UniversalCover S p₀) := hq.locallyPathConnectedSpace
  have hid : ∀ z t, loopWeight β a (deckMap a z) t = loopWeight β a z t := by
    intro z t
    have h := loopWeight_trans β a a z t
    rwa [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl] at h
  obtain ⟨r, hr⟩ :=
    (hP.comp (continuous_deckMap a) (fun _ => rfl) hid).exists_forall_sub_eq hP hβ hq
  have hex : ∀ (p : S) (b : Path.Homotopic.Quotient p p) (Q : _ → _),
      freeClassOf b = freeClassOf a →
      IsPotentialOn o UniversalCover.proj β (loopWeight β b) univ Q →
      ∀ w : UniversalCover S p, w.1 ∉ range β → Q (deckMap b w) - Q w = r := by
    intro p b Q hb hQ w hw
    obtain ⟨e, rfl⟩ := exists_conj_of_freeClassOf_eq hb.symm
    obtain ⟨k, hk⟩ := (hQ.comp (continuous_deckMap e) (fun _ => rfl)
      (fun z t => loopWeight_trans β a e z t)).exists_forall_sub_eq hP hβ hq
    obtain ⟨y, c⟩ := w
    set c' := e.symm.trans c
    have hc : c = e.trans c' := by
      rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
        Path.Homotopic.Quotient.refl_trans]
    have h1 : Q (deckMap e ⟨y, c'⟩) - P ⟨y, c'⟩ = k := hk ⟨y, c'⟩ hw
    have h2 : Q (deckMap e (deckMap a ⟨y, c'⟩)) - P (deckMap a ⟨y, c'⟩) = k :=
      hk (deckMap a ⟨y, c'⟩) hw
    have h3 : P (deckMap a ⟨y, c'⟩) - P ⟨y, c'⟩ = r := hr ⟨y, c'⟩ hw
    have hh : (((e.trans a).trans e.symm).trans c) = e.trans (a.trans c') := by
      simp only [c', Path.Homotopic.Quotient.trans_assoc]
    have hw1 : deckMap e (deckMap a ⟨y, c'⟩) = deckMap ((e.trans a).trans e.symm) ⟨y, c⟩ :=
      congrArg (fun d => (⟨y, d⟩ : UniversalCover S p)) hh.symm
    have hw2 : deckMap e ⟨y, c'⟩ = (⟨y, c⟩ : UniversalCover S p) :=
      congrArg (fun d => (⟨y, d⟩ : UniversalCover S p)) hc.symm
    show Q (deckMap ((e.trans a).trans e.symm) ⟨y, c⟩) - Q ⟨y, c⟩ = r
    rw [← hw1, ← hw2, ← h3, eq_add_of_sub_eq h1, eq_add_of_sub_eq h2, add_sub_add_left_eq_sub]
  rw [classBracket]
  split_ifs with h
  · exact h.choose_spec p₀ a P rfl hP z hz
  · exact absurd ⟨r, hex⟩ h

/-- **The bracket from a transversal representative.**  A loop at a point off `β` with transversal
crossings computes the bracket of its free class by the sum over its crossings. -/
theorem classBracket_eq_pathCrossings (o : Manifold.Orientation (𝓡 2) S)
    {β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯}
    (hβ : ∀ t, circleVelocity β t ≠ 0) {p : S} (γ : Path p p) (hp : p ∉ range β)
    (htr : ∀ τ ∈ Ioo (0 : ℝ) 1, γ.extend τ ∈ range β → IsTransverseAt id β γ.extend τ) :
    classBracket o β (freeClassOf (Path.Homotopic.Quotient.mk γ)) =
      pathCrossings o β (Path.Homotopic.Quotient.mk γ) γ (Path.Homotopic.Quotient.refl p) := by
  have : LocallyPathConnectedSpace S :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have hX := ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 2)) S
  have hsimp : SimplyConnectedSpace (UniversalCover S p) := UniversalCover.simplyConnectedSpace hX
  have hq := (UniversalCover.isCoveringMap_proj (x₀ := p) hX).isLocalHomeomorph
  have hlpc : LocallyPathConnectedSpace (UniversalCover S p) := hq.locallyPathConnectedSpace
  obtain ⟨P, hP⟩ := exists_isPotentialOn_univ o hβ hq
    (isWeight_loopWeight β (Path.Homotopic.Quotient.mk γ))
  have h1 := hP.sub_eq_pathCrossings hβ γ (Path.Homotopic.Quotient.refl p) hp hp htr
  rw [← classBracket_eq_sub o hβ hP ⟨p, Path.Homotopic.Quotient.refl p⟩ hp, ← h1]
  simp only [deckMap, Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans]

/-- **The bracket from a representative made of two paths.**  If a loop is a path followed by a
second one with ends off `β` and transversal crossings, the bracket of its class is the sum of
the two sums over crossings. -/
theorem classBracket_eq_pathCrossings_add (o : Manifold.Orientation (𝓡 2) S)
    {β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯} (hβ : ∀ t, circleVelocity β t ≠ 0) {p p' : S} (γ : Path p p')
    (δ : Path p' p)
    (hp : p ∉ range β) (hp' : p' ∉ range β)
    (hγ : ∀ τ ∈ Ioo (0 : ℝ) 1, γ.extend τ ∈ range β → IsTransverseAt id β γ.extend τ)
    (hδ : ∀ τ ∈ Ioo (0 : ℝ) 1, δ.extend τ ∈ range β → IsTransverseAt id β δ.extend τ) :
    classBracket o β (freeClassOf
        ((Path.Homotopic.Quotient.mk γ).trans (Path.Homotopic.Quotient.mk δ))) =
      pathCrossings o β ((Path.Homotopic.Quotient.mk γ).trans (Path.Homotopic.Quotient.mk δ)) γ
          (Path.Homotopic.Quotient.refl p) +
        pathCrossings o β ((Path.Homotopic.Quotient.mk γ).trans (Path.Homotopic.Quotient.mk δ)) δ
          (Path.Homotopic.Quotient.mk γ) := by
  have : LocallyPathConnectedSpace S :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have hX := ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 2)) S
  have hsimp : SimplyConnectedSpace (UniversalCover S p) := UniversalCover.simplyConnectedSpace hX
  have hq := (UniversalCover.isCoveringMap_proj (x₀ := p) hX).isLocalHomeomorph
  have hlpc : LocallyPathConnectedSpace (UniversalCover S p) := hq.locallyPathConnectedSpace
  set g := Path.Homotopic.Quotient.mk γ
  set d := Path.Homotopic.Quotient.mk δ
  obtain ⟨P, hP⟩ := exists_isPotentialOn_univ o hβ hq (isWeight_loopWeight β (g.trans d))
  have h1 := hP.sub_eq_pathCrossings hβ γ (Path.Homotopic.Quotient.refl p) hp hp' hγ
  have h1' := hP.sub_eq_pathCrossings hβ δ g hp' hp hδ
  rw [← classBracket_eq_sub o hβ hP ⟨p, Path.Homotopic.Quotient.refl p⟩ hp, ← h1, ← h1']
  simp only [deckMap, Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans, g, d]
  exact (sub_add_sub_cancel' _ _ _).symm

end Goldman

end
