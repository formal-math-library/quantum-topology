/-
Finger moves of the two circles of the Clifford torus, as data for changes of one family.
-/
import Canon.FloerAnalysis.Moves
import Canon.FloerAnalysis.Naturality.DiagramImage
import Canon.Lemmas.FloerAnalysis.BasepointMove
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.Diagram.AnalyticTriple
import Canon.Lemmas.FloerAnalysis.Diagram.CliffordFinger
import Canon.Lemmas.FloerAnalysis.Grid.DiagramDiffeomorph
import Canon.Lemmas.FloerAnalysis.HS.MultiDataExists
import Canon.Lemmas.FloerAnalysis.Naturality.TorusNeck
import Canon.Lemmas.Topology.CircleWinding
import Mathlib.Tactic

/-!
# Finger moves on the Clifford torus as changes of one family

The standard diagram of the three-sphere, pointed off the fingers of its two circles, the
diagrams that the twists of the sphere make of it, and what a triangle step of either finger
needs: the identifications of the circles, the isotopies to the fingers, the connected
complements and the signs of the sums of periodic domains.  Nothing here mentions steps.

## Main definitions and results

* `FloerTheory.CliffordMoves.upperBase`, `upperImage`, `lowerBase`, `lowerImage`: the diagrams.
* `FloerTheory.CliffordMoves.isotopy_finger`, `isotopy_finger'`: the moves.
* `FloerTheory.CliffordMoves.exists_pos_neg_of_sum`: both signs of sums of domains.
-/

open scoped Manifold ContDiff Real Topology
open Set Topology HeegaardFloer FloerAnalysis
open CliffordFinger TorusSphereMaps StabilisationExample

noncomputable section

namespace FloerTheory.CliffordMoves

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The solid torus of the lower body. -/
abbrev lowerTorus : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
    (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}

/-- The solid torus of the upper body. -/
abbrev upperTorus : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
    (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}

/-- A diffeomorphism that keeps the squares of the norms of both pairs of coordinates keeps the
two solid tori. -/
theorem image_torus
    (Φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (h : ∀ x, (Φ x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (Φ x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 =
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ∧
      (Φ x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (Φ x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 =
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2) :
    Φ '' lowerTorus = lowerTorus ∧ Φ '' upperTorus = upperTorus := by
  have key : ∀ T, (∀ x, Φ x ∈ T ↔ x ∈ T) → Φ '' T = T := fun T hT =>
    Subset.antisymm (image_subset_iff.2 fun x hx => (hT x).2 hx) fun x hx =>
      ⟨Φ.symm x, (hT _).1 (by rwa [Φ.apply_symm_apply]), Φ.apply_symm_apply x⟩
  refine ⟨key _ fun x => ?_, key _ fun x => ?_⟩ <;> simp only [mem_ofPred_eq, h x]

/-- The twist of the sphere is the twist of the torus on it. -/
theorem sphereTwist_comp : ⇑sphereTwist ∘ torusEmbed = torusEmbed ∘ torusTwist := by
  funext q
  obtain ⟨u, v, rfl⟩ : ∃ u v, q = AngleTorus.mk u v := ⟨q.1, q.2, rfl⟩
  refine Subtype.ext ?_
  show _ = (torusEmbed (AngleTorus.mk (u * Circle.exp (v : ℂ).re) v) : EuclideanSpace ℝ (Fin 4))
  rw [Function.comp_apply, sphereTwist_apply, coe_torusEmbed, coe_torusEmbed,
    show twistAngle (!₂[(u : ℂ).re / √2, (u : ℂ).im / √2, (v : ℂ).re / √2, (v : ℂ).im / √2] 2) =
      (v : ℂ).re from twistAngle_re v]
  ext i
  fin_cases i <;> simp [turn, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im] <;> ring

/-- The exchanged twist of the sphere is the exchanged twist of the torus on it. -/
theorem sphereTwist'_comp : ⇑sphereTwist' ∘ torusEmbed = torusEmbed ∘ torusTwist' := by
  funext q
  obtain ⟨u, v, rfl⟩ : ∃ u v, q = AngleTorus.mk u v := ⟨q.1, q.2, rfl⟩
  refine Subtype.ext ?_
  show _ = (torusEmbed (AngleTorus.mk u (v * Circle.exp (u : ℂ).re)) : EuclideanSpace ℝ (Fin 4))
  rw [Function.comp_apply, coe_sphereTwist', sphereTwist_apply, coe_torusEmbed]
  ext i
  fin_cases i <;> simp [turn, coe_torusEmbed u v, Manifold.swapPairs_apply, twistAngle_re,
    Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;> ring

variable {ι : AngleTorus → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- A diagram carried to itself by a twist of the torus that extends to the sphere. -/
theorem isDiagram_twist {γ δ : Fin (1 + 1 - 1) → Circle → AngleTorus} {y : AngleTorus}
    (Φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hΦ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ)
    (hT : Φ '' lowerTorus = lowerTorus ∧ Φ '' upperTorus = upperTorus)
    (τ : AngleTorus → AngleTorus) (hτ : ⇑Φ ∘ ι = ι ∘ τ) (hy : τ y = y)
    (h : IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) 1 1 lowerTorus upperTorus
      (fun i => ι ∘ γ i) (fun i => ι ∘ δ i) (fun _ => ι y) ι) :
    IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) 1 1 lowerTorus upperTorus
      (fun i => ι ∘ (τ ∘ γ i)) (fun i => ι ∘ (τ ∘ δ i)) (fun _ => ι y) ι := by
  have hm := h.map_diffeomorph Φ hΦ
  have e : ∀ c : Circle → AngleTorus, ⇑Φ ∘ (ι ∘ c) = ι ∘ (τ ∘ c) := fun c =>
    congrArg (fun k => k ∘ c) hτ
  have ew : (⇑Φ ∘ fun _ : Fin 1 => ι y) = fun _ => ι y :=
    funext fun _ => (congrFun hτ y).trans (congrArg ι hy)
  simp only [e, ew, hT.1, hT.2] at hm
  exact ⟨hm.isPointed, h.complexStructure, hm.lower_isSmoothEmbedding,
    hm.upper_isSmoothEmbedding, hm.exists_crossing⟩

variable {γ δ : Fin (1 + 1 - 1) → Circle → AngleTorus} {y : AngleTorus}

/-- Data exist for a diagram on the torus in the sphere. -/
theorem exists_data
    (h : IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) 1 1 lowerTorus upperTorus
      (fun i => ι ∘ γ i) (fun i => ι ∘ δ i) (fun _ => ι y) ι) :
    ∃ (B : Set AngleTorus) (V : Set (SymmetricProductSpace AngleTorus (1 + 1 - 1)))
      (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
        fun p : AngleTorus => TangentSpace 𝓘(ℝ, ℂ) p),
      {y} ⊆ B ∧ MeetsEveryRegion (range ∘ γ) (range ∘ δ) B ∧
        Disjoint (closure V) (torus (range ∘ γ) ∪ torus (range ∘ δ)) ∧
        ∃ J, IsNearlySymmetric (range ∘ γ) (range ∘ δ) B V g J := by
  obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses h (a := γ) (b := δ)
    fun _ _ => ⟨rfl, rfl⟩
  refine Diag.exists_analyticData ha hb hab (finite_singleton y) (disjoint_singleton_left.2 ?_)
  simp only [mem_iUnion, mem_union, not_exists, not_or]
  exact fun i => DiagramClasses.basepoint_notMem h (w' := fun _ : Fin 1 => y)
    (fun _ _ => ⟨rfl, rfl⟩) (fun _ => rfl) 0 i

/-- A diagram on the torus in the sphere, with data. -/
def diagramOn
    (h : IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) 1 1 lowerTorus upperTorus
      (fun i => ι ∘ γ i) (fun i => ι ∘ δ i) (fun _ => ι y) ι) :
    AnalyticDiagram (Manifold.sphereOrientation 3) where
  genus := 1
  lowerBody := lowerTorus
  upperBody := upperTorus
  Surface := AngleTorus
  nonemptySurface := ⟨y⟩
  inclusion := ι
  lower := γ
  upper := δ
  basepoint := y
  isDiagram := h
  sphere_eq_const u v hu hv huv _ :=
    haveI : Nonempty AngleTorus := ⟨y⟩
    sphere_eq_const hu hv huv
  marked := (exists_data h).choose
  nearDiagonal := (exists_data h).choose_spec.choose
  metric := (exists_data h).choose_spec.choose_spec.choose
  exists_isNearlySymmetric := (exists_data h).choose_spec.choose_spec.choose_spec.2.2.2
  meetsEveryRegion := (exists_data h).choose_spec.choose_spec.choose_spec.2.1
  basepoint_mem_marked := (exists_data h).choose_spec.choose_spec.choose_spec.1 rfl
  disjoint_closure := (exists_data h).choose_spec.choose_spec.choose_spec.2.2.1

/-- Periodic domains of two families with connected complement around the basepoint vanish. -/
theorem periodicDomain_eq_zero {M : Type*} [TopologicalSpace M] {ι : AngleTorus → M} {S : Set M}
    (hι : IsEmbedding ι) (hS : range ι = S)
    (hy : y ∈ univ \ (Manifold3.circleSet γ ∪ Manifold3.circleSet δ))
    (hc : IsPreconnected (univ \ (Manifold3.circleSet γ ∪ Manifold3.circleSet δ)))
    {P : M → ℤ}
    (hP : Manifold3.IsPeriodicDomain S (Manifold3.circleSet fun i => ι ∘ γ i)
      (Manifold3.circleSet fun i => ι ∘ δ i) {ι y} P) :
    ∀ p ∈ S \ (Manifold3.circleSet (fun i => ι ∘ γ i) ∪ Manifold3.circleSet fun i => ι ∘ δ i),
      P p = 0 := by
  rw [← hS, ← image_univ, Manifold3.circleSet_comp, Manifold3.circleSet_comp] at hP ⊢
  rw [← image_singleton (f := ι)] at hP
  obtain ⟨h1, h2, -⟩ := hP.comp hι
  rintro p ⟨⟨q, -, rfl⟩, hq⟩
  have hq' : q ∈ univ \ (Manifold3.circleSet γ ∪ Manifold3.circleSet δ) :=
    ⟨trivial, fun h => hq (h.imp (mem_image_of_mem ι) (mem_image_of_mem ι))⟩
  exact (h1 y hy q (hc.subset_connectedComponentIn hy subset_rfl hq')).trans (h2 y rfl)

/-- A sum that is a periodic domain of an admissible pair has both signs off a third family with
dense complement when it is not zero there. -/
theorem exists_signs {ε : Fin (1 + 1 - 1) → Circle → AngleTorus} {A : Set AngleTorus}
    {M : Type*} [TopologicalSpace M] {ι : AngleTorus → M} {S : Set M}
    (hι : IsEmbedding ι) (hS : range ι = S) (hγ : ∀ i, Continuous (γ i))
    (hδ : ∀ i, Continuous (δ i)) (hadm : Manifold3.IsAdmissibleDiagram univ γ δ {y})
    (hε : Dense (Manifold3.circleSet ε)ᶜ)
    (hA : A = Manifold3.circleSet γ ∪ Manifold3.circleSet δ ∪ Manifold3.circleSet ε)
    {P Q : M → ℤ}
    (hP : Manifold3.IsPeriodicDomain S (Manifold3.circleSet fun i => ι ∘ γ i)
      (Manifold3.circleSet fun i => ι ∘ δ i) {ι y} P)
    (hQ : ∀ p ∈ S \ ι '' A, Q p = P p) (hne : ∃ p ∈ S \ ι '' A, Q p ≠ 0) :
    (∃ p ∈ S \ ι '' A, 0 < Q p) ∧ ∃ p ∈ S \ ι '' A, Q p < 0 := by
  rw [← hS, ← image_univ, Manifold3.circleSet_comp, Manifold3.circleSet_comp,
    ← image_singleton (f := ι)] at hP
  have hφ := hP.comp hι
  obtain ⟨p, hp, hp'⟩ := hne
  rw [hQ p hp] at hp'
  obtain ⟨q, rfl⟩ := hS.symm ▸ hp.1
  subst hA
  obtain ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩⟩ :=
    Manifold3.isAdmissibleDiagram_iff_exists_pos_and_neg.1 hadm _ hφ
      ⟨q, ⟨trivial, fun h => hp.2 (mem_image_of_mem ι (Or.inl h))⟩, hp'⟩
  have hcl : ∀ {c : Fin (1 + 1 - 1) → Circle → AngleTorus}, (∀ i, Continuous (c i)) →
      IsClosed (Manifold3.circleSet c) := fun hc =>
    isClosed_iUnion_of_finite fun i => (isCompact_range (hc i)).isClosed
  have hO : IsOpen (univ \ (Manifold3.circleSet γ ∪ Manifold3.circleSet δ) : Set AngleTorus) :=
    isOpen_univ.sdiff ((hcl hγ).union (hcl hδ))
  have : LocallyConnectedSpace AngleTorus := ChartedSpace.locallyConnectedSpace ℂ _
  have key : ∀ x ∈ univ \ (Manifold3.circleSet γ ∪ Manifold3.circleSet δ),
      ∃ p ∈ S \ ι '' (Manifold3.circleSet γ ∪ Manifold3.circleSet δ ∪ Manifold3.circleSet ε),
        Q p = P (ι x) := fun x hx => by
    obtain ⟨x', hx', hxε⟩ :=
      hε.inter_open_nonempty _ hO.connectedComponentIn ⟨x, mem_connectedComponentIn hx⟩
    have hmem : ι x' ∈ S \ ι '' (Manifold3.circleSet γ ∪ Manifold3.circleSet δ ∪
        Manifold3.circleSet ε) := ⟨hS ▸ mem_range_self x', fun h =>
      (hι.injective.mem_set_image.1 h).elim (connectedComponentIn_subset _ _ hx').2 hxε⟩
    exact ⟨ι x', hmem, (hQ _ hmem).trans (hφ.1 x hx x' hx')⟩
  obtain ⟨a', ha₁, ha₂⟩ := key a ha
  obtain ⟨b', hb₁, hb₂⟩ := key b hb
  exact ⟨⟨a', ha₁, ha₂ ▸ ha'⟩, ⟨b', hb₁, hb₂ ▸ hb'⟩⟩

/-- In a triple with an admissible pair of its last two families, whose other pairs have connected
complements, a sum of periodic domains that is not zero has both signs; likewise for the first two
families. -/
theorem exists_pos_neg_of_sum {a b c : Fin (1 + 1 - 1) → Circle → AngleTorus}
    {M : Type*} [TopologicalSpace M] {ι : AngleTorus → M} {S : Set M}
    (hι : IsEmbedding ι) (hS : range ι = S) (ha : ∀ i, Continuous (a i))
    (hb : ∀ i, Continuous (b i)) (hc : ∀ i, Continuous (c i))
    (hya : y ∉ Manifold3.circleSet a) (hyb : y ∉ Manifold3.circleSet b)
    (hyc : y ∉ Manifold3.circleSet c)
    (hac : IsPreconnected (univ \ (Manifold3.circleSet a ∪ Manifold3.circleSet c)))
    (h : IsPreconnected (univ \ (Manifold3.circleSet a ∪ Manifold3.circleSet b)) ∧
        Manifold3.IsAdmissibleDiagram univ b c {y} ∧ Dense (Manifold3.circleSet a)ᶜ ∨
      IsPreconnected (univ \ (Manifold3.circleSet b ∪ Manifold3.circleSet c)) ∧
        Manifold3.IsAdmissibleDiagram univ a b {y} ∧ Dense (Manifold3.circleSet c)ᶜ)
    (P₁ P₂ P₃ : M → ℤ)
    (h₁ : Manifold3.IsPeriodicDomain S (Manifold3.circleSet fun i => ι ∘ a i)
      (Manifold3.circleSet fun i => ι ∘ b i) {ι y} P₁)
    (h₂ : Manifold3.IsPeriodicDomain S (Manifold3.circleSet fun i => ι ∘ b i)
      (Manifold3.circleSet fun i => ι ∘ c i) {ι y} P₂)
    (h₃ : Manifold3.IsPeriodicDomain S (Manifold3.circleSet fun i => ι ∘ a i)
      (Manifold3.circleSet fun i => ι ∘ c i) {ι y} P₃)
    (hne : ∃ p ∈ S \ (Manifold3.circleSet (fun i => ι ∘ a i) ∪
        Manifold3.circleSet (fun i => ι ∘ b i) ∪ Manifold3.circleSet fun i => ι ∘ c i),
      P₁ p + P₂ p + P₃ p ≠ 0) :
    (∃ p ∈ S \ (Manifold3.circleSet (fun i => ι ∘ a i) ∪
        Manifold3.circleSet (fun i => ι ∘ b i) ∪ Manifold3.circleSet fun i => ι ∘ c i),
      0 < P₁ p + P₂ p + P₃ p) ∧
    ∃ p ∈ S \ (Manifold3.circleSet (fun i => ι ∘ a i) ∪
        Manifold3.circleSet (fun i => ι ∘ b i) ∪ Manifold3.circleSet fun i => ι ∘ c i),
      P₁ p + P₂ p + P₃ p < 0 := by
  rw [Manifold3.circleSet_comp, Manifold3.circleSet_comp, Manifold3.circleSet_comp,
    ← image_union, ← image_union] at hne ⊢
  have hz : ∀ {u v : Fin (1 + 1 - 1) → Circle → AngleTorus}
      {P : M → ℤ},
      y ∉ Manifold3.circleSet u → y ∉ Manifold3.circleSet v →
      IsPreconnected (univ \ (Manifold3.circleSet u ∪ Manifold3.circleSet v)) →
      Manifold3.IsPeriodicDomain S (Manifold3.circleSet fun i => ι ∘ u i)
        (Manifold3.circleSet fun i => ι ∘ v i) {ι y} P →
      Manifold3.circleSet u ∪ Manifold3.circleSet v ⊆
        Manifold3.circleSet a ∪ Manifold3.circleSet b ∪ Manifold3.circleSet c →
      ∀ p ∈ S \ ι '' (Manifold3.circleSet a ∪ Manifold3.circleSet b ∪ Manifold3.circleSet c),
        P p = 0 := by
    intro u v P hu hv hpre hP hsub p hp
    refine periodicDomain_eq_zero hι hS ⟨trivial, fun e => e.elim hu hv⟩ hpre hP p ⟨hp.1, ?_⟩
    rw [Manifold3.circleSet_comp, Manifold3.circleSet_comp, ← image_union]
    exact fun e => hp.2 (image_mono hsub e)
  have v₃ := hz hya hyc hac h₃ (fun q hq => hq.elim (fun e => Or.inl (Or.inl e)) Or.inr)
  rcases h with ⟨hpre, hadm, hd⟩ | ⟨hpre, hadm, hd⟩
  · have v₁ := hz hya hyb hpre h₁ subset_union_left
    exact exists_signs hι hS hb hc hadm hd
      (by rw [union_assoc, union_comm (Manifold3.circleSet a)]) h₂
      (fun p hp => by rw [v₁ p hp, v₃ p hp]; ring) hne
  · have v₂ := hz hyb hyc hpre h₂ (fun q hq => hq.elim (fun e => Or.inl (Or.inr e)) Or.inr)
    exact exists_signs hι hS ha hb hadm hd rfl h₁
      (fun p hp => by rw [v₂ p hp, v₃ p hp]; ring) hne

/-- The point off both fingers, for the move of the upper circle. -/
theorem point_away : (fun _ => point) ∈ awayFromCircles := by
  refine ⟨?_, ?_⟩
  · show -(1 / 2) < ((1 : Circle) : ℂ).re
    norm_num
  · show -(1 / 2) < (Circle.exp (-(π / 2)) : ℂ).re
    norm_num [Circle.coe_exp, Complex.exp_re]

/-- The exchanged point. -/
theorem swap_point_away : (fun _ => swap point) ∈ awayFromCircles := ⟨point_away.2, point_away.1⟩

/-- The standard diagram pointed for the move of the upper circle. -/
abbrev upperBase : AnalyticDiagram baseSphere.orientation :=
  diagramAt cliffordBase.isDiagram point point_away

/-- The standard diagram pointed for the move of the lower circle. -/
abbrev lowerBase : AnalyticDiagram baseSphere.orientation :=
  diagramAt cliffordBase.isDiagram (swap point) swap_point_away

/-- Its image under the twist: the upper circle is the finger. -/
abbrev upperImage : AnalyticDiagram baseSphere.orientation :=
  diagramOn (isDiagram_twist (γ := lowerCircle) (δ := upperCircle) (y := point) sphereTwist
    preserves_sphereTwist (image_torus _ fun x => (sq_add_sq_sphereTwist x).1) torusTwist
    sphereTwist_comp (Prod.ext (by
      show (1 : Circle) * Circle.exp ((Circle.exp (-(π / 2)) : Circle) : ℂ).re = 1
      simp [Circle.coe_exp]) rfl) upperBase.isDiagram)

/-- Its image under the exchanged twist: the lower circle is the finger. -/
abbrev lowerImage : AnalyticDiagram baseSphere.orientation :=
  diagramOn (isDiagram_twist (γ := lowerCircle) (δ := upperCircle) (y := swap point) sphereTwist'
    preserves_sphereTwist' (image_torus _ fun x => (sq_add_sq_sphereTwist x).2) torusTwist'
    sphereTwist'_comp (Prod.ext rfl (by
      show (1 : Circle) * Circle.exp ((Circle.exp (-(π / 2)) : Circle) : ℂ).re = 1
      simp [Circle.coe_exp])) lowerBase.isDiagram)

/-- The circles of the image: the lower one stays, the upper one is the finger. -/
theorem ranges_upperImage :
    (range fun i => range (lowerCircle i)) = range (range ∘ upperImage.lower) ∧
      (range fun i => range (finger i)) = range (range ∘ upperImage.upper) := by
  refine ⟨congrArg range (funext fun i => ?_),
    congrArg range (funext fun i => congrArg range (finger_eq i))⟩
  show range (lowerCircle i) = range (torusTwist ∘ lowerCircle i)
  have := circleSet_torusTwist_lower
  rw [← Manifold3.circleSet_comp] at this
  unfold Manifold3.circleSet at this
  rw [iUnion_congr fun j => congrArg (fun k => range (torusTwist ∘ lowerCircle k))
      (Subsingleton.elim (α := Fin 1) j i), iUnion_congr fun j => congrArg
      (fun k => range (lowerCircle k)) (Subsingleton.elim (α := Fin 1) j i)] at this
  have hne : Nonempty (Fin (1 + 1 - 1)) := ⟨0⟩
  simpa only [iUnion_const] using this.symm

/-- The circles of the exchanged image. -/
theorem ranges_lowerImage :
    (range fun i => range (finger' i)) = range (range ∘ lowerImage.lower) ∧
      (range fun i => range (upperCircle i)) = range (range ∘ lowerImage.upper) := by
  refine ⟨congrArg range (funext fun i => congrArg range (finger'_eq i)),
    congrArg range (funext fun i => ?_)⟩
  show range (upperCircle i) = range (torusTwist' ∘ upperCircle i)
  have := circleSet_torusTwist'_upper
  rw [← Manifold3.circleSet_comp] at this
  unfold Manifold3.circleSet at this
  rw [iUnion_congr fun j => congrArg (fun k => range (torusTwist' ∘ upperCircle k))
      (Subsingleton.elim (α := Fin 1) j i), iUnion_congr fun j => congrArg
      (fun k => range (upperCircle k)) (Subsingleton.elim (α := Fin 1) j i)] at this
  have hne : Nonempty (Fin (1 + 1 - 1)) := ⟨0⟩
  simpa only [iUnion_const] using this.symm

/-- No stage of the finger passes the point. -/
theorem point_notMem_fingerAt {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (i : Fin (1 + 1 - 1)) :
    point ∉ range (fingerAt t i) := fun h => by
  have := re_fst_fingerAt ht h
  change ((1 : Circle) : ℂ).re < -(1 / 2) at this
  norm_num at this

/-- The same after the exchange. -/
theorem swap_point_notMem_fingerAt {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (i : Fin (1 + 1 - 1)) :
    swap point ∉ range (swap ∘ fingerAt t i) := fun h => by
  rw [range_comp] at h
  exact point_notMem_fingerAt ht i (swap.injective.mem_set_image.1 h)

/-- The point is off the two fingers. -/
theorem point_notMem_finger :
    point ∉ ⋃ i, range (finger i) ∧ swap point ∉ ⋃ i, range (finger' i) :=
  ⟨fun h => (mem_iUnion.1 h).elim (point_notMem_fingerAt (t := 1) (by norm_num)),
    fun h => (mem_iUnion.1 h).elim (swap_point_notMem_fingerAt (t := 1) (by norm_num))⟩

/-- Each finger has connected complement. -/
theorem isPreconnected_compl_fingers :
    IsPreconnected ((⋃ i, range (finger i))ᶜ) ∧ IsPreconnected ((⋃ i, range (finger' i))ᶜ) := by
  refine ⟨?_, ?_⟩
  · refine isPreconnected_compl_finger.subset_closure (fun q hq h => hq.2 (Or.inr h)) ?_
    refine ((dense_compl_circle (Circle.exp π)).1.open_subset_closure_inter
      (isClosed_iUnion_of_finite fun i => (isCompact_range
        (isSmoothEmbedding_fingerAt 1 i).isEmbedding.continuous).isClosed).isOpen_compl).trans
      (closure_mono fun q hq => ⟨trivial, fun h => h.elim hq.2 hq.1⟩)
  · refine isPreconnected_compl_finger'.subset_closure (fun q hq h => hq.2 (Or.inl h)) ?_
    refine ((dense_compl_circle (Circle.exp π)).2.open_subset_closure_inter
      (isClosed_iUnion_of_finite fun i => (isCompact_range
        (isSmoothEmbedding_finger' i).isEmbedding.continuous).isClosed).isOpen_compl).trans
      (closure_mono fun q hq => ⟨trivial, fun h => h.elim hq.1 hq.2⟩)

/-- The upper circle moves to the finger off the point. -/
theorem isotopy_finger : IsSmoothCircleIsotopy {point} upperCircle finger := by
  refine ⟨fun i p => fingerAt p.1 i p.2,
    TorusCross.contMDiff_graph_family contDiff_fingerHeight, ?_, rfl, fun t ht => ⟨fun i =>
      ⟨isSmoothEmbedding_fingerAt t i, disjoint_singleton_right.2 (point_notMem_fingerAt ht i)⟩,
      fun i j h => absurd (Subsingleton.elim (α := Fin 1) i j) h⟩⟩
  show (range fun i => range (fingerAt 0 i)) = _
  rw [fingerAt_zero]
  rfl

/-- The lower circle moves to the exchanged finger off the exchanged point. -/
theorem isotopy_finger' : IsSmoothCircleIsotopy {swap point} lowerCircle finger' := by
  refine ⟨fun i p => swap (fingerAt p.1 i p.2),
    fun i => swap.contMDiff.comp (TorusCross.contMDiff_graph_family contDiff_fingerHeight i),
    ?_, rfl, fun t ht => ⟨fun i => ⟨(isSmoothEmbedding_fingerAt t i).diffeomorph_comp swap,
        disjoint_singleton_right.2 (swap_point_notMem_fingerAt ht i)⟩,
      fun i j h => absurd (Subsingleton.elim (α := Fin 1) i j) h⟩⟩
  show (range fun i => range (swap ∘ fingerAt 0 i)) = _
  rw [fingerAt_zero]
  rfl

/-- An isotopy of one circle of the torus keeps the degree of its first angle: if it vanishes
for all simple parametrisations of the circle at the beginning, then also at the end. -/
theorem degree_fst_eq_zero_of_isotopy {avoid : Set AngleTorus}
    {γ γ' : Fin (1 + 1 - 1) → Circle → AngleTorus} (h : IsSmoothCircleIsotopy avoid γ γ')
    (hγ : ∀ c : C(Circle, AngleTorus), Function.Injective c → range c = range (γ 0) →
      Circle.degree ⟨fun u => (c u).1, AngleTorus.continuous_fst.comp c.continuous⟩ = 0)
    (c : C(Circle, AngleTorus)) (hc : Function.Injective c) (hr : range c = range (γ' 0)) :
    Circle.degree ⟨fun u => (c u).1, AngleTorus.continuous_fst.comp c.continuous⟩ = 0 := by
  obtain ⟨F, hF, h0, h1, ht⟩ := h
  have e : ∀ (δ : Fin (1 + 1 - 1) → Circle → AngleTorus) (t : ℝ),
      (range fun i => range fun u => F i (t, u)) = range (range ∘ δ) →
        range (fun u => F 0 (t, u)) = range (δ 0) := fun δ t hδ => by
    obtain ⟨i, hi⟩ := (hδ ▸ mem_range_self (0 : Fin (1 + 1 - 1)) :
      range (fun u => F 0 (t, u)) ∈ range (range ∘ δ))
    rw [Subsingleton.elim (α := Fin 1) i (0 : Fin 1)] at hi
    exact hi.symm
  have hi : ∀ t : unitInterval, Function.Injective fun u => F 0 ((t : ℝ), u) := fun t =>
    ((ht t t.2).1 0).1.isEmbedding.injective
  have hcF : Continuous (F 0) := (hF 0).continuous
  let g : Circle ≃ₜ range fun u => F 0 (1, u) :=
    ((ht 1 (by norm_num)).1 0).1.isEmbedding.toHomeomorph
  have hmem : ∀ u, c u ∈ range fun u => F 0 (1, u) := fun u => by
    rw [e γ' 1 h1, ← hr]
    exact mem_range_self u
  let p : Circle → Circle := fun u => g.symm ⟨c u, hmem u⟩
  have hp : ∀ u, F 0 (1, p u) = c u := fun u =>
    congrArg Subtype.val (g.apply_symm_apply ⟨c u, hmem u⟩)
  have hpc : Continuous p := g.symm.continuous.comp (c.continuous.subtype_mk hmem)
  have hps : Function.Surjective p := fun v => by
    obtain ⟨u, hu⟩ : F 0 (1, v) ∈ range c := by
      rw [hr, ← e γ' 1 h1]
      exact mem_range_self v
    exact ⟨u, hi ⟨1, by norm_num⟩ ((hp u).trans hu)⟩
  have hpi : Function.Injective p := fun u v huv => hc (by rw [← hp, ← hp, huv])
  let c₀ : C(Circle, AngleTorus) :=
    ⟨fun u => F 0 (0, p u), hcF.comp (continuous_const.prodMk hpc)⟩
  have hz : Circle.degree ⟨fun u => (c₀ u).1, AngleTorus.continuous_fst.comp c₀.continuous⟩ = 0 :=
    hγ c₀ ((hi ⟨0, by norm_num⟩).comp hpi)
      ((hps.range_comp fun u => F 0 (0, u)).trans (e γ 0 h0))
  rw [← hz]
  refine (Circle.degree_eq_of_homotopic ⟨⟨⟨fun q => (F 0 ((q.1 : ℝ), p q.2)).1,
    AngleTorus.continuous_fst.comp (hcF.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (hpc.comp continuous_snd)))⟩, fun u => rfl, fun u => ?_⟩⟩).symm
  exact congrArg (fun q : AngleTorus => q.1) (hp u)

/-- Isotopies of one family run backwards and forget the points that they avoid. -/
theorem isotopy_reverse {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {avoid : Set S}
    {d : ℕ} {γ γ' : Fin d → Circle → S} (h : IsSmoothCircleIsotopy avoid γ γ') :
    IsSmoothCircleIsotopy ∅ γ γ' ∧ IsSmoothCircleIsotopy ∅ γ' γ := by
  obtain ⟨F, hF, h0, h1, ht⟩ := h
  refine ⟨⟨F, hF, h0, h1, fun t hI => ⟨fun i => ⟨((ht t hI).1 i).1, disjoint_empty _⟩, (ht t hI).2⟩⟩,
    ⟨fun i p => F i (1 - p.1, p.2), fun i => (hF i).comp
      ((contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd), ?_, ?_, fun t hI =>
        ⟨fun i => ⟨((ht (1 - t) ⟨by linarith [hI.2], by linarith [hI.1]⟩).1 i).1,
          disjoint_empty _⟩, (ht (1 - t) ⟨by linarith [hI.2], by linarith [hI.1]⟩).2⟩⟩⟩
  · simpa using h1
  · simpa using h0

/-- No chain of isotopies leads from the longitude to the meridian. -/
theorem not_isotopyChain_standard :
    ¬ Relation.ReflTransGen (IsSmoothCircleIsotopy (∅ : Set AngleTorus)) upperCircle
      lowerCircle := by
  intro h
  have key : ∀ δ, Relation.ReflTransGen (IsSmoothCircleIsotopy (∅ : Set AngleTorus))
      upperCircle δ → ∀ c : C(Circle, AngleTorus), Function.Injective c →
        range c = range (δ 0) →
        Circle.degree ⟨fun u => (c u).1, AngleTorus.continuous_fst.comp c.continuous⟩ = 0 := by
    intro δ hδ
    induction hδ with
    | refl =>
      intro c _ hr
      have : (⟨fun u => (c u).1, AngleTorus.continuous_fst.comp c.continuous⟩ : C(Circle, Circle)) =
          ContinuousMap.const Circle (Circle.exp π) := by
        ext1 u
        obtain ⟨v, hv⟩ := (hr ▸ mem_range_self u : c u ∈ range (upperCircle 0))
        show (c u).1 = Circle.exp π
        rw [← hv]
        rfl
      rw [this, Circle.degree_const]
    | tail _ hab ih => exact degree_fst_eq_zero_of_isotopy hab ih
  have h1 := key _ h ⟨lowerCircle 0, AngleTorus.continuous_mk continuous_id continuous_const⟩
    (fun u v huv => congrArg (fun q : AngleTorus => q.1) huv) rfl
  exact absurd (h1.symm.trans Circle.degree_id) (by norm_num)

/-- No chain of isotopies leads from a standard circle to the finger of the other one. -/
theorem not_isotopyChain_fingers {avoid : Set AngleTorus} :
    (¬ Relation.ReflTransGen (IsSmoothCircleIsotopy avoid) lowerCircle finger) ∧
      ¬ Relation.ReflTransGen (IsSmoothCircleIsotopy avoid) upperCircle finger' := by
  have back : ∀ {γ γ' : Fin (1 + 1 - 1) → Circle → AngleTorus},
      Relation.ReflTransGen (IsSmoothCircleIsotopy avoid) γ γ' →
        Relation.ReflTransGen (IsSmoothCircleIsotopy (∅ : Set AngleTorus)) γ γ' ∧
          Relation.ReflTransGen (IsSmoothCircleIsotopy (∅ : Set AngleTorus)) γ' γ := fun h => by
    induction h with
    | refl => exact ⟨.refl, .refl⟩
    | tail _ hab ih => exact ⟨ih.1.tail (isotopy_reverse hab).1, ih.2.head (isotopy_reverse hab).2⟩
  refine ⟨fun h => not_isotopyChain_standard ?_, fun h => not_isotopyChain_standard ?_⟩
  · exact ((back h).2).head (isotopy_reverse isotopy_finger).1
  · exact (back h).1.tail (isotopy_reverse isotopy_finger').2

/-- The three families of either finger move satisfy the hypotheses of `exists_pos_neg_of_sum`. -/
theorem finger_triples :
    (point ∉ Manifold3.circleSet lowerCircle ∧ point ∉ Manifold3.circleSet upperCircle) ∧
      swap point ∉ Manifold3.circleSet lowerCircle ∧
        swap point ∉ Manifold3.circleSet upperCircle := by
  have hu : 0 < upperBase.genus + 1 - 1 := by norm_num [upperBase, diagramAt]
  have hl : 0 < lowerBase.genus + 1 - 1 := by norm_num [lowerBase, diagramAt]
  exact ⟨⟨fun h => (AnalyticBridge.pointed upperBase hu).w_notMem 0 (Or.inl h),
      fun h => (AnalyticBridge.pointed upperBase hu).w_notMem 0 (Or.inr h)⟩,
    fun h => (AnalyticBridge.pointed lowerBase hl).w_notMem 0 (Or.inl h),
    fun h => (AnalyticBridge.pointed lowerBase hl).w_notMem 0 (Or.inr h)⟩

/-- On one surface the identity intertwines each path with itself. -/
theorem intertwines_id {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {n : ℕ} (J : ℝ → ∀ x : SymmetricProductSpace S n,
      TangentSpace 𝓘(ℝ, Fin n → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℂ) x) :
    IntertwinesPaths id J J := by
  refine ⟨id, fun x => ?_, fun r _ x v => ?_⟩
  · obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
    exact ⟨p, Equiv.refl _, rfl, rfl⟩
  · erw [mfderiv_id]
    rfl

end FloerTheory.CliffordMoves

end
