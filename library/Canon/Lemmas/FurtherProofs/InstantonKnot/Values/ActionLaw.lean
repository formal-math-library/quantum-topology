/-
The product of a surface with the circle acts on instanton homology.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.FormIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrices.OfficialSystem
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrices.OperatorLaws
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.AdaptedCollar
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Duals
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.ReglueExcision
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Degree
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Data
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Moves
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.ProductFrames
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.ProductLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.SurfaceBordism
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.SurfaceCircle

/-!
# The product of a surface with the circle acts on instanton homology

The surface of a marked manifold has a tube in the cylinder over the manifold.  Without the tube,
the cylinder is a bordism whose second incoming end belongs to the product of the surface with the
circle.  It becomes the cylinder when the tube is put back, so one class of the product acts as the
identity.

A map to the circle on the bordism joins the surface of the manifold to that of the product: on the
product it has the class of the surface, with the other sign.

## Main results

* `FurtherProofs.InstantonKnot.exists_thinCollar`: a collar in which the lines of the curve are
  nearly constant.
* `FurtherProofs.InstantonKnot.exists_tubeNeck`: the neck about the surface.
* `FurtherProofs.InstantonKnot.Values.exists_action`: the action.
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate
open Set Manifold Function Topology InstantonFloer.Admissible
open Supplements (isOpenEmbedding_collarTube)
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **A thin collar of the surface**, in which the curve is made of lines, and the dual lines are
nearly constant. -/
theorem exists_thinCollar {A : Marked} {g : ℕ} (hA : IsOddSurface A.curve A.surface g)
    {P : A.Y → Matrix (Fin 2) (Fin 2) ℂ} (hP : IsLineOf (𝓡 3) A.curve P) {R : ℝ} (hR : 0 < R) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S)
      (_ : IsManifold (𝓡 2) ∞ S) (_ : T2Space S) (_ : CompactSpace S)
      (o : Manifold.Orientation (𝓡 2) S) (u : S × ℝ → A.Y) (F : Set S), Surface.IsOfType S g 0 0 ∧
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u ∧ IsOpenEmbedding u ∧ IsDual A.surface u ∧
        (o.prod Manifold3.realLine).Preserves A.orientation u ∧ u ⁻¹' A.curve = F ×ˢ univ ∧
          F.Finite ∧ Odd F.ncard ∧ ∀ s, ∀ r, |r| ≤ R →
            ∑ a, ∑ b, P (u (s, 0)) a b * P (u (s, r)) b a ≠ 0 := by
  obtain ⟨S, _, _, _, _, _, _, o, u, F, hus, hu, hd, huo, hF, -⟩ := exists_adaptedCollar
    A.orientation hA.toIsCircleMap A.regular_surface
      (isConnected_iff_connectedSpace.2 hA.isOfType.connectedSpace) hA.isTransverseCurve
        isClosed_empty (fun _ h => h.elim)
  obtain ⟨ε, hε, h⟩ := exists_forall_sum_ne_zero hu.continuous
    (fun a b => (hP.contMDiff a b).continuous) hP.exists_projectsOnto
  let a (r : ℝ) : ℝ := ε / R * r
  have ha : ContDiff ℝ ∞ a := contDiff_const.mul contDiff_id
  have hd' (t : ℝ) : 0 < deriv a t := by
    simp only [a, deriv_const_mul_id']
    positivity
  have hm : StrictMono a := fun s t hst => mul_lt_mul_of_pos_left hst (by positivity)
  have ha0 : a 0 = 0 := mul_zero _
  have hwF (s : S) (r : ℝ) : u (s, r) ∈ A.curve ↔ s ∈ F := by
    have h : (s, r) ∈ u ⁻¹' A.curve ↔ (s, r) ∈ F ×ˢ (univ : Set ℝ) := by rw [hF]
    simpa using h
  have hj : Injective fun s => u (s, (0 : ℝ)) := fun s t h => congrArg Prod.fst (hu.injective h)
  have hF' : (fun s => u (s, 0)) '' F = A.curve ∩ {y | A.surface y = 1} := by
    ext y
    refine ⟨fun ⟨s, hs, hy⟩ => hy ▸ ⟨(hwF s 0).2 hs, (hd.eq_one_iff _).2 ⟨s, rfl⟩⟩,
      fun ⟨hy, h1⟩ => ?_⟩
    obtain ⟨s, rfl⟩ := (hd.eq_one_iff y).1 h1
    exact ⟨s, (hwF s 0).1 hy, rfl⟩
  have hodd := hA.odd_ncard
  refine ⟨S, _, _, ‹_›, ‹_›, ‹_›, o, u ∘ Prod.map id a, F, ?_,
    isLocalDiffeomorph_comp_stretch hus (.refl (𝓡 2) S ∞) ha hd', ?_,
    hd.stretch ha.continuous hm ha0, fun p => ?_, ?_, ?_, ?_, fun s r hr => ?_⟩
  · have hc : Continuous fun s => u (s, (0 : ℝ)) := hu.continuous.comp (by fun_prop)
    exact Surface.IsOfType.of_homeomorph hA.isOfType ((hc.isClosedEmbedding
      hj).isEmbedding.toHomeomorph.trans (.setCongr (ext fun y => (hd.eq_one_iff y).symm))).symm
  · exact hu.comp (IsOpenEmbedding.id.prodMap
      (Homeomorph.mulLeft₀ (ε / R) (by positivity)).isOpenEmbedding)
  · exact (huo _).comp (preserves_stretch (.id o) (f := .refl _ _ _) ha hd' p)
      ((hus _).mdifferentiableAt (by simp))
      ((isLocalDiffeomorph_stretch (.refl _ _ _) ha hd' p).mdifferentiableAt (by simp))
  · ext ⟨s, r⟩
    exact (hwF s (a r)).trans (and_iff_left trivial).symm
  · refine Set.Finite.of_finite_image (f := fun s => u (s, 0)) ?_ hj.injOn
    rw [hF']
    exact Set.finite_of_ncard_ne_zero hodd.pos.ne'
  · rwa [← hF', Set.ncard_image_of_injective _ hj] at hodd
  · show ∑ i, ∑ j, P (u (s, a 0)) i j * P (u (s, a r)) j i ≠ 0
    rw [ha0]
    refine h s _ ?_
    rw [abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div, div_le_iff₀ hR]
    exact mul_le_mul_of_nonneg_left hr hε.le

/-- Maps to the circle which are never opposite have one class. -/
theorem sameClassOn_of_ne_neg {Y : Type*} [TopologicalSpace Y] {θ η : Y → ℂ} (hθ : Continuous θ)
    (hη : Continuous η) (hθ1 : ∀ y, ‖θ y‖ = 1) (hη1 : ∀ y, ‖η y‖ = 1) (h : ∀ y, η y ≠ -θ y) :
    SameClassOn univ θ η := by
  have h1 (y) : θ y * conj (θ y) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hθ1, one_pow, Complex.ofReal_one]
  have h2 (y) : ‖-(η y * conj (θ y))‖ = 1 := by
    rw [norm_neg, norm_mul, Complex.norm_conj, hθ1, hη1, one_mul]
  have h3 (y) : η y * conj (θ y) ∈ Complex.slitPlane := by
    have h4 := PropertyP.neg_mem_slitPlane (h2 y) fun h5 => h y (by
      linear_combination -θ y * h5 - η y * h1 y)
    rwa [neg_neg] at h4
  refine ⟨fun y => Complex.arg (η y * conj (θ y)), (continuous_iff_continuousAt.2 fun y =>
    (Complex.continuousAt_arg (h3 y)).comp (f := fun y => η y * conj (θ y))
      (hη.mul (Complex.continuous_conj.comp hθ)).continuousAt).continuousOn, fun y _ => ?_⟩
  have h4 := Complex.norm_mul_exp_arg_mul_I (η y * conj (θ y))
  rw [← norm_neg, h2, Complex.ofReal_one, one_mul] at h4
  rw [h4]
  linear_combination -η y * h1 y

section Additive

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {E : Y → ℂ}
  {A : Type*} [AddCommGroup A] {K : (Y → ℂ) → A}

/-- The value of a homomorphism on a constant map. -/
theorem IsAdditive.const (hK : IsAdditive K) {z : ℂ} (hz : ‖z‖ = 1) : K (fun _ => z) = 0 := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul] at h
  simpa only [h] using hK.exp (f := fun _ => Complex.arg z) contMDiff_const

/-- The value of a homomorphism on the conjugate map. -/
theorem IsAdditive.star (hK : IsAdditive K) (hE : IsCircleMap E) :
    K (fun x => conj (E x)) = -K E := by
  rw [eq_neg_iff_add_eq_zero, add_comm, ← hK.mul hE hE.star, ← hK.one]
  refine congrArg K (funext fun x => ?_)
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hE.norm_eq_one, one_pow, Complex.ofReal_one]

/-- The part of the circle below the real line is mapped once around. -/
theorem IsAdditive.lowerCircle (hK : IsAdditive K) (hE : IsCircleMap E) {b : ℝ} (hb : 1 ≤ b) :
    K (fun y => Join.lowerCircle b (conj (E y))) = -K E := by
  have h1 (y : Y) : conj (E y) ≠ 0 := norm_pos_iff.1 ((hE.star.norm_eq_one y).symm ▸ one_pos)
  have h2 : IsCircleMap fun y => Join.lowerCircle b (conj (E y)) :=
    ⟨fun y => (Join.contDiffAt_lowerCircle (by linarith) (h1 y)).contMDiffAt.comp y
      hE.star.contMDiff.contMDiffAt, fun y => Join.norm_lowerCircle _ _⟩
  rw [← hK.star hE]
  refine hK.eq_of_sameClassOn hE.star h2 ((SameClassOn.const_mul Complex.norm_I univ _).trans
    (sameClassOn_of_ne_neg ?_ h2.contMDiff.continuous (fun y => ?_) h2.norm_eq_one fun y =>
      Join.lowerCircle_ne hb (hE.star.norm_eq_one y)))
  · exact continuous_const.mul hE.star.contMDiff.continuous
  · rw [norm_mul, Complex.norm_I, one_mul, hE.star.norm_eq_one]

end Additive

/-- The derivation law of a pairing of two spaces of which one operator is zero. -/
private theorem apply_eq_of_add {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] (m : V →ₗ[ℂ] W →ₗ[ℂ] W) {U U' : Module.End ℂ V} {T T' T₀ : Module.End ℂ W}
    (hU : U' = -U) (hT : T' = T) (h0 : T₀ = 0) {y : V} {x : W}
    (h : m y (T' x) + m (U' y) x = T₀ (m y x)) : m (U y) x = m y (T x) := by
  rw [hU, hT, h0, LinearMap.neg_apply, map_neg, LinearMap.neg_apply, LinearMap.zero_apply] at h
  exact (add_neg_eq_zero.1 h).symm

section Neck

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [Nonempty S] {N K : FloerSlice} {u : S × ℝ → N.Space}
  (hu : IsOpenEmbedding u) {e : K.Space ≃ₜ S × Circle}

/-- **The action of the neck about a surface**.  The class that acts as the identity is odd for the
canonical grading. -/
theorem Values.exists_action_of_tubeNeck (V : Values) (hA : IsAdditive N.orientation.muOfMap)
    (hK : IsAdditive K.orientation.muOfMap) (o : Manifold.Orientation (𝓡 2) S)
    (hus : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u) (hd : IsDual N.marked.surface u)
    (he : ∀ z, ((e z).2 : ℂ) = conj (K.marked.surface z))
    (hc : K.frame.cylinder.IsPositive N.frame.cylinder
      (Join.tubeNeck (isOpenEmbedding_collarTube hu) e))
    {W : ℝ × K.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hmul : ∀ x p q, W x (p * q) = W x p * W x q)
    (hW : K.bundle.cylinder.IsCovered N.bundle.cylinder.toMetricBundle
      (Join.tubeNeck (isOpenEmbedding_collarTube hu) e) W) :
    ∃ (m : K.homology →ₗ[ℂ] N.homology →ₗ[ℂ] N.homology) (y₀ : K.homology), (∀ x, m y₀ x = x) ∧
      (∀ y x, m (K.orientation.muOfMap K.marked.surface y) x =
        m y (N.orientation.muOfMap N.marked.surface x)) ∧
      (∀ y x, m (K.orientation.muPoint y) x = m y (N.orientation.muPoint x)) ∧
        (GaugeAnalysis.IsCanonicalParity K.orientation K.parity → y₀ ∈ K.part 1) := by
  obtain ⟨L, R, _, _, _, _, _, hX, hV, hL, ⟨s, hs⟩, hR, θ, f, g, hθ, hf, hfd, hg, hP⟩ :=
    exists_surfaceBordism hu V o hus hc hmul hW
  obtain ⟨m, y₀, h1, h2, h3, hy⟩ := V.exists_action_of_isComposite hX hV
  have h4 : N.orientation.muOfMap (g (.inl ())) = 0 := by
    rw [funext hg]
    exact hA.const (by simp)
  have h5 : K.orientation.muOfMap (f (.inr ())) = -K.orientation.muOfMap K.marked.surface := by
    rw [← hK.lowerCircle K.marked.isCircleMap_surface (Real.one_le_exp Real.two_pi_pos.le)]
    exact congrArg _ (funext fun z => (hP z).trans (congrArg _ (he z)))
  refine ⟨m, y₀, h1, fun y x => apply_eq_of_add m h5 (hA.eq_of_sameClassOn
    N.marked.isCircleMap_surface hf (hd.sameClassOn hu hfd)) h4 (h2 hθ y x), h3, fun hε => ?_⟩
  obtain ⟨i, hi⟩ := L.exists_hasFormIndex
  have h6 : (i : ZMod 2) + Fintype.card ((Empty ⊕ Empty) ⊕ (Empty ⊕ Unit)) = 1 := by
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd i 2).2 (hL i hi).two_dvd]
    simp
  exact hy 1 (h6 ▸ hi.hasShiftFor hs (by rintro ((⟨⟨⟩⟩ | ⟨⟨⟩⟩) | (⟨⟨⟩⟩ | _)); exact hε))

end Neck

/-- **The neck about the surface** of a manifold. -/
theorem exists_tubeNeck {p : FloerSlice → Prop} {g : ℕ}
    (h : ∀ P : Marked, P.IsProductOf g → ∃ K : FloerSlice, K.marked = P ∧ p K) {N : FloerSlice}
    (hN : IsOddSurface N.marked.curve N.marked.surface g) :
    ∃ (K : FloerSlice) (S : Type) (_ : TopologicalSpace S)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S) (_ : IsManifold (𝓡 2) ∞ S)
      (_ : CompactSpace S) (_ : Nonempty S) (_ : Manifold.Orientation (𝓡 2) S) (u : S × ℝ → N.Space)
      (hu : IsOpenEmbedding u) (e : K.Space ≃ₜ S × Circle)
      (W : ℝ × K.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), p K ∧ K.marked.IsProductOf g ∧
        IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u ∧ IsDual N.marked.surface u ∧
          (∀ z, ((e z).2 : ℂ) = conj (K.marked.surface z)) ∧
            K.frame.cylinder.IsPositive N.frame.cylinder
              (Join.tubeNeck (isOpenEmbedding_collarTube hu) e) ∧
              (∀ x p q, W x (p * q) = W x p * W x q) ∧
                K.bundle.cylinder.IsCovered N.bundle.cylinder.toMetricBundle
                  (Join.tubeNeck (isOpenEmbedding_collarTube hu) e) W := by
  obtain ⟨L, hL⟩ := Official.exists_isLineOf N.marked.orientation N.marked.isTransverseCurve
  obtain ⟨S, _, _, _, _, _, o, u, F, hS, hus, hu, hd, huo, hF, hF1, hF2, hnear⟩ :=
    exists_thinCollar hN hL (Real.exp_pos (2 * Real.pi))
  have := hS.connectedSpace
  obtain ⟨P, q, hq, hPs, hPc, hPg⟩ := exists_isProductOf o hS hF1 hF2
  obtain ⟨K, rfl, hp⟩ := h P hPg
  obtain ⟨Q, hQ, hQq⟩ := hL.exists_product hus hF hq
  rw [← hPc] at hQ
  obtain ⟨e, he⟩ := Join.exists_homeomorph_prod_circle hq
  obtain ⟨W, hW⟩ := exists_isCovered_tubeNeck hu hus huo hq he hL hQ hQq hnear
  have hes (z : K.Space) : ((e z).2 : ℂ) = conj (K.marked.surface z) := by
    obtain ⟨⟨s, t⟩, rfl⟩ := hq.surjective z
    rw [he, hPs, ← Complex.exp_conj, Circle.coe_exp]
    simp [map_ofNat]
  exact ⟨K, S, _, _, ‹_›, ‹_›, inferInstance, o, u, hu, e, W, hp, hPg, hus, hd, hes,
    isPositive_tubeNeck hu hus huo hq he, hW⟩

/-- **The product of a surface with the circle acts** on the homology of each manifold with a frame
which contains the surface. -/
theorem Values.exists_action (V : Values) {A : Marked} {g : ℕ}
    (hA : IsOddSurface A.curve A.surface g)
    (hF : Nonempty (InstantonFloer.Closed.OrientedFrame A.orientation))
    {a : FloerData A.orientation A.curve} (d : OrientationData a) :
    ∃ (P : Marked) (b : FloerData P.orientation P.curve) (d' : OrientationData b)
      (m : d'.homology →ₗ[ℂ] d.homology →ₗ[ℂ] d.homology) (y₀ : d'.homology),
      P.IsProductOf g ∧ (∀ x, m y₀ x = x) ∧
        (∀ y x, m (d'.muOfMap P.surface y) x = m y (d.muOfMap A.surface x)) ∧
          ∀ y x, m (d'.muPoint y) x = m y (d.muPoint x) := by
  obtain ⟨ε, hε⟩ := d.exists_isParity A.isTransverseCurve
  obtain ⟨K, S, _, _, _, _, _, o, u, hu, e, W, -, hK, hus, hd, he, hc, hmul, hW⟩ :=
    exists_tubeNeck (N := .ofData d hε hF) (p := fun _ => True) (fun P hP => by
      obtain ⟨b, ⟨d⟩⟩ := P.exists_orientationData hP.nonempty_orientedFrame
      obtain ⟨ε, hε⟩ := d.exists_isParity P.isTransverseCurve
      exact ⟨.ofData d hε hP.nonempty_orientedFrame, rfl, trivial⟩) hA
  obtain ⟨_, ho, -, hS⟩ := exists_isOfficial
  have hadd (N : FloerSlice) : IsAdditive N.orientation.muOfMap :=
    have ⟨_, _, _, h1, h2⟩ := hS N
    h1.isAdditive_mu h2 (ho N)
  obtain ⟨m, y₀, h1, h2, h3, -⟩ :=
    V.exists_action_of_tubeNeck hu (hadd _) (hadd _) o hus hd he hc hmul hW
  exact ⟨K.marked, K.data, K.orientation, m, y₀, hK, h1, h2, h3⟩

end FurtherProofs.InstantonKnot
