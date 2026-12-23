/-
Insertions at copies of a torus in a neck.
-/
import Canon.Lemmas.Manifold.FlatTorusPiCircle
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.BandedCover
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.OddBands
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.CrossedPairs
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.TorusPair

/-!
# Necks around a torus

In a neck around a torus the graph of a map to the circle is an odd torus, if the pairing of the two
maps which define the covering is odd on it.  If the pairing is even on the torus itself, then the
torus is homologous to the union of such a graph and a torus over the core of a band.  So copies of
the torus give zero.

## Main results

* `FurtherProofs.PropertyP.exists_diffeomorph_flatTorus`: surfaces of genus one with two maps to
  the circle.
* `FurtherProofs.PropertyP.SurfaceNeck.exists_isPart_graph`: graphs are odd tori.
* `FurtherProofs.PropertyP.VanishesOnTori.places_eq_zero`: copies of a torus give zero.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Manifold Function Metric
open Manifold.FlatTorus (torusPhase proj)

noncomputable section

namespace FurtherProofs.PropertyP

/-! ### The graph -/

/-- The plane as a disc around `-1`. -/
def discPoint (z : ℂ) : ℂ := OpenPartialHomeomorph.univBall (-1 : ℂ) (1 / 2) z

theorem norm_discPoint_mem (z : ℂ) : ‖discPoint z‖ ∈ Ioo (1 / 2 : ℝ) (3 / 2) ∧
    -discPoint z ∈ Complex.slitPlane := by
  have h1 := (OpenPartialHomeomorph.univBall (-1 : ℂ) (1 / 2)).map_source (x := z) (by simp)
  rw [OpenPartialHomeomorph.univBall_target _ (by norm_num), mem_ball_iff_norm] at h1
  have h2 := norm_sub_norm_le (discPoint z) (-1)
  have h3 := norm_sub_norm_le (-1) (discPoint z)
  have h4 := Complex.abs_re_le_norm (discPoint z - -1)
  rw [norm_sub_rev, norm_neg, norm_one] at h3
  rw [norm_neg, norm_one] at h2
  rw [Complex.sub_re, Complex.neg_re, Complex.one_re, abs_le] at h4
  have h5 : ‖discPoint z - -1‖ < 1 / 2 := h1
  exact ⟨⟨by linarith, by linarith⟩, .inl (by rw [Complex.neg_re]; linarith)⟩

theorem injective_discPoint : Injective discPoint := fun z w h =>
  (OpenPartialHomeomorph.univBall (-1 : ℂ) (1 / 2)).injOn (by simp) (by simp) h

theorem isLocalDiffeomorph_discPoint : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ discPoint := fun z =>
  isLocalDiffeomorphAt_of_symm_contMDiffOn (OpenPartialHomeomorph.univBall (-1 : ℂ) (1 / 2))
    OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn (by
      rw [OpenPartialHomeomorph.univBall_target _ (by norm_num)]
      exact OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn) (by simp)

/-- A closed surface of genus one with two maps to the circle whose pairing is odd is the torus with
its coordinates, up to squares. -/
theorem exists_diffeomorph_flatTorus {R : Type} [TopologicalSpace R] [T2Space R] [CompactSpace R]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) R] [IsManifold (𝓡 2) ∞ R]
    (o : Manifold.Orientation (𝓡 2) R) (hR : Surface.IsOfType R 1 0 0) {a b : R → ℂ}
    (ha : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ a) (ha1 : ∀ s, ‖a s‖ = 1)
    (hb : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ b) (hb1 : ∀ s, ‖b s‖ = 1) {m : ℤ} (hm : Odd m)
    (h : circlePairing o a b = m) :
    ∃ (Φ : FlatTorus 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ R) (r t : FlatTorus 2 → ℂ), Continuous r ∧ Continuous t ∧
      ∀ q, r q ^ 2 * torusPhase (Pi.single 0 1) q = a (Φ q) ∧
        t q ^ 2 * torusPhase (Pi.single 1 1) q = b (Φ q) := by
  have hT := isCrossedPair_torusPhase
  obtain ⟨k, hk, hk'⟩ := hT.exists_odd_circlePairing_eq (Manifold.FlatTorus.orientation 2)
  obtain ⟨Φ, r, t, hr, ht, hΦ⟩ := exists_diffeomorph_sq_mul_eq (Manifold.FlatTorus.orientation 2) o
    (Surface.isOfType_torus.of_homeomorph (Manifold.FlatTorus.piCircle.toHomeomorph.trans
      Homeomorph.finTwoArrow).symm) hR hT.contMDiff_left hT.norm_left hT.contMDiff_right
    hT.norm_right ha ha1 hb hb1 hk hm hk' h
  exact ⟨Φ, r, t, hr.continuous, ht.continuous, hΦ⟩

/-- **Graphs over a torus are odd tori.** -/
theorem SurfaceNeck.exists_isPart_graph {K : SurfaceNeck} (hK : K.complexity = 0)
    (o : Manifold.Orientation (𝓡 2) K) {v : K → ℂ} (hv : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ v)
    (hv1 : ∀ s, ‖v s‖ = 1) {m : ℤ} (hm : Odd m)
    (h : circlePairing o (fun s => K.left s * v s) K.right = m) :
    ∃ j : torusPiece 0 isLocalFrameOn_planeFrame → K.piece, Piece.IsPart j ∧
      ∀ x, K.slab.time x = 1 / 2 → (K.angle x).1 = -v (K.angle x).2 → x ∈ range j := by
  obtain ⟨n, hn⟩ := exists_isOfType o
  obtain rfl : n = 1 := by
    have h1 := hn.eulerCharacteristic_eq_of_compact.2
    have h2 : -AlgebraicTopology.eulerCharacteristic K = 0 := hK
    omega
  have hv0 : ∀ s, v s ≠ 0 := fun s => norm_ne_zero_iff.1 (hv1 s ▸ one_ne_zero)
  obtain ⟨Φ, r, t, hr, ht, hΦ⟩ := exists_diffeomorph_flatTorus o hn (a := fun s => K.left s * v s)
    (contMDiffOn_univ.1 (contMDiffOn_complex_mul K.contMDiff_left.contMDiffOn hv.contMDiffOn))
    (fun s => by rw [norm_mul, K.norm_left, hv1, one_mul]) K.contMDiff_right K.norm_right hm h
  let g : ℂ × EuclideanSpace ℝ (Fin 2) → ℂ × K := fun p =>
    (discPoint p.1 * v (Φ (proj p.2)), Φ (proj p.2))
  have hg : IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ, ℂ).prod (𝓡 2)) ∞ g := fun p => by
    let S : (ℂ × K) ≃ₘ⟮𝓘(ℝ, ℂ).prod (𝓡 2), 𝓘(ℝ, ℂ).prod (𝓡 2)⟯ (ℂ × K) :=
      { toFun := fun p => (p.1 * v p.2, p.2)
        invFun := fun p => (p.1 / v p.2 * 1, p.2)
        left_inv := fun p => Prod.ext (by simp [hv0]) rfl
        right_inv := fun p => Prod.ext (by simp [hv0]) rfl
        contMDiff_toFun := (contMDiffOn_univ.1 (contMDiffOn_complex_mul contMDiff_fst.contMDiffOn
          (hv.comp contMDiff_snd).contMDiffOn)).prodMk contMDiff_snd
        contMDiff_invFun := (contMDiff_complex_div_mul contMDiff_fst
          (hv.comp contMDiff_snd) (fun _ => hv0 _) contMDiff_const).prodMk contMDiff_snd }
    exact ((isLocalDiffeomorph_discPoint p.1).prodMap
      ((Manifold.FlatTorus.isLocalDiffeomorph_proj (d := 2) ∞ p.2).comp _ _
        (Φ.isLocalDiffeomorph _))).comp _ _ (S.isLocalDiffeomorph _)
  have hp {s s' : EuclideanSpace ℝ (Fin 2)} : proj s' = proj s ↔ ∀ i, ∃ m : ℤ, s' i = s i + m := by
    rw [eq_comm, Manifold.FlatTorus.proj_eq_proj_iff]
    simp only [sub_eq_iff_eq_add']
  have hsq (z : ℂ) : (Complex.I * (-z) ^ (2⁻¹ : ℂ)) ^ 2 = z := by
    have h1 : ((-z) ^ (2⁻¹ : ℂ)) ^ 2 = -z := Complex.cpow_nat_inv_pow _ two_ne_zero
    rw [mul_pow, h1, Complex.I_sq]
    ring
  let ρ : Fin 2 → ℂ × EuclideanSpace ℝ (Fin 2) → ℂ :=
    ![fun p => r (proj p.2) * (Complex.I * (-discPoint p.1) ^ (2⁻¹ : ℂ)) *
      Complex.exp (Real.pi * p.2 0 * Complex.I),
        fun p => t (proj p.2) * Complex.exp (Real.pi * p.2 1 * Complex.I)]
  have hpr : Continuous (proj : EuclideanSpace ℝ (Fin 2) → FlatTorus 2) :=
    (Manifold.FlatTorus.contMDiff_proj ∞).continuous
  have hρ : ∀ i, Continuous (ρ i) := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · have h1 : Continuous fun z => (-discPoint z) ^ (2⁻¹ : ℂ) := continuous_iff_continuousAt.2
        fun z => (continuousAt_cpow_const (norm_discPoint_mem z).2).comp
          (f := fun z => -discPoint z)
            isLocalDiffeomorph_discPoint.contMDiff.continuous.neg.continuousAt
      exact ((hr.comp (hpr.comp continuous_snd)).mul (continuous_const.mul
        (h1.comp continuous_fst))).mul (by fun_prop)
    · show Continuous fun p : ℂ × EuclideanSpace ℝ (Fin 2) =>
        t (proj p.2) * Complex.exp (Real.pi * p.2 1 * Complex.I)
      fun_prop
  have he (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
      Complex.exp (Real.pi * x i * Complex.I) ^ 2 = torusPhase (Pi.single i 1) (proj x) := by
    rw [torusPhase_single, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hρ1 : ∀ i p, ρ i p ^ 2 = K.label i (g p) := by
    refine Fin.forall_fin_two.2 ⟨fun p => ?_, fun p => ?_⟩
    · show (r (proj p.2) * (Complex.I * (-discPoint p.1) ^ (2⁻¹ : ℂ)) *
        Complex.exp (Real.pi * p.2 0 * Complex.I)) ^ 2 = K.left (Φ (proj p.2)) *
          (discPoint p.1 * v (Φ (proj p.2)))
      rw [mul_pow, mul_pow, hsq, he, mul_right_comm, (hΦ _).1]
      ring
    · show (t (proj p.2) * Complex.exp (Real.pi * p.2 1 * Complex.I)) ^ 2 = K.right (Φ (proj p.2))
      rw [mul_pow, he, (hΦ _).2]
  have hgU (p) : g p ∈ K.region := by
    have h1 : ‖(g p).1‖ = ‖discPoint p.1‖ := by rw [norm_mul, hv1, mul_one]
    have h2 := Real.add_one_le_exp 1
    show _ < ‖(g p).1‖ ∧ ‖(g p).1‖ < _
    rw [h1, Real.exp_neg]
    refine ⟨(inv_anti₀ (by norm_num) h2).trans_lt ?_,
      (norm_discPoint_mem _).1.2.trans_le (by linarith)⟩
    exact (by norm_num : ((1 : ℝ) + 1)⁻¹ = 1 / 2) ▸ (norm_discPoint_mem _).1.1
  obtain ⟨j, hj, hj1⟩ := exists_isPart_tube (hA := K.isLabelling) (hE := finrank_neck)
    (he := K.isLocalFrameOn) hg hgU hρ hρ1 (fun z s s' m hm => by
      have h1 : proj s' = proj s := hp.2 fun i => ⟨m i, hm i⟩
      refine ⟨by simp only [g, h1], Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
      · show r (proj s') * (Complex.I * (-discPoint z) ^ (2⁻¹ : ℂ)) *
          Complex.exp (Real.pi * s' 0 * Complex.I) = (-1) ^ m 0 * (r (proj s) *
            (Complex.I * (-discPoint z) ^ (2⁻¹ : ℂ)) * Complex.exp (Real.pi * s 0 * Complex.I))
        rw [h1, hm, Complex.ofReal_add, Complex.ofReal_intCast, exp_pi_mul_add_int]
        ring
      · show t (proj s') * Complex.exp (Real.pi * s' 1 * Complex.I) =
          (-1) ^ m 1 * (t (proj s) * Complex.exp (Real.pi * s 1 * Complex.I))
        rw [h1, hm, Complex.ofReal_add, Complex.ofReal_intCast, exp_pi_mul_add_int]
        ring) fun p p' hpp => by
      have h1 : Φ (proj p.2) = Φ (proj p'.2) := congrArg Prod.snd hpp
      have h2 : discPoint p.1 * v (Φ (proj p.2)) = discPoint p'.1 * v (Φ (proj p'.2)) :=
        congrArg Prod.fst hpp
      rw [h1] at h2
      exact ⟨injective_discPoint (mul_right_cancel₀ (hv0 _) h2), hp.1 (Φ.injective h1)⟩
  refine ⟨j, hj, fun x hx hx1 => (hj1 x).1 ?_⟩
  obtain ⟨q, hq⟩ := Φ.surjective (K.base x).2
  obtain ⟨s, rfl⟩ := Manifold.FlatTorus.proj_surjective q
  have h1 : K.plane x / ‖K.plane x‖ = -v (K.base x).2 := hx1
  rw [norm_plane_eq_one hx, Complex.ofReal_one, div_one] at h1
  have h2 : Φ (proj s) = (K.base x).2 := hq
  refine ⟨(0, s), Prod.ext ?_ hq⟩
  show discPoint 0 * v (Φ (proj s)) = K.plane x
  rw [h2, h1, discPoint, OpenPartialHomeomorph.univBall_apply_zero, neg_one_mul]

/-- **Copies of a torus** in a neck give zero. -/
theorem VanishesOnTori.places_eq_zero {n : Counting} (hn : IsInvariant n)
    (h : VanishesOnTori n) {K : SurfaceNeck} (hK : K.complexity = 0) {X : TwistedSpace}
    (hX : X.IsConnected) {k : K.piece → X.toPiece} (hk : Piece.IsPart k)
    {l : List (Place X.toPiece)} (hl : IsSeparated l) (hlk : ∀ p ∈ l, Disjoint p.zeros (range k))
    (m : ℕ) : n X (K.places hk (m + 1) ++ l) = 0 := by
  obtain ⟨o, v, i, hv, hv1, hi, hp, hv'⟩ := K.exists_odd_mul
  obtain ⟨j, hj, hj1⟩ := SurfaceNeck.exists_isPart_graph hK o hv hv1 hi hp
  have hv2 : K.slab.IsAngle fun x => v (K.base x).2 :=
    ⟨(hv.comp (contMDiff_snd.comp SurfaceNeck.contMDiff_base)).contMDiffOn, fun x _ => hv1 _,
      fun g x _ => by rw [SurfaceNeck.base_smul]⟩
  have hv3 : K.slab.IsAngle fun x => conj (v (K.base x).2) :=
    ⟨Complex.conjCLE.contDiff.contMDiff.comp_contMDiffOn hv2.contMDiffOn,
      fun x hx => (RCLike.norm_conj _).trans (hv2.norm_eq_one x hx),
      fun g x hx => congrArg conj (hv2.apply_smul g x hx)⟩
  have hv4 := K.isAngle_slab.mul hv3
  set S := K.slab.map hk
  let F : S.angles := ⟨_, K.isAngle_slab.map hk⟩
  let F₁ : S.angles := ⟨_, hv4.map hk⟩
  let F₂ : S.angles := ⟨_, hv2.map hk⟩
  have hvv (s) : conj (v s) * v s = 1 := by
    rw [Complex.conj_mul', hv1, Complex.ofReal_one, one_pow]
  have hF : F = F₁ * F₂ := by
    refine Subtype.ext (Eq.trans ?_ (Function.extend_mul k _ _ _ _))
    show Function.extend k (fun x => K.plane x / ‖K.plane x‖) 0 = _
    rw [mul_zero]
    refine congrArg (fun f : K.piece → ℂ => Function.extend k f 0) (funext fun x => ?_)
    rw [Pi.mul_apply, Pi.mul_apply, mul_assoc, hvv, mul_one]
  have hlS : S.IsFree l (slotTime (4 * 0)) 1 := fun p hp x hx hxS _ =>
    disjoint_left.1 (hlk p hp) hx (image_subset_range _ _ hxS)
  let L := S.places 1 (List.replicate m F) ++ l
  have hL : IsSeparated L := Slab.isSeparated_places hl (hlS.mono (slotTime_lt (by lia)).le le_rfl)
  have hL' : S.IsFree L (slotTime (4 * 0)) (slotTime (4 * 0 + 1)) :=
    (hlS.mono le_rfl (slotTime_mem _).2.le).places_append (slotTime_lt (by lia))
  have hslot := slot_mem (Nat.lt_succ_self (4 * 0))
  have h1 := hn.places_mul hX F₁ F₂ (List.replicate m F) hl hlS
  have h2 : n X (S.places 0 (F₁ :: List.replicate m F) ++ l) = 0 :=
    h.place_eq_zero hn (E := fun p => p.1 * conj (v p.2)) hv4 hj (fun x hx hx1 => hj1 x hx (by
      rw [← mul_one (K.angle x).1, ← hvv (K.angle x).2, ← mul_assoc, hx1, neg_one_mul])) hX hk
        hslot hL hL'
  have h3 : n X (S.places 0 (F₂ :: List.replicate m F) ++ l) = 0 := by
    rcases hv' with rfl | ⟨e, i, he, rfl, hi, hd⟩
    · have h3 : F₂ * F₂ = F₂ := by
        refine Subtype.ext ((Function.extend_mul k _ _ _ _).symm.trans ?_)
        rw [mul_zero]
        exact congrArg (fun f : K.piece → ℂ => Function.extend k f 0) (funext fun x => mul_one 1)
      have h4 := hn.places_mul hX F₂ F₂ (List.replicate m F) hl hlS
      rw [h3] at h4
      exact left_eq_add.1 h4
    · exact h.place_dualMap_eq_zero hn he hi hd hX hk hv2 hslot hL hL'
  show n X (S.places 0 (F :: List.replicate m F) ++ l) = 0
  nth_rw 1 [hF]
  rw [h1, h2, h3, add_zero]

end FurtherProofs.PropertyP
