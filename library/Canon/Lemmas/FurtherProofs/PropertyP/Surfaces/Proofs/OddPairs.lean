/-
Pairs of maps of closed surfaces to the circle with an odd pairing.
-/
import Canon.Lemmas.Manifold.CircleClassRealisation
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.OddVectors
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.PairingTransfer
import Canon.Lemmas.FurtherProofs.UpsilonSplit.SymplecticAction
import Canon.Lemmas.StableMappingClass.Johnson.RelatorExponent
import Canon.Bridge.Proofs.Surface.DiffeomorphIsotopy
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.ClassLattice

/-!
# Pairs of maps to the circle with an odd pairing

The classes of maps of a closed oriented surface to the circle form the standard symplectic lattice:
the diffeomorphisms induce all its isometries, and the pairing of the maps is a multiple of its
form.  So any two pairs of maps with an odd pairing, of two surfaces of one genus, differ by a
diffeomorphism and by squares.

## Main results

* `FurtherProofs.PropertyP.IsClassLattice.exists_circlePairing_eq_form`
* `FurtherProofs.PropertyP.exists_diffeomorph_sq_mul_eq`
-/

open Set Function Topology Bruschlinsky
open Surface.Johnson (Homology form)
open StableMappingClass.Unimodular (isometries)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.PropertyP

variable {S S' : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [TopologicalSpace S'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] {n : ℕ}

/-- The lattice of classes of a diffeomorphic surface. -/
theorem IsClassLattice.comp {M : Homology n →+ H1 S} (hM : IsClassLattice M)
    (H : S' ≃ₘ⟮𝓡 2, 𝓡 2⟯ S) :
    IsClassLattice ((pullback (H.toHomeomorph : C(S', S))).toAddMonoidHom.comp M) where
  surjective c := by
    obtain ⟨d, hd⟩ := (pullbackEquiv H.toHomeomorph).surjective c
    obtain ⟨v, rfl⟩ := hM.surjective d
    exact ⟨v, hd⟩
  exists_diffeomorph A hA := by
    obtain ⟨Φ, hΦ⟩ := hM.exists_diffeomorph A hA
    refine ⟨(H.trans Φ).trans H.symm, fun v => ?_⟩
    show pullback _ (pullback _ (M v)) = pullback _ (M (A v))
    rw [← hΦ, ← pullback_comp, ← pullback_comp]
    congr 2
    exact ContinuousMap.ext fun x => H.apply_symm_apply _

/-- A map to the circle whose class is that of another one times a square. -/
theorem exists_sq_mul_eq_of_cls {f f' d : C(S, Circle)}
    (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun x => (f x : ℂ))
    (hf' : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun x => (f' x : ℂ))
    (hd : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun x => (d x : ℂ)) (h : cls f' = cls (f * d ^ 2)) :
    ∃ r : S → ℂ, ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ r ∧ ∀ x, r x ^ 2 * f x = f' x := by
  obtain ⟨η, hη⟩ := cls_eq_cls_iff.1 h
  have h2 (x) : (f x * d x ^ 2 : ℂ) * Complex.exp (η x * Complex.I) = f' x := by
    rw [← Circle.coe_exp, ← hη, ← Circle.coe_pow, ← Circle.coe_mul, ← Circle.coe_mul]
    exact congrArg _ (mul_div_cancel _ _)
  have h3 : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1 * p.2 ^ 2 := contDiff_fst.mul (contDiff_snd.pow 2)
  have h4 : ContDiff ℝ ∞ fun p : ℂ × ℝ => p.1 * Complex.exp ((p.2 / 2 : ℝ) * Complex.I) :=
    contDiff_fst.mul ((Complex.ofRealCLM.contDiff.comp (contDiff_snd.div_const 2)).mul
      contDiff_const).cexp
  refine ⟨fun x => d x * Complex.exp ((η x / 2 : ℝ) * Complex.I), h4.contMDiff.comp
    (hd.prodMk_space (contMDiff_of_mul_exp_eq (h3.contMDiff.comp (hf.prodMk_space hd)) hf'
      (fun x => mul_ne_zero (f x).coe_ne_zero (pow_ne_zero 2 (d x).coe_ne_zero)) η.continuous h2)),
    fun x => ?_⟩
  rw [← h2, mul_pow, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

variable [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]

/-- **The pairing is a multiple of the symplectic form.** -/
theorem IsClassLattice.exists_circlePairing_eq_form [PathConnectedSpace S] {M : Homology n →+ H1 S}
    (hM : IsClassLattice M) (o : Manifold.Orientation (𝓡 2) S) :
    ∃ k : ℤ, ∀ {f b : C(S, Circle)}, ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun x => (f x : ℂ)) →
      ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun x => (b x : ℂ)) → ∀ {v w}, cls f = M v → cls b = M w →
      circlePairing o (fun x => (f x : ℂ)) (fun x => b x) = (k * form v w : ℤ) := by
  obtain ⟨P, hP⟩ := exists_circlePairing_eq o
  have h1 (f : C(S, Circle)) (x) : ‖(f x : ℂ)‖ = 1 := (f x).norm_coe
  let B : Homology n →ₗ[ℤ] Homology n →ₗ[ℤ] ℤ := P.compl₁₂ M.toIntLinearMap M.toIntLinearMap
  have hB (v w) : B v w = P (M v) (M w) := rfl
  obtain ⟨k, hk⟩ := StableMappingClass.Unimodular.exists_eq_smul_form_of_finite B (fun v => by
    obtain ⟨d, hd, hdv⟩ := exists_contMDiff_cls_eq (M v)
    have h2 := circlePairing_swap o hd (h1 d) hd (h1 d)
    rw [hP d d hd hd, hdv] at h2
    exact self_eq_neg.1 (by exact_mod_cast h2)) (toFinite {B, -B}) fun A hA => by
      obtain ⟨Φ, hΦ⟩ := hM.exists_diffeomorph A hA
      obtain ⟨ε, hε, h⟩ := exists_sign_circlePairing o isOpen_univ isPreconnected_univ
        (fun s _ => Φ.isLocalDiffeomorph s) Φ.injective.injOn isCompact_univ Subset.rfl
      have h3 (v w) : (B (A v) (A w) : ℝ) = ε * B v w := by
        obtain ⟨f, hf, hfv⟩ := exists_contMDiff_cls_eq (M v)
        obtain ⟨b, hb, hbw⟩ := exists_contMDiff_cls_eq (M w)
        rw [hB, hB, ← hΦ, ← hΦ, ← hfv, ← hbw, ← hP f b hf hb, pullback_cls, pullback_cls,
          ← hP (f.comp (Φ.toHomeomorph : C(S, S))) (b.comp (Φ.toHomeomorph : C(S, S)))
            (hf.comp Φ.contMDiff) (hb.comp Φ.contMDiff)]
        exact h (hf.comp Φ.contMDiff) (h1 _) (hb.comp Φ.contMDiff) (h1 _) hf (h1 f) hb (h1 b)
          (fun s _ => ⟨rfl, rfl⟩) (fun s hs => absurd (mem_univ s) hs)
          fun s hs => absurd ⟨Φ.symm s, mem_univ _, Φ.apply_symm_apply s⟩ hs
      rcases abs_eq (zero_le_one' ℝ) |>.1 hε with rfl | rfl
      · exact .inl (LinearMap.ext₂ fun v w => by exact_mod_cast (h3 v w).trans (one_mul _))
      · exact .inr (LinearMap.ext₂ fun v w => by exact_mod_cast (h3 v w).trans (neg_one_mul _))
  refine ⟨k, fun {f b} hf hb {v w} hfv hbw => ?_⟩
  rw [hP f b hf hb, hfv, hbw, ← hB, hk]
  rfl

/-- Two maps with an odd pairing come from vectors with an odd product. -/
theorem IsClassLattice.exists_odd_form [PathConnectedSpace S] {M : Homology n →+ H1 S}
    (hM : IsClassLattice M) (o : Manifold.Orientation (𝓡 2) S) {f b : C(S, Circle)}
    (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun x => (f x : ℂ))
    (hb : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun x => (b x : ℂ)) {m : ℤ} (hm : Odd m)
    (h : circlePairing o (fun x => (f x : ℂ)) (fun x => b x) = m) :
    ∃ v w, cls f = M v ∧ cls b = M w ∧ Odd (form v w) := by
  obtain ⟨v, hv⟩ := hM.surjective (cls f)
  obtain ⟨w, hw⟩ := hM.surjective (cls b)
  obtain ⟨k, hk⟩ := hM.exists_circlePairing_eq_form o
  rw [hk hf hb hv.symm hw.symm, Int.cast_inj] at h
  exact ⟨v, w, hv.symm, hw.symm, (Int.odd_mul.1 (h ▸ hm)).2⟩

variable [IsManifold (𝓡 2) ∞ S'] [T2Space S'] [CompactSpace S']

/-- **Pairs of maps to the circle with an odd pairing**, on two closed oriented surfaces of one
genus, differ by a diffeomorphism and by squares. -/
theorem exists_diffeomorph_sq_mul_eq (o : Manifold.Orientation (𝓡 2) S)
    (o' : Manifold.Orientation (𝓡 2) S') (hS : Surface.IsOfType S n 0 0)
    (hS' : Surface.IsOfType S' n 0 0) {a b : S → ℂ} {a' b' : S' → ℂ}
    (ha : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ a) (ha1 : ∀ s, ‖a s‖ = 1)
    (hb : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ b) (hb1 : ∀ s, ‖b s‖ = 1)
    (ha' : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ a') (ha1' : ∀ s, ‖a' s‖ = 1)
    (hb' : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ b') (hb1' : ∀ s, ‖b' s‖ = 1) {m m' : ℤ} (hm : Odd m)
    (hm' : Odd m') (h : circlePairing o a b = m) (h' : circlePairing o' a' b' = m') :
    ∃ (Φ : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S') (r t : S → ℂ), ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ r ∧
      ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ t ∧
      ∀ s, r s ^ 2 * a s = a' (Φ s) ∧ t s ^ 2 * b s = b' (Φ s) := by
  have := hS.pathConnectedSpace
  have := hS'.pathConnectedSpace
  have hc {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] {f : X → ℂ}
      (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ f) (hf1 : ∀ s, ‖f s‖ = 1) :
      ∃ γ : C(X, Circle), (fun s => (γ s : ℂ)) = f :=
    ⟨⟨fun s => ⟨f s, mem_sphere_zero_iff_norm.2 (hf1 s)⟩, hf.continuous.subtype_mk _⟩, rfl⟩
  obtain ⟨α, rfl⟩ := hc ha ha1
  obtain ⟨β, rfl⟩ := hc hb hb1
  obtain ⟨α', rfl⟩ := hc ha' ha1'
  obtain ⟨β', rfl⟩ := hc hb' hb1'
  obtain ⟨e⟩ := hS.nonempty_homeomorph_standard
  obtain ⟨e'⟩ := hS'.nonempty_homeomorph_standard
  obtain ⟨H, -⟩ := Canon.exists_diffeomorph_areIsotopic (e.trans e'.symm)
  obtain ⟨M, hM⟩ := exists_isClassLattice o' hS'
  obtain ⟨v, w, hv, hw, hvw⟩ := (hM.comp H).exists_odd_form o ha hb hm h
  obtain ⟨v', w', hv', hw', hvw'⟩ := hM.exists_odd_form o' ha' hb' hm' h'
  obtain ⟨A, hA, ⟨p, hp⟩, q, hq⟩ := exists_isometry_of_odd hvw' hvw
  obtain ⟨Φ, hΦ⟩ := hM.exists_diffeomorph A hA
  have key {f : C(S, Circle)} {f' : C(S', Circle)} {v v' p : Homology n}
      (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun s => (f s : ℂ))
      (hf' : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun s => (f' s : ℂ))
      (hv : cls f = pullback (H.toHomeomorph : C(S, S')) (M v)) (hv' : cls f' = M v')
      (hp : A v' = v + (2 : ℤ) • p) :
      ∃ r : S → ℂ, ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ r ∧ ∀ s, r s ^ 2 * f s = f' (Φ (H s)) := by
    obtain ⟨d, hd, hdp⟩ := exists_contMDiff_cls_eq (pullback (H.toHomeomorph : C(S, S')) (M p))
    refine exists_sq_mul_eq_of_cls (f' := (f'.comp (Φ.toHomeomorph : C(S', S'))).comp
      (H.toHomeomorph : C(S, S'))) hf (hf'.comp (Φ.contMDiff.comp H.contMDiff)) hd ?_
    rw [← pullback_cls, ← pullback_cls, hv', hΦ, hp, map_add, map_zsmul, map_add, map_zsmul,
      pow_two, cls_mul, cls_mul, hv, hdp, two_zsmul]
  obtain ⟨r, hr, hra⟩ := key ha ha' hv hv' hp
  obtain ⟨t, ht, htb⟩ := key hb hb' hw hw' hq
  exact ⟨H.trans Φ, r, t, hr, ht, fun s => ⟨hra s, htb s⟩⟩

end FurtherProofs.PropertyP
