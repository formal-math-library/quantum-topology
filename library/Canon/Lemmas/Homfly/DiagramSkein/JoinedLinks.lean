/-
Links that are joined by families of links over an open subset of the plane.
-/
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Diagram.PlaneIsotopyLink
import Canon.Lemmas.Diagram.PlaneLift
import Canon.Lemmas.Diagram.PlaneProjectionEq
import Canon.Lemmas.Homfly.DiagramSkein.Basic
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.Reparam

/-!
# Links that are joined over a region of the plane

Two links are joined over a subset `U` of the plane if a smooth family of links over `U` leads from
one to the other.

## Main definitions and results

* `Homfly.JoinedOver U K K'`: the links are joined over `U`; this is an equivalence relation between
  the links over `U`.
* `Homfly.JoinedOver.of_isProjectionOf`: links with the same diagram are joined.
* `Homfly.JoinedOver.reparam`: a reparametrised link is joined to the link.
* `Homfly.IsotopicIn.exists_joinedOver`: isotopies of diagrams in `U` lift to the links over them.
-/

open Diagram Set
open scoped ContDiff Manifold

noncomputable section

namespace Homfly

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {U : Set R2} {n : ℕ} {K K' K'' : Knot.Link (𝓡 3) R3 n}

/-- A smooth family of links over `U` leads from `K` to `K'`. -/
def JoinedOver (U : Set R2) (K K' : Knot.Link (𝓡 3) R3 n) : Prop :=
  ∃ G : ℝ → Knot.Link (𝓡 3) R3 n, (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 i p.2) ∧
    (∀ u i t, vertProj (G u i t) ∈ U) ∧ G 0 = K ∧ G 1 = K'

namespace JoinedOver

/-- A link over `U` is joined to itself. -/
theorem refl (h : ∀ i t, vertProj (K i t) ∈ U) : JoinedOver U K K :=
  ⟨fun _ => K, fun i => (K.contDiff i).comp contDiff_snd, fun _ => h, rfl, rfl⟩

/-- Joined links are joined the other way round. -/
theorem symm (h : JoinedOver U K K') : JoinedOver U K' K := by
  obtain ⟨G, hG, hin, h0, h1⟩ := h
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - p.1, p.2) :=
    (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  exact ⟨fun u => G (1 - u), fun i => (hG i).comp h2, fun u => hin _, by simpa using h1,
    by simpa using h0⟩

/-- Families of links can be run one after the other. -/
theorem trans (h : JoinedOver U K K') (h' : JoinedOver U K' K'') : JoinedOver U K K'' := by
  obtain ⟨G, hG, hin, h0, h1⟩ := h
  obtain ⟨H, hH, hin', h0', h1'⟩ := h'
  let a : ℝ → ℝ := fun u => Real.smoothTransition (2 * u)
  let b : ℝ → ℝ := fun u => Real.smoothTransition (2 * u - 1)
  have ha : ∀ u, 1 / 2 ≤ u → a u = 1 := fun u hu =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hb : ∀ u, u ≤ 1 / 2 → b u = 0 := fun u hu =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hac : ContDiff ℝ ∞ a := Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hbc : ContDiff ℝ ∞ b := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)
  refine ⟨fun u => if u ≤ 1 / 2 then G (a u) else H (b u), fun i => ?_, fun u i t => ?_, ?_, ?_⟩
  · have e : (fun p : ℝ × ℝ => (if p.1 ≤ 1 / 2 then G (a p.1) else H (b p.1)) i p.2) =
        fun p => G (a p.1) i p.2 + H (b p.1) i p.2 - K' i p.2 := funext fun p => by
      by_cases hp : p.1 ≤ 1 / 2
      · rw [if_pos hp, hb _ hp, h0', add_sub_cancel_right]
      · rw [if_neg hp, ha _ (not_le.1 hp).le, h1, add_sub_cancel_left]
    rw [e]
    exact (((hG i).comp ((hac.comp contDiff_fst).prodMk contDiff_snd)).add
      ((hH i).comp ((hbc.comp contDiff_fst).prodMk contDiff_snd))).sub
        ((K'.contDiff i).comp contDiff_snd)
  · beta_reduce
    split_ifs
    · exact hin _ i t
    · exact hin' _ i t
  · simp [a, h0]
  · have h2 : ¬ (1 : ℝ) ≤ 1 / 2 := by norm_num
    have h3 : b 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    simp only [h2, if_false, h3, h1']

/-- **Links with the same diagram are joined**: the heights change. -/
theorem of_isProjectionOf {D : PlaneDiagram n} (hD : ∀ i t, D i t ∈ U) (h : D.IsProjectionOf K)
    (h' : D.IsProjectionOf K') : JoinedOver U K K' := by
  have hz : ∀ (L : Knot.Link (𝓡 3) R3 n) i, ContDiff ℝ ∞ fun t => L i t 2 := fun L i =>
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp (L.contDiff i)
  let a : ℝ → ℝ := Real.smoothTransition
  have ha0 : ∀ u, 0 ≤ a u := Real.smoothTransition.nonneg
  have ha1 : ∀ u, 0 ≤ 1 - a u := fun u => sub_nonneg.2 (Real.smoothTransition.le_one u)
  have key : ∀ u, ∃ L : Knot.Link (𝓡 3) R3 n, D.IsProjectionOf L ∧
      ∀ i t, L i t 2 = (1 - a u) * K i t 2 + a u * K' i t 2 := fun u => by
    refine D.exists_isProjectionOf_of_height _
      (fun i => (contDiff_const.mul (hz K i)).add (contDiff_const.mul (hz K' i)))
      (fun i t => by simp only [K.periodic i t, K'.periodic i t]) fun i j s t e hne => ?_
    have h1 := h.2 i j s t e hne
    have h2 := h'.2 i j s t e hne
    refine ⟨fun ho => ?_, fun hlt => ?_⟩
    · have h3 := h1.1 ho
      have h4 := h2.1 ho
      rcases (ha0 u).eq_or_lt with h5 | h5
      · rw [← h5]
        linarith
      · nlinarith [mul_nonneg (ha1 u) (sub_nonneg.2 h3.le)]
    · by_contra ho
      have h3 := not_lt.1 fun h5 => ho (h1.2 h5)
      have h4 := not_lt.1 fun h5 => ho (h2.2 h5)
      nlinarith [mul_nonneg (ha1 u) (sub_nonneg.2 h3), mul_nonneg (ha0 u) (sub_nonneg.2 h4)]
  choose G hG hGz using key
  have hG0 : ∀ u i t, G u i t 0 = D i t 0 := fun u i t => by
    rw [(hG u).1 i t]; rfl
  have hG1 : ∀ u i t, G u i t 1 = D i t 1 := fun u i t => by
    rw [(hG u).1 i t]; rfl
  have hend : ∀ u (L : Knot.Link (𝓡 3) R3 n), D.IsProjectionOf L →
      (∀ i t, L i t 2 = (1 - a u) * K i t 2 + a u * K' i t 2) → G u = L := fun u L hL hLz =>
    Knot.Link.ext fun i t => eq_of_vertProj_eq_of_apply_two_eq
      (((hG u).1 i t).symm.trans (hL.1 i t)) ((hGz u i t).trans (hLz i t).symm)
  refine ⟨G, fun i => contDiff_euclidean.2 fun k => ?_, fun u i t => (hG u).1 i t ▸ hD i t,
    hend 0 K h fun i t => by simp [a], hend 1 K' h' fun i t => by simp [a]⟩
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => a p.1 := Real.smoothTransition.contDiff.comp contDiff_fst
  fin_cases k
  · simp only [Fin.zero_eta, hG0]
    exact (contDiff_euclidean.1 (D.contDiff i) 0).comp contDiff_snd
  · simp only [Fin.mk_one, hG1]
    exact (contDiff_euclidean.1 (D.contDiff i) 1).comp contDiff_snd
  · simp only [Fin.reduceFinMk, hGz]
    exact ((contDiff_const.sub h1).mul ((hz K i).comp contDiff_snd)).add
      (h1.mul ((hz K' i).comp contDiff_snd))

/-- **A reparametrised link is joined to the link**: the parameters change. -/
theorem reparam (h : ∀ i t, vertProj (K i t) ∈ U) {φ : Fin n → ℝ → ℝ}
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hpos : ∀ i t, 0 < deriv (φ i) t)
    (hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi)
    (e : ∀ i t, K' i t = K i (φ i t)) : JoinedOver U K K' := by
  let a : ℝ → ℝ := Real.smoothTransition
  have ha0 : ∀ u, 0 ≤ a u := Real.smoothTransition.nonneg
  have ha1 : ∀ u, 0 ≤ 1 - a u := fun u => sub_nonneg.2 (Real.smoothTransition.le_one u)
  have hd : ∀ u i t, HasDerivAt (fun t => (1 - a u) * t + a u * φ i t)
      ((1 - a u) * 1 + a u * deriv (φ i) t) t := fun u i t =>
    ((hasDerivAt_id t).const_mul _).add
      (((hφ i).differentiable (by simp) t).hasDerivAt.const_mul _)
  refine ⟨fun u => K.reparam (fun i t => (1 - a u) * t + a u * φ i t)
    (fun i => (contDiff_const.mul contDiff_id).add (contDiff_const.mul (hφ i))) (fun i t => ?_)
    (fun i t => by rw [hper]; ring), fun i => ?_, fun u i t => h i _, ?_, ?_⟩
  · rw [(hd u i t).deriv]
    rcases (ha0 u).eq_or_lt with h5 | h5
    · rw [← h5]
      norm_num
    · nlinarith [mul_pos h5 (hpos i t), ha1 u]
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => a p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    exact (K.contDiff i).comp (((contDiff_const.sub h1).mul contDiff_snd).add
      (h1.mul ((hφ i).comp contDiff_snd)))
  · exact Knot.Link.ext fun i t => by simp [a]
  · exact Knot.Link.ext fun i t => by simp [a, e]

/-- Joined links can be renumbered. -/
theorem reindex (h : JoinedOver U K K') (σ : Equiv.Perm (Fin n)) :
    JoinedOver U (K.reindex σ) (K'.reindex σ) := by
  obtain ⟨G, hG, hin, rfl, rfl⟩ := h
  exact ⟨fun u => (G u).reindex σ, fun i => hG (σ i), fun u i => hin u (σ i), rfl, rfl⟩

end JoinedOver

/-- **An isotopy of diagrams in `U` lifts to the links over them.** -/
theorem IsotopicIn.exists_joinedOver {D D' : PlaneDiagram n} (h : IsotopicIn U D D')
    (hD : ∀ i t, D i t ∈ U) (hK : D.IsProjectionOf K) :
    ∃ (σ : Equiv.Perm (Fin n)) (K' : Knot.Link (𝓡 3) R3 n), D'.IsProjectionOf K' ∧
      JoinedOver U (K.reindex σ) K' := by
  obtain ⟨ψ, σ, φ, hψ, hψ0, hψU, hφ, h⟩ := h
  have hmem : ∀ u, ∀ p ∈ U, ψ u p ∈ U := fun u p hp => by
    by_contra h1
    have h2 : ψ u p = p := (ψ u).injective (hψU u _ h1)
    exact h1 (h2.symm ▸ hp)
  have hKU : ∀ i t, vertProj (K i t) ∈ U := fun i t => hK.1 i t ▸ hD i t
  have hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi := fun i => (hφ i).2.1
  let M := (K.reindex σ).reparam φ (fun i => (hφ i).1) (fun i => (hφ i).2.2) hper
  have hjoint : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => liftPlane (ψ p.1) (M i p.2) := fun i =>
    contDiff_liftPlane_family (ψ := fun u => ⇑(ψ u)) hψ (M.contDiff i)
  let G : ℝ → Knot.Link (𝓡 3) R3 n := fun u =>
    Knot.Link.ofContDiff (fun i t => liftPlane (ψ u) (M i t))
      (fun i => (hjoint i).comp (contDiff_const.prodMk contDiff_id))
      (fun i t => congrArg (liftPlane (ψ u)) (M.periodic i t))
      (fun i t => deriv_liftPlane_comp_ne_zero (ψ u).contDiff (injective_fderiv_diffeomorph (ψ u))
        (M.contDiff i) t (M.deriv_ne_zero i t))
      fun i j s t e => M.injective (eq_of_vertProj_eq_of_height_eq ((ψ u).injective (by
        have h1 := congrArg vertProj e
        rwa [vertProj_liftPlane, vertProj_liftPlane] at h1)) (by
        have h1 := congrArg (fun p : R3 => p 2) e
        simpa only [liftPlane_apply_two] using h1))
  have hG : ∀ u i t, G u i t = liftPlane (ψ u) (K (σ i) (φ i t)) := fun _ _ _ => rfl
  refine ⟨σ, G 1, ⟨fun i t => ?_, fun i j s t e hne => ?_⟩,
    (JoinedOver.reparam (K' := M) (fun i => hKU (σ i)) (fun i => (hφ i).1) (fun i => (hφ i).2.2)
      hper fun _ _ => rfl).trans ⟨G, hjoint, fun u i t => ?_, Knot.Link.ext fun i t => ?_, rfl⟩⟩
  · rw [hG, vertProj_liftPlane, ← hK.1, (h i t).1]
  · rw [hG, hG, liftPlane_apply_two, liftPlane_apply_two, ← (h i s).2]
    rw [← (h i s).1, ← (h j t).1] at e
    refine hK.2 _ _ _ _ ((ψ 1).injective e) fun ⟨hij, k, hk⟩ => hne ?_
    obtain rfl := σ.injective hij
    refine ⟨rfl, k, ?_⟩
    have h1 : φ i s = φ i (t + k * (2 * Real.pi)) := by
      rw [Knot.Link.add_int_mul_two_pi_of_add_two_pi (hper i)]
      linarith
    linarith [(strictMono_of_deriv_pos (hφ i).2.2).injective h1]
  · rw [hG, vertProj_liftPlane]
    exact hmem u _ (hKU _ _)
  · rw [hG, show (ψ 0 : R2 → R2) = id from funext hψ0]
    exact liftPlane_id _

end Homfly
