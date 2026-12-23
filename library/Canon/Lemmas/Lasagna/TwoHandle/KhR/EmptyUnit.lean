/-
The value of the empty diagram is not zero unless the empty link has no classes.
-/
import Canon.Lemmas.Lasagna.TwoHandle.KhR.CapValue
import Canon.Lemmas.Lasagna.KoszulSign
import Canon.Lemmas.Manifold.GermExtension

/-!
# The empty diagram is a unit

Inserting the diagram without balls into one of two balls without surface leaves one ball without
surface, which a translation carries to a radial diagram.  So if the value of the diagram without
balls is zero, every class of the empty link is zero.

## Main results

* `Lasagna.Theory.unitClass_ne_zero`.
-/

open scoped Manifold ContDiff DirectSum
open Set Metric Function

noncomputable section

namespace Lasagna

open CapChart (E4)

universe v w

/-- Balls with empty links and no surface, in the open unit ball. -/
def Diagram.ofBalls {ι : Type} [Finite ι] {L : ι → SphereLink}
    (hL : ∀ i, L i = emptySphereLink) (b : ι → Ball (Manifold.Orientation.euclidean 4))
    (hd : Pairwise fun i j => Disjoint (b i).image (b j).image)
    (hin : ∀ i, (b i).image ⊆ Metric.ball (0 : E4) 1) : Diagram L emptySphereLink where
  ball := b
  surface := Surface.empty
  disjoint' := hd
  inter_image' i := by simp [Surface.empty, hL i]
  crosses' i := ⟨by simp [Surface.empty, hL i], fun v hv => by simp [hL i, OrientedFramedLink.empty] at hv,
    by simp [hL i, OrientedFramedLink.empty]⟩
  image_subset' := hin
  carrier_subset' := Set.empty_subset _
  crosses_standard' := ⟨by simp [Surface.empty], fun v hv => hv.elim,
    by simp [OrientedFramedLink.empty]⟩
  boundary_eq' := by simp [Surface.empty, hL]

/-- The centre of the second ball. -/
def sideCentre : E4 := EuclideanSpace.single (0 : Fin 4) (1 / 2 : ℝ)

theorem norm_sideCentre : ‖sideCentre‖ = 1 / 2 := by
  rw [sideCentre, PiLp.norm_single]
  norm_num

theorem affine_subset_ball {c : E4} (hc : ‖c‖ ≤ 1 / 2) :
    (Ball.affine c (1 / 4) (by norm_num)).image ⊆ ball 0 1 := by
  rintro _ ⟨p, hp, rfl⟩
  rw [mem_ball_zero_iff]
  show ‖c + (1 / 4 : ℝ) • p‖ < 1
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  linarith [mem_closedBall_zero_iff.1 hp]

theorem disjoint_affine :
    Disjoint (Ball.affine (-sideCentre) (1 / 4) (by norm_num)).image
      (Ball.affine sideCentre (1 / 4) (by norm_num)).image := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
  have e' : sideCentre + (1 / 4 : ℝ) • q = -sideCentre + (1 / 4 : ℝ) • p := e
  have h : (2 : ℝ) • sideCentre = (1 / 4 : ℝ) • (p - q) := by
    rw [smul_sub, two_smul, eq_sub_iff_add_eq, add_assoc, e', add_neg_cancel_left]
  have hn := congrArg norm h
  rw [norm_smul, norm_smul, norm_sideCentre] at hn
  norm_num at hn
  linarith [norm_sub_le p q, mem_closedBall_zero_iff.1 hp, mem_closedBall_zero_iff.1 hq]

/-- A diffeomorphism supported in the open unit ball carries the second ball to the middle. -/
theorem exists_recentre :
    ∃ f : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4, f '' closedBall 0 1 = closedBall 0 1 ∧
      (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) f ∧
      (∀ p ∈ sphere (0 : E4) 1, f p = p) ∧
      ∀ p ∈ closedBall (0 : E4) 1, f (sideCentre + (1 / 4 : ℝ) • p) = (1 / 4 : ℝ) • p := by
  obtain ⟨Θ, τ, hΘ, -, -, -, -, hτ, -, hag⟩ :=
    Manifold.exists_supportedFamily_extending_keeping (V := ∅)
      (isCompact_closedBall sideCentre (1 / 4 : ℝ)) isOpen_univ (subset_univ _)
      (f := fun s y => y - s • sideCentre)
      ((contDiff_snd.sub (contDiff_fst.smul contDiff_const)).contDiffOn)
      (fun y _ => by simp) (isOpen_ball (x := (0 : E4)) (ε := 1)) isOpen_empty
      (fun s y hy => hy.1.elim) (fun s _ a _ b _ h => sub_left_inj.1 h)
      (fun s _ y _ => by
        rw [fderiv_sub_const, fderiv_fun_id]
        exact bijective_id)
      fun s hs y hy => Or.inl (by
        rw [mem_ball_zero_iff, show y - s • sideCentre =
          (y - sideCentre) + (1 - s) • sideCentre by module]
        refine (norm_add_le _ _).trans_lt ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hs.2), norm_sideCentre]
        linarith [mem_closedBall_iff_norm.1 hy, hs.1])
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  let f : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4 :=
    { toFun := Θ 1
      invFun := Θ' 1
      left_inv := fun x => (hinv 1 x).1
      right_inv := fun x => (hinv 1 x).2
      contMDiff_toFun := contMDiff_iff_contDiff.2 (hΘ.contDiff 1)
      contMDiff_invFun := contMDiff_iff_contDiff.2 (hΘ'.contDiff 1) }
  have hout : ∀ x : E4, x ∉ ball (0 : E4) 1 → f x = x := fun x hx => hΘ.eq_of_notMem 1 hx
  refine ⟨f, ?_, ?_, fun p hp => hout p fun h => ?_, fun p hp => ?_⟩
  · refine subset_antisymm ?_ fun x hx => ⟨f.symm x, ?_, f.apply_symm_apply x⟩
    · rintro _ ⟨x, hx, rfl⟩
      by_contra hne
      have h := hout (f x) fun h => hne (ball_subset_closedBall h)
      exact hne (by rw [f.injective h]; exact hx)
    · by_contra hne
      have h := hout (f.symm x) fun h => hne (ball_subset_closedBall h)
      rw [f.apply_symm_apply] at h
      exact hne (h ▸ hx)
  · exact Manifold.Orientation.preserves_diffeomorph_of_eq_off (by simp) _ f
      (D := univ) (C := closedBall 0 1) isPreconnected_univ isClosed_closedBall (subset_univ _)
      (fun x hx => hout x fun h => hx (ball_subset_closedBall h))
      (x₀ := EuclideanSpace.single (0 : Fin 4) (2 : ℝ)) (mem_univ _) (by simp)
  · rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hp] at h
    exact lt_irrefl _ h
  · show Θ 1 _ = _
    rw [hag.self_of_nhdsSet _ (mem_closedBall_iff_norm.2 ?_) 1, hτ]
    · module
    · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      linarith [mem_closedBall_zero_iff.1 hp]

namespace Theory

variable {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N)

/-- **The empty diagram is a unit.** -/
theorem unitClass_ne_zero {p : ℤ × ℤ} {x : A.space emptySphereLink p} (hx : x ≠ 0) :
    A.unitClass ≠ 0 := by
  intro h0
  let := sumOrder Empty Unit
  let := optionOrder Unit
  have : Subsingleton (Empty ⊕ Unit) := (Equiv.emptySum Empty Unit).subsingleton
  refine hx ?_
  have hZ : A.evaluate Diagram.noBalls (fun e : Empty => e.elim) (fun e => e.elim) = 0 :=
    (map_eq_zero_iff _ (DirectSum.of_injective (β := fun q => A.space emptySphereLink q) _)).1 h0
  let bd : Option Unit → Ball (Manifold.Orientation.euclidean 4) := fun i =>
    i.elim (Ball.affine (-sideCentre) (1 / 4) (by norm_num))
      fun _ => Ball.affine sideCentre (1 / 4) (by norm_num)
  let D₂ : Diagram (fun i : Option Unit => i.elim emptySphereLink fun _ => emptySphereLink)
      emptySphereLink :=
    Diagram.ofBalls (fun i => by cases i <;> rfl) bd
      (fun i j hij => by
        rcases i with - | ⟨⟩ <;> rcases j with - | ⟨⟩
        · exact absurd rfl hij
        · exact disjoint_affine
        · exact disjoint_affine.symm
        · exact absurd rfl hij)
      (fun i => by
        rcases i with - | ⟨⟩
        · exact affine_subset_ball (by rw [norm_neg, norm_sideCentre])
        · exact affine_subset_ball norm_sideCentre.le)
  let D : Diagram (Sum.elim (fun e : Empty => (e.elim : SphereLink)) fun _ : Unit => emptySphereLink)
      emptySphereLink :=
    Diagram.ofBalls (fun i => by rcases i with ⟨⟨⟩⟩ | ⟨⟩; rfl)
      (fun _ => Ball.affine sideCentre (1 / 4) (by norm_num))
      (fun i j hij => absurd (by rcases i with ⟨⟨⟩⟩ | ⟨⟩; rcases j with ⟨⟨⟩⟩ | ⟨⟩; rfl) hij)
      fun _ => affine_subset_ball norm_sideCentre.le
  let D' : Diagram (fun _ : Unit => emptySphereLink) emptySphereLink :=
    Diagram.ofBalls (fun _ => rfl) (fun _ => Ball.affine 0 (1 / 4) (by norm_num))
      (fun i j hij => absurd (Subsingleton.elim i j) hij)
      fun _ => affine_subset_ball (by norm_num)
  have hrad : D'.IsRadial := ⟨1 / 4, by norm_num, by norm_num,
    fun q _ => zero_add _, by simp [D', Diagram.ofBalls, Surface.empty],
    by simp [D', Diagram.ofBalls, Surface.empty, OrientedFramedLink.empty]⟩
  have hins : IsInsertion Diagram.noBalls D₂.ball D₂.surface D.ball D.surface :=
    ⟨fun e => e.elim, fun _ _ _ => rfl,
      by simp [D, D₂, Diagram.ofBalls, Surface.empty, Diagram.noBalls],
      by simp [D, D₂, Diagram.ofBalls, Surface.empty, Diagram.noBalls],
      by simp [D, D₂, Diagram.ofBalls, Surface.empty, Diagram.noBalls]⟩
  have hcomp := A.evaluate_comp' Diagram.noBalls D₂ D hins (fun e : Empty => e.elim)
    (fun _ : Unit => p) (fun e => e.elim) fun _ => x
  rw [(A.evaluate D₂ _).map_coord_zero none hZ, map_zero] at hcomp
  obtain ⟨f, hfb, hfo, hfs, hfc⟩ := exists_recentre
  let e : Empty ⊕ Unit ≃ Unit := Equiv.emptySum Empty Unit
  have hnat := A.evaluate_natural' D D' f e (fun _ => Diffeomorph.refl _ _ ∞)
    (Diffeomorph.refl _ _ ∞)
    ⟨by simp [D, D', Diagram.ofBalls, Surface.empty],
      by simp [D, D', Diagram.ofBalls, Surface.empty],
      by simp [D, D', Diagram.ofBalls, Surface.empty],
      fun i => by
        show f '' ((fun q => sideCentre + (1 / 4 : ℝ) • q) '' closedBall 0 1) =
          (fun q => (0 : E4) + (1 / 4 : ℝ) • q) '' closedBall 0 1
        rw [← image_comp]
        exact image_congr fun q hq => (hfc q hq).trans (zero_add _).symm,
      fun i q => (hfc q (sphere_subset_closedBall q.2)).trans (zero_add _).symm,
      fun _ => Manifold.Orientation.preserves_diffeomorph_refl _,
      fun i => by
        rcases i with ⟨⟨⟩⟩ | ⟨⟩
        simp [OrientedFramedLink.IsMappedTo, Diffeomorph.coe_refl, tangentMap_id]⟩
    hfo hfb (fun q => hfs q q.2) (Manifold.Orientation.preserves_diffeomorph_refl _)
    (by simp [OrientedFramedLink.IsMappedTo, Diffeomorph.coe_refl, tangentMap_id])
    (Sum.elim (fun e : Empty => e.elim) fun _ : Unit => p) (fun _ => p)
    (fun i => match i with
      | .inl j => j.elim
      | .inr _ => x) (fun _ => x)
    fun i => by
      rcases i with ⟨⟨⟩⟩ | ⟨⟩
      exact congrArg _ (A.transport_refl' _ _ _ _ _).symm
  rw [A.evaluate_radial' D' hrad, koszulSign_of_subsingleton, Units.val_one, one_smul] at hnat
  erw [A.transport_refl'] at hnat
  have h2 := hnat.trans ((congrArg _ (congrArg (A.evaluate D _)
    (funext fun i => by rcases i with ⟨⟨⟩⟩ | ⟨⟩; rfl))).trans hcomp)
  exact (map_eq_zero_iff _ (DirectSum.of_injective (β := fun q => A.space emptySphereLink q) _)).1 h2

end Theory

end Lasagna

end
