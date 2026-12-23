/-
The resolutions of a singular long knot as the crossing changes of one generic diagram.
-/
import Canon.Lemmas.GaussDiagram.Formula.DiagramCode
import Canon.Lemmas.GaussDiagram.Formula.LongIsotopy
import Canon.Lemmas.GaussDiagram.Formula.RegularShear
import Canon.Lemmas.GaussDiagram.Formula.SmallPerturbation
import Canon.Lemmas.GaussDiagram.Goussarov.Drawing

/-!
# Resolutions are crossing changes

A shear puts a singular long knot in general position, and its double points become crossings of
the shadow.  A resolution is then isotopic to the long knots with this shadow whose height is
changed a little near the double points, so the Gauss diagrams of all resolutions are those of
one family of arrows with the arrows of the double points switched.

## Main results

* `Knot.SingularLongKnot.IsUnfolding.exists_switch_family`: the case of a regular shadow.
* `Knot.SingularLongKnot.exists_switch_family`: the resolutions of any singular long knot.
-/

open Set Filter Topology
open scoped ContDiff
open Diagram (vertProj vertProjL planeDet)

noncomputable section

namespace Knot.SingularLongKnot

variable {k : ℕ} {K : SingularLongKnot k} {F : (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The velocity of the shadow of a singular long knot is the projection of the velocity. -/
theorem deriv_vertProj_eq (K : SingularLongKnot k) (t : ℝ) :
    deriv (fun x => vertProj (K.toFun x)) t = vertProj (deriv K.toFun t) :=
  (vertProjL.hasFDerivAt.comp_hasDerivAt t
    (K.contDiff'.differentiable (by simp) t).hasDerivAt).deriv

/-- The singular long knot moved by a shear along a horizontal vector. -/
def shear (K : SingularLongKnot k) (w : EuclideanSpace ℝ (Fin 3)) (hw : w 2 = 0) :
    SingularLongKnot k where
  toFun t := RegularProjection.shear w 1 (K.toFun t)
  branch := K.branch
  contDiff' := (RegularProjection.shear w 1).contDiff.comp K.contDiff'
  deriv_ne_zero' t := by
    rw [RegularProjection.deriv_shear_comp w 1 (K.contDiff'.differentiable (by simp) t)]
    exact fun h =>
      K.deriv_ne_zero' t (RegularProjection.shear_injective hw 1 (h.trans (map_zero _).symm))
  eq_iff' s t := (RegularProjection.shear_injective hw 1).eq_iff.trans (K.eq_iff' s t)
  branch_injective' := K.branch_injective'
  branch_lt' := K.branch_lt'
  branch_strictMono' := K.branch_strictMono'
  transversal' j := by
    rw [RegularProjection.deriv_shear_comp w 1 (K.contDiff'.differentiable (by simp) _),
      RegularProjection.deriv_shear_comp w 1 (K.contDiff'.differentiable (by simp) _)]
    rw [LinearIndependent.pair_iff]
    intro a b hab
    rw [← map_smul, ← map_smul, ← map_add] at hab
    exact LinearIndependent.pair_iff.1 (K.transversal' j) a b
      (RegularProjection.shear_injective hw 1 (hab.trans (map_zero _).symm))
  eq_line' := by
    obtain ⟨R, hR⟩ := K.eq_line'
    exact ⟨R, fun t ht => by rw [hR t ht, shear_line]⟩

/-- Unfoldings are sheared into unfoldings. -/
theorem IsUnfolding.shear (hF : K.IsUnfolding F) (w : EuclideanSpace ℝ (Fin 3)) (hw : w 2 = 0) :
    (K.shear w hw).IsUnfolding fun u t => RegularProjection.shear w 1 (F u t) := by
  obtain ⟨hs, h0, hd, ⟨R, hR⟩, heq, hpos⟩ := hF
  have hdiff : ∀ u t, DifferentiableAt ℝ (F u) t := fun u t =>
    (hs.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) t
  refine ⟨(RegularProjection.shear w 1).contDiff.comp hs, fun t => congrArg _ (h0 t),
    fun u t => ?_, ⟨R, fun u t ht => by simp only [hR u t ht, shear_line]⟩,
    fun u s t => (RegularProjection.shear_injective hw 1).eq_iff.trans (heq u s t),
    fun u j hu => ?_⟩
  · rw [RegularProjection.deriv_shear_comp w 1 (hdiff u t)]
    exact fun h => hd u t (RegularProjection.shear_injective hw 1 (h.trans (map_zero _).symm))
  · have hu' : ∀ b, DifferentiableAt ℝ (fun a => F (Function.update u j a) (K.branch j b)) 0 :=
      fun b => (hs.comp (((contDiff_update (k := ∞) u j)).prodMk contDiff_const)).differentiable
        (by simp) _
    simp only [SingularLongKnot.shear]
    rw [RegularProjection.deriv_shear_comp w 1 (hdiff u _),
      RegularProjection.deriv_shear_comp w 1 (hdiff u _),
      RegularProjection.deriv_shear_comp w 1 (hu' true),
      RegularProjection.deriv_shear_comp w 1 (hu' false), ← map_sub, tripleProduct_shear hw]
    exact hpos u j hu

/-- A member of an unfolding with no vanishing coordinate, as a long knot. -/
def IsUnfolding.knot (hF : K.IsUnfolding F) (u : Fin k → ℝ) (hu : ∀ j, u j ≠ 0) : LongKnot where
  toFun := F u
  contDiff' := hF.1.comp (contDiff_const.prodMk contDiff_id)
  deriv_ne_zero' := hF.2.2.1 u
  injective' s t h :=
    ((hF.2.2.2.2.1 u s t).1 h).resolve_right fun ⟨j, _, hj, _⟩ => hu j hj
  eq_line' := let ⟨R, hR⟩ := hF.2.2.2.1; ⟨R, hR u⟩

/-- Scaling the parameters of an unfolding by a positive factor gives an isotopic long knot. -/
theorem IsUnfolding.isotopic_smul (hF : K.IsUnfolding F) {u : Fin k → ℝ} (hu : ∀ j, u j ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    (hF.knot u hu).Isotopic (hF.knot (δ • u) fun j => mul_ne_zero hδ.ne' (hu j)) := by
  let c : ℝ → ℝ := fun x => 1 + (δ - 1) * Real.smoothTransition x
  have hc : ∀ x, 0 < c x := fun x => by
    have h1 := Real.smoothTransition.nonneg x
    have h2 := Real.smoothTransition.le_one x
    simp only [c]
    rcases eq_or_lt_of_le h2 with h | h
    · rw [h]; linarith
    · nlinarith [mul_nonneg hδ.le h1]
  refine ⟨fun x => hF.knot (c x • u) fun j => mul_ne_zero (hc x).ne' (hu j), ?_, ?_, ?_, ?_⟩
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 • u :=
      ((contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)).comp
        contDiff_fst).smul contDiff_const
    exact hF.1.comp (h1.prodMk contDiff_snd)
  · obtain ⟨R, hR⟩ := hF.2.2.2.1
    exact ⟨R, fun x => hR _⟩
  · exact LongKnot.ext fun t => by simp [IsUnfolding.knot, c, Real.smoothTransition.zero]
  · exact LongKnot.ext fun t => by simp [IsUnfolding.knot, c, Real.smoothTransition.one]

/-- The derivative along a direction of an unfolding, at a double point, of the difference of the
two branches is the component in that double point times the velocity of its separation. -/
theorem IsUnfolding.deriv_sub_branch (hF : K.IsUnfolding F) (v : Fin k → ℝ) (j : Fin k) :
    deriv (fun x : ℝ => F (x • v) (K.branch j true)) 0 -
        deriv (fun x : ℝ => F (x • v) (K.branch j false)) 0 =
      v j • (deriv (fun a => F (Function.update 0 j a) (K.branch j true)) 0 -
        deriv (fun a => F (Function.update 0 j a) (K.branch j false)) 0) := by
  classical
  let g : (Fin k → ℝ) → EuclideanSpace ℝ (Fin 3) :=
    fun u => F u (K.branch j true) - F u (K.branch j false)
  have hb : ∀ b, ContDiff ℝ ∞ fun u => F u (K.branch j b) := fun b =>
    hF.1.comp (contDiff_id.prodMk contDiff_const)
  have hg : HasFDerivAt g (fderiv ℝ g 0) 0 :=
    (((hb true).sub (hb false)).differentiable (by simp) 0).hasFDerivAt
  have key : ∀ w : Fin k → ℝ, deriv (fun x : ℝ => F (x • w) (K.branch j true)) 0 -
      deriv (fun x : ℝ => F (x • w) (K.branch j false)) 0 = fderiv ℝ g 0 w := by
    intro w
    have hd : ∀ b, DifferentiableAt ℝ (fun x : ℝ => F (x • w) (K.branch j b)) 0 := fun b =>
      ((hb b).comp (contDiff_id.smul contDiff_const)).differentiable (by simp) 0
    have h1 : HasDerivAt (fun x : ℝ => x • w) w 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
    exact ((hd true).hasDerivAt.sub (hd false).hasDerivAt).unique
      (hg.comp_hasDerivAt_of_eq 0 h1 (by simp))
  have hzero : ∀ w : Fin k → ℝ, w j = 0 → fderiv ℝ g 0 w = 0 := by
    intro w hw
    rw [← key w]
    have : (fun x : ℝ => F (x • w) (K.branch j true)) =
        fun x : ℝ => F (x • w) (K.branch j false) :=
      funext fun x => (hF.2.2.2.2.1 _ _ _).2 (Or.inr ⟨j, true, by simp [hw], rfl, rfl⟩)
    rw [this, sub_self]
  have hsingle : (fun a : ℝ => Function.update (0 : Fin k → ℝ) j a) =
      fun a : ℝ => a • Pi.single j (1 : ℝ) := by
    funext a i
    by_cases hi : i = j
    · subst hi; simp
    · simp [hi]
  have h1 : deriv (fun a => F (Function.update 0 j a) (K.branch j true)) 0 -
      deriv (fun a => F (Function.update 0 j a) (K.branch j false)) 0 =
      fderiv ℝ g 0 (Pi.single j 1) := by
    rw [← key]
    simp only [congrFun hsingle]
  rw [key v, h1, ← map_smul, ← sub_eq_zero, ← map_sub]
  exact hzero _ (by simp)

/-- The signs of a resolution as the coordinates of a corner. -/
def corner (ε : Fin k → Bool) (j : Fin k) : ℝ := if ε j then 1 else -1

/-- **The resolutions of a singular long knot with regular shadow.**  They are isotopic to long
knots whose Gauss diagrams come from one family of arrows, positive at the double points, by
switching, for each resolution, the arrows of its negative double points. -/
theorem IsUnfolding.exists_switch_family (hF : K.IsUnfolding F)
    (hd : ∀ t, vertProj (deriv K.toFun t) ≠ 0)
    (htr : ∀ s t, s ≠ t → vertProj (K.toFun s) = vertProj (K.toFun t) →
      LinearIndependent ℝ ![vertProj (deriv K.toFun s), vertProj (deriv K.toFun t)])
    (h3 : ∀ s t u, vertProj (K.toFun s) = vertProj (K.toFun t) →
      vertProj (K.toFun t) = vertProj (K.toFun u) → s = t ∨ t = u ∨ s = u)
    (T : (Fin k → Bool) → LongKnot) (hT : ∀ ε t, T ε t = F (corner ε) t) :
    ∃ (n : ℕ) (w : Fin n × Bool → ℝ) (sgn : Fin n → ℤˣ) (e : Fin k ↪ Fin n),
      (∀ j, sgn (e j) = 1) ∧ ∀ ε : Fin k → Bool, ∃ (K' : LongKnot) (G : BasedGaussDiagram),
        (T ε).Isotopic K' ∧ K'.HasGaussDiagram G ∧ G.IsCodeOf
          (fun x => if x.1 ∈ (Finset.univ.filter fun j => ε j = false).map e
            then w (x.1, !x.2) else w x)
          (fun c => if c ∈ (Finset.univ.filter fun j => ε j = false).map e
            then -sgn c else sgn c) := by
  classical
  set e₃ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  let pd : Fin k → ℝ := fun j => planeDet (vertProj (deriv K.toFun (K.branch j true)))
    (vertProj (deriv K.toFun (K.branch j false)))
  have hbr : ∀ j, K.toFun (K.branch j true) = K.toFun (K.branch j false) := fun j =>
    (K.eq_iff' _ _).2 (Or.inr ⟨j, true, rfl, rfl⟩)
  have hpd : ∀ j, pd j ≠ 0 := fun j => Diagram.planeDet_ne_zero_of_linearIndependent
    (htr _ _ (K.branch_ne j true) (congrArg vertProj (hbr j)))
  -- the parameters over double points of the shadow
  obtain ⟨R, -, hR⟩ := LongKnot.exists_double_point_bound K.contDiff'.continuous K.eq_line'
  have hK2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => K.toFun p.2 := K.contDiff'.comp contDiff_snd
  let Z : Set (ℝ × ℝ) := {z | z ∈ Icc (-R) R ×ˢ Icc (-R) R ∧
    dslope (LongLine.shadow (fun _ => K.toFun) (0 : ℝ)) z.1 z.2 = 0}
  have hne : ∀ z ∈ Z, z.1 ≠ z.2 := by
    rintro ⟨s, t⟩ ⟨-, h0⟩ (rfl : s = t)
    rw [dslope_same] at h0
    exact hd s ((K.deriv_vertProj_eq s).symm.trans h0)
  have hZ : Z.Finite := by
    refine LongLine.finite_of_forall_eventually_eq (LongLine.isCompact_dslope_zeros hK2 _ _ _)
      fun z hz => ?_
    have heq := (LongLine.dslope_eq_zero_iff_of_ne (hne z hz)).1 hz.2
    have htr' : planeDet (deriv (LongLine.shadow (fun _ => K.toFun) (0 : ℝ)) z.1)
        (deriv (LongLine.shadow (fun _ => K.toFun) (0 : ℝ)) z.2) ≠ 0 := by
      show planeDet (deriv (fun x => vertProj (K.toFun x)) z.1)
        (deriv (fun x => vertProj (K.toFun x)) z.2) ≠ 0
      rw [K.deriv_vertProj_eq, K.deriv_vertProj_eq]
      exact Diagram.planeDet_ne_zero_of_linearIndependent (htr _ _ (hne z hz) heq)
    filter_upwards [LongLine.eventually_eq_of_transversal hK2 (hne z hz) heq htr']
      with z' hz' hmem using hz' hmem.2
  let S : Finset ℝ := hZ.toFinset.image Prod.fst
  have hS : ∀ s t, s ≠ t → vertProj (K.toFun s) = vertProj (K.toFun t) → s ∈ S := by
    intro s t hst h
    obtain ⟨hs, ht⟩ := hR s t hst h
    exact Finset.mem_image.2 ⟨(s, t), hZ.mem_toFinset.2 ⟨⟨Ioo_subset_Icc_self hs,
      Ioo_subset_Icc_self ht⟩, (LongLine.dslope_eq_zero_iff_of_ne hst).2 h⟩, rfl⟩
  -- the changes of height
  let c : (Fin k → Bool) → ℝ → ℝ := fun ε x =>
    ∑ j, if x = K.branch j true then corner ε j * pd j else 0
  have hc0 : ∀ ε x, (∀ j, x ≠ K.branch j true) → c ε x = 0 := fun ε x hx =>
    Finset.sum_eq_zero fun j _ => if_neg (hx j)
  have hca : ∀ ε j, c ε (K.branch j true) = corner ε j * pd j := by
    intro ε j
    refine (Finset.sum_eq_single j (fun i _ hi => if_neg ?_)
      (fun h => absurd (Finset.mem_univ j) h)).trans (if_pos rfl)
    exact fun h => hi (K.branch_injective' _ _ _ _ h).1.symm
  choose φ hφ hφS Rφ hRφ using fun ε => GaussWord.exists_smooth_interpolation S (c ε)
  have hφa : ∀ ε j, φ ε (K.branch j true) = corner ε j * pd j := fun ε j => by
    rw [hφS ε _ (hS _ _ (K.branch_ne j true) (congrArg vertProj (hbr j))), hca]
  have hφb : ∀ ε j, φ ε (K.branch j false) = 0 := fun ε j => by
    rw [hφS ε _ (hS _ _ (K.branch_ne j false) (congrArg vertProj (hbr j).symm)), hc0]
    exact fun i h => by simpa using (K.branch_injective' _ _ _ _ h).2
  -- the interpolations between the members near the singular knot and the lifts
  let P : (Fin k → Bool) → ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun ε p =>
    (1 - p.2.1) • F (p.1 • corner ε) p.2.2 +
      p.2.1 • (K.toFun p.2.2 + (p.1 * φ ε p.2.2) • e₃)
  have hsFst : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 := contDiff_fst.comp contDiff_snd
  have hsSnd : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := contDiff_snd.comp contDiff_snd
  have hP : ∀ ε, ContDiff ℝ ∞ (P ε) := fun ε =>
    ((contDiff_const.sub hsFst).smul (hF.1.comp
        ((contDiff_fst.smul contDiff_const).prodMk hsSnd))).add
      (hsFst.smul ((K.contDiff'.comp hsSnd).add
        ((contDiff_fst.mul ((hφ ε).comp hsSnd)).smul contDiff_const)))
  obtain ⟨RF, hRF⟩ := hF.2.2.2.1
  obtain ⟨RK, hRK⟩ := K.eq_line'
  have hPline : ∀ ε, ∃ R : ℝ, ∀ δ s t, R ≤ |t| → P ε (δ, s, t) = LongKnot.line t :=
    fun ε => ⟨max RF (max RK (Rφ ε)), fun δ s t ht => by
      simp only [max_le_iff] at ht
      simp only [P, hRF _ t ht.1, hRK t ht.2.1, hRφ ε t ht.2.2, mul_zero, zero_smul, add_zero]
      module⟩
  have hP0 : ∀ ε s t, P ε (0, s, t) = K.toFun t := fun ε s t => by
    simp only [P, zero_smul, hF.2.1, zero_mul, add_zero]
    module
  have hF0 : ∀ t, deriv (F 0) t = deriv K.toFun t := fun t => by
    rw [show F 0 = K.toFun from funext hF.2.1]
  have hw : ∀ ε, ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, LinearIndependent ℝ
      ![deriv K.toFun (K.branch j true), deriv K.toFun (K.branch j false),
        deriv (fun x => P ε (x, s, K.branch j true)) 0 -
          deriv (fun x => P ε (x, s, K.branch j false)) 0] := by
    intro ε s hs j
    have hder : ∀ t, deriv (fun x => P ε (x, s, t)) 0 =
        (1 - s) • deriv (fun x : ℝ => F (x • corner ε) t) 0 + s • (φ ε t • e₃) := by
      intro t
      have h1 : DifferentiableAt ℝ (fun x : ℝ => F (x • corner ε) t) 0 :=
        (hF.1.comp ((contDiff_id.smul contDiff_const).prodMk contDiff_const)).differentiable
          (by simp) 0
      have h2 : HasDerivAt (fun x : ℝ => K.toFun t + (x * φ ε t) • e₃) (φ ε t • e₃) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (φ ε t)).smul_const e₃).const_add
          (K.toFun t)
      exact ((h1.hasDerivAt.const_smul (1 - s)).add (h2.const_smul s)).deriv
    apply Vassiliev.linearIndependent_of_tripleProduct_ne_zero
    set V := deriv (fun a => F (Function.update 0 j a) (K.branch j true)) 0 -
      deriv (fun a => F (Function.update 0 j a) (K.branch j false)) 0
    have hV : 0 < tripleProduct (deriv K.toFun (K.branch j true))
        (deriv K.toFun (K.branch j false)) V := by
      have := hF.2.2.2.2.2 0 j rfl
      rwa [hF0, hF0] at this
    have he : deriv (fun x => P ε (x, s, K.branch j true)) 0 -
        deriv (fun x => P ε (x, s, K.branch j false)) 0 =
        ((1 - s) * corner ε j) • V + (s * (corner ε j * pd j)) • e₃ := by
      rw [hder, hder, hφa, hφb, mul_smul (1 - s) (corner ε j),
        ← hF.deriv_sub_branch (corner ε) j]
      module
    have he₃ : tripleProduct (deriv K.toFun (K.branch j true))
        (deriv K.toFun (K.branch j false)) e₃ = pd j := by
      simp [Vassiliev.tripleProduct_eq, e₃, pd, Diagram.planeDet, Diagram.vertProj]
    rw [he, Vassiliev.tripleProduct_add_right, Vassiliev.tripleProduct_smul_right,
      Vassiliev.tripleProduct_smul_right, he₃]
    have hcor : corner ε j * corner ε j = 1 := by cases h : ε j <;> simp [corner, h]
    have hpos : 0 < (1 - s) * tripleProduct (deriv K.toFun (K.branch j true))
        (deriv K.toFun (K.branch j false)) V + s * (pd j * pd j) := by
      rcases eq_or_lt_of_le hs.2 with rfl | hs1
      · simpa using mul_self_pos.2 (hpd j)
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hs1) hV)
          (mul_nonneg hs.1 (mul_self_nonneg _))
    intro h0
    exact hpos.ne' (by linear_combination corner ε j * h0 - ((1 - s) * tripleProduct
      (deriv K.toFun (K.branch j true)) (deriv K.toFun (K.branch j false)) V +
      s * (pd j * pd j)) * hcor)
  obtain ⟨δ, hgood, hδ⟩ : ∃ δ : ℝ, (∀ ε, δ ≠ 0 → ∀ s ∈ Icc (0 : ℝ) 1,
      Function.Injective (fun t => P ε (δ, s, t)) ∧
        ∀ t, deriv (fun x => P ε (δ, s, x)) t ≠ 0) ∧ 0 < δ :=
    (((eventually_all.2 fun ε => K.eventually_embedded (hP ε) (hPline ε) (hP0 ε) (hw ε)).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hcor0 : ∀ (ε : Fin k → Bool) j, corner ε j ≠ 0 := fun ε j => by
    cases h : ε j <;> simp [corner, h]
  -- the knots with the shadow of the singular knot
  let L : ∀ (ε : Fin k → Bool) (s : ℝ), s ∈ Icc (0 : ℝ) 1 → LongKnot := fun ε s hs =>
    { toFun := fun t => P ε (δ, s, t)
      contDiff' := (hP ε).comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
      deriv_ne_zero' := (hgood ε hδ.ne' s hs).2
      injective' := (hgood ε hδ.ne' s hs).1
      eq_line' := let ⟨R, h⟩ := hPline ε; ⟨R, h δ s⟩ }
  let lift : (Fin k → Bool) → LongKnot := fun ε => L ε 1 (right_mem_Icc.2 zero_le_one)
  have hiso : ∀ ε, (T ε).Isotopic (lift ε) := by
    intro ε
    have h1 := hF.isotopic_smul (hcor0 ε) hδ
    rw [show hF.knot (corner ε) (hcor0 ε) = T ε from LongKnot.ext fun t => (hT ε t).symm] at h1
    have hst : ∀ x, Real.smoothTransition x ∈ Icc (0 : ℝ) 1 := fun x =>
      ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
    have h2 : (hF.knot (δ • corner ε) fun j => mul_ne_zero hδ.ne' (hcor0 ε j)).Isotopic
        (lift ε) := by
      refine ⟨fun x => L ε _ (hst x), (hP ε).comp (contDiff_const.prodMk
        ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)), ?_, ?_, ?_⟩
      · obtain ⟨R, h⟩ := hPline ε
        exact ⟨R, fun x t ht => h δ _ t ht⟩
      · exact LongKnot.ext fun t => by
          simp [L, P, IsUnfolding.knot, Real.smoothTransition.zero]
      · exact LongKnot.ext fun t => by simp [L, lift, Real.smoothTransition.one]
    exact LongKnot.Isotopic.trans h1 h2
  have hproj : ∀ ε, (lift ε).proj = fun t => vertProj (K.toFun t) := fun ε => funext fun t => by
    show vertProj (P ε (δ, 1, t)) = vertProj (K.toFun t)
    ext i
    fin_cases i <;> simp [P, e₃, Diagram.vertProj]
  have hheight : ∀ ε t, lift ε t 2 = K.toFun t 2 + δ * φ ε t := fun ε t => by
    show P ε (δ, 1, t) 2 = _
    simp [P, e₃]
  have hreg : ∀ ε, (lift ε).IsRegular := by
    intro ε
    refine ⟨fun t => ?_, fun s t hst h => ?_, fun s t u h h' => ?_⟩
    · rw [hproj, K.deriv_vertProj_eq]
      exact hd t
    · rw [hproj] at h ⊢
      rw [K.deriv_vertProj_eq, K.deriv_vertProj_eq]
      exact htr s t hst h
    · rw [hproj] at h h'
      exact h3 s t u h h'
  choose G hG using fun ε => (LongKnot.existsUnique_hasGaussDiagram (hreg ε)).exists
  let top : Fin k → Bool := fun _ => true
  obtain ⟨w, sgn, hr, -⟩ := (LongKnot.hasGaussDiagram_iff.1 (hG top)).2
  -- the arrow of a double point
  have harrow : ∀ j, ∃ a, ∀ b, ∃ c, w (a, c) = K.branch j b := by
    intro j
    rcases LongKnot.crossing_or_crossing (K := lift top) (K.branch_ne j true)
      (by rw [hproj]; exact congrArg vertProj (hbr j)) with h | h
    · obtain ⟨a, e1, e2⟩ := hr.exists_eq _ _ h
      exact ⟨a, fun b => by cases b; exacts [⟨true, e2⟩, ⟨false, e1⟩]⟩
    · obtain ⟨a, e1, e2⟩ := hr.exists_eq _ _ h
      exact ⟨a, fun b => by cases b; exacts [⟨false, e1⟩, ⟨true, e2⟩]⟩
  choose a ha using harrow
  have hainj : Function.Injective a := by
    intro i j hij
    obtain ⟨c, hc⟩ := ha i true
    obtain ⟨cb, hb⟩ := ha j false
    obtain ⟨ct, ht⟩ := ha j true
    rw [hij] at hc
    have hcc : c = cb ∨ c = ct := by
      have hne : cb ≠ ct := fun h => K.branch_ne j true (by rw [← ht, ← h, hb]; rfl)
      revert hne; cases c <;> cases cb <;> cases ct <;> simp
    rcases hcc with rfl | rfl
    · exact (K.branch_injective' _ _ _ _ (hc.symm.trans hb)).1
    · exact (K.branch_injective' _ _ _ _ (hc.symm.trans ht)).1
  have hone : ∀ j, sgn (a j) = 1 := fun j => by
    have hlt := (hr.isCrossing (a j)).2
    rw [hr.sign_iff, LongKnot.Positive, hproj, K.deriv_vertProj_eq, K.deriv_vertProj_eq]
    rw [hheight, hheight] at hlt
    obtain ⟨cb, hb⟩ := ha j false
    obtain ⟨ct, ht⟩ := ha j true
    have hne : cb ≠ ct := fun h => K.branch_ne j true (by rw [← ht, ← h, hb]; rfl)
    cases cb <;> cases ct <;> simp only [ne_eq, not_true_eq_false] at hne
    · rw [hb, ht, hφa, hφb, hbr j] at hlt
      rw [hb, ht, Diagram.planeDet_swap, neg_pos]
      simp only [corner, top, if_true, one_mul, mul_zero] at hlt
      exact neg_of_mul_neg_right (by linarith) hδ.le
    · rw [hb, ht, hφa, hφb, hbr j] at hlt
      rw [hb, ht]
      simp only [corner, top, if_true, one_mul, mul_zero] at hlt
      exact (mul_pos_iff_of_pos_left hδ).1 (by linarith)
  refine ⟨_, w, sgn, ⟨a, hainj⟩, hone, fun ε => ⟨lift ε, G ε, hiso ε, hG ε, ?_⟩⟩
  set U := (Finset.univ.filter fun j => ε j = false).map ⟨a, hainj⟩
  have hU : ∀ {x}, x ∈ U ↔ ∃ j, ε j = false ∧ a j = x := by
    simp [U]
  -- the crossings of the lift
  have hkey : ∀ x, if x ∈ U then (lift ε).Crossing (w (x, true)) (w (x, false))
      else (lift ε).Crossing (w (x, false)) (w (x, true)) := by
    intro x
    obtain ⟨hp, hlt⟩ := hr.isCrossing x
    rw [hproj] at hp
    rw [hheight, hheight] at hlt
    simp only [LongKnot.Crossing, hproj, hheight]
    by_cases hx : ∃ j, a j = x
    · obtain ⟨j, rfl⟩ := hx
      have hz : K.toFun (K.branch j true) 2 = K.toFun (K.branch j false) 2 := by rw [hbr j]
      have hmem : a j ∈ U ↔ ε j = false :=
        hU.trans ⟨fun ⟨i, hi, hij⟩ => hainj hij ▸ hi, fun h => ⟨j, h, rfl⟩⟩
      obtain ⟨cb, hb⟩ := ha j false
      obtain ⟨ct, ht⟩ := ha j true
      have hne : cb ≠ ct := fun h => K.branch_ne j true (by rw [← ht, ← h, hb]; rfl)
      cases cb <;> cases ct <;> simp only [ne_eq, not_true_eq_false] at hne
      · rw [hb, ht, hφa, hφb] at hlt ⊢
        simp only [corner, top, if_true, one_mul, hz, mul_zero, add_zero] at hlt
        simp only [hmem, corner, hz]
        cases hε : ε j
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨congrArg vertProj (hbr j), by linarith⟩
        · simp only [Bool.true_eq_false, ↓reduceIte]
          exact ⟨(congrArg vertProj (hbr j)).symm, by linarith⟩
      · rw [hb, ht, hφa, hφb] at hlt ⊢
        simp only [corner, top, if_true, one_mul, hz, mul_zero, add_zero] at hlt
        simp only [hmem, corner, hz]
        cases hε : ε j
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨(congrArg vertProj (hbr j)).symm, by linarith⟩
        · simp only [Bool.true_eq_false, ↓reduceIte]
          exact ⟨congrArg vertProj (hbr j), by linarith⟩
    · have hzero : ∀ ε' b, φ ε' (w (x, b)) = 0 := by
        intro ε' b
        have hwne : w (x, false) ≠ w (x, true) := fun h => by
          simpa using hr.injective h
        have hmem : w (x, b) ∈ S := by
          cases b
          exacts [hS _ _ hwne hp, hS _ _ hwne.symm hp.symm]
        rw [hφS ε' _ hmem, hc0]
        intro j h
        obtain ⟨c', hc'⟩ := ha j true
        exact hx ⟨j, (Prod.mk.inj (hr.injective (hc'.trans h.symm))).1⟩
      rw [if_neg (fun h => hx ((hU.1 h).imp fun j h => h.2)), hzero, hzero]
      rw [hzero, hzero] at hlt
      exact ⟨hp, hlt⟩
  have hpos : ∀ s t, (lift ε).Positive s t ↔ (lift top).Positive s t := fun s t => by
    simp only [LongKnot.Positive, hproj]
  refine (LongKnot.hasGaussDiagram_iff.1 (hG ε)).2.isCodeOf ⟨?_, fun x => ?_, fun x => ?_, ?_⟩
  · rintro ⟨x, b⟩ ⟨x', b'⟩ h
    simp only at h
    split_ifs at h with h1 h2 h2
    · obtain ⟨e1, e2⟩ := Prod.mk.inj (hr.injective h)
      exact Prod.ext e1 (Bool.not_inj e2)
    · exact absurd ((Prod.mk.inj (hr.injective h)).1 ▸ h1) h2
    · exact absurd ((Prod.mk.inj (hr.injective h)).1.symm ▸ h2) h1
    · exact hr.injective h
  · have h := hkey x
    split_ifs at h with hx <;> simpa [hx] using h
  · by_cases hx : x ∈ U
    · simp only [hx, if_true, Bool.not_false, Bool.not_true]
      have hdet : planeDet (deriv (lift top).proj (w (x, false)))
          (deriv (lift top).proj (w (x, true))) ≠ 0 :=
        Diagram.planeDet_ne_zero_of_linearIndependent
          ((hreg top).2.1 _ _ (hr.isCrossing x).ne (hr.isCrossing x).1)
      have h1 := hr.sign_iff x
      rw [hpos, LongKnot.Positive, Diagram.planeDet_swap, neg_pos]
      rw [LongKnot.Positive] at h1
      rcases Int.units_eq_one_or (sgn x) with h2 | h2
      · rw [h2] at h1 ⊢
        exact iff_of_false (by decide) (not_lt.2 (h1.1 rfl).le)
      · rw [h2] at h1 ⊢
        refine iff_of_true (by decide) (lt_of_le_of_ne (not_lt.1 fun h => ?_) hdet)
        exact absurd (h1.2 h) (by decide)
    · simp only [hx, if_false]
      rw [hpos]
      exact hr.sign_iff x
  · intro s t hst
    have hp : (lift top).proj s = (lift top).proj t := by
      have := hst.1
      rw [hproj] at this ⊢
      exact this
    rcases LongKnot.crossing_or_crossing hst.ne hp with h | h
    · obtain ⟨x, rfl, rfl⟩ := hr.exists_eq _ _ h
      have hx : x ∉ U := fun hx => by
        have h' := hkey x
        rw [if_pos hx] at h'
        exact lt_asymm hst.2 h'.2
      exact ⟨x, by simp [hx], by simp [hx]⟩
    · obtain ⟨x, rfl, rfl⟩ := hr.exists_eq _ _ h
      have hx : x ∈ U := by
        by_contra hx
        have h' := hkey x
        rw [if_neg hx] at h'
        exact lt_asymm hst.2 h'.2
      exact ⟨x, by simp [hx], by simp [hx]⟩

/-- **Resolutions are crossing changes.**  The resolutions of a singular long knot are isotopic to
long knots whose Gauss diagrams come from one family of arrows, positive at the double points, by
switching, for each resolution, the arrows of its negative double points.  So the crossing at a
double point has the sign of the resolution. -/
theorem exists_switch_family (K : SingularLongKnot k) (T : (Fin k → Bool) → LongKnot)
    (hT : K.IsResolution T) :
    ∃ (n : ℕ) (w : Fin n × Bool → ℝ) (sgn : Fin n → ℤˣ) (e : Fin k ↪ Fin n),
      (∀ j, sgn (e j) = 1) ∧ ∀ ε : Fin k → Bool, ∃ (K' : LongKnot) (G : BasedGaussDiagram),
        (T ε).Isotopic K' ∧ K'.HasGaussDiagram G ∧ G.IsCodeOf
          (fun x => if x.1 ∈ (Finset.univ.filter fun j => ε j = false).map e
            then w (x.1, !x.2) else w x)
          (fun c => if c ∈ (Finset.univ.filter fun j => ε j = false).map e
            then -sgn c else sgn c) := by
  obtain ⟨F, hF, hTF⟩ := hT
  obtain ⟨u, hu, h1, h2, h3⟩ := K.exists_regular_shear
  have hderiv : ∀ t, deriv (K.shear u hu).toFun t =
      RegularProjection.shear u 1 (deriv K.toFun t) := fun t =>
    RegularProjection.deriv_shear_comp u 1 (K.contDiff'.differentiable (by simp) t)
  obtain ⟨n, w, sgn, e, he, h⟩ := (hF.shear u hu).exists_switch_family
    (fun t => by rw [hderiv]; exact h1 t)
    (fun s t hst heq => by rw [hderiv, hderiv]; exact h2 s t hst heq) h3
    (fun ε => (T ε).shear u hu 1) fun ε t => by
      show RegularProjection.shear u 1 (T ε t) = _
      rw [hTF ε t]
      rfl
  refine ⟨n, w, sgn, e, he, fun ε => ?_⟩
  obtain ⟨K', G, hiso, hG, hcode⟩ := h ε
  exact ⟨K', G, LongKnot.Isotopic.trans ((T ε).isotopic_shear u hu 1) hiso, hG, hcode⟩

end Knot.SingularLongKnot

end
