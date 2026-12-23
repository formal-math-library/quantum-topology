/-
Insertion of a straight strand into a string link over the disc.
-/
import Canon.Lemmas.Knot.DiscStringLink.Twist
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Insertion of a straight strand

Near the chord through the point `p i` that misses the other points, the open disc can be squeezed
along the chord, smoothly and with the other points at rest, until its image misses `p i`.  A
string link over the other points, squeezed in this way, takes a straight strand over `p i`.  This
gives a homomorphism of the monoids of isotopy classes, and deleting the new strand leaves a string
link isotopic to the one that was squeezed.

## Main definitions and results

* `FurtherTheory.DiscPush q`: a smooth family of smooth injections of the open disc into itself,
  starting at the identity, with the points `q` at rest.
* `FurtherTheory.exists_discPush_avoid`: such a family whose last image misses a further point.
* `FurtherTheory.exists_insertion`: insertion of a straight strand on isotopy classes, of which
  deleting this strand is a left inverse.
-/

open Set Function DiscStringLink
open Clasper (StringLinkClass)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory

variable {n m : ℕ}

/-- A smooth family of maps of the plane that carry the open disc into itself, have smooth left
inverses, start at the identity and leave the points `q` at rest. -/
structure DiscPush (q : Fin m ↪ openDisc) where
  /-- The map at each time. -/
  push : ℝ → ℂ → ℂ
  /-- Its left inverse. -/
  pull : ℝ → ℂ → ℂ
  contDiff_push : ContDiff ℝ ∞ (uncurry push)
  contDiff_pull : ∀ s, ContDiff ℝ ∞ (pull s)
  pull_push : ∀ s z, pull s (push s z) = z
  push_mem : ∀ s, ∀ z : openDisc, push s z ∈ openDisc
  push_fixed : ∀ s j, push s (q j : ℂ) = q j
  push_zero : ∀ z, push 0 z = z

namespace DiscPush

variable {q : Fin m ↪ openDisc} (P : DiscPush q) (γ : DiscStringLink q)

/-- A point of the disc moved to the time `s`. -/
def move (s : ℝ) (z : openDisc) : openDisc := ⟨P.push s z, P.push_mem s z⟩

/-- Moving to a time is injective, as it has a left inverse. -/
theorem move_injective (s : ℝ) : Injective (P.move s) := fun z z' h =>
  Subtype.ext ((P.pull_push s z).symm.trans
    ((congrArg (P.pull s) (congrArg Subtype.val h)).trans (P.pull_push s z')))

/-- A moved strand is smooth in the plane. -/
theorem contDiff_move (j : Fin m) (s : ℝ) :
    ContDiff ℝ ∞ fun t => (P.move s (γ.strand j t) : ℂ) :=
  P.contDiff_push.comp (contDiff_const.prodMk
    (contMDiff_subtype_val.comp (γ.contMDiff_strand j)).contDiff)

/-- A moved strand has non-zero velocity, in the disc or in height. -/
theorem velocity_move (j : Fin m) (s t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t => P.move s (γ.strand j t)) t ≠ 0 ∨
      deriv (γ.height j) t ≠ 0 := by
  refine (γ.velocity_ne_zero j t).imp (fun h h0 => h ?_) id
  have hm : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t => P.move s (γ.strand j t)) t
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t => P.move s (γ.strand j t)) t) :=
    ((contMDiff_openDisc (P.contDiff_move γ j s)).mdifferentiableAt (by simp)).hasMFDerivAt
  rw [h0] at hm
  have h1 : HasFDerivAt (fun t => (P.move s (γ.strand j t) : ℂ)) (0 : ℝ →L[ℝ] ℂ) t := by
    have := hm.2
    simp only [modelWithCornersSelf_coe, range_id] at this
    exact hasFDerivWithinAt_univ.1 this
  have h2 := ((P.contDiff_pull s).differentiable (by simp)
    (P.move s (γ.strand j t) : ℂ)).hasFDerivAt.comp t h1
  rw [ContinuousLinearMap.comp_zero] at h2
  refine HasMFDerivAt.mfderiv ⟨(γ.contMDiff_strand j).continuous.continuousAt, ?_⟩
  have e : (P.pull s ∘ fun t => (P.move s (γ.strand j t) : ℂ)) = fun t => (γ.strand j t : ℂ) :=
    funext fun t => P.pull_push s _
  rw [e] at h2
  exact h2.hasFDerivWithinAt

/-- The points `q` stay at rest. -/
theorem move_point (s : ℝ) (j : Fin m) : P.move s (q j) = q j := Subtype.ext (P.push_fixed s j)

/-- A string link moved to the time `s`. -/
def pushed (s : ℝ) : DiscStringLink q :=
  ⟨(fun j t => P.move s (γ.strand j t), γ.height),
    fun j => contMDiff_openDisc (P.contDiff_move γ j s), γ.contDiff_height,
    let ⟨ε, hε, _, h⟩ := γ.exists_collar
    ⟨ε, hε, fun j t ht => ⟨(congrArg (P.move s) (h j t ht).1).trans (P.move_point s j),
      (h j t ht).2⟩⟩,
    fun _ _ => by rw [ModelWithCorners.interior_eq_univ]; exact mem_univ _,
    fun j _ => γ.height_mem_Ioo j, fun j t => P.velocity_move γ j s t,
    fun _ _ _ _ hs hh => γ.eq_of_eq (P.move_injective s hs) hh⟩

/-- A string link is isotopic to each of its moved copies. -/
theorem isotopic_pushed : Clasper.VerticalStringLink.Isotopic (P.pushed γ 1) γ := by
  obtain ⟨ε, hε, -, h⟩ := γ.exists_collar
  refine Clasper.VerticalStringLink.Isotopic.symm ⟨fun s => P.pushed γ s,
    ⟨⟨ε, hε, fun s j t ht => ⟨(congrArg (P.move s) (h j t ht).1).trans (P.move_point s j),
      (h j t ht).2⟩⟩, fun j => ?_, fun j => (γ.contDiff_height j).comp contDiff_snd⟩, ?_, rfl⟩
  · exact fun w => (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
      (P := ContDiffWithinAtProp 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞)
      (fun w : ℝ × ℝ => P.move w.1 (γ.strand j w.2)) Set.univ w).1
      ((P.contDiff_push.comp (contDiff_fst.prodMk
        ((contMDiff_subtype_val.comp (γ.contMDiff_strand j)).contDiff.comp
          contDiff_snd))).contMDiff w)
  · exact Clasper.VerticalStringLink.ext (fun j t => Subtype.ext (P.push_zero _)) fun _ _ => rfl

end DiscPush

/-! ### Insertion of a straight strand -/

section Insert

variable {p : Fin (n + 1) ↪ openDisc} {i : Fin (n + 1)}
  (P : DiscPush (i.succAboveEmb.trans p)) (hP : ∀ z : openDisc, P.move 1 z ≠ p i)

/-- The horizontal parts of the strands after the insertion. -/
def insertedStrand (γ : DiscStringLink (i.succAboveEmb.trans p)) : Fin (n + 1) → ℝ → openDisc :=
  i.insertNth (α := fun _ => ℝ → openDisc) (fun _ => p i) fun j t => P.move 1 (γ.strand j t)

/-- The heights of the strands after the insertion. -/
def insertedHeight (γ : DiscStringLink (i.succAboveEmb.trans p)) : Fin (n + 1) → ℝ → ℝ :=
  i.insertNth (α := fun _ => ℝ → ℝ) (fun t => t) γ.height

/-- The inserted strand stays over `p i`. -/
theorem insertedStrand_self (γ : DiscStringLink (i.succAboveEmb.trans p)) :
    insertedStrand P γ i = fun _ => p i := Fin.insertNth_apply_same ..

/-- The other strands are those of `γ`, moved to the time one. -/
theorem insertedStrand_succAbove (γ : DiscStringLink (i.succAboveEmb.trans p)) (j : Fin n) :
    insertedStrand P γ (i.succAbove j) = fun t => P.move 1 (γ.strand j t) :=
  Fin.insertNth_apply_succAbove ..

/-- The inserted strand rises at unit speed. -/
theorem insertedHeight_self (γ : DiscStringLink (i.succAboveEmb.trans p)) :
    insertedHeight γ i = fun t => t := Fin.insertNth_apply_same ..

/-- The other strands keep their heights. -/
theorem insertedHeight_succAbove (γ : DiscStringLink (i.succAboveEmb.trans p)) (j : Fin n) :
    insertedHeight γ (i.succAbove j) = γ.height j :=
  Fin.insertNth_apply_succAbove ..

include hP in
/-- The strands after the insertion form a string link. -/
theorem isVerticalStringLink_inserted (γ : DiscStringLink (i.succAboveEmb.trans p)) :
    Clasper.IsVerticalStringLink 𝓘(ℝ, ℂ) (interiorPoints p) (insertedStrand P γ)
      (insertedHeight γ) := by
  obtain ⟨ε, hε, -, hc⟩ := (P.pushed γ 1).exists_collar
  refine ⟨(Fin.forall_iff_succAbove i).2 ⟨?_, fun j => ?_⟩,
    (Fin.forall_iff_succAbove i).2 ⟨?_, fun j => ?_⟩,
    ⟨ε, hε, (Fin.forall_iff_succAbove i).2 ⟨fun t _ => ?_, fun j t ht => ?_⟩⟩,
    fun _ _ => by rw [ModelWithCorners.interior_eq_univ]; exact mem_univ _,
    (Fin.forall_iff_succAbove i).2 ⟨fun t h0 h1 => ?_, fun j t h0 h1 => ?_⟩,
    (Fin.forall_iff_succAbove i).2 ⟨fun t => ?_, fun j t => ?_⟩,
    (Fin.forall_iff_succAbove i).2 ⟨(Fin.forall_iff_succAbove i).2 ⟨?_, fun j => ?_⟩,
      fun j => (Fin.forall_iff_succAbove i).2 ⟨?_, fun k => ?_⟩⟩⟩
  all_goals simp only [insertedStrand_self, insertedStrand_succAbove, insertedHeight_self,
    insertedHeight_succAbove]
  · exact contMDiff_const
  · exact (P.pushed γ 1).contMDiff_strand j
  · exact contDiff_id
  · exact γ.contDiff_height j
  · exact ⟨rfl, trivial⟩
  · exact hc j t ht
  · exact ⟨h0, h1⟩
  · exact γ.height_mem_Ioo j h0 h1
  · exact Or.inr (by rw [deriv_id'']; exact one_ne_zero)
  · rw [insertedStrand_succAbove]
    exact P.velocity_move γ j 1 t
  · exact fun t t' _ hh => ⟨trivial, hh⟩
  · exact fun t t' hs _ => absurd hs.symm (hP _)
  · exact fun t t' hs _ => absurd hs (hP _)
  · exact fun t t' hs hh => (γ.eq_of_eq (P.move_injective 1 hs) hh).imp
      (fun e => congrArg _ e) id

/-- The string link squeezed off the point `p i`, with a straight strand over this point. -/
def inserted (γ : DiscStringLink (i.succAboveEmb.trans p)) : DiscStringLink p :=
  ⟨(insertedStrand P γ, insertedHeight γ), isVerticalStringLink_inserted P hP γ⟩

/-- The inserted string link has its `i`-th strand over `p i`. -/
theorem inserted_strand_self (γ : DiscStringLink (i.succAboveEmb.trans p)) (t : ℝ) :
    (inserted P hP γ).strand i t = p i :=
  congrFun (insertedStrand_self P γ) t

/-- The inserted strand has the height of the time. -/
theorem inserted_height_self (γ : DiscStringLink (i.succAboveEmb.trans p)) (t : ℝ) :
    (inserted P hP γ).height i t = t :=
  congrFun (insertedHeight_self γ) t

/-- The inserted string link has the moved strands of `γ` as its others. -/
theorem inserted_strand (γ : DiscStringLink (i.succAboveEmb.trans p)) (j : Fin n) (t : ℝ) :
    (inserted P hP γ).strand (i.succAbove j) t = P.move 1 (γ.strand j t) :=
  congrFun (insertedStrand_succAbove P γ j) t

/-- The inserted string link has the heights of `γ` on its other strands. -/
theorem inserted_height (γ : DiscStringLink (i.succAboveEmb.trans p)) (j : Fin n) (t : ℝ) :
    (inserted P hP γ).height (i.succAbove j) t = γ.height j t :=
  congrFun (insertedHeight_succAbove γ j) t

/-- The straight strand makes the insertion a string link with straight `i`-th strand. -/
theorem isStraight_inserted (γ : DiscStringLink (i.succAboveEmb.trans p)) :
    (inserted P hP γ).IsStraight i := fun t =>
  congrArg Subtype.val (inserted_strand_self P hP γ t)

/-- Erasing the inserted strand leaves the moved string link. -/
theorem sublink_inserted (γ : DiscStringLink (i.succAboveEmb.trans p)) :
    (inserted P hP γ).sublink i.succAboveEmb = P.pushed γ 1 :=
  Clasper.VerticalStringLink.ext (fun j t => inserted_strand P hP γ j t)
    fun j t => inserted_height P hP γ j t

/-- Insertion respects isotopy. -/
theorem isotopic_inserted {γ γ' : DiscStringLink (i.succAboveEmb.trans p)}
    (h : Clasper.VerticalStringLink.Isotopic γ γ') :
    Clasper.VerticalStringLink.Isotopic (inserted P hP γ) (inserted P hP γ') := by
  obtain ⟨Γ, ⟨⟨ε, hε, hc⟩, hs, hh⟩, rfl, rfl⟩ := h
  refine ⟨fun s => inserted P hP (Γ s), ⟨⟨ε, hε, fun s => (Fin.forall_iff_succAbove i).2
    ⟨fun t _ => ⟨inserted_strand_self P hP _ t, inserted_height_self P hP _ t⟩,
      fun j t ht => ?_⟩⟩, (Fin.forall_iff_succAbove i).2 ⟨?_, fun j => ?_⟩,
    (Fin.forall_iff_succAbove i).2 ⟨?_, fun j => ?_⟩⟩, rfl, rfl⟩
  · obtain ⟨h1, h2⟩ := hc s j t ht
    rw [inserted_strand, inserted_height, h1, h2]
    exact ⟨P.move_point 1 j, rfl⟩
  · simp only [inserted_strand_self]
    exact contMDiff_const
  · simp only [inserted_strand]
    exact fun w => (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
      (P := ContDiffWithinAtProp 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞)
      (fun w : ℝ × ℝ => P.move 1 ((Γ w.1).strand j w.2)) Set.univ w).1
      ((P.contDiff_push.comp (contDiff_const.prodMk
        (contMDiff_subtype_val.comp (hs j)).contDiff)).contMDiff w)
  · simp only [inserted_height_self]
    exact contDiff_snd
  · simpa only [inserted_height] using hh j

/-- Insertion of a straight strand takes the trivial string link to the trivial one. -/
theorem inserted_trivial : inserted P hP (trivial _) = trivial p :=
  Clasper.VerticalStringLink.ext
    ((Fin.forall_iff_succAbove i).2 ⟨fun t => inserted_strand_self P hP _ t,
      fun j t => (inserted_strand P hP _ j t).trans (P.move_point 1 j)⟩)
    ((Fin.forall_iff_succAbove i).2 ⟨fun t => inserted_height_self P hP _ t,
      fun j t => inserted_height P hP _ j t⟩)

/-- Insertion of a straight strand commutes with stacking. -/
theorem inserted_stack (γ δ : DiscStringLink (i.succAboveEmb.trans p)) :
    inserted P hP (γ.stack δ) = (inserted P hP γ).stack (inserted P hP δ) := by
  refine Clasper.VerticalStringLink.ext ?_ ?_ <;>
    refine (Fin.forall_iff_succAbove i).2 ⟨fun t => ?_, fun j t => ?_⟩ <;>
    simp only [inserted_strand_self, inserted_height_self, inserted_strand, inserted_height,
      DiscStringLink.stack, Clasper.VerticalStringLink.stack_strand,
      Clasper.VerticalStringLink.stack_height, Clasper.VerticalStringLink.rescale_strand,
      Clasper.VerticalStringLink.rescale_height, apply_ite (P.move 1), ite_self]
  split_ifs <;> ring

/-- Insertion of a straight strand on isotopy classes, a homomorphism of monoids. -/
def insertHom :
    StringLinkClass 𝓘(ℝ, ℂ) (interiorPoints (i.succAboveEmb.trans p)) →*
      StringLinkClass 𝓘(ℝ, ℂ) (interiorPoints p) where
  toFun := Quot.lift (fun γ => StringLinkClass.mk (inserted P hP γ))
    fun _ _ h => StringLinkClass.mk_eq_mk (isotopic_inserted P hP h)
  map_one' := congrArg StringLinkClass.mk (inserted_trivial P hP)
  map_mul' a b := by
    obtain ⟨γ, rfl⟩ := StringLinkClass.exists_mk_eq a
    obtain ⟨δ, rfl⟩ := StringLinkClass.exists_mk_eq b
    exact congrArg StringLinkClass.mk (inserted_stack P hP γ δ)

end Insert

/-! ### A push off a point -/

/-- The coordinates of `z` with origin `a` and real axis along the unit vector `u`. -/
def axisCoord (a u z : ℂ) : ℂ := (z - a) * starRingEnd ℂ u

/-- The squeeze towards the line through `a` across `u`: the first coordinate of `z` is
multiplied by a factor that depends on the second. -/
def squeeze (a u : ℂ) (c : ℝ → ℝ) (z : ℂ) : ℂ :=
  a + ((c (axisCoord a u z).im * (axisCoord a u z).re : ℝ) +
    ((axisCoord a u z).im : ℝ) * Complex.I) * u

/-- A unit complex number times its conjugate is one. -/
theorem mul_conj_of_norm_one {u : ℂ} (hu : ‖u‖ = 1) : u * starRingEnd ℂ u = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
  norm_num

/-- A squeeze multiplies the first coordinate and keeps the second. -/
theorem axisCoord_squeeze {a u : ℂ} (hu : ‖u‖ = 1) (c : ℝ → ℝ) (z : ℂ) :
    axisCoord a u (squeeze a u c z) =
      (c (axisCoord a u z).im * (axisCoord a u z).re : ℝ) +
        ((axisCoord a u z).im : ℝ) * Complex.I := by
  simp only [squeeze, axisCoord, add_sub_cancel_left, mul_assoc, mul_conj_of_norm_one hu,
    mul_one]

/-- Where the factor is one the squeeze changes nothing. -/
theorem squeeze_eq_self {a u z : ℂ} (hu : ‖u‖ = 1) {c : ℝ → ℝ}
    (h : c (axisCoord a u z).im = 1) : squeeze a u c z = z := by
  have hmul : starRingEnd ℂ u * u = 1 := (mul_comm _ _).trans (mul_conj_of_norm_one hu)
  rw [squeeze, h, one_mul, Complex.re_add_im, axisCoord, mul_assoc, hmul, mul_one, add_sub_cancel]

/-- The squeeze by the inverse factor undoes a squeeze. -/
theorem squeeze_squeeze {a u : ℂ} (hu : ‖u‖ = 1) {c d : ℝ → ℝ} (h : ∀ y, d y * c y = 1) (z : ℂ) :
    squeeze a u d (squeeze a u c z) = z := by
  have e := axisCoord_squeeze (a := a) hu c z
  refine Eq.trans ?_ (squeeze_eq_self (c := fun _ => 1) hu (z := z) (a := a) rfl)
  conv_lhs => rw [squeeze, e]
  simp [squeeze, ← mul_assoc, h]

/-- A squeeze of a band into a thinner one keeps the open disc in itself when the band lies in
the disc about its axis. -/
theorem norm_squeeze_lt {a u z : ℂ} (hu : ‖u‖ = 1) (hz : ‖z‖ < 1) {c : ℝ → ℝ}
    (h0 : 0 ≤ c (axisCoord a u z).im) (h1 : c (axisCoord a u z).im ≤ 1)
    (h : c (axisCoord a u z).im ≠ 1 → ‖a‖ + |(axisCoord a u z).im| < 1) :
    ‖squeeze a u c z‖ < 1 := by
  by_cases hc : c (axisCoord a u z).im = 1
  · rwa [squeeze_eq_self hu hc]
  have e : squeeze a u c z = (c (axisCoord a u z).im) • z +
      (1 - c (axisCoord a u z).im) • (a + ((axisCoord a u z).im : ℝ) * Complex.I * u) := by
    have hmul : starRingEnd ℂ u * u = 1 := (mul_comm _ _).trans (mul_conj_of_norm_one hu)
    have hz' : z = a + axisCoord a u z * u := by
      rw [axisCoord, mul_assoc, hmul, mul_one, add_sub_cancel]
    simp only [squeeze, Complex.real_smul]
    generalize hw : axisCoord a u z = w at hz'
    generalize c w.im = k
    rw [hz']
    push_cast
    linear_combination (k * u : ℂ) * Complex.re_add_im w
  rw [e]
  refine mem_ball_zero_iff.1 (convex_ball (0 : ℂ) 1 (mem_ball_zero_iff.2 hz)
    (mem_ball_zero_iff.2 ((norm_add_le _ _).trans_lt ?_)) h0 (by linarith) (by ring))
  simpa [hu] using h hc

/-- A squeeze whose factor is smooth is smooth in time and point. -/
theorem contDiff_squeeze (a u : ℂ) {c : ℝ × ℝ → ℝ} (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ fun w : ℝ × ℂ => squeeze a u (fun y => c (w.1, y)) w.2 := by
  have hw : ContDiff ℝ ∞ fun w : ℝ × ℂ => axisCoord a u w.2 :=
    (contDiff_snd.sub contDiff_const).mul contDiff_const
  have hi : ContDiff ℝ ∞ fun w : ℝ × ℂ => (axisCoord a u w.2).im :=
    Complex.imCLM.contDiff.comp hw
  exact contDiff_const.add (((Complex.ofRealCLM.contDiff.comp
    ((hc.comp (contDiff_fst.prodMk hi)).mul (Complex.reCLM.contDiff.comp hw))).add
    ((Complex.ofRealCLM.contDiff.comp hi).mul contDiff_const)).mul contDiff_const)

/-- Through a point there is a line that misses finitely many other points. -/
theorem exists_line_avoiding (z₀ : ℂ) (x : Fin m → ℂ) (h : ∀ j, x j ≠ z₀) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ j, ((x j - z₀) * starRingEnd ℂ u).im ≠ 0 := by
  obtain ⟨r, -, hr⟩ := (Set.infinite_univ (α := ℝ)).exists_notMem_finset
    (Set.Finite.toFinset (Set.finite_range fun j => (x j - z₀).im / (x j - z₀).re))
  rw [Set.Finite.mem_toFinset] at hr
  have hv : (1 + r * Complex.I : ℂ) ≠ 0 := fun e => by simpa using congrArg Complex.re e
  refine ⟨(1 + r * Complex.I) / (‖(1 + r * Complex.I : ℂ)‖ : ℝ), ?_, fun j e => ?_⟩
  · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hv)]
  · simp only [map_div₀, Complex.conj_ofReal, mul_div, Complex.div_ofReal_im] at e
    rcases div_eq_zero_iff.1 e with e | e
    · have e' : (x j - z₀).im = (x j - z₀).re * r := by
        simp [Complex.mul_im] at e
        rw [Complex.sub_re, Complex.sub_im]
        linarith
      refine hr ⟨j, ?_⟩
      have hre : (x j - z₀).re ≠ 0 := fun e0 =>
        h j (sub_eq_zero.1 (Complex.ext e0 (by rw [e', e0]; simp)))
      show (x j - z₀).im / (x j - z₀).re = r
      rw [e', mul_div_cancel_left₀ r hre]
    · exact norm_ne_zero_iff.2 hv e

/-- A width that is positive, leaves room below the circle and is at most the given values. -/
theorem exists_width {r : ℝ} (hr : r < 1) {y : Fin m → ℝ} (hy : ∀ j, y j ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ r + δ < 1 ∧ ∀ j, δ ≤ |y j| := by
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < 1 - r ∧ ∀ j, δ ≤ |y j| :=
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by linarith))).and
      (Filter.eventually_all.2 fun j => eventually_nhdsWithin_of_eventually_nhds
        (Filter.Eventually.mono (gt_mem_nhds (abs_pos.2 (hy j))) fun _ h => le_of_lt h))
  obtain ⟨δ, hδ, h1, h2⟩ := (eventually_mem_nhdsWithin.and hev).exists
  exact ⟨δ, hδ, by linarith, h2⟩

/-- A smooth factor in `(0, 1]` that is `1` at the time zero and outside the band of width `δ`,
and `l` at the time one in the middle of the band. -/
theorem exists_factor {δ l : ℝ} (hδ : 0 < δ) (hl0 : 0 < l) (hl1 : l ≤ 1) :
    ∃ c : ℝ × ℝ → ℝ, ContDiff ℝ ∞ c ∧ (∀ w, 0 < c w ∧ c w ≤ 1) ∧
      (∀ s y, δ ≤ |y| → c (s, y) = 1) ∧ (∀ y, c (0, y) = 1) ∧ c (1, 0) = l := by
  refine ⟨fun w => 1 - Real.smoothTransition w.1 * (1 - l) *
      (1 - Real.smoothTransition ((w.2 / δ) ^ 2)), ?_, fun w => ?_, fun s y hy => ?_,
    fun y => ?_, ?_⟩
  · exact contDiff_const.sub
      (((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const).mul
        (contDiff_const.sub
          (Real.smoothTransition.contDiff.comp ((contDiff_snd.div_const δ).pow 2))))
  · have a0 := Real.smoothTransition.nonneg w.1
    have a1 := Real.smoothTransition.le_one w.1
    have b0 := Real.smoothTransition.nonneg ((w.2 / δ) ^ 2)
    have b1 := Real.smoothTransition.le_one ((w.2 / δ) ^ 2)
    have hl : (0 : ℝ) ≤ 1 - l := by linarith
    have m0 := mul_nonneg (mul_nonneg a0 hl) b0
    have m1 := mul_nonneg (mul_nonneg a0 hl) (sub_nonneg.2 b1)
    have m2 := mul_le_mul_of_nonneg_right a1 hl
    constructor <;> nlinarith
  · have : (1 : ℝ) ≤ (y / δ) ^ 2 := by
      rw [div_pow, one_le_div (by positivity), ← sq_abs y]
      nlinarith
    simp [Real.smoothTransition.one_of_one_le this]
  · simp
  · simp

/-- A factor in `(0, 1]` gives a push along the axis through `a` with direction `u`. -/
theorem exists_discPush_squeeze {q : Fin m ↪ openDisc} {a u : ℂ} (hu : ‖u‖ = 1)
    {c : ℝ × ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (hcpos : ∀ w, 0 < c w ∧ c w ≤ 1) {δ : ℝ}
    (hband : ∀ s y, δ ≤ |y| → c (s, y) = 1) (hc0 : ∀ y, c (0, y) = 1) (hδa : ‖a‖ + δ < 1)
    (hδq : ∀ j, δ ≤ |(axisCoord a u (q j : ℂ)).im|) :
    ∃ P : DiscPush q, ∀ z, P.push 1 z = squeeze a u (fun y => c (1, y)) z :=
  ⟨{  push := fun s => squeeze a u fun y => c (s, y)
      pull := fun s => squeeze a u fun y => 1 / c (s, y)
      contDiff_push := contDiff_squeeze a u hc
      contDiff_pull := fun s => (contDiff_squeeze a u (c := fun w => 1 / c w)
        (contDiff_const.div hc fun w => (hcpos w).1.ne')).comp
          (f := fun z : ℂ => (s, z)) (contDiff_const.prodMk contDiff_id)
      pull_push := fun s z =>
        squeeze_squeeze hu (fun y => one_div_mul_cancel (hcpos (s, y)).1.ne') z
      push_mem := fun s z => mem_ball_zero_iff.2 <| norm_squeeze_lt hu (mem_ball_zero_iff.1 z.2)
        (hcpos _).1.le (hcpos _).2 fun hne => by
          by_contra h'
          exact hne (hband s _ (by linarith [not_lt.1 h']))
      push_fixed := fun s j => squeeze_eq_self hu (hband s _ (hδq j))
      push_zero := fun z => squeeze_eq_self hu (hc0 _) }, fun _ => rfl⟩

/-- For a point `z₀` of the disc apart from the points `q` there is a push whose image at the
time one misses `z₀`. -/
theorem exists_discPush_avoid (q : Fin m ↪ openDisc) (z₀ : openDisc) (h : ∀ j, q j ≠ z₀) :
    ∃ P : DiscPush q, ∀ z : openDisc, P.move 1 z ≠ z₀ := by
  obtain ⟨u, hu, hline⟩ :=
    exists_line_avoiding (z₀ : ℂ) (fun j => (q j : ℂ)) fun j e => h j (Subtype.ext e)
  have hmul : starRingEnd ℂ u * u = 1 := (mul_comm _ _).trans (mul_conj_of_norm_one hu)
  have hz₀ : ‖(z₀ : ℂ)‖ < 1 := mem_ball_zero_iff.1 z₀.2
  obtain ⟨ε, hε, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ ‖(z₀ : ℂ)‖ + ε < 1 :=
    ⟨(1 - ‖(z₀ : ℂ)‖) / 2, by linarith, by linarith⟩
  obtain ⟨a, ha0⟩ : ∃ a : ℂ, a = (z₀ : ℂ) - (ε : ℂ) * u := ⟨_, rfl⟩
  have ha : ‖a‖ < 1 := by
    rw [ha0]
    refine (norm_sub_le _ _).trans_lt ?_
    rw [norm_mul, Complex.norm_real, hu, mul_one, Real.norm_of_nonneg hε.le]
    exact hε2
  have him : ∀ z : ℂ, axisCoord a u z = (z - z₀) * starRingEnd ℂ u + (ε : ℂ) := fun z => by
    rw [axisCoord, ha0]
    linear_combination (ε : ℂ) * mul_conj_of_norm_one hu
  have hy : ∀ j, (axisCoord a u (q j : ℂ)).im ≠ 0 := fun j => by
    rw [him, Complex.add_im, Complex.ofReal_im, add_zero]
    exact hline j
  obtain ⟨δ, hδ, hδa, hδq⟩ := exists_width ha hy
  obtain ⟨c, hc, hcpos, hband, hc0, hc1⟩ :=
    exists_factor (l := ε / 3) hδ (by linarith) (by linarith [norm_nonneg (z₀ : ℂ)])
  obtain ⟨P, hPush⟩ := exists_discPush_squeeze hu hc hcpos hband hc0 hδa hδq
  refine ⟨P, fun z e => ?_⟩
  have e0 : squeeze a u (fun y => c (1, y)) (z : ℂ) = z₀ :=
    (hPush z).symm.trans (congrArg Subtype.val e)
  have e1 := congrArg (axisCoord a u) e0
  rw [axisCoord_squeeze hu, him z₀, sub_self, zero_mul, zero_add] at e1
  have hy0 : (axisCoord a u z).im = 0 := by simpa using congrArg Complex.im e1
  have hx : (axisCoord a u z).re = 3 := by
    have h1 : c (1, (axisCoord a u z).im) * (axisCoord a u z).re = ε := by
      simpa using congrArg Complex.re e1
    rw [hy0, hc1] at h1
    exact mul_left_cancel₀ (by linarith : ε / 3 ≠ 0) (h1.trans (by ring))
  have hz : (z : ℂ) - a = 3 * u := by
    have e2 : axisCoord a u z = 3 := Complex.ext (by simp [hx]) (by simp [hy0])
    rw [← e2, axisCoord, mul_assoc, hmul, mul_one]
  have h3 := norm_sub_le (z : ℂ) a
  rw [hz, norm_mul, hu, mul_one, show ‖(3 : ℂ)‖ = 3 by norm_num] at h3
  linarith [(mem_ball_zero_iff.1 z.2 : ‖(z : ℂ)‖ < 1)]

/-- Insertion of a straight strand over `p i` is a homomorphism of the monoids of isotopy classes
whose values are represented by string links that have this strand straight and are sent back by
deleting it. -/
theorem exists_insertion (p : Fin (n + 1) ↪ openDisc) (i : Fin (n + 1)) :
    ∃ s : StringLinkClass 𝓘(ℝ, ℂ) (interiorPoints (i.succAboveEmb.trans p)) →*
        StringLinkClass 𝓘(ℝ, ℂ) (interiorPoints p),
      ∀ a, ∃ γ : DiscStringLink p, γ.IsStraight i ∧ StringLinkClass.mk γ = s a ∧
        StringLinkClass.mk (γ.sublink i.succAboveEmb) = a := by
  obtain ⟨P, hP⟩ := exists_discPush_avoid (i.succAboveEmb.trans p) (p i)
    fun j e => Fin.succAbove_ne i j (p.injective e)
  refine ⟨insertHom P hP, fun a => ?_⟩
  obtain ⟨γ, rfl⟩ := StringLinkClass.exists_mk_eq a
  exact ⟨inserted P hP γ, isStraight_inserted P hP γ, rfl,
    (congrArg StringLinkClass.mk (sublink_inserted P hP γ)).trans
      (StringLinkClass.mk_eq_mk (P.isotopic_pushed γ))⟩

end FurtherTheory

end
