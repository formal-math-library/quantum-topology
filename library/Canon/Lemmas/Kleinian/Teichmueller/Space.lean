/-
The space of quasiconformal deformations of a group seen on an invariant closed set.
-/
import Canon.Lemmas.Kleinian.Teichmueller.Conjugation
import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# The Teichmüller space of a group on an invariant set

Let `G ≤ PSL(2, ℂ)` leave a set `Λ` of the sphere invariant, `0, 1, ∞ ∈ Λ`.  A deformation is a
normalised quasiconformal homeomorphism of the plane conjugating `G` into Möbius transformations;
two are equivalent when they agree on `Λ`.  The distance of two classes is the least `d` such
that representatives differ by a map of dilatation bound `tanh d`.  This is a complete metric
space, by the normality of normalised quasiconformal maps.

## Main definitions

* `Kleinian.Teichmueller.Frame`: the group with the invariant set.
* `Kleinian.Teichmueller.Deformation`: a deformation.
* `Kleinian.Teichmueller.Space`: the space of classes, with its metric.

## Main results

* `Kleinian.Teichmueller.Deformation.conjugates_congr`: equivalent deformations give the same
  deformed group.
* `Kleinian.Teichmueller.Space.dist_mk_le`: the upper bound for the distance.
* `Kleinian.Teichmueller.Space.exists_mk_of_dist_lt`: almost best representatives.
-/

noncomputable section

open Complex Filter Function Hyperbolic MeasureTheory Metric Set Topology
open scoped MatrixGroups OnePoint ComplexConjugate
open StableMappingClass.Moduli MeasurableRiemann Kleinian.Deformation

namespace Kleinian.Teichmueller

variable {F H : ℂ ≃ₜ ℂ} {d e : ℝ}

/-- `tanh` is monotone. -/
theorem tanh_mono (h : d ≤ e) : Real.tanh d ≤ Real.tanh e := by
  rw [← Real.artanh_le_artanh_iff ⟨Real.neg_one_lt_tanh d, Real.tanh_lt_one d⟩
    ⟨Real.neg_one_lt_tanh e, Real.tanh_lt_one e⟩, Real.artanh_tanh, Real.artanh_tanh]
  exact h

/-- `tanh` is nonnegative on the nonnegative reals. -/
theorem tanh_nonneg (h : 0 ≤ d) : 0 ≤ Real.tanh d := Real.tanh_zero ▸ tanh_mono h

/-- The addition formula of `tanh`. -/
theorem tanh_add (d e : ℝ) :
    Real.tanh (d + e) =
      (Real.tanh d + Real.tanh e) / (1 + Real.tanh d * Real.tanh e) := by
  have h1 := (Real.cosh_pos d).ne'
  have h2 := (Real.cosh_pos e).ne'
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    Real.sinh_add, Real.cosh_add]
  field_simp

/-- The bounds `tanh d` add under composition. -/
theorem isNormalisedQC_trans (hd : 0 ≤ d) (he : 0 ≤ e) (hF : IsNormalisedQC (Real.tanh d) F)
    (hH : IsNormalisedQC (Real.tanh e) H) : IsNormalisedQC (Real.tanh (d + e)) (F.trans H) := by
  rw [tanh_add]
  exact hF.trans hH (tanh_nonneg hd) (Real.tanh_lt_one _) (tanh_nonneg he) (Real.tanh_lt_one _)

/-- The identity is conformal. -/
theorem isNormalisedQC_refl : IsNormalisedQC 0 (Homeomorph.refl ℂ) := by
  obtain ⟨F, p, h0, h1, hp⟩ := exists_solution le_rfl zero_lt_one
    (aestronglyMeasurable_const (b := (0 : ℂ))) (ae_of_all _ fun _ => norm_zero.le)
  have hF : IsNormalisedQC 0 F :=
    ⟨h0, h1, fun _ => 0, p, aestronglyMeasurable_const, ae_of_all _ fun _ => norm_zero.le, hp⟩
  rwa [← hF.eq_refl]

/-- A map of every positive bound is the identity. -/
theorem eq_refl_of_forall_isNormalisedQC (h : ∀ n : ℕ, IsNormalisedQC (1 / (n + 2)) F) :
    F = Homeomorph.refl ℂ := by
  have hk : ∀ n : ℕ, (0 : ℝ) ≤ 1 / (n + 2) ∧ (1 : ℝ) / (n + 2) < 1 := fun n =>
    ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]⟩
  obtain ⟨μ, p, hm, hb, hp⟩ := (h 0).exists_coefficient
  have hz : ∀ᵐ z, ∀ n : ℕ, ‖μ z‖ ≤ 1 / (n + 2 : ℝ) := by
    rw [ae_all_iff]
    intro n
    obtain ⟨ν, r, -, hνb, hr⟩ := (h n).exists_coefficient
    filter_upwards [hνb, coefficient_ae_eq (hk 0).1 (hk 0).2 hm hb (h 0).map_zero (h 0).map_one hp
      hr] with z hz e
    rwa [e]
  refine IsNormalisedQC.eq_refl ⟨(h 0).map_zero, (h 0).map_one, μ, p, hm,
    hz.mono fun z hz => ?_, hp⟩
  have ht : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds ht hz

/-- Maps of small bound move each point little. -/
theorem exists_bound_norm_sub_le (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ F : ℂ ≃ₜ ℂ, IsNormalisedQC δ F → ‖F z - z‖ ≤ ε := by
  by_contra h
  push Not at h
  choose H hH hbad using fun n : ℕ => h (1 / (n + 2)) (by positivity)
  have hle : ∀ {m n : ℕ}, m ≤ n → (1 : ℝ) / (n + 2) ≤ 1 / (m + 2) := fun hmn =>
    one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hhalf : (1 : ℝ) / ((0 : ℕ) + 2) < 1 := by norm_num
  obtain ⟨F, σ, hσ, -, hlim⟩ := IsNormalisedQC.exists_subseq (by positivity) hhalf
    fun n => (hH n).mono (hle n.zero_le)
  have hF : ∀ m : ℕ, IsNormalisedQC (1 / (m + 2)) F := fun m =>
    IsNormalisedQC.of_tendsto (by positivity) (lt_of_le_of_lt (hle m.zero_le) hhalf)
      (fun n => (hH (σ (n + m))).mono (hle ((Nat.le_add_left m n).trans (hσ.id_le _))))
      fun z => (hlim z).1.comp (tendsto_add_atTop_nat m)
  have : Tendsto (fun n => ‖H (σ n) z - z‖) atTop (𝓝 0) := by
    simpa [eq_refl_of_forall_isNormalisedQC hF] using ((hlim z).1.sub_const z).norm
  obtain ⟨n, hn⟩ := (this.eventually (gt_mem_nhds hε)).exists
  exact (hbad (σ n)).not_gt hn

/-- A group of Möbius transformations with an invariant set containing `0`, `1` and `∞`. -/
structure Frame where
  /-- The group. -/
  group : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
  /-- The invariant set. -/
  boundary : Set (OnePoint ℂ)
  zero_mem : ((0 : ℂ) : OnePoint ℂ) ∈ boundary
  one_mem : ((1 : ℂ) : OnePoint ℂ) ∈ boundary
  infty_mem : ∞ ∈ boundary
  mapsTo : ∀ a ∈ group, ∀ x ∈ boundary, sphereMoebius a x ∈ boundary

/-- A deformation: a normalised quasiconformal map conjugating the group into Möbius
transformations. -/
structure Deformation (A : Frame) where
  /-- The map. -/
  map : ℂ ≃ₜ ℂ
  exists_bound : ∃ d, 0 ≤ d ∧ IsNormalisedQC (Real.tanh d) map
  exists_conjugates : ∀ a ∈ A.group, ∃ b, Conjugates map a b

variable {A : Frame} {x y z : Deformation A}

namespace Deformation

/-- A deformation fixes `0`. -/
theorem map_zero (x : Deformation A) : x.map 0 = 0 := x.exists_bound.choose_spec.2.map_zero

/-- A deformation fixes `1`. -/
theorem map_one (x : Deformation A) : x.map 1 = 1 := x.exists_bound.choose_spec.2.map_one

instance : Setoid (Deformation A) where
  r x y := EqOn x.map.onePointCongr y.map.onePointCongr A.boundary
  iseqv := ⟨fun _ => Set.eqOn_refl _ _, Set.EqOn.symm, Set.EqOn.trans⟩

/-- **Equivalent deformations deform the group in the same way.** -/
theorem conjugates_congr (h : x ≈ y) {a b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (ha : a ∈ A.group) (hx : Conjugates x.map a b) : Conjugates y.map a b := by
  obtain ⟨b', hb'⟩ := y.exists_conjugates a ha
  suffices b = b' by rwa [this]
  have key : ∀ u ∈ A.boundary, sphereMoebius b (x.map.onePointCongr u) =
      sphereMoebius b' (y.map.onePointCongr u) := fun u hu => by
    rw [← hx, ← hb']
    exact h (A.mapsTo a ha u hu)
  refine eq_of_three ?_ ?_ (key ∞ A.infty_mem)
  · simpa [onePointCongr_coe, x.map_zero, y.map_zero] using key _ A.zero_mem
  · simpa [onePointCongr_coe, x.map_one, y.map_one] using key _ A.one_mem

/-- A deformation followed by a map conjugating the deformed group. -/
def comp (x : Deformation A) (H : ℂ ≃ₜ ℂ) (hd : 0 ≤ d) (hH : IsNormalisedQC (Real.tanh d) H)
    (hconj : ∀ a ∈ A.group, ∀ b, Conjugates x.map a b → ∃ c, Conjugates H b c) :
    Deformation A where
  map := x.map.trans H
  exists_bound := by
    obtain ⟨e, he, hx⟩ := x.exists_bound
    exact ⟨e + d, add_nonneg he hd, isNormalisedQC_trans he hd hx hH⟩
  exists_conjugates a ha := by
    obtain ⟨b, hb⟩ := x.exists_conjugates a ha
    obtain ⟨c, hc⟩ := hconj a ha b hb
    exact ⟨c, hb.trans hc⟩

/-- The map between two deformations conjugates the deformed group. -/
theorem conjugates_between (x y : Deformation A) :
    ∀ a ∈ A.group, ∀ b, Conjugates x.map a b →
      ∃ c, Conjugates (x.map.symm.trans y.map) b c := fun a ha _ hb =>
  (y.exists_conjugates a ha).imp fun _ hc => hb.symm.trans hc

/-- Some representative of the class of `y` differs from `x` by a map of bound `tanh d`. -/
def Linked (x y : Deformation A) (d : ℝ) : Prop :=
  0 ≤ d ∧ ∃ y' : Deformation A, y' ≈ y ∧ IsNormalisedQC (Real.tanh d) (x.map.symm.trans y'.map)

/-- Being linked depends on the classes only. -/
theorem linked_congr {x' y' : Deformation A} (hx : x ≈ x') (hy : y ≈ y') (h : Linked x y d) :
    Linked x' y' d := by
  obtain ⟨hd, w, hw, hq⟩ := h
  refine ⟨hd, comp x' (x.map.symm.trans w.map) hd hq (fun a ha b hb => conjugates_between x w a ha b
    (conjugates_congr (Setoid.symm hx) ha hb)), fun u hu => ?_, ?_⟩
  · have e : ∀ (f g : ℂ ≃ₜ ℂ) v,
        (f.trans g).onePointCongr v = g.onePointCongr (f.onePointCongr v) := fun f g v => by
      induction v using OnePoint.rec <;> rfl
    change (x'.map.trans (x.map.symm.trans w.map)).onePointCongr u = _
    rw [e, e, ← hx hu, ← hy hu, ← hw hu, ← e x.map, x.map.self_trans_symm]
    congr 1
    induction u using OnePoint.rec <;> rfl
  · convert hq using 1
    exact Homeomorph.ext fun v => by simp [comp]

/-- Being linked is symmetric. -/
theorem Linked.symm (h : Linked x y d) : Linked y x d := by
  obtain ⟨hd, w, hw, hq⟩ := h
  refine linked_congr hw (Setoid.refl x) ⟨hd, x, Setoid.refl x, ?_⟩
  convert hq.symm (tanh_nonneg hd) (Real.tanh_lt_one d) using 1
  exact Homeomorph.ext fun v => by simp

/-- Bounds of linked pairs add. -/
theorem Linked.trans (h : Linked x y d) (h' : Linked y z e) : Linked x z (d + e) := by
  obtain ⟨hd, w, hw, hq⟩ := h
  obtain ⟨he, v, hv, hq'⟩ := linked_congr (Setoid.symm hw) (Setoid.refl z) h'
  refine ⟨add_nonneg hd he, v, hv, ?_⟩
  convert isNormalisedQC_trans hd he hq hq' using 1
  exact Homeomorph.ext fun v => by simp

/-- A deformation is linked to itself with bound `0`. -/
theorem linked_self (x : Deformation A) : Linked x x 0 := ⟨le_rfl, x, Setoid.refl x, by
  rw [Real.tanh_zero, x.map.symm_trans_self]
  exact isNormalisedQC_refl⟩

/-- Any two deformations are linked. -/
theorem exists_linked (x y : Deformation A) : ∃ d, Linked x y d := by
  obtain ⟨d, hd, hx⟩ := x.exists_bound
  obtain ⟨e, he, hy⟩ := y.exists_bound
  exact ⟨d + e, add_nonneg hd he, y, Setoid.refl y,
    isNormalisedQC_trans hd he (hx.symm (tanh_nonneg hd) (Real.tanh_lt_one d)) hy⟩

end Deformation

/-- The space of classes of deformations. -/
def Space (A : Frame) : Type := Quotient (inferInstance : Setoid (Deformation A))

namespace Space

/-- The class of a deformation. -/
def mk (x : Deformation A) : Space A := Quotient.mk _ x

/-- Classes agree exactly for equivalent deformations. -/
theorem mk_eq_mk : mk x = mk y ↔ x ≈ y := Quotient.eq

/-- Every class has a representative. -/
theorem mk_surjective : Surjective (mk (A := A)) := Quotient.mk_surjective

/-- A representative of a class. -/
def rep (w : Space A) : Deformation A := Function.surjInv mk_surjective w

/-- The class of the representative. -/
theorem mk_rep (w : Space A) : mk w.rep = w := Function.surjInv_eq mk_surjective w

/-- The base point. -/
instance : Nonempty (Space A) :=
  ⟨mk ⟨Homeomorph.refl ℂ, ⟨0, le_rfl, by rw [Real.tanh_zero]; exact isNormalisedQC_refl⟩,
    fun a _ => ⟨a, conjugates_refl a⟩⟩⟩

instance : Dist (Space A) where
  dist := Quotient.lift₂ (fun x y => sInf {d | Deformation.Linked x y d}) fun _ _ _ _ hx hy =>
    congrArg sInf <| Set.ext fun _ => ⟨Deformation.linked_congr hx hy,
      Deformation.linked_congr (Setoid.symm hx) (Setoid.symm hy)⟩

/-- The distance of two classes. -/
theorem dist_mk (x y : Deformation A) :
    dist (mk x) (mk y) = sInf {d | Deformation.Linked x y d} := rfl

/-- Linked deformations are close. -/
theorem dist_mk_le_of_linked (h : Deformation.Linked x y d) : dist (mk x) (mk y) ≤ d :=
  csInf_le ⟨0, fun _ h => h.1⟩ h

/-- Close classes are linked. -/
theorem linked_of_dist_lt (h : dist (mk x) (mk y) < d) : Deformation.Linked x y d := by
  obtain ⟨e, ⟨he, w, hw, hq⟩, hed⟩ := exists_lt_of_csInf_lt (Deformation.exists_linked x y) h
  exact ⟨he.trans hed.le, w, hw, hq.mono (tanh_mono hed.le)⟩

/-- Linked deformations at every positive bound agree on the boundary. -/
private theorem equiv_of_linked (h : ∀ d > 0, Deformation.Linked x y d) : x ≈ y := by
  intro u hu
  induction u using OnePoint.rec with
  | infty => rfl
  | coe z =>
    rw [onePointCongr_coe, onePointCongr_coe, OnePoint.coe_eq_coe]
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨δ, hδ, hδe⟩ := exists_bound_norm_sub_le (x.map z) hε
    have hδ' : 0 < min δ (1 / 2) := lt_min hδ (by norm_num)
    have hmem : min δ (1 / 2) ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith [min_le_right δ (1 / 2)]⟩
    obtain ⟨-, w, hw, hq⟩ := h (Real.artanh (min δ (1 / 2))) (Real.artanh_pos ⟨hδ', hmem.2⟩)
    rw [Real.tanh_artanh hmem] at hq
    have he := hw hu
    rw [onePointCongr_coe, onePointCongr_coe, OnePoint.coe_eq_coe] at he
    have := hδe _ (hq.mono (min_le_left _ _))
    simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply] at this
    rw [dist_eq_norm, norm_sub_rev, ← he]
    exact this

instance : MetricSpace (Space A) where
  dist_self x := by
    obtain ⟨x, rfl⟩ := mk_surjective x
    exact le_antisymm (dist_mk_le_of_linked (Deformation.linked_self x))
      (le_csInf (Deformation.exists_linked x x) fun _ h => h.1)
  dist_comm x y := by
    obtain ⟨x, rfl⟩ := mk_surjective x
    obtain ⟨y, rfl⟩ := mk_surjective y
    exact congrArg sInf <| Set.ext fun _ => ⟨Deformation.Linked.symm, Deformation.Linked.symm⟩
  dist_triangle x y z := by
    obtain ⟨x, rfl⟩ := mk_surjective x
    obtain ⟨y, rfl⟩ := mk_surjective y
    obtain ⟨z, rfl⟩ := mk_surjective z
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := dist_mk_le_of_linked ((linked_of_dist_lt (lt_add_of_pos_right (dist (mk x) (mk y))
      (half_pos hε))).trans (linked_of_dist_lt (lt_add_of_pos_right (dist (mk y) (mk z))
      (half_pos hε))))
    linarith
  eq_of_dist_eq_zero {x y} h := by
    obtain ⟨x, rfl⟩ := mk_surjective x
    obtain ⟨y, rfl⟩ := mk_surjective y
    exact mk_eq_mk.2 (equiv_of_linked fun d hd => linked_of_dist_lt (h.trans_lt hd))

/-- The distance is at most the bound of the map between any representatives. -/
theorem dist_mk_le (hd : 0 ≤ d) (h : IsNormalisedQC (Real.tanh d) (x.map.symm.trans y.map)) :
    dist (mk x) (mk y) ≤ d :=
  dist_mk_le_of_linked ⟨hd, y, Setoid.refl y, h⟩

/-- Representatives of almost best bound. -/
theorem exists_mk_of_dist_lt {v : Space A} (h : dist (mk x) v < d) :
    ∃ y, mk y = v ∧ IsNormalisedQC (Real.tanh d) (x.map.symm.trans y.map) := by
  obtain ⟨y, rfl⟩ := mk_surjective v
  obtain ⟨-, w, hw, hq⟩ := linked_of_dist_lt h
  exact ⟨w, mk_eq_mk.2 hw, hq⟩

instance : CompleteSpace (Space A) := by
  set B : ℕ → ℝ := fun n => (1 / 2) ^ n with hB
  refine Metric.complete_of_convergent_controlled_sequences B (fun n => by positivity) fun u hu => ?_
  have hstep : ∀ (n : ℕ) (r : {x : Deformation A // mk x = u n}),
      ∃ y : {x : Deformation A // mk x = u (n + 1)},
        IsNormalisedQC (Real.tanh (B n)) (r.1.map.symm.trans y.1.map) := fun n r => by
    obtain ⟨y, hy, hq⟩ := exists_mk_of_dist_lt (x := r.1) (v := u (n + 1))
      (by rw [r.2]; exact hu n n (n + 1) le_rfl n.le_succ)
    exact ⟨⟨y, hy⟩, hq⟩
  choose step hstep using hstep
  obtain ⟨x₀, hx₀⟩ := mk_surjective (u 0)
  let r : ∀ n, {x : Deformation A // mk x = u n} := fun n => Nat.rec ⟨x₀, hx₀⟩ step n
  set f : ℕ → ℂ ≃ₜ ℂ := fun n => (r n).1.map with hf
  have hbetween : ∀ m j, IsNormalisedQC (Real.tanh (2 * B m - 2 * B (m + j)))
      ((f m).symm.trans (f (m + j))) := by
    intro m j
    induction j with
    | zero =>
      rw [add_zero, sub_self, Real.tanh_zero, (f m).symm_trans_self]
      exact isNormalisedQC_refl
    | succ j ih =>
      have hmono : B (m + j) ≤ B m := pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (Nat.le_add_right m j)
      have hs : 2 * B m - 2 * B (m + (j + 1)) = 2 * B m - 2 * B (m + j) + B (m + j) := by
        simp only [hB]
        ring
      rw [hs]
      convert isNormalisedQC_trans (by linarith) (by positivity) ih (hstep (m + j) (r (m + j)))
        using 1
      exact Homeomorph.ext fun v => by simp [hf, r, show m + (j + 1) = m + j + 1 from rfl]
  have hbound : ∀ m n, m ≤ n → IsNormalisedQC (Real.tanh (2 * B m)) ((f m).symm.trans (f n)) :=
    fun m n hmn => by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmn
      exact (hbetween m j).mono (tanh_mono (by have : 0 ≤ B (m + j) := by positivity
                                               linarith))
  obtain ⟨D, hD, h0⟩ := x₀.exists_bound
  have hall : ∀ n, IsNormalisedQC (Real.tanh (D + 2 * B 0)) (f n) := fun n => by
    convert isNormalisedQC_trans hD (by positivity) h0 (hbound 0 n n.zero_le) using 1
    exact Homeomorph.ext fun v => by simp [hf, r]
  have hK : 0 ≤ Real.tanh (D + 2 * B 0) := tanh_nonneg (by positivity)
  obtain ⟨F, σ, hσ, hFq, hlim⟩ := IsNormalisedQC.exists_subseq hK (Real.tanh_lt_one _) hall
  let w : Deformation A :=
    { map := F
      exists_bound := ⟨_, by positivity, hFq⟩
      exists_conjugates := fun a ha => by
        choose b hb using fun n => (r (σ n)).1.exists_conjugates a ha
        exact exists_conjugates_of_tendsto hK (Real.tanh_lt_one _) (fun n => hall (σ n)) hlim hb }
  refine ⟨mk w, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 2 by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨N, fun n hn => ?_⟩
  have hq : IsNormalisedQC (Real.tanh (2 * B n)) ((f n).symm.trans F) :=
    IsNormalisedQC.of_tendsto (tanh_nonneg (by positivity)) (Real.tanh_lt_one _)
      (H := fun j => (f n).symm.trans (f (σ (j + n))))
      (fun j => hbound n _ ((Nat.le_add_left n j).trans (hσ.id_le _)))
      fun z => ((hlim _).1.comp (tendsto_add_atTop_nat n))
  rw [← (r n).2]
  calc dist (mk (r n).1) (mk w) ≤ 2 * B n := dist_mk_le (by positivity) hq
    _ ≤ 2 * B N := by
      gcongr
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    _ < ε := by simp only [hB]; linarith

end Space

end Kleinian.Teichmueller
