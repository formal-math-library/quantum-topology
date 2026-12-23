/-
Loops of the strands of one component.
-/
import Canon.Lemmas.Lasagna.CableBraid.Reduction.LineLoops
import Canon.Lemmas.Lasagna.CableBraid.Reduction.MixedLoops
import Canon.Lemmas.Lasagna.CableBraid.Reduction.SwapLabels

/-!
# Loops that move one component

The strands of one component stand on the real diameter of the disc, first those directed against
it, from the outermost one, then those directed like it.  Carrying the plane onto the disc so that
`1, …, n` go to these places makes the configurations of `n` points of the plane those of the
strands of the component, so if the maps of the full turns of all neighbours are trivial, those of
all loops are.

## Main definitions and results

* `Lasagna.Strand.rank`, `Lasagna.Strand.atRank`: the order of the strands on the diameter.
* `Lasagna.componentEmbed`: configurations in the plane as configurations of one component.
* `Lasagna.neighbourTwist`: the full turn of two neighbours.
* `Lasagna.mem_of_neighbourTwist`: what the full turns generate.
* `Lasagna.Theory.classMap_eq_id_of_neighbourTwist`: the reduction.
-/

open Metric Set Function
open ConfigurationSpace (natTuple)

noncomputable section

namespace Lasagna

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3)))
    (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {k : (Fin m → ℕ) × (Fin m → ℕ)}

namespace Strand

/-- The number of strands of the component to the left of a strand. -/
def rank (a : Strand k) : ℕ :=
  Sum.elim (fun j : Fin (k.1 a.1) => k.2 a.1 + j.val)
    (fun j : Fin (k.2 a.1) => k.2 a.1 - 1 - j.val) a.2

theorem rank_lt {a : Strand k} {l : Fin m} (h : a.1 = l) : a.rank < k.2 l + k.1 l := by
  subst h
  obtain ⟨l, j | j⟩ := a <;> simp only [rank, Sum.elim_inl, Sum.elim_inr] <;> omega

/-- The strand of a component with a given rank. -/
def atRank (l : Fin m) (i : Fin (k.2 l + k.1 l)) : Strand k :=
  if h : (i : ℕ) < k.2 l then ⟨l, Sum.inr ⟨k.2 l - 1 - i, by omega⟩⟩
  else ⟨l, Sum.inl ⟨i - k.2 l, by omega⟩⟩

theorem fst_atRank (l : Fin m) (i : Fin (k.2 l + k.1 l)) : (atRank l i).1 = l := by
  unfold atRank
  split_ifs <;> rfl

theorem rank_atRank (l : Fin m) (i : Fin (k.2 l + k.1 l)) : (atRank l i).rank = i := by
  unfold atRank
  split_ifs <;> simp only [rank, Sum.elim_inl, Sum.elim_inr] <;> omega

theorem atRank_rank {a : Strand k} {l : Fin m} (h : a.1 = l) :
    atRank l ⟨a.rank, rank_lt h⟩ = a := by
  subst h
  obtain ⟨l, j | j⟩ := a
  · have h : ¬ k.2 l + j.val < k.2 l := by omega
    simp [atRank, rank, h]
  · have h : k.2 l - 1 - j.val < k.2 l := by omega
    simp [atRank, rank, h]
    exact Fin.ext (show k.2 l - 1 - (k.2 l - 1 - j.val) = j.val by omega)

theorem discPlace_rank (a : Strand k) : discPlace (k.2 a.1) ((a.rank : ℂ) + 1) = a.point := by
  obtain ⟨l, j | j⟩ := a
  · exact discPlace_add _ _
  · exact discPlace_sub j.2

theorem ofReal_re_point (a : Strand k) : (a.point.re : ℂ) = a.point := by
  obtain ⟨l, j | j⟩ := a <;> simp [point]

theorem copyRadius_lt {i j : ℕ} (h : i < j) : copyRadius i < copyRadius j := by
  have h' : (i : ℝ) < j := by exact_mod_cast h
  rw [copyRadius, copyRadius, div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem point_atRank_lt (l : Fin m) (i : Fin (k.2 l + k.1 l - 1)) :
    (atRank l (lineFst i)).point.re < (atRank l (lineSnd i)).point.re := by
  unfold atRank lineFst lineSnd
  dsimp only
  split_ifs with h h'
  · simp only [point, Sum.elim_inr, Complex.neg_re, Complex.ofReal_re]
    linarith [copyRadius_lt (show k.2 l - 1 - (i.val + 1) < k.2 l - 1 - i.val by omega)]
  · simp only [point, Sum.elim_inr, Sum.elim_inl, Complex.neg_re, Complex.ofReal_re]
    linarith [copyRadius_pos (k.2 l - 1 - i.val), copyRadius_pos (i.val + 1 - k.2 l)]
  · omega
  · simp only [point, Sum.elim_inl, Complex.ofReal_re]
    exact copyRadius_lt (by omega)

end Strand

/-- Places for the strands of one component, the others resting. -/
def componentTuple (l : Fin m) (w : Fin (k.2 l + k.1 l) → ℂ) (a : Strand k) : ℂ :=
  if h : a.1 = l then w ⟨a.rank, Strand.rank_lt h⟩ else a.point

theorem componentTuple_mem {l : Fin m} {w : Fin (k.2 l + k.1 l) → ℂ} (hn : ∀ i, ‖w i‖ < 1)
    (hi : Injective w) : componentTuple l w ∈ strandConfigurations k := by
  refine ⟨fun a => ?_, fun a b hab h => ?_⟩
  · unfold componentTuple
    split_ifs
    exacts [hn _, norm_point_lt_one a]
  · unfold componentTuple at h
    by_cases ha : a.1 = l
    · rw [dif_pos ha, dif_pos (hab.symm.trans ha)] at h
      have e := congrArg (Strand.atRank l) (hi h)
      rwa [Strand.atRank_rank ha, Strand.atRank_rank (hab.symm.trans ha)] at e
    · rw [dif_neg ha, dif_neg (hab ▸ ha)] at h
      exact Strand.point_injective hab h

theorem continuous_componentTuple {X : Type*} [TopologicalSpace X] (l : Fin m)
    {w : X → Fin (k.2 l + k.1 l) → ℂ} (hw : Continuous w) :
    Continuous fun x => componentTuple l (w x) :=
  continuous_pi fun a => by
    unfold componentTuple
    split_ifs
    exacts [(continuous_apply _).comp hw, continuous_const]

/-- Configurations in the plane as configurations of the strands of one component. -/
def componentEmbed (l : Fin m) :
    C(TopCat.configurationSpace (Fin (k.2 l + k.1 l)) ℂ, strandConfigurations k) :=
  ⟨fun w => ⟨componentTuple l fun i => discPlace (k.2 l) (w.1 i),
      componentTuple_mem (fun _ => norm_discPlace_lt_one _ _)
        ((injective_discPlace _).comp w.2)⟩,
    Continuous.subtype_mk (continuous_componentTuple l (continuous_pi fun i =>
      (continuous_discPlace _).comp (UnorderedConfigurationSpace.continuous_entry i))) _⟩

theorem componentEmbed_natTuple (l : Fin m) :
    componentEmbed l (natTuple (k.2 l + k.1 l)) = (1 : CablePerm k).conf := by
  refine Subtype.ext (funext fun a => ?_)
  show componentTuple l (fun i => discPlace (k.2 l) ((natTuple (k.2 l + k.1 l)).1 i)) a =
    ((1 : CablePerm k).onStrands a).point
  rw [CablePerm.onStrands_one, componentTuple]
  split_ifs with h
  · subst h
    exact Strand.discPlace_rank a
  · rfl

/-- The configuration in the plane of the strands of one component. -/
def componentRead (l : Fin m) :
    C(strandConfigurations k, TopCat.configurationSpace (Fin (k.2 l + k.1 l)) ℂ) :=
  ⟨fun Q => ⟨fun i => discUnplace (k.2 l) (Q.1 (Strand.atRank l i)), fun i j h => by
      have e := congrArg (discPlace (k.2 l)) h
      dsimp only at e
      rw [discPlace_discUnplace _ (Q.2.1 _), discPlace_discUnplace _ (Q.2.1 _)] at e
      have e' := congrArg Strand.rank
        (Q.2.2 _ _ ((Strand.fst_atRank l i).trans (Strand.fst_atRank l j).symm) e)
      rw [Strand.rank_atRank, Strand.rank_atRank] at e'
      exact Fin.ext e'⟩,
    UnorderedConfigurationSpace.continuous_tuple fun i =>
      (continuousOn_discUnplace _).comp_continuous
        ((continuous_apply (Strand.atRank l i)).comp continuous_subtype_val) fun Q => Q.2.1 _⟩

theorem componentEmbed_componentRead {l : Fin m} {Q : strandConfigurations k}
    (h : ∀ a : Strand k, a.1 ≠ l → Q.1 a = a.point) :
    componentEmbed l (componentRead l Q) = Q := by
  refine Subtype.ext (funext fun a => ?_)
  show componentTuple l (fun i => discPlace _ (discUnplace _ (Q.1 (Strand.atRank l i)))) a = _
  rw [componentTuple]
  split_ifs with ha
  · rw [Strand.atRank_rank ha, discPlace_discUnplace _ (Q.2.1 a)]
  · exact (h a ha).symm

theorem componentRead_conf (l : Fin m) :
    componentRead l (1 : CablePerm k).conf = natTuple (k.2 l + k.1 l) := by
  refine Subtype.ext (funext fun i => ?_)
  show discUnplace _ (((1 : CablePerm k).onStrands (Strand.atRank l i)).point) = _
  rw [CablePerm.onStrands_one, ← Strand.discPlace_rank, Strand.fst_atRank,
    discUnplace_discPlace, Strand.rank_atRank]
  rfl

/-- The places on the diameter of the strands of one component. -/
def componentPlaces (l : Fin m) (i : Fin (k.2 l + k.1 l)) : ℝ :=
  (Strand.atRank l i).point.re

theorem injective_componentPlaces (l : Fin m) : Injective (componentPlaces (k := k) l) := by
  intro i j h
  have e : (Strand.atRank l i).point = (Strand.atRank l j).point := by
    rw [← Strand.ofReal_re_point, ← Strand.ofReal_re_point (Strand.atRank l j)]
    exact congrArg ((↑) : ℝ → ℂ) h
  have e' := congrArg Strand.rank
    (Strand.point_injective ((Strand.fst_atRank l i).trans (Strand.fst_atRank l j).symm) e)
  rw [Strand.rank_atRank, Strand.rank_atRank] at e'
  exact Fin.ext e'

theorem componentTuple_componentPlaces (l : Fin m) :
    componentTuple (k := k) l (fun i => (componentPlaces l i : ℂ)) = Strand.point := by
  refine funext fun a => ?_
  rw [componentTuple]
  split_ifs with h
  · rw [componentPlaces, Strand.atRank_rank h, Strand.ofReal_re_point]
  · rfl

theorem discPlace_linePlaces (l : Fin m) (i : Fin (k.2 l + k.1 l)) :
    discPlace (k.2 l) (linePlaces i) = (componentPlaces (k := k) l i : ℂ) := by
  have h := Strand.discPlace_rank (Strand.atRank l i)
  rw [Strand.fst_atRank, Strand.rank_atRank] at h
  rw [componentPlaces, Strand.ofReal_re_point, ← h, linePlaces]
  push_cast
  rfl

theorem componentPlaces_lt (l : Fin m) (i : Fin (k.2 l + k.1 l - 1)) :
    componentPlaces l (lineFst i) < componentPlaces l (lineSnd i) :=
  Strand.point_atRank_lt l i

/-- The places of the strands of a component increase with the rank. -/
theorem strictMono_componentPlaces (l : Fin m) : StrictMono (componentPlaces (k := k) l) := by
  intro i j hij
  have hij' : (i : ℕ) < j := hij
  unfold componentPlaces Strand.atRank
  split_ifs with h h'
  · simp only [Strand.point, Sum.elim_inr, Complex.neg_re, Complex.ofReal_re]
    linarith [Strand.copyRadius_lt (show k.2 l - 1 - j < k.2 l - 1 - i by omega)]
  · simp only [Strand.point, Sum.elim_inr, Sum.elim_inl, Complex.neg_re, Complex.ofReal_re]
    linarith [Strand.copyRadius_pos (k.2 l - 1 - i), Strand.copyRadius_pos (j - k.2 l)]
  · omega
  · simp only [Strand.point, Sum.elim_inl, Complex.ofReal_re]
    exact Strand.copyRadius_lt (by omega)

theorem abs_componentPlaces_lt_one (l : Fin m) (i : Fin (k.2 l + k.1 l)) :
    |componentPlaces (k := k) l i| < 1 :=
  (Complex.abs_re_le_norm _).trans_lt (norm_point_lt_one _)

/-- **The full turn of two neighbours** of one component about their midpoint. -/
def neighbourTwist (l : Fin m) (i : Fin (k.2 l + k.1 l - 1)) :
    Path (1 : CablePerm k).conf (1 : CablePerm k).conf where
  toFun u := ⟨componentTuple l (exchangePoint (componentPlaces l) (lineFst i) (lineSnd i)
      (circlePlace (2 * u))),
    componentTuple_mem
      (norm_exchangePoint_lt_one (abs_componentPlaces_lt_one l) _ _ (norm_circlePlace _))
      (injective_exchangePoint (injective_componentPlaces l) (componentPlaces_lt l i)
        (norm_circlePlace _))⟩
  continuous_toFun := Continuous.subtype_mk (continuous_componentTuple l (continuous_pi fun c => by
    have hc : Continuous fun u : unitInterval => circlePlace (2 * (u : ℝ)) :=
      Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_subtype_val))).mul continuous_const)
    unfold exchangePoint
    split_ifs
    exacts [continuous_const.sub (hc.mul continuous_const),
      continuous_const.add (hc.mul continuous_const), continuous_const])) _
  source' := Subtype.ext (funext fun a => by
    show componentTuple l _ a = ((1 : CablePerm k).onStrands a).point
    rw [CablePerm.onStrands_one,
      show circlePlace (2 * ((0 : unitInterval) : ℝ)) = 1 by simp [circlePlace],
      exchangePoint_one, componentTuple_componentPlaces])
  target' := Subtype.ext (funext fun a => by
    show componentTuple l _ a = ((1 : CablePerm k).onStrands a).point
    rw [CablePerm.onStrands_one, show circlePlace (2 * ((1 : unitInterval) : ℝ)) = 1 by
      rw [circlePlace, Icc.coe_one]; push_cast; rw [show (Real.pi : ℂ) * (2 * 1) * Complex.I =
        2 * Real.pi * Complex.I by ring, Complex.exp_two_pi_mul_I],
      exchangePoint_one, componentTuple_componentPlaces])

/-- The turn at `1, …, n` carried to the disc is homotopic to the full turn in the disc. -/
theorem componentEmbed_lineFullTurn (l : Fin m) (i : Fin (k.2 l + k.1 l - 1)) :
    ((Path.Homotopic.Quotient.mk (lineFullTurn i)).map (componentEmbed l)).cast
        (componentEmbed_natTuple l).symm (componentEmbed_natTuple l).symm =
      Path.Homotopic.Quotient.mk (neighbourTwist l i) := by
  let z : unitInterval → ℂ := fun u => circlePlace (2 * (u : ℝ))
  let X : unitInterval → Fin (k.2 l + k.1 l) → ℂ := fun u c =>
    discPlace (k.2 l) (exchangePoint linePlaces (lineFst i) (lineSnd i) (z u) c)
  let Y : unitInterval → Fin (k.2 l + k.1 l) → ℂ := fun u c =>
    exchangePoint (componentPlaces l) (lineFst i) (lineSnd i) (z u) c
  let B : unitInterval × unitInterval → Fin (k.2 l + k.1 l) → ℂ := fun p c =>
    (1 - (p.1 : ℝ)) • X p.2 c + (p.1 : ℝ) • Y p.2 c
  have hB : ∀ p, componentTuple l (B p) ∈ strandConfigurations k := fun p => by
    refine componentTuple_mem (fun c => ?_)
      (injective_exchangePoint_interpolation (injective_componentPlaces l) (linePlaces_lt i)
        (componentPlaces_lt l i) (discPlace_linePlaces l) (fun w => im_discPlace_div_im _)
        (norm_circlePlace _) p.1.2)
    have hx : X p.2 c ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (norm_discPlace_lt_one _ _)
    have hy : Y p.2 c ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2
      (norm_exchangePoint_lt_one (abs_componentPlaces_lt_one l) _ _ (norm_circlePlace _) c)
    exact mem_ball_zero_iff.1 (convex_ball _ _ hx hy (by linarith [p.1.2.2]) p.1.2.1 (by ring))
  have hz : Continuous z := Complex.continuous_exp.comp
    ((continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_subtype_val))).mul continuous_const)
  have hex : ∀ (x : Fin (k.2 l + k.1 l) → ℝ) c, Continuous fun p : unitInterval × unitInterval =>
      exchangePoint x (lineFst i) (lineSnd i) (z p.2) c := fun x c => by
    unfold exchangePoint
    split_ifs
    exacts [continuous_const.sub ((hz.comp continuous_snd).mul continuous_const),
      continuous_const.add ((hz.comp continuous_snd).mul continuous_const), continuous_const]
  have hcB : Continuous fun p => (⟨componentTuple l (B p), hB p⟩ : strandConfigurations k) :=
    Continuous.subtype_mk (continuous_componentTuple l (continuous_pi fun c =>
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        ((continuous_discPlace _).comp (hex _ c))).add
        ((continuous_subtype_val.comp continuous_fst).smul (hex _ c)))) _
  have hX : ∀ u, z u = 1 → X u = Y u := fun u hu => funext fun c => by
    simp only [X, Y, hu, exchangePoint_one, discPlace_linePlaces]
  refine Path.Homotopic.Quotient.eq.2 ⟨{
    toFun := fun p => ⟨componentTuple l (B p), hB p⟩
    continuous_toFun := hcB
    map_zero_left := fun u => Subtype.ext ((congrArg (componentTuple l) (funext fun c => ?_) :
      componentTuple l (B (0, u)) = componentTuple l (X u)))
    map_one_left := fun u => Subtype.ext ((congrArg (componentTuple l) (funext fun c => ?_) :
      componentTuple l (B (1, u)) = componentTuple l (Y u)))
    prop' := fun s u hu => Subtype.ext ((congrArg (componentTuple l) (funext fun c => ?_) :
      componentTuple l (B (s, u)) = componentTuple l (X u))) }⟩
  · simp [B, X, z]
  · simp [B, Y, z]
  · have hu1 : z u = 1 := by
      rcases hu with rfl | hu
      · simp [z, circlePlace]
      · rw [mem_singleton_iff] at hu
        subst hu
        simp only [z, Icc.coe_one, circlePlace]
        push_cast
        rw [show (Real.pi : ℂ) * (2 * 1) * Complex.I = 2 * Real.pi * Complex.I by ring,
          Complex.exp_two_pi_mul_I]
    show (1 - (s : ℝ)) • X u c + (s : ℝ) • Y u c = X u c
    rw [← hX u hu1, ← add_smul, sub_add_cancel, one_smul]

theorem componentEmbed_swapLabels {l : Fin m} (i : Fin (k.2 l + k.1 l - 1)) {τ : CablePerm k}
    (hτ : τ.onStrands = Equiv.swap (Strand.atRank l (lineFst i)) (Strand.atRank l (lineSnd i)))
    (w : TopCat.configurationSpace (Fin (k.2 l + k.1 l)) ℂ) :
    componentEmbed l (swapLabels i w) = confRelabel τ (componentEmbed l w) := by
  refine Subtype.ext (funext fun a => ?_)
  show componentTuple l (fun c => discPlace (k.2 l) (w.1 (Equiv.swap (lineFst i) (lineSnd i) c)))
      a = componentTuple l (fun c => discPlace (k.2 l) (w.1 c)) (τ.onStrands a)
  rw [hτ]
  by_cases h : a.1 = l
  · have key : Equiv.swap (Strand.atRank l (lineFst i)) (Strand.atRank l (lineSnd i)) a =
        Strand.atRank l (Equiv.swap (lineFst i) (lineSnd i) ⟨a.rank, Strand.rank_lt h⟩) := by
      have hinj : Injective (Strand.atRank (k := k) l) := fun x y e => Fin.ext (by
        have := congrArg Strand.rank e
        rwa [Strand.rank_atRank, Strand.rank_atRank] at this)
      rw [hinj.map_swap, Strand.atRank_rank h]
    rw [key]
    simp only [componentTuple, dif_pos h, dif_pos (Strand.fst_atRank l _)]
    exact congrArg (fun x => discPlace (k.2 l) (w.1 x)) (Fin.ext (Strand.rank_atRank l _).symm)
  · rw [Equiv.swap_apply_of_ne_of_ne (fun e => h ((congrArg Sigma.fst e).trans
      (Strand.fst_atRank l _))) (fun e => h ((congrArg Sigma.fst e).trans (Strand.fst_atRank l _)))]
    simp only [componentTuple, dif_neg h]

theorem Strand.isLeft_iff (a : Strand k) : a.2.isLeft = true ↔ k.2 a.1 ≤ a.rank := by
  obtain ⟨l, j | j⟩ := a <;> simp [Strand.rank]
  omega

/-- **Loops that move one component lie in every subgroup** that contains the full turns of the
neighbours of that component and is stable under conjugation along paths to exchanged places. -/
theorem mem_of_neighbourTwist {l : Fin m}
    {H : Subgroup (FundamentalGroup (strandConfigurations k) (1 : CablePerm k).conf)}
    (hturn : ∀ i : Fin (k.2 l + k.1 l - 1),
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (neighbourTwist l i)) ∈ H)
    (hconj : ∀ (τ : CablePerm k), τ * τ = 1 →
      ∀ (α : Path.Homotopic.Quotient (1 : CablePerm k).conf τ.conf)
        (c : Path.Homotopic.Quotient (1 : CablePerm k).conf (1 : CablePerm k).conf),
        FundamentalGroup.fromPath c ∈ H →
        FundamentalGroup.fromPath ((α.trans ((c.map (confRelabel τ)).cast (confRelabel_one_conf τ)
          (confRelabel_one_conf τ))).trans α.symm) ∈ H)
    (p : Path (1 : CablePerm k).conf (1 : CablePerm k).conf)
    (hp : ∀ u a, a.1 ≠ l → (p u).1 a = (1 : CablePerm k).conf.1 a) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) ∈ H := by
  let f := FundamentalGroup.mapOfEq (componentEmbed l) (componentEmbed_natTuple (k := k) l)
  have htop : H.comap f = ⊤ := by
    refine eq_top_of_lineTurns (q := k.2 l) _ (fun i => ?_) (fun i hi δ y hy => ?_)
    · rw [Subgroup.mem_comap, FundamentalGroup.mapOfEq_apply]
      show FundamentalGroup.fromPath
        (((Path.Homotopic.Quotient.mk (lineFullTurn i)).map _).cast _ _) ∈ H
      rw [componentEmbed_lineFullTurn]
      exact hturn i
    · obtain ⟨τ, hτ2, hτ⟩ := exists_onStrands_eq_swap
        (a := Strand.atRank l (lineFst i)) (b := Strand.atRank (k := k) l (lineSnd i))
        ((Strand.fst_atRank l _).trans (Strand.fst_atRank l _).symm) (by
          rw [Bool.eq_iff_iff, Strand.isLeft_iff, Strand.isLeft_iff, Strand.fst_atRank,
            Strand.fst_atRank, Strand.rank_atRank, Strand.rank_atRank]
          show k.2 l ≤ (i : ℕ) ↔ k.2 l ≤ (i : ℕ) + 1
          omega)
      have e : τ.conf = componentEmbed l (swapLabels i (natTuple _)) := by
        rw [componentEmbed_swapLabels i hτ, componentEmbed_natTuple, confRelabel_conf, one_mul]
      rw [Subgroup.mem_comap, FundamentalGroup.mapOfEq_apply] at hy ⊢
      refine Eq.mp (congrArg (fun q => FundamentalGroup.fromPath q ∈ H) ?_) (hconj τ hτ2
        (((Path.Homotopic.Quotient.mk δ).map (componentEmbed l)).cast
          (componentEmbed_natTuple l).symm e) _ hy)
      induction y using Path.Homotopic.Quotient.ind with
      | mk g =>
      refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun u => ?_)).symm
      simp only [Path.cast_coe, Path.map_coe, comp_apply, Path.trans_apply]
      split_ifs <;> first | rfl | exact componentEmbed_swapLabels i hτ _
  have hmem : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((p.map (componentRead l).continuous).cast (componentRead_conf l).symm
        (componentRead_conf l).symm)) ∈ H.comap f := htop ▸ Subgroup.mem_top _
  rw [Subgroup.mem_comap, FundamentalGroup.mapOfEq_apply] at hmem
  refine Eq.mp (congrArg (fun q => FundamentalGroup.fromPath q ∈ H) ?_) hmem
  refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun u => ?_))
  exact componentEmbed_componentRead fun a ha =>
    (hp u a ha).trans (congrArg Strand.point (CablePerm.onStrands_one a))

namespace Theory

variable {A : Theory.{v} R N} {T : Knot.Tube L}

/-- The loops whose maps are trivial in all bidegrees. -/
def trivialLoops (A : Theory.{v} R N) (T : Knot.Tube L) (k : (Fin m → ℕ) × (Fin m → ℕ)) :
    Subgroup (FundamentalGroup (strandConfigurations k) (1 : CablePerm k).conf) where
  carrier := {g | ∀ d, A.classMap T (FundamentalGroup.toPath g) d = LinearMap.id}
  mul_mem' {p q} hp hq d := by
    show A.classMap T ((FundamentalGroup.toPath q).trans (FundamentalGroup.toPath p)) d = _
    rw [classMap_loop_trans, hp d, hq d, LinearMap.id_comp]
  one_mem' d := classMap_refl d
  inv_mem' {p} hp d := by
    have h := classMap_loop_trans (A := A) (T := T) (FundamentalGroup.toPath p)
      (FundamentalGroup.toPath p).symm d
    rw [Path.Homotopic.Quotient.trans_symm, classMap_refl, hp d, LinearMap.comp_id] at h
    exact h.symm

/-- **If the full turns of neighbours act trivially, so do all loops.** -/
theorem classMap_eq_id_of_neighbourTwist
    (h : ∀ (l : Fin m) (i : Fin (k.2 l + k.1 l - 1)) (d : ℤ × ℤ),
      A.classMap T (Path.Homotopic.Quotient.mk (neighbourTwist l i)) d = LinearMap.id)
    (q : Path.Homotopic.Quotient (1 : CablePerm k).conf (1 : CablePerm k).conf) (d : ℤ × ℤ) :
    A.classMap T q d = LinearMap.id := by
  refine classMap_eq_id_of_components d (fun l p hp => ?_) q
  exact mem_of_neighbourTwist (H := trivialLoops A T k) (fun i d => h l i d)
    (fun τ hτ α c hc d => classMap_conj hτ d α c (hc d)) p hp d

end Theory

end Lasagna

end
