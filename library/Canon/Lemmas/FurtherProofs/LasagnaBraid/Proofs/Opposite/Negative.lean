/-
Loops of the strands directed against a component, left of its middle.
-/
import Canon.Lemmas.Lasagna.CableBraid.Reduction.ComponentLoops

/-!
# Loops of the strands against the component

Configurations of `q` points of the plane, squeezed left of `q + 1/2`, are configurations of the
`q` strands directed against a component, the others resting.  So if the full turns of neighbours
among these strands act as the identity, so does every loop that moves them alone at real parts at
most `-1/2`.

## Main definitions and results

* `FurtherProofs.LasagnaBraid.Opposite.squashLeft`, `…negativeEmbed`: the embedding.
* `FurtherProofs.LasagnaBraid.Opposite.classMap_eq_id_of_negative`: such loops act trivially.
-/

open Metric Set Function
open ConfigurationSpace (natTuple)
open Lasagna

noncomputable section

namespace FurtherProofs.LasagnaBraid.Opposite

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3)))
    (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} {l : Fin m}

/-- The plane carried left of `q + 1/2`, fixed up to the real part `q`. -/
def squashLeft (q : ℕ) (z : ℂ) : ℂ :=
  ⟨min z.re q + max (z.re - q) 0 / (2 * (1 + max (z.re - q) 0)), z.im⟩

/-- The squeezed plane is left of `q + 1/2`. -/
theorem squashLeft_re_lt (q : ℕ) (z : ℂ) : (squashLeft q z).re < q + 1 / 2 := by
  have ht : 0 ≤ max (z.re - q) 0 := le_max_right _ _
  have h1 : max (z.re - q) 0 / (2 * (1 + max (z.re - q) 0)) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h2 := min_le_right z.re (q : ℝ)
  simp only [squashLeft]
  linarith

/-- The squeezing fixes the points up to the real part `q`. -/
theorem squashLeft_of_le (q : ℕ) {z : ℂ} (h : z.re ≤ q) : squashLeft q z = z := by
  apply Complex.ext <;> simp [squashLeft, h]

/-- The squeezing is injective. -/
theorem squashLeft_injective (q : ℕ) : Injective (squashLeft q) := by
  intro z z' e
  simp only [squashLeft, Complex.mk.injEq] at e
  refine Complex.ext ?_ e.2
  have h := e.1
  rcases le_or_gt z.re q with a | a <;> rcases le_or_gt z'.re q with b | b
  · simpa [a, b, max_eq_right (sub_nonpos.2 a), max_eq_right (sub_nonpos.2 b)] using h
  · rw [min_eq_left a, min_eq_right b.le, max_eq_right (sub_nonpos.2 a),
      max_eq_left (sub_nonneg.2 b.le), zero_div, add_zero] at h
    have : 0 < (z'.re - q) / (2 * (1 + (z'.re - q))) :=
      div_pos (sub_pos.2 b) (by linarith)
    linarith
  · rw [min_eq_left b, min_eq_right a.le, max_eq_right (sub_nonpos.2 b),
      max_eq_left (sub_nonneg.2 a.le), zero_div, add_zero] at h
    have : 0 < (z.re - q) / (2 * (1 + (z.re - q))) := div_pos (sub_pos.2 a) (by linarith)
    linarith
  · rw [min_eq_right a.le, min_eq_right b.le, max_eq_left (sub_nonneg.2 a.le),
      max_eq_left (sub_nonneg.2 b.le), add_right_inj,
      div_eq_div_iff (by linarith) (by linarith)] at h
    linarith

/-- The squeezing is continuous. -/
theorem continuous_squashLeft (q : ℕ) : Continuous (squashLeft q) := by
  have ht : Continuous fun z : ℂ => max (z.re - (q : ℝ)) 0 :=
    (Complex.continuous_re.sub continuous_const).max continuous_const
  exact Complex.equivRealProdCLM.symm.continuous.comp
    (((Complex.continuous_re.min continuous_const).add
      (ht.div (continuous_const.mul (continuous_const.add ht)) fun z =>
        (mul_pos two_pos (add_pos_of_pos_of_nonneg one_pos (le_max_right _ _))).ne')).prodMk
      Complex.continuous_im)

/-- The places of all strands of the component from those of the strands against it. -/
def negativeTuple (l : Fin m) (w : Fin (k.2 l) → ℂ) (i : Fin (k.2 l + k.1 l)) : ℂ :=
  if h : (i : ℕ) < k.2 l then squashLeft (k.2 l) (w ⟨i, h⟩) else (i : ℕ) + 1

/-- The places of all strands of the component stay distinct. -/
theorem injective_negativeTuple (l : Fin m) {w : Fin (k.2 l) → ℂ} (hw : Injective w) :
    Injective (negativeTuple (k := k) l w) := by
  intro i j e
  simp only [negativeTuple] at e
  have key : ∀ i j : Fin (k.2 l + k.1 l), ∀ h : (i : ℕ) < k.2 l, ¬ (j : ℕ) < k.2 l →
      squashLeft (k.2 l) (w ⟨i, h⟩) ≠ ((j : ℕ) : ℂ) + 1 := fun i j h h' e => by
    have h1 := squashLeft_re_lt (k.2 l) (w ⟨i, h⟩)
    rw [e] at h1
    have h2 : (k.2 l : ℝ) ≤ (j : ℕ) := by exact_mod_cast not_lt.1 h'
    norm_num at h1
    linarith
  split_ifs at e with h h' h'
  · exact Fin.ext (congrArg (fun x : Fin (k.2 l) => (x : ℕ)) (hw (squashLeft_injective _ e)))
  · exact absurd e (key i j h h')
  · exact absurd e.symm (key j i h' h)
  · exact Fin.ext (Nat.cast_injective (R := ℂ) (add_right_cancel e))

/-- Configurations of `k.2 l` points as configurations of the strands against the component. -/
def negativeEmbed (l : Fin m) : C(TopCat.configurationSpace (Fin (k.2 l)) ℂ,
    TopCat.configurationSpace (Fin (k.2 l + k.1 l)) ℂ) :=
  ⟨fun w => ⟨negativeTuple l w.1, injective_negativeTuple l w.2⟩,
    UnorderedConfigurationSpace.continuous_tuple fun i => by
      show Continuous fun w : TopCat.configurationSpace (Fin (k.2 l)) ℂ => negativeTuple l w.1 i
      simp only [negativeTuple]
      split_ifs
      exacts [(continuous_squashLeft _).comp (UnorderedConfigurationSpace.continuous_entry _),
        continuous_const]⟩

/-- The embedding keeps the standard configuration. -/
theorem negativeEmbed_natTuple (l : Fin m) :
    negativeEmbed (k := k) l (natTuple (k.2 l)) = natTuple (k.2 l + k.1 l) := by
  refine Subtype.ext (funext fun i => ?_)
  show negativeTuple l (fun j : Fin (k.2 l) => ((j : ℕ) : ℂ) + 1) i = ((i : ℕ) : ℂ) + 1
  simp only [negativeTuple]
  split_ifs with h
  · refine squashLeft_of_le _ ?_
    have : ((i : ℕ) : ℝ) + 1 ≤ k.2 l := by exact_mod_cast h
    simpa using this
  · rfl

/-- The neighbours among the strands against the component, among all of the component. -/
def negativeIndex (l : Fin m) (i : Fin (k.2 l - 1)) : Fin (k.2 l + k.1 l - 1) := ⟨i, by omega⟩

/-- The embedding keeps turns of neighbours. -/
theorem negativeEmbed_lineTurn (l : Fin m) (i : Fin (k.2 l - 1)) (t : ℝ) :
    negativeEmbed (k := k) l (lineTurn i t) = lineTurn (negativeIndex l i) t := by
  refine Subtype.ext (funext fun c => ?_)
  show negativeTuple l (exchangePoint linePlaces (lineFst i) (lineSnd i) (circlePlace t)) c =
    exchangePoint linePlaces (lineFst (negativeIndex l i)) (lineSnd (negativeIndex l i))
      (circlePlace t) c
  have hi := i.2
  simp only [negativeTuple]
  split_ifs with h
  · have e : exchangePoint linePlaces (lineFst i) (lineSnd i) (circlePlace t) ⟨c, h⟩ =
        exchangePoint linePlaces (lineFst (negativeIndex l i)) (lineSnd (negativeIndex l i))
          (circlePlace t) c := by
      simp only [exchangePoint, linePlaces, lineFst, lineSnd, negativeIndex, Fin.ext_iff]
    rw [← e]
    refine squashLeft_of_le _ ?_
    have hc : ((c : ℕ) : ℝ) + 1 ≤ k.2 l := by exact_mod_cast h
    have hi' : ((i : ℕ) : ℝ) + 2 ≤ k.2 l := by exact_mod_cast (show (i : ℕ) + 2 ≤ k.2 l by omega)
    have hz := abs_le.1 ((Complex.abs_re_le_norm _).trans_eq (norm_circlePlace t))
    simp only [exchangePoint, linePlaces, lineFst, lineSnd, Fin.ext_iff]
    split_ifs <;> simp <;> linarith
  · have h1 : c ≠ lineFst (negativeIndex l i) := fun e => h (by
      rw [e]; simp [lineFst, negativeIndex]; omega)
    have h2 : c ≠ lineSnd (negativeIndex l i) := fun e => h (by
      rw [e]; simp [lineSnd, negativeIndex]; omega)
    rw [exchangePoint_of_ne _ h1 h2]
    simp [linePlaces]

/-- The embedding commutes with exchanges of labels. -/
theorem negativeEmbed_swapLabels (l : Fin m) (i : Fin (k.2 l - 1))
    (w : TopCat.configurationSpace (Fin (k.2 l)) ℂ) :
    negativeEmbed (k := k) l (swapLabels i w) =
      swapLabels (negativeIndex l i) (negativeEmbed l w) := by
  refine Subtype.ext (funext fun c => ?_)
  show negativeTuple l (w.1 ∘ Equiv.swap (lineFst i) (lineSnd i)) c =
    negativeTuple l w.1 (Equiv.swap (lineFst (negativeIndex l i)) (lineSnd (negativeIndex l i)) c)
  have hi := i.2
  set c' := Equiv.swap (lineFst (negativeIndex l i)) (lineSnd (negativeIndex l i)) c with hc'
  by_cases h : (c : ℕ) < k.2 l
  · have hv : (c' : ℕ) = (Equiv.swap (lineFst i) (lineSnd i) ⟨c, h⟩ : Fin (k.2 l)) := by
      simp only [hc', Equiv.swap_apply_def, lineFst, lineSnd, negativeIndex, Fin.ext_iff]
      split_ifs <;> rfl
    have h' : (c' : ℕ) < k.2 l := hv ▸ Fin.is_lt _
    simp only [negativeTuple, dif_pos h, dif_pos h', comp_apply]
    exact congrArg (fun x => squashLeft _ (w.1 x)) (Fin.ext hv.symm)
  · have hc : c' = c := by
      refine Equiv.swap_apply_of_ne_of_ne (fun e => h ?_) (fun e => h ?_) <;>
        rw [e] <;> simp [lineFst, lineSnd, negativeIndex] <;> omega
    simp only [hc, negativeTuple, dif_neg h]

variable {A : Theory.{v} R N} {T : Knot.Tube L}

/-- **Loops of the strands against the component** act trivially if their full turns do. -/
theorem classMap_eq_id_of_negative
    (hneg : ∀ i : Fin (k.2 l + k.1 l - 1), (i : ℕ) + 1 < k.2 l → ∀ d,
      A.classMap T (Path.Homotopic.Quotient.mk (neighbourTwist l i)) d = LinearMap.id)
    (p : Path (1 : CablePerm k).conf (1 : CablePerm k).conf)
    (hrest : ∀ u (a : Strand k), ¬ (a.1 = l ∧ a.rank < k.2 l) → (p u).1 a = a.point)
    (hleft : ∀ u (a : Strand k), a.1 = l → a.rank < k.2 l → ((p u).1 a).re ≤ -(1 / 2))
    (d : ℤ × ℤ) : A.classMap T (Path.Homotopic.Quotient.mk p) d = LinearMap.id := by
  let g : C(TopCat.configurationSpace (Fin (k.2 l)) ℂ, strandConfigurations k) :=
    (componentEmbed l).comp (negativeEmbed l)
  have hg : g (natTuple (k.2 l)) = (1 : CablePerm k).conf := by
    show componentEmbed l (negativeEmbed l (natTuple _)) = _
    rw [negativeEmbed_natTuple, componentEmbed_natTuple]
  let f := FundamentalGroup.mapOfEq g hg
  let H := Theory.trivialLoops A T k
  have htop : H.comap f = ⊤ := by
    refine eq_top_of_lineTurns (q := k.2 l + 1) _ (fun i => ?_) (fun i _ δ y hy => ?_)
    · rw [Subgroup.mem_comap, FundamentalGroup.mapOfEq_apply]
      refine Eq.mp (congrArg (fun q => FundamentalGroup.fromPath q ∈ H) ?_)
        (fun d => hneg (negativeIndex l i) (by have := i.2; show (i : ℕ) + 1 < k.2 l; omega) d :
          FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk (neighbourTwist l (negativeIndex l i))) ∈ H)
      rw [← componentEmbed_lineFullTurn]
      refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun u => ?_))
      exact congrArg (componentEmbed l) (negativeEmbed_lineTurn l i (2 * u)).symm
    · have hi := i.2
      obtain ⟨τ, hτ2, hτ⟩ := exists_onStrands_eq_swap
        (a := Strand.atRank l (lineFst (negativeIndex l i)))
        (b := Strand.atRank (k := k) l (lineSnd (negativeIndex l i)))
        ((Strand.fst_atRank l _).trans (Strand.fst_atRank l _).symm) (by
          rw [Bool.eq_iff_iff, Strand.isLeft_iff, Strand.isLeft_iff, Strand.fst_atRank,
            Strand.fst_atRank, Strand.rank_atRank, Strand.rank_atRank]
          show k.2 l ≤ (i : ℕ) ↔ k.2 l ≤ (i : ℕ) + 1
          omega)
      have hsw : ∀ w, g (swapLabels i w) = confRelabel τ (g w) := fun w => by
        show componentEmbed l (negativeEmbed l _) = _
        rw [negativeEmbed_swapLabels, componentEmbed_swapLabels _ hτ]
        rfl
      have e : τ.conf = g (swapLabels i (natTuple _)) := by
        rw [hsw, hg, confRelabel_conf, one_mul]
      rw [Subgroup.mem_comap, FundamentalGroup.mapOfEq_apply] at hy ⊢
      refine Eq.mp (congrArg (fun q => FundamentalGroup.fromPath q ∈ H) ?_)
        (fun d => Theory.classMap_conj hτ2 d (((Path.Homotopic.Quotient.mk δ).map g).cast hg.symm e)
          _ (hy d) : FundamentalGroup.fromPath _ ∈ H)
      induction y using Path.Homotopic.Quotient.ind with
      | mk y =>
      refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun u => ?_)).symm
      simp only [Path.cast_coe, Path.map_coe, comp_apply, Path.trans_apply]
      split_ifs <;> first | rfl | exact hsw _
  -- the loop read in the plane
  let e : Fin (k.2 l) → Fin (k.2 l + k.1 l) := fun j => ⟨j, by omega⟩
  let read : C(strandConfigurations k, TopCat.configurationSpace (Fin (k.2 l)) ℂ) :=
    ⟨fun Q => ⟨fun j => (componentRead l Q).1 (e j),
        (componentRead l Q).2.comp fun x y h => Fin.ext (congrArg (fun z : Fin (k.2 l + k.1 l) => (z : ℕ)) h : _)⟩,
      UnorderedConfigurationSpace.continuous_tuple fun j =>
        (UnorderedConfigurationSpace.continuous_entry (e j)).comp (componentRead l).continuous⟩
  have hread : read (1 : CablePerm k).conf = natTuple (k.2 l) :=
    Subtype.ext (funext fun j => by
      show (componentRead l (1 : CablePerm k).conf).1 (e j) = _
      rw [componentRead_conf]
      rfl)
  have hmem : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((p.map read.continuous).cast hread.symm hread.symm)) ∈ H.comap f := htop ▸ Subgroup.mem_top _
  rw [Subgroup.mem_comap, FundamentalGroup.mapOfEq_apply] at hmem
  refine (Eq.mp (congrArg (fun q => FundamentalGroup.fromPath q ∈ H) ?_) hmem :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) ∈ H) d
  refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun u => ?_))
  show componentEmbed l (negativeEmbed l (read (p u))) = p u
  have hext : negativeEmbed l (read (p u)) = componentRead l (p u) := by
    refine Subtype.ext (funext fun i => ?_)
    show negativeTuple l (fun j => discUnplace (k.2 l) ((p u).1 (Strand.atRank l (e j)))) i =
      discUnplace (k.2 l) ((p u).1 (Strand.atRank l i))
    have hfst := Strand.fst_atRank (k := k) l i
    have hrank := Strand.rank_atRank (k := k) l i
    simp only [negativeTuple]
    split_ifs with h
    · show squashLeft _ (discUnplace (k.2 l) ((p u).1 (Strand.atRank l i))) = _
      refine squashLeft_of_le _ ?_
      set z := (p u).1 (Strand.atRank l i)
      have hz : z.re ≤ -(1 / 2) := hleft u _ hfst (by rw [hrank]; exact h)
      have hn : 1 / 2 ≤ ‖z‖ := by linarith [(abs_le.1 (Complex.abs_re_le_norm z)).1]
      have h1 : 0 < 1 - ‖z‖ := sub_pos.2 ((p u).2.1 _)
      have hX : ((1 - ‖z‖)⁻¹ • z).re ≤ -1 := by
        rw [Complex.smul_re, smul_eq_mul, inv_mul_le_iff₀ h1]
        linarith
      rw [discUnplace, gatherReal, max_eq_left (min_le_left _ _ |>.trans hX)]
      rw [Complex.add_re, Complex.sub_re, Complex.ofReal_re,
        show ((k.2 l : ℂ) + 1 / 2).re = (k.2 l : ℝ) + 1 / 2 by simp]
      linarith
    · have hpt : (p u).1 (Strand.atRank l i) = (Strand.atRank l i).point :=
        hrest u _ fun h' => h (by rw [← hrank]; exact h'.2)
      rw [hpt, ← Strand.discPlace_rank, hfst, discUnplace_discPlace, hrank]
  rw [hext]
  refine componentEmbed_componentRead fun a ha => hrest u a fun h' => ha h'.1

end FurtherProofs.LasagnaBraid.Opposite

end
