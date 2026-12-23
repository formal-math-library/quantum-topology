import Canon.Lemmas.InfinityCat.DeltaCut
import Canon.Lemmas.InfinityCat.OrderedElementsLift
import Canon.Lemmas.InfinityCat.OrderedMonoidModule
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# Families with added steps in an ordered commutative monoid

For an ordered commutative monoid `G` and an element `a` with `1 ≤ a` and `a * a ≤ a`, the constant
families of `a` are an associative algebra in `G`.  A family `(c₁, …, cₙ, x)` becomes
`(c₁, …, cₙ, a, …, a, x)` when `k` steps are added to its set; this is monotone for the maps of sets
and of steps if `a * x ≤ x`.

## Main definitions

* `InfinityCat.OrderedMonoidModule.stepsFamily`: the family with `k` steps added.
* `InfinityCat.OrderedMonoidModule.algebraVertex`: the algebra of `a`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

namespace OrderedMonoidModule

variable {G : Type u} [CommMonoid G] [PartialOrder G] [MulLeftMono G] {a : G}

/-- An element above `1` and above its square is above all of its powers. -/
theorem pow_le_of_mul_le (h₁ : 1 ≤ a) (h₂ : a * a ≤ a) (k : ℕ) : a ^ k ≤ a := by
  induction k with
  | zero => rwa [pow_zero]
  | succ k ih =>
    rw [pow_succ']
    exact (mul_le_mul_right ih a).trans h₂

/-- The powers of `a` carry an element carried below itself by `a` below itself. -/
theorem pow_mul_le_of_mul_le {x : G} (hx : a * x ≤ x) (k : ℕ) : a ^ k * x ≤ x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_right hx (a ^ k)).trans ih

section Families

variable {m m' k k' : ℕ} (f : Fin m → MarkedPos Unit m') (h : Fin k → MarkedPos Unit k')

omit [CommMonoid G] [PartialOrder G] [MulLeftMono G] in
/-- The family `(c, a, …, a, x)` of a family `(c, x)`. -/
def stepsFamily (a : G) (k : ℕ) (w : Fin (m + 1) → G) : Fin (m + k + 1) → G :=
  Fin.lastCases (w (Fin.last m)) (Fin.addCases (fun i => w i.castSucc) fun _ => a)

/-- A map of sets and a map of steps carry the family with steps of a family below the family with
steps of a family above its image. -/
theorem prod_stepsFamily_le (h₁ : 1 ≤ a) (h₂ : a * a ≤ a) {w : Fin (m + 1) → G}
    {w' : Fin (m' + 1) → G}
    (hw : ∀ j, ∏ i with MarkedPos.keepMap f i = some j, w i ≤ w' j)
    (hx : a * w' (Fin.last m') ≤ w' (Fin.last m')) (j : Fin (m' + k' + 1)) :
    ∏ i with MarkedPos.keepMap (MarkedPos.sumMap () f h) i = some j, stepsFamily a k w i ≤
      stepsFamily a k' w' j := by
  have hsteps : ∀ (P : Fin k → Prop) [DecidablePred P], ∃ e : ℕ,
      (∏ i, if P i then a else 1) = a ^ e := fun P _ =>
    ⟨_, (Finset.prod_filter _ _).symm.trans (Finset.prod_const _)⟩
  rw [Finset.prod_filter, Fin.prod_univ_castSucc, Fin.prod_univ_add]
  simp only [MarkedPos.keepMap, MarkedPos.sumMap, stepsFamily, Fin.lastCases_last,
    Fin.lastCases_castSucc, Fin.addCases_left, Fin.addCases_right]
  induction j using Fin.lastCases with
  | last =>
    have hl := hw (Fin.last m')
    rw [Finset.prod_filter, Fin.prod_univ_castSucc] at hl
    simp only [MarkedPos.keepMap, Fin.lastCases_last, Fin.lastCases_castSucc, if_true] at hl
    simp only [Fin.lastCases_last, if_true]
    obtain ⟨e, he⟩ := hsteps fun i =>
      (((h i).relabel fun _ => some ()).mapElem (Fin.natAdd m')).keep =
        some (Fin.last (m' + k'))
    rw [he, mul_comm (∏ i, _) (a ^ e), mul_assoc]
    refine le_trans (mul_le_mul_right (le_trans (le_of_eq ?_) hl) _) (pow_mul_le_of_mul_le hx e)
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => if_congr ?_ rfl rfl) rfl
    rcases f i with _ | b | l <;> simp [MarkedPos.mapElem, MarkedPos.keep,
      (Fin.castSucc_lt_last _).ne]
  | cast j =>
    simp only [Fin.lastCases_castSucc, Option.some_inj,
      (Fin.castSucc_lt_last j).ne', if_false, mul_one]
    induction j using Fin.addCases with
    | left l =>
      have hl := hw l.castSucc
      rw [Finset.prod_filter, Fin.prod_univ_castSucc] at hl
      simp only [MarkedPos.keepMap, Fin.lastCases_last, Fin.lastCases_castSucc, Option.some_inj,
        (Fin.castSucc_lt_last l).ne', if_false, mul_one] at hl
      rw [Fin.addCases_left]
      refine le_trans (le_of_eq ?_) hl
      rw [Finset.prod_eq_one (s := Finset.univ) (f := fun i => if
        (((h i).relabel fun _ => some ()).mapElem (Fin.natAdd m')).keep =
          some (Fin.castAdd k' l).castSucc then a else 1) fun i _ => if_neg ?_, mul_one]
      · refine Finset.prod_congr rfl fun i _ => if_congr ?_ rfl rfl
        rcases f i with _ | b | q <;> simp [MarkedPos.mapElem, MarkedPos.keep,
          (Fin.castSucc_lt_last _).ne']
      · rcases h i with _ | b | q <;> simp [MarkedPos.mapElem, MarkedPos.keep, MarkedPos.relabel,
          (Fin.castSucc_lt_last _).ne', Fin.ext_iff]
        omega
    | right l =>
      rw [Fin.addCases_right]
      obtain ⟨e, he⟩ := hsteps fun i =>
        (((h i).relabel fun _ => some ()).mapElem (Fin.natAdd m')).keep =
          some (Fin.natAdd m' l).castSucc
      rw [he, Finset.prod_eq_one fun i _ => if_neg ?_, one_mul]
      · exact pow_le_of_mul_le h₁ h₂ e
      · rcases f i with _ | b | q <;> simp [MarkedPos.mapElem, MarkedPos.keep, Fin.ext_iff] <;>
          omega

omit [PartialOrder G] [MulLeftMono G] in
/-- Maps of steps that send no step to the marked point and take each step from exactly one keep
the families with steps, the set being fixed. -/
theorem prod_stepsFamily_eq (hm : ∀ i, h i ≠ MarkedPos.marked ())
    (hu : ∀ l, ∃! i, h i = MarkedPos.elem l) (w : Fin (m + 1) → G) (j : Fin (m + k' + 1)) :
    ∏ i with MarkedPos.keepMap (MarkedPos.sumMap () MarkedPos.elem h) i = some j,
      stepsFamily a k w i = stepsFamily a k' w j := by
  rw [Finset.prod_filter, Fin.prod_univ_castSucc, Fin.prod_univ_add]
  simp only [MarkedPos.keepMap, MarkedPos.sumMap, stepsFamily, Fin.lastCases_last,
    Fin.lastCases_castSucc, Fin.addCases_left, Fin.addCases_right]
  have helem : ∀ i : Fin m, ((MarkedPos.elem i : MarkedPos Unit m).mapElem
      (Fin.castAdd k')).keep = some (Fin.castAdd k' i).castSucc := fun i => rfl
  simp only [helem, Option.some_inj]
  induction j using Fin.lastCases with
  | last =>
    rw [if_pos rfl, Fin.lastCases_last]
    rw [Finset.prod_eq_one fun i _ => if_neg ?_, Finset.prod_eq_one fun i _ => if_neg ?_, one_mul,
      one_mul]
    · rcases hi : h i with _ | b | q
      · simp [MarkedPos.mapElem, MarkedPos.keep, MarkedPos.relabel]
      · exact absurd hi (hm i)
      · simp [MarkedPos.mapElem, MarkedPos.keep, MarkedPos.relabel, Fin.ext_iff]
        omega
    · exact (Fin.castSucc_lt_last _).ne
  | cast j =>
    rw [if_neg (Fin.castSucc_lt_last j).ne', mul_one, Fin.lastCases_castSucc]
    induction j using Fin.addCases with
    | left l =>
      rw [Fin.addCases_left, Finset.prod_eq_single l, if_pos rfl,
        Finset.prod_eq_one fun i _ => if_neg ?_, mul_one]
      · rcases hi : h i with _ | b | q
        · simp [MarkedPos.mapElem, MarkedPos.keep, MarkedPos.relabel]
        · exact absurd hi (hm i)
        · simp [MarkedPos.mapElem, MarkedPos.keep, MarkedPos.relabel, Fin.ext_iff]
          omega
      · intro i _ hne
        exact if_neg fun e => hne (Fin.castAdd_injective _ _ (Fin.castSucc_injective _ e))
      · simp
    | right l =>
      obtain ⟨i₀, hi₀, hu₀⟩ := hu l
      rw [Fin.addCases_right, Finset.prod_eq_one fun i _ => if_neg ?_, one_mul,
        Finset.prod_eq_single i₀, if_pos ?_]
      · simp [hi₀, MarkedPos.mapElem, MarkedPos.keep, MarkedPos.relabel]
      · intro i _ hne
        refine if_neg ?_
        rcases hi : h i with _ | b | q
        · simp [MarkedPos.mapElem, MarkedPos.keep, MarkedPos.relabel]
        · exact absurd hi (hm i)
        · simp only [MarkedPos.mapElem, MarkedPos.keep, MarkedPos.relabel]
          intro e
          refine hne (hu₀ i ?_)
          have := Fin.natAdd_injective _ _ (Fin.castSucc_injective _ (Option.some.inj e))
          exact hi.trans (congrArg MarkedPos.elem this)
      · simp
      · simp [Fin.ext_iff]
        omega

end Families

/-- The map of the steps to pointed finite sets is the cut functor. -/
theorem cut_collapse_map {X Y : (DeltaN.{u} 1)ᵒᵖ} (φ : X ⟶ Y) :
    (MarkedFin.cut ⋙ MarkedFin.collapse).map φ = (DeltaN.cut 1).map φ := by
  have e := Functor.congr_hom MarkedFin.cut_collapse.{u} φ
  exact e.trans ((Category.id_comp _).trans (Category.comp_id _))

/-- A pointed map keeps a constant family at a point with a single preimage. -/
theorem map_const_of_existsUnique {X Y : FinPtd.{u}} (ψ : X ⟶ Y) {j : Fin Y.card}
    (hj : ∃! i, ψ i = some j) : (monoidFunctor G).map ψ (fun _ => a) j = a := by
  obtain ⟨i, hi, hu⟩ := hj
  exact Finset.prod_eq_single_of_mem i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
    fun l hl hne => absurd (hu l (Finset.mem_filter.1 hl).2) hne

variable (h₁ : 1 ≤ a) (h₂ : a * a ≤ a)

/-- The constant families of `a`. -/
def algebraSections : (DeltaN.{u} 1)ᵒᵖ ⥤ OrderedElements (monoidFunctor G) :=
  OrderedElements.lift _ (MarkedFin.cut ⋙ MarkedFin.collapse) (fun _ _ => a) fun φ j => by
    change ∏ i with (MarkedFin.cut ⋙ MarkedFin.collapse).map φ i = some j, a ≤ a
    rw [Finset.prod_const]
    exact pow_le_of_mul_le h₁ h₂ _

/-- The constant families of `a` lie over the cut functor. -/
theorem nerveMap_algebraSections_comp :
    nerveMap (algebraSections h₁ h₂) ≫ proj G = NDelta.cut 1 :=
  NMarked.cut_collapse

/-- The constant families of `a` as a section of the monoidal infinity-category of `G`. -/
noncomputable def algebraMap : NDelta.{u} 1 ⟶ associativeMonoidalTotal (proj G) :=
  pullback.lift (nerveMap (algebraSections h₁ h₂)) (𝟙 _)
    ((nerveMap_algebraSections_comp h₁ h₂).trans (Category.id_comp _).symm)

/-- The constant families of `a` are an algebra. -/
theorem isDeltaAlg_algebraMap :
    IsDeltaAlg (𝟙 (NDelta.{u} 1)) (associativeMonoidal (proj G)) (algebraMap h₁ h₂) := by
  refine ⟨pullback.lift_snd _ _ _, fun e _ he => ?_⟩
  refine IsCoCartesianEdge.of_isPullback
    (IsPullback.of_hasPullback (proj G) (NDelta.cut.{u} 1)) ?_
  have hfst : (algebraMap h₁ h₂).app (op ⦋1⦌) ≫ (pullback.fst (proj G) (NDelta.cut.{u} 1)).app _ =
      (nerveMap (algebraSections h₁ h₂)).app _ :=
    NatTrans.congr_app (pullback.lift_fst _ _ _) _
  have hfe := ConcreteCategory.congr_hom hfst e
  obtain ⟨x, y, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
  refine (congrArg (IsCoCartesianEdge (proj G))
    (hfe.trans (nerveMap_app_mk₁ (algebraSections h₁ h₂) φ))).mpr ?_
  refine (OrderedElements.isCoCartesianEdge_iff _ _).2 (funext fun j => ?_)
  exact (congrArg (fun ψ => (monoidFunctor G).map ψ (fun _ => a) j) (cut_collapse_map φ)).trans
    (map_const_of_existsUnique _ (DeltaN.existsUnique_cut_map_eq_some_of_isInert he j))

/-- The algebra of `a`. -/
noncomputable def algebraVertex :
    (algebraObjects (associativeMonoidal (proj G))) _⦋0⦌ :=
  ⟨homVertexEquiv _ _ (algebraMap h₁ h₂), by
    refine ⟨?_, (vertex_mem_fullSubcomplex_iff _).2 ?_⟩
    · rw [vertex_mem_fibre_iff]
      exact (homVertexEquiv _ _).symm.injective ((homVertexEquiv_symm_map_app _ _).trans (by
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        exact (isDeltaAlg_algebraMap h₁ h₂).1))
    · change IsDeltaAlg _ _ ((homVertexEquiv _ _).symm (homVertexEquiv _ _ _))
      rw [Equiv.symm_apply_apply]
      exact isDeltaAlg_algebraMap h₁ h₂⟩

end OrderedMonoidModule

end InfinityCat
