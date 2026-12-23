/-
The steps that put a diamond in and take it out.
-/
import Canon.Lemmas.FoamCategories.Lasagna.DiamondWeb
import Canon.Lemmas.FoamCategories.Lasagna.PolygonSlab
import Canon.Lemmas.FoamCategories.Reidemeister.CircleSign
import Canon.Lemmas.LinkPoly.FoamEvaluation.CircleEntries
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceFirstBlocks
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiAlgebra
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceFirstFrame

/-!
# A diamond put in and taken out

A web without segments and a web along the diamond differ by a step round the diamond.  The foam
of this step is a cup and that of the step back a cap, each a membrane of thickness one with
walls over the diamond.  With `N - 1` dots in all on the two membranes the cap after the cup is
minus the identity.

* `FoamCat.IsDiamondWeb.isPolygonStep`: the step.
* `FoamCat.IsDiamondWeb.capMap_comp_cupMap`: the composite is minus the identity.
-/

open GlFoam GlFoam.Triangulation LinkPoly.FoamEvaluation MvPolynomial

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- The corners of the diamond differ. -/
theorem diamondCorner_injective : Function.Injective diamondCorner := fun a b h => by
  fin_cases a <;> fin_cases b <;> simp [diamondCorner, Prod.ext_iff] at h ⊢ <;> norm_num at h

/-- The diamond is convex about the origin. -/
theorem isConvexFan_diamond : IsConvexFan diamondCorner 0 1 := by
  refine ⟨fun j => ?_, fun j k => ?_, diamondCorner_injective⟩
  · fin_cases j <;> simp [diamondCorner, det2]
  · fin_cases j <;> fin_cases k <;> simp [diamondCorner, det2]

/-- A web without segments carries nothing. -/
theorem netFlow_of_isEmpty {Δ : PlaneWeb} (hE : IsEmpty (Fin Δ.numEdges)) (p q : ℝ × ℝ) :
    Δ.netFlow p q = 0 := by
  simp [PlaneWeb.netFlow, Finset.univ_eq_empty]

/-- Segments that do not branch have no crossing. -/
theorem crossings_eq_empty_of_injective {N : ℕ} {Δ : PlaneWeb} {a b : Fin Δ.numEdges → ℝ × ℝ}
    (ha : Function.Injective a) (h : Bool) (γ : Fin Δ.numEdges → Finset (Fin N)) (i j : Fin N) :
    Δ.crossings a b h γ i j = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 ?_
  rintro p ⟨x, y, w, -, hy, hw, -, -, ht⟩
  obtain rfl : y = w := ha (hy.trans hw.symm)
  split_ifs at ht <;> exact not_turnsLeft_self _ _ ht

/-- A polygon step has the degree that its cycle step gives. -/
theorem foamMap_polygonStep_mem_part {N n m : ℕ} [NeZero n] {Δ Δ' : PlaneWeb}
    {P : Fin n → ℝ × ℝ} {C : ℝ × ℝ} {left : Bool} (h : IsPolygonStep Δ Δ' m P C)
    (h' : IsCycleStep Δ Δ' m P left) (ex : HasExits Δ Δ' P)
    {D : MvPolynomial.symmetricSubalgebra (Fin m) ℤ} {d : ℤ}
    (hd : SlabFoam.HasWeightDegree N (h'.slab D) d) (hΔ : IsDualWeb N Δ) (hΔ' : IsDualWeb N Δ')
    {j : ℤ} {x : StateSpace N ℤ Δ} (hx : x ∈ StateSpace.part N ℤ Δ j) :
    StateSpace.foamMap N ℤ (FoamBetween.polygonStep h D) x ∈
      StateSpace.part N ℤ Δ' (j + d) := by
  rw [foamMap_polygonStep h h' D ex hΔ hΔ']
  exact StateSpace.matrixMap_slab_mem_part _ hd hΔ.isFillable hΔ'.isFillable _ hx

/-- The segments meet in ends only. -/
theorem meet_of_isEmpty {Γ₀ : PlaneWeb} (hE : IsEmpty (Fin Γ₀.numEdges)) {Γ : PlaneWeb}
    (x y : Fin Γ₀.numEdges ⊕ Fin Γ.numEdges) :
    ({unionTail Γ₀ Γ x, unionHead Γ₀ Γ x} : Set (ℝ × ℝ)) =
        {unionTail Γ₀ Γ y, unionHead Γ₀ Γ y} ∨
    segment ℝ (unionTail Γ₀ Γ x) (unionHead Γ₀ Γ x) ∩
        segment ℝ (unionTail Γ₀ Γ y) (unionHead Γ₀ Γ y) ⊆
      ({unionTail Γ₀ Γ x, unionHead Γ₀ Γ x} : Set (ℝ × ℝ)) ∩
        {unionTail Γ₀ Γ y, unionHead Γ₀ Γ y} := by
  rcases x with e | e
  · exact hE.elim e
  rcases y with e' | e'
  · exact hE.elim e'
  by_cases h : e = e'
  · exact .inl (by rw [h])
  · exact .inr (Γ.meet e e' h)

namespace IsDiamondWeb

variable {Γ₀ Γ : PlaneWeb} (hE : IsEmpty (Fin Γ₀.numEdges)) (hΓ : IsDiamondWeb Γ) {N : ℕ}

include hΓ

/-- The segments are numbered by the sides. -/
theorem exists_sideEquiv : ∃ σ : Fin Γ.numEdges ≃ Fin 4, ∀ e,
    Γ.tail e = diamondCorner (σ e) ∧ Γ.head e = diamondCorner (σ e + 1) := by
  choose σ hσ using fun e => (hΓ.1 e).2
  refine ⟨Equiv.ofBijective σ ⟨fun a b h => ?_, fun j => ?_⟩, hσ⟩
  · by_contra hne
    have ht : Γ.tail a = Γ.tail b := by rw [(hσ a).1, (hσ b).1, h]
    have hh : Γ.head a = Γ.head b := by rw [(hσ a).2, (hσ b).2, h]
    have hmem : (1 / 2 : ℝ) • (Γ.tail a + Γ.head a) ∈ segment ℝ (Γ.tail a) (Γ.head a) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
    obtain ⟨q | q, -⟩ := Γ.meet a b hne ⟨hmem, ht ▸ hh ▸ hmem⟩
    · exact (Γ.segmentMiddle_ne a).1 q
    · exact (Γ.segmentMiddle_ne a).2 q
  · obtain ⟨e, he, -⟩ := hΓ.2 j
    exact ⟨e, diamondCorner_injective ((hσ e).1.symm.trans he)⟩

open Classical in
/-- The flows are the turns of the diamond. -/
theorem netFlow_eq (p q : ℝ × ℝ) : Γ.netFlow p q = polygonTurns diamondCorner p q := by
  obtain ⟨σ, hσ⟩ := hΓ.exists_sideEquiv
  simp only [PlaneWeb.netFlow, polygonTurns, Finset.sum_filter, ← Finset.sum_sub_distrib]
  rw [← σ.sum_comp]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [(hσ e).1, (hσ e).2, (hΓ.1 e).1, Nat.cast_one]

include hE

/-- The segments of both webs are sides. -/
theorem exists_side (x : Fin Γ₀.numEdges ⊕ Fin Γ.numEdges) : ∃ j,
    unionTail Γ₀ Γ x = diamondCorner j ∧ unionHead Γ₀ Γ x = diamondCorner (j + 1) := by
  rcases x with e | e
  · exact hE.elim e
  · exact (hΓ.1 e).2

/-- At most three segments leave a point. -/
theorem valence (p : ℝ × ℝ) : Set.ncard {q | ∃ x,
    (unionTail Γ₀ Γ x = p ∧ unionHead Γ₀ Γ x = q) ∨
      (unionTail Γ₀ Γ x = q ∧ unionHead Γ₀ Γ x = p)} ≤ 3 := by
  classical
  have hne : ∀ x, unionTail Γ₀ Γ x ≠ unionHead Γ₀ Γ x := by
    rintro (e | e)
    exacts [Γ₀.tail_ne_head e, Γ.tail_ne_head e]
  by_cases hp : ∃ i, diamondCorner i = p
  · obtain ⟨i, rfl⟩ := hp
    refine le_trans (Set.ncard_le_ncard
      (t := ((Finset.univ.erase i).image diamondCorner : Set (ℝ × ℝ))) ?_
      (Finset.finite_toSet _)) ?_
    · rintro q ⟨x, hx⟩
      obtain ⟨j, ht, hh⟩ := hΓ.exists_side hE x
      have hq : q ≠ diamondCorner i := by
        rintro rfl
        rcases hx with ⟨a, b⟩ | ⟨a, b⟩ <;> exact hne x (a.trans b.symm)
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_erase,
        Finset.mem_univ, and_true]
      rcases hx with ⟨-, rfl⟩ | ⟨rfl, -⟩
      · exact ⟨j + 1, fun e => hq (by rw [hh, e]), hh.symm⟩
      · exact ⟨j, fun e => hq (by rw [ht, e]), ht.symm⟩
    · rw [Set.ncard_coe_finset]
      exact Finset.card_image_le.trans (by simp)
  · refine le_trans (le_of_eq ?_) (Nat.zero_le 3)
    convert Set.ncard_empty (ℝ × ℝ)
    refine Set.eq_empty_iff_forall_notMem.2 fun q ⟨x, hx⟩ => hp ?_
    obtain ⟨j, ht, hh⟩ := hΓ.exists_side hE x
    rcases hx with ⟨a, -⟩ | ⟨-, b⟩
    exacts [⟨j, ht.symm.trans a⟩, ⟨j + 1, hh.symm.trans b⟩]

open Classical in
/-- The two webs differ by the turns of the diamond. -/
theorem step (p q : ℝ × ℝ) : Γ.netFlow p q = Γ₀.netFlow p q + ((1 : ℕ) : ℤ) *
    (((Finset.univ.filter fun j => diamondCorner j = p ∧ diamondCorner (j + 1) = q).card : ℤ) -
      (Finset.univ.filter fun j => diamondCorner j = q ∧ diamondCorner (j + 1) = p).card) := by
  rw [hΓ.netFlow_eq, netFlow_of_isEmpty hE]
  simp [polygonTurns, Finset.sum_sub_distrib, Finset.sum_boole]

/-- **The step round the diamond.** -/
theorem isPolygonStep : IsPolygonStep Γ₀ Γ 1 diamondCorner 0 :=
  ⟨one_pos, ⟨1, isConvexFan_diamond⟩, hΓ.step hE, meet_of_isEmpty hE, fun x => .inl
    ((hΓ.exists_side hE x).imp fun j ⟨ht, hh⟩ => by rw [ht, hh]), hΓ.valence hE⟩

/-- The same as a step round a cycle. -/
theorem isCycleStep : IsCycleStep Γ₀ Γ 1 diamondCorner true := by
  refine ⟨one_pos, by norm_num, diamondCorner_injective, hΓ.step hE, meet_of_isEmpty hE,
    fun j q hq hq' hjoin => ?_, hΓ.valence hE⟩
  obtain ⟨x, hx⟩ := exists_union_of_joins hjoin
  obtain ⟨i, ht, hh⟩ := hΓ.exists_side hE x
  rw [ht, hh, Set.pair_eq_pair_iff] at hx
  exfalso
  rcases hx with ⟨a, b⟩ | ⟨a, b⟩
  · exact hq (b.symm.trans (by rw [diamondCorner_injective a]))
  · exact hq' (a.symm.trans (by rw [eq_sub_of_add_eq (diamondCorner_injective b)]))

/-- The diamond has the flow one. -/
theorem netFlow_side_top (k : Fin 4) :
    Γ.netFlow (diamondCorner k) (diamondCorner (k + 1)) = 1 := by
  rw [(hΓ.isCycleStep hE).netFlow_side k, netFlow_of_isEmpty hE, zero_add, Nat.cast_one]

/-- No circle closes up along the diamond, in either direction of the step. -/
theorem hasExits : HasExits Γ₀ Γ diamondCorner ∧ HasExits Γ Γ₀ (diamondCorner ∘ Fin.rev) :=
  ⟨(hΓ.isCycleStep hE).hasExits_of_bottom ⟨0, (netFlow_of_isEmpty hE _ _).le⟩
      ⟨0, (netFlow_of_isEmpty hE _ _).ge⟩,
    (hΓ.isCycleStep hE).symm.hasExits_of_top ⟨0, (netFlow_of_isEmpty hE _ _).le⟩
      ⟨0, (netFlow_of_isEmpty hE _ _).ge⟩⟩

open Classical in
/-- The step to the diamond with one pigment is by that pigment. -/
theorem isPigmentStep_const_iff (g : Fin Γ₀.numEdges → Finset (Fin N)) (a b : Fin N) :
    IsPigmentStep g (fun _ : Fin Γ.numEdges => {a}) {b} diamondCorner ↔ a = b := by
  have hflow : ∀ i p q, Γ.pigmentFlow (fun _ => ({a} : Finset (Fin N))) i p q =
      if i = a then Γ.netFlow p q else 0 := fun i p q => by
    simp only [PlaneWeb.pigmentFlow, PlaneWeb.netFlow, (fun e => (hΓ.1 e).1), Nat.cast_one,
      Finset.mem_singleton]
    split_ifs <;> simp
  have hzero : ∀ i p q, Γ₀.pigmentFlow g i p q = 0 := fun i p q => by
    simp [PlaneWeb.pigmentFlow, Finset.univ_eq_empty]
  constructor
  · intro h
    have e := h a (diamondCorner 0) (diamondCorner (0 + 1))
    rw [hflow, hzero, if_pos rfl, hΓ.netFlow_side_top hE,
      polygonTurns_side diamondCorner_injective (by norm_num), zero_add] at e
    by_contra hab
    rw [if_neg (by simpa using hab)] at e
    exact one_ne_zero e
  · rintro rfl i p q
    rw [hflow, hzero, zero_add, hΓ.netFlow_eq]
    simp [Finset.mem_singleton]

omit hE

/-- A web along the diamond has for each pigment the colouring by it. -/
theorem isColouring_const (a : Fin N) : Γ.IsColouring fun _ => ({a} : Finset (Fin N)) := by
  obtain ⟨σ, hσ⟩ := hΓ.exists_sideEquiv
  refine ⟨fun e => by rw [Finset.card_singleton, (hΓ.1 e).1], fun e e' hne h => absurd ?_ hne,
    fun e e' hne h => absurd ?_ hne, fun p i => ⟨fun ⟨e, he, hi⟩ => ?_, fun ⟨e, he, hi⟩ => ?_⟩⟩
  · rw [(hσ e).2, (hσ e').2] at h
    exact σ.injective (add_right_cancel (diamondCorner_injective h))
  · rw [(hσ e).1, (hσ e').1] at h
    exact σ.injective (diamondCorner_injective h)
  · exact ⟨σ.symm (σ e + 1), by rw [(hσ _).1, Equiv.apply_symm_apply, ← (hσ e).2, he], hi⟩
  · exact ⟨σ.symm (σ e - 1), by
      rw [(hσ _).2, Equiv.apply_symm_apply, sub_add_cancel, ← (hσ e).1, he], hi⟩

/-- A colouring of the diamond is by one pigment. -/
theorem exists_colouring_eq_const {γ : Fin Γ.numEdges → Finset (Fin N)} (hγ : Γ.IsColouring γ) :
    ∃ a, γ = fun _ => {a} := by
  obtain ⟨σ, hσ⟩ := hΓ.exists_sideEquiv
  have next_eq : ∀ j, γ (σ.symm j) = γ (σ.symm (j + 1)) := fun j => by
    ext i
    have h := hγ.2.2.2 (diamondCorner (j + 1)) i
    constructor
    · intro hi
      obtain ⟨e, he, hi'⟩ := h.1 ⟨σ.symm j, by rw [(hσ _).2, Equiv.apply_symm_apply], hi⟩
      rw [(hσ e).1] at he
      rwa [← diamondCorner_injective he, Equiv.symm_apply_apply]
    · intro hi
      obtain ⟨e, he, hi'⟩ := h.2 ⟨σ.symm (j + 1), by rw [(hσ _).1, Equiv.apply_symm_apply], hi⟩
      rw [(hσ e).2] at he
      rwa [← add_right_cancel (diamondCorner_injective he), Equiv.symm_apply_apply]
  have all : ∀ j, γ (σ.symm j) = γ (σ.symm 0) := by
    intro j
    fin_cases j
    exacts [rfl, (next_eq 0).symm, ((next_eq 0).trans (next_eq 1)).symm,
      (((next_eq 0).trans (next_eq 1)).trans (next_eq 2)).symm]
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 ((hγ.1 (σ.symm 0)).trans (hΓ.1 _).1)
  exact ⟨a, funext fun e => by rw [← σ.symm_apply_apply e, all, ha]⟩

open Classical in
/-- The colourings are numbered by the pigments. -/
theorem exists_pigmentEquiv : ∃ ε : Fin N ≃ {γ // γ ∈ Γ.colourings N},
    ∀ a, (ε a).1 = fun _ => {a} := by
  obtain ⟨e₀, -⟩ := hΓ.2 0
  refine ⟨Equiv.ofBijective
    (fun a => ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, hΓ.isColouring_const a⟩⟩)
    ⟨fun a b h => by simpa using congrFun (congrArg Subtype.val h) e₀, fun γ => ?_⟩, fun _ => rfl⟩
  obtain ⟨a, ha⟩ := hΓ.exists_colouring_eq_const (Finset.mem_filter.1 γ.2).2
  exact ⟨a, Subtype.ext ha.symm⟩

/-- No segments of the diamond branch. -/
theorem tail_head_injective : Function.Injective Γ.tail ∧ Function.Injective Γ.head := by
  obtain ⟨σ, hσ⟩ := hΓ.exists_sideEquiv
  refine ⟨fun e e' h => ?_, fun e e' h => ?_⟩
  · rw [(hσ e).1, (hσ e').1] at h
    exact σ.injective (diamondCorner_injective h)
  · rw [(hσ e).2, (hσ e').2] at h
    exact σ.injective (add_right_cancel (diamondCorner_injective h))

include hE

open Classical in
/-- **The diamond put in and taken out with `N - 1` dots in all is minus the identity.** -/
theorem capMap_comp_cupMap {i₀ i₁ : ℕ} (hN : i₀ + i₁ + 1 = N) (h₀ : HasIntegralSplitting N Γ₀)
    (h₁ : HasIntegralSplitting N Γ) :
    (StateSpace.foamMap N ℤ
        (FoamBetween.polygonStep (hΓ.isPolygonStep hE).symm (dotPower i₁))).comp
      (StateSpace.foamMap N ℤ (FoamBetween.polygonStep (hΓ.isPolygonStep hE) (dotPower i₀))) =
      -LinearMap.id := by
  have h := hΓ.isCycleStep hE
  have ex := hΓ.hasExits hE
  rw [foamMap_polygonStep _ h _ ex.1 h₀.isDualWeb h₁.isDualWeb,
    foamMap_polygonStep _ h.symm _ ex.2 h₁.isDualWeb h₀.isDualWeb]
  set A := colourBlock (SlabFoam.colourMatrix N (h.slab (dotPower i₀)))
  set B := colourBlock (SlabFoam.colourMatrix N (h.symm.slab (dotPower i₁)))
  obtain ⟨ε, hε⟩ := hΓ.exists_pigmentEquiv (N := N)
  have hAB : A * B = -1 := by
    ext g g'
    obtain rfl : g = g' := Subtype.ext (funext fun e => hE.elim e)
    have hterm : ∀ a, A g (ε a) * B (ε a) g =
        (-1) * varFun a ^ (N - 1) / ∏ j ∈ Finset.univ.erase a, diagonal ℤ a j := fun a => by
      have hs : IsPigmentStep g.1 (ε a).1 {a} diamondCorner := by
        rw [hε]
        exact (hΓ.isPigmentStep_const_iff hE _ a a).2 rfl
      have ig := (Finset.mem_filter.1 g.2).2
      have ia := (Finset.mem_filter.1 (ε a).2).2
      obtain ⟨y, hb, ht, hS, e₁⟩ := h.exists_colourMatrix_eq ig ia (h₀.isFillable ig)
        (h₁.isFillable ia) hs
      obtain ⟨y', hb', ht', -, e₂⟩ := h.symm.exists_colourMatrix_eq ia ig (h₁.isFillable ia)
        (h₀.isFillable ig) hs.rev
      have w := transferWeight_circle h (hΓ.netFlow_side_top hE) ex.1 ex.2 1 1 y y' hS
        (hb'.trans ht.symm) (ht'.trans hb.symm) (hb.symm ▸ h₀.isFillable ig)
        (ht.symm ▸ h₁.isFillable ia)
        (fun i j => (crossings_eq_empty_of_injective hΓ.tail_head_injective.1 _ _ i j).trans
          (crossings_eq_empty_of_injective (fun e => hE.elim e) _ _ i j).symm)
        (fun i j => (crossings_eq_empty_of_injective hΓ.tail_head_injective.2 _ _ i j).trans
          (crossings_eq_empty_of_injective (fun e => hE.elim e) _ _ i j).symm)
      have hd : ∏ j ∈ Finset.univ.erase a, diagonal ℤ a j ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun j hj =>
          diagonal_ne_zero (R := ℤ) (Finset.mem_erase.1 hj).1.symm
      simp only [A, B, colourBlock, Matrix.submatrix_apply]
      rw [e₁, e₂, rename_dotPower, rename_dotPower, map_pow, map_pow, ← varFun, eq_div_iff hd,
        show N - 1 = i₀ + i₁ by omega, pow_add]
      linear_combination varFun a ^ i₀ * varFun a ^ i₁ * w
    rw [Matrix.mul_apply, ← ε.sum_comp, Finset.sum_congr rfl fun a _ => hterm a, Matrix.neg_apply,
      Matrix.one_apply_eq]
    have e := signedSum_eq (S := (Finset.univ : Finset (Fin N)))
      (c := (-1 : RatFun (Fin N) ℤ)) (ε := fun _ => -1) (k := N - 1) (fun _ _ => rfl)
      (by simp; omega)
    rw [if_pos (by simp; omega)] at e
    exact e
  have e : HasColourBlock (((h.symm.slab (dotPower i₁)).map h₁.isDualWeb h₀.isDualWeb).comp
      ((h.slab (dotPower i₀)).map h₀.isDualWeb h₁.isDualWeb)) (A * B) :=
    (SlabFoam.hasColourBlock_map _ _ _).comp (SlabFoam.hasColourBlock_map _ _ _)
  rw [hAB] at e
  have e' := (HasColourBlock.id (N := N) (Γ := Γ₀)).smul (-1 : SymPoly N ℤ)
  simp only [NegMemClass.coe_neg, OneMemClass.coe_one, map_neg, map_one, neg_smul,
    one_smul] at e'
  exact e.unique e'

/-- The cup and the cap with `i` dots have degree `2 i + 1 - N`. -/
theorem foamMap_mem_part (h₀ : HasIntegralSplitting N Γ₀) (h₁ : HasIntegralSplitting N Γ)
    (i : ℕ) :
    (∀ j, ∀ x ∈ StateSpace.part N ℤ Γ₀ j,
      StateSpace.foamMap N ℤ (FoamBetween.polygonStep (hΓ.isPolygonStep hE) (dotPower i)) x ∈
        StateSpace.part N ℤ Γ (j + (2 * (i : ℤ) - ((N : ℤ) - 1)))) ∧
    ∀ j, ∀ x ∈ StateSpace.part N ℤ Γ j,
      StateSpace.foamMap N ℤ
          (FoamBetween.polygonStep (hΓ.isPolygonStep hE).symm (dotPower i)) x ∈
        StateSpace.part N ℤ Γ₀ (j + (2 * (i : ℤ) - ((N : ℤ) - 1))) := by
  have h := hΓ.isCycleStep hE
  have hd := h.hasWeightDegree_plain (N := N) (hΓ.netFlow_side_top hE) (Q := dotPower i) (e := i)
    (by simpa [dotPower] using (isHomogeneous_X ℤ (0 : Fin 1)).pow i)
  exact ⟨fun j x hx => foamMap_polygonStep_mem_part _ h (hΓ.hasExits hE).1 hd.1 h₀.isDualWeb
      h₁.isDualWeb hx,
    fun j x hx => foamMap_polygonStep_mem_part _ h.symm (hΓ.hasExits hE).2 hd.2 h₁.isDualWeb
      h₀.isDualWeb hx⟩

end IsDiamondWeb

end FoamCat
