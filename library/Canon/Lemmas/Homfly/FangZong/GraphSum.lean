/-
Connected bipartite graph sums as cumulants.
-/
import Canon.Lemmas.Combinatorics.BipartiteGraphSum
import Canon.Lemmas.Combinatorics.BipartiteGraphSum.Sides
import Canon.Lemmas.Homfly.TorusKnot.Splittings
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Connected graph sums as cumulants

The sum over all bipartite graphs with legs of given values, divided by the sum over those without
legs, has as cumulants the sums over the connected graphs.  For the localisation on the resolved
conifold the legs are the discs, so no knowledge of the graphs without discs is needed.

## Main results

* `Homfly.TorusKnot.sum_finset_eq_splitSum`: splittings as subsets of the indices.
* `Homfly.TorusKnot.connectedList_eq_cumulant`: connected sums as cumulants.
* `Homfly.TorusKnot.coeff_allList_eq_sum`: all graphs with given edges as a pairing of the two
  sides, each determined by its cumulants (`Homfly.TorusKnot.sideList_eq_of_cumulant`).
-/

noncomputable section

open Finset BipartiteGraphSum

namespace Homfly.TorusKnot

variable {α : Type*}

/-- Two families with the same values are relabellings of each other. -/
theorem exists_equiv_of_map_eq {X Y : Type*} [Fintype X] [Fintype Y] {w : X → α} {w' : Y → α}
    (h : (univ : Finset X).val.map w = (univ : Finset Y).val.map w') :
    ∃ e : X ≃ Y, ∀ x, w' (e x) = w x := by
  classical
  have hc : ∀ a, Fintype.card {x // w x = a} = Fintype.card {y // w' y = a} := fun a => by
    have := congrArg (Multiset.count a) h
    rw [Multiset.count_map, Multiset.count_map] at this
    simpa [Fintype.card_subtype, Finset.card, eq_comm] using this
  exact ⟨Equiv.ofFiberEquiv fun a => Fintype.equivOfCardEq (hc a), Equiv.ofFiberEquiv_map _⟩

/-- The sets of indices with and without the first one. -/
theorem sum_finset_fin_succ {M : Type*} [AddCommMonoid M] {n : ℕ}
    (f : Finset (Fin (n + 1)) → M) :
    ∑ U, f U = ∑ U : Finset (Fin n), f (insert 0 (U.map (Fin.succEmb n))) +
      ∑ U : Finset (Fin n), f (U.map (Fin.succEmb n)) := by
  rw [← powerset_univ, Fin.univ_succ, cons_eq_insert, sum_powerset_insert (by simp), add_comm]
  have h : ∀ g : Fin n ↪ Fin (n + 1), ((univ : Finset (Fin n)).map g).powerset =
      (univ : Finset (Finset (Fin n))).map (mapEmbedding g).toEmbedding := fun g => by
    ext U
    simp [mem_powerset, subset_map_iff, eq_comm]
  simp only [h, sum_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply]
  rfl

/-- The sum over the sets of indices of a function of the two sides is the sum over the
splittings. -/
theorem sum_finset_eq_splitSum {M : Type*} [AddCommMonoid M] (F : Multiset α → Multiset α → M) :
    ∀ L : List α, ∑ U : Finset (Fin L.length), F (U.val.map L.get) (Uᶜ.val.map L.get) =
      splitSum L fun S T => F ↑S ↑T := by
  intro L
  induction L generalizing F with
  | nil => simp [Subsingleton.elim (default : Finset (Fin 0)) ∅]
  | cons x L ih =>
    rw [splitSum_cons]
    refine (sum_finset_fin_succ _).trans ?_
    congr 1
    · refine Eq.trans (sum_congr rfl fun U _ => ?_) (ih fun S T => F (x ::ₘ S) T)
      rw [show (insert 0 (U.map (Fin.succEmb _)))ᶜ = Uᶜ.map (Fin.succEmb _) by
          ext i; cases i using Fin.cases <;> simp,
        insert_val_of_notMem (by simp), Multiset.map_cons, map_val, map_val, Multiset.map_map,
        Multiset.map_map]
      rfl
    · refine Eq.trans (sum_congr rfl fun U _ => ?_) (ih fun S T => F S (x ::ₘ T))
      rw [show (U.map (Fin.succEmb _))ᶜ = insert 0 (Uᶜ.map (Fin.succEmb _)) by
          ext i; cases i using Fin.cases <;> simp,
        insert_val_of_notMem (by simp), Multiset.map_cons, map_val, map_val, Multiset.map_map,
        Multiset.map_map]
      rfl

variable {D R : Type*} [Fintype D] [CommRing R] [Algebra ℚ R]
variable (φ : Multiset α → Multiset D → R) (ψ : Multiset D → R) (ε : D → R)

/-- The sum over all graphs depends only on the values of the legs. -/
theorem allSeries_eq_of_map_eq {X Y : Type*} [Fintype X] [Fintype Y] {w : X → α} {w' : Y → α}
    (h : (univ : Finset X).val.map w = (univ : Finset Y).val.map w') :
    allSeries φ ψ ε w = allSeries φ ψ ε w' := by
  obtain ⟨e, he⟩ := exists_equiv_of_map_eq h
  ext k
  simp only [allSeries, PowerSeries.coeff_mk, allCoeff, Fintype.card_congr e]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => congrArg _ ?_
  rw [labelledSum_relabel φ ψ ε e (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) w']
  simp only [he]

/-- The sum over connected graphs depends only on the value of the marked leg and the others. -/
theorem connectedSeries_eq_of_map_eq {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] {w : X → α} {w' : Y → α} {i : X} {i' : Y} (hi : w i = w' i')
    (h : ((univ : Finset X).erase i).val.map w = ((univ : Finset Y).erase i').val.map w') :
    connectedSeries φ ψ ε i w = connectedSeries φ ψ ε i' w' := by
  have h' : (univ : Finset X).val.map (fun x => (w x, decide (x = i))) =
      (univ : Finset Y).val.map (fun y => (w' y, decide (y = i'))) := by
    rw [← insert_erase (mem_univ i), ← insert_erase (mem_univ i'),
      insert_val_of_notMem (by simp), insert_val_of_notMem (by simp), Multiset.map_cons,
      Multiset.map_cons, decide_eq_true rfl, decide_eq_true rfl, hi]
    refine congrArg _ ?_
    have hX : ∀ x ∈ ((univ : Finset X).erase i).val, (w x, decide (x = i)) = (w x, false) :=
      fun x hx => by simp [(Finset.mem_erase.1 hx).1]
    have hY : ∀ y ∈ ((univ : Finset Y).erase i').val, (w' y, decide (y = i')) = (w' y, false) :=
      fun y hy => by simp [(Finset.mem_erase.1 hy).1]
    rw [Multiset.map_congr rfl hX, Multiset.map_congr rfl hY,
      show (fun x => (w x, false)) = (fun a => (a, false)) ∘ w from rfl,
      show (fun y => (w' y, false)) = (fun a => (a, false)) ∘ w' from rfl,
      ← Multiset.map_map, ← Multiset.map_map, h]
  obtain ⟨e, he⟩ := exists_equiv_of_map_eq h'
  have hei : e i = i' := by simpa using congrArg Prod.snd (he i)
  have hw : ∀ x, w' (e x) = w x := fun x => congrArg Prod.fst (he x)
  ext k
  simp only [connectedSeries, PowerSeries.coeff_mk, connectedCoeff, Fintype.card_congr e]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => congrArg _ ?_
  rw [← hei, connectedSum_relabel φ ψ ε e (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) i w']
  simp only [hw]

/-- The sum over all graphs at a list of values. -/
def allList (L : List α) : PowerSeries R := allSeries φ ψ ε L.get

/-- The sum over connected graphs at a value and a list of further values. -/
def connectedList (m : α) (L : List α) : PowerSeries R :=
  connectedSeries φ ψ ε (0 : Fin (L.length + 1)) (m :: L).get

variable {φ ψ} (hφ : φ 0 0 = 0) (hψ : ψ 0 = 0)

include hφ hψ in
/-- Connected sums recover all sums. -/
theorem splitSum_connectedList (m : α) (L : List α) :
    splitSum L (fun S T => connectedList φ ψ ε m S * allList φ ψ ε T) =
      allList φ ψ ε (m :: L) := by
  classical
  let C : Multiset α → PowerSeries R := fun S => connectedList φ ψ ε m S.toList
  let G : Multiset α → PowerSeries R := fun T => allList φ ψ ε T.toList
  have hget : ∀ T : List α, (univ : Finset (Fin T.length)).val.map T.get = (T : Multiset α) :=
    fun T => by rw [Fin.univ_val_map, List.ofFn_get]
  have hC : ∀ (X : Type) [Fintype X] [DecidableEq X] (w : X → α) (i : X), w i = m →
      connectedSeries φ ψ ε i w = C (((univ : Finset X).erase i).val.map w) := by
    intro X _ _ w i hi
    refine connectedSeries_eq_of_map_eq φ ψ ε (hi.trans rfl) ?_
    rw [Fin.univ_succ, erase_cons, map_val, Multiset.map_map]
    exact ((hget _).trans (Multiset.coe_toList _)).symm
  have hG : ∀ (X : Type) [Fintype X] (w : X → α),
      allSeries φ ψ ε w = G ((univ : Finset X).val.map w) :=
    fun X _ w => allSeries_eq_of_map_eq φ ψ ε ((hget _).trans (Multiset.coe_toList _)).symm
  have hval : ∀ {X : Type} (U : Finset X) (f : X → α),
      (univ : Finset ↥U).val.map (fun x : ↥U => f x) = U.val.map f := fun U f => by
    rw [show (fun x : ↥U => f x) = f ∘ Subtype.val from rfl, ← Multiset.map_map, univ_eq_attach,
      attach_val, Multiset.attach_map_val]
  have hCl : ∀ S, connectedList φ ψ ε m S = C S := fun S => by
    rw [connectedList, hC _ _ _ (List.get_cons_zero ..), Fin.univ_succ, erase_cons, map_val,
      Multiset.map_map]
    exact congrArg C (hget S)
  have hGl : ∀ T, allList φ ψ ε T = G T := fun T => by rw [allList, hG, hget]
  simp only [hCl, hGl]
  rw [← sum_finset_eq_splitSum (fun S T => C S * G T), ← hGl, allList,
    allSeries_eq_sum ε hφ hψ (0 : Fin (m :: L).length)]
  refine Eq.trans ?_ (sum_finset_fin_succ _).symm
  refine Eq.trans ?_ (congrArg₂ (· + ·) rfl (sum_eq_zero fun U _ => dif_neg (by simp))).symm
  rw [add_zero]
  refine sum_congr rfl fun U _ => ?_
  rw [dif_pos (mem_insert_self _ _), hC _ _ _ rfl, hG, hval]
  have h1 : ∀ (X : Type) [DecidableEq X] (V : Finset X) (i : X) (hi : i ∈ V) (f : X → α),
      ((univ : Finset ↥V).erase ⟨i, hi⟩).val.map (fun x : ↥V => f x) = (V.erase i).val.map f :=
    fun X _ V i hi f => by
    rw [show (fun x : ↥V => f x) = f ∘ (Function.Embedding.subtype (· ∈ V)) from rfl,
      ← Multiset.map_map, ← map_val]
    refine congrArg _ (congrArg _ (Finset.ext fun x => ?_))
    simp [and_comm]
  refine congrArg₂ (· * ·) (congrArg C ?_) (congrArg G ?_)
  · rw [h1, erase_insert (by simp)]
    exact ((congrArg (Multiset.map (m :: L).get) (map_val (Fin.succEmb L.length) U)).trans
      (Multiset.map_map _ _ _)).symm
  · refine Eq.trans (Eq.trans (Multiset.map_map (m :: L).get (Fin.succEmb L.length) Uᶜ.val).symm
      (congrArg (Multiset.map (m :: L).get) (map_val (Fin.succEmb L.length) Uᶜ).symm)) ?_
    refine congrArg (fun V => Multiset.map (m :: L).get (Finset.val V)) (Finset.ext fun i => ?_)
    simp only [mem_compl, mem_insert, mem_map]
    cases i using Fin.cases <;> simp

include hφ hψ in
/-- **The cumulants of the normalised sums over all graphs are the sums over connected graphs.** -/
theorem connectedList_eq_cumulant (u : (PowerSeries R)ˣ) (hu : (u : PowerSeries R) =
    allList φ ψ ε []) (m : α) (L : List α) :
    connectedList φ ψ ε m L = cumulant (fun K => allList φ ψ ε K * ↑u⁻¹) m L := by
  refine eq_connectedPart (by rw [← hu, Units.mul_inv]) (fun K => ?_) L
  rw [splitSum_congr fun S T _ => (mul_assoc _ _ _).symm, ← splitSum_mul,
    splitSum_connectedList ε hφ hψ]

/-- The sum over all graphs without legs is invertible. -/
theorem isUnit_allList_nil : IsUnit (allList φ ψ ε ([] : List α)) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp only [allList, allSeries, PowerSeries.coeff_mk, List.length_nil, Fintype.card_fin,
    zero_add, range_one, sum_singleton, allCoeff, labelledSum, symFactor, Nat.factorial_zero,
    Nat.cast_one, mul_one, inv_one, map_one, one_mul]
  have : Subsingleton (Graph (Fin 0) (Fin 0) (Fin 0) (Fin 0) D) := graphEquivProd.subsingleton
  rw [Fintype.sum_subsingleton _ (graphEquivProd.symm (Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0))]
  simp [weight]

/-! ### The two sides -/

/-- The sum over the distributions of a list of values among vertices. -/
def sideList {γ : Type*} (χ : Multiset γ → R) (L : List γ) : R := sideSum χ L.get

/-- A side depends only on the values. -/
theorem sideSum_eq_sideList {γ X : Type*} [Fintype X] (χ : Multiset γ → R) {w : X → γ}
    {L : List γ} (h : (univ : Finset X).val.map w = (L : Multiset γ)) :
    sideSum χ w = sideList χ L := by
  classical
  obtain ⟨e, he⟩ := exists_equiv_of_map_eq (w' := L.get)
    (h.trans (by rw [Fin.univ_val_map, List.ofFn_get]))
  rw [sideList, sideSum_eq, sideSum_eq, Fintype.card_congr e]
  refine sum_congr rfl fun a _ => congrArg _ (Fintype.sum_equiv (e.arrowCongr (Equiv.refl _)) _ _
    fun f => prod_congr rfl fun v _ => congrArg χ ?_)
  have hw : (fun y => w (e.symm y)) = L.get := funext fun y => by
    rw [← he (e.symm y), e.apply_symm_apply]
  have := (legsAt_comp e (Equiv.refl (Fin a)) w f v).symm
  rw [hw] at this
  exact this

/-- **One side**: the vertex of a value and the other values of that side. -/
theorem splitSum_vertex {γ : Type*} {χ : Multiset γ → R} (hχ : χ 0 = 0) (m : γ) (L : List γ) :
    splitSum L (fun S T => χ ↑(m :: S) * sideList χ T) = sideList χ (m :: L) := by
  have hA : ∀ T : List γ, PowerSeries.constantCoeff
      (allList (D := Fin 0) (fun M _ => χ M) (fun _ => 0) (fun _ => (0 : R)) T) = sideList χ T :=
    fun T => by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, allList, coeff_zero_allSeries, sideList]
  have hC : ∀ S : List γ, PowerSeries.constantCoeff
      (connectedList (D := Fin 0) (fun M _ => χ M) (fun _ => 0) (fun _ => (0 : R)) m S) =
        χ ↑(m :: S) := fun S => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, connectedList, coeff_zero_connectedSeries,
      Fin.univ_val_map, List.ofFn_get]
  simp only [← hA, ← hC]
  rw [← splitSum_connectedList (D := Fin 0) (φ := fun M _ => χ M) (ψ := fun _ => 0) (fun _ => 0) hχ
    rfl m L]
  exact ((map_splitSum (PowerSeries.constantCoeff (R := R)).toAddMonoidHom L _).trans
    (splitSum_congr fun S T _ => map_mul (PowerSeries.constantCoeff (R := R)) _ _)).symm

/-- A function whose cumulants are the vertices is the side. -/
theorem sideList_eq_of_cumulant {γ : Type*} {χ : Multiset γ → R} (hχ : χ 0 = 0)
    {G : List γ → R} (hG : G [] = 1) (h : ∀ m S, cumulant G m S = χ ↑(m :: S)) (L : List γ) :
    sideList χ L = G L := by
  induction hn : L.length using Nat.strong_induction_on generalizing L with
  | _ n ih =>
    match L with
    | [] => simp [sideList, sideSum, hG]
    | m :: L =>
      rw [← splitSum_vertex hχ, ← sum_splits_cumulant G hG m L]
      refine splitSum_congr fun S T hl => ?_
      rw [h, ih T.length (by simp only [List.length_cons] at hn; omega) T rfl]

/-- **All graphs as a pairing of the two sides.** -/
theorem coeff_allList_eq_sum (L : List α) (e : ℕ) :
    PowerSeries.coeff e (allList φ ψ ε L) = algebraMap ℚ R (e.factorial : ℚ)⁻¹ *
      ∑ d : Fin e → D, (∏ x, ε (d x)) *
        (sideList (mixedWeight φ) (L.map Sum.inl ++ (List.ofFn d).map Sum.inr) *
          sideList ψ (List.ofFn d)) := by
  rw [allList, coeff_allSeries_eq_sum]
  refine congrArg _ (sum_congr rfl fun d _ => congrArg _ (congrArg₂ (· * ·) ?_ ?_))
  · refine sideSum_eq_sideList _ ?_
    have hl : (univ : Finset (Fin L.length)).val.map L.get = ↑L := by
      rw [Fin.univ_val_map, List.ofFn_get]
    rw [← univ_disjSum_univ, Finset.val_disjSum, Multiset.disjSum, Multiset.map_add,
      Multiset.map_map, Multiset.map_map,
      show Sum.map L.get d ∘ Sum.inl = Sum.inl ∘ L.get from rfl,
      show Sum.map L.get d ∘ Sum.inr = Sum.inr ∘ d from rfl, ← Multiset.map_map,
      ← Multiset.map_map, hl, Fin.univ_val_map, Multiset.map_coe, Multiset.map_coe,
      Multiset.coe_add]
  · exact sideSum_eq_sideList _ (Fin.univ_val_map d)

end Homfly.TorusKnot
