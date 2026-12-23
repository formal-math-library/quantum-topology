import Canon.Lemmas.Jacobi.Wheeling.AllColours
import Canon.Lemmas.Jacobi.Wheeling.DiffOpComm
import Canon.Lemmas.Jacobi.Wheeling.LegsOnly
import Canon.Lemmas.Jacobi.Wheeling.Locality

/-!
# The wheeling maps of several colours and products

The wheeling maps at two colours commute, and the wheeling map at a colour acts on a product
through one factor when the other has no legs of this colour. Hence the wheeling maps at a list
of colours, none of which is shared by the two factors, are multiplicative.

## Main statements

* `Jacobi.wheelingMap_comm`, `Jacobi.wheelingOver_perm`: the order of the colours does not
  matter.
* `Jacobi.wheelingOver_mul`: the wheeling maps at colours that two factors do not share are
  multiplicative.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram GradedCompletion

variable {k : Type*} [Field k] [CharZero k] {S : Type} {κ : S → SiteKind}

/-- The operator of an open diagram at a free colour does not raise the number of legs at any
colour. -/
theorem diffOp_mem_legsLE_of_mem {s t : S}
    (ht : κ t = SiteKind.asterisk ∨ κ t = SiteKind.circledAsterisk) (c : OpenSpace k) {N : ℕ}
    {x : TangleSpace k κ} (hx : x ∈ legsLE k κ s N) :
    diffOp k t ht c x ∈ legsLE k κ s N := by
  classical
  have key : legsLE k κ s N ≤ (legsLE k κ s N).comap (diffOp k t ht c) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, hD, rfl⟩
    change diffOp k t ht c (of k κ D) ∈ legsLE k κ s N
    induction c using induction_on with
    | h0 => rw [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
    | hof C =>
      rw [diffOp_of_of]
      unfold TangleDiagram.diffOp
      refine Submodule.sum_mem _ fun φ _ => ?_
      split_ifs with h
      · exact of_mem_legsLE k κ s _ ((numLegs_glueInto_le C D φ h.2 s).trans hD)
      · exact Submodule.zero_mem _
    | hadd a b ha hb => rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ ha hb
    | hsmul r a ha => rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r ha
  exact key hx

/-- The operators of open diagrams keep the diagrams with legs at the sites of `T` only. -/
theorem diffOp_mem_legsOnly {T : Set S} {t : S}
    (ht : κ t = SiteKind.asterisk ∨ κ t = SiteKind.circledAsterisk) (c : OpenSpace k)
    {x : TangleSpace k κ} (hx : x ∈ legsOnly k κ T) : diffOp k t ht c x ∈ legsOnly k κ T := by
  classical
  refine map_mem_of_mem_legSpan (diffOp k t ht c) (legsOnly k κ T) (fun D hD => ?_) hx
  induction c using induction_on with
  | h0 => rw [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
  | hof C =>
    rw [diffOp_of_of]
    unfold TangleDiagram.diffOp
    refine Submodule.sum_mem _ fun φ _ => ?_
    split_ifs with h
    · exact of_mem_legsOnly fun u hu =>
        Nat.le_zero.mp ((numLegs_glueInto_le C D φ h.2 u).trans (hD u hu).le)
    · exact Submodule.zero_mem _
  | hadd a b ha hb => rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ ha hb
  | hsmul r a ha => rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r ha

/-- The wheeling map keeps the diagrams with legs at the sites of `T` only. -/
theorem wheelingMap_mem_legsOnly {T : Set S} {t : S}
    (ht : κ t = SiteKind.asterisk ∨ κ t = SiteKind.circledAsterisk) {x : TangleSpace k κ}
    (hx : x ∈ legsOnly k κ T) : wheelingMap k t ht x ∈ legsOnly k κ T := by
  obtain ⟨N, hN⟩ := exists_mem_legsLE k κ t x
  rw [wheelingMap_eq_diffOpUpTo k t ht hN, diffOpUpTo_apply, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun d _ => diffOp_mem_legsOnly ht _ hx

/-- The wheeling maps at a list of colours keep the diagrams with legs at the sites of `T`
only. -/
theorem wheelingOver_mem_legsOnly {T : Set S} :
    ∀ (l : List S) (h : ∀ s ∈ l, κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk)
      {x : TangleSpace k κ}, x ∈ legsOnly k κ T → wheelingOver k κ l h x ∈ legsOnly k κ T
  | [], _, _, hx => hx
  | _ :: l, _, _, hx => wheelingMap_mem_legsOnly _ (wheelingOver_mem_legsOnly l _ hx)

/-- The wheeling map fixes the diagrams without legs at its colour. -/
theorem wheelingMap_eq_self_of_mem_legsOnly {T : Set S} {t : S}
    (ht : κ t = SiteKind.asterisk ∨ κ t = SiteKind.circledAsterisk) (htT : t ∉ T)
    {x : TangleSpace k κ} (hx : x ∈ legsOnly k κ T) : wheelingMap k t ht x = x := by
  refine sub_eq_zero.mp ((Submodule.mem_bot k).mp
    (map_mem_of_mem_legSpan (wheelingMap k t ht - LinearMap.id) ⊥ (fun D hD => ?_) hx))
  have h0 : D.numLegs t = 0 := hD t htT
  rw [Submodule.mem_bot, LinearMap.sub_apply, LinearMap.id_apply, wheelingMap_of, h0,
    zero_add, Finset.sum_range_one, component_zero_wheelsElement, diffOp_one_eq_id,
    LinearMap.id_apply, sub_self]

/-- The wheeling maps at two free colours commute. -/
theorem wheelingMap_comm (s t : S)
    (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk)
    (ht : κ t = SiteKind.asterisk ∨ κ t = SiteKind.circledAsterisk) (x : TangleSpace k κ) :
    wheelingMap k s hs (wheelingMap k t ht x) = wheelingMap k t ht (wheelingMap k s hs x) := by
  obtain ⟨M, hM⟩ := exists_mem_legsLE k κ s x
  obtain ⟨N, hN⟩ := exists_mem_legsLE k κ t x
  have hM' : wheelingMap k t ht x ∈ legsLE k κ s M := by
    rw [wheelingMap_eq_diffOpUpTo k t ht hN, diffOpUpTo_apply, LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun d _ => diffOp_mem_legsLE_of_mem ht _ hM
  have hN' : wheelingMap k s hs x ∈ legsLE k κ t N := by
    rw [wheelingMap_eq_diffOpUpTo k s hs hM, diffOpUpTo_apply, LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun d _ => diffOp_mem_legsLE_of_mem hs _ hN
  rw [wheelingMap_eq_diffOpUpTo k s hs hM', wheelingMap_eq_diffOpUpTo k t ht hN',
    wheelingMap_eq_diffOpUpTo k s hs hM, wheelingMap_eq_diffOpUpTo k t ht hN, diffOpUpTo_apply,
    diffOpUpTo_apply]
  simp only [LinearMap.sum_apply, map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    diffOp_comm k s t hs ht _ _ x

/-- The order of the colours of the wheeling maps does not matter. -/
theorem wheelingOver_perm {l l' : List S} (hp : l.Perm l')
    (h : ∀ s ∈ l, κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk)
    (h' : ∀ s ∈ l', κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk) :
    wheelingOver k κ l h = wheelingOver k κ l' h' := by
  induction hp with
  | nil => rfl
  | cons a _ ih =>
    rw [wheelingOver_cons, wheelingOver_cons, ih]
  | swap a b l =>
    refine LinearMap.ext fun x => ?_
    exact wheelingMap_comm b a _ _ _
  | trans h1 _ ih1 ih2 =>
    rw [ih1 h fun s hs => h s (h1.mem_iff.mpr hs), ih2]

variable [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]

/-- The wheeling map acts on a product through the first factor when the second has no legs at
its colour. -/
theorem wheelingMap_mul_of_legFree_eq (t : S)
    (ht : κ t = SiteKind.asterisk ∨ κ t = SiteKind.circledAsterisk) (f : TangleSpace k κ)
    {g : TangleSpace k κ} (hg : legFree κ t ht g = g) :
    wheelingMap k t ht (f * g) = wheelingMap k t ht f * g := by
  obtain ⟨M, hM⟩ := exists_mem_legsLE k κ t f
  obtain ⟨N, hN⟩ := exists_mem_legsLE k κ t (f * g)
  rw [wheelingMap_eq_diffOpUpTo k t ht (legsLE_mono k κ t (Nat.le_add_left N M) hN),
    wheelingMap_eq_diffOpUpTo k t ht (legsLE_mono k κ t (Nat.le_add_right M N) hM),
    diffOpUpTo_apply, LinearMap.sum_apply, LinearMap.sum_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun d _ => diffOp_mul_of_legFree_eq κ t ht _ f hg

/-- The wheeling map acts on a product through the second factor when the first has no legs at
its colour. -/
theorem wheelingMap_mul_of_legFree_eq_left (t : S)
    (ht : κ t = SiteKind.asterisk ∨ κ t = SiteKind.circledAsterisk) {f : TangleSpace k κ}
    (hf : legFree κ t ht f = f) (g : TangleSpace k κ) :
    wheelingMap k t ht (f * g) = f * wheelingMap k t ht g := by
  obtain ⟨M, hM⟩ := exists_mem_legsLE k κ t g
  obtain ⟨N, hN⟩ := exists_mem_legsLE k κ t (f * g)
  rw [wheelingMap_eq_diffOpUpTo k t ht (legsLE_mono k κ t (Nat.le_add_left N M) hN),
    wheelingMap_eq_diffOpUpTo k t ht (legsLE_mono k κ t (Nat.le_add_right M N) hM),
    diffOpUpTo_apply, LinearMap.sum_apply, LinearMap.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => diffOp_mul_of_legFree_eq_left κ t ht _ hf g

/-- **The wheeling maps at colours that two factors do not share are multiplicative.** -/
theorem wheelingOver_mul {T U : Set S} :
    ∀ (l : List S) (h : ∀ s ∈ l, κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk),
      (∀ s ∈ l, s ∉ T ∨ s ∉ U) → ∀ {f g : TangleSpace k κ}, f ∈ legsOnly k κ T →
        g ∈ legsOnly k κ U →
        wheelingOver k κ l h (f * g) = wheelingOver k κ l h f * wheelingOver k κ l h g
  | [], _, _, _, _, _, _ => rfl
  | s :: l, h, hdis, f, g, hf, hg => by
    have hf' := wheelingOver_mem_legsOnly l (fun t ht => h t (List.mem_cons_of_mem _ ht)) hf
    have hg' := wheelingOver_mem_legsOnly l (fun t ht => h t (List.mem_cons_of_mem _ ht)) hg
    rw [wheelingOver_cons, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      wheelingOver_mul l _ (fun t ht => hdis t (List.mem_cons_of_mem _ ht)) hf hg]
    rcases hdis s List.mem_cons_self with hs | hs
    · rw [wheelingMap_eq_self_of_mem_legsOnly _ hs hf',
        wheelingMap_mul_of_legFree_eq_left s _ (legFree_eq_self_of_mem_legsOnly hf' hs _)]
    · rw [wheelingMap_eq_self_of_mem_legsOnly _ hs hg',
        wheelingMap_mul_of_legFree_eq s _ _ (legFree_eq_self_of_mem_legsOnly hg' hs _)]

end Jacobi

end
