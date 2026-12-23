import Canon.Lemmas.FurtherTheory.StolzTeichner.Conjugation
import Canon.AlgebraicTopology.StableHomotopy.Spectrum
import Mathlib.Algebra.Category.Grp.FilteredColimits

/-!
# Naive homotopy groups of an orthogonal spectrum

An orthogonal spectrum has an underlying sequence of spaces with structure maps. The homotopy groups
of this sequence are the naive homotopy groups of the spectrum. In one of the two colimits the
coordinate of a suspension comes first and in the other last, and the isomorphism reverses the
coordinates of the cube.

## Main definitions

* `FurtherTheory.naiveHomotopyGroupEquiv`: the isomorphism.
-/

open CategoryTheory Limits OnePoint SymmetricSpectrum
open scoped unitInterval

noncomputable section

namespace FurtherTheory

namespace NaiveGroups

/-- The underlying sequential spectrum of an orthogonal spectrum. -/
def underlying (X : OrthogonalSpectrum.{0}) : SequentialSpectrum.{0} where
  space := X.X
  base := X.base
  structMap n := ⟨fun q => X.σ n 1 (n + 1) rfl q.2 (circleCoord.1 q.1),
    (X.continuous_σ n 1 (n + 1) rfl).comp
      (continuous_snd.prodMk (circleCoord.1.continuous.comp continuous_fst))⟩
  structMap_zero n x :=
    (congrArg (X.σ n 1 (n + 1) rfl x) circleCoord.2.1).trans (X.σ_infty n 1 (n + 1) rfl x)
  structMap_one n x :=
    (congrArg (X.σ n 1 (n + 1) rfl x) circleCoord.2.2).trans (X.σ_infty n 1 (n + 1) rfl x)
  structMap_base n _ := X.σ_base n 1 (n + 1) rfl _

section Congr

variable {M N Y : Type*} [DecidableEq M] [DecidableEq N] [TopologicalSpace Y] {y : Y}

theorem congr_transAt (e : M ≃ N) (i : M) (p q : GenLoop M Y y) :
    GenLoop.congr y e (GenLoop.transAt i p q) =
      GenLoop.transAt (e i) (GenLoop.congr y e p) (GenLoop.congr y e q) := by
  refine GenLoop.ext _ _ fun t => ?_
  have h : ∀ s : I, (fun m => Function.update t (e i) s (e m)) =
      Function.update (fun m => t (e m)) i s := fun s =>
    Function.update_comp_eq_of_injective t e.injective i s
  change GenLoop.transAt i p q (fun m => t (e m)) = _
  simp only [GenLoop.transAt, GenLoop.coe_copy]
  split_ifs
  · exact congrArg p (h _).symm
  · exact congrArg q (h _).symm

omit [DecidableEq M] [DecidableEq N] in
theorem homotopic_congr (e : M ≃ N) {p q : GenLoop M Y y} (h : GenLoop.Homotopic p q) :
    GenLoop.Homotopic (GenLoop.congr y e p) (GenLoop.congr y e q) := by
  obtain ⟨H⟩ := h
  exact ⟨{
    toFun := fun r => H (r.1, fun m => r.2 (e m))
    continuous_toFun := H.continuous.comp (continuous_fst.prodMk (continuous_pi fun m =>
      (continuous_apply (e m)).comp continuous_snd))
    map_zero_left := fun t => H.apply_zero _
    map_one_left := fun t => H.apply_one _
    prop' := fun r t ⟨n, hn⟩ => H.eq_fst r ⟨e.symm n, by simpa using hn⟩ }⟩

variable (y) in
/-- A bijection of the sets of coordinates induces an isomorphism of homotopy groups. -/
def congr [Nonempty M] [Nonempty N] (e : M ≃ N) : HomotopyGroup M Y y ≃* HomotopyGroup N Y y where
  toFun := Quotient.map (GenLoop.congr y e) fun _ _ => homotopic_congr e
  invFun := Quotient.map (GenLoop.congr y e.symm) fun _ _ => homotopic_congr e.symm
  left_inv := by
    rintro ⟨p⟩
    exact congrArg Quotient.mk' ((GenLoop.congr y e).symm_apply_apply p)
  right_inv := by
    rintro ⟨p⟩
    exact congrArg Quotient.mk' ((GenLoop.congr y e).apply_symm_apply p)
  map_mul' := by
    rintro ⟨p⟩ ⟨q⟩
    have i : M := Classical.arbitrary _
    exact ((congrArg (Quotient.map (GenLoop.congr y e) fun _ _ => homotopic_congr e)
      (HomotopyGroup.mul_spec (i := i))).trans
        (congrArg Quotient.mk' (congr_transAt e i q p))).trans
          (HomotopyGroup.mul_spec (i := e i)).symm

end Congr

variable (X : OrthogonalSpectrum.{0})

/-- The reversal of the coordinates of the cube on the homotopy groups of a level. -/
def reverse {d d' e e' : ℕ} [Nonempty (Fin d)] [Nonempty (Fin d')] (hd : d = d') (he : e = e') :
    HomotopyGroup (Fin d) (X.X e) (X.base e) ≃* HomotopyGroup (Fin d') (X.X e') (X.base e') :=
  he ▸ congr (X.base e) (Fin.revPerm.trans (finCongr hd))

theorem reverse_suspensionHom {d d' e e' : ℕ} [Nonempty (Fin d)] (hd : d = d' + 2) (he : e = e')
    (x : HomotopyGroup (Fin d) (X.X e) (X.base e)) :
    reverse X (congrArg Nat.succ hd) (congrArg Nat.succ he) ((underlying X).suspensionHom e d x) =
      stabilizationHom X.base (fun n x t => X.σ n 1 (n + 1) rfl x t)
        (fun n => (X.continuous_σ n 1 (n + 1) rfl).continuousGeneratedBy)
        (fun n t => X.σ_base n 1 (n + 1) rfl t) (fun n x => X.σ_infty n 1 (n + 1) rfl x) d' e'
        (reverse X hd he x) := by
  subst hd he
  induction x using Quotient.inductionOn with | _ p => ?_
  refine congrArg Quotient.mk' (GenLoop.ext _ _ fun t => ?_)
  change X.σ e 1 (e + 1) rfl (p fun i => t i.succ.rev) (circleCoord.1 (t (Fin.rev 0))) =
    X.σ e 1 (e + 1) rfl (p fun i => t i.rev.castSucc) (circleCoord.1 (t (Fin.last _)))
  simp only [Fin.rev_succ, Fin.rev_zero]

/-- The comparison of the stages of the two colimits. -/
def stage (k : ℤ) (j : ℕ) : Additive ((underlying X).Stage k.toNat ((-k).toNat + 2) j) ≃+
    (X.naiveLevels k).obj j :=
  (reverse X (d := k.toNat + 2 + j) (d' := k.toNat + j + 2) (e' := (-k).toNat + j + 2)
    (Nat.add_right_comm _ 2 j) (Nat.add_right_comm _ 2 j)).toAdditive

theorem stage_suspensionHom (k : ℤ) (j : ℕ)
    (x : (underlying X).Stage k.toNat ((-k).toNat + 2) j) :
    stage X k (j + 1) (Additive.ofMul
        ((underlying X).suspensionHom ((-k).toNat + 2 + j) (k.toNat + 2 + j) x)) =
      (X.naiveLevels k).map (homOfLE (Nat.le_succ j)) (stage X k j (Additive.ofMul x)) := by
  simp only [OrthogonalSpectrum.naiveLevels, naiveLevelsOf, Functor.ofSequence_map_homOfLE_succ]
  exact reverse_suspensionHom X (d := k.toNat + 2 + j) (d' := k.toNat + j)
    (Nat.add_right_comm _ 2 j) (Nat.add_right_comm _ 2 j) x

theorem stage_bonding (k : ℤ) {i j : ℕ} (h : i ≤ j)
    (x : (underlying X).Stage k.toNat ((-k).toNat + 2) i) :
    stage X k j (Additive.ofMul ((underlying X).bonding _ _ i j h x)) =
      (X.naiveLevels k).map (homOfLE h) (stage X k i (Additive.ofMul x)) := by
  induction j, h using Nat.le_induction with
  | base =>
    rw [SequentialSpectrum.bonding_self]
    exact (Functor.map_id_apply (X.naiveLevels k) i _).symm
  | succ j h ih =>
    rw [SequentialSpectrum.bonding_succ _ _ _ h, stage_suspensionHom, ih, ← Functor.map_comp_apply,
      homOfLE_comp]

/-- The map from a naive homotopy group to the homotopy group of the underlying sequential
spectrum. -/
def toHomotopyGroup (k : ℤ) :
    X.naiveHomotopyGroup k ⟶ AddCommGrpCat.of (Additive ((underlying X).homotopyGroup k)) :=
  colimit.desc (X.naiveLevels k) {
    pt := _
    ι := NatTrans.ofSequence (fun j => AddCommGrpCat.ofHom
      (((underlying X).homotopyGroupOf k j).toAdditive.comp (stage X k j).symm.toAddMonoidHom))
      fun j => by
        ext y
        obtain ⟨x, rfl⟩ := (stage X k j).surjective y
        have h := (underlying X).homotopyGroupOf_bonding k (Nat.le_succ j) x.toMul
        rw [SequentialSpectrum.bonding_succ _ _ _ le_rfl, SequentialSpectrum.bonding_self] at h
        have h' := (stage X k (j + 1)).symm_apply_eq.2 (stage_suspensionHom X k j x.toMul).symm
        exact ((congrArg (fun x => (underlying X).homotopyGroupOf k (j + 1) (Additive.toMul x))
          h').trans h).trans (congrArg (fun x => (underlying X).homotopyGroupOf k j
            (Additive.toMul x)) ((stage X k j).symm_apply_apply x).symm) }

theorem toHomotopyGroup_ι (k : ℤ) (j : ℕ) (x : (underlying X).Stage k.toNat ((-k).toNat + 2) j) :
    toHomotopyGroup X k (colimit.ι (X.naiveLevels k) j (stage X k j (Additive.ofMul x))) =
      Additive.ofMul ((underlying X).homotopyGroupOf k j x) := by
  refine (colimit.ι_desc_apply _ _ _).trans ?_
  exact congrArg (fun x => Additive.ofMul ((underlying X).homotopyGroupOf k j (Additive.toMul x)))
    ((stage X k j).symm_apply_apply _)

end NaiveGroups

open NaiveGroups

/-- The naive homotopy groups are the homotopy groups of the underlying sequential spectrum. -/
def naiveHomotopyGroupEquiv (X : OrthogonalSpectrum.{0}) (k : ℤ) :
    X.naiveHomotopyGroup k ≃+ Additive ((underlying X).homotopyGroup k) :=
  AddEquiv.ofBijective (toHomotopyGroup X k).hom (by
    refine ⟨(injective_iff_map_eq_zero _).2 fun y hy => ?_, fun z => ?_⟩
    · obtain ⟨j, y, rfl⟩ := Concrete.colimit_exists_rep _ y
      obtain ⟨x, rfl⟩ := (stage X k j).surjective y
      obtain ⟨l, hl, h⟩ := ((underlying X).homotopyGroupOf_eq_one_iff k j x.toMul).1
        ((toHomotopyGroup_ι X k j x.toMul).symm.trans hy)
      rw [← colimit.w_apply (X.naiveLevels k) (homOfLE hl)]
      refine (congrArg _ (stage_bonding X k hl x.toMul).symm).trans ?_
      rw [h]
      exact (congrArg _ (map_zero (stage X k l))).trans (map_zero _)
    · obtain ⟨j, x, rfl⟩ := (underlying X).homotopyGroupOf_surjective k z
      exact ⟨_, toHomotopyGroup_ι X k j x⟩)

end FurtherTheory
