/-
Congruence subgroups that see the coefficients of a reduced free group.
-/
import Canon.Lemmas.GroupTheory.ReducedFree.Deletion
import Mathlib.GroupTheory.Index
import Mathlib.Data.ZMod.Basic

/-!
# Congruences in split extensions of reduced free groups

The coefficients at the words without repeated letters are additive on the normal closure of a
generator of a reduced free group and are seen, modulo any number, by a subgroup of finite index
that every endomorphism keeps.  In a split extension such a subgroup of the kernel is cut out by
a normal subgroup of finite index of the whole group.

## Main results

* `LinkHomotopy.finite_monoidHom_of_closure_eq_top`, `LinkHomotopy.exists_endoStable_le`.
* `LinkHomotopy.normalCoord`, `LinkHomotopy.exists_endoStable_dvd`.
* `LinkHomotopy.exists_normal_finiteIndex_inf_le`.
-/

open FreeGroup

noncomputable section

namespace LinkHomotopy

/-- A finitely generated group has finitely many homomorphisms to a finite one. -/
theorem finite_monoidHom_of_closure_eq_top {G Q : Type*} [Group G] [Group Q] [Finite Q]
    {S : Set G} (hS : S.Finite) (h : Subgroup.closure S = ⊤) : Finite (G →* Q) := by
  have := hS.to_subtype
  exact Finite.of_injective (fun φ : G →* Q => fun x : S => φ x) fun φ ψ e =>
    MonoidHom.eq_of_eqOn_dense h fun x hx => congrFun e ⟨x, hx⟩

/-- Below a normal subgroup of finite index of a finitely generated group lies one that every
endomorphism keeps. -/
theorem exists_endoStable_le {G : Type*} [Group G] {S : Set G} (hS : S.Finite)
    (h : Subgroup.closure S = ⊤) (M : Subgroup G) [M.Normal] [M.FiniteIndex] :
    ∃ M' : Subgroup G, M' ≤ M ∧ M'.Normal ∧ M'.FiniteIndex ∧
      ∀ ψ : G →* G, M' ≤ M'.comap ψ := by
  have := finite_monoidHom_of_closure_eq_top (Q := G ⧸ M) hS h
  refine ⟨⨅ φ : G →* G ⧸ M, φ.ker, ?_, Subgroup.normal_iInf_normal fun φ => inferInstance,
    Subgroup.finiteIndex_iInf fun φ => inferInstance, fun ψ x hx => ?_⟩
  · refine (iInf_le _ (QuotientGroup.mk' M)).trans ?_
    rw [QuotientGroup.ker_mk']
  · simp only [Subgroup.mem_comap, Subgroup.mem_iInf, MonoidHom.mem_ker] at hx ⊢
    exact fun φ => hx (φ.comp ψ)

/-- In a group with an idempotent endomorphism, a normal subgroup that has finite index in the
kernel is cut out by a normal subgroup of finite index. -/
theorem exists_normal_finiteIndex_inf_le {G : Type*} [Group G] (e : G →* G)
    (he : ∀ x, e (e x) = e x) (L : Subgroup G) [L.Normal]
    (hfin : ((QuotientGroup.mk' L) '' e.ker).Finite) :
    ∃ M : Subgroup G, M.Normal ∧ M.FiniteIndex ∧ M ⊓ e.ker ≤ L := by
  classical
  let Y := {q : G ⧸ L // q ∈ (QuotientGroup.mk' L) '' e.ker}
  have : Finite Y := hfin.to_subtype
  have hmem : ∀ g (q : Y), QuotientGroup.mk' L g * q.1 * (QuotientGroup.mk' L (e g))⁻¹ ∈
      (QuotientGroup.mk' L) '' e.ker := by
    rintro g ⟨_, x, hx, rfl⟩
    refine ⟨g * x * (e g)⁻¹, ?_, by simp⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker] at hx ⊢
    rw [_root_.map_mul, _root_.map_mul, _root_.map_inv, he, hx, mul_one, mul_inv_cancel]
  let act : G → Y → Y := fun g q => ⟨_, hmem g q⟩
  have hone : ∀ q, act 1 q = q := fun q => Subtype.ext (by simp [act])
  have hmul : ∀ g h q, act (g * h) q = act g (act h q) := fun g h q =>
    Subtype.ext (by simp [act, mul_assoc])
  let ρ : G →* Equiv.Perm Y :=
    { toFun := fun g => ⟨act g, act g⁻¹, fun q => by rw [← hmul, inv_mul_cancel, hone],
        fun q => by rw [← hmul, mul_inv_cancel, hone]⟩
      map_one' := Equiv.ext hone
      map_mul' := fun g h => Equiv.ext (hmul g h) }
  refine ⟨ρ.ker, inferInstance, inferInstance, fun g ⟨hg, hge⟩ => ?_⟩
  have h1 := congrArg Subtype.val
    (DFunLike.congr_fun (MonoidHom.mem_ker.1 hg) ⟨1, 1, one_mem _, _root_.map_one _⟩)
  replace hge : e g = 1 := hge
  simp only [ρ, act, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk, mul_one, hge, _root_.map_one,
    inv_one, Equiv.Perm.coe_one, id_eq] at h1
  exact (QuotientGroup.eq_one_iff g).1 h1

/-- The classes whose coefficients at the words without repeated letters vanish modulo `t`. -/
def congruentTrivial (X : Type*) [Fintype X] (t : ℕ) : Subgroup (FreeGroup X) :=
  ⨅ u : nodupWords X, magnusCongruenceSubgroup (t : ℤ) u.1

/-- It is normal. -/
instance congruentTrivial_normal (X : Type*) [Fintype X] (t : ℕ) :
    (congruentTrivial X t).Normal :=
  Subgroup.normal_iInf_normal fun _ => magnusCongruenceSubgroup_normal _ _

variable {X : Type*} [Fintype X]

/-- Its coefficients. -/
theorem dvd_of_mem_congruentTrivial {t : ℕ} {g : FreeGroup X} (hg : g ∈ congruentTrivial X t)
    {v : List X} (hv : v.Nodup) (hv0 : v ≠ []) : (t : ℤ) ∣ magnusSubwordCoeff v g :=
  mem_magnusCongruenceSubgroup.1 (Subgroup.mem_iInf.1 hg ⟨v, mem_nodupWords.2 hv⟩) v
    (List.Sublist.refl v) hv0

/-- It contains the relators of the reduced free group. -/
theorem reducedRelators_le_congruentTrivial (t : ℕ) :
    Subgroup.normalClosure (reducedRelators X) ≤ congruentTrivial X t := by
  refine le_iInf fun u g hg => mem_magnusCongruenceSubgroup.2 fun v hv hv0 => ?_
  rw [mem_nodupTrivial_iff.1 (reducedRelators_le_nodupTrivial hg) v
    ((mem_nodupWords.1 u.2).sublist hv) hv0]
  exact dvd_zero _

/-- Elements with congruent coefficients differ by it. -/
theorem inv_mul_mem_congruentTrivial {t : ℕ} {g h : FreeGroup X}
    (H : ∀ v : List X, v.Nodup → ((magnusSubwordCoeff v g : ℤ) : ZMod t) = magnusSubwordCoeff v h) :
    g⁻¹ * h ∈ congruentTrivial X t := by
  refine Subgroup.mem_iInf.2 fun u => mem_magnusCongruenceSubgroup.2 fun v hv _ => ?_
  replace hv := (mem_nodupWords.1 u.2).sublist hv
  clear u
  induction hl : v.length using Nat.strong_induction_on generalizing v with
  | _ l ih =>
    rename_i hv0
    subst hl
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have e := congrArg (Int.cast : ℤ → ZMod t) (magnusCoeff_mul v g (g⁻¹ * h))
    rw [mul_inv_cancel_left, Int.cast_sum, ← H v hv, Finset.sum_range_succ, List.take_length,
      List.drop_length, magnusCoeff_nil, mul_one] at e
    obtain ⟨n, hn⟩ : ∃ n, v.length = n + 1 :=
      ⟨v.length - 1, (Nat.succ_pred (by simpa using hv0)).symm⟩
    rw [hn, Finset.sum_range_succ', Finset.sum_eq_zero, List.take_zero, List.drop_zero,
      magnusCoeff_nil, one_mul, zero_add] at e
    · simpa using e
    · intro i hi
      rw [Finset.mem_range] at hi
      have hne : v.drop (i + 1) ≠ [] := by simp; omega
      rw [Int.cast_mul, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2
        (ih _ (by simp only [List.length_drop]; omega) _ hne
          (hv.sublist (List.drop_sublist _ _)) rfl), mul_zero]

/-- It has finite index. -/
theorem finiteIndex_congruentTrivial (X : Type*) [Fintype X] {t : ℕ} (ht : t ≠ 0) :
    (congruentTrivial X t).FiniteIndex := by
  have : NeZero t := ⟨ht⟩
  have : Finite (FreeGroup X ⧸ congruentTrivial X t) :=
    Finite.of_injective (fun q => fun v : nodupWords X =>
      ((magnusSubwordCoeff v.1 q.out : ℤ) : ZMod t)) fun q q' e => by
        rw [← q.out_eq', ← q'.out_eq']
        exact QuotientGroup.eq.2
          (inv_mul_mem_congruentTrivial fun v hv => congrFun e ⟨v, mem_nodupWords.2 hv⟩)
  exact Subgroup.finiteIndex_of_finite_quotient

/-- A subgroup of finite index of the reduced free group, kept by every endomorphism, on which
the coefficients vanish modulo `t`. -/
theorem exists_endoStable_dvd (X : Type*) [Fintype X] {t : ℕ} (ht : t ≠ 0) :
    ∃ C : Subgroup (ReducedFreeGroup X), C.Normal ∧ C.FiniteIndex ∧
      (∀ ψ : ReducedFreeGroup X →* ReducedFreeGroup X, C ≤ C.comap ψ) ∧
      ∀ g : FreeGroup X, ReducedFreeGroup.mk X g ∈ C → ∀ v : List X, v.Nodup → v ≠ [] →
        (t : ℤ) ∣ magnusSubwordCoeff v g := by
  let M := (congruentTrivial X t).map (ReducedFreeGroup.mk X)
  have : M.Normal := (congruentTrivial_normal X t).map _ (QuotientGroup.mk'_surjective _)
  have hsurj : Function.Surjective (ReducedFreeGroup.mk X) := QuotientGroup.mk'_surjective _
  have hle : (ReducedFreeGroup.mk X).ker ≤ congruentTrivial X t := by
    rw [ReducedFreeGroup.mk, QuotientGroup.ker_mk']
    exact reducedRelators_le_congruentTrivial t
  have : M.FiniteIndex := ⟨by
    rw [Subgroup.index_map_eq _ hsurj hle]
    exact (finiteIndex_congruentTrivial X ht).index_ne_zero⟩
  have hgen : Subgroup.closure (Set.range fun x => ReducedFreeGroup.mk X (of x)) = ⊤ := by
    rw [Set.range_comp' (ReducedFreeGroup.mk X) of, ← MonoidHom.map_closure,
      closure_range_of, Subgroup.map_top_of_surjective _ hsurj]
  obtain ⟨C, hCM, hCn, hCf, hC⟩ := exists_endoStable_le (Set.finite_range _) hgen M
  refine ⟨C, hCn, hCf, hC, fun g hg v hv hv0 => ?_⟩
  obtain ⟨z, hz, e⟩ := hCM hg
  rw [← ReducedFreeGroup.mk_eq_mk_iff.1 e v hv]
  exact dvd_of_mem_congruentTrivial hz hv hv0

/-- The nonempty words without repeated letters. -/
abbrev CoordIndex (X : Type*) : Type _ := {v : List X // v.Nodup ∧ v ≠ []}

omit [Fintype X] in
/-- A member of the normal closure of a generator has a representative in the normal closure of
the letter. -/
theorem exists_mem_normalClosure {x : X} {a : ReducedFreeGroup X} (ha : a ∈ reducedNormal x) :
    ∃ g ∈ Subgroup.normalClosure {of x}, ReducedFreeGroup.mk X g = a :=
  ha

/-- The coefficients at the nonempty words without repeated letters, on the normal closure of a
generator. -/
def normalCoord (x : X) : ↥(reducedNormal x) →* Multiplicative (CoordIndex X → ℤ) where
  toFun a := Multiplicative.ofAdd fun v =>
    magnusSubwordCoeff v.1 (exists_mem_normalClosure a.2).choose
  map_one' := by
    refine congrArg Multiplicative.ofAdd (funext fun v => ?_)
    obtain ⟨-, h⟩ := (exists_mem_normalClosure (one_mem (reducedNormal x))).choose_spec
    exact (ReducedFreeGroup.mk_eq_mk_iff.1 (h.trans (_root_.map_one _).symm) v.1 v.2.1).trans
      (magnusCoeff_one v.2.2)
  map_mul' a b := by
    refine congrArg Multiplicative.ofAdd (funext fun v => ?_)
    obtain ⟨ha, ha'⟩ := (exists_mem_normalClosure a.2).choose_spec
    obtain ⟨hb, hb'⟩ := (exists_mem_normalClosure b.2).choose_spec
    obtain ⟨-, hab⟩ := (exists_mem_normalClosure (a * b).2).choose_spec
    refine (ReducedFreeGroup.mk_eq_mk_iff.1 (hab.trans ?_) v.1 v.2.1).trans
      (magnusSubwordCoeff_mul_of_mem_normalClosure ha hb v.2.1 v.2.2)
    rw [_root_.map_mul, ha', hb']
    rfl

/-- The coordinates on a representative. -/
theorem normalCoord_mk {x : X} {g : FreeGroup X} (h : ReducedFreeGroup.mk X g ∈ reducedNormal x)
    (v : CoordIndex X) :
    (normalCoord x ⟨_, h⟩).toAdd v = magnusSubwordCoeff v.1 g :=
  ReducedFreeGroup.mk_eq_mk_iff.1 (exists_mem_normalClosure h).choose_spec.2 v.1 v.2.1

/-- The coordinates determine the element. -/
theorem normalCoord_injective (x : X) : Function.Injective (normalCoord x) := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩ h
  obtain ⟨g, rfl⟩ := ReducedFreeGroup.exists_mk_eq a
  obtain ⟨g', rfl⟩ := ReducedFreeGroup.exists_mk_eq b
  refine Subtype.ext (ReducedFreeGroup.mk_eq_mk_iff.2 fun v hv => ?_)
  rcases eq_or_ne v [] with rfl | hv0
  · rw [magnusCoeff_nil, magnusCoeff_nil]
  · rw [← normalCoord_mk ha ⟨v, hv, hv0⟩, ← normalCoord_mk hb ⟨v, hv, hv0⟩, h]

end LinkHomotopy

end
