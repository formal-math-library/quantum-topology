import Canon.Lemmas.Links2.BendingData.Diagonal
import Canon.Lemmas.Links2.BendingData.Values
import Canon.Lemmas.Port.CharacterVariety.CharacterRigidity.Bending

/-!
# Bending of a representation

The proofs bend a representation in `SL₂(ℂ)` by the diagonal matrices, along two subgroups that
generate the group, and ask that only elements of the intersection of the subgroups have triangular
matrices.  Then the group is the free product of the two subgroups amalgamated along their
intersection, and the data are the official `Published2.BendingData` for such a splitting, the
diagonal matrices and a representation with this property.

## Main results

* `Published2.Links.CharacterVariety.bijective_amalgamHom`: the group is the amalgamated free
  product.
* `Published2.Links.CharacterVariety.existsUnique_bendingData` and
  `Published2.Links.CharacterVariety.existsUnique_bending`: the data of the proofs and the official
  ones. -/

open Matrix Monoid Port.CharacterVariety.CharacterRigidity
open Port.CharacterVariety.HandlebodyDensity (diag coe_diag sTr sTr_conj)
open scoped MatrixGroups

namespace Published2.Links.CharacterVariety

variable {G : Type*} [Group G]

/-- An alternating product of elements outside the intersection is not the unit. -/
theorem prod_ne_one {B : Bending G} {l : List (Bool × G)} (hne : l ≠ []) (hl : B.IsAlternating l) :
    (l.map Prod.snd).prod ≠ 1 := by
  intro h₁
  have heven {l' : List (Bool × G)} {x : G} {e : Bool} (hx : x ∈ B.side e) (h' : l' ≠ [])
      (hl' : B.IsAlternating l') (he : Even l'.length) : (l'.map Prod.snd).prod ≠ x := by
    rintro rfl
    have := hl'.length_le he (d := 0) ⟨Polynomial.C (sTr (B.fam 1 (l'.map Prod.snd).prod)), by simp,
      fun u => by
        rw [Polynomial.eval_C, pow_zero, one_mul]
        cases e
        · rw [B.fam_fixed u _ hx]
        · rw [B.fam_bent u _ hx, sTr_conj]⟩
    exact h' (List.length_eq_zero_iff.1 (by omega))
  by_cases he : Even l.length
  · exact heven (one_mem (B.side false)) hne hl he h₁
  match l, hne, hl, h₁, he with
  | [(e, a)], _, hl, h₁, _ =>
    exact (hl.1 (e, a) (by simp)).2 ((show a = 1 by simpa using h₁) ▸ one_mem _)
  | (e, a) :: (e', x) :: l, _, hl, h₁, he =>
    have hx := hl.1 (e', x) (by simp)
    refine heven hx.1 (l' := (e', x) :: (e, a) :: (e', x) :: l) (by simp)
      ⟨fun q hq => ?_, List.isChain_cons_cons.2 ⟨(List.isChain_cons_cons.1 hl.2).1.symm, hl.2⟩⟩
      (by simpa [Nat.even_add_one] using he) ?_
    · rcases List.mem_cons.1 hq with rfl | hq
      exacts [hx, hl.1 q hq]
    · rw [List.map_cons, List.prod_cons, h₁, mul_one]

/-- **The splitting.** The group is the free product of the two subgroups amalgamated along their
intersection. -/
theorem bijective_amalgamHom (B : Bending G) : Function.Bijective (Group.amalgamHom B.side) := by
  classical
  have hof (i : Bool) (x : B.side i) : Group.amalgamHom B.side (PushoutI.of i x) = x :=
    PushoutI.lift_subtype_of B.side i x
  refine ⟨(injective_iff_map_eq_one _).2 fun x hx => ?_, MonoidHom.range_eq_top.1 (eq_top_iff.2 ?_)⟩
  · obtain ⟨d⟩ := PushoutI.NormalWord.transversal_nonempty
      (fun i => Subgroup.inclusion (iInf_le B.side i)) fun i => Subgroup.inclusion_injective _
    obtain ⟨w, rfl⟩ := (PushoutI.NormalWord.equiv (d := d)).symm.surjective x
    have hcore : B.core = ⨅ i, B.side i := by
      rw [iInf_bool_eq, inf_comm]
      rfl
    have hmem (p) (hp : p ∈ w.toList) : (p.2 : G) ∈ B.side p.1 ∧ (p.2 : G) ∉ B.core := by
      refine ⟨p.2.2, fun h => w.ne_one p hp ?_⟩
      have h₁ := (d.compl p.1).1 (a₁ := (⟨p.2, ⟨p.2, hcore ▸ h⟩, rfl⟩, ⟨1, d.one_mem _⟩))
        (a₂ := (⟨1, one_mem _⟩, ⟨p.2, w.normalized _ _ hp⟩)) ((mul_one _).trans (one_mul _).symm)
      exact congrArg (fun q => (q.1 : B.side p.1)) h₁
    have hl : B.IsAlternating (w.toList.map fun p => (p.1, (p.2 : G))) := by
      refine ⟨fun q hq => ?_, (List.isChain_map _).2 w.chain_ne⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
      exact hmem p hp
    have hx' : (w.head : G) * ((w.toList.map fun p => (p.1, (p.2 : G))).map Prod.snd).prod = 1 := by
      refine Eq.trans ?_ hx
      change _ = Group.amalgamHom B.side (PushoutI.base _ w.head * PushoutI.ofCoprodI w.toWord.prod)
      rw [map_mul]
      refine congrArg₂ _ (PushoutI.apply_base_of_apply_of B.side _ hof _).symm ?_
      rw [CoprodI.Word.prod, map_list_prod, map_list_prod, List.map_map, List.map_map, List.map_map]
      exact congrArg List.prod (List.map_congr_left fun p _ => (hof p.1 p.2).symm)
    have hw : w.toList = [] := by
      by_contra hne
      obtain ⟨⟨e, a⟩, l, hal⟩ := List.exists_cons_of_ne_nil hne
      rw [hal, List.map_cons] at hl hx'
      have hh : (w.head : G) ∈ B.core := hcore.ge w.head.2
      obtain ⟨ha, ha'⟩ := hl.1 (e, (a : G)) (by simp)
      refine prod_ne_one (by simp) (hl.replace_head (mul_mem (B.core_le e hh) ha) fun h => ha' ?_)
        (Eq.trans (by simp [mul_assoc]) hx')
      simpa using mul_mem (inv_mem hh) h
    rw [hw, List.map_nil, List.map_nil, List.prod_nil, mul_one] at hx'
    change PushoutI.base _ w.head * PushoutI.ofCoprodI w.toWord.prod = 1
    rw [CoprodI.Word.prod, hw, List.map_nil, List.prod_nil, map_one, mul_one,
      show w.head = 1 from Subtype.ext hx', map_one]
  · rw [← B.sup_eq_top]
    exact sup_le (fun g hg => ⟨PushoutI.of false ⟨g, hg⟩, hof ..⟩)
      fun g hg => ⟨PushoutI.of true ⟨g, hg⟩, hof ..⟩

/-- The diagonal matrices of the proofs at the exponential of a number. -/
theorem diagonalSubgroup_apply {z : ℂ} {t : ℝ} {u : ℂˣ} (hu : (u : ℂ) = Complex.exp (t * z)) :
    diagonalSubgroup z (.ofAdd t) = diag u := by
  refine Subtype.ext ?_
  change !![Complex.exp (t * z), 0; 0, Complex.exp (-(t * z))] = _
  rw [coe_diag, Units.val_inv_eq_inv_val, hu, Complex.exp_neg]

/-- **Bending data.**  For two proper subgroups and every number `z`, the data of the proofs are
official bending data for the amalgamated free product and the diagonal matrices of the numbers
`exp (t z)`: the family of representations arises from its member at `1` by bending. -/
theorem existsUnique_bendingData (B : Bending G) (hB : ∀ i, B.side i ≠ ⊤) (z : ℂ) :
    ∃! D : BendingData G SL(2, ℂ), (∃ h, D.splitting = .amalgam B.side hB h) ∧
      D.param = diagonalSubgroup z ∧
        ∀ (t : ℝ) (u : ℂˣ), (u : ℂ) = Complex.exp (t * z) → D.bend t = B.fam u := by
  have hc (t : ℝ) (g : G) (hg : g ∈ ⨅ i, B.side i) :
      Commute (diagonalSubgroup z (.ofAdd t)) (B.fam 1 g) := by
    rw [diagonalSubgroup_apply (Units.val_mk0 (Complex.exp_ne_zero _))]
    exact (eq_mul_inv_iff_mul_eq.1 ((B.fam_fixed _ g (iInf_le B.side _ hg)).symm.trans
      (B.fam_bent _ g (iInf_le B.side _ hg)))).symm
  refine ⟨⟨.amalgam B.side hB (bijective_amalgamHom B), B.fam 1, _, hc⟩, ⟨⟨_, rfl⟩, rfl,
    fun t u hu => ((Splitting.eq_bend_iff_amalgam _).2 ⟨B.fam_fixed _, fun g hg => ?_⟩).symm⟩, ?_⟩
  · rw [diagonalSubgroup_apply hu]
    exact B.fam_bent _ g hg
  · rintro D ⟨⟨h, hS⟩, hD, hb⟩
    have h₁ := D.bend_zero.symm.trans (hb 0 1 (by simp))
    obtain ⟨S, ρ, c', hc'⟩ := D
    dsimp only at hS hD h₁
    subst hS hD h₁
    rfl

/-- Conversely, official bending data of this kind are data of the proofs if, in the representation
that is bent, only the elements of the amalgamated subgroup have triangular matrices. -/
theorem existsUnique_bending (D : BendingData G SL(2, ℂ)) {K : Bool → Subgroup G} {hK h'}
    (hS : D.splitting = .amalgam K hK h') {z : ℂ} (hz : z ≠ 0) (hD : D.param = diagonalSubgroup z)
    (h : ∀ i, ∀ g ∈ K i, (D.rep g).1 0 1 = 0 ∨ (D.rep g).1 1 0 = 0 → g ∈ D.splitting.edge) :
    ∃! B : Bending G, B.side = K ∧
      ∀ (t : ℝ) (u : ℂˣ), (u : ℂ) = Complex.exp (t * z) → D.bend t = B.fam u := by
  obtain ⟨S, ρ, c, hc⟩ := D
  dsimp only at hS hD h
  subst hS hD
  obtain ⟨t, ht⟩ := exists_exp_ne_one hz
  have hd (u : ℂˣ) (g : G) (hg : g ∈ (Splitting.amalgam K hK h').edge) :
      Commute (diag u) (ρ g) := by
    have h₁ := (coe_conj_diagonalSubgroup z t (ρ g)).symm.trans
      (congrArg Subtype.val (hc t g hg).mul_inv_cancel)
    have h₂ : (ρ g).1 0 1 = 0 := by
      have h₃ := congrFun (congrFun h₁ 0) 1
      by_contra h₀
      exact ht ((mul_eq_right₀ h₀).1 h₃)
    have h₃ : (ρ g).1 1 0 = 0 := by
      have h₃ := congrFun (congrFun h₁ 1) 0
      by_contra h₀
      refine ht ?_
      rw [← inv_eq_one, ← Complex.exp_neg]
      exact (mul_eq_right₀ h₀).1 h₃
    refine Subtype.ext ?_
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, coe_diag, (ρ g).1.eta_fin_two,
      h₂, h₃]
    simp [mul_comm]
  have hb (u : ℂˣ) := (Splitting.eq_bend_iff_amalgam (hd u)).1 rfl
  have h₁ : (Splitting.amalgam K hK h').bend ρ (diag 1) (hd 1) = ρ :=
    ((Splitting.eq_bend_iff_amalgam _).2 ⟨fun _ _ => rfl, fun g _ => by simp⟩).symm
  refine ⟨⟨K, ?_, fun u => (Splitting.amalgam K hK h').bend ρ (diag u) (hd u), fun u g hg => ?_,
    fun u g hg => ?_, fun i g hg h₂ => ?_⟩, ⟨rfl, fun t u hu => ?_⟩, ?_⟩
  · rw [sup_comm]
    exact PushoutI.sup_eq_top_of_surjective K _ (PushoutI.lift_subtype_of K) h'.surjective
  · rw [h₁, (hb u).1 g hg]
  · rw [h₁, (hb u).2 g hg]
  · have h₃ := h i g hg (h₁ ▸ h₂)
    rwa [Splitting.edge, iInf_bool_eq, inf_comm] at h₃
  · refine (Splitting.eq_bend_iff_amalgam (hd u)).2
      ⟨((Splitting.eq_bend_iff_amalgam (hc t)).1 rfl).1, fun g hg => ?_⟩
    rw [← diagonalSubgroup_apply hu]
    exact ((Splitting.eq_bend_iff_amalgam (hc t)).1 rfl).2 g hg
  · rintro ⟨K', _, f, hf, hf', _⟩ ⟨hK', hB⟩
    obtain rfl := hK'.symm
    have h₂ : f 1 = ρ := (hB 0 1 (by simp)).symm.trans (BendingData.bend_zero _)
    obtain rfl : f = fun u => (Splitting.amalgam K hK h').bend ρ (diag u) (hd u) :=
      funext fun u => (Splitting.eq_bend_iff_amalgam _).2 ⟨fun g hg => by rw [hf u g hg, h₂],
        fun g hg => by rw [hf' u g hg, h₂]⟩
    rfl

end Published2.Links.CharacterVariety
