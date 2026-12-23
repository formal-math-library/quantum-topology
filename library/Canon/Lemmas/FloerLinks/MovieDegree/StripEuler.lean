/-
The Euler characteristic of a space with strips attached along two of their sides.
-/
import Canon.Lemmas.Bordism.EulerContractible
import Canon.Lemmas.HandleCalculus.Euler.Gluing
import Canon.Lemmas.SingularHomology.EulerHandles
import Mathlib.Topology.LocalAtTarget

/-!
# The Euler characteristic of attached strips

Let a Hausdorff space be a compact set with finitely many strips `[0, 1] × [0, 1]` attached along
their sides `{0, 1} × [0, 1]`, the strips being disjoint and embedded elsewhere.  Each strip
lowers the Euler characteristic by one.

## Main results

* `FoamCat.hasFiniteEuler_of_strips`: the formula.
-/

open Set Function Topology AlgebraicTopology HandleCalculus
open scoped unitInterval

noncomputable section

namespace FoamCat

variable {X : Type} [TopologicalSpace X]

/-- Finitely many copies of a convex piece of the plane. -/
theorem hasFiniteEuler_fin_prod_convex (n : ℕ) {C : Set (ℝ × ℝ)} (hC : Convex ℝ C)
    (hne : C.Nonempty) : HasFiniteEuler (Fin n × C) n := by
  have := hC.contractibleSpace hne
  obtain ⟨h1, h2⟩ := (isHomologyFinite_of_contractibleSpace (X := C)).fin_prod n
  exact ⟨_, h1, by rw [h2, BordismB.eulerCharacteristic_eq_one_of_contractibleSpace]; simp⟩

/-- Finitely many copies of two convex pieces of the plane on the two sides of a vertical line. -/
theorem hasFiniteEuler_fin_prod_two (n : ℕ) {C : Set (ℝ × ℝ)} {c : ℝ}
    (hC : ∀ p ∈ C, p.1 ≠ c) (hl : Convex ℝ {p ∈ C | p.1 < c}) (hr : Convex ℝ {p ∈ C | c < p.1})
    (hln : {p ∈ C | p.1 < c}.Nonempty) (hrn : {p ∈ C | c < p.1}.Nonempty) :
    HasFiniteEuler (Fin n × C) (2 * n) := by
  let U : Set (Fin n × C) := {z | z.2.1.1 < c}
  let V : Set (Fin n × C) := {z | c < z.2.1.1}
  let eU : U ≃ₜ Fin n × ↥{p ∈ C | p.1 < c} :=
    { toFun := fun z => (z.1.1, ⟨z.1.2.1, z.1.2.2, z.2⟩)
      invFun := fun z => ⟨(z.1, ⟨z.2.1, z.2.2.1⟩), z.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eV : V ≃ₜ Fin n × ↥{p ∈ C | c < p.1} :=
    { toFun := fun z => (z.1.1, ⟨z.1.2.1, z.1.2.2, z.2⟩)
      invFun := fun z => ⟨(z.1, ⟨z.2.1, z.2.2.1⟩), z.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have : IsEmpty ↥(U ∩ V) := ⟨fun z => by
    have h1 : z.1.2.1.1 < c := z.2.1
    have h2 : c < z.1.2.1.1 := z.2.2
    linarith⟩
  have h := HasFiniteEuler.of_cover (U := U) (V := V)
    (isOpen_lt (by fun_prop) continuous_const) (isOpen_lt continuous_const (by fun_prop))
    (eq_univ_of_forall fun z => (hC _ z.2.2).lt_or_gt)
    ((hasFiniteEuler_fin_prod_convex n hl hln).of_homeomorph eU)
    ((hasFiniteEuler_fin_prod_convex n hr hrn).of_homeomorph eV)
    ⟨0, isHomologyFinite_of_isEmpty, eulerCharacteristic_of_isEmpty⟩
  rwa [show (2 : ℤ) * n = n + n - 0 by ring]

variable [T2Space X] {n : ℕ} {Y : Set X} {φ : Fin n → ℝ × ℝ → X}

/-- A part of the strips off their ends is made of copies of the part of the square. -/
theorem nonempty_homeomorph_strip_part
    (hφ : ∀ i, ContinuousOn (φ i) (I ×ˢ I))
    (hinj : ∀ i j, ∀ p ∈ (I ×ˢ I), ∀ q ∈ (I ×ˢ I), φ i p ∉ Y → φ i p = φ j q → i = j ∧ p = q)
    {C : Set (ℝ × ℝ)} (hC : C ⊆ (I ×ˢ I)) (hCY : ∀ i, ∀ p ∈ C, φ i p ∉ Y) :
    Nonempty (Fin n × C ≃ₜ ↥(⋃ i, φ i '' C)) := by
  let f : Fin n × ↥(I ×ˢ I) → X := fun z => φ z.1 z.2
  have hf : Continuous f :=
    continuous_prod_of_discrete_left.2 fun i => (hφ i).comp_continuous continuous_subtype_val
      fun p => p.2
  have : CompactSpace ↥(I ×ˢ I) :=
    isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  have hcl : IsClosedMap f := hf.isClosedMap
  let f' := Yᶜ.restrictPreimage f
  have hemb : IsEmbedding f' :=
    (IsClosedEmbedding.of_continuous_injective_isClosedMap (hf.restrictPreimage)
      (fun z w h => by
        obtain ⟨e1, e2⟩ := hinj z.1.1 w.1.1 z.1.2 z.1.2.2 w.1.2 w.1.2.2 z.2 (congrArg Subtype.val h)
        exact Subtype.ext (Prod.ext e1 (Subtype.ext e2)))
      (hcl.restrictPreimage _)).isEmbedding
  let ι : Fin n × C → f ⁻¹' Yᶜ := fun z => ⟨(z.1, ⟨z.2, hC z.2.2⟩), hCY _ _ z.2.2⟩
  have hι : IsEmbedding ι :=
    IsEmbedding.of_comp (g := fun w : f ⁻¹' Yᶜ => (w.1.1, (w.1.2 : ℝ × ℝ)))
      (by fun_prop) (by fun_prop)
      ((IsEmbedding.id.prodMap IsEmbedding.subtypeVal :
        IsEmbedding (Prod.map id Subtype.val : Fin n × C → Fin n × (ℝ × ℝ))))
  have hg : IsEmbedding (fun z : Fin n × C => φ z.1 z.2) :=
    (IsEmbedding.subtypeVal.comp hemb).comp hι
  refine ⟨hg.toHomeomorph.trans (Homeomorph.setCongr ?_)⟩
  ext x
  simp only [mem_range, mem_iUnion, mem_image, Prod.exists, Subtype.exists, exists_prop]

/-- **Attached strips.**  A space that is a compact set `Y` with `n` strips attached along their
sides over `0` and `1`, embedded and disjoint elsewhere, has Euler characteristic that of `Y`
less `n`. -/
theorem hasFiniteEuler_of_strips (hY : IsCompact Y) (hφ : ∀ i, ContinuousOn (φ i) (I ×ˢ I))
    (hend : ∀ i, ∀ p ∈ (I ×ˢ I), φ i p ∈ Y ↔ p.1 = 0 ∨ p.1 = 1)
    (hinj : ∀ i j, ∀ p ∈ (I ×ˢ I), ∀ q ∈ (I ×ˢ I), φ i p ∉ Y → φ i p = φ j q → i = j ∧ p = q)
    (hcov : ∀ x, x ∈ Y ∨ ∃ i, ∃ p ∈ (I ×ˢ I), φ i p = x) {y : ℤ} (fY : HasFiniteEuler Y y) :
    HasFiniteEuler X (y - n) := by
  classical
  let P : Set (ℝ × ℝ) := {p | (p.1 ≤ 1 / 4 ∨ 3 / 4 ≤ p.1) ∧ p ∈ (I ×ˢ I)}
  let M : Set (ℝ × ℝ) := Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Icc (0 : ℝ) 1
  have hM : M ⊆ (I ×ˢ I) := prod_mono (Icc_subset_Icc (by norm_num) (by norm_num)) subset_rfl
  have hPsub : P ⊆ (I ×ˢ I) := fun p hp => hp.2
  let V : Set X := Y ∪ ⋃ i, φ i '' P
  have hPc : IsCompact P := by
    refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset ?_ hPsub
    exact ((isClosed_le continuous_fst continuous_const).union
      (isClosed_le continuous_const continuous_fst)).inter (isClosed_Icc.prod isClosed_Icc)
  have hVc : IsCompact V := hY.union (isCompact_iUnion fun i =>
    hPc.image_of_continuousOn ((hφ i).mono hPsub))
  have hmid : IsClosed (⋃ i, φ i '' M) :=
    isClosed_iUnion_of_finite fun i =>
      ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn ((hφ i).mono hM)).isClosed
  have hUV : interior Yᶜ ∪ interior V = univ := by
    rw [hY.isClosed.isOpen_compl.interior_eq]
    refine eq_univ_of_forall fun x => or_iff_not_imp_left.2 fun hx => ?_
    replace hx : x ∈ Y := not_not.1 hx
    refine mem_interior.2 ⟨(⋃ i, φ i '' M)ᶜ, fun z hz => ?_, hmid.isOpen_compl, ?_⟩
    · rcases hcov z with hz' | ⟨i, p, hp, rfl⟩
      · exact Or.inl hz'
      · refine Or.inr (mem_iUnion.2 ⟨i, p, ⟨?_, hp⟩, rfl⟩)
        by_contra h
        rw [not_or, not_le, not_le] at h
        exact hz (mem_iUnion.2 ⟨i, p, ⟨⟨h.1.le, h.2.le⟩, hp.2⟩, rfl⟩)
    · rintro h
      obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h
      rcases (hend i p (hM hp)).1 hx with h' | h' <;> linarith [hp.1.1, hp.1.2]
  -- the open strips
  have fU : HasFiniteEuler ↥Yᶜ n := by
    obtain ⟨e⟩ := nonempty_homeomorph_strip_part hφ hinj
      (C := Ioo (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (prod_mono Ioo_subset_Icc_self subset_rfl)
      fun i p hp h => by
        rcases (hend i p ⟨Ioo_subset_Icc_self hp.1, hp.2⟩).1 h with h' | h' <;>
          linarith [hp.1.1, hp.1.2]
    refine (hasFiniteEuler_fin_prod_convex n ((convex_Ioo 0 1).prod (convex_Icc 0 1))
      ((nonempty_Ioo.2 zero_lt_one).prod (nonempty_Icc.2 zero_le_one))).of_homeomorph
      ((Homeomorph.setCongr ?_).trans e.symm)
    refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun i => ?_)
    · obtain ⟨i, p, hp, rfl⟩ := (hcov x).resolve_left hx
      refine mem_iUnion.2 ⟨i, p, ⟨⟨?_, ?_⟩, hp.2⟩, rfl⟩
      · exact hp.1.1.lt_of_ne fun h => hx ((hend i p hp).2 (Or.inl h.symm))
      · exact hp.1.2.lt_of_ne fun h => hx ((hend i p hp).2 (Or.inr h))
    · rintro _ ⟨p, hp, rfl⟩ h
      rcases (hend i p ⟨Ioo_subset_Icc_self hp.1, hp.2⟩).1 h with h' | h' <;>
        linarith [hp.1.1, hp.1.2]
  -- the strips cut off their middle and their ends
  have fI : HasFiniteEuler ↥(Yᶜ ∩ V) (2 * n) := by
    let C : Set (ℝ × ℝ) := (Ioc (0 : ℝ) (1 / 4) ∪ Ico (3 / 4) 1) ×ˢ Icc (0 : ℝ) 1
    have hCS : C ⊆ (I ×ˢ I) := by
      rintro p ⟨h | h, hp⟩ <;> exact ⟨⟨by linarith [h.1], by linarith [h.2]⟩, hp⟩
    have hCY : ∀ i, ∀ p ∈ C, φ i p ∉ Y := fun i p hp h => by
      rcases (hend i p (hCS hp)).1 h with h' | h' <;> rcases hp.1 with h'' | h'' <;>
        linarith [h''.1, h''.2]
    obtain ⟨e⟩ := nonempty_homeomorph_strip_part hφ hinj hCS hCY
    have hl : {p ∈ C | p.1 < (1 / 2 : ℝ)} = Ioc (0 : ℝ) (1 / 4) ×ˢ Icc (0 : ℝ) 1 := by
      ext p
      refine ⟨fun h => ⟨h.1.1.resolve_right fun h' => ?_, h.1.2⟩,
        fun h => ⟨⟨Or.inl h.1, h.2⟩, by linarith [h.1.2]⟩⟩
      linarith [h'.1, h.2]
    have hr : {p ∈ C | (1 / 2 : ℝ) < p.1} = Ico (3 / 4 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
      ext p
      refine ⟨fun h => ⟨h.1.1.resolve_left fun h' => ?_, h.1.2⟩,
        fun h => ⟨⟨Or.inr h.1, h.2⟩, by linarith [h.1.1]⟩⟩
      linarith [h'.2, h.2]
    refine (hasFiniteEuler_fin_prod_two n (C := C) (c := 1 / 2)
      (fun p hp h => by rcases hp.1 with h' | h' <;> linarith [h'.1, h'.2])
      (hl ▸ (convex_Ioc _ _).prod (convex_Icc _ _)) (hr ▸ (convex_Ico _ _).prod (convex_Icc _ _))
      (hl ▸ (nonempty_Ioc.2 (by norm_num)).prod (nonempty_Icc.2 zero_le_one))
      (hr ▸ (nonempty_Ico.2 (by norm_num)).prod (nonempty_Icc.2 zero_le_one))).of_homeomorph
      ((Homeomorph.setCongr ?_).trans e.symm)
    refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun i => ?_)
    · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 (hx.2.resolve_left hx.1)
      refine mem_iUnion.2 ⟨i, p, ⟨?_, hp.2.2⟩, rfl⟩
      rcases hp.1 with h | h
      · exact Or.inl ⟨hp.2.1.1.lt_of_ne fun h' => hx.1 ((hend i p hp.2).2 (Or.inl h'.symm)), h⟩
      · exact Or.inr ⟨h, hp.2.1.2.lt_of_ne fun h' => hx.1 ((hend i p hp.2).2 (Or.inr h'))⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨hCY i p hp, Or.inr (mem_iUnion.2 ⟨i, p, ⟨hp.1.imp (·.2) (·.1), hCS hp⟩, rfl⟩)⟩
  -- the rest retracts onto the compact set
  have fV : HasFiniteEuler V y := by
    have : CompactSpace Y := isCompact_iff_compactSpace.1 hY
    have : CompactSpace P := isCompact_iff_compactSpace.1 hPc
    have hmemV : ∀ i, ∀ p ∈ P, φ i p ∈ V := fun i p hp =>
      Or.inr (mem_iUnion.2 ⟨i, p, hp, rfl⟩)
    let q₀ : Y ⊕ (Fin n × P) → V :=
      Sum.elim (fun z => ⟨z, Or.inl z.2⟩) fun z => ⟨φ z.1 z.2, hmemV _ _ z.2.2⟩
    have hq₀ : Continuous q₀ := (continuous_subtype_val.subtype_mk _).sumElim
      ((continuous_prod_of_discrete_left.2 fun i =>
        ((hφ i).mono hPsub).comp_continuous continuous_subtype_val fun p => p.2).subtype_mk _)
    let q : C(I × (Y ⊕ (Fin n × P)), I × V) :=
      ⟨Prod.map id q₀, continuous_id.prodMap hq₀⟩
    have hq : IsQuotientMap q := IsQuotientMap.of_surjective_continuous (fun z => by
      rcases z.2.2 with hz | hz
      · exact ⟨(z.1, Sum.inl ⟨_, hz⟩), Prod.ext rfl (Subtype.ext rfl)⟩
      · obtain ⟨i, p, hp, he⟩ := mem_iUnion.1 hz
        exact ⟨(z.1, Sum.inr (i, ⟨p, hp⟩)), Prod.ext rfl (Subtype.ext he)⟩) q.continuous
    let r : ℝ → ℝ := fun s => max 0 (min 1 (2 * s - 1 / 2))
    let push : I → ℝ × ℝ → ℝ × ℝ := fun τ p => ((1 - (τ : ℝ)) * p.1 + τ * r p.1, p.2)
    have hr0 : ∀ s, s ≤ 1 / 4 → r s = 0 := fun s hs => by
      simp only [r]
      rw [max_eq_left]
      exact (min_le_right _ _).trans (by linarith)
    have hr1 : ∀ s, 3 / 4 ≤ s → r s = 1 := fun s hs => by
      simp only [r]
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    have hpush : ∀ τ, ∀ p ∈ P, push τ p ∈ P := by
      rintro τ p ⟨hc, hs, ht⟩
      have h0 := τ.2.1
      have h1 := τ.2.2
      rcases hc with h | h
      · refine ⟨Or.inl ?_, ⟨?_, ?_⟩, ht⟩ <;> simp only [push, hr0 _ h] <;> nlinarith [hs.1]
      · refine ⟨Or.inr ?_, ⟨?_, ?_⟩, ht⟩ <;> simp only [push, hr1 _ h] <;> nlinarith [hs.2]
    have hfixp : ∀ τ, ∀ p ∈ P, p.1 = 0 ∨ p.1 = 1 → push τ p = p := by
      rintro τ p hp (h | h) <;> refine Prod.ext ?_ rfl
      · simp [push, h, hr0 0 (by norm_num)]
      · simp [push, h, hr1 1 (by norm_num)]
    let g : C(I × (Y ⊕ (Fin n × P)), V) :=
      ⟨fun z => Sum.elim (fun a : Y => (⟨a.1, Or.inl a.2⟩ : V))
        (fun w : Fin n × P => ⟨φ w.1 (push z.1 w.2), hmemV _ _ (hpush _ _ w.2.2)⟩) z.2, by
        have h : Continuous fun z : (I × Y) ⊕ (I × (Fin n × P)) =>
            Sum.elim (fun a : I × Y => (⟨a.2, Or.inl a.2.2⟩ : V))
              (fun w : I × (Fin n × P) =>
                (⟨φ w.2.1 (push w.1 w.2.2), hmemV _ _ (hpush _ _ w.2.2.2)⟩ : V)) z := by
          refine Continuous.sumElim
            ((continuous_subtype_val.comp continuous_snd).subtype_mk _) (Continuous.subtype_mk ?_ _)
          refine (Homeomorph.prodComm _ _).comp_continuous_iff'.1 ?_
          refine (Homeomorph.prodAssoc _ _ _).symm.comp_continuous_iff'.1 ?_
          refine continuous_prod_of_discrete_left.2 fun i => ?_
          refine ((hφ i).mono hPsub).comp_continuous ?_ fun z => hpush _ _ z.1.2
          show Continuous fun z : P × I => push z.2 z.1
          simp only [push, r]
          fun_prop
        refine (h.comp (Homeomorph.prodSumDistrib (X := I) (Y := Y)
          (Z := Fin n × P)).continuous).congr ?_
        rintro ⟨τ, a | b⟩ <;> rfl⟩
    have hkey : ∀ τ i, ∀ p ∈ P, φ i p ∈ Y → φ i (push τ p) = φ i p := fun τ i p hp h => by
      rw [hfixp τ p hp ((hend i p hp.2).1 h)]
    have hg : FactorsThrough g q := by
      rintro ⟨τ, u⟩ ⟨τ', v⟩ he
      obtain rfl : τ = τ' := congrArg Prod.fst he
      have h : (q₀ u : X) = q₀ v := congrArg (fun z => (z.2 : X)) he
      refine Subtype.ext ?_
      rcases u with a | ⟨i, p⟩ <;> rcases v with a' | ⟨j, p'⟩
      · exact h
      · show (a : X) = φ j (push τ p')
        rw [hkey τ j _ p'.2 (by rw [show φ j p' = a from h.symm]; exact a.2)]
        exact h
      · show φ i (push τ p) = (a' : X)
        rw [hkey τ i _ p.2 (by rw [show φ i p = a' from h]; exact a'.2)]
        exact h
      · show φ i (push τ p) = φ j (push τ p')
        by_cases hY' : φ i p ∈ Y
        · rw [hkey τ i _ p.2 hY', hkey τ j _ p'.2 (by rw [← show φ i p = φ j p' from h]; exact hY')]
          exact h
        · obtain ⟨rfl, e⟩ := hinj i j _ p.2.2 _ p'.2.2 hY' h
          rw [e]
    let G := hq.lift g hg
    have hG : ∀ z, G (q z) = g z := fun z => DFunLike.congr_fun (hq.lift_comp g hg) z
    let H : C(V × I, V) := G.comp ⟨Prod.swap, continuous_swap⟩
    refine fY.of_homotopyEquiv
      (homotopyEquivOfDeformation (subset_union_left) H (fun x => ?_) (fun x => ?_)
        fun x hx t => ?_).symm
    · obtain ⟨⟨τ, u⟩, hu⟩ := hq.surjective ((0 : I), x)
      obtain ⟨rfl, rfl⟩ : τ = 0 ∧ q₀ u = x := Prod.mk.inj hu
      show G (q (0, u)) = q₀ u
      rw [hG]
      rcases u with a | ⟨i, p⟩
      · rfl
      · refine Subtype.ext ?_
        show φ i (push 0 p) = φ i p
        simp [push]
    · obtain ⟨⟨τ, u⟩, hu⟩ := hq.surjective ((1 : I), x)
      obtain ⟨rfl, rfl⟩ : τ = 1 ∧ q₀ u = x := Prod.mk.inj hu
      show (G (q (1, u)) : X) ∈ Y
      rw [hG]
      rcases u with a | ⟨i, p⟩
      · exact a.2
      · refine (hend i _ (hPsub (hpush 1 p p.2))).2 ?_
        rcases p.2.1 with h | h
        · exact Or.inl (by simp [push, hr0 _ h])
        · exact Or.inr (by simp [push, hr1 _ h])
    · show G (q (t, Sum.inl ⟨x, hx⟩)) = x
      rw [hG]
      rfl
  obtain ⟨a, ha, hU⟩ := fU
  obtain ⟨b, hb, hV⟩ := fV
  obtain ⟨c, hc, hI⟩ := fI
  obtain ⟨h1, h2⟩ := IsHomologyFinite.of_cover Yᶜ V hUV (ha.mono (le_max_left a (max b c)))
    (hb.mono ((le_max_left b c).trans (le_max_right a _)))
    (hc.mono ((le_max_right b c).trans (le_max_right a _)))
  exact ⟨_, h1, by rw [h2, hU, hV, hI]; ring⟩

end FoamCat
