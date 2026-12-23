/-
The two notions of a direct sum of simple Lie superalgebras agree.
-/
import Canon.Lemmas.Links2.Proofs.LieSuper.Basic
import Canon.Lemmas.LieSuper.Ladder.Equiv
import Canon.LieSuper.DirectSum
import Canon.Other.Proofs.FiniteType.LieWeightSystem.Simple

/-!
# Direct sums of simple Lie superalgebras in the two parts of the library

The official notion asks for an isomorphism with a product of one or more simple Lie superalgebras;
the notion of the proofs asks for finitely many simple ideals of which the Lie superalgebra is the
internal direct sum.  They agree, except that the zero algebra is an empty sum in the second sense.

## Main results

* `Published2.Links.SuperLie.isDirectSumOfSimple_iff`: a Lie superalgebra is simple or a direct sum
  of simple ones exactly when it is not zero and the internal direct sum of simple ideals.
* `Published2.Links.SuperLie.isSimpleIdeal_iff`: a simple ideal is an ideal that is a simple Lie
  superalgebra.
* `Published2.Links.SuperLie.isIsomorphic_pi`: a direct sum of ideals is isomorphic to their
  product.
-/

noncomputable section

namespace Published2.Links.SuperLie

variable {K : Type*} {L : Type*} [Field K] [AddCommGroup L] [Module K L]

/-- An ideal of a Lie superalgebra is a Lie superalgebra, with the bracket of the whole. -/
def onIdeal (g : LieSuperalgebraB K L) {I : Submodule K L} (hI : g.IsIdeal I) :
    LieSuperalgebraB K I where
  part i := (g.part i).comap I.subtype
  isCompl := by
    constructor
    · exact Submodule.disjoint_def.2 fun x h0 h1 =>
        Subtype.ext (Submodule.disjoint_def.1 g.isCompl.disjoint _ h0 h1)
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 (hI.1 x.2)
      have hx : x = (⟨u, hu.1⟩ : I) + ⟨v, hv.1⟩ := Subtype.ext huv.symm
      rw [hx]
      exact Submodule.add_mem_sup (show (⟨u, hu.1⟩ : I) ∈ (g.part 0).comap I.subtype from hu.2)
        (show (⟨v, hv.1⟩ : I) ∈ (g.part 1).comap I.subtype from hv.2)
  bracket := LinearMap.mk₂ K (fun x y => (⟨g.bracket x y, hI.2 x y y.2⟩ : I))
    (fun x x' y => Subtype.ext (by simp)) (fun c x y => Subtype.ext (by simp))
    (fun x y y' => Subtype.ext (by simp)) (fun c x y => Subtype.ext (by simp))
  bracket_mem i j x y hx hy := g.bracket_mem i j x y hx hy
  bracket_skew i j x y hx hy := Subtype.ext (g.bracket_skew i j x y hx hy)
  jacobi i j k x y z hx hy hz := Subtype.ext (g.jacobi i j k x y z hx hy hz)

/-- A simple ideal of the proofs is an ideal that is a simple Lie superalgebra. -/
theorem isSimpleIdeal_iff (g : Canon.FiniteType.LieSuperalgebra K L) (I : Submodule K L) :
    g.IsSimpleIdeal I ↔ ∃ hI : (toOfficial g).IsIdeal I, (onIdeal (toOfficial g) hI).IsSimple := by
  constructor
  · intro h
    refine ⟨⟨h.graded, fun x y hy => h.bracket_mem x y hy⟩, ?_, fun J hJ => ?_⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := h.not_abelian
      exact ⟨⟨x, hx⟩, ⟨y, hy⟩, fun h0 => hxy (congrArg Subtype.val h0)⟩
    · have hinj := Submodule.map_injective_of_injective I.injective_subtype
      have hle : J.map I.subtype ≤ I := Submodule.map_subtype_le I J
      have hgr : g.toSuperGrading.IsGraded (J.map I.subtype) := by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 (hJ.1 hx)
        exact Submodule.add_mem_sup ⟨⟨u, hu.1, rfl⟩, hu.2⟩ ⟨⟨v, hv.1, rfl⟩, hv.2⟩
      have hbr : ∀ x ∈ I, ∀ y ∈ J.map I.subtype, g.bracket x y ∈ J.map I.subtype := by
        rintro x hx _ ⟨y, hy, rfl⟩
        exact ⟨_, hJ.2 ⟨x, hx⟩ y hy, rfl⟩
      rcases h.eq_bot_or_eq _ hle hgr hbr with h0 | h0
      · exact Or.inl (hinj (h0.trans (Submodule.map_bot _).symm))
      · exact Or.inr (hinj (h0.trans (by rw [Submodule.map_top, Submodule.range_subtype])))
  · rintro ⟨hI, h1, h2⟩
    refine ⟨⟨hI.1, fun x y hy => hI.2 x y hy⟩, ?_, fun J hJ hg hb => ?_⟩
    · obtain ⟨x, y, hxy⟩ := h1
      exact ⟨x, x.2, y, y.2, fun h0 => hxy (Subtype.ext h0)⟩
    · have hmap : (J.comap I.subtype).map I.subtype = J := by
        rw [Submodule.map_comap_subtype, inf_eq_right.2 hJ]
      have hid : (onIdeal (toOfficial g) hI).IsIdeal (J.comap I.subtype) := by
        refine ⟨fun x hx => ?_, fun x y hy => hb x x.2 y hy⟩
        obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 (hg hx)
        have e : x = (⟨u, hJ hu.1⟩ : I) + ⟨v, hJ hv.1⟩ := Subtype.ext huv.symm
        rw [e]
        exact Submodule.add_mem_sup ⟨hu.1, hu.2⟩ ⟨hv.1, hv.2⟩
      rcases h2 _ hid with h0 | h0
      · exact Or.inl (by rw [← hmap, h0, Submodule.map_bot])
      · exact Or.inr (by rw [← hmap, h0, Submodule.map_top, Submodule.range_subtype])

/-- An ideal of a Lie superalgebra is closed under brackets on both sides. -/
theorem bracket_mem_of_isIdeal {g : LieSuperalgebraB K L} {I : Submodule K L} (hI : g.IsIdeal I)
    {x : L} (hx : x ∈ I) (y : L) : g.bracket x y ∈ I := by
  have key : ∀ (i j : ZMod 2) (u v : L), u ∈ I → u ∈ g.part i → v ∈ g.part j →
      g.bracket u v ∈ I := fun i j u v hu hui hvj => by
    rw [g.bracket_skew i j u v hui hvj]
    exact I.neg_mem (I.smul_mem _ (hI.2 v u hu))
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 (hI.1 hx)
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1
    (g.isCompl.sup_eq_top ▸ Submodule.mem_top (x := y))
  simp only [map_add, LinearMap.add_apply]
  exact I.add_mem (I.add_mem (key 0 0 u a hu.1 hu.2 ha) (key 1 0 v a hv.1 hv.2 ha))
    (I.add_mem (key 0 1 u b hu.1 hu.2 hb) (key 1 1 v b hv.1 hv.2 hb))

/-- A Lie superalgebra that is the direct sum of ideals is isomorphic to their product. -/
theorem isIsomorphic_pi {g : LieSuperalgebraB K L} {k : ℕ} {I : Fin k → Submodule K L}
    (h : DirectSum.IsInternal I) (hI : ∀ j, g.IsIdeal (I j)) :
    g.IsIsomorphic (LieSuperalgebraB.pi fun j => onIdeal g (hI j)) := by
  let e : (∀ j, I j) ≃ₗ[K] L := (DirectSum.linearEquivFunOnFintype K (Fin k) fun j => I j).symm ≪≫ₗ
    LinearEquiv.ofBijective (DirectSum.coeLinearMap I) h
  have he : ∀ x : ∀ j, I j, e x = ∑ j, (x j : L) := fun x => by
    have h1 : (e : (∀ j, I j) →ₗ[K] L) = ∑ j, (I j).subtype ∘ₗ LinearMap.proj j := by
      refine LinearMap.pi_ext' fun j => LinearMap.ext fun y => ?_
      have h2 : e (Pi.single j y) = y := by
        simp only [e, LinearEquiv.trans_apply, DirectSum.linearEquivFunOnFintype_symm_single]
        exact DirectSum.coeLinearMap_lof I j y
      simp only [LinearMap.comp_apply, LinearMap.single_apply, LinearEquiv.coe_coe, h2,
        LinearMap.sum_apply, LinearMap.proj_apply, Submodule.subtype_apply]
      rw [Finset.sum_eq_single j (fun l _ hl => by rw [Pi.single_eq_of_ne hl]; rfl)
        (fun hj => absurd (Finset.mem_univ j) hj), Pi.single_eq_same]
    simpa using LinearMap.congr_fun h1 x
  have hpart : ∀ (i : ZMod 2) (x : ∀ j, I j), (∀ j, (x j : L) ∈ g.part i) → e x ∈ g.part i :=
    fun i x hx => he x ▸ Submodule.sum_mem _ fun j _ => hx j
  let p := LieSuperalgebraB.pi fun j => onIdeal g (hI j)
  have hdisj : ∀ {x : L}, x ∈ g.part 0 → x ∈ g.part 1 → x = 0 := fun h0 h1 =>
    Submodule.disjoint_def.1 g.isCompl.disjoint _ h0 h1
  refine ⟨e.symm, fun i x hx => ?_, fun x y => ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective x
    rw [e.symm_apply_apply]
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1
      (p.isCompl.sup_eq_top ▸ Submodule.mem_top (x := x))
    have ha' := hpart 0 a fun j => ha j trivial
    have hb' := hpart 1 b fun j => hb j trivial
    rw [map_add] at hx
    rcases Canon.FiniteType.zmod_two_eq i with rfl | rfl
    · have h0 : e b = 0 := hdisj ((Submodule.add_mem_iff_right _ ha').1 hx) hb'
      rwa [(map_eq_zero_iff e e.injective).1 h0, add_zero]
    · have h0 : e a = 0 := hdisj ha' ((Submodule.add_mem_iff_left _ hb').1 hx)
      rwa [(map_eq_zero_iff e e.injective).1 h0, zero_add]
  · obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [LinearEquiv.symm_apply_eq, e.symm_apply_apply, e.symm_apply_apply, he, he, he, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_single j (fun l _ hl => ?_) fun hj => absurd (Finset.mem_univ j) hj
    exact Submodule.disjoint_def.1 (h.submodule_iSupIndep.pairwiseDisjoint hl) _
      (bracket_mem_of_isIdeal (hI l) (x l).2 _) ((hI j).2 _ _ (y j).2)

/-- The summands of a direct sum of simple Lie superalgebras are simple ideals. -/
theorem isDirectSumOfSimple_of_isIsomorphic {g : Canon.FiniteType.LieSuperalgebra K L} {n : ℕ}
    {V : Fin n → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    (s : ∀ j, LieSuperalgebraB K (V j)) (hs : ∀ j, (s j).IsSimple)
    (h : (toOfficial g).IsIsomorphic (LieSuperalgebraB.pi s)) : g.IsDirectSumOfSimple := by
  obtain ⟨e, he, hb⟩ := h
  have hes := LieSuperalgebraB.symm_mem_part_of_linearEquiv e he
  let ι := fun j => (e.symm : (∀ j, V j) →ₗ[K] L) ∘ₗ LinearMap.single K V j
  have hι : ∀ j v, ι j v = e.symm (Pi.single j v) := fun _ _ => rfl
  have hinj : ∀ j, Function.Injective (ι j) := fun j =>
    e.symm.injective.comp (Pi.single_injective j)
  have hpart : ∀ (j : Fin n) (i : ZMod 2) (v : V j), v ∈ (s j).part i → ι j v ∈ g.part i := by
    refine fun j i v hv => hes i (Pi.single j v) fun l _ => ?_
    show (Pi.single j v : ∀ j, V j) l ∈ (s l).part i
    rcases eq_or_ne l j with rfl | hl
    · rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hl]
      exact zero_mem _
  have hbr : ∀ (j : Fin n) (x : L) (v : V j),
      g.bracket x (ι j v) = ι j ((s j).bracket (e x j) v) := fun j x v => by
    refine e.injective ((hb x (ι j v)).trans ?_)
    rw [hι, hι, e.apply_symm_apply, e.apply_symm_apply]
    funext l
    show (s l).bracket (e x l) ((Pi.single j v : ∀ j, V j) l) = _
    rcases eq_or_ne l j with rfl | hl
    · rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hl, Pi.single_eq_of_ne hl, map_zero]
  refine ⟨n, fun j => LinearMap.range (ι j), ?_, fun j => (isSimpleIdeal_iff g _).2 ?_⟩
  · refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun j => ?_) ?_
    · have hle : ⨆ l ≠ j, LinearMap.range (ι l) ≤
          LinearMap.ker (LinearMap.proj j ∘ₗ (e : L →ₗ[K] ∀ j, V j)) := by
        refine iSup₂_le fun l hl => ?_
        rintro _ ⟨v, rfl⟩
        simp [hι, Pi.single_eq_of_ne hl.symm]
      refine Submodule.disjoint_def.2 ?_
      rintro _ ⟨v, rfl⟩ hx
      have h0 := hle hx
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, hι, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply, LinearMap.proj_apply, Pi.single_eq_same] at h0
      rw [h0, map_zero]
    · simp only [ι, LinearMap.range_comp]
      rw [← Submodule.map_iSup, LinearMap.iSup_range_single, Submodule.map_top,
        LinearEquiv.range]
  · have hI : (toOfficial g).IsIdeal (LinearMap.range (ι j)) := by
      refine ⟨?_, ?_⟩
      · rintro _ ⟨v, rfl⟩
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1
          ((s j).isCompl.sup_eq_top ▸ Submodule.mem_top (x := v))
        rw [map_add]
        exact Submodule.add_mem_sup ⟨⟨a, rfl⟩, hpart j 0 a ha⟩ ⟨⟨b, rfl⟩, hpart j 1 b hb⟩
      · rintro x _ ⟨v, rfl⟩
        exact ⟨_, (hbr j x v).symm⟩
    refine ⟨hI, (hs j).of_isIsomorphic ⟨LinearEquiv.ofInjective (ι j) (hinj j),
      fun i v hv => hpart j i v hv, fun v w => Subtype.ext ?_⟩⟩
    refine Eq.trans ?_ (hbr j (ι j v) w).symm
    rw [hι j v, e.apply_symm_apply, Pi.single_eq_same]
    rfl

/-- **Direct sums of simple Lie superalgebras agree.**  A Lie superalgebra is, in the official
sense, simple or a direct sum of simple ones exactly when it is not zero and is a direct sum of
finitely many simple ideals, which is the notion of the proofs; that notion counts the zero algebra
as the empty sum. -/
theorem isDirectSumOfSimple_iff (g : Canon.FiniteType.LieSuperalgebra K L) :
    (toOfficial g).IsDirectSumOfSimple ↔ g.IsDirectSumOfSimple ∧ Nontrivial L := by
  constructor
  · rintro ⟨n, V, _, _, s, hs, h⟩
    refine ⟨isDirectSumOfSimple_of_isIsomorphic s hs h, ?_⟩
    obtain ⟨e, -, -⟩ := h
    obtain ⟨⟨x, y, hxy⟩, -⟩ := hs 0
    have : Nontrivial (V 0) := ⟨_, _, hxy⟩
    exact e.toEquiv.nontrivial
  · rintro ⟨⟨k, I, hint, hI⟩, hL⟩
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
      subst h0
      have h1 := hint.submodule_iSup_eq_top
      rw [iSup_of_empty] at h1
      exact bot_ne_top h1
    choose hid hs using fun j => (isSimpleIdeal_iff g (I j)).1 (hI j)
    exact ⟨n, fun j => I j, inferInstance, inferInstance, _, hs, isIsomorphic_pi hint hid⟩

end Published2.Links.SuperLie

end
