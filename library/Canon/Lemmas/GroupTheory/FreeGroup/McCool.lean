import Canon.Lemmas.GroupTheory.ExtensionPresented
import Canon.Lemmas.GroupTheory.FreeGroup.BasisClasses
import Canon.Lemmas.GroupTheory.FreeGroup.ClassStabilizer
import Canon.Lemmas.GroupTheory.FreeGroup.Lowering
import Canon.Lemmas.GroupTheory.FreeGroup.NielsenReduction
import Canon.Lemmas.GroupTheory.StabilizerPaths
import Canon.Lemmas.Surface.PointPush.PantsGroup
import Canon.Lemmas.GroupTheory.FreeGroup.WhiteheadGeneration
import Mathlib.Data.Finite.Prod
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# McCool's theorem

The automorphisms of a free group of finite rank that keep finitely many conjugacy classes form
a finitely presented group, as do their classes modulo inner automorphisms.

The classes are weighed by cyclic length. A path of Whitehead generators is weighed by many
copies of them followed by the basis family; lowering it leaves only permutations of the letters.

## Main results

* `FreeGroup.isFinitelyPresented_outerStabilizer`
* `FreeGroup.isFinitelyPresented_classStabilizer`
-/

namespace FreeGroup

variable {α ι : Type*}

open MulAction

section Generation

variable [DecidableEq α] [Fintype α]

omit [Fintype α] in
/-- The value of a path of Whitehead generators is the product of their outer classes. -/
theorem pathValue_outer (L : List (WhiteheadGen α)) :
    pathValue WhiteheadGen.outer L = pathOuter L := by
  induction L with
  | nil => rfl
  | cons t L ih => simp [pathValue, pathOuter, ih]

end Generation

/-- The outer automorphisms that keep given classes. -/
def outerStabilizer (U : ι → FreeGroup α) : Subgroup (OuterAut α) :=
  (classStabilizer U).map toOuter

/-- The classes of the images of given elements. -/
def imageClasses (U : ι → FreeGroup α) (q : OuterAut α) : ι → ConjClasses (FreeGroup α) :=
  Quotient.liftOn q (fun φ i => ConjClasses.mk (φ (U i))) fun φ ψ h => by
    obtain ⟨c, hc⟩ := QuotientGroup.eq.1 (Quotient.sound h)
    obtain rfl : ψ = φ * MulAut.conj c := by rw [hc]; group
    funext i
    exact ConjClasses.mk_eq_mk_iff_isConj.2
      (φ.toMonoidHom.map_isConj (isConj_iff.2 ⟨c, rfl⟩))

/-- Two outer classes have the same images of the classes exactly when they differ by the outer
stabiliser. -/
theorem imageClasses_eq_iff (U : ι → FreeGroup α) (q q' : OuterAut α) :
    imageClasses U q = imageClasses U q' ↔ q⁻¹ * q' ∈ outerStabilizer U := by
  obtain ⟨φ, rfl⟩ := QuotientGroup.mk'_surjective _ q
  obtain ⟨ψ, rfl⟩ := QuotientGroup.mk'_surjective _ q'
  constructor
  · intro h
    refine ⟨φ⁻¹ * ψ, fun i => ?_, by simp⟩
    have h' : IsConj (φ (U i)) (ψ (U i)) := ConjClasses.mk_eq_mk_iff_isConj.1 (congrFun h i)
    have h'' := φ.symm.toMonoidHom.map_isConj h'.symm
    simpa using h''
  · rintro ⟨θ, hθ, he⟩
    rw [← _root_.map_inv, ← _root_.map_mul] at he
    obtain ⟨c, hc⟩ := QuotientGroup.eq.1 he
    funext i
    obtain rfl : ψ = φ * (θ * MulAut.conj c) := by rw [hc]; group
    refine ConjClasses.mk_eq_mk_iff_isConj.2 (φ.toMonoidHom.map_isConj
      ((hθ i).symm.trans (θ.toMonoidHom.map_isConj (isConj_iff.2 ⟨c, rfl⟩))))

variable [DecidableEq α] [Fintype α] [Fintype ι]

omit [Fintype α] in
/-- The weight on a finite family is the sum of the cyclic lengths of the images. -/
theorem autWeight_eq_sum (U : ι → FreeGroup α) (φ : MulAut (FreeGroup α)) :
    autWeight ((Finset.univ : Finset ι).toList.map U) φ = ∑ i, cyclicLength (φ (U i)) := by
  rw [autWeight, List.map_map, ← Finset.sum_map_toList]
  rfl

/-- The group of outer automorphisms that keep finitely many classes of least total length is
finitely presented. -/
theorem isFinitelyPresented_outerStabilizer_of_minimal (U : ι → FreeGroup α)
    (hmin : ∀ q, weight ((Finset.univ : Finset ι).toList.map U) 1 ≤
      weight ((Finset.univ : Finset ι).toList.map U) q) :
    Group.IsFinitelyPresented (outerStabilizer U) := by
  set LU := (Finset.univ : Finset ι).toList.map U with hLU
  set w₀ := weight LU 1
  let X := OuterAut α ⧸ outerStabilizer U
  have hinv : ∀ q q' : OuterAut α, q⁻¹ * q' ∈ outerStabilizer U →
      weight LU q = weight LU q' := by
    intro q q' h
    have h := (imageClasses_eq_iff U q q').2 h
    obtain ⟨φ, rfl⟩ := QuotientGroup.mk'_surjective _ q
    obtain ⟨ψ, rfl⟩ := QuotientGroup.mk'_surjective _ q'
    rw [weight_toOuter, weight_toOuter, hLU, autWeight_eq_sum, autWeight_eq_sum]
    exact Finset.sum_congr rfl fun i _ =>
      cyclicLength_eq_of_isConj (ConjClasses.mk_eq_mk_iff_isConj.1 (congrFun h i))
  let wX : X → ℕ := fun x => Quotient.liftOn' x (weight LU) fun q q' h =>
    hinv q q' (QuotientGroup.leftRel_apply.1 h)
  let S : Set X := {x | wX x ≤ w₀}
  let x₀ : X := QuotientGroup.mk 1
  have hwX : ∀ q : OuterAut α, wX (q • x₀) = weight LU q := fun q => by
    show weight LU (q * 1) = _
    rw [mul_one]
  have hmem : ∀ q : OuterAut α, q • x₀ ∈ S ↔ weight LU q ≤ w₀ := fun q => by
    show wX _ ≤ _ ↔ _
    rw [hwX]
  -- finitely many points of least weight
  have hfin : S.Finite := by
    let cls : X → ι → ConjClasses (FreeGroup α) := fun x =>
      Quotient.liftOn' x (imageClasses U) fun q q' h =>
        (imageClasses_eq_iff U q q').2 (QuotientGroup.leftRel_apply.1 h)
    have hinj : Function.Injective cls := by
      intro x y h
      induction x using QuotientGroup.induction_on with | H q => ?_
      induction y using QuotientGroup.induction_on with | H q' => ?_
      exact QuotientGroup.eq.2 ((imageClasses_eq_iff U q q').1 h)
    let short : Set (ConjClasses (FreeGroup α)) :=
      (fun L => ConjClasses.mk (mk L)) '' {L : List (α × Bool) | L.length ≤ w₀}
    refine Set.Finite.of_finite_image
      ((Set.Finite.pi' fun _ : ι => ((List.finite_length_le _ w₀).image _ : short.Finite)).subset
        ?_) hinj.injOn
    rintro _ ⟨x, hx, rfl⟩ i
    induction x using QuotientGroup.induction_on with | H q => ?_
    obtain ⟨φ, rfl⟩ := QuotientGroup.mk'_surjective _ q
    refine ⟨cyclicWord (φ (U i)), ?_,
      ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_mk_cyclicWord _)⟩
    have hx' : autWeight LU φ ≤ w₀ := hx
    rw [hLU, autWeight_eq_sum] at hx'
    exact (Finset.single_le_sum (f := fun i => cyclicLength (φ (U i)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hx'
  have hstays : ∀ {b : ℕ} {W : List (FreeGroup α)},
      (∀ q, weight W q ≤ b → weight LU q ≤ w₀) → ∀ (L : List (WhiteheadGen α)) (q : OuterAut α),
        Within W b q L → StaysIn WhiteheadGen.outer S (q • x₀) L := by
    intro b W hb L
    induction L with
    | nil => exact fun q h => (hmem q).2 (hb q h)
    | cons t L ih =>
      intro q h
      refine ⟨(hmem q).2 (hb q h.1), ?_⟩
      rw [← mul_smul]
      exact ih _ h.2
  have hwithin : ∀ (L : List (WhiteheadGen α)) (q : OuterAut α),
      StaysIn WhiteheadGen.outer S (q • x₀) L → Within LU w₀ q L := by
    intro L
    induction L with
    | nil => exact fun q h => (hmem q).1 h
    | cons t L ih =>
      intro q h
      exact ⟨(hmem q).1 h.1, ih _ (by rw [mul_smul]; exact h.2)⟩
  have hx₀S : x₀ ∈ S := by simpa using (hmem 1).2 (le_refl w₀)
  have hfp := isFinitelyPresented_stabilizer_of_paths (ev := WhiteheadGen.outer (α := α))
    WhiteheadGen.symm WhiteheadGen.outer_symm hfin x₀ hx₀S 6 (by omega) ?gen ?rel
  case gen =>
    intro q hq
    obtain ⟨L, hL⟩ := exists_pathOuter_eq q
    obtain ⟨b, hb⟩ := exists_within_bound LU 1 L
    have hwq : weight LU q = w₀ := by
      rw [← hwX q, mem_stabilizer_iff.1 hq]
      rfl
    obtain ⟨L', hL', hs⟩ := exists_lowered (c := w₀) L hb le_rfl (by
      rw [hL, mul_one, hwq])
    refine ⟨L', ?_, by rw [pathValue_outer, ← pathOuter_eq_of_swaps hs, hL]⟩
    simpa using hstays (fun _ h => h) L' 1 hL'
  case rel =>
    intro L hL hval
    rw [pathValue_outer] at hval
    obtain ⟨b, hb⟩ := exists_within_bound (basisFamily α) 1 L
    set W := (List.replicate (b + 1) LU).flatten ++ basisFamily α with hW
    have hwW : ∀ q, weight W q = (b + 1) * weight LU q + weight (basisFamily α) q := by
      intro q
      obtain ⟨φ, rfl⟩ := QuotientGroup.mk'_surjective _ q
      have hrep : ∀ k : ℕ, autWeight (List.replicate k LU).flatten φ = k * autWeight LU φ := by
        intro k
        induction k with
        | zero => simp [autWeight]
        | succ k ih =>
          simp only [autWeight, List.replicate_succ, List.flatten_cons, List.map_append,
            List.sum_append] at *
          rw [ih]; ring
      simp only [weight_toOuter, hW]
      rw [← hrep, autWeight, List.map_append, List.sum_append]
      rfl
    set v₀ := weight (basisFamily α) 1
    have hv₀ : v₀ ≤ b := hb.head
    have hbound : Within W ((b + 1) * w₀ + b) 1 L := by
      have hLU' := hwithin L 1 (by simpa using hL)
      revert hb hLU'
      clear hval hL
      generalize (1 : OuterAut α) = q
      intro hb h'
      induction L generalizing q with
      | nil => simp only [Within, hwW] at *; nlinarith
      | cons t L ih =>
        refine ⟨?_, ih _ hb.2 h'.2⟩
        rw [hwW]
        have := hb.1
        have := h'.1
        nlinarith
    have hU : ∀ q, weight W q ≤ (b + 1) * w₀ + b → weight LU q ≤ w₀ := by
      intro q h
      rw [hwW] at h
      by_contra hlt
      have := Nat.mul_le_mul_left (b + 1) (not_le.1 hlt)
      rw [Nat.mul_succ] at this
      omega
    obtain ⟨L', hL', hs⟩ := exists_lowered (c := (b + 1) * w₀ + v₀) L hbound
      (by rw [hwW]) (by rw [hval, one_mul, hwW])
    have hconv : ∀ M M', Swap W ((b + 1) * w₀ + b) 1 M M' →
        Exchange WhiteheadGen.outer S x₀ 6 M M' := by
      rintro M M' ⟨P, A, B, Q, rfl, rfl, hA, hB, he, hWA, hWB⟩
      exact ⟨P, A, B, Q, rfl, rfl, hA, hB, by rw [pathValue_outer, pathValue_outer, he],
        by simpa [pathValue_outer] using hstays hU A _ hWA,
        by simpa [pathValue_outer] using hstays hU B _ hWB⟩
    have hperm : ∀ q, weight W q ≤ (b + 1) * w₀ + v₀ →
        ∃ π : letterPerms α, toOuter (permAut π) = q := by
      intro q hq
      have h1 : weight LU q = w₀ := le_antisymm (hU q (by omega)) (hmin q)
      rw [hwW, h1] at hq
      exact exists_perm_of_weight_le q (by omega)
    have hpS : ∀ π : letterPerms α, toOuter (permAut π) • x₀ ∈ S := fun π => (hmem _).2 (by
      have := WhiteheadGen.weight_perm π LU 1
      rw [mul_one] at this
      exact this.le)
    -- a path among permutations is one permutation
    have hcollapse : ∀ M : List (WhiteheadGen α), Within W ((b + 1) * w₀ + v₀) 1 M →
        ∃ π, toOuter (permAut π) = pathOuter M ∧
          Relation.EqvGen (Exchange WhiteheadGen.outer S x₀ 6) M [.perm π] := by
      intro M
      induction M using List.reverseRecOn with
      | nil =>
        intro _
        refine ⟨1, by simp [pathOuter], .rel _ _ ⟨[], [], [.perm 1], [], rfl, rfl, by simp,
          by simp, ?_, ?_, ?_⟩⟩
        · simp [pathValue, WhiteheadGen.outer, WhiteheadGen.aut]
        · simpa [pathValue, StaysIn] using hx₀S
        · simp [pathValue, StaysIn, WhiteheadGen.outer, WhiteheadGen.aut, hx₀S]
      | append_singleton M t ih =>
        intro h
        obtain ⟨π, hπ, hMπ⟩ := ih (within_append.1 h).1
        have hlast := h.last
        rw [mul_one] at hlast
        obtain ⟨π', hπ'⟩ := hperm _ hlast
        refine ⟨π', hπ', .trans _ ([.perm π] ++ [t]) _ ?_ (.rel _ _
          ⟨[], [.perm π, t], [.perm π'], [], rfl, rfl, by simp, by simp, ?_, ?_, ?_⟩)⟩
        · clear hπ ih h hlast hπ'
          generalize [WhiteheadGen.perm π] = N at hMπ ⊢
          induction hMπ with
          | rel M M' h =>
            obtain ⟨P, A, B, Q, rfl, rfl, r⟩ := h
            exact .rel _ _ ⟨P, A, B, Q ++ [t], by simp, by simp, r⟩
          | refl => exact .refl _
          | symm _ _ _ ih => exact .symm _ _ ih
          | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
        · rw [pathValue_outer, pathValue_outer]
          simp only [pathOuter, one_mul, WhiteheadGen.outer, WhiteheadGen.aut, hπ', hπ,
            pathOuter_append]
        · simp only [pathValue, one_smul, StaysIn]
          refine ⟨hx₀S, hpS π, ?_⟩
          show toOuter t.aut • toOuter (permAut π) • x₀ ∈ S
          rw [← mul_smul, hπ, show toOuter t.aut * pathOuter M = pathOuter (M ++ [t]) by
            simp [pathOuter_append, pathOuter, WhiteheadGen.outer], ← hπ']
          exact hpS π'
        · simpa [pathValue, StaysIn, WhiteheadGen.outer, WhiteheadGen.aut] using
            ⟨hx₀S, hpS π'⟩
    obtain ⟨π, hπ, hLπ⟩ := hcollapse L' hL'
    rw [← pathOuter_eq_of_swaps hs, hval] at hπ
    refine (Relation.EqvGen.mono hconv _ _ hs).trans _ _ _ (hLπ.trans _ _ _ (.rel _ _
      ⟨[], [.perm π], [], [], rfl, rfl, by simp, by simp, ?_, ?_, ?_⟩))
    · rw [pathValue_outer, pathValue_outer]
      simp only [pathOuter, one_mul, WhiteheadGen.outer, WhiteheadGen.aut, hπ]
    · simpa [pathValue, StaysIn, WhiteheadGen.outer, WhiteheadGen.aut] using ⟨hx₀S, hpS π⟩
    · simpa [pathValue, StaysIn] using hx₀S
  have hstab : stabilizer (OuterAut α) x₀ = outerStabilizer U := stabilizer_quotient _
  exact Group.IsFinitelyPresented.equiv (MulEquiv.subgroupCongr hstab) (h := hfp)

/-- **McCool's theorem**, modulo inner automorphisms. -/
theorem isFinitelyPresented_outerStabilizer (U : ι → FreeGroup α) :
    Group.IsFinitelyPresented (outerStabilizer U) := by
  set LU := (Finset.univ : Finset ι).toList.map U
  obtain ⟨θ, hθ⟩ : ∃ θ, ∀ φ, autWeight LU θ ≤ autWeight LU φ := by
    obtain ⟨_, ⟨θ, rfl⟩, hθ⟩ := WellFounded.has_min wellFounded_lt
      (Set.range fun φ : MulAut (FreeGroup α) => autWeight LU φ) ⟨_, 1, rfl⟩
    exact ⟨θ, fun φ => not_lt.1 (hθ _ ⟨φ, rfl⟩)⟩
  have h := isFinitelyPresented_outerStabilizer_of_minimal (fun i => θ (U i)) fun q => by
    rw [show (Finset.univ : Finset ι).toList.map (fun i => θ (U i)) = LU.map θ by
      simp [LU, List.map_map, Function.comp_def], weight_map, weight_map, one_mul]
    obtain ⟨φ, rfl⟩ := QuotientGroup.mk'_surjective _ q
    rw [← _root_.map_mul, weight_toOuter, weight_toOuter]
    exact hθ _
  have hmap : (outerStabilizer fun i => θ (U i)) =
      (outerStabilizer U).map (MulAut.conj (toOuter θ)).toMonoidHom := by
    ext q
    simp only [Subgroup.mem_map_equiv]
    constructor
    · rintro ⟨ψ, hψ, rfl⟩
      refine ⟨θ⁻¹ * ψ * θ, fun i => ?_, ?_⟩
      · have := θ.symm.toMonoidHom.map_isConj (hψ i)
        simpa using this
      · simp [MulAut.conj_symm_apply]
    · rintro ⟨ψ, hψ, he⟩
      refine ⟨θ * ψ * θ⁻¹, fun i => ?_, ?_⟩
      · have := θ.toMonoidHom.map_isConj (hψ i)
        simpa using this
      · rw [MulAut.conj_symm_apply] at he
        rw [_root_.map_mul, _root_.map_mul, _root_.map_inv, he]
        group
  rw [hmap] at h
  exact Group.IsFinitelyPresented.equiv
    ((outerStabilizer U).equivMapOfInjective _ (MulAut.conj (toOuter θ)).injective).symm (h := h)

omit [DecidableEq α] [Fintype α] [Fintype ι] in
/-- **McCool's theorem.** The automorphisms of a free group of finite rank that keep finitely
many conjugacy classes form a finitely presented group. -/
theorem isFinitelyPresented_classStabilizer [Finite α] [Finite ι] (U : ι → FreeGroup α) :
    Group.IsFinitelyPresented (classStabilizer U) := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite ι
  have := isFinitelyPresented_outerStabilizer U
  let f : classStabilizer U →* outerStabilizer U :=
    (toOuter.comp (classStabilizer U).subtype).codRestrict _ fun φ => ⟨φ, φ.2, rfl⟩
  have hf : Function.Surjective f := by
    rintro ⟨q, φ, hφ, rfl⟩
    exact ⟨⟨φ, hφ⟩, rfl⟩
  let g : FreeGroup α →* f.ker :=
    ((MulAut.conj.codRestrict (classStabilizer U) (conj_mem_classStabilizer U))).codRestrict _
      fun c => MonoidHom.mem_ker.2 (Subtype.ext ((QuotientGroup.eq_one_iff _).2 ⟨c, rfl⟩))
  have hg : Function.Surjective g := by
    rintro ⟨⟨φ, hφ⟩, hk⟩
    obtain ⟨c, hc⟩ := (QuotientGroup.eq_one_iff φ).1 (congrArg Subtype.val hk)
    exact ⟨c, Subtype.ext (Subtype.ext hc)⟩
  have hker : Group.IsFinitelyPresented f.ker := by
    rcases subsingleton_or_nontrivial α with hα | hα
    · have hcomm : ∀ a b : FreeGroup α, a * b = b * a := by
        intro a b
        rcases isEmpty_or_nonempty α with hα' | ⟨⟨x⟩⟩
        · simp [Subsingleton.elim a b]
        · have : Unique α := uniqueOfSubsingleton x
          exact FreeGroup.mulEquivIntOfUnique.injective
            (by rw [_root_.map_mul, _root_.map_mul, mul_comm])
      have : Subsingleton f.ker := ⟨fun a b => by
        obtain ⟨c, rfl⟩ := hg a
        obtain ⟨d, rfl⟩ := hg b
        refine Subtype.ext (Subtype.ext (MulEquiv.ext fun x => ?_))
        show c * x * c⁻¹ = d * x * d⁻¹
        rw [hcomm c x, hcomm d x, mul_inv_cancel_right, mul_inv_cancel_right]⟩
      infer_instance
    · refine Group.IsFinitelyPresented.equiv (MulEquiv.ofBijective g ⟨?_, hg⟩)
      refine (MonoidHom.ker_eq_bot_iff g).1 (le_bot_iff.1 fun c hc => ?_)
      rw [← center_eq_bot, Subgroup.mem_center_iff]
      intro x
      have h := DFunLike.congr_fun
        (congrArg (fun k : f.ker => ((k : classStabilizer U) : MulAut (FreeGroup α)))
          (MonoidHom.mem_ker.1 hc)) x
      have h' : c * x * c⁻¹ = x := h
      calc x * c = c * x * c⁻¹ * c := by rw [h']
        _ = c * x := by group
  exact Group.IsFinitelyPresented.of_ker_of_surjective f hf

omit [DecidableEq α] [Fintype α] [Fintype ι] in
/-- The automorphisms that keep finitely many classes form a finitely generated group. -/
theorem fg_classStabilizer [Finite α] [Finite ι] (U : ι → FreeGroup α) :
    Group.FG (classStabilizer U) :=
  let ⟨_, _, hsurj, _⟩ := (isFinitelyPresented_classStabilizer U).out
  Group.fg_of_surjective hsurj

end FreeGroup
