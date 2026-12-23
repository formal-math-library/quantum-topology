import Canon.Lemmas.FurtherTheory.SplitEdgeLocal.ToricValue
import Canon.Lemmas.LevinWen.GroundSpace
import Canon.Lemmas.FurtherNotions.LevinWen.Constraints
import Canon.Lemmas.StringNet.VecGWord
import Canon.Lemmas.TensorCat.ClassFusion

/-!
# The toric code

For graded vector spaces of the group of order two the configurations of the Levin–Wen model with
stable spins have one qubit on every link, and these add up to zero around every vertex. In frames
of basis vectors the Hamiltonian has between them the matrix elements of the toric code.

## Main definitions

* `FurtherNotions.LevinWen.qubits`: the qubits of a labelling.

## Main results

* `FurtherNotions.LevinWen.bijective_qubits`: the configurations with stable spins.
* `FurtherNotions.LevinWen.latticeHamiltonian_toric`: the matrix elements of the Hamiltonian.
-/

namespace FurtherNotions.LevinWen

open CategoryTheory MonoidalCategory TensorCat TensorCat.VecG StringNet FurtherTheory.StringNet
  Supplements.LevinWen
open scoped Classical

variable {D V E F : Type} [Fintype D] {Γ : CombinatorialMapB D V E F} {o : Orientation Γ.dual}
  {first : {a : V → D // ∀ v, Γ.vert (a v) = v}}

/-- The qubits of a labelling of the links: the degrees of the labels. -/
noncomputable def qubits (l : E → SimpleClass (TrivialVecG ℂ (Multiplicative (ZMod 2)))) :
    E → ZMod 2 :=
  fun e => (classDeg ℂ twoCocycle (l e)).toAdd

/-- Labels are equal if their qubits are. -/
theorem qubits_injective : Function.Injective
    (qubits : (E → SimpleClass (TrivialVecG ℂ (Multiplicative (ZMod 2)))) → _) := fun l l' h =>
  funext fun e => by
    rw [← simpleClassEquiv_classDeg (ω := twoCocycle) (l e),
      ← simpleClassEquiv_classDeg (ω := twoCocycle) (l' e),
      Multiplicative.toAdd.injective (congrFun h e)]

/-- A qubit is zero if the link has the unit object as label. -/
theorem qubits_eq_zero_iff {l : E → SimpleClass (TrivialVecG ℂ (Multiplicative (ZMod 2)))} {e : E} :
    qubits l e = 0 ↔ l e = SimpleClass.unit ℂ _ := by
  rw [unit_eq_simpleClassEquiv_one, ← Equiv.symm_apply_eq]
  exact toAdd_eq_zero

/-- Labels fuse at a vertex, in one way, if the qubits around it add up to zero. -/
theorem finrank_unit_hom_toric [Fintype E]
    (l : E → SimpleClass (TrivialVecG ℂ (Multiplicative (ZMod 2)))) (v : V) :
    Module.finrank ℂ (𝟙_ (TrivialVecG ℂ (Multiplicative (ZMod 2))) ⟶
      boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (l e).out) v) =
        if Γ.star v ⬝ᵥ qubits l = 0 then 1 else 0 := by
  have hinv : ∀ a : Multiplicative (ZMod 2), a⁻¹ = a := by decide
  have hmem : ∀ d, d ∈ (walk Γ.dual (Γ.flip (first.1 v))).toFinset ↔ Γ.vert (Γ.flip d) = v :=
    fun d => List.mem_toFinset.trans (mem_walk_base_iff (M := Γ.dual)
      (base := fun v => Γ.flip (first.1 v)) dual_face_first v d)
  rw [finrank_unit_hom_boundaryWord, Γ.star_dotProduct]
  simp only [hinv, ite_self]
  refine if_congr ?_ rfl rfl
  rw [← List.prod_toFinset _ (nodup_walk Γ.dual _), ← toAdd_eq_zero, toAdd_prod]
  refine Eq.congr_left (Finset.sum_equiv Γ.flip (fun d => ?_) fun d _ => ?_)
  · rw [hmem, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  · exact congrArg (fun e => (classDeg ℂ twoCocycle (l e)).toAdd) (Γ.edge_flip_eq d).symm

/-- With the same qubits configurations with stable spins are equal. -/
theorem eq_of_qubits_eq [Fintype E]
    {q q' : NetIndex (TrivialVecG ℂ (Multiplicative (ZMod 2))) Γ o first}
    (h : qubits q.1 = qubits q'.1) : q = q' := by
  obtain ⟨l, i⟩ := q
  obtain ⟨l', i'⟩ := q'
  obtain rfl : l = l' := qubits_injective h
  refine congrArg (Sigma.mk l) (funext fun v => ?_)
  have : Subsingleton (Fin (Module.finrank ℂ (𝟙_ (TrivialVecG ℂ (Multiplicative (ZMod 2))) ⟶
    boundaryWord Γ.dual o (fun v => Γ.flip (first.1 v)) (fun e => (l e).out) v))) :=
      Fin.subsingleton_iff_le_one.2 ((finrank_unit_hom_toric l v).trans_le
        (ite_le_one le_rfl zero_le_one))
  exact Subsingleton.elim _ _

/-- **The configurations with stable spins** are the qubits that add up to zero around every
vertex. -/
theorem bijective_qubits [Fintype E] : ∃ q : {c : ∀ s : E ⊕ V, SplitEdgeSite
      (TrivialVecG ℂ (Multiplicative (ZMod 2))) Γ o first false s //
        ∀ v, IsStable c v} ≃ {x : E → ZMod 2 // ∀ v, Γ.star v ⬝ᵥ x = 0},
    ∀ c, (q c).1 = qubits fun e => (c.1 (Sum.inl e)).down := by
  have hpos : ∀ (q : NetIndex (TrivialVecG ℂ (Multiplicative (ZMod 2))) Γ o first) (v : V),
      Γ.star v ⬝ᵥ qubits q.1 = 0 := fun q v => by
    by_contra h
    exact (Fin.cast ((finrank_unit_hom_toric q.1 v).trans (if_neg h)) (q.2 v)).elim0
  have hex : ∀ c : {c : ∀ s : E ⊕ V, SplitEdgeSite
      (TrivialVecG ℂ (Multiplicative (ZMod 2))) Γ o first false s //
        ∀ v, IsStable c v}, ∃ q, wholeConfig q = c.1 :=
    fun c => exists_wholeConfig_eq c.1 c.2
  refine ⟨Equiv.ofBijective (fun c => ⟨qubits fun e => (c.1 (Sum.inl e)).down, fun v => ?_⟩)
    ⟨fun c c' h => ?_, fun x => ?_⟩, fun c => rfl⟩
  · obtain ⟨q, hq⟩ := hex c
    rw [← hq]
    exact hpos q v
  · obtain ⟨q, hq⟩ := hex c
    obtain ⟨q', hq'⟩ := hex c'
    have h' := congrArg Subtype.val h
    simp only [← hq, ← hq'] at h'
    exact Subtype.ext (hq.symm.trans ((congrArg _ (eq_of_qubits_eq h')).trans hq'))
  · let l : E → SimpleClass (TrivialVecG ℂ (Multiplicative (ZMod 2))) := fun e =>
      simpleClassEquiv ℂ twoCocycle (Multiplicative.ofAdd (x.1 e))
    have hl : qubits l = x.1 := funext fun e =>
      congrArg Multiplicative.toAdd (classDeg_simpleClassEquiv _)
    exact ⟨⟨wholeConfig ⟨l, fun v => ⟨0, one_pos.trans_eq ((finrank_unit_hom_toric l v).trans
      (if_pos (by rw [hl, x.2 v]))).symm⟩⟩, fun _ _ => rfl⟩, Subtype.ext hl⟩

/-- A plaquette that runs along no link twice has as boundary the links on it. -/
theorem dual_star_eq_ite (p : F) (hp : ∀ h, Γ.face h = p → Γ.face (Γ.flip h) ≠ p) (e : E) :
    Γ.dual.star p e = if PlaquetteHasLink Γ p e then 1 else 0 := by
  obtain ⟨d, rfl⟩ := Γ.edge_surjective e
  rw [CombinatorialMapB.dual_star_edge]
  have h : PlaquetteHasLink Γ p (Γ.edge d) ↔ Γ.face d = p ∨ Γ.face (Γ.flip d) = p := by
    constructor
    · rintro ⟨h, h1, h2⟩
      rcases (Γ.edge_eq_iff d h).1 h2.symm with rfl | rfl
      · exact Or.inl h1
      · exact Or.inr h1
    · rintro (h | h)
      · exact ⟨d, h, rfl⟩
      · exact ⟨_, h, Γ.edge_flip_eq d⟩
  by_cases h1 : Γ.face d = p
  · simp [h, h1, hp d h1]
  · simp [h, h1]

variable [Fintype V] [Fintype E]

/-- **The plaquette operators of a group.** Between configurations with stable spins they have the
matrix element `1 / |G|` for every loop that carries one to the other. -/
theorem _root_.Supplements.LevinWen.plaquetteEntry_vecG {G : Type} [Group G] [Finite G]
    [IsUnitarySphericalFusion (TrivialVecG ℂ G)]
    (B : {B : ∀ W : TrivialVecG ℂ G, Fin (Module.finrank ℂ (𝟙_ _ ⟶ W)) → (𝟙_ _ ⟶ W) //
      ∀ W, IsOrthonormalFamily (B W)})
    (hB : ∀ W i, IsLine W → entrySum (B.1 W i) = 1) (p : F)
    (q q' : NetIndex (TrivialVecG ℂ G) Γ o first) :
    plaquetteEntry B p (wholeConfig q) (wholeConfig q') =
      (Nat.card G : ℂ)⁻¹ * Nat.card {g : G // Merges o p g q.1 q'.1} := by
  rw [plaquetteEntry_wholeConfig]
  by_cases hfar : ∀ e, ¬ PlaquetteHasLink Γ p e → q'.1 e = q.1 e
  · have hv : ∀ v, ¬ PlaquetteHasVertex Γ p v →
        configOfIndex q' (Sum.inr v) = configOfIndex q (Sum.inr v) := fun v hv => by
      have hx : (configOfIndex q' (Sum.inr v)).1 = (configOfIndex q (Sum.inr v)).1 :=
        funext fun h => hfar _ fun hp => hv (h.2 ▸ plaquetteHasVertex_of_plaquetteHasLink h.1 hp)
      have h1 : ∀ q : NetIndex (TrivialVecG ℂ G) Γ o first,
          ((configOfIndex q (Sum.inr v)).2 : ℕ) = 0 := fun q => by
        have hle : Module.finrank ℂ (𝟙_ (TrivialVecG ℂ G) ⟶ boundaryWord Γ.dual o
            (fun v => Γ.flip (first.1 v)) (fun e => (q.1 e).out) v) ≤ 1 := by
          rw [finrank_unit_hom_boundaryWord]
          exact ite_le_one le_rfl zero_le_one
        exact Nat.lt_one_iff.1 ((q.2 v).2.trans_le hle)
      exact Sigma.ext hx ((Fin.heq_ext_iff (congrArg (fun x => Module.finrank ℂ
        (𝟙_ (TrivialVecG ℂ G) ⟶ vertexWord _ Γ o first v x)) hx)).2 ((h1 q').trans (h1 q).symm))
    refine (dif_pos ⟨hfar, hv⟩).trans ((loopAmplitude_vecG p _ _ _ _ _).trans ?_)
    rw [Finset.prod_eq_one fun v _ => ?_, mul_one]
    rw [hB _ _ (isLine_boundaryWord _ v.1), hB _ _ (isLine_boundaryWord _ v.1), star_one, one_mul]
  · have : IsEmpty {g : G // Merges o p g q.1 q'.1} := ⟨fun g => hfar fun e he => by
      by_contra hne
      have h1 := finrank_hom_eq_zero_of_far (o := o) (l := q.1) (l' := q'.1)
        (simpleClassEquiv ℂ _ g.1).out he hne
      rw [finrank_loopColour_hom, classDeg_simpleClassEquiv, if_pos (g.2 _)] at h1
      exact one_ne_zero h1⟩
    exact (dif_neg fun h => hfar h.1).trans (mul_eq_zero_of_right _ (Nat.cast_eq_zero.2
      Nat.card_of_isEmpty)).symm

variable [IsUnitarySphericalFusion (TrivialVecG ℂ (Multiplicative (ZMod 2)))]
  (B : {B : ∀ W : TrivialVecG ℂ (Multiplicative (ZMod 2)),
      Fin (Module.finrank ℂ (𝟙_ _ ⟶ W)) → (𝟙_ _ ⟶ W) // ∀ W, IsOrthonormalFamily (B W)})

/-- The plaquette operators of the group of order two. -/
theorem _root_.Supplements.LevinWen.plaquetteEntry_toric
    (hB : ∀ W i, IsLine W → entrySum (B.1 W i) = 1) (p : F)
    (hp : ∀ h, Γ.face h = p → Γ.face (Γ.flip h) ≠ p)
    (q q' : NetIndex (TrivialVecG ℂ (Multiplicative (ZMod 2))) Γ o first) :
    plaquetteEntry B p (wholeConfig q) (wholeConfig q') =
      ((if qubits q'.1 = qubits q.1 then 1 else 0) +
        if qubits q'.1 + Γ.dual.star p = qubits q.1 then 1 else 0) / 2 := by
  have hne : Γ.dual.star p ≠ 0 := fun h => by
    obtain ⟨d, hd⟩ := Γ.face_surjective p
    have h1 := congrFun h (Γ.edge d)
    rw [dual_star_eq_ite p hp, if_pos ⟨d, hd, rfl⟩] at h1
    exact one_ne_zero h1
  have h2 : ∀ (x y : ZMod 2) (q : Prop), x + (if q then 1 else 0) = y ↔
      Multiplicative.ofAdd x = Multiplicative.ofAdd y *
        (if q then Multiplicative.ofAdd 1 else 1) := fun x y q => by
    by_cases hq : q
    · simp only [hq, if_true]
      revert x y
      decide
    · simp only [hq, if_false]
      revert x y
      decide
  have hflip : (∀ e, classDeg ℂ twoCocycle (q'.1 e) = classDeg ℂ twoCocycle (q.1 e) *
        (if PlaquetteHasLink Γ p e then Multiplicative.ofAdd 1 else 1)) ↔
      qubits q'.1 + Γ.dual.star p = qubits q.1 := by
    rw [funext_iff]
    refine forall_congr' fun e => ?_
    rw [Pi.add_apply, dual_star_eq_ite p hp]
    exact (h2 _ _ _).symm
  rw [plaquetteEntry_vecG B hB, card_merges_toric p hp, hflip, ← funext_iff,
    ← qubits_injective.eq_iff, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  by_cases h : qubits q'.1 = qubits q.1
  · rw [if_pos h, if_pos (Or.inl h), if_neg fun h' => hne (add_eq_left.1 (h'.trans h.symm))]
    norm_num
  · rw [if_neg h, zero_add]
    simp only [h, false_or]
    split_ifs <;> norm_num

/-- **The toric code.** On a graph whose plaquettes run along no link twice, the Levin–Wen model of
the group of order two is between configurations with stable spins the toric code, raised by the
number of vertices and plaquettes. -/
theorem latticeHamiltonian_toric [Fintype F] (hB : ∀ W i, IsLine W → entrySum (B.1 W i) = 1)
    (hp : ∀ h, Γ.face (Γ.flip h) ≠ Γ.face h)
    (q q' : NetIndex (TrivialVecG ℂ (Multiplicative (ZMod 2))) Γ o first) :
    (latticeHamiltonian Γ o first B false (EuclideanSpace.single (wholeConfig q) 1))
        (wholeConfig q') =
      (LevinWen.ZModTwo.hamiltonian Γ (EuclideanSpace.single (qubits q.1) 1)) (qubits q'.1) +
        if wholeConfig q' = wholeConfig q then (Fintype.card V + Fintype.card F : ℂ) else 0 := by
  have hq : wholeConfig q' = wholeConfig q ↔ qubits q'.1 = qubits q.1 :=
    ⟨fun h => congrArg (fun c => qubits fun e => (c (Sum.inl e)).down) h,
      fun h => congrArg wholeConfig (eq_of_qubits_eq h)⟩
  have hstar : ∀ v, Γ.star v ⬝ᵥ qubits q'.1 = 0 := fun v => by
    by_contra h
    exact (Fin.cast ((finrank_unit_hom_toric q'.1 v).trans (if_neg h)) (q'.2 v)).elim0
  have hl : (latticeHamiltonian Γ o first B false (EuclideanSpace.single (wholeConfig q) 1))
      (wholeConfig q') = ∑ p, ((if qubits q'.1 = qubits q.1 then 1 else 0) -
        ((if qubits q'.1 = qubits q.1 then 1 else 0) +
          if qubits q'.1 + Γ.dual.star p = qubits q.1 then 1 else 0) / 2 : ℂ) := by
    refine (latticeHamiltonian_single_apply B _ _).trans ((congrArg₂ _ (Finset.sum_eq_zero
      fun v _ => ?_) (Finset.sum_congr rfl fun p _ => ?_)).trans (zero_add _))
    · exact sub_eq_zero.2 (if_congr (and_iff_left fun _ => rfl).symm rfl rfl)
    · exact congrArg₂ _ (if_congr hq rfl rfl)
        (plaquetteEntry_toric B hB p (fun h hp' => hp' ▸ hp h) q q')
  have hr : (LevinWen.ZModTwo.hamiltonian Γ (EuclideanSpace.single (qubits q.1) 1)) (qubits q'.1) =
      -(∑ _v : V, if qubits q'.1 = qubits q.1 then 1 else 0) -
        ∑ p, ((if qubits q'.1 = qubits q.1 then 1 else 0) +
          if qubits q'.1 + Γ.dual.star p = qubits q.1 then 1 else 0) / 2 := by
    simp only [LevinWen.ZModTwo.hamiltonian, sub_apply, neg_apply, sum_apply, PiLp.sub_apply,
      PiLp.neg_apply, WithLp.ofLp_sum, Finset.sum_apply, LevinWen.vertexProj_apply,
      LevinWen.plaquetteOp_apply, PiLp.ofLp_single, Pi.single_apply, hstar, if_true, implies_true,
      one_mul]
  rw [hl, hr, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const, Finset.card_univ,
    Finset.card_univ]
  by_cases h : qubits q'.1 = qubits q.1
  · simp only [if_pos h, if_pos (hq.2 h), nsmul_eq_mul, mul_one]
    ring
  · simp only [if_neg h, if_neg (mt hq.1 h), nsmul_eq_mul, mul_zero]
    ring

end FurtherNotions.LevinWen
