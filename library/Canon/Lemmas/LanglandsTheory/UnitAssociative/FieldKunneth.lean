import Canon.Lemmas.DerivedGeometry.DG.SemifreeTensorQuasiIso
import Canon.Lemmas.LanglandsTheory.UnitAssociative.FieldFree
import Canon.Lemmas.LanglandsTheory.UnitAssociative.HomologyTensor

/-!
# The Künneth formula over a field algebra

Let `R` be a commutative dg algebra whose homology is a field in degree zero and vanishes
elsewhere.  A map of tuples of semifree `R`-modules that induces a quasi-isomorphism out of their
tensor product is a tensor product on homology.

## Main results

* `LanglandsTheory.isHomologyTensor_of_tensor`.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Koszul CommDGAlgCat InfinityCat

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {ι ι' : FinPtd.{u}}
  {M : Fin ι.card → SemifreeModule R.obj} {Q : Fin ι'.card → DGModule R.obj} (α : ι ⟶ ι')
  (f : ∀ j, MultilinearMap (𝟙 R.obj) (fun a => (M a).toDGModule) (fibre α j) (Q j))
  (j : Fin ι'.card)

/-- The map of tuples over the identity of the algebra. -/
abbrev tupleHom : (⟨R, ι, fun a => (M a).toDGModule⟩ : ModuleTuple.{u} k) ⟶ ⟨R, ι', Q⟩ :=
  ⟨𝟙 R, α, f⟩

variable {e : Fin ι.card → ℤ}

/-- Over the identity of the algebra the value on classes is linear in each input. -/
theorem classValue_update_smul {a : Fin ι.card} (ha : a ∈ fibre α j)
    (ξ : ∀ c, ((M c).toDGModule).homology (e c)) (r : R.zeroHomology)
    (u : ((M a).toDGModule).homology (e a)) :
    classValue (tupleHom α f) j (Function.update ξ a (r • u)) =
      r • classValue (tupleHom α f) j (Function.update ξ a u) := by
  obtain ⟨z, hz⟩ : ∃ z : ∀ c, ((M c).toDGModule).cycles (e c),
      (fun c => QuotientAddGroup.mk (z c)) = Function.update ξ a u :=
    ⟨fun c => (Function.update ξ a u c).out, funext fun c => QuotientAddGroup.out_eq' _⟩
  obtain ⟨s, rfl⟩ : ∃ s, toZeroHomology R s = r := Ideal.Quotient.mk_surjective r
  have hu : (QuotientAddGroup.mk (z a) : ((M a).toDGModule).homology (e a)) = u :=
    (congrFun hz a).trans (Function.update_self a u ξ)
  let w : ∀ c, ((M c).toDGModule).cycles (e c) :=
    Function.update z a ⟨s.1 • (z a).1, scalar_smul_mem_cycles s (z a).2⟩
  have hw : (fun c => (QuotientAddGroup.mk (w c) : ((M c).toDGModule).homology (e c))) =
      Function.update ξ a (toZeroHomology R s • u) := funext fun c => by
    rcases eq_or_ne c a with rfl | hc
    · simp only [w, Function.update_self, ← hu]
      rfl
    · simp only [w, Function.update_of_ne hc]
      exact (congrFun hz c).trans (Function.update_of_ne hc _ _)
  rw [← hw, ← hz, classValue_mk, classValue_mk]
  refine congrArg QuotientAddGroup.mk (Subtype.ext ?_)
  let A : ModuleTuple.{u} k := ⟨R, ι, fun c => (M c).toDGModule⟩
  change (f j).toFun (cycleTuple (A := A) w) = s.1 • (f j).toFun (cycleTuple (A := A) z)
  have ht : cycleTuple (A := A) w =
      DGModule.slot (cycleTuple (A := A) z) a ((cycleTuple (A := A) z a).smul s.1 s.2.1) :=
    funext fun c => by
      rcases eq_or_ne c a with rfl | hc
      · rw [DGModule.slot, Function.update_self]
        exact DGModule.Homog.ext (zero_add _).symm
          (congrArg Subtype.val (Function.update_self c _ z))
      · rw [DGModule.slot, Function.update_of_ne hc]
        exact DGModule.Homog.ext rfl (congrArg Subtype.val (Function.update_of_ne hc _ z))
  rw [ht, (f j).map_smul' ha (cycleTuple (A := A) z) s.1 s.2.1, zero_mul, Int.negOnePow_zero, Units.val_one,
    one_smul]
  rfl

/-- The value as a linear map of one input. -/
theorem exists_linearMap_classValue {a : Fin ι.card} (ha : a ∈ fibre α j)
    (ξ : ∀ c, ((M c).toDGModule).homology (e c)) :
    ∃ L : ((M a).toDGModule).homology (e a) →ₗ[R.zeroHomology]
        (Q j).homology (∑ c ∈ fibre α j, e c),
      ∀ u, L u = classValue (tupleHom α f) j (Function.update ξ a u) :=
  ⟨{ toFun := fun u => classValue (tupleHom α f) j (Function.update ξ a u)
     map_add' := classValue_update_add (tupleHom α f) j ha ξ
     map_smul' := classValue_update_smul α f j ha ξ }, fun _ => rfl⟩

variable (hF : IsField R.zeroHomology)
  (hR : ∀ m : ℤ, m ≠ 0 → ∀ a ∈ R.obj.deg m, R.obj.d a = 0 →
    ∃ c ∈ R.obj.deg (m + 1), R.obj.d c = a)

include hF hR

/-- **Künneth formula over a field algebra**: a quasi-isomorphism out of the tensor product makes
a tensor product on homology. -/
theorem isHomologyTensor_of_tensor (hne : (fibre α j).Nonempty)
    (L : (semifreeTensor (𝟙 R.obj) M (fibre α j)).toDGModule ⟶ Q j)
    (hq : DGModule.quasiIsomorphisms R.obj L)
    (hL : ∀ x, L.toLinearMap ((semifreeTensorMap (𝟙 R.obj) M (fibre α j)).toFun x) =
      (f j).toFun x) :
    IsHomologyTensor (tupleHom α f) j := by
  classical
  let S := fibre α j
  choose κ dc g hg using fun c => exists_free_quasiIso hF hR (M c).toDGModule
  let F : Fin ι.card → SemifreeModule R.obj := fun c => SemifreeModule.free R.obj (dc c)
  let T := semifreeTensor (𝟙 R.obj) F S
  have hT : ∀ i, T.differential i = 0 := fun i => by
    refine (T.d_gen i).symm.trans ?_
    rw [← semifreeTensorMap_genTuple (𝟙 R.obj) F S i, MultilinearMap.d_apply']
    refine Finset.sum_eq_zero fun a ha => ?_
    refine (congrArg _ ?_).trans (smul_zero _)
    have hd : (F a).toDGModule.d (genTuple i a).val = 0 := (congrArg (fun h => (F a).toDGModule.d h)
      (congrArg DGModule.Homog.val (genTuple_of_mem i ha))).trans ((F a).d_gen (i ⟨a, ha⟩))
    rw [show (genTuple i a).boundary = ⟨(genTuple i a).degree - 1, 0, zero_mem _⟩ from
      DGModule.Homog.ext rfl hd]
    exact ((semifreeTensorMap (𝟙 R.obj) F S).inSlot ha (genTuple i) _).map_zero
  obtain ⟨f', hf'⟩ := exists_multilinearMap_homTuple g (semifreeTensorMap (𝟙 R.obj) M S)
  obtain ⟨L₁, hL₁⟩ := exists_semifreeTensor_lift f'
  have hq₁ : DGModule.quasiIsomorphisms R.obj (L₁ ≫ L) :=
    (DGModule.quasiIsomorphisms R.obj).comp_mem _ _
      (quasiIsomorphisms_semifreeTensor g (fun a _ => hg a) L₁
        fun x => (hL₁ x).trans (hf' x)) hq
  -- the classes of the images of the generators
  let deg₀ : Gens F S → Fin ι.card → ℤ := fun i c => (genTuple i c).degree
  have hx₀ : ∀ (i : Gens F S) c,
      (g c).toLinearMap (genTuple i c).val ∈ ((M c).toDGModule).cycles (deg₀ i c) := fun i c => by
    refine DGModule.map_mem_cycles (g c) ⟨(genTuple i c).mem, ?_⟩
    by_cases hc : c ∈ S
    · exact (congrArg (fun h => (F c).toDGModule.d h) (congrArg DGModule.Homog.val
        (genTuple_of_mem i hc))).trans ((F c).d_gen (i ⟨c, hc⟩))
    · exact (congrArg (fun h => (F c).toDGModule.d h) (congrArg DGModule.Homog.val
        (genTuple_of_notMem i hc))).trans (map_zero _)
  let ξ₀ : ∀ (i : Gens F S) c, ((M c).toDGModule).homology (deg₀ i c) := fun i c =>
    QuotientAddGroup.mk ⟨_, hx₀ i c⟩
  choose b hb using fun n => exists_basis_homology (T := T) hT hR (L₁ ≫ L) n hq₁
  have key : ∀ {n} (i : {i : T.basis // T.degree i = n}),
      (⟨n, b n i⟩ : Σ n, (Q j).homology n) = ⟨_, classValue (tupleHom α f) j (ξ₀ i.1)⟩ :=
    fun {n} i => by
    rw [hb]
    refine Eq.trans ?_ (congrArg (Sigma.mk _) (classValue_mk (tupleHom α f) j _)).symm
    refine apply_mk_congr (N := Q j) (fun n z => (⟨n, z⟩ : Σ n, (Q j).homology n)) (i.2.symm.trans (sum_degree_genTuple (M := F) i.1).symm) ?_ _ _
    refine Eq.trans ?_ (hL (homTuple g (genTuple i.1)))
    refine congrArg L.toLinearMap (Eq.trans ?_ ((hL₁ _).trans (hf' (genTuple i.1))))
    exact congrArg L₁.toLinearMap (semifreeTensorMap_genTuple (𝟙 R.obj) F S i.1).symm
  refine ⟨fun P hP n => ?_, fun φ => ?_⟩
  · obtain ⟨a, ha⟩ := hne
    refine eq_top_iff.2 fun y _ => ?_
    rw [← (b n).linearCombination_repr y, Finsupp.linearCombination_apply, Finsupp.sum]
    refine sum_mem fun i _ => ?_
    refine (congrArg (fun p : Σ n, (Q j).homology n =>
      (b n).repr y i • p.2 ∈ P p.1) (key i)).mpr ?_
    refine (congrArg (fun w => w ∈ P _) ?_).mpr (hP (deg₀ i.1)
      (Function.update (ξ₀ i.1) a ((b n).repr y i • ξ₀ i.1 a)))
    exact (congrArg ((b n).repr y i • ·)
      (congrArg (classValue (tupleHom α f) j) (Function.update_eq_self a (ξ₀ i.1)).symm)).trans
      (classValue_update_smul α f j ha (ξ₀ i.1) _ _).symm
  · let Φ : ∀ n, (Q j).homology n →ₗ[R.zeroHomology] R.zeroHomology := fun n =>
      (b n).constr R.zeroHomology fun i => ∏ c ∈ S, φ c (deg₀ i.1 c) (ξ₀ i.1 c)
    refine ⟨fun n => (Φ n).toAddMonoidHom, fun e ξ => ?_⟩
    -- the bases of the homology of the inputs
    choose bc hbc using fun c =>
      exists_basis_homology (T := F c) (fun _ => rfl) hR (g c) (e c) (hg c)
    suffices H : ∀ U, U ⊆ S → ∀ ξ : ∀ c, ((M c).toDGModule).homology (e c),
        (∀ c ∈ S, c ∉ U → ∃ x, ξ c = bc c x) →
          Φ _ (classValue (tupleHom α f) j ξ) = ∏ c ∈ S, φ c (e c) (ξ c) from
      H S subset_rfl ξ fun c hc h => absurd hc h
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro _ ξ hξ
      choose x hx using fun c : S => hξ c.1 c.2 (Finset.notMem_empty _)
      let i : Gens F S := fun c => (x c).1
      have hd : ∀ c (hc : c ∈ S), deg₀ i c = e c ∧
          (g c).toLinearMap (genTuple i c).val = (g c).toLinearMap ((F c).gen (i ⟨c, hc⟩)).val :=
        fun c hc => ⟨(congrArg DGModule.Homog.degree (genTuple_of_mem i hc)).trans (x ⟨c, hc⟩).2,
          congrArg (fun h => (g c).toLinearMap h) (congrArg DGModule.Homog.val
            (genTuple_of_mem i hc))⟩
      let z : ∀ c, ((M c).toDGModule).cycles (e c) := fun c =>
        if hc : c ∈ S then ⟨(g c).toLinearMap (genTuple i c).val, (hd c hc).1 ▸ hx₀ i c⟩ else 0
      have hz : ∀ c ∈ S, (z c).1 = (g c).toLinearMap (genTuple i c).val := fun c hc =>
        congrArg Subtype.val (dif_pos hc)
      have hξz : ∀ c ∈ S, ξ c = QuotientAddGroup.mk (z c) := fun c hc => by
        refine (hx ⟨c, hc⟩).trans ((hbc c _).trans (congrArg QuotientAddGroup.mk (Subtype.ext ?_)))
        exact ((hz c hc).trans (hd c hc).2).symm
      rw [classValue_congr (tupleHom α f) j (ξ' := fun c => QuotientAddGroup.mk (z c)) hξz]
      refine Eq.trans (apply_classValue_congr (tupleHom α f) j (fun n w => Φ n w) z
        (fun c => ⟨_, hx₀ i c⟩) fun c hc => ⟨((hd c hc).1).symm, hz c hc⟩) ?_
      refine Eq.trans (congrArg (fun p : Σ n, (Q j).homology n => Φ p.1 p.2)
        (key ⟨i, rfl⟩)).symm ?_
      rw [Module.Basis.constr_basis]
      refine Finset.prod_congr rfl fun c hc => ?_
      rw [hξz c hc]
      exact (apply_mk_congr (fun n w => φ c n w) (hd c hc).1.symm (hz c hc) _ _).symm
    | insert a U ha ih =>
      intro hU ξ hξ
      rw [Finset.insert_subset_iff] at hU
      obtain ⟨Λ, hΛ⟩ := exists_linearMap_classValue α f j hU.1 ξ
      let Ψ : ((M a).toDGModule).homology (e a) →ₗ[R.zeroHomology] R.zeroHomology :=
        (∏ c ∈ S.erase a, φ c (e c) (ξ c)) • φ a (e a)
      have hΨ : ∀ u, Ψ u = ∏ c ∈ S, φ c (e c) (Function.update ξ a u c) := fun u => by
        rw [← Finset.mul_prod_erase _ _ hU.1, Function.update_self, mul_comm]
        refine congrArg (· * φ a (e a) u) (Finset.prod_congr rfl fun c hc => ?_)
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hc)]
      have h : (Φ _).comp Λ = Ψ := (bc a).ext fun x => by
        rw [LinearMap.comp_apply, hΛ, hΨ]
        refine ih hU.2 _ fun c hc hcU => ?_
        rcases eq_or_ne c a with rfl | hca
        · exact ⟨x, Function.update_self _ _ _⟩
        · rw [Function.update_of_ne hca]
          exact hξ c hc (by simp [hca, hcU])
      have := LinearMap.congr_fun h (ξ a)
      rwa [LinearMap.comp_apply, hΛ, hΨ, Function.update_eq_self] at this

end LanglandsTheory

end
