/-
The weight grading and the local finiteness of the moduli algebra.
-/
import Canon.Lemmas.ChainFactorization.CharacterVariety.InvariantMultiplication
import Canon.Lemmas.ShortProofs.CharacterVariety.Finite.Entries

/-!
# The moduli algebra as an algebra object of `Rep_q(G)`

The moduli algebra is spanned by the images of the vectors of objects of finite rank under
equivariant maps: the entries of the matrices of the loops are images of `V* ⊗ V`, and a product
of two images is one of the tensor product.  Only the degrees in the root lattice occur, and the
Cartan part of the quantum group separates those at every `q`.  So the degrees of the objects
give a grading of the algebra by weights, for which every element lies in a subobject of finite
dimension.

* `FurtherTheory.CharacterVariety.weightSpan act x`: the piece of degree `x` of a module algebra.
* `FurtherTheory.CharacterVariety.exists_weight_moduliAlgebra`: the grading of the moduli algebra.
-/

open CategoryTheory TensorProduct QuantumGroup Coalgebra ChainFactorization

noncomputable section

namespace FurtherTheory.CharacterVariety

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

section ModuleAlgebra

variable {A : Type*} [Ring A] [Algebra ℂ A]
  (act : Bialgebra.ModuleAlgebra ℂ (RestrictedUq G.latticeDatum ℂ q) A)

/-- The images of the vectors of degree `x` of the objects of finite rank under equivariant maps
to a module algebra, for `x` in the root lattice. -/
def weightVectors (x : Λ) : Set A :=
  {a | x ∈ LinearMap.range (Finsupp.linearCombination ℤ G.root) ∧
    ∃ (Z : FreeLusztigRep G ℂ q) (f : Z.obj.V →ₗ[ℂ] A),
      (∀ h z, f (Z.obj.ρ h z) = act.act h (f z)) ∧ ∃ z ∈ Z.obj.weight x, f z = a}

/-- The piece of degree `x` of a module algebra. -/
def weightSpan (x : Λ) : Submodule ℂ A :=
  Submodule.span ℂ (weightVectors act x)

variable {act}

theorem one_mem_weightSpan : (1 : A) ∈ weightSpan act 0 := by
  refine Submodule.subset_span ⟨zero_mem _, ⟨LusztigRep.trivial G ℂ q,
    inferInstanceAs (Module.Finite ℂ ℂ), inferInstanceAs (Module.Free ℂ ℂ)⟩,
    Algebra.linearMap ℂ A, fun h c => ?_, (1 : ℂ),
    (singleDegree_self ℂ ℂ (0 : Λ)).ge Submodule.mem_top, map_one (algebraMap ℂ A)⟩
  refine (congrArg (algebraMap ℂ A) (trivial_rho_apply h (show ℂ from c))).trans ?_
  change _ = act.act h (algebraMap ℂ A (show ℂ from c))
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, act.act_one,
    smul_smul, mul_comm]

theorem mul_mem_weightVectors {x y : Λ} {a b : A} (ha : a ∈ weightVectors act x)
    (hb : b ∈ weightVectors act y) : a * b ∈ weightVectors act (x + y) := by
  obtain ⟨hx, Z, f, hf, z, hz, rfl⟩ := ha
  obtain ⟨hy, Z', f', hf', z', hz', rfl⟩ := hb
  refine ⟨add_mem hx hy, ModuliGenerators.tensorObj Z Z',
    LinearMap.mul' ℂ A ∘ₗ TensorProduct.map f f', fun h t => ?_, z ⊗ₜ[ℂ] z',
    Submodule.tmul_mem_tensorGrading hz hz', rfl⟩
  have key : ∀ t : Z.obj.V ⊗[ℂ] Z'.obj.V,
      LinearMap.mul' ℂ A (TensorProduct.map f f' ((∑ i ∈ (ℛ ℂ h).index, TensorProduct.map
        (Z.obj.ρ ((ℛ ℂ h).left i)) (Z'.obj.ρ ((ℛ ℂ h).right i))) t)) =
        act.act h (LinearMap.mul' ℂ A (TensorProduct.map f f' t)) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul x y =>
      simp only [LinearMap.sum_apply, map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply, hf,
        hf']
      rw [act.act_mul, ← (ℛ ℂ h).eq]
      simp [TensorProduct.sum_tmul]
  exact (congrArg (LinearMap.mul' ℂ A ∘ₗ TensorProduct.map f f')
    (LinearMap.congr_fun (tensorObj_rho_apply Z.obj Z'.obj h) t)).trans (key t)

theorem weightSpan_mul_le (x y : Λ) :
    weightSpan act x * weightSpan act y ≤ weightSpan act (x + y) := by
  rw [weightSpan, weightSpan, Submodule.span_mul_span, weightSpan]
  refine Submodule.span_mono ?_
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact mul_mem_weightVectors ha hb

theorem mul_mem_iSup_weightSpan {a b : A} (ha : a ∈ ⨆ x, weightSpan act x)
    (hb : b ∈ ⨆ x, weightSpan act x) : a * b ∈ ⨆ x, weightSpan act x := by
  suffices h : (⨆ x, weightSpan act x) * (⨆ x, weightSpan act x) ≤ ⨆ x, weightSpan act x from
    h (Submodule.mul_mem_mul ha hb)
  rw [Submodule.iSup_mul]
  refine iSup_le fun x => ?_
  rw [Submodule.mul_iSup]
  exact iSup_le fun y => (weightSpan_mul_le x y).trans (le_iSup (weightSpan act) (x + y))

/-- An element of the quantum group that moves the degree `x` of every object to `y` moves the
pieces of a module algebra in the same way. -/
theorem act_mem_weightSpan {u : RestrictedUq G.latticeDatum ℂ q} {x y : Λ}
    (hxy : x ∈ LinearMap.range (Finsupp.linearCombination ℤ G.root) →
      y ∈ LinearMap.range (Finsupp.linearCombination ℤ G.root))
    (hu : ∀ Z : LusztigRep G ℂ q, ∀ z ∈ Z.weight x, Z.ρ u z ∈ Z.weight y) {a : A}
    (ha : a ∈ weightSpan act x) : act.act u a ∈ weightSpan act y := by
  suffices h : weightSpan act x ≤ (weightSpan act y).comap (act.act u) from h ha
  refine Submodule.span_le.2 ?_
  rintro _ ⟨hx, Z, f, hf, z, hz, rfl⟩
  exact Submodule.subset_span ⟨hxy hx, Z, f, hf, Z.obj.ρ u z, hu Z.obj z hz, hf u z⟩

/-- An element of the quantum group that acts on the degree `x` of every object as a scalar does
so on the piece of a module algebra. -/
theorem act_eq_smul_of_mem {u : RestrictedUq G.latticeDatum ℂ q} {x : Λ} {c : ℂ}
    (hu : ∀ Z : LusztigRep G ℂ q, ∀ z ∈ Z.weight x, Z.ρ u z = c • z) {a : A}
    (ha : a ∈ weightSpan act x) : act.act u a = c • a := by
  suffices h : weightSpan act x ≤ LinearMap.eqLocus (act.act u) (c • LinearMap.id) from h ha
  refine Submodule.span_le.2 ?_
  rintro _ ⟨-, Z, f, hf, z, hz, rfl⟩
  change act.act u (f z) = c • f z
  rw [← hf, hu Z.obj z hz, map_smul]

variable (act) in
/-- **The pieces are independent**, because the Cartan part separates the root lattice. -/
theorem iSupIndep_weightSpan : iSupIndep (weightSpan act) := by
  classical
  intro x
  rw [Submodule.disjoint_def]
  intro a ha hb
  by_cases hx : x ∈ LinearMap.range (Finsupp.linearCombination ℤ G.root)
  · obtain ⟨ν, rfl⟩ := hx
    obtain ⟨S, hS⟩ : ∃ S : Finset (I →₀ ℤ), ∀ u : RestrictedUq G.latticeDatum ℂ q,
        (∀ ν' ∈ S, ν' ≠ ν → ∀ Z : LusztigRep G ℂ q,
          ∀ z ∈ Z.weight (Finsupp.linearCombination ℤ G.root ν'), Z.ρ u z = 0) →
        act.act u a = 0 := by
      clear ha
      simp only [weightSpan, ← Submodule.span_iUnion₂] at hb
      induction hb using Submodule.span_induction with
      | zero => exact ⟨∅, fun u _ => map_zero _⟩
      | smul c b _ h =>
        obtain ⟨S, hS⟩ := h
        exact ⟨S, fun u hu => by rw [map_smul, hS u hu, smul_zero]⟩
      | add b c _ _ h h' =>
        obtain ⟨S, hS⟩ := h
        obtain ⟨S', hS'⟩ := h'
        refine ⟨S ∪ S', fun u hu => ?_⟩
        rw [map_add, hS u fun ν' hν' => hu ν' (Finset.mem_union_left _ hν'),
          hS' u fun ν' hν' => hu ν' (Finset.mem_union_right _ hν'), add_zero]
      | mem b h =>
        obtain ⟨y, hy, ⟨ν', rfl⟩, Z, f, hf, z, hz, rfl⟩ := Set.mem_iUnion₂.1 h
        refine ⟨{ν'}, fun u hu => ?_⟩
        rw [← hf, hu ν' (Finset.mem_singleton_self _) (fun e => hy (e ▸ rfl)) Z.obj z hz,
          map_zero]
    obtain ⟨u, hu⟩ := exists_weightProjector G q S ν
    have h1 := act_eq_smul_of_mem (u := u) (c := 1)
      (fun Z z hz => ((hu Z).1 z hz).trans (one_smul ℂ z).symm) ha
    rw [← one_smul ℂ a, ← h1]
    exact hS u fun ν' hν' hne Z => (hu Z).2 ν' hν' hne
  · have h0 : weightVectors act x = ∅ := Set.eq_empty_of_forall_notMem fun b hb => hx hb.1
    rw [weightSpan, h0, Submodule.span_empty] at ha
    exact (Submodule.mem_bot ℂ).1 ha

/-- **Every element lies in a subobject of finite dimension.** -/
theorem exists_finite_subobject (htop : ⨆ x, weightSpan act x = ⊤) (a : A) :
    ∃ N : Submodule ℂ A, a ∈ N ∧ Module.Finite ℂ N ∧ (∀ u, ∀ b ∈ N, act.act u b ∈ N) ∧
      N ≤ ⨆ x, N ⊓ weightSpan act x := by
  have ha : a ∈ Submodule.span ℂ (⋃ x, weightVectors act x) := by
    rw [Submodule.span_iUnion]
    exact htop.ge Submodule.mem_top
  induction ha using Submodule.span_induction with
  | zero =>
    exact ⟨⊥, zero_mem _, inferInstance, fun u b hb => by simp_all, bot_le⟩
  | smul c b _ h =>
    obtain ⟨N, hb, h⟩ := h
    exact ⟨N, N.smul_mem c hb, h⟩
  | add b c _ _ h h' =>
    obtain ⟨N, hb, hfin, hact, hN⟩ := h
    obtain ⟨N', hb', hfin', hact', hN'⟩ := h'
    refine ⟨N ⊔ N', Submodule.add_mem_sup hb hb', inferInstance, fun u d hd => ?_,
      sup_le (hN.trans (iSup_mono fun x => inf_le_inf_right _ le_sup_left))
        (hN'.trans (iSup_mono fun x => inf_le_inf_right _ le_sup_right))⟩
    obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.1 hd
    rw [map_add]
    exact Submodule.add_mem_sup (hact u s hs) (hact' u t ht)
  | mem b h =>
    obtain ⟨x, hx, Z, f, hf, z, hz, rfl⟩ := Set.mem_iUnion.1 h
    have hp : ∀ y, ∀ w ∈ Z.obj.weight y, f (rootProj Z.obj w) ∈ weightSpan act y := fun y w hw => by
      by_cases hy : y - 0 ∈ LinearMap.range (Finsupp.linearCombination ℤ G.root)
      · rw [cosetProj_of_mem _ hw hy]
        exact Submodule.subset_span ⟨by simpa using hy, Z, f, hf, w, hw, rfl⟩
      · rw [cosetProj_of_not_mem _ hw hy, map_zero]
        exact zero_mem _
    refine ⟨LinearMap.range (f ∘ₗ rootProj Z.obj), ⟨z, ?_⟩, inferInstance, ?_, ?_⟩
    · rw [LinearMap.comp_apply, cosetProj_of_mem _ hz (by simpa using hx)]
    · rintro u _ ⟨w, rfl⟩
      refine ⟨Z.obj.ρ u w, ?_⟩
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hf]
      exact congrArg f (LinearMap.congr_fun (cosetProj_comm Z.obj 0 u).eq w)
    · refine (LinearMap.range_eq_map _).le.trans ?_
      rw [← Z.obj.iSup_weight, Submodule.map_iSup]
      refine iSup_mono fun y => ?_
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨⟨w, rfl⟩, hp y w hw⟩

/-- Almost all elements of a sequence that is locally finite on the objects kill an element. -/
theorem finite_setOf_act_ne_zero (htop : ⨆ x, weightSpan act x = ⊤)
    {u : ℕ → RestrictedUq G.latticeDatum ℂ q}
    (hu : ∀ (Z : LusztigRep G ℂ q) (z : Z.V), {r | Z.ρ (u r) z ≠ 0}.Finite) (a : A) :
    {r | act.act (u r) a ≠ 0}.Finite := by
  have ha : a ∈ Submodule.span ℂ (⋃ x, weightVectors act x) := by
    rw [Submodule.span_iUnion]
    exact htop.ge Submodule.mem_top
  induction ha using Submodule.span_induction with
  | zero => simp
  | smul c b _ h =>
    exact h.subset fun r hr h0 => hr (by rw [map_smul, h0, smul_zero])
  | add b c _ _ h h' =>
    refine (h.union h').subset fun r hr => ?_
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hcon
    exact hr (by rw [map_add, hcon.1, hcon.2, add_zero])
  | mem b h =>
    obtain ⟨x, -, Z, f, hf, z, -, rfl⟩ := Set.mem_iUnion.1 h
    exact (hu Z.obj z).subset fun r hr h0 => hr (by rw [← hf, h0, map_zero])

end ModuleAlgebra

variable (D : RibbonDatum G ℂ q) (g : ℕ)

/-- The coefficients of the matrices of the loops are homogeneous. -/
theorem coef_loopMatrix_mem_weightSpan (l : SurfaceLoop g) (V : FreeLusztigRep G ℂ q) {x y : Λ}
    {v : V.obj.V} {φ : Module.Dual ℂ V.obj.V} (hv : v ∈ V.obj.weight x)
    (hφ : φ ∈ V.obj.dual.weight y) :
    coef (loopMatrix D g l V) v φ ∈ weightSpan (moduliAlgebra.action D g) (y + x) := by
  by_cases h : y + x ∈ LinearMap.range (Finsupp.linearCombination ℤ G.root)
  · exact Submodule.subset_span ⟨h, ⟨LusztigRep.tensorObj V.obj.dual V.obj,
      inferInstanceAs (Module.Finite ℂ (Module.Dual ℂ V.obj.V ⊗[ℂ] V.obj.V)),
      inferInstanceAs (Module.Free ℂ (Module.Dual ℂ V.obj.V ⊗[ℂ] V.obj.V))⟩,
      TensorProduct.lift (coefLin (loopMatrix D g l V)).flip, coefPairing_act V l, φ ⊗ₜ[ℂ] v,
      Submodule.tmul_mem_tensorGrading hφ hv, rfl⟩
  · rw [coef_loopMatrix_eq_zero V l hφ hv h]
    exact zero_mem _

/-- **The pieces span the moduli algebra.** -/
theorem iSup_weightSpan_moduliAlgebra : ⨆ x, weightSpan (moduliAlgebra.action D g) x = ⊤ := by
  let _ : DecidableEq (SurfaceLoop g × FreeLusztigRep G ℂ q) := fun a b =>
    Classical.propDecidable (a = b)
  set M := ⨆ x, weightSpan (moduliAlgebra.action D g) x
  have hone : (1 : moduliAlgebra D g) ∈ M := Submodule.mem_iSup_of_mem 0 one_mem_weightSpan
  have hcoef : ∀ l V v φ, coef (loopMatrix D g l V) v φ ∈ M := fun l V v φ => by
    let C : V.obj.V →ₗ[ℂ] Module.Dual ℂ V.obj.V →ₗ[ℂ] moduliAlgebra D g :=
      coefLin (loopMatrix D g l V)
    have h1 : ⨆ x, V.obj.weight x ≤ M.comap (C.flip φ) := iSup_le fun x v hv => by
      have h2 : ⨆ y, V.obj.dualWeight y ≤ M.comap (C v) := iSup_le fun y φ hφ =>
        Submodule.mem_iSup_of_mem _ (coef_loopMatrix_mem_weightSpan D g l V hv hφ)
      exact h2 (V.obj.iSup_dualWeight ▸ Submodule.mem_top)
    exact h1 (V.obj.iSup_weight ▸ Submodule.mem_top)
  have hgen : ∀ l V ξ, moduliAlgebra.mk D g (TensorAlgebra.ι ℂ (DFinsupp.single (l, V) ξ)) =
      entriesOf (loopMatrix D g l V) ξ := fun l V ξ => by
    rw [loopMatrix, entriesOf_map, ModuliGenerators.matrix, universalMatrix,
      entriesOf_ofEntries, LinearMap.comp_apply, DFinsupp.lsingle_apply]
  refine Submodule.eq_top_iff'.2 fun a => ?_
  obtain ⟨t, rfl⟩ : ∃ t, moduliAlgebra.mk D g t = a := RingQuot.mkAlgHom_surjective _ _ a
  induction t using TensorAlgebra.induction with
  | algebraMap c =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact M.smul_mem c hone
  | mul a b ha hb =>
    rw [map_mul]
    exact mul_mem_iSup_weightSpan ha hb
  | add a b ha hb =>
    rw [map_add]
    exact M.add_mem ha hb
  | ι z =>
    induction z using DFinsupp.induction with
    | h0 => rw [map_zero, map_zero]; exact M.zero_mem
    | ha j ξ z _ _ hz =>
      rw [map_add, map_add, hgen]
      exact M.add_mem (entrySpan_le_of_coef (hcoef j.1 j.2) ⟨ξ, rfl⟩) hz

/-- **The moduli algebra is an algebra object of `Rep_q(G)`**, at every unit `q`: it has a
grading by weights with the properties of the objects of `Rep_q(G)`, for which the product and
the coefficients of the matrices of the loops are homogeneous, and every element lies in a
subobject of finite dimension. -/
theorem exists_weight_moduliAlgebra :
    ∃ weight : Λ → Submodule ℂ (moduliAlgebra D g),
      iSupIndep weight ∧ ⨆ x, weight x = ⊤ ∧ 1 ∈ weight 0 ∧
      (∀ x y, ∀ a ∈ weight x, ∀ b ∈ weight y, a * b ∈ weight (x + y)) ∧
      (∀ (μ : Λ →+ ℤ) x, ∀ a ∈ weight x,
        (moduliAlgebra.action D g).act (RestrictedUq.K G.latticeDatum ℂ q μ) a =
          ((q ^ μ x : ℂˣ) : ℂ) • a) ∧
      (∀ (i : I) (c : ℤ) (t : ℕ) x, ∀ a ∈ weight x,
        (moduliAlgebra.action D g).act (RestrictedUq.kBinomial G.latticeDatum ℂ q i c t) a =
          qBinomialInt (q ^ G.cartan.d i) (G.coroot i x + c) t • a) ∧
      (∀ (i : I) (r : ℕ) x, ∀ a ∈ weight x,
        (moduliAlgebra.action D g).act (RestrictedUq.E G.latticeDatum ℂ q i r) a ∈
          weight (x + r • G.root i)) ∧
      (∀ (i : I) (r : ℕ) x, ∀ a ∈ weight x,
        (moduliAlgebra.action D g).act (RestrictedUq.F G.latticeDatum ℂ q i r) a ∈
          weight (x - r • G.root i)) ∧
      (∀ (i : I) a, {r : ℕ | (moduliAlgebra.action D g).act
        (RestrictedUq.E G.latticeDatum ℂ q i r) a ≠ 0}.Finite) ∧
      (∀ (i : I) a, {r : ℕ | (moduliAlgebra.action D g).act
        (RestrictedUq.F G.latticeDatum ℂ q i r) a ≠ 0}.Finite) ∧
      (∀ (l : SurfaceLoop g) (V : FreeLusztigRep G ℂ q) (x y : Λ), ∀ v ∈ V.obj.weight x,
        ∀ φ : Module.Dual ℂ V.obj.V, (∀ z, z ≠ y → ∀ w ∈ V.obj.weight z, φ w = 0) →
          entriesOf (loopMatrix D g l V) (φ ∘ₗ LinearMap.applyₗ v) ∈ weight (x - y)) ∧
      ∀ a, ∃ N : Submodule ℂ (moduliAlgebra D g), a ∈ N ∧ Module.Finite ℂ N ∧
        (∀ u, ∀ b ∈ N, (moduliAlgebra.action D g).act u b ∈ N) ∧ N ≤ ⨆ x, N ⊓ weight x := by
  have htop := iSup_weightSpan_moduliAlgebra D g
  have hroot : ∀ (i : I) (r : ℕ),
      r • G.root i ∈ LinearMap.range (Finsupp.linearCombination ℤ G.root) := fun i r =>
    Submodule.smul_of_tower_mem _ r ⟨Finsupp.single i 1, by simp⟩
  refine ⟨weightSpan (moduliAlgebra.action D g), iSupIndep_weightSpan _, htop,
    one_mem_weightSpan, fun x y a ha b hb => weightSpan_mul_le x y (Submodule.mul_mem_mul ha hb),
    fun μ x a => act_eq_smul_of_mem fun Z => Z.K_apply μ x,
    fun i c t x a => act_eq_smul_of_mem fun Z => Z.kBinomial_apply i c t x,
    fun i r x a => act_mem_weightSpan (fun h => add_mem h (hroot i r)) fun Z => Z.E_mem i r x,
    fun i r x a => act_mem_weightSpan (fun h => sub_mem h (hroot i r)) fun Z => Z.F_mem i r x,
    fun i => finite_setOf_act_ne_zero htop fun Z => Z.finite_E i,
    fun i => finite_setOf_act_ne_zero htop fun Z => Z.finite_F i,
    fun l V x y v hv φ hφ => ?_, exists_finite_subobject htop⟩
  rw [sub_eq_neg_add]
  exact coef_loopMatrix_mem_weightSpan D g l V hv fun z hz => hφ z (by rwa [neg_neg] at hz)

end FurtherTheory.CharacterVariety

end
