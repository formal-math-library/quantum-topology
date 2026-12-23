import Canon.Lemmas.LatticeConjectures.Basic
import Canon.Lemmas.LatticeConjectures.Modular.PartialTrace

/-!
# The quantum trace

The quantum trace of an endomorphism in the category of a fusion theory is the sum over the labels
of the quantum dimension times the trace of the block at the label. It is linear, cyclic and
multiplicative on products, and it does not change when a simple factor is closed by a loop.

## Main definitions

* `LatticeConjectures.Modular.qtrace`: the quantum trace.

## Main results

* `LatticeConjectures.Modular.qtrace_comp_comm`, `LatticeConjectures.Modular.qtrace_tensorHom`.
* `LatticeConjectures.Modular.qtrace_closeLabel`: closing a simple factor.
-/

open CategoryTheory MonoidalCategory FusionTheory
open scoped Kronecker

universe u

namespace LatticeConjectures.Modular

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- The quantum trace `∑_u d_u tr (f u)` of an endomorphism, written on the blocks of the
category of the fusion theory. No duals are used, unlike in
`CategoryTheory.RibbonCategory.qtrace`. -/
noncomputable def qtrace {X : T.Obj} (f : X ⟶ X) : ℂ :=
  ∑ a : M, (T.qdim a : ℂ) * (f a).trace

/-- The quantum trace of zero is zero. -/
@[simp] theorem qtrace_zero (X : T.Obj) : qtrace (0 : X ⟶ X) = 0 := by
  simp [qtrace]

/-- The quantum trace is homogeneous. -/
theorem qtrace_smul {X : T.Obj} (k : ℂ) (f : X ⟶ X) : qtrace (k • f) = k * qtrace f := by
  simp only [qtrace, Obj.smul_apply, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- The quantum trace of a finite sum. -/
theorem qtrace_sum {ι : Type*} (S : Finset ι) {X : T.Obj} (f : ι → (X ⟶ X)) :
    qtrace (∑ i ∈ S, f i) = ∑ i ∈ S, qtrace (f i) := by
  simp only [qtrace, Obj.sum_apply, Matrix.trace_sum, Finset.mul_sum]
  exact Finset.sum_comm

/-- The quantum trace is cyclic. -/
theorem qtrace_comp_comm {X Y : T.Obj} (f : X ⟶ Y) (g : Y ⟶ X) :
    qtrace (f ≫ g) = qtrace (g ≫ f) := by
  simp only [qtrace, Obj.comp_apply]
  exact Finset.sum_congr rfl fun a _ => congrArg _ (Matrix.trace_mul_comm _ _)

/-- The quantum trace of the identity is the quantum dimension of the object. -/
theorem qtrace_id (X : T.Obj) : qtrace (𝟙 X) = objDim X := by
  simp only [qtrace, objDim, Obj.id_apply, Matrix.trace_one]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

/-- The quantum trace of the adjoint is the conjugate of the quantum trace. -/
theorem qtrace_adjointHom {X : T.Obj} (f : X ⟶ X) : qtrace (adjointHom f) = star (qtrace f) := by
  simp only [qtrace, adjointHom, Matrix.trace_conjTranspose, star_sum, star_mul']
  simp [Complex.conj_ofReal]

/-- The quantum trace on a simple object is its dimension times the only entry. -/
theorem qtrace_simpleObj {a : M} (f : simpleObj T a ⟶ simpleObj T a) :
    qtrace f = (T.qdim a : ℂ) * f a (gen T a) (gen T a) := by
  rw [qtrace, Fintype.sum_eq_single a]
  · rw [Matrix.trace, Fintype.sum_eq_single (gen T a) fun x hx =>
        absurd (by obtain ⟨⟨⟩, _⟩ := x; rfl) hx]
    rfl
  · intro c hc
    have : IsEmpty ((simpleObj T a).carrier c) := ⟨fun x => hc x.2⟩
    simp [Matrix.trace]

/-- The quantum trace of a scalar on a simple object. -/
theorem qtrace_smul_id_simpleObj (k : ℂ) (a : M) :
    qtrace (k • 𝟙 (simpleObj T a)) = k * T.qdim a := by
  rw [qtrace_smul, qtrace_simpleObj, Obj.id_apply, Matrix.one_apply_eq, mul_one]

/-- An endomorphism of the unit is its quantum trace times the identity. -/
theorem eq_qtrace_smul_id (f : 𝟙_ T.Obj ⟶ 𝟙_ T.Obj) : f = qtrace f • 𝟙 (𝟙_ T.Obj) := by
  rw [show qtrace f = f T.one (gen T T.one) (gen T T.one) by
    erw [qtrace_simpleObj, qdim_vacuum, Complex.ofReal_one, one_mul]]
  exact eq_scalar_smul_id f

/-- The quantum trace of the identity of the unit is one. -/
theorem qtrace_unit : qtrace (𝟙 (𝟙_ T.Obj)) = 1 :=
  (qtrace_simpleObj (a := T.one) _).trans (by
    rw [qdim_vacuum, Complex.ofReal_one, one_mul]
    exact Matrix.one_apply_eq _)

/-- The quantum trace is multiplicative on products. -/
theorem qtrace_tensorHom {X Y : T.Obj} (f : X ⟶ X) (g : Y ⟶ Y) :
    qtrace (f ⊗ₘ g) = qtrace f * qtrace g := by
  have h : ∀ u, ((f ⊗ₘ g : X ⊗ Y ⟶ X ⊗ Y) u).trace = ∑ t : M × M,
      (f t.1).trace * (g t.2).trace * (Fintype.card (T.V t.1 t.2 u) : ℂ) := by
    intro u
    change (tensorMap f g u).trace = _
    refine (Matrix.trace_blockDiagonal' _).trans ?_
    simp [Matrix.trace_kronecker, Matrix.trace_one]
  simp only [qtrace, h, Finset.mul_sum]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  conv_rhs => simp only [Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  calc _ = (f a).trace * (g b).trace *
        ((∑ u, (Fintype.card (T.V a b u) : ℝ) * T.qdim u : ℝ) : ℂ) := by
        push_cast
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ => by ring
    _ = _ := by rw [T.sum_card_V_mul_qdim]; push_cast; ring

/-- The quantum dimension of a product. -/
theorem objDim_tensor (X Y : T.Obj) : objDim (X ⊗ Y) = objDim X * objDim Y := by
  rw [← qtrace_id, ← qtrace_id, ← qtrace_id, ← qtrace_tensorHom, id_tensorHom_id]

/-- A diagonal block of a morphism is its entry. -/
theorem component_comp_comp_coordinate {X Y : T.Obj} {a : M} (f : X ⟶ Y) (x : X.carrier a)
    (y : Y.carrier a) : component x ≫ f ≫ coordinate y = f a x y • 𝟙 (simpleObj T a) := by
  refine simpleObj_hom_ext fun j => ?_
  obtain rfl : j = gen T a := rfl
  rw [component_comp_apply, Obj.smul_apply, Obj.id_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one]
  refine Matrix.mul_apply.trans ((Finset.sum_eq_single y (fun k _ hk => ?_) (by simp)).trans ?_)
  · refine mul_eq_zero_of_right _ ?_
    change star (ofRow a (basisRow y) a (gen T a) k) = 0
    rw [ofRow_apply, basisRow, if_neg hk, star_zero]
  · change f a x y * star (ofRow a (basisRow y) a (gen T a) y) = _
    rw [ofRow_apply, basisRow, if_pos rfl, star_one, mul_one]

/-- The quantum trace is the sum of the traces of the blocks at the summands. -/
theorem qtrace_eq_sum_component {X : T.Obj} (f : X ⟶ X) :
    qtrace f = ∑ a : M, ∑ x : X.carrier a, qtrace (component x ≫ f ≫ coordinate x) := by
  simp only [component_comp_comp_coordinate, qtrace_smul_id_simpleObj]
  simp only [qtrace, Matrix.trace, Matrix.diag_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- A closed leg on two different splittings of a channel vanishes, on one it is the channel. -/
theorem closeLabel_splitting {x a c : M} (i j : T.V x a c) :
    closeLabel a (adjointHom (splitting i) ≫ splitting j) =
      (if i = j then ((T.qdim c / T.qdim x : ℝ) : ℂ) else 0) • 𝟙 (simpleObj T x) := by
  split_ifs with hij
  · subst hij
    exact closeLabel_channel i
  set D : T.V x a c → (simpleObj T c ⊗ simpleObj T (T.dual a) ⟶ simpleObj T x) := fun i =>
    (splitting i ▷ simpleObj T (T.dual a)) ≫ (α_ _ _ _).hom ≫
      (simpleObj T x ◁ adjointHom (labelCoevaluation a)) ≫ (ρ_ (simpleObj T x)).hom with hD
  have hK : closeLabel a (adjointHom (splitting i) ≫ splitting j) = adjointHom (D i) ≫ D j := by
    simp only [hD, closeLabel, comp_whiskerRight, adjointHom_comp, adjointHom_whiskerRight,
      adjointHom_whiskerLeft, adjointHom_adjointHom, adjointHom_rightUnitor, Category.assoc]
    rw [show adjointHom (α_ (simpleObj T x) (simpleObj T a) (simpleObj T (T.dual a))).hom =
      (α_ _ _ _).inv from isUnitaryIso_associator _ _ _]
  have hd : ∀ i, D i = ∑ k : T.V c (T.dual a) x,
      ((√(T.qdim a) : ℂ) * T.bendRight (T.cup a) x c i k) • adjointHom (splitting k) := by
    intro i
    conv_lhs => rw [← Category.id_comp (D i), ← sum_adjointHom_splitting_comp c (T.dual a)]
    simp only [Preadditive.sum_comp, Category.assoc]
    rw [Finset.sum_eq_single x (fun c' _ hc' => Finset.sum_eq_zero fun k _ => by
      rw [hom_simpleObj_eq_zero hc' (splitting k ≫ D i), Limits.comp_zero]) (by simp)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hD]
    rw [splitting_comp_bend, Linear.comp_smul, Category.comp_id]
  rw [hK, hd, hd, adjointHom_sum]
  simp only [adjointHom_smul, adjointHom_adjointHom, Preadditive.sum_comp, Preadditive.comp_sum,
    Linear.smul_comp, Linear.comp_smul, FusionTheory.splitting_comp_adjointHom, smul_smul,
    ← Finset.sum_smul]
  congr 1
  have h := congrFun (congrFun (T.bendRight_mul_conjTranspose (T.cup a) x c) j) i
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.one_apply_ne (Ne.symm hij), smul_eq_mul, mul_zero] at h
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, star_mul']
  calc _ = star (√(T.qdim a) : ℂ) * (√(T.qdim a) : ℂ) *
        ∑ k, T.bendRight (T.cup a) x c j k * star (T.bendRight (T.cup a) x c i k) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = 0 := by rw [h, mul_zero]

/-- A product of two simple objects is the sum of its channels, so an endomorphism of it is a
combination of pairs of splittings. -/
theorem endomorphism_eq_sum_splitting {x a : M}
    (h : simpleObj T x ⊗ simpleObj T a ⟶ simpleObj T x ⊗ simpleObj T a) :
    h = ∑ c, ∑ i : T.V x a c, ∑ j : T.V x a c,
      (splitting i ≫ h ≫ adjointHom (splitting j)) c (gen T c) (gen T c) •
        (adjointHom (splitting i) ≫ splitting j) := by
  have hres : h = (∑ c, ∑ i : T.V x a c, adjointHom (splitting i) ≫ splitting i) ≫ h ≫
      ∑ c, ∑ i : T.V x a c, adjointHom (splitting i) ≫ splitting i := by
    rw [sum_adjointHom_splitting_comp, Category.comp_id, Category.id_comp]
  conv_lhs => rw [hres]
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
  refine Finset.sum_congr rfl fun c _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single c]
  · refine Finset.sum_congr rfl fun i _ => ?_
    calc _ = adjointHom (splitting i) ≫ (splitting i ≫ h ≫ adjointHom (splitting j)) ≫
          splitting j := by simp only [Category.assoc]
      _ = _ := by
          rw [eq_scalar_smul_id (splitting i ≫ h ≫ adjointHom (splitting j)), Linear.smul_comp,
            Category.id_comp, Linear.comp_smul]
          simp
  · intro d _ hd
    refine Finset.sum_eq_zero fun k _ => ?_
    have h0 : splitting k ≫ h ≫ adjointHom (splitting j) = 0 :=
      hom_simpleObj_eq_zero hd _
    calc _ = adjointHom (splitting k) ≫ (splitting k ≫ h ≫ adjointHom (splitting j)) ≫
          splitting j := by simp only [Category.assoc]
      _ = 0 := by simp [h0]
  · simp

/-- Closing a leg commutes with sums. -/
theorem closeLabel_sum {ι : Type*} (S : Finset ι) {X Y : T.Obj} (a : M)
    (f : ι → (X ⊗ simpleObj T a ⟶ Y ⊗ simpleObj T a)) :
    closeLabel a (∑ i ∈ S, f i) = ∑ i ∈ S, closeLabel a (f i) := by
  simpa using closeLabel_sum_smul S a (fun _ => (1 : ℂ)) f

/-- Closing a leg is homogeneous. -/
theorem closeLabel_smul {X Y : T.Obj} (a : M) (k : ℂ)
    (f : X ⊗ simpleObj T a ⟶ Y ⊗ simpleObj T a) :
    closeLabel a (k • f) = k • closeLabel a f := by
  simpa using closeLabel_sum_smul (Finset.univ : Finset Unit) a (fun _ => k) (fun _ => f)

/-- Closing a leg does not change the quantum trace. -/
theorem qtrace_closeLabel {X : T.Obj} (a : M)
    (f : X ⊗ simpleObj T a ⟶ X ⊗ simpleObj T a) : qtrace (closeLabel a f) = qtrace f := by
  have simple : ∀ (b : M) (h : simpleObj T b ⊗ simpleObj T a ⟶ simpleObj T b ⊗ simpleObj T a),
      qtrace (closeLabel a h) = qtrace h := by
    intro b h
    rw [endomorphism_eq_sum_splitting h]
    simp only [closeLabel_sum, closeLabel_smul, qtrace_sum]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => ?_
    rw [qtrace_smul, qtrace_smul]
    congr 1
    rw [closeLabel_splitting, qtrace_smul_id_simpleObj, qtrace_comp_comm (adjointHom (splitting i)),
      FusionTheory.splitting_comp_adjointHom, qtrace_smul_id_simpleObj]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, if_pos rfl, one_mul, ← Complex.ofReal_mul,
        div_mul_cancel₀ _ (T.qdim_pos b).ne']
    · rw [if_neg hij, if_neg (Ne.symm hij), zero_mul, zero_mul]
  calc qtrace (closeLabel a f)
      = ∑ b : M, ∑ x : X.carrier b, qtrace (closeLabel a
          ((component x ▷ simpleObj T a) ≫ f ≫ (coordinate x ▷ simpleObj T a))) := by
        rw [qtrace_eq_sum_component]
        simp only [closeLabel_comp, comp_closeLabel]
    _ = ∑ b : M, ∑ x : X.carrier b,
          qtrace (((coordinate x ≫ component x) ▷ simpleObj T a) ≫ f) := by
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ => ?_
        rw [simple, qtrace_comp_comm (component x ▷ simpleObj T a), Category.assoc,
          qtrace_comp_comm f, ← comp_whiskerRight]
    _ = qtrace f := by
        simp only [← qtrace_sum, ← Preadditive.sum_comp, ← sum_whiskerRight,
          sum_coordinate_comp_component, id_whiskerRight, Category.id_comp]

end LatticeConjectures.Modular
