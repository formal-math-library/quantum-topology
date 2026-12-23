/-
The pairing of the instanton homologies of a three-manifold with both orientations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Bend
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CircleMaps

/-!
# Duality

A diffeomorphism of closed three-manifolds which reverses the orientation gives a perfect pairing of
their instanton homologies, and one of the dual spaces.  They are the values of the bent cylinders.

## Main definitions

* `FurtherProofs.InstantonKnot.Values.pairing`: the pairing of the homologies.
* `FurtherProofs.InstantonKnot.Values.copairing`: the pairing of the dual spaces.

## Main results

* `FurtherProofs.InstantonKnot.Values.nondegenerate_pairing`,
  `FurtherProofs.InstantonKnot.Values.nondegenerate_copairing`: they are perfect.
* `FurtherProofs.InstantonKnot.Values.pairing_mu`,
  `FurtherProofs.InstantonKnot.Values.copairing_mu`: the operators of surfaces.
* `FurtherProofs.InstantonKnot.Values.pairing_muPoint`,
  `FurtherProofs.InstantonKnot.Values.copairing_muPoint`: the operators of a point.
-/

open scoped Manifold ContDiff
open Set Module Function InstantonFloer.Admissible
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Algebra

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {P : V →ₗ[ℂ] W →ₗ[ℂ] ℂ}

/-- A pairing which has a degree separates vectors if it separates those of one degree. -/
theorem separatingLeft_of_parts {A : ZMod 2 → Submodule ℂ V} {C : ZMod 2 → Submodule ℂ W}
    (hA : ∀ p, A p ⊔ A (p + 1) = ⊤) (hC : ∀ p, C p ⊔ C (p + 1) = ⊤) {s : ZMod 2}
    (hs : ∀ p q, ∀ x ∈ A p, ∀ y ∈ C q, P x y ≠ 0 → p + q = s)
    (h : ∀ p, ∀ x ∈ A p, P x = 0 → x = 0) : P.SeparatingLeft := by
  have key {p : ZMod 2} {x x' : V} (hx : x ∈ A p) (hx' : x' ∈ A (p + 1))
      (h0 : ∀ y, P (x + x') y = 0) : x = 0 := by
    refine h p x hx (LinearMap.ext fun y => ?_)
    obtain ⟨y₀, h₀, y₁, h₁, rfl⟩ := Submodule.mem_sup.1 ((hC (s - p)).ge trivial : y ∈ _)
    have h2 : P x y₁ = 0 := not_not.1 fun h3 => by
      simpa [← add_assoc] using hs _ _ x hx y₁ h₁ h3
    have h3 : P x' y₀ = 0 := not_not.1 fun h3 => by
      have h4 := hs _ _ x' hx' y₀ h₀ h3
      rw [add_right_comm, add_sub_cancel] at h4
      simp at h4
    have h4 := h0 y₀
    rw [map_add, LinearMap.add_apply, h3, add_zero] at h4
    rw [map_add, h4, h2, add_zero]
    rfl
  intro x hx
  obtain ⟨x₀, h₀, x₁, h₁, rfl⟩ := Submodule.mem_sup.1 ((hA 0).ge trivial : x ∈ _)
  have h2 : x₀ = 0 := key h₀ h₁ hx
  have h3 : x₁ = 0 := key h₁ (x' := x₀) h₀ fun y => by rw [add_comm, hx]
  rw [h2, h3, add_zero]

theorem injective_of_separatingLeft (hP : P.SeparatingLeft) :
    Function.Injective (P : V →ₗ[ℂ] Dual ℂ W) :=
  (injective_iff_map_eq_zero P).2 fun x hx => hP x fun y => by rw [hx]; rfl

variable [FiniteDimensional ℂ W]

theorem finrank_le_of_separatingLeft (hP : P.SeparatingLeft) : finrank ℂ V ≤ finrank ℂ W :=
  (LinearMap.finrank_le_finrank_of_injective (injective_of_separatingLeft hP)).trans_eq
    Subspace.dual_finrank_eq

theorem nondegenerate_of_separatingLeft [FiniteDimensional ℂ V] (hP : P.SeparatingLeft)
    (h : finrank ℂ W ≤ finrank ℂ V) : P.Nondegenerate := by
  refine ⟨hP, fun y hy => (forall_dual_apply_eq_zero_iff ℂ y).1 fun ξ => ?_⟩
  obtain ⟨x, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (((finrank_le_of_separatingLeft hP).antisymm h).trans Subspace.dual_finrank_eq.symm)).1
      (injective_of_separatingLeft hP) ξ
  exact hy x

end Algebra

/-- A multilinear map of two variables as a bilinear map. -/
def toBilinear {M : Unit ⊕ Unit → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
    {M' : Type*} [AddCommGroup M'] [Module ℂ M'] (f : MultilinearMap ℂ M M') :
    M (.inl ()) →ₗ[ℂ] M (.inr ()) →ₗ[ℂ] M' :=
  (MultilinearMap.ofSubsingletonₗ ℂ ℂ (M (.inr ())) M' ()).symm.toLinearMap ∘ₗ
    (MultilinearMap.ofSubsingleton ℂ (M (.inl ())) _ ()).symm f.currySum

theorem toBilinear_apply {M : Unit ⊕ Unit → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
    {M' : Type*} [AddCommGroup M'] [Module ℂ M'] (f : MultilinearMap ℂ M M') (v : ∀ i, M i) :
    toBilinear f (v (.inl ())) (v (.inr ())) = f v :=
  congrArg f (funext (Sum.rec (fun _ => rfl) fun _ => rfl))

theorem toBilinear_update_inl {M : Unit ⊕ Unit → Type*} [∀ i, AddCommGroup (M i)]
    [∀ i, Module ℂ (M i)] {M' : Type*} [AddCommGroup M'] [Module ℂ M'] (f : MultilinearMap ℂ M M')
    (v : ∀ i, M i) (x : M (.inl ())) :
    toBilinear f x (v (.inr ())) = f (update v (.inl ()) x) :=
  (congrArg₂ (fun a b => toBilinear f a b) (update_self (.inl ()) x v).symm
    (update_of_ne Sum.inr_ne_inl x v).symm).trans (toBilinear_apply f _)

theorem toBilinear_update_inr {M : Unit ⊕ Unit → Type*} [∀ i, AddCommGroup (M i)]
    [∀ i, Module ℂ (M i)] {M' : Type*} [AddCommGroup M'] [Module ℂ M'] (f : MultilinearMap ℂ M M')
    (v : ∀ i, M i) (y : M (.inr ())) :
    toBilinear f (v (.inl ())) y = f (update v (.inr ()) y) :=
  (congrArg₂ (fun a b => toBilinear f a b) (update_of_ne Sum.inl_ne_inr y v).symm
    (update_self (.inr ()) y v).symm).trans (toBilinear_apply f _)

variable {K N : FloerSlice}

section

variable (f : MultilinearMap ℂ
  (fun i => (Sum.elim (fun _ : Unit => N) (fun _ : Unit => K) i).homology)
  (MultilinearMap ℂ (fun k => Dual ℂ (Sum.elim noSlice noSlice k).homology) ℂ))

/-- Values at two incoming ends as a pairing of their homologies. -/
def pairingOf : N.homology →ₗ[ℂ] K.homology →ₗ[ℂ] ℂ :=
  (toBilinear f).compr₂ (MultilinearMap.constLinearEquivOfIsEmpty ℂ ℂ _ ℂ).symm.toLinearMap

theorem pairingOf_apply (x) (ξ) : pairingOf f (x (.inl ())) (x (.inr ())) = f x ξ :=
  (congrArg (MultilinearMap.constLinearEquivOfIsEmpty ℂ ℂ _ ℂ).symm (toBilinear_apply f x)).trans
    (congrArg _ (Subsingleton.elim _ ξ))

theorem pairingOf_update_inl (v) (x : N.homology) (ξ) :
    pairingOf f x (v (.inr ())) = f (update v (.inl ()) x) ξ :=
  (congrArg (MultilinearMap.constLinearEquivOfIsEmpty ℂ ℂ _ ℂ).symm
    (toBilinear_update_inl f v x)).trans (congrArg _ (Subsingleton.elim _ ξ))

theorem pairingOf_update_inr (v) (y : K.homology) (ξ) :
    pairingOf f (v (.inl ())) y = f (update v (.inr ()) y) ξ :=
  (congrArg (MultilinearMap.constLinearEquivOfIsEmpty ℂ ℂ _ ℂ).symm
    (toBilinear_update_inr f v y)).trans (congrArg _ (Subsingleton.elim _ ξ))

end

section

variable (f : MultilinearMap ℂ (fun i => (Sum.elim noSlice noSlice i).homology)
  (MultilinearMap ℂ
    (fun k => Dual ℂ (Sum.elim (fun _ : Unit => N) (fun _ : Unit => K) k).homology) ℂ))

/-- Values at two outgoing ends as a pairing of the linear forms on their homologies. -/
def copairingOf : Dual ℂ N.homology →ₗ[ℂ] Dual ℂ K.homology →ₗ[ℂ] ℂ := toBilinear (f 0)

theorem copairingOf_apply (x) (ξ) : copairingOf f (ξ (.inl ())) (ξ (.inr ())) = f x ξ :=
  (toBilinear_apply _ ξ).trans (congrArg (fun x => f x ξ) (Subsingleton.elim _ x))

end

/-- The linear forms of one degree. -/
def FloerSlice.dualPart (N : FloerSlice) (p : ZMod 2) : Submodule ℂ (Dual ℂ N.homology) :=
  (N.part (p + 1)).dualAnnihilator

theorem FloerSlice.mem_dualPart {p : ZMod 2} {ξ : Dual ℂ N.homology} :
    ξ ∈ N.dualPart p ↔ ∀ v ∈ N.part (p + 1), ξ v = 0 :=
  Submodule.mem_dualAnnihilator ξ

theorem FloerSlice.dualPart_sup (N : FloerSlice) (p : ZMod 2) :
    N.dualPart p ⊔ N.dualPart (p + 1) = ⊤ :=
  (Subspace.isCompl_dualAnnihilator (N.isCompl_part (p + 1))).sup_eq_top

namespace SliceIso

variable (e : SliceIso K N) (he : e.HasSign false)

/-- Both ends of the cylinder with two incoming ends lie in one component. -/
theorem exists_mem_target_evaluation :
    ∃ z ∈ (e.evaluation he).toBordism.target (.inl (.inl ())),
      ∃ z' ∈ (e.evaluation he).toBordism.target (.inl (.inr ())), z' ∈ connectedComponent z := by
  obtain ⟨y⟩ := (inferInstance : Nonempty N.Space)
  exact ⟨(-1, y), (e.evaluation he).mem_target_incomingMap.2 (show (0 : ℝ) < -1 * -1 by norm_num),
    (1, y), (e.evaluation he).mem_target_incomingMap.2 (show (0 : ℝ) < 1 * 1 by norm_num),
    (PreconnectedSpace.connectedComponent_eq_univ (X := ℝ × N.Space) (-1, y)).ge trivial⟩

/-- Both ends of the cylinder with two outgoing ends lie in one component. -/
theorem exists_mem_target_coevaluation :
    ∃ z ∈ (e.coevaluation he).toBordism.target (.inr (.inl ())),
      ∃ z' ∈ (e.coevaluation he).toBordism.target (.inr (.inr ())), z' ∈ connectedComponent z := by
  obtain ⟨y⟩ := (inferInstance : Nonempty N.Space)
  exact ⟨(1, y), (e.coevaluation he).mem_target_outgoingMap.2 (show (0 : ℝ) < 1 * 1 by norm_num),
    (-1, y), (e.coevaluation he).mem_target_outgoingMap.2 (show (0 : ℝ) < -1 * -1 by norm_num),
    (PreconnectedSpace.connectedComponent_eq_univ (X := ℝ × N.Space) (1, y)).ge trivial⟩

end SliceIso

namespace Values

variable (V : Values) (e : SliceIso K N) (he : e.HasSign false)

/-- The pairing of the homologies. -/
def pairing : N.homology →ₗ[ℂ] K.homology →ₗ[ℂ] ℂ :=
  pairingOf (V.value (e.evaluation he).toBordism)

/-- The pairing of the linear forms on the homologies. -/
def copairing : Dual ℂ N.homology →ₗ[ℂ] Dual ℂ K.homology →ₗ[ℂ] ℂ :=
  copairingOf (V.value (e.coevaluation he).toBordism)

theorem pairing_apply (x) (ξ) : V.pairing e he (x (.inl ())) (x (.inr ())) =
    V.value (e.evaluation he).toBordism x ξ := pairingOf_apply _ x ξ

theorem copairing_apply (x) (ξ) : V.copairing e he (ξ (.inl ())) (ξ (.inr ())) =
    V.value (e.coevaluation he).toBordism x ξ := copairingOf_apply _ x ξ

/-- The cylinder is cut into the two bent cylinders. -/
theorem exists_sum_eq {β : Type} [Fintype β] (b : Basis β ℂ K.homology)
    {d : β → ZMod 2} (hb : ∀ i, b i ∈ K.part (d i)) : ∃ (c : ZMod 2 → ZMod 2 → ℂ)
      (σ : ZMod 2 → ZMod 2 → ZMod 2 → ℂ), (∀ p q, c p q ≠ 0) ∧
        ∀ p q, ∀ x ∈ N.part p, ∀ ξ ∈ N.dualPart q, c p q * ξ x = ∑ i,
          σ p q (d i) * V.copairing e he ξ (b.coord i) * V.pairing e he x (b i) := by
  obtain ⟨τ, hs, ht, hm, hτ, hτ', h, h'⟩ := exists_timeChange
  obtain ⟨c, hc, hc'⟩ := V.value_isIsomorphism (e.isIsomorphism_middle hs ht hm hτ hτ' h h')
  obtain ⟨c₁, hc₁, hc₁'⟩ := V.value_cylinder (SliceIso.isCylinder_straight N)
  obtain ⟨σ, hσ, hσ'⟩ := V.value_reindex e.middle.toBordism (Equiv.emptySum Empty Unit).symm
    (Equiv.sumEmpty Unit Empty).symm
  have : Nonempty (e.coevaluation he).toBordism.Space := inferInstanceAs (Nonempty (ℝ × N.Space))
  have : Nonempty (e.evaluation he).toBordism.Space := inferInstanceAs (Nonempty (ℝ × N.Space))
  obtain ⟨τ, -, hτ'⟩ := V.value_composite (e.isComposite he)
  let u (p : ZMod 2) : Empty ⊕ Unit → ZMod 2 := fun _ => p
  let v (q : ZMod 2) : Unit ⊕ Empty → ZMod 2 := fun _ => q
  refine ⟨fun p q => c₁ * c⁻¹ * (σ (u p) (v q))⁻¹,
    fun p q r => τ (u p) (v q) (fun _ => r) fun _ => 0, fun p q =>
      mul_ne_zero (mul_ne_zero hc₁ (inv_ne_zero hc)) (inv_ne_zero (hσ _ _)),
        fun p q x hx ξ hξ => ?_⟩
  rw [FloerSlice.mem_dualPart] at hξ
  have h1 := hσ' (Sum.rec (fun k => k.elim) fun _ => x) (Sum.rec (fun _ => ξ) fun k => k.elim)
    (u p) (v q) (Sum.rec (fun k => k.elim) fun _ => hx) (Sum.rec (fun _ => hξ) fun k => k.elim)
  have h2 := (hc₁' (fun _ => x) fun _ => ξ).symm.trans ((hc' (fun _ => x) fun _ => ξ).trans
    (congrArg (c * ·) h1))
  have h3 := hτ' (β := fun _ : Unit => β) (β' := fun _ : Empty => Empty) (fun _ => b)
    (fun k => k.elim) (fun _ => d) (fun k => k.elim) (fun _ => hb) (fun k => k.elim)
    (Sum.rec (fun k => k.elim) fun _ => x) (Sum.rec (fun _ => ξ) fun k => k.elim)
    (u p) (v q) (Sum.rec (fun k => k.elim) fun _ => hx) (Sum.rec (fun _ => hξ) fun k => k.elim)
  have h4 := hσ (u p) (v q)
  have h5 : c₁ * c⁻¹ * (σ (u p) (v q))⁻¹ * ξ x = V.value e.middle.toBordism
      (Sum.rec (fun k => k.elim) fun _ => x) (Sum.rec (fun _ => ξ) fun k => k.elim) := by
    field_simp
    linear_combination h2
  refine h5.trans (h3.trans (Fintype.sum_equiv (Equiv.funUnique Unit β) _ _ fun i => ?_))
  rw [Fintype.sum_unique]
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg (τ _ _ _) (Subsingleton.elim _ _))
    (V.copairing_apply e he _ _).symm) (V.pairing_apply e he _ _).symm

/-- The pairing has the degree of the values. -/
private theorem add_eq_neg {s : ZMod 2} (hs : ∀ x ξ p q, FloerSlice.HasDegree x p →
      FloerSlice.HasDualDegree ξ q → V.value (e.evaluation he).toBordism x ξ ≠ 0 →
        ∑ k, q k = ∑ i, p i + s) (p q) (x) (hx : x ∈ N.part p) (y) (hy : y ∈ K.part q)
    (h : V.pairing e he x y ≠ 0) : p + q = -s := by
  have h1 := hs (Sum.rec (fun _ => x) fun _ => y) 0 (Sum.elim (fun _ => p) fun _ => q) 0
    (Sum.rec (fun _ => hx) fun _ => hy) (Sum.rec (fun k => k.elim) fun k => k.elim)
    fun h' => h ((V.pairing_apply e he _ 0).trans h')
  exact eq_neg_of_add_eq_zero_left (by simpa using h1.symm)

/-- The pairing has a degree. -/
theorem exists_pairing_degree : ∃ s : ZMod 2, ∀ p q, ∀ x ∈ N.part p, ∀ y ∈ K.part q,
    V.pairing e he x y ≠ 0 → p + q = s :=
  (V.exists_degree (e.evaluation he).toBordism).imp' (-·) fun _ hs => V.add_eq_neg e he hs

/-- The degree belongs to the index on the bent cylinder. -/
theorem pairing_degree_eq {s : ZMod 2} (hs : (e.evaluation he).toBordism.HasShift s) (p q)
    (x) (hx : x ∈ N.part p) (y) (hy : y ∈ K.part q) (h : V.pairing e he x y ≠ 0) : p + q = s :=
  (V.add_eq_neg e he (fun _ _ _ _ => V.degree_eq hs) p q x hx y hy h).trans
    (ZMod.neg_eq_self_mod_two s)

theorem exists_copairing_degree : ∃ s : ZMod 2, ∀ p q, ∀ ξ ∈ N.dualPart p, ∀ η ∈ K.dualPart q,
    V.copairing e he ξ η ≠ 0 → p + q = s := by
  obtain ⟨s, hs⟩ := V.exists_degree (e.coevaluation he).toBordism
  refine ⟨s, fun p q ξ hξ η hη h => ?_⟩
  have h1 := hs 0 (Sum.rec (fun _ => ξ) fun _ => η) 0 (Sum.elim (fun _ => p) fun _ => q)
    (Sum.rec (fun k => k.elim) fun k => k.elim)
    (Sum.rec (fun _ => FloerSlice.mem_dualPart.1 hξ) fun _ => FloerSlice.mem_dualPart.1 hη)
    fun h' => h ((V.copairing_apply e he 0 _).trans h')
  simpa using h1

theorem separatingLeft_pairing : (V.pairing e he).SeparatingLeft := by
  obtain ⟨s, hs⟩ := V.exists_pairing_degree e he
  refine separatingLeft_of_parts (fun p => (N.isCompl_part p).sup_eq_top)
    (fun p => (K.isCompl_part p).sup_eq_top) hs fun p x hx h => ?_
  obtain ⟨β, _, b, d, hb, hb'⟩ := K.exists_basis
  obtain ⟨γ, _, b₁, d₁, hb₁, hb₁'⟩ := N.exists_basis
  obtain ⟨c, σ, hc, h1⟩ := V.exists_sum_eq e he b hb
  refine b₁.ext_elem fun i => ?_
  have h2 := h1 p (d₁ i) x hx (b₁.coord i) (FloerSlice.mem_dualPart.2 (hb₁' i))
  rw [Finset.sum_eq_zero fun j _ => by rw [h, LinearMap.zero_apply, mul_zero]] at h2
  rw [map_zero]
  exact (mul_eq_zero.1 h2).resolve_left (hc _ _)

theorem separatingLeft_copairing : (V.copairing e he).SeparatingLeft := by
  obtain ⟨s, hs⟩ := V.exists_copairing_degree e he
  refine separatingLeft_of_parts (N.dualPart_sup) (K.dualPart_sup) hs fun p ξ hξ h => ?_
  obtain ⟨β, _, b, d, hb, hb'⟩ := K.exists_basis
  obtain ⟨γ, _, b₁, d₁, hb₁, hb₁'⟩ := N.exists_basis
  obtain ⟨c, σ, hc, h1⟩ := V.exists_sum_eq e he b hb
  refine b₁.ext fun i => ?_
  have h2 := h1 (d₁ i) p (b₁ i) (hb₁ i) ξ hξ
  rw [Finset.sum_eq_zero fun j _ => by rw [h, LinearMap.zero_apply, mul_zero, zero_mul]] at h2
  exact (mul_eq_zero.1 h2).resolve_left (hc _ _)

/-- **Duality.** -/
theorem nondegenerate_pairing : (V.pairing e he).Nondegenerate :=
  nondegenerate_of_separatingLeft (V.separatingLeft_pairing e he)
    (finrank_le_of_separatingLeft (V.separatingLeft_pairing e.symm he.symm))

theorem nondegenerate_copairing : (V.copairing e he).Nondegenerate :=
  nondegenerate_of_separatingLeft (V.separatingLeft_copairing e he)
    (finrank_le_of_separatingLeft (V.separatingLeft_copairing e.symm he.symm))

theorem isCircleFunction_evaluation {θ : N.Space → ℂ} (hθ : IsCircleMap θ) :
    (e.evaluation he).toBordism.IsCircleFunction (fun q : ℝ × N.Space => θ q.2)
      (Sum.rec (fun _ => θ) fun _ => θ ∘ e.map) (Sum.rec (fun k => k.elim) fun k => k.elim) where
  contMDiff := hθ.contMDiff.comp contMDiff_snd
  norm_eq_one q := hθ.norm_eq_one q.2
  incoming := by rintro (_ | _) p _ <;> rfl
  outgoing := Sum.rec (fun k => k.elim) fun k => k.elim

theorem isCircleFunction_coevaluation {θ : N.Space → ℂ} (hθ : IsCircleMap θ) :
    (e.coevaluation he).toBordism.IsCircleFunction (fun q : ℝ × N.Space => θ q.2)
      (Sum.rec (fun k => k.elim) fun k => k.elim) (Sum.rec (fun _ => θ) fun _ => θ ∘ e.map) where
  contMDiff := hθ.contMDiff.comp contMDiff_snd
  norm_eq_one q := hθ.norm_eq_one q.2
  incoming := Sum.rec (fun k => k.elim) fun k => k.elim
  outgoing := by rintro (_ | _) p _ <;> rfl

/-- The operators of surfaces are adjoint to each other up to the sign. -/
theorem pairing_mu {θ : N.Space → ℂ} (hθ : IsCircleMap θ) (x : N.homology) (y : K.homology) :
    V.pairing e he (N.orientation.muOfMap θ x) y =
      -V.pairing e he x (K.orientation.muOfMap (θ ∘ e.map) y) := by
  have h := V.value_mu (isCircleFunction_evaluation e he hθ) (Sum.rec (fun _ => x) fun _ => y) 0
  rw [Finset.univ_eq_empty (α := Empty ⊕ Empty), Finset.sum_empty, Fintype.sum_sum_type,
    Fintype.sum_unique, Fintype.sum_unique] at h
  exact eq_neg_of_add_eq_zero_left ((congrArg₂ (· + ·) (pairingOf_update_inl _ _ _ 0)
    (pairingOf_update_inr _ _ _ 0)).trans h)

/-- The operators of points are adjoint to each other. -/
theorem pairing_muPoint (x : N.homology) (y : K.homology) :
    V.pairing e he (N.orientation.muPoint x) y = V.pairing e he x (K.orientation.muPoint y) := by
  obtain ⟨z, hz, z', hz', h⟩ := e.exists_mem_target_evaluation he
  have h1 := V.value_muPoint (Sum.rec (fun _ => x) fun _ => y) 0 _ _ z hz z' hz' h
  exact (pairingOf_update_inl _ _ _ 0).trans (h1.trans (pairingOf_update_inr _ _ _ 0).symm)

theorem copairing_mu {θ : N.Space → ℂ} (hθ : IsCircleMap θ) (ξ : Dual ℂ N.homology)
    (η : Dual ℂ K.homology) : V.copairing e he (ξ ∘ₗ N.orientation.muOfMap θ) η =
      -V.copairing e he ξ (η ∘ₗ K.orientation.muOfMap (θ ∘ e.map)) := by
  have h := V.value_mu (isCircleFunction_coevaluation e he hθ) 0 (Sum.rec (fun _ => ξ) fun _ => η)
  rw [Finset.univ_eq_empty (α := Empty ⊕ Empty), Finset.sum_empty, Fintype.sum_sum_type,
    Fintype.sum_unique, Fintype.sum_unique] at h
  exact eq_neg_of_add_eq_zero_left ((congrArg₂ (· + ·)
    (toBilinear_update_inl _ _ _) (toBilinear_update_inr _ _ _)).trans h.symm)

theorem copairing_muPoint (ξ : Dual ℂ N.homology) (η : Dual ℂ K.homology) :
    V.copairing e he (ξ ∘ₗ N.orientation.muPoint) η =
      V.copairing e he ξ (η ∘ₗ K.orientation.muPoint) := by
  obtain ⟨z, hz, z', hz', h⟩ := e.exists_mem_target_coevaluation he
  have h1 := V.value_muPoint 0 (Sum.rec (fun _ => ξ) fun _ => η) _ _ z hz z' hz' h
  exact (toBilinear_update_inl _ _ _).trans (h1.trans (toBilinear_update_inr _ _ _).symm)

end Values

end FurtherProofs.InstantonKnot
