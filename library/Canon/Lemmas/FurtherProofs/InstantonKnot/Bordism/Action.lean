/-
Bordisms with two incoming ends and one outgoing end, as bilinear maps.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Maps
import Canon.Lemmas.FurtherProofs.InstantonKnot.Parity.Operators

/-!
# Actions from bordisms

A bordism from `A` and `P` to `A` is a bilinear map, by which the instanton homology of `P` acts on
that of `A`.  If the bordism becomes the cylinder over `A` when its end at `P` is closed, then some
class of `P` acts as the identity.  Surfaces and points may be moved through the bordism.

## Main definition

* `FurtherProofs.InstantonKnot.Values.IsPairing`: bordisms with the values of a cylinder.

## Main result

* `FurtherProofs.InstantonKnot.Values.exists_action_of_isComposite`: the action.
-/

open Set Module Function InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {A P : FloerSlice}

/-- A class of `A` and a class of `P`. -/
def FloerSlice.pair (x : A.homology) (y : P.homology) (i : Unit ⊕ Unit) :
    (Sum.elim (fun _ => A) (fun _ => P) i).homology :=
  Sum.rec (fun _ => x) (fun _ => y) i

theorem FloerSlice.update_pair_inl (x x' : A.homology) (y : P.homology) :
    update (FloerSlice.pair x y) (.inl ()) x' = FloerSlice.pair x' y := by
  funext i
  rcases i with ⟨⟩ | ⟨⟩
  · exact update_self _ _ _
  · exact update_of_ne (by simp) _ _

theorem FloerSlice.update_pair_inr (x : A.homology) (y y' : P.homology) :
    update (FloerSlice.pair x y) (.inr ()) y' = FloerSlice.pair x y' := by
  funext i
  rcases i with ⟨⟩ | ⟨⟩
  · exact update_of_ne (by simp) _ _
  · exact update_self _ _ _

open FloerSlice (pair update_pair_inl update_pair_inr)

/-- The map of a bordism with two incoming ends and one outgoing end is bilinear. -/
theorem Values.exists_bilinear (V : Values) {κ : Type} {N' : κ → FloerSlice}
    (R : Bordism (Sum.elim (fun _ : Unit => A) fun _ : Unit => P) N') {k : κ} (hk : ∀ l, l = k) :
    ∃ m : P.homology →ₗ[ℂ] A.homology →ₗ[ℂ] (N' k).homology, ∀ x y ξ,
      ξ k (m y x) = V.value R (pair x y) ξ := by
  obtain ⟨f, hf⟩ := V.exists_map R hk
  exact ⟨LinearMap.mk₂ ℂ (fun y x => f (pair x y))
    (fun y y' x => (congrArg f (update_pair_inr x y (y + y'))).symm.trans
      ((f.map_update_add (pair x y) (.inr ()) y y').trans (congrArg₂ (· + ·)
        (congrArg f (update_pair_inr x y y))
        (congrArg f (update_pair_inr x y y')))))
    (fun c y x => (congrArg f (update_pair_inr x y (c • y))).symm.trans
      ((f.map_update_smul (pair x y) (.inr ()) c y).trans
        (congrArg (c • f ·) (update_pair_inr x y y))))
    (fun y x x' => (congrArg f (update_pair_inl x (x + x') y)).symm.trans
      ((f.map_update_add (pair x y) (.inl ()) x x').trans (congrArg₂ (· + ·)
        (congrArg f (update_pair_inl x x y))
        (congrArg f (update_pair_inl x x' y)))))
    (fun c y x => (congrArg f (update_pair_inl x (c • x) y)).symm.trans
      ((f.map_update_smul (pair x y) (.inl ()) c x).trans
        (congrArg (c • f ·) (update_pair_inl x x y)))), fun x y ξ => hf _ _⟩

/-- The empty family. -/
abbrev noSlice : Empty → FloerSlice := Empty.elim

/-- The values of a bordism from `A` to `A` are the pairing, up to factors which depend on the
degrees alone. -/
def Values.IsPairing (V : Values) (X : Bordism (Sum.elim noSlice fun _ : Unit => A)
    (Sum.elim noSlice fun _ : Unit => A)) : Prop :=
  ∃ c : ZMod 2 → ZMod 2 → ℂ, (∀ p q, c p q ≠ 0) ∧ ∀ p q, ∀ x ∈ A.part p, ∀ ξ : Dual ℂ A.homology,
    (∀ v ∈ A.part (q + 1), ξ v = 0) → V.value X (Sum.rec (fun k => k.elim) fun _ => x)
      (Sum.rec (fun k => k.elim) fun _ => ξ) = c p q * ξ x

/-- If the end at `P` can be closed, some class of `P` acts by a number on the classes of one
degree, as far as linear forms of one degree can see. -/
theorem Values.exists_number (V : Values)
    {L : Bordism (Sum.elim noSlice noSlice) (Sum.elim noSlice fun _ : Unit => P)}
    {R : Bordism (Sum.elim (fun _ : Unit => A) fun _ : Unit => P)
      (Sum.elim (fun _ : Unit => A) noSlice)}
    {X : Bordism (Sum.elim noSlice fun _ : Unit => A) (Sum.elim noSlice fun _ : Unit => A)}
    {left right c c'} (h : X.IsComposite L R left right c c')
    (hX : V.IsPairing X)
    {m : P.homology →ₗ[ℂ] A.homology →ₗ[ℂ] A.homology}
    (hm : ∀ x y ξ, ξ (.inl ()) (m y x) = V.value R (pair x y) ξ) :
    ∃ (y₀ : P.homology) (C : ZMod 2 → ZMod 2 → ℂ), (∀ p q, C p q ≠ 0) ∧ (∀ p q, ∀ x ∈ A.part p,
      ∀ ξ : Dual ℂ A.homology, (∀ v ∈ A.part (q + 1), ξ v = 0) → ξ (m y₀ x) = C p q * ξ x) ∧
        ∀ s, L.HasShift s → y₀ ∈ P.part s := by
  obtain ⟨f, hf⟩ := V.exists_map L (k := .inr ()) (by rintro (⟨⟨⟩⟩ | ⟨⟩); rfl)
  obtain ⟨y⟩ : Nonempty P.Space := inferInstance
  have : Nonempty L.Space := ⟨L.outgoing (.inr ()) (0, y)⟩
  have : Nonempty R.Space := ⟨R.incoming (.inr ()) (0, y)⟩
  obtain ⟨σ, hσ, key⟩ := V.value_composite h
  obtain ⟨β, _, b, d, hb, hb'⟩ := P.exists_basis
  obtain ⟨s, hs⟩ := V.exists_degree L
  obtain ⟨a, ha, ha'⟩ := hX
  let y₀ : P.homology := f fun i => i.elim (fun k => k.elim) fun k => k.elim
  have hL (x) (ξ) : V.value L x ξ = ξ (.inr ()) y₀ := by
    rw [← hf]
    exact congrArg _ (congrArg f (funext fun i => i.elim (fun k => k.elim) fun k => k.elim))
  have hd {s : ZMod 2} (hs : ∀ x ξ p q, FloerSlice.HasDegree x p → FloerSlice.HasDualDegree ξ q →
      V.value L x ξ ≠ 0 → ∑ k, q k = ∑ i, p i + s) (i : β) (hi : b.coord i y₀ ≠ 0) : d i = s := by
    have h1 := hs (fun i => i.elim (fun k => k.elim) fun k => k.elim)
      (Sum.rec (fun k => k.elim) fun _ => b.coord i) 0 (fun _ => d i)
      (fun i => i.elim (fun k => k.elim) fun k => k.elim) (by
        rintro (⟨⟨⟩⟩ | ⟨⟩) v hv
        exact hb' i v hv) (by rwa [hL])
    simpa using h1
  refine ⟨y₀, fun p q => a p q / σ (fun _ => p) (fun _ => q) (fun _ => s) fun _ => 0,
    fun p q => div_ne_zero (ha p q) (hσ _ _ _ _), fun p q x hx ξ hξ => ?_, fun r hr => ?_⟩
  swap
  · rw [← b.sum_repr y₀]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : b.coord i y₀ = 0
    · rw [← Basis.coord_apply, hi, zero_smul]
      exact zero_mem _
    · exact Submodule.smul_mem _ _ (hd (fun _ _ _ _ => V.degree_eq hr) i hi ▸ hb i)
  have hx' : FloerSlice.HasDegree (N := Sum.elim noSlice fun _ : Unit => A)
      (Sum.rec (fun k => k.elim) fun _ => x) fun _ => p := by
    rintro (⟨⟨⟩⟩ | ⟨⟩)
    exact hx
  have hξ' : FloerSlice.HasDualDegree (N := Sum.elim noSlice fun _ : Unit => A)
      (Sum.rec (fun k => k.elim) fun _ => ξ) fun _ => q := by
    rintro (⟨⟨⟩⟩ | ⟨⟩)
    exact hξ
  have h1 := key (β' := fun _ => Unit) (fun _ => b) (fun k => k.elim) (fun _ => d) (fun _ _ => 0)
    (fun _ => hb) (fun k => k.elim) _ _ _ _ hx' hξ'
  have h2 (j : β) : σ (fun _ => p) (fun _ => q) (fun _ => d j) (fun _ => 0) * b.coord j y₀ *
      ξ (m (b j) x) = σ (fun _ => p) (fun _ => q) (fun _ => s) (fun _ => 0) *
        (b.coord j y₀ * ξ (m (b j) x)) := by
    by_cases hi : b.coord j y₀ = 0
    · rw [hi, mul_zero, zero_mul, mul_zero]
    · rw [mul_assoc, hd hs j hi]
  have h3 : ξ (m y₀ x) = ∑ j, b.coord j y₀ * ξ (m (b j) x) := by
    conv_lhs => rw [← b.sum_repr y₀]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Basis.coord_apply]
  have h4 := h1.trans ((Finset.sum_congr rfl fun i _ => (Fintype.sum_unique _).trans
    ((congrArg₂ (· * ·) (congrArg (_ * ·) (hL _ _)) (hm x (b (i ())) _).symm).trans
      (h2 (i ())))).trans ((Fintype.sum_equiv (Equiv.funUnique Unit β) _ (fun j =>
        σ (fun _ => p) (fun _ => q) (fun _ => s) (fun _ => 0) * (b.coord j y₀ * ξ (m (b j) x)))
          fun i => rfl).trans (Finset.mul_sum _ _ _).symm))
  rw [← h3] at h4
  exact (eq_div_of_mul_eq (hσ _ _ _ _) ((mul_comm _ _).trans (h4.symm.trans
    (ha' p q x hx ξ hξ)))).trans (mul_div_right_comm _ _ _)

/-- A class is determined by its values under the linear forms. -/
theorem FloerSlice.eq_of_forall_dual {x y : A.homology} (h : ∀ ξ : Dual ℂ A.homology, ξ x = ξ y) :
    x = y :=
  sub_eq_zero.1 ((forall_dual_apply_eq_zero_iff ℂ _).1 fun ξ => by rw [map_sub, h, sub_self])

/-- Surfaces may be moved through the bordism. -/
theorem Values.mu_bilinear (V : Values)
    {R : Bordism (Sum.elim (fun _ : Unit => A) fun _ : Unit => P)
      (Sum.elim (fun _ : Unit => A) noSlice)}
    {m : P.homology →ₗ[ℂ] A.homology →ₗ[ℂ] A.homology}
    (hm : ∀ x y ξ, ξ (.inl ()) (m y x) = V.value R (pair x y) ξ) {θ f g}
    (hθ : R.IsCircleFunction θ f g) (y : P.homology) (x : A.homology) :
    m y (A.orientation.muOfMap (f (.inl ())) x) + m (P.orientation.muOfMap (f (.inr ())) y) x =
      A.orientation.muOfMap (g (.inl ())) (m y x) := by
  refine FloerSlice.eq_of_forall_dual fun ξ => ?_
  have h := V.value_mu hθ (pair x y) (Sum.rec (fun _ => ξ) fun k => k.elim)
  rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique, Fintype.sum_sum_type,
    Fintype.sum_unique, Fintype.sum_empty, add_zero] at h
  have h1 := (hm (A.orientation.muOfMap (f (.inl ())) x) y
      (Sum.rec (fun _ => ξ) fun k => k.elim)).trans
    (congrArg (V.value R · _) (update_pair_inl x (A.orientation.muOfMap (f (.inl ())) x) y).symm)
  have h2 := (hm x (P.orientation.muOfMap (f (.inr ())) y)
      (Sum.rec (fun _ => ξ) fun k => k.elim)).trans
    (congrArg (V.value R · _) (update_pair_inr x y (P.orientation.muOfMap (f (.inr ())) y)).symm)
  rw [map_add]
  refine ((congrArg₂ (· + ·) h1 h2).trans h).trans ((hm _ _ _).symm.trans ?_)
  exact LinearMap.congr_fun (update_self (β := fun k =>
    Dual ℂ (Sum.elim (fun _ : Unit => A) noSlice k).homology) (Sum.inl ()) _ _) _

/-- The point may be moved through a connected bordism. -/
theorem Values.muPoint_bilinear (V : Values)
    {R : Bordism (Sum.elim (fun _ : Unit => A) fun _ : Unit => P)
      (Sum.elim (fun _ : Unit => A) noSlice)} [PreconnectedSpace R.Space]
    {m : P.homology →ₗ[ℂ] A.homology →ₗ[ℂ] A.homology}
    (hm : ∀ x y ξ, ξ (.inl ()) (m y x) = V.value R (pair x y) ξ) (y : P.homology) (x : A.homology) :
    m (P.orientation.muPoint y) x = m y (A.orientation.muPoint x) := by
  refine FloerSlice.eq_of_forall_dual fun ξ => ?_
  have hA : ((R.incoming (.inl ())).target).Nonempty := by
    have z : A.Space := Classical.arbitrary _
    exact ⟨_, (R.incoming (.inl ())).map_source (x := (-1, z))
      ((R.source_incoming (.inl ())).ge (neg_one_lt_zero : (-1 : ℝ) < 0))⟩
  have hP : ((R.incoming (.inr ())).target).Nonempty := by
    have z : P.Space := Classical.arbitrary _
    exact ⟨_, (R.incoming (.inr ())).map_source (x := (-1, z))
      ((R.source_incoming (.inr ())).ge (neg_one_lt_zero : (-1 : ℝ) < 0))⟩
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hP
  have h := V.value_muPoint (X := R) (pair x y) (Sum.rec (fun _ => ξ) fun k => k.elim)
    (.inl (.inr ())) (.inl (.inl ())) b hb a ha (by
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      trivial)
  have h1 := (hm (A.orientation.muPoint x) y (Sum.rec (fun _ => ξ) fun k => k.elim)).trans
    (congrArg (V.value R · _) (update_pair_inl x (A.orientation.muPoint x) y).symm)
  have h2 := (hm x (P.orientation.muPoint y) (Sum.rec (fun _ => ξ) fun k => k.elim)).trans
    (congrArg (V.value R · _) (update_pair_inr x y (P.orientation.muPoint y)).symm)
  exact h2.trans (h.trans h1.symm)

/-- If the end at `P` can be closed, some class of `P` acts by a number on the classes of one
degree. -/
theorem Values.exists_unit (V : Values)
    {L : Bordism (Sum.elim noSlice noSlice) (Sum.elim noSlice fun _ : Unit => P)}
    {R : Bordism (Sum.elim (fun _ : Unit => A) fun _ : Unit => P)
      (Sum.elim (fun _ : Unit => A) noSlice)}
    {X : Bordism (Sum.elim noSlice fun _ : Unit => A) (Sum.elim noSlice fun _ : Unit => A)}
    {left right c c'} (h : X.IsComposite L R left right c c')
    (hX : V.IsPairing X)
    {m : P.homology →ₗ[ℂ] A.homology →ₗ[ℂ] A.homology}
    (hm : ∀ x y ξ, ξ (.inl ()) (m y x) = V.value R (pair x y) ξ) :
    ∃ (y₀ : P.homology) (C : ZMod 2 → ℂ), (∀ p, C p ≠ 0) ∧ (∀ p, ∀ x ∈ A.part p,
      m y₀ x = C p • x) ∧ ∀ s, L.HasShift s → y₀ ∈ P.part s := by
  obtain ⟨y₀, C, hC, hmC, hs⟩ := V.exists_number h hX hm
  obtain ⟨β, _, b, d, hb, hb'⟩ := A.exists_basis
  refine ⟨y₀, fun p => C p p, fun p => hC p p, fun p x hx => b.ext_elem fun j => ?_, hs⟩
  have h1 := hmC p (d j) x hx (b.coord j) (hb' j)
  refine h1.trans (Eq.trans ?_ (map_smul (b.coord j) _ _).symm)
  by_cases hij : d j = p
  · rw [hij, smul_eq_mul]
  · have h2 : ∀ p q : ZMod 2, q ≠ p → p = q + 1 := by decide
    rw [hb' j _ (h2 _ _ hij ▸ hx), mul_zero, smul_zero]

set_option maxHeartbeats 400000 in -- operators on the homology of two slices
/-- **The action of a bordism** from `A` and `P` to `A` which becomes the cylinder over `A` when its
end at `P` is closed. -/
theorem Values.exists_action_of_isComposite (V : Values)
    {L : Bordism (Sum.elim noSlice noSlice) (Sum.elim noSlice fun _ : Unit => P)}
    {R : Bordism (Sum.elim (fun _ : Unit => A) fun _ : Unit => P)
      (Sum.elim (fun _ : Unit => A) noSlice)} [PreconnectedSpace R.Space]
    {X : Bordism (Sum.elim noSlice fun _ : Unit => A) (Sum.elim noSlice fun _ : Unit => A)}
    {left right c c'} (h : X.IsComposite L R left right c c')
    (hX : V.IsPairing X) :
    ∃ (m : P.homology →ₗ[ℂ] A.homology →ₗ[ℂ] A.homology) (y₀ : P.homology), (∀ x, m y₀ x = x) ∧
      (∀ {θ f g}, R.IsCircleFunction θ f g → ∀ y x,
        m y (A.orientation.muOfMap (f (.inl ())) x) + m (P.orientation.muOfMap (f (.inr ())) y) x =
          A.orientation.muOfMap (g (.inl ())) (m y x)) ∧
      (∀ y x, m (P.orientation.muPoint y) x = m y (A.orientation.muPoint x)) ∧
        ∀ s, L.HasShift s → y₀ ∈ P.part s := by
  obtain ⟨m, hm⟩ : ∃ m : P.homology →ₗ[ℂ] A.homology →ₗ[ℂ] A.homology, ∀ x y ξ,
      ξ (.inl ()) (m y x) = V.value R (pair x y) ξ :=
    V.exists_bilinear R (k := .inl ()) (by rintro (⟨⟩ | ⟨⟨⟩⟩); rfl)
  obtain ⟨y₀, C, hC, hmC, hs⟩ := V.exists_unit h hX hm
  obtain ⟨S, hS⟩ := A.exists_smul fun p => (C p)⁻¹
  obtain ⟨β, _, b, d, hb, -⟩ := A.exists_basis
  have hST {T : End ℂ A.homology} (hT : ∀ p, ∀ x ∈ A.part p, T x ∈ A.part p) (x : A.homology) :
      S (T x) = T (S x) := by
    refine LinearMap.congr_fun (f := S ∘ₗ T) (g := T ∘ₗ S) (b.ext fun i => ?_) x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hS _ _ (hT _ _ (hb i)), hS _ _ (hb i), map_smul]
  refine ⟨m.compl₂ S, y₀, fun x => ?_, fun {θ f g} hθ y x => ?_, fun y x => ?_, hs⟩
  · refine LinearMap.congr_fun (f := m y₀ ∘ₗ S) (g := LinearMap.id) (b.ext fun i => ?_) x
    rw [LinearMap.comp_apply, hS _ _ (hb i), map_smul, hmC _ _ (hb i), LinearMap.id_apply,
      inv_smul_smul₀ (hC _)]
  · have h1 := hST (T := A.orientation.muOfMap (f (.inl ()))) (fun _ _ hx =>
      A.orientation.mu_mem_parityPart A.marked.isTransverseCurve A.isParity hx _) x
    exact (congrArg (m y · + _) h1).trans (V.mu_bilinear hm hθ y (S x))
  · have h1 := hST (T := A.orientation.muPoint) (fun _ _ hx =>
      A.orientation.muPoint_mem_parityPart A.marked.isTransverseCurve A.isParity hx) x
    exact (V.muPoint_bilinear hm y (S x)).trans (congrArg (m y) h1.symm)

end FurtherProofs.InstantonKnot
