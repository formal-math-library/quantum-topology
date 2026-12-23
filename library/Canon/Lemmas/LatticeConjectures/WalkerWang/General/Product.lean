import Canon.Lemmas.FusionTheory.Vacuum
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.Network

/-!
# Products of network operators

Two layers of strings on the edges are one layer of their products: at each vertex the new state
of the first layer is the old state of the second one, and at each edge the two junctions are
fused by the junction gauge.

## Main results

* `LatticeConjectures.kernelEntry_composeKernel`: two layers at one vertex.
* `LatticeConjectures.networkOperator_mul`: the product of two network operators.
-/

open CategoryTheory MonoidalCategory FusionTheory CombinatorialMapB

universe u

namespace LatticeConjectures

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}
  {Xr X₁ X₂ Yr Y₁ Y₂ X Y : T.Obj}

/-- A pair of junctions against one junction of the product, with the gauge of the end of the
edge: zero unless the old label of the first is the new one of the second and the outer labels
agree. -/
noncomputable def pairGauge (out : Bool) :
    Junction T (X ⊗ Y) → Junction T X × Junction T Y → ℂ
  | ⟨a'', a, k⟩, (⟨b'', b', j'⟩, ⟨c', c, j⟩) =>
    if h : b'' = a'' ∧ c' = b' ∧ c = a then
      junctionGauge out k (h.1 ▸ j') (h.2.2 ▸ h.2.1 ▸ j)
    else 0

/-- The labels of a non-zero gauge. -/
theorem labels_of_pairGauge_ne_zero {out : Bool} {k : Junction T (X ⊗ Y)}
    {p : Junction T X × Junction T Y} (h : pairGauge out k p ≠ 0) :
    p.1.1 = k.1 ∧ p.1.2.1 = p.2.1 ∧ p.2.2.1 = k.2.1 := by
  obtain ⟨a'', a, k⟩ := k
  obtain ⟨⟨b'', b', j'⟩, ⟨c', c, j⟩⟩ := p
  by_cases hl : b'' = a'' ∧ c' = b' ∧ c = a
  · exact ⟨hl.1, hl.2.1.symm, hl.2.2⟩
  · exact absurd (dif_neg hl) h

/-- The gauge at matching labels is the junction gauge. -/
theorem pairGauge_mk (out : Bool) {a'' a' a : M} (k : ((X ⊗ Y) ⊗ simpleObj T a).carrier a'')
    (j' : (X ⊗ simpleObj T a').carrier a'') (j : (Y ⊗ simpleObj T a).carrier a') :
    pairGauge out ⟨a'', a, k⟩ (⟨a'', a', j'⟩, ⟨a', a, j⟩) = junctionGauge out k j' j :=
  dif_pos ⟨rfl, rfl, rfl⟩

/-- A sum of gauges over the outer junction keeps only the matching labels. -/
theorem sum_pairGauge (out : Bool) {a'' a' a : M} (k : ((X ⊗ Y) ⊗ simpleObj T a).carrier a'')
    (j : (Y ⊗ simpleObj T a).carrier a') (φ : Junction T X → ℂ) :
    ∑ j', pairGauge out ⟨a'', a, k⟩ (j', ⟨a', a, j⟩) * φ j' =
      ∑ j₀ : (X ⊗ simpleObj T a').carrier a'', junctionGauge out k j₀ j * φ ⟨a'', a', j₀⟩ := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single a'', Fintype.sum_sigma, Finset.sum_eq_single a']
  · simp only [pairGauge_mk]
  · intro b' _ hb
    refine Finset.sum_eq_zero fun j₀ _ => mul_eq_zero_of_left ?_ _
    exact dif_neg fun h => hb h.2.1.symm
  · simp
  · intro b'' _ hb
    refine Finset.sum_eq_zero fun j₀ _ => mul_eq_zero_of_left ?_ _
    obtain ⟨b', j₁⟩ := j₀
    exact dif_neg fun h => hb h.1
  · simp

/-- The index of a kernel is determined by its new state and its junctions. -/
theorem kernelTarget_injective {Zr Z₁ Z₂ : T.Obj} (y : Σ a b c, T.V a b c) :
    Function.Injective (kernelTarget (T := T) (Zr := Zr) (Z₁ := Z₁) (Z₂ := Z₂) (y := y)) := by
  rintro ⟨u, kr, ⟨a, b⟩, ⟨k₁, k₂⟩, ψ⟩ ⟨u', kr', ⟨a', b'⟩, ⟨k₁', k₂'⟩, ψ'⟩ h
  simp only [kernelTarget, Prod.mk.injEq, Sigma.mk.inj_iff] at h
  obtain ⟨⟨rfl, h0⟩, h1, h2, h3⟩ := h
  obtain ⟨rfl, h0⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h0)
  obtain ⟨rfl, h0⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h0)
  obtain rfl := eq_of_heq h0
  obtain rfl := eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq h1.2)).2
  obtain rfl := eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq h2.2)).2
  obtain rfl := eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq h3.2)).2
  rfl

/-- The entry of a kernel at the target of an index. -/
theorem kernelEntry_kernelTarget {Zr Z₁ Z₂ : T.Obj} (K : VertexKernel T Zr Z₁ Z₂)
    {y : Σ a b c, T.V a b c} (w : KernelIndex Zr Z₁ Z₂ y) :
    kernelEntry K y (kernelTarget w) = K y.1 y.2.1 y.2.2.1 y.2.2.2 w.1 w.2.1 w.2.2 := by
  rw [kernelEntry, Finset.sum_eq_single w (fun w' _ h => if_neg fun h' =>
    h (kernelTarget_injective y h')) (by simp), if_pos rfl]

/-- Whether labels and junctions are those of an index. -/
theorem exists_kernelTarget_eq {Zr Z₁ Z₂ : T.Obj} {y : Σ a b c, T.V a b c}
    (z : (Σ a b c, T.V a b c) × Junction T Zr × Junction T Z₁ × Junction T Z₂)
    (h : (z.2.1.1 = z.1.2.2.1 ∧ z.2.2.1.1 = z.1.1 ∧ z.2.2.2.1 = z.1.2.1) ∧
      z.2.1.2.1 = y.2.2.1 ∧ z.2.2.1.2.1 = y.1 ∧ z.2.2.2.2.1 = y.2.1) :
    ∃ w : KernelIndex Zr Z₁ Z₂ y, kernelTarget w = z := by
  obtain ⟨⟨a'', b'', c'', ψ⟩, ⟨u, c, kr⟩, ⟨a₁, a, k₁⟩, ⟨b₁, b, k₂⟩⟩ := z
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := h
  dsimp only at h1 h2 h3 h4 h5 h6
  subst h1 h2 h3 h4 h5 h6
  exact ⟨⟨u, kr, (a₁, b₁), (k₁, k₂), ψ⟩, rfl⟩

/-- **Two layers at one vertex.** The entries of the composite kernel are the products of the
entries of the two kernels, summed over the middle state and contracted with the gauges. -/
theorem kernelEntry_composeKernel (out : Bool) (K' : VertexKernel T Xr X₁ X₂)
    (K : VertexKernel T Yr Y₁ Y₂) (y y'' : Σ a b c, T.V a b c) (kr : Junction T (Xr ⊗ Yr))
    (k₁ : Junction T (X₁ ⊗ Y₁)) (k₂ : Junction T (X₂ ⊗ Y₂)) :
    kernelEntry (composeKernel out K' K) y (y'', kr, k₁, k₂) =
      ∑ z : (Σ a b c, T.V a b c) × Junction T Yr × Junction T Y₁ × Junction T Y₂,
        (∑ jr', ∑ j₁', ∑ j₂', pairGauge out kr (jr', z.2.1) *
          pairGauge (!out) k₁ (j₁', z.2.2.1) * pairGauge (!out) k₂ (j₂', z.2.2.2) *
            kernelEntry K' z.1 (y'', jr', j₁', j₂')) * kernelEntry K y z := by
  classical
  rw [sum_mul_kernelEntry]
  by_cases h : (kr.1 = y''.2.2.1 ∧ k₁.1 = y''.1 ∧ k₂.1 = y''.2.1) ∧
      kr.2.1 = y.2.2.1 ∧ k₁.2.1 = y.1 ∧ k₂.2.1 = y.2.1
  · obtain ⟨w₀, hw₀⟩ := exists_kernelTarget_eq (y := y) (y'', kr, k₁, k₂) h
    obtain ⟨u, r₀, ⟨a'', b''⟩, ⟨l₁, l₂⟩, ψ''⟩ := w₀
    simp only [kernelTarget, Prod.mk.injEq] at hw₀
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hw₀
    refine (kernelEntry_kernelTarget (composeKernel out K' K)
      (⟨u, r₀, (a'', b''), (l₁, l₂), ψ''⟩ : KernelIndex (Xr ⊗ Yr) (X₁ ⊗ Y₁) (X₂ ⊗ Y₂) y)).trans ?_
    refine Eq.trans ?_ (Fintype.sum_sigma _).symm
    refine Finset.sum_congr rfl fun c' _ => ?_
    refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun jr _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    obtain ⟨⟨a', b'⟩, ⟨j₁, j₂⟩, ψ'⟩ := t
    simp only [kernelTarget, mul_assoc (pairGauge out _ _), ← Finset.mul_sum,
      mul_assoc (pairGauge (!out) _ _)]
    rw [sum_pairGauge, Finset.sum_mul]
    refine Finset.sum_congr rfl fun jr' _ => ?_
    rw [sum_pairGauge, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁' _ => ?_
    rw [sum_pairGauge, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₂' _ => ?_
    have hK' := kernelEntry_kernelTarget K' (y := ⟨a', b', c', ψ'⟩)
      ⟨u, jr', (a'', b''), (j₁', j₂'), ψ''⟩
    simp only [kernelTarget] at hK'
    rw [hK']
    ring
  · refine Eq.trans ?_ (Finset.sum_eq_zero fun w _ => mul_eq_zero_of_left ?_ _).symm
    · by_contra h0
      exact h (labels_of_kernelEntry_ne_zero h0)
    refine Finset.sum_eq_zero fun jr' _ => Finset.sum_eq_zero fun j₁' _ =>
      Finset.sum_eq_zero fun j₂' _ => ?_
    by_contra h0
    obtain ⟨hr, -, hr'⟩ := labels_of_pairGauge_ne_zero
      (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h0)))
    obtain ⟨h₁, -, h₁'⟩ := labels_of_pairGauge_ne_zero
      (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h0)))
    obtain ⟨h₂, -, h₂'⟩ := labels_of_pairGauge_ne_zero
      (right_ne_zero_of_mul (left_ne_zero_of_mul h0))
    obtain ⟨⟨e1, e2, e3⟩, -⟩ := labels_of_kernelEntry_ne_zero (right_ne_zero_of_mul h0)
    exact h ⟨⟨hr.symm.trans e1, h₁.symm.trans e2, h₂.symm.trans e3⟩, hr'.symm, h₁'.symm, h₂'.symm⟩

/-- Pairs of junctions with a common middle label are orthonormal. -/
theorem sum_junctionGauge_mul_junctionGauge {a'' a' b' a : M}
    (j' : (X ⊗ simpleObj T a').carrier a'') (j : (Y ⊗ simpleObj T a).carrier a')
    (i' : (X ⊗ simpleObj T b').carrier a'') (i : (Y ⊗ simpleObj T a).carrier b') :
    ∑ k, junctionGauge true k j' j * junctionGauge false k i' i =
      if ((⟨a', j', j⟩ : Σ c, (X ⊗ simpleObj T c).carrier a'' × (Y ⊗ simpleObj T a).carrier c) =
        ⟨b', i', i⟩) then 1 else 0 := by
  have hα : adjointHom (α_ X Y (simpleObj T a)).inv = (α_ X Y (simpleObj T a)).hom :=
    IsUnitaryIso.symm (isUnitaryIso_associator X Y (simpleObj T a))
  have h : pairJunction j' j ≫ adjointHom (pairJunction i' i) =
      component j' ≫ X ◁ (component j ≫ coordinate i) ≫ coordinate i' := by
    simp only [pairJunction, adjointHom_comp, adjointHom_whiskerLeft, adjointHom_component, hα,
      Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_comp]
  have hsum : ∑ k, junctionGauge true k j' j * junctionGauge false k i' i =
      (pairJunction j' j ≫ adjointHom (pairJunction i' i)) a'' (gen T a'') (gen T a'') := by
    refine Eq.symm (Matrix.mul_apply.trans (Finset.sum_congr rfl fun k _ => ?_))
    simp only [junctionGauge, cond_true, cond_false]
    rfl
  rw [hsum, h]
  by_cases hab : a' = b'
  · subst hab
    by_cases hj : j = i
    · subst hj
      by_cases hj' : j' = i'
      · subst hj'
        simp only [component_comp_coordinate_self, whiskerLeft_id, Category.id_comp, if_true]
        exact Matrix.one_apply_eq _
      · rw [if_neg (by simp [hj'])]
        simp only [component_comp_coordinate_self, whiskerLeft_id, Category.id_comp,
          component_comp_coordinate, if_neg hj', zero_smul]
        rfl
    · rw [if_neg (by simp [hj])]
      simp only [component_comp_coordinate, if_neg hj, zero_smul,
          MonoidalPreadditive.whiskerLeft_zero,
        Limits.zero_comp, Limits.comp_zero]
      rfl
  · rw [if_neg fun h => hab (congrArg Sigma.fst h), component_comp_coordinate_of_ne hab]
    simp only [MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp, Limits.comp_zero]
    rfl

/-- The gauges of the two ends of an edge see only equal pairs of junctions. -/
theorem sum_pairGauge_mul_pairGauge {p p' : Junction T X × Junction T Y}
    (hp : p.1.2.1 = p.2.1) (hp' : p'.1.2.1 = p'.2.1) :
    ∑ k, pairGauge true k p * pairGauge false k p' = if p = p' then 1 else 0 := by
  obtain ⟨⟨a'', a', j'⟩, ⟨c', a, j⟩⟩ := p
  obtain ⟨⟨b'', b', i'⟩, ⟨d', b, i⟩⟩ := p'
  dsimp only at hp hp'
  subst hp hp'
  by_cases h : a'' = b'' ∧ a = b
  · obtain ⟨rfl, rfl⟩ := h
    rw [Fintype.sum_sigma, Finset.sum_eq_single a'', Fintype.sum_sigma, Finset.sum_eq_single a]
    · simp only [pairGauge_mk, sum_junctionGauge_mul_junctionGauge]
      refine if_congr ⟨fun e => ?_, fun e => ?_⟩ rfl rfl
      · obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq e)
        rfl
      · cases e
        rfl
    · intro c _ hc
      refine Finset.sum_eq_zero fun k _ => mul_eq_zero_of_left ?_ _
      exact dif_neg fun h => hc h.2.2.symm
    · simp
    · intro c _ hc
      refine Finset.sum_eq_zero fun k _ => mul_eq_zero_of_left ?_ _
      obtain ⟨c, k⟩ := k
      exact dif_neg fun h => hc h.1.symm
    · simp
  · rw [if_neg fun e => h ⟨congrArg (·.1.1) e, congrArg (·.2.2.1) e⟩]
    refine Finset.sum_eq_zero fun k _ => by_contra fun h0 => h ?_
    obtain ⟨e₁, -, e₂⟩ := labels_of_pairGauge_ne_zero (left_ne_zero_of_mul h0)
    obtain ⟨e₁', -, e₂'⟩ := labels_of_pairGauge_ne_zero (right_ne_zero_of_mul h0)
    exact ⟨e₁.trans e₁'.symm, e₂.trans e₂'.symm⟩

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] {Γ : CombinatorialMapB D V E F}
  {b : {dir : E → D // Γ.IsBranching dir}}

omit [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] in
/-- The matrix of two bundles, seen through the gauges at the two ends of their edge. -/
theorem sum_pairGauge_mul_pairGauge_edge {X Y : E → T.Obj} {e e' : E} (he : e = e')
    {p : Junction T (X e) × Junction T (Y e)} {p' : Junction T (X e') × Junction T (Y e')}
    (hp : p.1.2.1 = p.2.1) (hp' : p'.1.2.1 = p'.2.1) :
    (∑ k : Junction T (X e ⊗ Y e), ∑ k' : Junction T (X e' ⊗ Y e'),
      (if (⟨e, k⟩ : Σ e, Junction T (X e ⊗ Y e)) = ⟨e', k'⟩ then (1 : ℂ) else 0) *
        (pairGauge true k p * pairGauge false k' p')) =
      (if (⟨e, p.1⟩ : Σ e, Junction T (X e)) = ⟨e', p'.1⟩ then 1 else 0) *
        if (⟨e, p.2⟩ : Σ e, Junction T (Y e)) = ⟨e', p'.2⟩ then 1 else 0 := by
  subst he
  simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, sum_pairGauge_mul_pairGauge hp hp',
    Prod.ext_iff, ite_and]

omit [Fintype V] [DecidableEq V] [DecidableEq D] [Fintype E] in
/-- The labels of the two ends of an edge with one bundle. -/
theorem labels_of_bundleLink_ne_zero {X : E → T.Obj} {e : E}
    {j : Junction T (X (Γ.edge (b.1 e)))} {j' : Junction T (X (Γ.edge (Γ.flip (b.1 e))))}
    (h : bundleLink Γ b X e j j' ≠ 0) : j.1 = j'.1 ∧ j.2.1 = j'.2.1 := by
  have h' : (⟨_, j⟩ : Σ e : E, Junction T (X e)) = ⟨_, j'⟩ := (ite_ne_right_iff.1 h).1
  exact ⟨congrArg (·.2.1) h', congrArg (·.2.2.1) h'⟩

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The legs of a root point away from it. -/
theorem decide_edge_legs {r : D} (hr : Γ.IsRoot b.1 r) :
    decide (b.1 (Γ.edge (Γ.firstLeg b.1 r)) = Γ.firstLeg b.1 r) =
        !decide (b.1 (Γ.edge r) = r) ∧
      decide (b.1 (Γ.edge (Γ.secondLeg b.1 r)) = Γ.secondLeg b.1 r) =
        !decide (b.1 (Γ.edge r) = r) := by
  obtain ⟨h₁, h₂⟩ := hr
  unfold firstLeg secondLeg
  by_cases ho : b.1 (Γ.edge r) = r
  · simp [ho, h₁.1 ho, h₂.1 ho]
  · simp [ho, not_imp_comm.1 h₁.2 ho, not_imp_comm.1 h₂.2 ho]

variable (hΓ : Γ.IsTrivalent)
include hΓ

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The labels of a non-zero tensor of a vertex are those of its local configurations. -/
theorem labels_of_rootTensor_ne_zero {Z : D → T.Obj} {v : V}
    {K : ∀ r, VertexKernel T (Z r) (Z (Γ.firstLeg b.1 r)) (Z (Γ.secondLeg b.1 r))}
    {ℓ' ℓ : T.LocalConfig Γ v} {x : ∀ d : {d // Γ.vert d = v}, Junction T (Z d.1)}
    (h : rootTensor v K ℓ' ℓ x ≠ 0) (d : {d // Γ.vert d = v}) :
    ℓ'.1 d = (x d).1 ∧ ℓ.1 d = (x d).2.1 := by
  obtain ⟨r, ⟨hrv, hr⟩, -⟩ := b.2.existsUnique_isRoot hΓ v
  rw [rootTensor_eq hΓ hrv hr] at h
  obtain ⟨y', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨y, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨⟨rfl, rfl⟩, hk⟩ := ite_ne_right_iff.1 h
  obtain ⟨⟨e₀, e₁, e₂⟩, f₀, f₁, f₂⟩ := labels_of_kernelEntry_ne_zero hk
  obtain ⟨a₀, a₁, a₂⟩ := stateLabel_root b.2 hΓ hr y'
  obtain ⟨b₀, b₁, b₂⟩ := stateLabel_root b.2 hΓ hr y
  have hcases : d.1 = r ∨ d.1 = Γ.firstLeg b.1 r ∨ d.1 = Γ.secondLeg b.1 r := by
    unfold firstLeg secondLeg
    rcases hΓ.eq_or_eq_or_eq_of_vert_eq (d.2.trans hrv.symm) with h | h | h <;> split_ifs <;>
      simp [h]
  obtain ⟨d, hd⟩ := d
  rcases hcases with rfl | rfl | rfl
  · exact ⟨a₀.trans e₀.symm, b₀.trans f₀.symm⟩
  · exact ⟨a₁.trans e₁.symm, b₁.trans f₁.symm⟩
  · exact ⟨a₂.trans e₂.symm, b₂.trans f₂.symm⟩

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The product of the tensors of two layers, summed over the middle configuration, as a sum over
the middle state. -/
theorem sum_rootTensor_mul_rootTensor {Z Z' : D → T.Obj} {v : V} {r : D} (hrv : Γ.vert r = v)
    (hr : Γ.IsRoot b.1 r)
    (K' : ∀ r, VertexKernel T (Z' r) (Z' (Γ.firstLeg b.1 r)) (Z' (Γ.secondLeg b.1 r)))
    (K : ∀ r, VertexKernel T (Z r) (Z (Γ.firstLeg b.1 r)) (Z (Γ.secondLeg b.1 r)))
    (ℓ'' ℓ : T.LocalConfig Γ v) (x' : ∀ d : {d // Γ.vert d = v}, Junction T (Z' d.1))
    (x : ∀ d : {d // Γ.vert d = v}, Junction T (Z d.1)) :
    ∑ ℓ', rootTensor v K' ℓ'' ℓ' x' * rootTensor v K ℓ' ℓ x =
      ∑ y'' : Σ a b c, T.V a b c, ∑ y : Σ a b c, T.V a b c,
        if stateConfig Γ b.1 v y'' = ℓ'' ∧ stateConfig Γ b.1 v y = ℓ then
          ∑ y' : Σ a b c, T.V a b c,
            kernelEntry (K' r) y' (y'', x' ⟨r, hrv⟩, x' ⟨_, (vert_legs r).1.trans hrv⟩,
              x' ⟨_, (vert_legs r).2.trans hrv⟩) *
            kernelEntry (K r) y (y', x ⟨r, hrv⟩, x ⟨_, (vert_legs r).1.trans hrv⟩,
              x ⟨_, (vert_legs r).2.trans hrv⟩)
        else 0 := by
  classical
  simp only [rootTensor_eq hΓ hrv hr]
  -- the middle configuration is that of the middle state
  have h₁ : ∀ (s : (Σ a b c, T.V a b c) → (Σ a b c, T.V a b c) → ℂ)
      (φ : T.LocalConfig Γ v → ℂ),
      ∑ ℓ', (∑ y'', ∑ y₁, if stateConfig Γ b.1 v y'' = ℓ'' ∧ stateConfig Γ b.1 v y₁ = ℓ'
          then s y'' y₁ else 0) * φ ℓ' =
        ∑ y'', ∑ y₁, if stateConfig Γ b.1 v y'' = ℓ'' then
          s y'' y₁ * φ (stateConfig Γ b.1 v y₁) else 0 := by
    intro s φ
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y'' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    rw [Finset.sum_eq_single (stateConfig Γ b.1 v y₁)
      (fun ℓ' _ h => mul_eq_zero_of_left (if_neg fun e => h e.2.symm) _) (by simp)]
    simp only [and_true, ite_mul, zero_mul]
  have h₂ : ∀ (t : (Σ a b c, T.V a b c) → (Σ a b c, T.V a b c) → ℂ) (y₁ : Σ a b c, T.V a b c),
      (∑ y', ∑ y, if stateConfig Γ b.1 v y' = stateConfig Γ b.1 v y₁ ∧
          stateConfig Γ b.1 v y = ℓ then t y' y else 0) =
        ∑ y, if stateConfig Γ b.1 v y = ℓ then t y₁ y else 0 := by
    intro t y₁
    rw [Finset.sum_eq_single y₁ (fun y' _ h => Finset.sum_eq_zero fun y _ =>
      if_neg fun e => h (stateConfig_injective b.2 hΓ v e.1)) (by simp)]
    simp only [true_and]
  rw [h₁]
  refine Finset.sum_congr rfl fun y'' _ => ?_
  simp only [h₂, Finset.mul_sum]
  by_cases hy'' : stateConfig Γ b.1 v y'' = ℓ''
  · simp only [hy'', if_true, true_and]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : stateConfig Γ b.1 v y = ℓ
    · simp only [hy, if_true]
    · simp only [hy, if_false, mul_zero, Finset.sum_const_zero]
  · simp [hy'']

/-- Middle configurations that disagree along an edge do not contribute. -/
theorem bundleLink_mul_rootTensor_eq_zero {X Y : E → T.Obj} {K' : BundleKernels Γ b X}
    {K : BundleKernels Γ b Y} {c'' c : (x : E ⊕ V) → T.SiteBasis Γ x}
    {J : ∀ d, Junction T (X (Γ.edge d))} {J' : ∀ d, Junction T (Y (Γ.edge d))}
    {ℓ : ∀ v, T.LocalConfig Γ v}
    (hd : ∃ d, (ℓ (Γ.vert (b.1 (Γ.edge d)))).1 ⟨b.1 (Γ.edge d), rfl⟩ ≠
      (ℓ (Γ.vert d)).1 ⟨d, rfl⟩) :
    ((∏ e, bundleLink Γ b X e (J (b.1 e)) (J (Γ.flip (b.1 e)))) *
      ∏ e, bundleLink Γ b Y e (J' (b.1 e)) (J' (Γ.flip (b.1 e)))) *
      ∏ v, rootTensor (Z := fun d => X (Γ.edge d)) v K' (localConfig Γ b.1 c'' v) (ℓ v)
          (fun d => J d.1) *
        rootTensor (Z := fun d => Y (Γ.edge d)) v K (ℓ v) (localConfig Γ b.1 c v)
          (fun d => J' d.1) = 0 := by
  classical
  obtain ⟨d, hd⟩ := hd
  by_contra h
  have hlab : ∀ d, (ℓ (Γ.vert d)).1 ⟨d, rfl⟩ = (J d).2.1 := fun d =>
    (labels_of_rootTensor_ne_zero hΓ (left_ne_zero_of_mul (Finset.prod_ne_zero_iff.1
      (right_ne_zero_of_mul h) _ (Finset.mem_univ (Γ.vert d)))) ⟨d, rfl⟩).2
  have hl := (labels_of_bundleLink_ne_zero (Finset.prod_ne_zero_iff.1
    (left_ne_zero_of_mul (left_ne_zero_of_mul h)) _ (Finset.mem_univ (Γ.edge d)))).2
  refine hd ((hlab _).trans ?_)
  rw [hlab d]
  by_cases ho : b.1 (Γ.edge d) = d
  · exact congrArg (fun d => (J d).2.1) ho
  · refine hl.trans (congrArg (fun d => (J d).2.1) ?_)
    rw [b.2.dir_edge_eq_flip ho, Γ.flip_flip]

/-- **Two layers are one.** The product of two network operators is the network operator of the
products of their bundles, with the composites of their kernels. -/
theorem networkOperator_mul (X Y : E → T.Obj) (K' : BundleKernels Γ b X)
    (K : BundleKernels Γ b Y) :
    networkOperator Γ b X K' * networkOperator Γ b Y K =
      networkOperator Γ b (fun e => X e ⊗ Y e)
        fun r => composeKernel (decide (b.1 (Γ.edge r) = r)) (K' r) (K r) := by
  classical
  unfold networkOperator linkedOperator
  rw [← map_mul]
  congr 1
  ext c'' c
  simp only [Matrix.of_apply, Matrix.mul_apply, rootFactor_eq_rootTensor hΓ]
  refine Eq.symm ((contraction_gauge
    (β := fun d => Junction T (X (Γ.edge d) ⊗ Y (Γ.edge d)))
    (β' := fun d => Junction T (X (Γ.edge d)) × Junction T (Y (Γ.edge d)))
    (f := fun v j => rootTensor (Z := fun d => X (Γ.edge d) ⊗ Y (Γ.edge d)) v
      (fun r => composeKernel (decide (b.1 (Γ.edge r) = r)) (K' r) (K r))
      (localConfig Γ b.1 c'' v) (localConfig Γ b.1 c v) j)
    (f' := fun v x => ∑ ℓ', rootTensor (Z := fun d => X (Γ.edge d)) v K'
      (localConfig Γ b.1 c'' v) ℓ' (fun d => (x d).1) *
        rootTensor (Z := fun d => Y (Γ.edge d)) v K ℓ' (localConfig Γ b.1 c v) fun d => (x d).2)
    (N := fun d p k => pairGauge (decide (b.1 (Γ.edge d) = d)) k p)
    (H := bundleLink Γ b fun e => X e ⊗ Y e) _ (fun v j => ?_) fun _ _ _ => rfl).trans ?_)
  · -- two layers at one vertex
    obtain ⟨r, ⟨hrv, hr⟩, -⟩ := b.2.existsUnique_isRoot hΓ v
    obtain ⟨ho₁, ho₂⟩ := decide_edge_legs hr
    simp only [sum_rootTensor_mul_rootTensor hΓ hrv hr]
    rw [rootTensor_eq hΓ hrv hr]
    simp only [Finset.mul_sum]
    refine Eq.symm (Finset.sum_comm.trans (Finset.sum_congr rfl fun y'' _ => ?_))
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun y _ => ?_)
    split_ifs
    · subst hrv
      rw [kernelEntry_composeKernel]
      refine (sum_dartsAt (β := fun d => Junction T (X (Γ.edge d)) × Junction T (Y (Γ.edge d)))
        hΓ rfl hr (fun p p₁ p₂ => ∑ y', kernelEntry (K' r) y' (y'', p.1, p₁.1, p₂.1) *
          kernelEntry (K r) y (y', p.2, p₁.2, p₂.2))
        fun d p => pairGauge (decide (b.1 (Γ.edge d.1) = d.1)) (j d) p).trans ?_
      simp only [ho₁, ho₂, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
      refine Eq.trans ?_ (Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun jr _ =>
        Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ =>
          Finset.sum_congr rfl fun jr' _ => Finset.sum_congr rfl fun j₁' _ =>
            Finset.sum_congr rfl fun j₂' _ => (mul_assoc _ _ _).symm)
      simp only [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv
        { toFun := fun q => (q.2.2.2.2.2.2, q.2.1, q.2.2.2.1, q.2.2.2.2.2.1, q.1, q.2.2.1,
            q.2.2.2.2.1)
          invFun := fun q => (q.2.2.2.2.1, q.2.1, q.2.2.2.2.2.1, q.2.2.1, q.2.2.2.2.2.2, q.2.2.2.1,
            q.1)
          left_inv := fun q => rfl
          right_inv := fun q => rfl } _ _ fun q => ?_
      simp only [Equiv.coe_fn_mk]
    · simp
  · -- the middle configurations agree along the edges
    have hlink : ∀ P : ∀ d, Junction T (X (Γ.edge d)) × Junction T (Y (Γ.edge d)),
        (∏ v, ∑ ℓ', rootTensor (Z := fun d => X (Γ.edge d)) v K' (localConfig Γ b.1 c'' v) ℓ'
          (fun d => (P d.1).1) * rootTensor (Z := fun d => Y (Γ.edge d)) v K ℓ'
            (localConfig Γ b.1 c v) fun d => (P d.1).2) ≠ 0 →
        ∀ d, (P d).1.2.1 = (P d).2.1 := by
      intro P hP d
      obtain ⟨ℓ', -, h⟩ :=
        Finset.exists_ne_zero_of_sum_ne_zero (Finset.prod_ne_zero_iff.1 hP _ (Finset.mem_univ
          (Γ.vert d)))
      exact ((labels_of_rootTensor_ne_zero hΓ (left_ne_zero_of_mul h) ⟨d, rfl⟩).2.symm.trans
        (labels_of_rootTensor_ne_zero hΓ (right_ne_zero_of_mul h) ⟨d, rfl⟩).1)
    have hsplit : ∀ Φ : (∀ d, Junction T (X (Γ.edge d)) × Junction T (Y (Γ.edge d))) → ℂ,
        ∑ P, Φ P = ∑ J : ∀ d, Junction T (X (Γ.edge d)), ∑ J' : ∀ d, Junction T (Y (Γ.edge d)),
          Φ fun d => (J d, J' d) := by
      intro Φ
      rw [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow D _ _) _ _ fun P => rfl
    rw [hsplit]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Eq.symm (Finset.sum_comm.trans (((Finset.sum_congr rfl fun J' _ =>
      Finset.sum_comm).trans Finset.sum_comm).trans
        (Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun J' _ => ?_)))
    refine Eq.trans ?_ ((sum_config_eq_sum_localConfig b.2 T.dual_dual
      (fun ℓ => ((∏ e, bundleLink Γ b X e (J (b.1 e)) (J (Γ.flip (b.1 e)))) *
          ∏ e, bundleLink Γ b Y e (J' (b.1 e)) (J' (Γ.flip (b.1 e)))) *
          ∏ v, rootTensor (Z := fun d => X (Γ.edge d)) v K' (localConfig Γ b.1 c'' v) (ℓ v)
              (fun d => J d.1) *
            rootTensor (Z := fun d => Y (Γ.edge d)) v K (ℓ v) (localConfig Γ b.1 c v)
              (fun d => J' d.1)) fun ℓ hd => bundleLink_mul_rootTensor_eq_zero hΓ hd).trans ?_)
    · refine Finset.sum_congr rfl fun c' _ => ?_
      rw [Finset.prod_mul_distrib]
      ring
    rw [← Finset.mul_sum, ← Fintype.prod_sum fun v ℓ' =>
      rootTensor (Z := fun d => X (Γ.edge d)) v K' (localConfig Γ b.1 c'' v) ℓ' (fun d => J d.1) *
        rootTensor (Z := fun d => Y (Γ.edge d)) v K ℓ' (localConfig Γ b.1 c v) (fun d => J' d.1)]
    rw [← Finset.prod_mul_distrib]
    by_cases h0 : (∏ v, ∑ ℓ', rootTensor (Z := fun d => X (Γ.edge d)) v K'
        (localConfig Γ b.1 c'' v) ℓ' (fun d => J d.1) * rootTensor (Z := fun d => Y (Γ.edge d)) v
          K ℓ' (localConfig Γ b.1 c v) fun d => J' d.1) = 0
    · rw [h0, mul_zero, mul_zero]
    refine congrArg (· * _) (Finset.prod_congr rfl fun e _ => ?_)
    have hc := hlink (fun d => (J d, J' d)) h0
    have ht : decide (b.1 (Γ.edge (b.1 e)) = b.1 e) = true := by simp [b.2.1 e]
    have hh : decide (b.1 (Γ.edge (Γ.flip (b.1 e))) = Γ.flip (b.1 e)) = false := by
      simp [Γ.edge_flip_apply, b.2.1 e, (Γ.flip_ne _).symm]
    simp only [ht, hh]
    exact (sum_pairGauge_mul_pairGauge_edge (X := X) (Y := Y) (Γ.edge_flip_apply _).symm
      (hc (b.1 e)) (hc (Γ.flip (b.1 e)))).symm

end LatticeConjectures
