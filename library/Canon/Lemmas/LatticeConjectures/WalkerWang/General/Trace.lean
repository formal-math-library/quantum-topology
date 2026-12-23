import Canon.Lemmas.LatticeConjectures.Modular.QTrace
import Canon.Lemmas.LatticeConjectures.Modular.RingBasis
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.Product

/-!
# The trace of a network operator

The trace of a network operator sums a junction on each edge, with equal old and new labels, and
at each vertex the diagonal entries of the kernel. If on each edge orthogonal families of morphisms
`R σ a : a ⟶ X e ⊗ a` are as many as the junctions of this kind, the sum over the junctions becomes
a sum over one family for each edge, weighted by the inverses of the norms, of a product over the
vertices. The value of a vertex is then a weighted sum over the labels of its legs of the quantum
trace of the vertex family between the families on its edges.

## Main definitions

* `LatticeConjectures.familyEntry`: the weighted entry of a family at one end of its edge.
* `LatticeConjectures.vertexTrace`: the value of a vertex.

## Main results

* `LatticeConjectures.trace_networkOperator_eq_contraction`: the trace as a contraction.
* `LatticeConjectures.trace_networkOperator`: the trace as a sum over families.
* `LatticeConjectures.vertexTrace_split`, `LatticeConjectures.vertexTrace_fuse`: the value of a
  vertex as a sum of quantum traces.
-/

open CategoryTheory MonoidalCategory FusionTheory CombinatorialMapB
open LatticeConjectures.Modular

universe u

namespace LatticeConjectures

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {Zr Z₁ Z₂ Z : T.Obj}

/-- The entry of a family at a junction, times the dimension of its old label; conjugate at the
tail of the edge (`out`). It vanishes unless the new label is the old one. -/
noncomputable def familyEntry (out : Bool) (R : ∀ a, simpleObj T a ⟶ Z ⊗ simpleObj T a)
    (j : Junction T Z) : ℂ :=
  (T.qdim j.2.1 : ℂ) *
    bif out then star (∑ i, R j.2.1 j.1 i j.2.2) else ∑ i, R j.2.1 j.1 i j.2.2

/-- The entry of a family at a junction between equal labels. -/
theorem familyEntry_mk (out : Bool) (R : ∀ a, simpleObj T a ⟶ Z ⊗ simpleObj T a) {a : M}
    (φ : (Z ⊗ simpleObj T a).carrier a) :
    familyEntry out R ⟨a, a, φ⟩ = (T.qdim a : ℂ) *
      bif out then star (R a a (gen T a) φ) else R a a (gen T a) φ := by
  have h : ∑ i, R a a i φ = R a a (gen T a) φ :=
    Fintype.sum_eq_single (gen T a) fun i hi => absurd (by obtain ⟨⟨⟩, _⟩ := i; rfl) hi
  simp only [familyEntry, h]

/-- The entry at the tail is the conjugate of that at the head. -/
theorem familyEntry_not (out : Bool) (R : ∀ a, simpleObj T a ⟶ Z ⊗ simpleObj T a)
    (j : Junction T Z) : familyEntry (!out) R j = star (familyEntry out R j) := by
  cases out <;> simp [familyEntry, Complex.conj_ofReal]

/-- At one edge the weighted entries of orthogonal families resolve the junctions between equal
labels. -/
theorem sum_inv_mul_familyEntry {σ : Type*} [Fintype σ] [DecidableEq σ]
    (R : σ → ∀ a, simpleObj T a ⟶ Z ⊗ simpleObj T a) (N : σ → ℂ) (hN : ∀ s, N s ≠ 0)
    (hcard : Fintype.card σ = ∑ a, Fintype.card ((Z ⊗ simpleObj T a).carrier a))
    (horth : ∀ s t, ∑ a, ((T.qdim a : ℂ) * (T.qdim a : ℂ)) *
      (R s a ≫ adjointHom (R t a)) a (gen T a) (gen T a) = if s = t then N s else 0)
    {j j' : Junction T Z} (hj : j.1 = j.2.1) (hj' : j'.1 = j'.2.1) :
    ∑ s, (N s)⁻¹ * (familyEntry true (R s) j * familyEntry false (R s) j') =
      if j = j' then 1 else 0 := by
  classical
  obtain ⟨a', a, φ⟩ := j
  obtain ⟨b', c, φ'⟩ := j'
  dsimp only at hj hj'
  subst hj hj'
  let U : σ → (Σ a, (Z ⊗ simpleObj T a).carrier a) → ℂ :=
    fun s x => (T.qdim x.1 : ℂ) * R s x.1 x.1 (gen T x.1) x.2
  have h := sum_mul_eq_sum_mul_of_orthogonal (hcard.trans Fintype.card_sigma.symm) U N hN
    (fun s t => by
      rw [← horth, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [comp_adjointHom_apply_gen, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [U, star_mul', Complex.star_def, Complex.conj_ofReal]
      ring)
    (Pi.single ⟨a', φ⟩ 1) (Pi.single ⟨b', φ'⟩ 1)
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at h
  refine Eq.trans ?_ (h.symm.trans (if_congr ?_ rfl rfl))
  · refine Finset.sum_congr rfl fun s _ => ?_
    simp only [familyEntry_mk, cond_true, cond_false, U, star_mul', Complex.star_def,
      Complex.conj_ofReal]
    ring
  · constructor <;> intro e <;> cases e <;> rfl

/-- The diagonal entries of the kernel of a vertex between families on its three edges. -/
theorem sum_familyEntry_mul_kernelEntry (ν : SplitFamily Zr Z₁ Z₂) (Rr : ∀ A : T.Obj, A ⟶ Zr ⊗ A)
    (hRr : ∀ {A A' : T.Obj} (f : A ⟶ A'), f ≫ Rr A' = Rr A ≫ Zr ◁ f)
    (R₁ : ∀ a, simpleObj T a ⟶ Z₁ ⊗ simpleObj T a)
    (R₂ : ∀ a, simpleObj T a ⟶ Z₂ ⊗ simpleObj T a) :
    ∑ jr, ∑ j₁, ∑ j₂, familyEntry false (fun a => Rr (simpleObj T a)) jr *
        familyEntry true R₁ j₁ * familyEntry true R₂ j₂ *
          ∑ y, kernelEntry ν.kernel y (y, jr, j₁, j₂) =
      ∑ a, ∑ a', (T.qdim a : ℂ) * T.qdim a' * qtrace (Rr (simpleObj T a ⊗ simpleObj T a') ≫
        ν.app (simpleObj T a) (simpleObj T a') ≫ (adjointHom (R₁ a) ⊗ₘ adjointHom (R₂ a'))) := by
  classical
  let G : (Σ a b c, T.V a b c) × Junction T Zr × Junction T Z₁ × Junction T Z₂ → ℂ := fun z =>
    familyEntry false (fun a => Rr (simpleObj T a)) z.2.1 * familyEntry true R₁ z.2.2.1 *
      familyEntry true R₂ z.2.2.2
  have hG : ∀ y : Σ a b c, T.V a b c,
      ∑ z, (if z.1 = y then G z else 0) * kernelEntry ν.kernel y z =
        ∑ jr, ∑ j₁, ∑ j₂, G (y, jr, j₁, j₂) * kernelEntry ν.kernel y (y, jr, j₁, j₂) := by
    intro y
    simp only [Fintype.sum_prod_type]
    rw [Fintype.sum_eq_single y fun x hx => by simp [hx]]
    simp
  calc _ = ∑ y, ∑ z, (if z.1 = y then G z else 0) * kernelEntry ν.kernel y z := by
        simp only [hG, Finset.mul_sum]
        symm
        refine Finset.sum_comm.trans (Finset.sum_congr rfl fun jr _ => ?_)
        refine Finset.sum_comm.trans (Finset.sum_congr rfl fun j₁ _ => ?_)
        exact Finset.sum_comm
    _ = ∑ a, ∑ a', ∑ c, ∑ ψ : T.V a a' c, (T.qdim a : ℂ) * T.qdim a' *
          qtrace (splitting ψ ≫ (Rr (simpleObj T a ⊗ simpleObj T a') ≫
            ν.app (simpleObj T a) (simpleObj T a') ≫ (adjointHom (R₁ a) ⊗ₘ adjointHom (R₂ a'))) ≫
              adjointHom (splitting ψ)) := by
        simp only [sum_mul_kernelEntry, Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun ψ _ => ?_
        -- the new state is the old one
        have hT : adjointHom (R₁ a ⊗ₘ R₂ a') = (adjointHom (R₁ a) ⊗ₘ adjointHom (R₂ a')) :=
          adjointHom_tensorMap _ _
        have hq : qtrace (splitting ψ ≫ (Rr (simpleObj T a ⊗ simpleObj T a') ≫
            ν.app (simpleObj T a) (simpleObj T a') ≫ (adjointHom (R₁ a) ⊗ₘ adjointHom (R₂ a'))) ≫
              adjointHom (splitting ψ)) = (T.qdim c : ℂ) * ∑ col,
            (Rr (simpleObj T c) ≫ Zr ◁ splitting ψ ≫ ν.app (simpleObj T a) (simpleObj T a'))
                c (gen T c) col *
              star ((splitting ψ ≫ (R₁ a ⊗ₘ R₂ a')) c (gen T c) col) := by
          rw [← comp_adjointHom_apply_gen, ← qtrace_simpleObj, adjointHom_comp, hT]
          simp only [Category.assoc]
          rw [← Category.assoc (splitting ψ), hRr, Category.assoc]
        rw [hq]
        rw [Finset.sum_eq_single c]
        · refine (Fintype.sum_prod_type _).trans (Finset.sum_comm.trans ?_)
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun col _ => ?_
          obtain ⟨⟨k, k'⟩, ⟨l₁, l₂⟩, ψ'⟩ := col
          refine Eq.trans ?_ (Eq.symm (congrArg (fun w => (T.qdim a : ℂ) * T.qdim a' *
            ((T.qdim c : ℂ) * w)) (congrArg (· * star _) Matrix.mul_apply)))
          by_cases hl : (a, a') = (k, k')
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hl
            by_cases hψ : ψ = ψ'
            · subst hψ
              rw [splitting_tensorHom_apply_self ψ (R₁ a) (R₂ a') l₁ l₂ ψ, if_pos rfl,
                Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun kr _ => ?_
              simp only [kernelTarget, G, familyEntry_mk, cond_true, cond_false, if_true,
                SplitFamily.kernel, star_mul']
              ring
            · rw [splitting_tensorHom_apply_self ψ (R₁ a) (R₂ a') l₁ l₂ ψ', if_neg hψ]
              simp [kernelTarget, Ne.symm hψ]
          · rw [splitting_tensorHom_apply_ne hl ψ (R₁ a) (R₂ a') l₁ l₂ ψ']
            simp only [star_zero, mul_zero]
            refine Finset.sum_eq_zero fun kr _ => mul_eq_zero_of_left (if_neg fun e => hl ?_) _
            simp only [kernelTarget, Sigma.mk.inj_iff] at e
            obtain ⟨rfl, e⟩ := e
            obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e)
            rfl
        · intro u _ hu
          refine Finset.sum_eq_zero fun w _ => mul_eq_zero_of_left (if_neg fun e => hu ?_) _
          exact congrArg (fun y => y.2.2.1) e
        · simp
    _ = _ := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
        simp only [← Finset.mul_sum, qtrace_comp_comm (splitting _), ← qtrace_sum, Category.assoc,
          ← Preadditive.comp_sum, sum_adjointHom_splitting_comp, Category.comp_id]

/-- The same at a fusion vertex. -/
theorem sum_familyEntry_mul_kernelEntry_fuse (ν : FuseFamily Zr Z₁ Z₂)
    (Rr : ∀ A : T.Obj, A ⟶ Zr ⊗ A)
    (hRr : ∀ {A A' : T.Obj} (f : A ⟶ A'), f ≫ Rr A' = Rr A ≫ Zr ◁ f)
    (R₁ : ∀ a, simpleObj T a ⟶ Z₁ ⊗ simpleObj T a)
    (R₂ : ∀ a, simpleObj T a ⟶ Z₂ ⊗ simpleObj T a) :
    ∑ jr, ∑ j₁, ∑ j₂, familyEntry true (fun a => Rr (simpleObj T a)) jr *
        familyEntry false R₁ j₁ * familyEntry false R₂ j₂ *
          ∑ y, kernelEntry ν.kernel y (y, jr, j₁, j₂) =
      ∑ a, ∑ a', (T.qdim a : ℂ) * T.qdim a' * qtrace ((R₁ a ⊗ₘ R₂ a') ≫
        ν.app (simpleObj T a) (simpleObj T a') ≫
          adjointHom (Rr (simpleObj T a ⊗ simpleObj T a'))) := by
  have hk : ∀ y z, kernelEntry ν.kernel y z = star (kernelEntry ν.adjoint.kernel y z) := by
    intro y z
    simp only [kernelEntry, star_sum, apply_ite star, star_zero, ← ν.kernel_eq_star]
  have hT : ∀ {P Q P' Q' : T.Obj} (k : P ⟶ Q) (l : P' ⟶ Q'),
      adjointHom (k ⊗ₘ l) = adjointHom k ⊗ₘ adjointHom l := adjointHom_tensorMap
  have h := congrArg star (sum_familyEntry_mul_kernelEntry ν.adjoint Rr hRr R₁ R₂)
  simp only [star_sum, star_mul', ← hk, ← familyEntry_not, Bool.not_true, Bool.not_false] at h
  refine h.trans (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_)
  rw [← qtrace_adjointHom]
  simp only [adjointHom_comp, hT, adjointHom_adjointHom, FuseFamily.adjoint, Category.assoc,
    Complex.star_def, Complex.conj_ofReal]

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] {Γ : CombinatorialMapB D V E F}
  {b : {dir : E → D // Γ.IsBranching dir}} {X : E → T.Obj}

/-- The value of a vertex: the entries of the families at its darts against the diagonal entries
of its kernel. -/
noncomputable def vertexTrace (v : V) (K : BundleKernels Γ b X)
    (R : ∀ d : D, ∀ a, simpleObj T a ⟶ X (Γ.edge d) ⊗ simpleObj T a) : ℂ :=
  ∑ x : ∀ d : {d // Γ.vert d = v}, Junction T (X (Γ.edge d.1)),
    (∏ d, familyEntry (decide (b.1 (Γ.edge d.1) = d.1)) (R d.1) (x d)) *
      ∑ ℓ, rootTensor (Z := fun d => X (Γ.edge d)) v K ℓ ℓ x

variable (hΓ : Γ.IsTrivalent)
include hΓ

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The diagonal of the tensor of a vertex is that of its kernel. -/
theorem sum_rootTensor_diag {Z : D → T.Obj} {v : V} {r : D} (hrv : Γ.vert r = v)
    (hr : Γ.IsRoot b.1 r)
    (K : ∀ r, VertexKernel T (Z r) (Z (Γ.firstLeg b.1 r)) (Z (Γ.secondLeg b.1 r)))
    (x : ∀ d : {d // Γ.vert d = v}, Junction T (Z d.1)) :
    ∑ ℓ, rootTensor v K ℓ ℓ x = ∑ y, kernelEntry (K r) y (y, x ⟨r, hrv⟩,
      x ⟨_, (vert_legs r).1.trans hrv⟩, x ⟨_, (vert_legs r).2.trans hrv⟩) := by
  classical
  simp only [rootTensor_eq hΓ hrv hr]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [Finset.sum_eq_single (stateConfig Γ b.1 v y')]
  · rw [Finset.sum_eq_single y' (fun y _ hy => if_neg fun e =>
      hy (stateConfig_injective b.2 hΓ v e.2)) (by simp), if_pos ⟨rfl, rfl⟩]
  · exact fun ℓ _ hℓ => Finset.sum_eq_zero fun y _ => if_neg fun e => hℓ e.1.symm
  · simp

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The value of a vertex at its root. -/
theorem vertexTrace_eq {v : V} {r : D} (hrv : Γ.vert r = v) (hr : Γ.IsRoot b.1 r)
    (K : BundleKernels Γ b X)
    (R : ∀ d : D, ∀ a, simpleObj T a ⟶ X (Γ.edge d) ⊗ simpleObj T a) :
    vertexTrace v K R = ∑ jr, ∑ j₁, ∑ j₂,
      familyEntry (decide (b.1 (Γ.edge r) = r)) (R r) jr *
        familyEntry (!decide (b.1 (Γ.edge r) = r)) (R _) j₁ *
        familyEntry (!decide (b.1 (Γ.edge r) = r)) (R _) j₂ *
          ∑ y, kernelEntry (K r) y (y, jr, j₁, j₂) := by
  obtain ⟨ho₁, ho₂⟩ := decide_edge_legs hr
  subst hrv
  rw [vertexTrace]
  simp only [sum_rootTensor_diag hΓ rfl hr]
  refine (sum_dartsAt (β := fun d => Junction T (X (Γ.edge d))) hΓ rfl hr
    (fun jr j₁ j₂ => ∑ y, kernelEntry (K r) y (y, jr, j₁, j₂))
    fun d x => familyEntry (decide (b.1 (Γ.edge d.1) = d.1)) (R d.1) x).trans ?_
  simp only [ho₁, ho₂]

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- **A splitting vertex.** Its value is the sum over the labels of the legs of the quantum trace
of the family of the root, the vertex, and the adjoint families of the legs. -/
theorem vertexTrace_split {v : V} {r : D} (hrv : Γ.vert r = v) (hr : Γ.IsRoot b.1 r)
    (ho : b.1 (Γ.edge r) ≠ r) {K : BundleKernels Γ b X}
    {R : ∀ d : D, ∀ a, simpleObj T a ⟶ X (Γ.edge d) ⊗ simpleObj T a}
    {ν : SplitFamily (X (Γ.edge r)) (X (Γ.edge (Γ.firstLeg b.1 r)))
      (X (Γ.edge (Γ.secondLeg b.1 r)))} (hK : K r = ν.kernel)
    (Rr : ∀ A : T.Obj, A ⟶ X (Γ.edge r) ⊗ A) (hR : ∀ a, R r a = Rr (simpleObj T a))
    (hRr : ∀ {A A' : T.Obj} (f : A ⟶ A'), f ≫ Rr A' = Rr A ≫ X (Γ.edge r) ◁ f) :
    vertexTrace v K R = ∑ a, ∑ a', (T.qdim a : ℂ) * T.qdim a' *
      qtrace (Rr (simpleObj T a ⊗ simpleObj T a') ≫ ν.app (simpleObj T a) (simpleObj T a') ≫
        (adjointHom (R (Γ.firstLeg b.1 r) a) ⊗ₘ adjointHom (R (Γ.secondLeg b.1 r) a'))) := by
  rw [vertexTrace_eq hΓ hrv hr, hK, decide_eq_false ho, funext hR]
  exact sum_familyEntry_mul_kernelEntry ν Rr hRr _ _

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- **A fusion vertex.** Its value is the sum over the labels of the legs of the quantum trace of
the families of the legs, the vertex, and the adjoint family of the root. -/
theorem vertexTrace_fuse {v : V} {r : D} (hrv : Γ.vert r = v) (hr : Γ.IsRoot b.1 r)
    (ho : b.1 (Γ.edge r) = r) {K : BundleKernels Γ b X}
    {R : ∀ d : D, ∀ a, simpleObj T a ⟶ X (Γ.edge d) ⊗ simpleObj T a}
    {ν : FuseFamily (X (Γ.edge r)) (X (Γ.edge (Γ.firstLeg b.1 r)))
      (X (Γ.edge (Γ.secondLeg b.1 r)))} (hK : K r = ν.kernel)
    (Rr : ∀ A : T.Obj, A ⟶ X (Γ.edge r) ⊗ A) (hR : ∀ a, R r a = Rr (simpleObj T a))
    (hRr : ∀ {A A' : T.Obj} (f : A ⟶ A'), f ≫ Rr A' = Rr A ≫ X (Γ.edge r) ◁ f) :
    vertexTrace v K R = ∑ a, ∑ a', (T.qdim a : ℂ) * T.qdim a' *
      qtrace ((R (Γ.firstLeg b.1 r) a ⊗ₘ R (Γ.secondLeg b.1 r) a') ≫
        ν.app (simpleObj T a) (simpleObj T a') ≫
          adjointHom (Rr (simpleObj T a ⊗ simpleObj T a'))) := by
  rw [vertexTrace_eq hΓ hrv hr, hK, decide_eq_true ho, funext hR]
  exact sum_familyEntry_mul_kernelEntry_fuse ν Rr hRr _ _

/-- **The trace as a contraction.** The trace of a network operator contracts the diagonals of the
tensors of the vertices along the edges. -/
theorem trace_networkOperator_eq_contraction (K : BundleKernels Γ b X) :
    LinearMap.trace ℂ _ (networkOperator Γ b X K).toLinearMap =
      ∑ J : ∀ d, Junction T (X (Γ.edge d)),
        (∏ e, bundleLink Γ b X e (J (b.1 e)) (J (Γ.flip (b.1 e)))) *
          ∏ v, ∑ ℓ, rootTensor (Z := fun d => X (Γ.edge d)) v K ℓ ℓ fun d => J d.1 := by
  classical
  rw [networkOperator, linkedOperator, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
    Matrix.toEuclideanLin, Matrix.toLpLin_eq_toLin, Matrix.trace_toLin_eq]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, rootFactor_eq_rootTensor hΓ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  refine (sum_config_eq_sum_localConfig b.2 T.dual_dual
    (fun ℓ => (∏ e, bundleLink Γ b X e (J (b.1 e)) (J (Γ.flip (b.1 e)))) *
      ∏ v, rootTensor (Z := fun d => X (Γ.edge d)) v K (ℓ v) (ℓ v) fun d => J d.1) ?_).trans ?_
  · rintro ℓ ⟨d, hd⟩
    by_contra h
    have hlab : ∀ d, (ℓ (Γ.vert d)).1 ⟨d, rfl⟩ = (J d).2.1 := fun d =>
      (labels_of_rootTensor_ne_zero hΓ (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h) _
        (Finset.mem_univ (Γ.vert d))) ⟨d, rfl⟩).2
    refine hd ((hlab _).trans ?_)
    rw [hlab d]
    by_cases ho : b.1 (Γ.edge d) = d
    · exact congrArg (fun d => (J d).2.1) ho
    · refine ((labels_of_bundleLink_ne_zero (Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul h)
        _ (Finset.mem_univ (Γ.edge d)))).2).trans (congrArg (fun d => (J d).2.1) ?_)
      rw [b.2.dir_edge_eq_flip ho, Γ.flip_flip]
  · rw [← Finset.mul_sum, Fintype.prod_sum]

/-- **The trace of a network operator.** With orthogonal families on each edge, as many as the
junctions between equal labels, the trace is the sum over a family on each edge of the product of
the inverse norms and of the values of the vertices. -/
theorem trace_networkOperator (K : BundleKernels Γ b X) {S : E → Type*} [∀ e, Fintype (S e)]
    [∀ e, DecidableEq (S e)] (R : ∀ e, S e → ∀ a, simpleObj T a ⟶ X e ⊗ simpleObj T a)
    (N : ∀ e, S e → ℂ) (hN : ∀ e s, N e s ≠ 0)
    (hcard : ∀ e, Fintype.card (S e) = ∑ a, Fintype.card ((X e ⊗ simpleObj T a).carrier a))
    (horth : ∀ e s t, ∑ a, ((T.qdim a : ℂ) * (T.qdim a : ℂ)) *
      (R e s a ≫ adjointHom (R e t a)) a (gen T a) (gen T a) = if s = t then N e s else 0) :
    LinearMap.trace ℂ _ (networkOperator Γ b X K).toLinearMap =
      ∑ σ : ∀ e, S e, (∏ e, (N e (σ e))⁻¹) *
        ∏ v, vertexTrace v K fun d => R (Γ.edge d) (σ (Γ.edge d)) := by
  classical
  set f : ∀ v, (∀ d : {d // Γ.vert d = v}, Junction T (X (Γ.edge d.1))) → ℂ :=
    fun v x => ∑ ℓ, rootTensor (Z := fun d => X (Γ.edge d)) v K ℓ ℓ x with hf
  -- the trace as a contraction of the diagonals of the vertices
  have hdiag : LinearMap.trace ℂ _ (networkOperator Γ b X K).toLinearMap =
      ∑ J : ∀ d, Junction T (X (Γ.edge d)),
        (∏ e, bundleLink Γ b X e (J (b.1 e)) (J (Γ.flip (b.1 e)))) *
          ∏ v, f v fun d => J d.1 := trace_networkOperator_eq_contraction hΓ K
  -- the families at the two ends of each edge
  have hgauge := contraction_gauge (Γ := Γ) (b := b)
    (β := fun d => S (Γ.edge d)) (β' := fun d => Junction T (X (Γ.edge d)))
    (f := fun v s => ∑ x, (∏ d, familyEntry (decide (b.1 (Γ.edge d.1) = d.1))
      (R (Γ.edge d.1) (s d)) (x d)) * f v x)
    (f' := f) (N := fun d j s => familyEntry (decide (b.1 (Γ.edge d) = d)) (R (Γ.edge d) s) j)
    (H := fun e s s' => if (⟨_, s⟩ : Σ e, S e) = ⟨_, s'⟩ then (N _ s)⁻¹ else 0)
    _ (fun _ _ => rfl) fun _ _ _ => rfl
  rw [hdiag]
  refine Eq.trans ?_ (Eq.symm (Eq.trans ?_ hgauge))
  · -- only junctions between equal labels occur
    refine Finset.sum_congr rfl fun J _ => ?_
    by_cases h0 : (∏ v, f v fun d => J d.1) = 0
    · rw [h0, mul_zero, mul_zero]
    refine congrArg (· * _) (Finset.prod_congr rfl fun e _ => ?_)
    have hJ : ∀ d, (J d).1 = (J d).2.1 := fun d => by
      obtain ⟨ℓ, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (Finset.prod_ne_zero_iff.1 h0 _ (Finset.mem_univ (Γ.vert d)))
      obtain ⟨h₁, h₂⟩ := labels_of_rootTensor_ne_zero hΓ h ⟨d, rfl⟩
      exact h₁.symm.trans h₂
    have key : ∀ (e₁ e₂ : E), e₁ = e₂ → ∀ (j : Junction T (X e₁)) (j' : Junction T (X e₂)),
        j.1 = j.2.1 → j'.1 = j'.2.1 →
        (if (⟨e₁, j⟩ : Σ e, Junction T (X e)) = ⟨e₂, j'⟩ then (1 : ℂ) else 0) =
          ∑ s, ∑ s', (if (⟨e₁, s⟩ : Σ e, S e) = ⟨e₂, s'⟩ then (N _ s)⁻¹ else 0) *
            (familyEntry true (R e₁ s) j * familyEntry false (R e₂ s') j') := by
      rintro e₁ _ rfl j j' hj hj'
      simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      exact (sum_inv_mul_familyEntry (R e₁) (N e₁) (hN e₁) (hcard e₁) (horth e₁) hj hj').symm
    have ht : decide (b.1 (Γ.edge (b.1 e)) = b.1 e) = true := by simp [b.2.1 e]
    have hh : decide (b.1 (Γ.edge (Γ.flip (b.1 e))) = Γ.flip (b.1 e)) = false := by
      simp [Γ.edge_flip_apply, b.2.1 e, (Γ.flip_ne _).symm]
    simp only [ht, hh]
    exact key _ _ (Γ.edge_flip_apply _).symm _ _ (hJ _) (hJ _)
  · -- one family on each edge
    refine Fintype.sum_of_injective (fun σ d => σ (Γ.edge d)) (fun σ σ' h => funext fun e => ?_)
      _ _ (fun Y hY => ?_) fun σ => congrArg (· * _) (Finset.prod_congr rfl fun e _ => ?_)
    · have h' : (⟨_, σ (Γ.edge (b.1 e))⟩ : Σ e, S e) = ⟨_, σ' (Γ.edge (b.1 e))⟩ :=
        congrArg (Sigma.mk _) (congrFun h (b.1 e))
      rw [b.2.1 e] at h'
      exact eq_of_heq (Sigma.mk.inj_iff.1 h').2
    · refine mul_eq_zero_of_left (by_contra fun h => hY ?_) _
      have hY' : ∀ d, (⟨_, Y (b.1 (Γ.edge d))⟩ : Σ e, S e) = ⟨_, Y d⟩ := fun d => by
        by_cases ho : b.1 (Γ.edge d) = d
        · exact congrArg (fun d => (⟨_, Y d⟩ : Σ e, S e)) ho
        · refine (ite_ne_right_iff.1 (Finset.prod_ne_zero_iff.1 h _
            (Finset.mem_univ (Γ.edge d)))).1.trans
              (congrArg (fun d => (⟨_, Y d⟩ : Σ e, S e)) ?_)
          rw [b.2.dir_edge_eq_flip ho, Γ.flip_flip]
      refine ⟨fun e => cast (congrArg S (b.2.1 e)) (Y (b.1 e)), funext fun d => ?_⟩
      exact eq_of_heq ((cast_heq _ _).trans (Sigma.mk.inj_iff.1 (hY' d)).2)
    · have h₁ : (⟨_, σ (Γ.edge (b.1 e))⟩ : Σ e, S e) = ⟨e, σ e⟩ :=
        congrArg (fun e => (⟨e, σ e⟩ : Σ e, S e)) (b.2.1 e)
      have h₂ : (⟨_, σ (Γ.edge (Γ.flip (b.1 e)))⟩ : Σ e, S e) = ⟨e, σ e⟩ :=
        congrArg (fun e => (⟨e, σ e⟩ : Σ e, S e)) ((Γ.edge_flip_apply _).trans (b.2.1 e))
      rw [if_pos (h₁.trans h₂.symm)]
      exact congrArg (fun p : Σ e, S e => (N p.1 p.2)⁻¹) h₁.symm

end LatticeConjectures
