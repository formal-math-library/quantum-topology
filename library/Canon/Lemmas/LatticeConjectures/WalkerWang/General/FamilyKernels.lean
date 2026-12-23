import Canon.Lemmas.LatticeConjectures.Modular.GroundTrace
import Canon.Lemmas.LatticeConjectures.Modular.MirrorFamily
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.Resolution

/-!
# Networks of families with their mirrors

The kernels of a network are often those of families at the splitting roots and of their mirrors
at the fusion roots. A decomposition of the bundles by morphisms `p` and their adjoints then only
has to be checked on the families.

## Main results

* `LatticeConjectures.networkOperator_eq_sum_of_families`: decompositions and sliding.
* `LatticeConjectures.networkOperator_unit`: no strings give the projection onto the admissible
  configurations.
-/

open CategoryTheory MonoidalCategory FusionTheory CombinatorialMapB

universe u

namespace LatticeConjectures

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}
  {Zr Z₁ Z₂ Yr Y₁ Y₂ X Y : T.Obj}

/-- The matrix of an adjoint is the conjugate transpose. -/
theorem junctionMap_adjointHom (f : X ⟶ Y) (j : Junction T X) (j' : Junction T Y) :
    junctionMap (adjointHom f) j' j = star (junctionMap f j j') := by
  obtain ⟨a', a, x⟩ := j
  obtain ⟨b', b, y⟩ := j'
  by_cases h : b' = a' ∧ b = a
  · obtain ⟨rfl, rfl⟩ := h
    simp only [junctionMap_mk, ← adjointHom_whiskerRight]
    rfl
  · rw [show junctionMap f ⟨a', a, x⟩ ⟨b', b, y⟩ = 0 from dif_neg h, star_zero]
    exact dif_neg fun h' => h ⟨h'.1.symm, h'.2.symm⟩

/-- The entries of the mirror of a family are the conjugates of its entries. -/
theorem SplitFamily.kernelEntry_mirror (ν : SplitFamily Zr Z₁ Z₂) (y : Σ a b c, T.V a b c)
    (z : (Σ a b c, T.V a b c) × Junction T Zr × Junction T Z₁ × Junction T Z₂) :
    kernelEntry ν.mirror.kernel y z = star (kernelEntry ν.kernel y z) := by
  simp only [kernelEntry, SplitFamily.kernel_mirror, Matrix.map_apply, star_sum,
    apply_ite (star (R := ℂ)), star_zero]

/-- Empty strings at a splitting vertex. -/
noncomputable def unitFamily : SplitFamily (T := T) (𝟙_ T.Obj) (𝟙_ T.Obj) (𝟙_ T.Obj) where
  app A B := (λ_ (A ⊗ B)).hom ≫ ((λ_ A).inv ⊗ₘ (λ_ B).inv)
  naturality {A A' B B'} f g := by
    simp only [leftUnitor_naturality_assoc, Category.assoc, tensorHom_comp_tensorHom,
      leftUnitor_inv_naturality]

/-- The junction of empty strings at a label. -/
noncomputable def vacuumJunction (a : M) : Junction T (𝟙_ T.Obj) :=
  ⟨a, a, ⟨(T.one, a), (gen T T.one, gen T a), T.unitR a⟩⟩

/-- Empty strings have one junction at each label. -/
theorem eq_vacuumJunction (j : Junction T (𝟙_ T.Obj)) : j = vacuumJunction j.1 := by
  obtain ⟨a', a, k⟩ := j
  obtain ⟨k', rfl⟩ := (leftUnitEquiv (simpleObj T a) a').symm.surjective k
  obtain ⟨⟨⟩, h⟩ := k'
  obtain rfl : a' = a := h
  rfl

/-- The kernel of empty strings keeps the state. -/
theorem kernelEntry_unitFamily (y : Σ a b c, T.V a b c)
    (z : (Σ a b c, T.V a b c) × Junction T (𝟙_ T.Obj) × Junction T (𝟙_ T.Obj) ×
      Junction T (𝟙_ T.Obj)) :
    kernelEntry unitFamily.kernel y z = if z = (y, vacuumJunction y.2.2.1, vacuumJunction y.1,
      vacuumJunction y.2.1) then 1 else 0 := by
  obtain ⟨a, b, c, ψ⟩ := y
  let w₀ : KernelIndex (𝟙_ T.Obj) (𝟙_ T.Obj) (𝟙_ T.Obj) (⟨a, b, c, ψ⟩ : Σ a b c, T.V a b c) :=
    ⟨c, (vacuumJunction c).2.2, (a, b),
      ((vacuumJunction a).2.2, (vacuumJunction b).2.2), ψ⟩
  have hK : ∀ w : KernelIndex (𝟙_ T.Obj) (𝟙_ T.Obj) (𝟙_ T.Obj) (⟨a, b, c, ψ⟩ : Σ a b c, T.V a b c),
      unitFamily.kernel a b c ψ w.1 w.2.1 w.2.2 = if w = w₀ then 1 else 0 := by
    rintro ⟨u, kr, col⟩
    obtain ⟨k', rfl⟩ := (leftUnitEquiv (simpleObj T c) u).symm.surjective kr
    obtain ⟨⟨⟩, h⟩ := k'
    obtain rfl : u = c := h
    have h : component (vacuumJunction (T := T) u).2.2 ≫ 𝟙_ T.Obj ◁ splitting ψ ≫
        unitFamily.app (simpleObj T a) (simpleObj T b) =
        component (X := tensor (𝟙_ T.Obj ⊗ simpleObj T a) (𝟙_ T.Obj ⊗ simpleObj T b))
          ⟨(a, b), ((vacuumJunction a).2.2, (vacuumJunction b).2.2), ψ⟩ := by
      have hc : ∀ a, component (vacuumJunction (T := T) a).2.2 = (λ_ (simpleObj T a)).inv :=
        fun a => splitting_unitR a
      refine Eq.trans ?_ (component_tensor _ _ ψ).symm
      simp only [vacuumJunction] at hc ⊢
      rw [hc, hc, hc]
      simp only [unitFamily, leftUnitor_naturality_assoc, Iso.inv_hom_id_assoc]
    refine ((component_comp_apply _ _ col).symm.trans
      (congrArg (fun f => f u (gen T u) col) h)).trans ((ofRow_apply _ _ col).trans ?_)
    by_cases e : col = w₀.2.2
    · subst e
      exact (if_pos rfl).trans (if_pos rfl).symm
    · refine (if_neg e).trans (Eq.symm (if_neg fun h => e ?_))
      exact congrArg Prod.snd (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
  rw [kernelEntry, Finset.sum_eq_single w₀ (fun w _ h => by simp [hK w, h]) (by simp), hK,
      if_pos rfl]
  exact if_congr ⟨Eq.symm, Eq.symm⟩ rfl rfl

/-- The kernel of the mirror of two layers is the composite of the kernels of the mirrors. -/
theorem SplitFamily.kernel_mirror_comp (ν : SplitFamily Zr Z₁ Z₂) (μ : SplitFamily Yr Y₁ Y₂) :
    (ν.comp μ).mirror.kernel = composeKernel true ν.mirror.kernel μ.mirror.kernel := by
  rw [← FuseFamily.kernel_comp]
  funext a b c ψ u
  simp only [FuseFamily.kernel, SplitFamily.mirror_comp]

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] {Γ : CombinatorialMapB D V E F}
  {b : {dir : E → D // Γ.IsBranching dir}} (hΓ : Γ.IsTrivalent)
include hΓ

/-- **Decomposition of the bundles of families.** The bundles of `F` are decomposed by `p` and
its adjoint; the families `F'` are those of `F` with these absorbed, and the kernels are those
of the families at splitting roots and of their mirrors at fusion roots. -/
theorem networkOperator_eq_sum_of_families {X : E → T.Obj} {K : BundleKernels Γ b X}
    {ι : E → Type*} [∀ e, Fintype (ι e)] {W : ∀ e, ι e → T.Obj}
    {K' : ∀ σ : ∀ e, ι e, BundleKernels Γ b fun e => W e (σ e)}
    (F : ∀ r, SplitFamily (X (Γ.edge r)) (X (Γ.edge (Γ.firstLeg b.1 r)))
      (X (Γ.edge (Γ.secondLeg b.1 r))))
    (F' : ∀ (σ : ∀ e, ι e) r, SplitFamily (W (Γ.edge r) (σ _))
      (W (Γ.edge (Γ.firstLeg b.1 r)) (σ _)) (W (Γ.edge (Γ.secondLeg b.1 r)) (σ _)))
    (p : ∀ e k, X e ⟶ W e k) (hp : ∀ e, ∑ k, p e k ≫ adjointHom (p e k) = 𝟙 (X e))
    (hK : ∀ r, Γ.IsRoot b.1 r →
      K r = if b.1 (Γ.edge r) = r then (F r).mirror.kernel else (F r).kernel)
    (hK' : ∀ σ r, Γ.IsRoot b.1 r →
      K' σ r = if b.1 (Γ.edge r) = r then (F' σ r).mirror.kernel else (F' σ r).kernel)
    (hF : ∀ σ r, Γ.IsRoot b.1 r → ∀ A B, (F' σ r).app A B =
      adjointHom (p _ (σ (Γ.edge r))) ▷ (A ⊗ B) ≫ (F r).app A B ≫
        (p _ (σ (Γ.edge (Γ.firstLeg b.1 r))) ▷ A ⊗ₘ p _ (σ (Γ.edge (Γ.secondLeg b.1 r))) ▷ B)) :
    networkOperator Γ b X K = ∑ σ : ∀ e, ι e, networkOperator Γ b (fun e => W e (σ e)) (K' σ) := by
  classical
  refine networkOperator_eq_sum hΓ K W p (fun e k => adjointHom (p e k)) hp K'
    fun σ r hr y y' jr j₁ j₂ => ?_
  obtain ⟨ho₁, ho₂⟩ := decide_edge_legs hr
  have happ : (F' σ r).kernel = ((F r).restrict (adjointHom (p _ (σ (Γ.edge r))))
      (p _ (σ (Γ.edge (Γ.firstLeg b.1 r)))) (p _ (σ (Γ.edge (Γ.secondLeg b.1 r))))).kernel := by
    funext a b' c ψ u
    simp only [SplitFamily.kernel, hF σ r hr, SplitFamily.restrict]
  have h := SplitFamily.kernelEntry_restrict (F r) (adjointHom (p _ (σ (Γ.edge r))))
    (p _ (σ (Γ.edge (Γ.firstLeg b.1 r)))) (p _ (σ (Γ.edge (Γ.secondLeg b.1 r)))) y y' jr j₁ j₂
  rw [← happ] at h
  rw [hK' σ r hr]
  by_cases ho : b.1 (Γ.edge r) = r
  · simp only [ho, decide_true, Bool.not_true, decide_eq_false_iff_not] at ho₁ ho₂
    rw [if_pos ho, hK r hr, if_pos ho, SplitFamily.kernelEntry_mirror, h]
    simp only [dartMap, if_pos ho, if_neg ho₁, if_neg ho₂, SplitFamily.kernelEntry_mirror,
      junctionMap_adjointHom, star_sum, star_mul', star_star]
  · simp only [ho, decide_false, Bool.not_false, decide_eq_true_iff] at ho₁ ho₂
    rw [if_neg ho, hK r hr, if_neg ho, h]
    simp only [dartMap, if_neg ho, if_pos ho₁, if_pos ho₂]

/-- **No strings.** A network of empty strings is the projection onto the admissible
configurations. -/
theorem networkOperator_unit {K : BundleKernels Γ b fun _ => 𝟙_ T.Obj}
    (hK : ∀ r, Γ.IsRoot b.1 r →
      K r = if b.1 (Γ.edge r) = r then unitFamily.mirror.kernel else unitFamily.kernel) :
    (networkOperator Γ b (fun _ => 𝟙_ T.Obj) K).toLinearMap =
      Modular.admissibleProjection T b := by
  classical
  refine congrArg (fun A => (Matrix.toEuclideanCLM (𝕜 := ℂ) A).toLinearMap)
    (Matrix.ext fun c' c => ?_)
  have hentry : ∀ r, Γ.IsRoot b.1 r → ∀ y z, kernelEntry (K r) y z =
      if z = (y, vacuumJunction y.2.2.1, vacuumJunction y.1, vacuumJunction y.2.1)
        then 1 else 0 := by
    intro r hr y z
    rw [hK r hr]
    split_ifs <;> simp_all [SplitFamily.kernelEntry_mirror, kernelEntry_unitFamily]
  let J₀ : D → Junction T (𝟙_ T.Obj) := fun d =>
    vacuumJunction (T.dartLabel Γ c (b.1 (Γ.edge d)))
  -- a non-zero term has the configuration, admissible, on both sides
  have hterm : ∀ (J : D → Junction T (𝟙_ T.Obj)) (v : V),
      rootTensor (b := b) (Z := fun _ => 𝟙_ T.Obj) v K (localConfig Γ b.1 c' v)
      (localConfig Γ b.1 c v) (fun d => J d.1) ≠ 0 →
      localConfig Γ b.1 c' v = localConfig Γ b.1 c v ∧ T.IsAdmissibleAt Γ b.1 c v ∧
        ∀ d, Γ.vert d = v → J d = J₀ d := by
    intro J v h
    have hl := labels_of_rootTensor_ne_zero hΓ h
    obtain ⟨r, ⟨hrv, hr⟩, -⟩ := b.2.existsUnique_isRoot hΓ v
    rw [rootTensor_eq hΓ hrv hr] at h
    obtain ⟨y', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨y, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨⟨hc', hc⟩, h⟩ := ite_ne_right_iff.1 h
    rw [hentry r hr, ite_ne_right_iff] at h
    obtain rfl : y' = y := congrArg Prod.fst h.1
    refine ⟨hc'.symm.trans hc, (isAdmissibleAt_iff_exists_stateConfig b.2 hΓ c v).2 ⟨y', hc.symm⟩,
      fun d hd => ?_⟩
    refine (eq_vacuumJunction (J d)).trans (congrArg vacuumJunction ?_)
    rw [← (hl ⟨d, hd⟩).1, hc'.symm.trans hc]
    rfl
  simp only [Matrix.of_apply, Matrix.diagonal_apply, rootFactor_eq_rootTensor hΓ]
  by_cases h : c' = c ∧ ∀ v, T.IsAdmissibleAt Γ b.1 c v
  · obtain ⟨rfl, hadm⟩ := h
    rw [if_pos rfl, if_pos hadm, Finset.sum_eq_single J₀ (fun J _ hJ => ?_) (by simp)]
    · rw [Finset.prod_eq_one fun e _ => ?_, Finset.prod_eq_one fun v _ => ?_, one_mul]
      · obtain ⟨r, ⟨hrv, hr⟩, -⟩ := b.2.existsUnique_isRoot hΓ v
        obtain ⟨y, hy⟩ := (isAdmissibleAt_iff_exists_stateConfig b.2 hΓ c' v).1 (hadm v)
        obtain ⟨a₀, a₁, a₂⟩ := stateLabel_root b.2 hΓ hr y
        have hlab : ∀ d (hd : Γ.vert d = v), J₀ d = vacuumJunction (stateLabel Γ b.1 y d) :=
          fun d hd => congrArg vacuumJunction (congrFun (congrArg (·.1) hy) ⟨d, hd⟩)
        have hone : ∀ y', stateConfig Γ b.1 v y' = localConfig Γ b.1 c' v → y' = y := fun y' h' =>
          stateConfig_injective b.2 hΓ v (h'.trans hy)
        rw [rootTensor_eq hΓ hrv hr, Finset.sum_eq_single y (fun y' _ hne => Finset.sum_eq_zero
            fun z _ => if_neg fun h' => hne (hone y' h'.1)) (by simp),
          Finset.sum_eq_single y (fun z _ hne => if_neg fun h' => hne (hone z h'.2)) (by simp),
          if_pos ⟨hy.symm, hy.symm⟩, hentry r hr, hlab r hrv,
          hlab _ ((vert_legs r).1.trans hrv), hlab _ ((vert_legs r).2.trans hrv), a₀, a₁, a₂,
          if_pos rfl]
      · exact if_pos (congrArg (fun e' => (⟨e', vacuumJunction (T.dartLabel Γ c' (b.1 e'))⟩ :
          Σ _e : E, Junction T (𝟙_ T.Obj))) ((b.2.1 e).trans
            ((Γ.edge_flip_apply _).trans (b.2.1 e)).symm))
    · by_contra h0
      refine hJ (funext fun d => ?_)
      exact (hterm J _ (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h0) _
        (Finset.mem_univ (Γ.vert d)))).2.2 d rfl
  · have h' : (if c' = c then (if ∀ v, T.IsAdmissibleAt Γ b.1 c' v then (1 : ℂ) else 0) else 0) =
        0 := by
      split_ifs with e e'
      · exact absurd ⟨e, e ▸ e'⟩ h
      all_goals rfl
    rw [h']
    refine Finset.sum_eq_zero fun J _ => ?_
    by_contra h0
    have hv := fun v => hterm J v (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h0) v
      (Finset.mem_univ v))
    exact h ⟨localConfig_injective b.2 (funext fun v => (hv v).1), fun v => (hv v).2.1⟩

end LatticeConjectures
