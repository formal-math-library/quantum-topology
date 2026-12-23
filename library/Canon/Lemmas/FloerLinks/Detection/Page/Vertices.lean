/-
The vertices of a cube model modulo one variable with the action of another variable.
-/
import Canon.Lemmas.Dowlin.ModelPage
import Canon.Lemmas.FloerLinks.Detection.Page.CubePoint
import Canon.Lemmas.FloerLinks.Detection.UnrolledChains

/-!
# The vertices of a cube model modulo one variable

For a cube model with the variable `c` put to zero, linear maps carry the vectors over each state
to the reduced Khovanov chains at that state: on cycles they are onto, their kernel is that of
the boundaries, they carry the edges to the differential and the multiplication by a variable to
the action of its arc.

## Main results

* `FloerLinks.Detection.exists_vertexPage`: the maps.
-/

namespace FloerLinks.Detection

open MvPolynomial KhovanovB Diagram Matrix Dowlin Function

variable {D : PD} {ι σ : Type} [Fintype ι] [Fintype σ] (M : CubeModel D ι σ)

/-- The polynomials without the variable `c`: it is put to zero. -/
noncomputable def dropVar (c : ι) : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial {l // l ≠ c} ℚ :=
  killCompl Subtype.val_injective

omit [Fintype ι] in
/-- The variable left out is sent to zero. -/
theorem dropVar_X_self (c : ι) :
    dropVar c (X c) = 0 := by
  classical
  rw [dropVar, killCompl, aeval_X, dif_neg]
  rintro ⟨l, hl⟩
  exact l.2 hl

omit [Fintype ι] in
/-- The other variables are kept. -/
theorem dropVar_X_of_ne {c i : ι} (hi : i ≠ c) :
    dropVar c (X i) =
      X (⟨i, hi⟩ : {l // l ≠ c}) := by
  classical
  rw [dropVar, killCompl, aeval_X, dif_pos ⟨⟨i, hi⟩, rfl⟩]
  exact congrArg X (Equiv.ofInjective_symm_apply Subtype.val_injective (⟨i, hi⟩ : {l // l ≠ c}))

omit [Fintype ι] in
/-- A polynomial that vanishes without the variable `c` is a multiple of it. -/
theorem X_dvd_of_dropVar_eq_zero {c : ι} {p : MvPolynomial ι ℚ}
    (h : dropVar c p = 0) : X c ∣ p := by
  classical
  have key : ∀ q : MvPolynomial ι ℚ, X c ∣ q - rename Subtype.val
      (dropVar c q) := fun q => by
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simpa [map_add, add_sub_add_comm] using dvd_add hp hq
    | mul_X p i hp =>
      rcases eq_or_ne i c with rfl | hi
      · rw [map_mul, dropVar_X_self, mul_zero, map_zero, sub_zero]
        exact dvd_mul_left _ _
      · rw [map_mul, dropVar_X_of_ne hi, map_mul, rename_X, ← sub_mul]
        exact dvd_mul_of_dvd_left hp _
  simpa [h] using key p

omit [Fintype ι] [Fintype σ] in
/-- Putting a variable to zero commutes with the product of a row vector and a matrix. -/
theorem dropVar_comp_vecMul {c : ι} {α β : Type} [Fintype α] (v : α → MvPolynomial ι ℚ)
    (B : Matrix α β (MvPolynomial ι ℚ)) :
    dropVar c ∘ (v ᵥ* B) =
      (dropVar c ∘ v) ᵥ*
        B.map (dropVar c) := by
  funext y
  simp only [Function.comp_apply, vecMul, dotProduct, map_sum, map_mul, Matrix.map_apply]

/-- The extension of vectors to all variables. -/
noncomputable abbrev extendVars (c : ι) (α : Type) :
    (α → MvPolynomial {l // l ≠ c} ℚ) →ₗ[ℚ] (α → MvPolynomial ι ℚ) :=
  (rename Subtype.val).toLinearMap.compLeft α

omit [Fintype ι] [Fintype σ] in
/-- Putting the variable to zero undoes the extension. -/
theorem dropVar_comp_extendVars {c : ι} {α : Type} (v : α → MvPolynomial {l // l ≠ c} ℚ) :
    dropVar c ∘ extendVars c α v = v := by
  funext y
  simp only [Function.comp_apply, LinearMap.compLeft_apply, AlgHom.toLinearMap_apply]
  exact killCompl_rename_app _ (v y)

/-- The cycles over a state modulo the variable `c`. -/
noncomputable abbrev markedCycles {c : ι} {a : D.Edge}
    (ha : ∃ u : ℚ, u ≠ 0 ∧ M.arcs (X c) = MvPolynomial.C u * X a) (s : D.State) :
    Submodule ℚ ({x // M.vertex x = s} → MvPolynomial ι ℚ) :=
  (((M.toCircleCube c a ha).markedRange s).comap
    ((M.toCircleCube c a ha).diff s)).restrictScalars ℚ

variable {M} {c : ι} {a : D.Edge} (ha : ∃ u : ℚ, u ≠ 0 ∧ M.arcs (X c) = MvPolynomial.C u * X a)

/-- The multiples of the variable are the vectors killed by putting it to zero. -/
theorem dropVar_comp_eq_zero_iff {s : D.State} (v : {x // M.vertex x = s} → MvPolynomial ι ℚ) :
    dropVar c ∘ v = 0 ↔ v ∈ (M.toCircleCube c a ha).markedRange s := by
  rw [(M.toCircleCube c a ha).mem_markedRange]
  refine ⟨fun h => ?_, ?_⟩
  · choose w hw using fun y => X_dvd_of_dropVar_eq_zero (congrFun h y)
    exact ⟨w, funext fun y => (hw y).symm⟩
  · rintro ⟨w, rfl⟩
    funext y
    show dropVar c (X c * w y) = 0
    rw [map_mul, dropVar_X_self, zero_mul]

/-- The differential of a vertex is its block. -/
theorem toCircleCube_diff {s : D.State} (v : {x // M.vertex x = s} → MvPolynomial ι ℚ) :
    (M.toCircleCube c a ha).diff s v = v ᵥ* M.block s s :=
  rfl

/-- A vector is a cycle modulo the variable when its image without it is one. -/
theorem mem_markedCycles_iff {s : D.State} (v : {x // M.vertex x = s} → MvPolynomial ι ℚ) :
    v ∈ markedCycles M ha s ↔ (dropVar c ∘ v) ᵥ* (M.block s s).map (dropVar c) = 0 := by
  rw [← dropVar_comp_vecMul, dropVar_comp_eq_zero_iff ha, Submodule.restrictScalars_mem,
    Submodule.mem_comap, toCircleCube_diff]

/-- A map on the cycles that kills the multiples of the variable factors through putting it to
zero, with values at the state. -/
theorem exists_map_comp_dropVar (s : D.State)
    (Ψ : markedCycles M ha s →ₗ[ℚ] (ReducedState D a → ℚ))
    (hsupp : ∀ v x, Ψ v x ≠ 0 → x.1.state = s)
    (hker : ∀ v, v.1 ∈ (M.toCircleCube c a ha).markedRange s → Ψ v = 0) :
    ∃ Φ : ({x // M.vertex x = s} → MvPolynomial {l // l ≠ c} ℚ) →ₗ[ℚ] (ReducedState D a → ℚ),
      (∀ v x, x.1.state ≠ s → Φ v x = 0) ∧ ∀ v hv, Φ (dropVar c ∘ v) = Ψ ⟨v, hv⟩ := by
  classical
  obtain ⟨Ψ', hΨ'⟩ := LinearMap.exists_extend Ψ
  let at' : (ReducedState D a → ℚ) →ₗ[ℚ] (ReducedState D a → ℚ) :=
    LinearMap.pi fun x => if x.1.state = s then LinearMap.proj x else 0
  have hat : ∀ f x, at' f x = if x.1.state = s then f x else 0 := fun f x => by
    show (if x.1.state = s then LinearMap.proj x else 0 : _ →ₗ[ℚ] ℚ) f = _
    split_ifs <;> rfl
  refine ⟨at' ∘ₗ Ψ' ∘ₗ extendVars c {x // M.vertex x = s},
    fun v x hx => (hat _ x).trans (if_neg hx), fun v hv => ?_⟩
  have hd : dropVar c ∘ (extendVars c _ (dropVar c ∘ v) - v) = 0 := funext fun y => by
    show dropVar c (extendVars c _ (dropVar c ∘ v) y - v y) = 0
    rw [map_sub, sub_eq_zero]
    exact congrFun (dropVar_comp_extendVars (dropVar c ∘ v)) y
  have hd' : extendVars c _ (dropVar c ∘ v) - v ∈ markedCycles M ha s :=
    (mem_markedCycles_iff ha _).2 (by rw [hd, zero_vecMul])
  have h : Ψ' (extendVars c _ (dropVar c ∘ v)) = Ψ ⟨v, hv⟩ := by
    have e₁ : Ψ' (extendVars c _ (dropVar c ∘ v) - v) = Ψ ⟨_, hd'⟩ :=
      LinearMap.congr_fun hΨ' ⟨_, hd'⟩
    have e₂ : Ψ' v = Ψ ⟨v, hv⟩ := LinearMap.congr_fun hΨ' ⟨v, hv⟩
    rw [← sub_add_cancel (extendVars c _ (dropVar c ∘ v)) v, map_add, e₁, e₂,
      hker ⟨_, hd'⟩ ((dropVar_comp_eq_zero_iff ha _).1 hd), zero_add]
  funext x
  show at' (Ψ' (extendVars c _ (dropVar c ∘ v))) x = _
  rw [hat, h]
  split_ifs with hx
  · rfl
  · exact (of_not_not fun h' => hx (hsupp _ x h')).symm

variable (M)

include ha in
/-- **The maps of the vertices to the reduced chains**, with `X c` put to zero. -/
theorem exists_vertexPage {j : ι} (hj : j ≠ c) {b : D.Edge}
    {e : ℚ} (hb : M.arcs (X j) = MvPolynomial.C e * X b) :
    let κ := dropVar c
    ∃ Φ : ∀ s : D.State, ({x // M.vertex x = s} → MvPolynomial {l // l ≠ c} ℚ) →ₗ[ℚ]
        (ReducedState D a → ℚ),
      (∀ s v x, x.1.state ≠ s → Φ s v x = 0) ∧
      (∀ s f, (∀ x, f x ≠ 0 → x.1.state = s) →
        ∃ v, v ᵥ* (M.block s s).map κ = 0 ∧ Φ s v = f) ∧
      (∀ s v, Φ s (v ᵥ* (M.block s s).map κ) = 0) ∧
      (∀ s v, v ᵥ* (M.block s s).map κ = 0 → Φ s v = 0 →
        ∃ w, v = w ᵥ* (M.block s s).map κ) ∧
      (∀ s v, v ᵥ* (M.block s s).map κ = 0 → Φ s v ᵥ* reducedMatrix ℚ a =
        ∑ k, if s k = false then
          Φ (update s k true) (v ᵥ* (M.block s (update s k true)).map κ) else 0) ∧
      ∀ s v, v ᵥ* (M.block s s).map κ = 0 →
        Φ s ((X ⟨j, hj⟩ : MvPolynomial {l // l ≠ c} ℚ) • v) =
          e • (Φ s v ᵥ* pointMatrix ℚ a b) := by
  classical
  intro κ
  let Q := M.toCircleCube c a ha
  obtain ⟨Ψ, hsupp, hsurj, hker, hdiff, hpoint⟩ := exists_chainMap_point Q
  change ∀ s : D.State, ((Q.markedRange s).comap (Q.diff s)).restrictScalars ℚ →ₗ[ℚ]
    (ReducedState D a → ℚ) at Ψ
  replace hker : ∀ (s : D.State) (v : ((Q.markedRange s).comap (Q.diff s)).restrictScalars ℚ),
      Ψ s v = 0 ↔ v.1 ∈ LinearMap.range (Q.diff s) ⊔ Q.markedRange s := hker
  -- multiples of the variable
  have hκ : ∀ p : MvPolynomial {l // l ≠ c} ℚ, κ (rename Subtype.val p) = p :=
    fun p => killCompl_rename_app _ p
  have hκc : κ (X c) = 0 := dropVar_X_self c
  have hmark : ∀ s (v : {x // M.vertex x = s} → MvPolynomial ι ℚ),
      κ ∘ v = 0 ↔ v ∈ Q.markedRange s := fun s v => dropVar_comp_eq_zero_iff ha v
  have hmap : ∀ {s t : D.State} (v : {x // M.vertex x = s} → MvPolynomial ι ℚ),
      κ ∘ (v ᵥ* M.block s t) = (κ ∘ v) ᵥ* (M.block s t).map κ :=
    fun {s t} v => dropVar_comp_vecMul v _
  -- lifting to all variables
  let up := fun s : D.State => extendVars c {x // M.vertex x = s}
  have hup : ∀ s v, κ ∘ up s v = v := fun s v => dropVar_comp_extendVars v
  have hcyc : ∀ s v, v ᵥ* (M.block s s).map κ = 0 → up s v ∈ markedCycles M ha s :=
    fun s v hv => (mem_markedCycles_iff ha _).2 (by rw [hup, hv])
  choose Φ hΦ0 hΦ using fun s => exists_map_comp_dropVar ha s (Ψ s) (hsupp s)
    fun v hv => (hker s v).2 (Submodule.mem_sup_right hv)
  have hΦ' : ∀ s v (hv : v ᵥ* (M.block s s).map κ = 0),
      Φ s v = Ψ s ⟨up s v, hcyc s v hv⟩ := fun s v hv =>
    (congrArg (Φ s) (hup s v)).symm.trans (hΦ s _ (hcyc s v hv))
  refine ⟨Φ, hΦ0, fun s f hf => ?_, fun s v => ?_,
    fun s v hv h0 => ?_, fun s v hv => ?_, fun s v hv => ?_⟩
  · obtain ⟨w, hw⟩ := hsurj s f hf
    refine ⟨κ ∘ w.1, ?_, (hΦ s _ w.2).trans hw⟩
    rw [← hmap]
    exact (hmark s _).2 w.2
  · obtain ⟨v, rfl⟩ : ∃ v', κ ∘ v' = v := ⟨_, hup s v⟩
    rw [← hmap, ← toCircleCube_diff ha]
    refine (hΦ s _ ?_).trans ((hker s _).2 (Submodule.mem_sup_left (LinearMap.mem_range_self _ v)))
    rw [Submodule.restrictScalars_mem, Submodule.mem_comap, (M.toCircleCube c a ha).diff_diff]
    exact zero_mem _
  · rw [hΦ' s v hv, hker, Submodule.mem_sup] at h0
    obtain ⟨_, ⟨w, rfl⟩, m, hm, h⟩ := h0
    have h' : up s v = Q.diff s w + m := h.symm
    refine ⟨κ ∘ w, ?_⟩
    rw [← hmap]
    refine (hup s v).symm.trans ?_
    rw [h']
    funext y
    show κ (Q.diff s w y + m y) = _
    rw [map_add, show κ (m y) = 0 from congrFun ((hmark s m).2 hm) y, add_zero]
    rfl
  · have hedge : ∀ k, (if s k = false then Q.edge s (update s k true) (up s v) else 0) ∈
        ((Q.markedRange (update s k true)).comap (Q.diff (update s k true))).restrictScalars ℚ :=
        fun k => by
      split_ifs with hk
      · obtain ⟨w, hw⟩ := hcyc s v hv
        show Q.diff _ (Q.edge s (update s k true) (up s v)) ∈ Q.markedRange _
        rw [eq_neg_of_add_eq_zero_left (Q.diff_edge s k hk _), ← hw]
        refine neg_mem ⟨Q.edge s (update s k true) w, ?_⟩
        rw [LinearMap.smul_apply, LinearMap.id_apply, LinearMap.smul_apply, LinearMap.id_apply,
          map_smul]
      · exact zero_mem _
    rw [hΦ' s v hv]
    refine (reducedDifferential_eq_vecMul a _).symm.trans ((hdiff s ⟨_, hcyc s v hv⟩ (fun k => ⟨_, hedge k⟩)
      fun k hk => if_pos hk).trans (Finset.sum_congr rfl fun k _ => ?_))
    by_cases hk : s k = false
    · refine ((if_pos hk).trans ?_).trans (if_pos hk).symm
      refine (hΦ _ _ (hedge k)).symm.trans (congrArg _ ?_)
      rw [if_pos hk]
      exact (hmap (up s v)).trans (by rw [hup])
    · rw [if_neg hk, if_neg hk]
      rfl
  · have hXj : κ (X j) = X ⟨j, hj⟩ := dropVar_X_of_ne hj
    have hlift : (X ⟨j, hj⟩ : MvPolynomial {l // l ≠ c} ℚ) • v = κ ∘ ((X j : MvPolynomial ι ℚ) • up s v) := by
      funext y
      show X ⟨j, hj⟩ * v y = κ (X j * up s v y)
      rw [map_mul, hXj]
      exact congrArg (X _ * ·) (congrFun (hup s v) y).symm
    have hcv : (X j : MvPolynomial ι ℚ) • up s v ∈ markedCycles M ha s :=
      (mem_markedCycles_iff ha _).2 (by rw [← hlift, smul_vecMul, hv, smul_zero])
    rw [hlift, hΦ s _ hcv, hΦ' s v hv]
    funext x
    obtain ⟨h0, h1⟩ := hpoint (X j) e b hb s ⟨_, hcyc s v hv⟩ ⟨_, hcv⟩ rfl x
    rw [Pi.smul_apply, smul_eq_mul]
    show _ = e * ∑ y : ReducedState D a, _ * pointMatrix ℚ a b y x
    cases hx : x.1.label (D.circleOf x.1.state b) with
    | false =>
      refine (h0 hx).trans ?_
      rw [Finset.sum_eq_zero, mul_zero]
      intro y _
      simp [hx]
    | true =>
      have hne : D.circleOf x.1.state a ≠ D.circleOf x.1.state b := fun h => by
        have h' := x.2
        rw [h, hx] at h'
        exact Bool.noConfusion h'
      let y₀ : ReducedState D a :=
        ⟨⟨x.1.state, update x.1.label (D.circleOf x.1.state b) false⟩,
          (update_of_ne hne _ _).trans x.2⟩
      refine (h1 y₀ hx rfl).trans ?_
      rw [Finset.sum_eq_single y₀ (fun y _ hy => ?_)
        (fun h => absurd (Finset.mem_univ _) h)]
      · simp only [pointMatrix, Matrix.of_apply]
        rw [if_pos ⟨hx, rfl⟩, mul_one]
        rfl
      · simp only [pointMatrix, Matrix.of_apply]
        rw [if_neg fun h => hy (Subtype.ext h.2), mul_zero]

end FloerLinks.Detection
