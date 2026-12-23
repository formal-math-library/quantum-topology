import Canon.Lemmas.FurtherNotions.HalfIntervalProduct.LocalEquation

/-!
# The product of a family of bordisms with a line, raised over a height

Let `M ⊆ ℝ^r × ℝ^n × |Δ^l|_e` be a family of embedded `n`-dimensional bordisms and `γ` a smooth
function on the extended simplex.  In a new box direction `k` and a new first coordinate `x_0` of
`ℝ^(r+1)` the product of `M` with a line is raised over the height `γ`: its points have
`x_0 = t_k - γ`.  Over intervals whose directions other than `k` are those of `M` this is a family
of `(n + 1)`-dimensional bordisms when `M` submerses onto its box directions from `k` on.

## Main definitions

* `FurtherNotions.HalfInterval.IsProductBox k I I' γ`: the conditions on the intervals and the height.
* `FurtherNotions.HalfInterval.product`: the family of bordisms.

## Main results

* `FurtherNotions.HalfInterval.mem_verticalSpace_productSet`: its vertical tangent vectors.
-/

open scoped ContDiff

namespace FurtherNotions.HalfInterval

open HigherBord

noncomputable section

variable {r n l : ℕ} {K : Fin n → ℕ} {K' : Fin (n + 1) → ℕ} (k : Fin (n + 1))

/-- The point without its first coordinate in `ℝ^(r+1)` and its `k`-th box coordinate. -/
def dropPoint (x : Total (r + 1) (n + 1) l) : Total r n l :=
  (fun i => x.1 i.succ, k.removeNth x.2.1, x.2.2)

/-- The linear map that forgets the first coordinate of `ℝ^(r+1)` and the `k`-th box coordinate. -/
def dropLinear (r l : ℕ) : Ambient (r + 1) (n + 1) l →L[ℝ] Ambient r n l :=
  (Pi.compRightL ℝ (fun _ => ℝ) Fin.succ).prodMap
    ((Pi.compRightL ℝ (fun _ => ℝ) k.succAbove).prodMap
      (ContinuousLinearMap.id ℝ (Fin (l + 1) → ℝ)))

/-- The vector `e` with the first coordinate `a` and the `k`-th box coordinate `t`. -/
def liftVector (e : Ambient r n l) (a t : ℝ) : Ambient (r + 1) (n + 1) l :=
  (Fin.cons a e.1, k.insertNth t e.2.1, e.2.2)

/-- The two coordinates that were added to a vector are forgotten again. -/
theorem dropLinear_liftVector (e : Ambient r n l) (a t : ℝ) :
    dropLinear k r l (liftVector k e a t) = e := by
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) rfl) <;>
    simp [dropLinear, liftVector]

/-- Forgetting the two coordinates of a point is continuous. -/
theorem continuous_dropPoint : Continuous (dropPoint (r := r) (l := l) k) :=
  (continuous_pi fun i => (continuous_apply i.succ).comp continuous_fst).prodMk
    ((continuous_pi fun i => (continuous_apply (k.succAbove i)).comp
      (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd))

/-- The projection to the box coordinates from the direction `k` on and to the simplex. -/
def tailProj (r l : ℕ) :
    Ambient r n l →ₗ[ℝ] ({i : Fin n // k ≤ i.castSucc} → ℝ) × (Fin (l + 1) → ℝ) where
  toFun e := (fun i => e.2.1 i.1, e.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The intervals `I'` are those of `I` in the directions other than `k`, and the `k`-th coordinates
over them stay at a bounded distance from the smooth height `γ`. -/
structure IsProductBox (I : ∀ i, IntSimplex (K i) l) (I' : ∀ i, IntSimplex (K' i) l)
    (γ : ExtSimplex l → ℝ) : Prop where
  len : ∀ i, K' (k.succAbove i) = K i
  ends : ∀ i (j : Fin (K' (k.succAbove i) + 1)) (j' : Fin (K i + 1)), (j : ℕ) = j' → ∀ s,
    (I' (k.succAbove i)).a j s = (I i).a j' s ∧ (I' (k.succAbove i)).b j s = (I i).b j' s
  smooth : ExtSimplex.IsSmooth γ
  bounded : ∃ R, ∀ s t, (I' k).a 0 s < t → t < (I' k).b (Fin.last _) s → |t - γ s| ≤ R

/-- The points of the product of `M` with a line over the box of `I'`, raised over the height
`γ`. -/
def productSet (I' : ∀ i, IntSimplex (K' i) l) (γ : ExtSimplex l → ℝ) (M : Set (Total r n l)) :
    Set (Total (r + 1) (n + 1) l) :=
  {x | x.2 ∈ boxFamily I' ∧ x.1 0 = x.2.1 k - γ x.2.2 ∧ dropPoint k x ∈ M}

variable {k} {I : ∀ i, IntSimplex (K i) l} {I' : ∀ i, IntSimplex (K' i) l} {γ : ExtSimplex l → ℝ}
  {M : Set (Total r n l)}

/-- Over the box of `I'` lie points whose other coordinates are over the box of `I`. -/
theorem IsProductBox.drop_mem (h : IsProductBox k I I' γ) {x : Total (r + 1) (n + 1) l}
    (hx : x.2 ∈ boxFamily I') : (dropPoint k x).2 ∈ boxFamily I := fun i =>
  ⟨(h.ends i 0 0 rfl _).1 ▸ (hx (k.succAbove i)).1,
    (h.ends i (Fin.last _) (Fin.last _) (h.len i) _).2 ▸ (hx (k.succAbove i)).2⟩

/-- The local data at a point of the product. -/
theorem exists_zeros (hγ : ExtSimplex.IsSmooth γ) (I' : ∀ i, IntSimplex (K' i) l)
    (M : Set (Total r n l)) {x : Total (r + 1) (n + 1) l} (hx : x ∈ productSet k I' γ M) :
    ∃ (φ : Ambient (r + 1) (n + 1) l → ℝ) (φ' : Ambient (r + 1) (n + 1) l →L[ℝ] ℝ)
      (ψ : (Fin (l + 1) → ℝ) →L[ℝ] ℝ) (W : Set (Ambient (r + 1) (n + 1) l)),
      ContDiff ℝ ∞ φ ∧ HasFDerivAt φ φ' x.toAmbient ∧ φ x.toAmbient = 0 ∧
        (∀ e, φ' e = e.1 0 - e.2.1 k + ψ e.2.2) ∧ IsOpen W ∧ x.toAmbient ∈ W ∧
          Total.toAmbient '' productSet k I' γ M =
            (dropLinear k r l ⁻¹' (Total.toAmbient '' M) ∩ {e | φ e = 0}) ∩ W := by
  obtain ⟨g, hg, hgγ⟩ := hγ
  obtain ⟨W, hW, hWI⟩ := exists_isOpen_ambient_box (r + 1) I'
  let p : Ambient (r + 1) (n + 1) l →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ (Fin (r + 1) → ℝ) _) -
      (ContinuousLinearMap.proj k).comp
        ((ContinuousLinearMap.fst ℝ (Fin (n + 1) → ℝ) _).comp (ContinuousLinearMap.snd ℝ _ _))
  let q : Ambient (r + 1) (n + 1) l →L[ℝ] (Fin (l + 1) → ℝ) :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  refine ⟨fun e => p e + g (q e), p + (fderiv ℝ g (q x.toAmbient)).comp q,
    fderiv ℝ g (q x.toAmbient), W, p.contDiff.add (hg.comp q.contDiff),
    p.hasFDerivAt.add ((hg.differentiable (by simp) _).hasFDerivAt.comp _ q.hasFDerivAt), ?_,
    fun e => rfl, hW, (hWI x).2 hx.1, ?_⟩
  · change x.1 0 - x.2.1 k + g x.2.2.1 = 0
    rw [hgγ, hx.2.1]
    ring
  · ext e
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨⟨⟨dropPoint k y, hy.2.2, rfl⟩, ?_⟩, (hWI y).2 hy.1⟩
      change y.1 0 - y.2.1 k + g y.2.2.1 = 0
      rw [hgγ, hy.2.1]
      ring
    · rintro ⟨⟨⟨y, hy, hye⟩, he⟩, heW⟩
      have h₁ : y.1 = fun i => e.1 i.succ := congrArg Prod.fst hye
      have h₂ : y.2.1 = k.removeNth e.2.1 := congrArg (fun z => z.2.1) hye
      have h₃ : y.2.2.1 = e.2.2 := congrArg (fun z => z.2.2) hye
      let z : Total (r + 1) (n + 1) l := (e.1, e.2.1, y.2.2)
      have hz : z.toAmbient = e := Prod.ext rfl (Prod.ext rfl h₃)
      refine ⟨z, ⟨(hWI z).1 (hz ▸ heW), ?_, ?_⟩, hz⟩
      · have he' : e.1 0 - e.2.1 k + g e.2.2 = 0 := he
        rw [← h₃, hgγ] at he'
        change e.1 0 = e.2.1 k - γ y.2.2
        linarith
      · exact (show dropPoint k z = y from Prod.ext h₁.symm (Prod.ext h₂.symm rfl)) ▸ hy

/-- Submersions on the product. -/
theorem isSubmersiveOnAt_productSet (hγ : ExtSimplex.IsSmooth γ) {x : Total (r + 1) (n + 1) l}
    (hx : x ∈ productSet k I' γ M) {c : ℕ} {G : Type*} [AddCommGroup G] [Module ℝ G]
    {p : Ambient r n l →ₗ[ℝ] G} {T : Submodule ℝ G} {G' : Type*} [AddCommGroup G'] [Module ℝ G']
    {p' : Ambient (r + 1) (n + 1) l →ₗ[ℝ] G'} {T' : Submodule ℝ G'}
    (h : IsSubmersiveOnAt c (Total.toAmbient '' M) p T (dropPoint k x).toAmbient)
    (hT : ∀ w' ∈ T', ∃ w ∈ T, ∀ e, p e = w → ∃ t, ∀ a, p' (liftVector k e a t) = w')
    (hmaps : ∀ e, p (dropLinear k r l e) ∈ T → p' e ∈ T') :
    IsSubmersiveOnAt (c + 1) (Total.toAmbient '' productSet k I' γ M) p' T' x.toAmbient := by
  obtain ⟨φ, φ', ψ, W, hφ, hφ', h0, happly, hW, hxW, himage⟩ := exists_zeros hγ I' M hx
  rw [himage]
  refine (isSubmersiveOnAt_zeros hφ hφ' (fun e => dropLinear_liftVector k e 0 0)
    (u := (Pi.single 0 1, 0)) ?_ ?_ ?_ h h0 (fun w' hw' => ?_) hmaps).inter_open hW hxW
  · refine Prod.ext (funext fun i => ?_) rfl
    simp [dropLinear, Fin.succ_ne_zero]
  · rw [happly]
    simp
  · rw [finrank_ambient, finrank_ambient]
    omega
  · obtain ⟨w, hw, hlift⟩ := hT w' hw'
    refine ⟨w, hw, fun e he => ?_⟩
    obtain ⟨t, ht⟩ := hlift e he
    refine ⟨liftVector k e (t - ψ e.2.2) t, dropLinear_liftVector k e _ _, ?_, ht _⟩
    rw [happly]
    simp [liftVector]

/-- The product is bounded in `ℝ^(r+1)`. -/
theorem isBounded_productSet {σ : PBordSimplex r n n K l} (h : IsProductBox k σ.I I' γ) :
    Bornology.IsBounded (Prod.fst '' productSet k I' γ σ.M) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 σ.isBounded
  obtain ⟨R, hR⟩ := h.bounded
  refine isBounded_iff_forall_norm_le.2 ⟨max C R, ?_⟩
  rintro _ ⟨x, ⟨hbox, h0, hx⟩, rfl⟩
  have hx0 := hR x.2.2 (x.2.1 k) (hbox k).1 (hbox k).2
  refine (pi_norm_le_iff_of_nonneg (le_max_of_le_right ((abs_nonneg _).trans hx0))).2 fun i => ?_
  cases i using Fin.cases with
  | zero =>
    rw [h0]
    exact hx0.trans (le_max_right C R)
  | succ i =>
    exact ((norm_le_pi_norm (dropPoint k x).1 i).trans (hC _ ⟨_, hx, rfl⟩)).trans (le_max_left C R)

/-- The product is closed over its box. -/
theorem mem_productSet_of_mem_closure {σ : PBordSimplex r n n K l} (h : IsProductBox k σ.I I' γ)
    {x : Total (r + 1) (n + 1) l} (hx : x ∈ closure (productSet k I' γ σ.M))
    (hbox : x.2 ∈ boxFamily I') : x ∈ productSet k I' γ σ.M := by
  have hγ : Continuous γ := by
    obtain ⟨g, hg, hgγ⟩ := h.smooth
    rw [show γ = fun s => g s.1 from funext fun s => (hgγ s).symm]
    exact hg.continuous.comp continuous_subtype_val
  have hclosed : IsClosed {y : Total (r + 1) (n + 1) l | y.1 0 = y.2.1 k - γ y.2.2} :=
    isClosed_eq ((continuous_apply (0 : Fin (r + 1))).comp continuous_fst)
      (((continuous_apply k).comp (continuous_fst.comp continuous_snd)).sub
        (hγ.comp (continuous_snd.comp continuous_snd)))
  exact ⟨hbox, closure_minimal (fun _ hy => hy.2.1) hclosed hx, σ.isClosed _
    ((continuous_dropPoint k).closure_preimage_subset σ.M (closure_mono (fun _ hy => hy.2.2) hx))
      (h.drop_mem hbox)⟩

/-- The product of a family of `n`-dimensional bordisms with a line, raised over the height `γ`, as
a family of `(n + 1)`-dimensional bordisms. -/
def product (σ : PBordSimplex r n n K l) (h : IsProductBox k σ.I I' γ)
    (hσ : ∀ x ∈ σ.M, IsSubmersiveOnAt (n + l) (Total.toAmbient '' σ.M) (tailProj k r l)
      (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient) :
    PBordSimplex (r + 1) (n + 1) (n + 1) K' l where
  I := I'
  M := productSet k I' γ σ.M
  subset_box _ hx := hx.1
  isBounded := isBounded_productSet h
  isClosed _ hx hbox := mem_productSet_of_mem_closure h hx hbox
  proper _ hK hKc :=
    isCompact_inter_preimage_of_isBounded (isBounded_productSet h)
      (fun _ hx hbox => mem_productSet_of_mem_closure h hx hbox) hK hKc
  submersion x hx := by
    rw [show n + 1 + l = n + l + 1 by omega]
    exact isSubmersiveOnAt_productSet h.smooth hx (σ.submersion _ hx.2.2)
      (fun w' hw' => ⟨w', hw', fun e he => ⟨0, fun _ => he⟩⟩) fun _ he => he
  cut_submersive i j x hx h₁ h₂ := by
    rw [show n + 1 + l = n + l + 1 by omega]
    obtain rfl | ⟨i, rfl⟩ := Fin.eq_self_or_eq_succAbove k i
    · refine isSubmersiveOnAt_productSet h.smooth hx (hσ _ hx.2.2) (fun w' hw' =>
        ⟨(fun m => w'.1 ⟨i.succAbove m.1, ((Fin.lt_succAbove_iff_le_castSucc _ _).2 m.2).le⟩, w'.2),
          ⟨trivial, hw'.2⟩, fun e he => ⟨w'.1 ⟨i, le_rfl⟩, fun a => ?_⟩⟩)
          fun _ he => ⟨trivial, he.2⟩
      have he₁ : ∀ m : {m : Fin n // i ≤ m.castSucc}, e.2.1 m.1 = _ := fun m =>
        congrFun (congrArg Prod.fst he) m
      refine Prod.ext (funext fun m => ?_) (congrArg Prod.snd he :)
      obtain ⟨m, hm⟩ := m
      obtain rfl | ⟨m, rfl⟩ := Fin.eq_self_or_eq_succAbove i m
      · exact Fin.insertNth_apply_same (α := fun _ => ℝ) _ _ _
      · exact (Fin.insertNth_apply_succAbove (α := fun _ => ℝ) _ _ _ _).trans
          (he₁ ⟨m, (Fin.lt_succAbove_iff_le_castSucc _ _).1
            (hm.lt_of_ne (Fin.succAbove_ne _ _).symm)⟩)
    · have hmono : ∀ m : {m // i ≤ m}, k.succAbove i ≤ k.succAbove m := fun m =>
        (Fin.strictMono_succAbove k).monotone m.2
      let j' : Fin (K i + 1) := j.cast (by rw [h.len])
      refine isSubmersiveOnAt_productSet h.smooth hx (σ.cut_submersive i j' _ hx.2.2
        ((h.ends i j j' rfl _).1 ▸ h₁) ((h.ends i j j' rfl _).2 ▸ h₂)) (fun w' hw' =>
        ⟨(fun m => w'.1 ⟨k.succAbove m.1, hmono m⟩, w'.2), ⟨trivial, hw'.2⟩, fun e he =>
          ⟨if hk : k.succAbove i ≤ k then w'.1 ⟨k, hk⟩ else 0, fun a => ?_⟩⟩)
            fun _ he => ⟨trivial, he.2⟩
      have he₁ : ∀ m : {m // i ≤ m}, e.2.1 m.1 = _ := fun m => congrFun (congrArg Prod.fst he) m
      refine Prod.ext (funext fun m => ?_) (congrArg Prod.snd he :)
      obtain ⟨m, hm⟩ := m
      obtain rfl | ⟨m, rfl⟩ := Fin.eq_self_or_eq_succAbove k m
      · exact (Fin.insertNth_apply_same (α := fun _ => ℝ) _ _ _).trans (dif_pos hm)
      · exact (Fin.insertNth_apply_succAbove (α := fun _ => ℝ) _ _ _ _).trans
          (he₁ ⟨m, (Fin.strictMono_succAbove k).le_iff_le.1 hm⟩)

/-- A vector is vertical at a point of the product exactly when its first coordinate is its `k`-th
box coordinate and its other coordinates form a vertical vector of the family. -/
theorem mem_verticalSpace_productSet (σ : PBordSimplex r n n K l) (hγ : ExtSimplex.IsSmooth γ)
    {x : Total (r + 1) (n + 1) l} (hx : x ∈ productSet k I' γ σ.M)
    (v : (Fin (r + 1) → ℝ) × (Fin (n + 1) → ℝ)) :
    v ∈ verticalSpace (productSet k I' γ σ.M) x ↔ v.1 0 = v.2 k ∧
      ((fun i => v.1 i.succ, k.removeNth v.2) : (Fin r → ℝ) × (Fin n → ℝ)) ∈
        verticalSpace σ.M (dropPoint k x) := by
  obtain ⟨-, c, F, -, hF, -⟩ := σ.submersion _ hx.2.2
  obtain ⟨φ, φ', ψ, W, hφ, hφ', h0, happly, hW, hxW, himage⟩ := exists_zeros hγ I' σ.M hx
  have hM : dropLinear k r l x.toAmbient ∈ Total.toAmbient '' σ.M := ⟨_, hx.2.2, rfl⟩
  unfold verticalSpace
  rw [himage, tangentSpace_inter_of_isOpen hW hxW, Submodule.mem_comap,
    mem_tangentSpace_zeros hφ hφ' (fun e => dropLinear_liftVector k e 0 0)
      (u := (Pi.single 0 1, 0)) ?_ ?_ hM h0 hF, happly]
  · simp only [Submodule.mem_comap]
    refine and_congr ?_ Iff.rfl
    simp [sub_eq_zero]
  · refine Prod.ext (funext fun i => ?_) rfl
    simp [dropLinear, Fin.succ_ne_zero]
  · rw [happly]
    simp

end

end FurtherNotions.HalfInterval
