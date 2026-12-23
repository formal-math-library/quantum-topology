/-
Face functions of a trisection near each point.
-/
import Canon.Lemmas.HandleCalculus.Proofs.PieceSplitting.FaceMap
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.FaceFunctions
import Canon.Lemmas.HandleCalculus.Trisection.CornerForms

/-!
# Local face functions

Near a point of the surface the forms of the sector blocks in a trisection chart are face functions;
near another point of a face so are the height of the model carried to the piece and constants, and
inside a piece constants alone.

## Main definitions and results

* `HandleCalculus.Trisect.IsLocalFaceFunctions T V w`.
* `HandleCalculus.Trisect.exists_isLocalFaceFunctions`.
-/

noncomputable section

open Set Filter Function Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]

/-- Functions with the properties of face functions on an open set, regular on the faces there. -/
structure IsLocalFaceFunctions (T : Fin 3 → Set M) (V : Set M) (w : Fin 3 → M → ℝ) : Prop where
  /-- The set is open. -/
  isOpen : IsOpen V
  /-- The functions are smooth there. -/
  contMDiffOn : ∀ c, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ (w c) V
  /-- They add up to zero. -/
  sum_eq_zero : ∀ x ∈ V, w 0 x + w 1 x + w 2 x = 0
  /-- The function of a piece is not negative on it, zero exactly on the preceding face. -/
  sign : ∀ c, ∀ x ∈ V, x ∈ T c → 0 ≤ w c x ∧ (w c x = 0 ↔ x ∈ T (c + 2))
  /-- The next function is not positive on a piece, zero exactly on the next face. -/
  succ_sign : ∀ c, ∀ x ∈ V, x ∈ T c → w (c + 1) x ≤ 0 ∧ (w (c + 1) x = 0 ↔ x ∈ T (c + 1))
  /-- The faces are regular levels. -/
  differential_ne_zero : ∀ c, ∀ x ∈ V, x ∈ T (c + 2) ∩ T c →
    differential (𝓡 4) 𝓘(ℝ, ℝ) (w c) x ≠ 0

variable [IsManifold (𝓡 4) ∞ M] [T2Space M] {g : ℕ} {k : Fin 3 → ℕ} {T : Fin 3 → Set M}

private theorem three_eq : ∀ c d : Fin 3, d = c ∨ d = c + 1 ∨ d = c + 2 := by decide

omit [IsManifold (𝓡 4) ∞ M] [T2Space M] in
/-- The differential of a composite vanishes with that of the outer function. -/
theorem differential_comp_eq_zero {f : M → ℝ} {φ : EuclideanSpace ℝ (Fin 4) → M}
    {z : EuclideanSpace ℝ (Fin 4)} (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) f (φ z))
    (hφ : MDifferentiableAt (𝓡 4) (𝓡 4) φ z) (h : differential (𝓡 4) 𝓘(ℝ, ℝ) f (φ z) = 0) :
    fderiv ℝ (f ∘ φ) z = 0 := by
  rw [← mfderiv_eq_fderiv, mfderiv_comp z hf hφ]
  ext v
  exact DFunLike.congr_fun h _

omit [IsManifold (𝓡 4) ∞ M] [T2Space M] in
/-- The sector forms in a trisection chart are local face functions. -/
theorem isLocalFaceFunctions_chart {φ : EuclideanSpace ℝ (Fin 4) → M}
    (hφ : IsTrisectionChart T φ) :
    IsLocalFaceFunctions T (range φ) fun c y => blockForm c (invFun φ y) := by
  obtain ⟨ho, hl, hT⟩ := hφ
  have hinv : ∀ z, invFun φ (φ z) = z := leftInverse_invFun ho.injective
  have hmem : ∀ c z, φ z ∈ T c ↔ z ∈ sectorBlock c := fun c z => by rw [← hT c]; rfl
  have hsm : ∀ c, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun y => blockForm c (invFun φ y)) (range φ) := by
    rintro c _ ⟨z, rfl⟩
    exact ((blockForm c).contDiff.contMDiff.contMDiffAt.comp (φ z)
      (PieceSplitting.contMDiffAt_invFun hl ho.injective z)).contMDiffWithinAt
  refine ⟨ho.isOpen_range, hsm, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    obtain ⟨f0, f1, f2⟩ := blockForm_apply z
    rw [hinv, f0, f1, f2]
    ring
  · rintro c _ ⟨z, rfl⟩ hz
    rw [hmem] at hz
    rw [hmem, hinv]
    exact ⟨(mem_sectorBlock_iff_blockForm.1 hz).1, (blockForm_eq_zero_iff hz).1⟩
  · rintro c _ ⟨z, rfl⟩ hz
    rw [hmem] at hz
    rw [hmem, hinv]
    exact ⟨(mem_sectorBlock_iff_blockForm.1 hz).2, (blockForm_eq_zero_iff hz).2⟩
  · rintro c _ ⟨z, rfl⟩ - h
    have h0 := differential_comp_eq_zero
      (((hsm c).contMDiffAt (ho.isOpen_range.mem_nhds ⟨z, rfl⟩)).mdifferentiableAt (by simp))
      ((hl z).contMDiffAt.mdifferentiableAt (by simp)) h
    rw [show (fun y => blockForm c (invFun φ y)) ∘ φ = blockForm c from
      funext fun u => congrArg (blockForm c) (hinv u), (blockForm c).fderiv] at h0
    have hv := DFunLike.congr_fun h0 (faceRay (c + 1))
    rw [blockForm_faceRay_succ] at hv
    exact one_ne_zero hv

omit [IsManifold (𝓡 4) ∞ M] [T2Space M] in
/-- Inside one piece constants are local face functions. -/
theorem isLocalFaceFunctions_const (hT : ∀ d, IsClosed (T d)) (c : Fin 3) :
    IsLocalFaceFunctions T (T (c + 1) ∪ T (c + 2))ᶜ
      fun d _ => if d = c then 1 else if d = c + 1 then -1 else 0 := by
  refine ⟨((hT _).union (hT _)).isOpen_compl, fun d => contMDiffOn_const, fun x _ => ?_,
    fun d x hx hd => ?_, fun d x hx hd => ?_, fun d x hx hd => ?_⟩
  · fin_cases c <;> simp
  · have hdc : d = c := by
      rcases three_eq c d with rfl | rfl | rfl
      exacts [rfl, (hx (Or.inl hd)).elim, (hx (Or.inr hd)).elim]
    subst hdc
    exact ⟨by simp, iff_of_false (by simp) fun h => hx (Or.inr h)⟩
  · have hdc : d = c := by
      rcases three_eq c d with rfl | rfl | rfl
      exacts [rfl, (hx (Or.inl hd)).elim, (hx (Or.inr hd)).elim]
    subst hdc
    exact ⟨by simp, iff_of_false (by simp) fun h => hx (Or.inl h)⟩
  · exfalso
    rcases three_eq c d with rfl | rfl | rfl
    · exact hx (Or.inr hd.1)
    · exact hx (Or.inl hd.2)
    · exact hx (Or.inr hd.2)

/-- Near a point of a face off the surface the height of the model gives local face functions. -/
theorem exists_isLocalFaceFunctions_face (hT : IsTrisection g k T) {c : Fin 3} {x : M}
    (hxd : x ∈ T (c + 2)) (hxc : x ∈ T c) (hxe : x ∉ T (c + 1)) :
    ∃ V w, x ∈ V ∧ IsLocalFaceFunctions T V w := by
  obtain ⟨f, hfs, hfi, he, hfl, hcorner⟩ := hT.piece c
  obtain ⟨q, hq, rfl⟩ : x ∈ f '' Trisection.model (k c) := he.symm ▸ hxc
  have hnS : f q ∉ ⋂ c', T c' := fun h => hxe (mem_iInter.1 h _)
  obtain ⟨Φ, hqΦ, heq⟩ := hfl ⟨q, hq, hnS⟩
  set H : M → ℝ := fun y => Model.height (k c) (Φ.toPartialEquiv.symm y)
  have hH : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ H Φ.target :=
    (Model.contDiff_height (k c)).contMDiff.comp_contMDiffOn Φ.contMDiffOn_invFun
  have hqt : f q ∈ Φ.target := heq hqΦ ▸ Φ.map_source hqΦ
  have hH0 : H (f q) = 0 := by
    have hfr : q ∈ frontier (Trisection.model (k c)) :=
      (hT.mem_frontier_model_iff hfs hfi he hfl hcorner hq).2 (Or.inr hxd)
    rw [Model.frontier_model] at hfr
    show Model.height _ (Φ.toPartialEquiv.symm (f q)) = 0
    rwa [heq hqΦ, Φ.toPartialEquiv.left_inv hqΦ]
  have hC : IsClosed (f '' (Trisection.model (k c) \ Φ.source)) :=
    (((Model.isCompact_model _).diff Φ.open_source).image_of_continuousOn
      (hfs.mono sdiff_subset)).isClosed
  have hqC : f q ∉ f '' (Trisection.model (k c) \ Φ.source) := by
    rintro ⟨p, ⟨hp, hpV⟩, hpq⟩
    exact hpV (hfi hp hq hpq ▸ hqΦ)
  set V : Set M := (Φ.target ∩ H ⁻¹' Ioi (-1)) ∩
    ((T (c + 1))ᶜ ∩ (f '' (Trisection.model (k c) \ Φ.source))ᶜ)
  have hV : IsOpen V := (hH.continuousOn.isOpen_inter_preimage Φ.open_target isOpen_Ioi).inter
    ((hT.isClosed_piece _).isOpen_compl.inter hC.isOpen_compl)
  -- on the set the piece is where the height is not positive, the face where it vanishes
  have hkey : ∀ y ∈ V, (y ∈ T c ↔ H y ≤ 0) ∧ (y ∈ T c → (H y = 0 ↔ y ∈ T (c + 2))) :=
      fun y hy => by
    obtain ⟨⟨hyt, -⟩, hye, hyC⟩ := hy
    have hs : Φ.toPartialEquiv.symm y ∈ Φ.source := Φ.map_target hyt
    have hfy : f (Φ.toPartialEquiv.symm y) = y := (heq hs).trans (Φ.toPartialEquiv.right_inv hyt)
    have hiff : y ∈ T c ↔ H y ≤ 0 := by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨r, hr, hfr⟩ : y ∈ f '' Trisection.model (k c) := he.symm ▸ h
        have hrs : r ∈ Φ.source := by_contra fun hn => hyC ⟨r, ⟨hr, hn⟩, hfr⟩
        show Model.height _ (Φ.toPartialEquiv.symm y) ≤ 0
        rw [← hfr, heq hrs, Φ.toPartialEquiv.left_inv hrs]
        exact Model.mem_model_iff.1 hr
      · rw [← he, ← hfy]
        exact mem_image_of_mem f (Model.mem_model_iff.2 h)
    refine ⟨hiff, fun h => ?_⟩
    have := hT.mem_frontier_model_iff hfs hfi he hfl hcorner (Model.mem_model_iff.2 (hiff.1 h))
    rw [Model.frontier_model, hfy] at this
    exact ⟨fun h0 => (this.1 h0).resolve_left hye, fun h' => this.2 (Or.inr h')⟩
  have hcov : ∀ y ∈ V, ∀ d, y ∈ T d → d = c ∨ d = c + 2 := fun y hy d hd => by
    rcases three_eq c d with rfl | rfl | rfl
    exacts [Or.inl rfl, absurd hd hy.2.1, Or.inr rfl]
  refine ⟨V, fun d y => if d = c then -H y else if d = c + 1 then -1 else 1 + H y,
    ⟨⟨hqt, by rw [mem_preimage, hH0]; norm_num⟩, hxe, hqC⟩, hV, fun d => ?_, fun y _ => ?_,
    fun d y hy hd => ?_, fun d y hy hd => ?_, fun d y hy hd => ?_⟩
  · have hHV : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ H V := hH.mono fun y hy => hy.1.1
    split_ifs
    exacts [hHV.neg, contMDiffOn_const, contMDiffOn_const.add hHV]
  · fin_cases c <;> simp
  · have h1 : (-1 : ℝ) < H y := hy.1.2
    rcases hcov y hy d hd with rfl | rfl
    · simp only [if_true, Left.nonneg_neg_iff, neg_eq_zero]
      exact ⟨(hkey y hy).1.1 hd, (hkey y hy).2 hd⟩
    · rw [if_neg (by fin_cases c <;> decide), if_neg (by fin_cases c <;> decide)]
      refine ⟨by linarith, iff_of_false (by linarith) ?_⟩
      rw [show c + 2 + 2 = c + 1 by fin_cases c <;> rfl]
      exact hy.2.1
  · rcases hcov y hy d hd with rfl | rfl
    · rw [if_neg (by fin_cases d <;> decide), if_pos rfl]
      exact ⟨by norm_num, iff_of_false (by norm_num) hy.2.1⟩
    · rw [show c + 2 + 1 = c by fin_cases c <;> rfl, if_pos rfl, neg_nonpos, neg_eq_zero]
      refine ⟨?_, fun h0 => (hkey y hy).1.2 h0.le, fun h => ((hkey y hy).2 h).2 hd⟩
      by_contra hlt
      have hc := (hkey y hy).1.2 (not_le.1 hlt).le
      exact hlt (((hkey y hy).2 hc).2 hd).ge
  · have hdc : d = c := by
      rcases hcov y hy d hd.2 with rfl | rfl
      · rfl
      · refine absurd hd.1 ?_
        rw [show c + 2 + 2 = c + 1 by fin_cases c <;> rfl]
        exact hy.2.1
    subst hdc
    simp only [if_true]
    intro h0
    have hs : Φ.toPartialEquiv.symm y ∈ Φ.source := Φ.map_target hy.1.1
    have hy0 : H y = 0 := ((hkey y hy).2 hd.2).2 hd.1
    have hyH : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) H y :=
      (hH.contMDiffAt (Φ.open_target.mem_nhds hy.1.1)).mdifferentiableAt (by simp)
    have hz : fderiv ℝ ((fun y => -H y) ∘ Φ) (Φ.toPartialEquiv.symm y) = 0 :=
      differential_comp_eq_zero (by rw [Φ.toPartialEquiv.right_inv hy.1.1]; exact hyH.neg)
        ((Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds hs)).mdifferentiableAt (by simp))
        (by rw [Φ.toPartialEquiv.right_inv hy.1.1]; exact h0)
    have heq' : ((fun y => -H y) ∘ Φ) =ᶠ[𝓝 (Φ.toPartialEquiv.symm y)]
        fun z => -Model.height (k d) z :=
      eventually_of_mem (Φ.open_source.mem_nhds hs) fun z hz => by
        simp [H, Φ.toPartialEquiv.left_inv hz]
    rw [heq'.fderiv_eq, fderiv_fun_neg, neg_eq_zero] at hz
    exact Model.fderiv_height_ne_zero hy0 hz

/-- **Local face functions exist near every point of a trisected manifold.** -/
theorem exists_isLocalFaceFunctions (hT : IsTrisection g k T) (x : M) :
    ∃ V w, x ∈ V ∧ IsLocalFaceFunctions T V w := by
  by_cases hS : x ∈ ⋂ c, T c
  · obtain ⟨f, -, -, he, -, hcorner⟩ := hT.piece 0
    obtain ⟨q, hq, rfl⟩ : x ∈ f '' Trisection.model (k 0) := he.symm ▸ mem_iInter.1 hS 0
    obtain ⟨a, φ, -, -, ha0, -, hφ, hfa⟩ := hcorner q hq hS
    refine ⟨range φ, _, ⟨0, ?_⟩, isLocalFaceFunctions_chart hφ⟩
    have h := hfa 0 le_rfl
    rwa [ha0, cornerMap_zero, eq_comm] at h
  obtain ⟨c, hc⟩ := mem_iUnion.1 (hT.iUnion_eq.ge (mem_univ x))
  have hno : ∀ d, x ∈ T d → x ∈ T (d + 1) → x ∉ T (d + 2) := fun d h h₁ h₂ =>
    hS (mem_iInter.2 fun e => by rcases three_eq d e with rfl | rfl | rfl <;> assumption)
  by_cases h1 : x ∈ T (c + 1)
  · refine exists_isLocalFaceFunctions_face hT (c := c + 1) ?_ h1 ?_
    · rwa [show c + 1 + 2 = c by fin_cases c <;> rfl]
    · rw [show c + 1 + 1 = c + 2 by fin_cases c <;> rfl]
      exact hno c hc h1
  by_cases h2 : x ∈ T (c + 2)
  · exact exists_isLocalFaceFunctions_face hT h2 hc h1
  · exact ⟨_, _, fun h => h.elim h1 h2, isLocalFaceFunctions_const hT.isClosed_piece c⟩

end HandleCalculus.Trisect

end
