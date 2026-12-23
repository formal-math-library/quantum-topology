import Canon.LanglandsStatement.RhoTorsor
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.RootLineDegree
import Canon.Lemmas.ClassicalLanglands.SquareRoot.FrameTensor

/-!
# Modules with frames of one member over a cover

Two modules with frames of one member over the same opens, changing by the same functions, are
isomorphic. The frames of a line give frames of its powers with integral exponents.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_iso_of_trivializingSections`: the isomorphism.
* `LanglandsStatement.exists_integralPower_frames`: the frames of the powers of a line.
-/

noncomputable section

universe u

open CategoryTheory Opposite TopologicalSpace

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M N : X.Modules} {ι : Type*} {U : ι → X.Opens}

/-- The member of a frame on a smaller open, restricted further. -/
theorem isTrivializingSection_restrict {V W : X.Opens} {t : Γ(M, V)}
    (ht : M.IsTrivializingSection t) (h : W ≤ V) :
    M.IsTrivializingSection (sectionRes M h t) := fun W' h' ↦ by
  convert! ht W' (h'.trans h) using 1
  funext a
  exact congrArg (a • ·) (sectionRes_sectionRes M h h' t)

variable {e : ∀ i, Γ(M, U i)} {f : ∀ i, Γ(N, U i)}

/-- Frames of two modules that change by the same functions give an isomorphism between them. -/
theorem exists_iso_of_trivializingSections (hU : ∀ x : X, ∃ i, x ∈ U i)
    (he : ∀ i, M.IsTrivializingSection (e i)) (hf : ∀ i, N.IsTrivializingSection (f i))
    (h : ∀ i j, ∃ u : Γ(X, U i ⊓ U j),
      sectionRes M inf_le_right (e j) = u • sectionRes M inf_le_left (e i) ∧
        sectionRes N inf_le_right (f j) = u • sectionRes N inf_le_left (f i)) :
    ∃ φ : M ≅ N, ∀ i, φ.hom.app (U i) (e i) = f i := by
  let G : TopCat.Sheaf Ab.{u} X := ⟨N.presheaf, N.isSheaf⟩
  have cov : ∀ V : X.Opens, V ≤ ⨆ i, V ⊓ U i := fun V x hx ↦
    Opens.mem_iSup.2 ⟨(hU x).choose, hx, (hU x).choose_spec⟩
  let R (V : X.Opens) (m : Γ(M, V)) (n : Γ(N, V)) : Prop :=
    ∀ i (W : X.Opens) (hV : W ≤ V) (hi : W ≤ U i) (a : Γ(X, W)),
      sectionRes M hV m = a • sectionRes M hi (e i) →
        sectionRes N hV n = a • sectionRes N hi (f i)
  have hR : ∀ (V : X.Opens) (m : Γ(M, V)), ∃ n, R V m n := by
    intro V m
    choose a ha using fun i ↦ (he i (V ⊓ U i) inf_le_right).2 (sectionRes M inf_le_left m)
    obtain ⟨n, hn, -⟩ := G.existsUnique_gluing' (fun i ↦ V ⊓ U i) V (fun i ↦ homOfLE inf_le_left)
      (cov V) (fun i ↦ a i • sectionRes N inf_le_right (f i)) fun i j ↦ by
        obtain ⟨w, hw, hw'⟩ := h i j
        let W := (V ⊓ U i) ⊓ (V ⊓ U j)
        have hW : W ≤ U i ⊓ U j :=
          le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)
        change sectionRes N (inf_le_left : W ≤ V ⊓ U i) (a i • sectionRes N inf_le_right (f i)) =
          sectionRes N (inf_le_right : W ≤ V ⊓ U j) (a j • sectionRes N inf_le_right (f j))
        have hi' := congrArg (sectionRes M (inf_le_left : W ≤ V ⊓ U i)) (ha i)
        have hj' := congrArg (sectionRes M (inf_le_right : W ≤ V ⊓ U j)) (ha j)
        have hw₁ := congrArg (sectionRes M hW) hw
        have hw₂ := congrArg (sectionRes N hW) hw'
        simp only [sectionRes_smul, sectionRes_sectionRes] at hi' hj' hw₁ hw₂ ⊢
        rw [hw₁, ← mul_smul] at hj'
        rw [hw₂, ← mul_smul]
        exact congrArg (· • _) ((he i W (hW.trans inf_le_left)).1 (hi'.trans hj'.symm))
    refine ⟨n, fun i W hV hi b hb ↦ G.eq_of_locally_eq' (fun j ↦ W ⊓ U j) W
      (fun j ↦ homOfLE inf_le_left) (cov W) _ _ fun j ↦ ?_⟩
    obtain ⟨w, hw, hw'⟩ := h i j
    have hWj : W ⊓ U j ≤ V ⊓ U j := inf_le_inf_right _ hV
    have hW : W ⊓ U j ≤ U i ⊓ U j := inf_le_inf_right _ hi
    change sectionRes N (inf_le_left : W ⊓ U j ≤ W) (sectionRes N hV n) =
      sectionRes N (inf_le_left : W ⊓ U j ≤ W) (b • sectionRes N hi (f i))
    have h₁ : sectionRes N hWj (sectionRes N inf_le_left n) =
        sectionRes N hWj (a j • sectionRes N inf_le_right (f j)) :=
      congrArg (sectionRes N hWj) (hn j)
    have h₂ := congrArg (sectionRes M hWj) (ha j)
    have h₃ := congrArg (sectionRes M (inf_le_left : W ⊓ U j ≤ W)) hb
    have hw₁ := congrArg (sectionRes M hW) hw
    have hw₂ := congrArg (sectionRes N hW) hw'
    simp only [sectionRes_smul, sectionRes_sectionRes] at h₁ h₂ h₃ hw₁ hw₂ ⊢
    rw [hw₁, ← mul_smul] at h₂
    rw [h₁, hw₂, ← mul_smul]
    exact congrArg (· • _) ((he i (W ⊓ U j) (hW.trans inf_le_left)).1 (h₂.trans h₃))
  choose T hT using hR
  have uniq : ∀ (V : X.Opens) m n, R V m n → n = T V m := fun V m n hn ↦
    G.eq_of_locally_eq' (fun i ↦ V ⊓ U i) V (fun i ↦ homOfLE inf_le_left) (cov V) _ _ fun i ↦ by
      obtain ⟨a, ha⟩ := (he i (V ⊓ U i) inf_le_right).2 (sectionRes M inf_le_left m)
      exact (hn i _ _ inf_le_right a ha.symm).trans (hT V m i _ _ inf_le_right a ha.symm).symm
  have coef : ∀ {W V : X.Opens} {i} (hV : W ≤ V) (hi : W ≤ U i) (m : Γ(M, V)),
      ∃ a : Γ(X, W), sectionRes M hV m = a • sectionRes M hi (e i) := fun hV hi m ↦
    ⟨_, ((he _ _ hi).2 (sectionRes M hV m)).choose_spec.symm⟩
  have hadd : ∀ V m m', T V (m + m') = T V m + T V m' := fun V m m' ↦
    (uniq V _ _ fun i W hV hi a ha ↦ by
      obtain ⟨b, hb⟩ := coef hV hi m
      obtain ⟨b', hb'⟩ := coef hV hi m'
      rw [map_add, hb, hb', ← add_smul] at ha
      rw [map_add, hT V m i W hV hi b hb, hT V m' i W hV hi b' hb', ← add_smul]
      exact congrArg (· • _) ((he i W hi).1 ha)).symm
  have hsmul : ∀ V (r : Γ(X, V)) m, T V (r • m) = r • T V m := fun V r m ↦
    (uniq V _ _ fun i W hV hi a ha ↦ by
      obtain ⟨b, hb⟩ := coef hV hi m
      rw [sectionRes_smul, hb, ← mul_smul] at ha
      rw [sectionRes_smul, hT V m i W hV hi b hb, ← mul_smul]
      exact congrArg (· • _) ((he i W hi).1 ha)).symm
  have hres : ∀ {V V' : X.Opens} (hV' : V' ≤ V) m,
      T V' (sectionRes M hV' m) = sectionRes N hV' (T V m) := fun hV' m ↦
    (uniq _ _ _ fun i W hV hi a ha ↦ by
      rw [sectionRes_sectionRes] at ha ⊢
      exact hT _ m i W _ hi a ha).symm
  let φ : M ⟶ N :=
    ⟨{ app := fun V ↦ ModuleCat.ofHom (X := M.val.obj V) (Y := N.val.obj V)
          { toFun := fun m : Γ(M, V.unop) ↦ T V.unop m
            map_add' := hadd V.unop
            map_smul' := hsmul V.unop }
       naturality := fun {V V'} g ↦ ModuleCat.hom_ext <| LinearMap.ext
          fun (m : Γ(M, V.unop)) ↦ hres g.unop.le m }⟩
  have hφ : ∀ i, φ.app (U i) (e i) = f i := fun i ↦
    (uniq _ _ _ fun j W hV hi a ha ↦ by
      obtain ⟨w, hw, hw'⟩ := h i j
      have hW : W ≤ U i ⊓ U j := le_inf hV hi
      have hw₁ := congrArg (sectionRes M hW) hw
      have hw₂ := congrArg (sectionRes N hW) hw'
      simp only [sectionRes_smul, sectionRes_sectionRes] at hw₁ hw₂
      rw [hw₁, ← mul_smul] at ha
      rw [hw₂, ← mul_smul,
        ← (he i W hV).1 ((one_smul _ _).trans ha), one_smul]).symm
  have : IsIso φ := isIso_of_locally_bijective φ fun x ↦ by
    obtain ⟨i, hi⟩ := hU x
    refine ⟨U i, hi, fun V hV ↦ (Function.Bijective.of_comp_iff _ (he i V hV)).1 ?_⟩
    convert! hf i V hV using 1
    funext a
    refine (Hom.app_smul φ a _).trans (congrArg (a • ·) ?_)
    exact (ConcreteCategory.congr_hom (φ.mapPresheaf.naturality (homOfLE hV).op) (e i)).trans
      (congrArg (sectionRes N hV) (hφ i))
  exact ⟨asIso φ, hφ⟩

end AlgebraicGeometry.Scheme.Modules

namespace LanglandsStatement

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open ClassicalLanglands.CurveBridge (IsFrame isFrame_single_of_isTrivializingSection)

variable {Y : Scheme.{u}} {M N : Y.Modules}

/-- The product of frames of one member is a frame. -/
theorem isTrivializingSection_tmul {V : Y.Opens} {s : Γ(M, V)} {t : Γ(N, V)}
    (hs : M.IsTrivializingSection s) (ht : N.IsTrivializingSection t) :
    (tensorObj M N).IsTrivializingSection (tmul s t) :=
  (((isFrame_single_of_isTrivializingSection hs).tmul
    (isFrame_single_of_isTrivializingSection ht)).reindex
      finProdFinEquiv.symm).isTrivializingSection_single

/-- The dual of a frame of one member: the coordinate in it. -/
theorem exists_dual_trivializingSection {V : Y.Opens} {s : Γ(M, V)}
    (hs : M.IsTrivializingSection s) :
    ∃ t : Γ(dual M, V), (dual M).IsTrivializingSection t ∧
      ∀ (W : Y.Opens) (h : W ≤ V),
        (show functionals M V from t).1 ⟨W, h⟩ (sectionRes M h s) = 1 := by
  have hF := isFrame_single_of_isTrivializingSection hs
  exact ⟨_, hF.isFrame_dualFrame.isTrivializingSection_single,
    fun W h ↦ (hF.dualFrame_apply 0 0 ⟨W, h⟩).trans (if_pos rfl)⟩

variable {ι : Type*} {U : ι → Y.Opens} {e : ∀ i, Γ(M, U i)} {u : ∀ i j, Γ(Y, U i ⊓ U j)ˣ}

/-- The frames of the powers with natural exponents. -/
theorem exists_tensorPower_frames (he : ∀ i, M.IsTrivializingSection (e i))
    (hu : ∀ i j, sectionRes M inf_le_right (e j) =
      (u i j : Γ(Y, U i ⊓ U j)) • sectionRes M inf_le_left (e i)) (n : ℕ) :
    ∃ f : ∀ i, Γ(tensorPower M n, U i), (∀ i, (tensorPower M n).IsTrivializingSection (f i)) ∧
      ∀ i j, sectionRes _ inf_le_right (f j) =
        ((u i j ^ n : Γ(Y, U i ⊓ U j)ˣ) : Γ(Y, U i ⊓ U j)) • sectionRes _ inf_le_left (f i) := by
  induction n with
  | zero =>
    refine ⟨fun i ↦ (show Γ(structureModule Y, U i) from (1 : Γ(Y, U i))), fun i W hW ↦ ?_,
      fun i j ↦ ?_⟩
    · change Function.Bijective fun a : Γ(Y, W) ↦ a * resRing hW 1
      simp only [map_one, mul_one]
      exact Function.bijective_id
    · rw [pow_zero, Units.val_one, one_smul]
      change resRing (inf_le_right : U i ⊓ U j ≤ U j) 1 = resRing inf_le_left 1
      rw [map_one, map_one]
  | succ n ih =>
    obtain ⟨f, hf, hfu⟩ := ih
    refine ⟨fun i ↦ tmul (f i) (e i), fun i ↦ isTrivializingSection_tmul (hf i) (he i),
      fun i j ↦ ?_⟩
    change sectionRes (tensorObj (tensorPower M n) M) _ _ =
      _ • sectionRes (tensorObj (tensorPower M n) M) _ _
    rw [res_tmul, res_tmul, hfu i j, hu i j, smul_tmul_left, tmul_smul_right, ← mul_smul,
      ← Units.val_mul, ← pow_succ]
    rfl

/-- The dual frames change by the inverse functions. -/
theorem exists_dual_frames (he : ∀ i, M.IsTrivializingSection (e i))
    (hu : ∀ i j, sectionRes M inf_le_right (e j) =
      (u i j : Γ(Y, U i ⊓ U j)) • sectionRes M inf_le_left (e i)) :
    ∃ t : ∀ i, Γ(dual M, U i), (∀ i, (dual M).IsTrivializingSection (t i)) ∧
      ∀ i j, sectionRes _ inf_le_right (t j) =
        (((u i j)⁻¹ : Γ(Y, U i ⊓ U j)ˣ) : Γ(Y, U i ⊓ U j)) • sectionRes _ inf_le_left (t i) := by
  choose t ht ht₁ using fun i ↦ exists_dual_trivializingSection (he i)
  refine ⟨t, ht, fun i j ↦ ?_⟩
  refine Subtype.ext (funext fun W ↦ LinearMap.ext fun m ↦ ?_)
  obtain ⟨a, rfl⟩ := (he j W.1 (W.2.trans inf_le_right)).2 m
  let φ : functionals M (U i) := t i
  let ψ : functionals M (U j) := t j
  let Wi : {V : Y.Opens // V ≤ U i} := ⟨W.1, W.2.trans inf_le_left⟩
  let Wj : {V : Y.Opens // V ≤ U j} := ⟨W.1, W.2.trans inf_le_right⟩
  change ψ.1 Wj (a • sectionRes M Wj.2 (e j)) =
    resRing W.2 (((u i j)⁻¹ : Γ(Y, U i ⊓ U j)ˣ) : Γ(Y, U i ⊓ U j)) *
      φ.1 Wi (a • sectionRes M Wj.2 (e j))
  have hψ : ψ.1 Wj (sectionRes M Wj.2 (e j)) = 1 := ht₁ j _ _
  have hφ : φ.1 Wi (sectionRes M Wi.2 (e i)) = 1 := ht₁ i _ _
  refine ((ψ.1 Wj).map_smul a _).trans (Eq.trans ?_ (congrArg (_ * ·) ((φ.1 Wi).map_smul a _).symm))
  rw [hψ]
  have hj : sectionRes M (W.2.trans inf_le_right) (e j) =
      resRing W.2 (u i j) • sectionRes M (W.2.trans inf_le_left) (e i) := by
    have := congrArg (sectionRes M W.2) (hu i j)
    rwa [sectionRes_smul, sectionRes_sectionRes, sectionRes_sectionRes] at this
  rw [hj, LinearMap.map_smul, hφ, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    mul_left_comm, ← map_mul, Units.inv_mul, map_one, mul_one]

/-- The frames of the powers with integral exponents. -/
theorem exists_integralPower_frames (he : ∀ i, M.IsTrivializingSection (e i))
    (hu : ∀ i j, sectionRes M inf_le_right (e j) =
      (u i j : Γ(Y, U i ⊓ U j)) • sectionRes M inf_le_left (e i)) (n : ℤ) :
    ∃ f : ∀ i, Γ(integralPower M n, U i), (∀ i, (integralPower M n).IsTrivializingSection (f i)) ∧
      ∀ i j, sectionRes _ inf_le_right (f j) =
        ((u i j ^ n : Γ(Y, U i ⊓ U j)ˣ) : Γ(Y, U i ⊓ U j)) • sectionRes _ inf_le_left (f i) := by
  cases n with
  | ofNat m =>
    obtain ⟨f, hf, hfu⟩ := exists_tensorPower_frames he hu m
    exact ⟨f, hf, fun i j ↦ (hfu i j).trans
      (congrArg (fun v : Γ(Y, U i ⊓ U j)ˣ ↦ (v : Γ(Y, U i ⊓ U j)) • _) (zpow_natCast _ m).symm)⟩
  | negSucc m =>
    obtain ⟨t, ht, htu⟩ := exists_dual_frames he hu
    obtain ⟨f, hf, hfu⟩ := exists_tensorPower_frames ht htu (m + 1)
    exact ⟨f, hf, fun i j ↦ (hfu i j).trans (congrArg (fun v : Γ(Y, U i ⊓ U j)ˣ ↦ (v : Γ(Y, U i ⊓ U j)) • _)
      ((zpow_negSucc _ m).trans (inv_pow _ _).symm).symm)⟩

end LanglandsStatement
