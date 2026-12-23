import Canon.FurtherTheory.StolzTeichner.FermionicTwist.FockModule
import Canon.Lemmas.FurtherTheory.StolzTeichner.CompleteModule
import Canon.Lemmas.FurtherTheory.StolzTeichner.PointModule

/-!
# The Fock module of a bordism exists

Over the point two algebras have a universal bimodule with vacua that commute with given pairs of
elements, a completion of the free bimodule.

## Main results

* `FurtherTheory.ModuleSheaf.exists_universal_bimodule`: the universal bimodule.
* `FurtherTheory.Bordism.exists_isFockModule`: every bordism over the point has a Fock module.
-/

open TopologicalSpace Set Module
open scoped TensorProduct

noncomputable section

namespace FurtherTheory

open CSManifold ModuleSheaf

variable {S : CSManifold.{0}} {A₀ A₁ : ModuleSheaf S} {Λ : Type} [AddCommGroup Λ] [Module ℂ Λ]

/-- The free bimodule on a vector space over two algebras. -/
abbrev FreeBimodule (A₀ A₁ : ModuleSheaf S) (Λ : Type) [AddCommGroup Λ] [Module ℂ Λ] : Type :=
  A₁.sections ⊤ ⊗[ℂ] (Λ ⊗[ℂ] A₀.sections ⊤)

namespace FreeBimodule

theorem ext_tmul {W : Type*} [AddCommGroup W] [Module ℂ W] {f g : FreeBimodule A₀ A₁ Λ →ₗ[ℂ] W}
    (h : ∀ a d b, f (a ⊗ₜ (d ⊗ₜ b)) = g (a ⊗ₜ (d ⊗ₜ b))) (x) : f x = g x :=
  LinearMap.congr_fun (TensorProduct.ext (LinearMap.ext fun a => TensorProduct.ext' (h a))) x

variable (m₀ : Bilinear A₀ A₀ A₀) (e₀ : A₀.sections ⊤) (m₁ : Bilinear A₁ A₁ A₁)
  (e₁ : A₁.sections ⊤) (k : ℕ)

/-- The action from the left. -/
def left : A₁.sections ⊤ →ₗ[ℂ] FreeBimodule A₀ A₁ Λ →ₗ[ℂ] FreeBimodule A₀ A₁ Λ :=
  (LinearMap.rTensorHom _).comp (m₁.app ⊤)

/-- The action from the right. -/
def right : A₀.sections ⊤ →ₗ[ℂ] FreeBimodule A₀ A₁ Λ →ₗ[ℂ] FreeBimodule A₀ A₁ Λ :=
  (LinearMap.lTensorHom _).comp ((LinearMap.lTensorHom Λ).comp (m₀.app ⊤).flip)

/-- The grading, for which the generators have degree `k`. -/
def grading : FreeBimodule A₀ A₁ Λ →ₗ[ℂ] FreeBimodule A₀ A₁ Λ :=
  TensorProduct.map (A₁.parity ⊤)
    (TensorProduct.map ((-1 : ℤ) ^ k • LinearMap.id) (A₀.parity ⊤))

/-- The generators. -/
def vacuum : Λ →ₗ[ℂ] FreeBimodule A₀ A₁ Λ :=
  (TensorProduct.mk ℂ _ _ e₁).comp ((TensorProduct.mk ℂ Λ _).flip e₀)

variable {m₀ e₀ m₁ e₁}

@[simp]
theorem left_tmul (a a' : A₁.sections ⊤) (y : Λ ⊗[ℂ] A₀.sections ⊤) :
    left m₁ a (a' ⊗ₜ y) = m₁.app ⊤ a a' ⊗ₜ y :=
  rfl

@[simp]
theorem right_tmul (b b' : A₀.sections ⊤) (a : A₁.sections ⊤) (d : Λ) :
    right m₀ b (a ⊗ₜ (d ⊗ₜ b')) = a ⊗ₜ (d ⊗ₜ m₀.app ⊤ b' b) :=
  rfl

@[simp]
theorem grading_tmul (b : A₀.sections ⊤) (a : A₁.sections ⊤) (d : Λ) :
    grading k (a ⊗ₜ (d ⊗ₜ b)) = A₁.parity ⊤ a ⊗ₜ (((-1 : ℤ) ^ k • d) ⊗ₜ A₀.parity ⊤ b) :=
  rfl

theorem grading_grading (x : FreeBimodule A₀ A₁ Λ) : grading k (grading k x) = x :=
  ext_tmul (f := grading k ∘ₗ grading k) (g := .id) (fun a d b => by
    simp only [LinearMap.comp_apply, grading_tmul, A₁.parity_parity, A₀.parity_parity, smul_smul,
      ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul, LinearMap.id_apply]) x

theorem grading_left (a : A₁.sections ⊤) (x : FreeBimodule A₀ A₁ Λ) :
    grading k (left m₁ a x) = left m₁ (A₁.parity ⊤ a) (grading k x) :=
  ext_tmul (f := grading k ∘ₗ left m₁ a) (g := left m₁ (A₁.parity ⊤ a) ∘ₗ grading k)
    (fun a d b => by
      simp only [LinearMap.comp_apply, grading_tmul, left_tmul, m₁.app_parity]) x

theorem grading_right (b : A₀.sections ⊤) (x : FreeBimodule A₀ A₁ Λ) :
    grading k (right m₀ b x) = right m₀ (A₀.parity ⊤ b) (grading k x) :=
  ext_tmul (f := grading k ∘ₗ right m₀ b) (g := right m₀ (A₀.parity ⊤ b) ∘ₗ grading k)
    (fun a d b => by
      simp only [LinearMap.comp_apply, grading_tmul, right_tmul, m₀.app_parity]) x

theorem left_one (h : ∀ a, m₁.app ⊤ e₁ a = a) (x : FreeBimodule A₀ A₁ Λ) : left m₁ e₁ x = x :=
  ext_tmul (f := left m₁ e₁) (g := .id) (fun a d b => by rw [left_tmul, h, LinearMap.id_apply]) x

theorem right_one (h : ∀ b, m₀.app ⊤ b e₀ = b) (x : FreeBimodule A₀ A₁ Λ) : right m₀ e₀ x = x :=
  ext_tmul (f := right m₀ e₀) (g := .id) (fun a d b => by rw [right_tmul, h, LinearMap.id_apply]) x

theorem left_mul (h : ∀ x y z, m₁.app ⊤ (m₁.app ⊤ x y) z = m₁.app ⊤ x (m₁.app ⊤ y z))
    (a b : A₁.sections ⊤) (x : FreeBimodule A₀ A₁ Λ) :
    left m₁ (m₁.app ⊤ a b) x = left m₁ a (left m₁ b x) :=
  ext_tmul (f := left m₁ (m₁.app ⊤ a b)) (g := left m₁ a ∘ₗ left m₁ b)
    (fun a' d b' => by rw [LinearMap.comp_apply, left_tmul, left_tmul, left_tmul, h]) x

theorem right_mul (h : ∀ x y z, m₀.app ⊤ (m₀.app ⊤ x y) z = m₀.app ⊤ x (m₀.app ⊤ y z))
    (a b : A₀.sections ⊤) (x : FreeBimodule A₀ A₁ Λ) :
    right m₀ (m₀.app ⊤ a b) x = right m₀ b (right m₀ a x) :=
  ext_tmul (f := right m₀ (m₀.app ⊤ a b)) (g := right m₀ b ∘ₗ right m₀ a)
    (fun a' d b' => by rw [LinearMap.comp_apply, right_tmul, right_tmul, right_tmul, h]) x

theorem left_right (a : A₁.sections ⊤) (b : A₀.sections ⊤) (x : FreeBimodule A₀ A₁ Λ) :
    left m₁ a (right m₀ b x) = right m₀ b (left m₁ a x) :=
  ext_tmul (f := left m₁ a ∘ₗ right m₀ b) (g := right m₀ b ∘ₗ left m₁ a) (fun a' d b' => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, right_tmul, left_tmul, left_tmul,
      right_tmul]) x

theorem grading_vacuum (h₀ : A₀.parity ⊤ e₀ = e₀) (h₁ : A₁.parity ⊤ e₁ = e₁) (d : Λ) :
    grading k (vacuum e₀ e₁ d) = (-1 : ℤ) ^ k • vacuum e₀ e₁ d := by
  refine (congrArg₂ (fun a b => a ⊗ₜ (((-1 : ℤ) ^ k • d) ⊗ₜ b)) h₁ h₀).trans ?_
  rcases neg_one_pow_eq_or ℤ k with h | h
  · rw [h, one_smul, one_smul]
    rfl
  · rw [h, neg_one_smul, neg_one_smul, TensorProduct.neg_tmul, TensorProduct.tmul_neg]
    rfl

end FreeBimodule

section

variable (m₀ : Bilinear A₀ A₀ A₀) (m₁ : Bilinear A₁ A₁ A₁) (k : ℕ) (R : Set (FreeBimodule A₀ A₁ Λ))

open FreeBimodule

/-- The free bimodule has a universal completion in which given elements become zero. -/
theorem ModuleSheaf.exists_completeBimodule (hS : S.IsPoint) :
    ∃ (V : ModuleSheaf S) (i : FreeBimodule A₀ A₁ Λ →ₗ[ℂ] V.sections ⊤) (l : Bilinear A₁ V V)
      (r : Bilinear V A₀ V), DenseRange i ∧ (∀ a x, l.app ⊤ a (i x) = i (left m₁ a x)) ∧
        (∀ b x, r.app ⊤ (i x) b = i (right m₀ b x)) ∧ (∀ x, V.parity ⊤ (i x) = i (grading k x)) ∧
        (∀ x ∈ R, i x = 0) ∧ ∀ {W : ModuleSheaf S} (l' : Bilinear A₁ W W) (r' : Bilinear W A₀ W)
          (G : FreeBimodule A₀ A₁ Λ →ₗ[ℂ] W.sections ⊤),
          (∀ a x, G (left m₁ a x) = l'.app ⊤ a (G x)) →
          (∀ b x, G (right m₀ b x) = r'.app ⊤ (G x) b) →
          (∀ x, G (grading k x) = W.parity ⊤ (G x)) → (∀ x ∈ R, G x = 0) →
            ∃ L : V.sections ⊤ →ₗ[ℂ] W.sections ⊤, Continuous L ∧ ∀ x, L (i x) = G x := by
  obtain ⟨N, _, _, _, _, _, _, _, _, i, φ, hi, hφ, hφi, hR, huniv⟩ := exists_completeModule
    ((left (A₀ := A₀) (Λ := Λ) m₁).coprod
      ((right m₀).coprod (LinearMap.toSpanSingleton ℂ _ (grading k)))) R
  have hφc (a) : Continuous (φ a) := hφ.comp (.prodMk_right a)
  have h₁ (a x) : φ (a, 0, 0) (i x) = i (left m₁ a x) := (hφi _ x).trans (by simp)
  have h₀ (b x) : φ (0, b, 0) (i x) = i (right m₀ b x) := (hφi _ x).trans (by simp)
  have hP (x) : φ (0, 0, 1) (i x) = i (grading k x) := (hφi _ x).trans (by simp)
  obtain ⟨V, j, hj⟩ := exists_pointModule hS (P := φ (0, 0, 1)) (hφc _)
    fun y => hi.induction_on y (isClosed_eq ((hφc _).comp (hφc _)) continuous_id) fun x => by
      rw [hP, hP, grading_grading]
  have k₁ (a n) : φ (0, 0, 1) (φ (a, 0, 0) n) = φ (A₁.parity ⊤ a, 0, 0) (φ (0, 0, 1) n) :=
    hi.induction_on n (isClosed_eq ((hφc _).comp (hφc _)) ((hφc _).comp (hφc _))) fun x => by
      rw [h₁, hP, hP, h₁, grading_left]
  have k₀ (b n) : φ (0, 0, 1) (φ (0, b, 0) n) = φ (0, A₀.parity ⊤ b, 0) (φ (0, 0, 1) n) :=
    hi.induction_on n (isClosed_eq ((hφc _).comp (hφc _)) ((hφc _).comp (hφc _))) fun x => by
      rw [h₀, hP, hP, h₀, grading_right]
  obtain ⟨l, hl⟩ := exists_bilinear_point hS (V := A₁) (V' := V) (W := V)
    (F := ((φ.comp (LinearMap.inl ℂ _ _)).compl₂ j.symm.toLinearMap).compr₂ j.toLinearMap)
    (j.continuous.comp (hφ.comp (.prodMk (.prodMk continuous_fst continuous_const)
      (j.symm.continuous.comp continuous_snd)))) fun a y => by
    obtain ⟨n, rfl⟩ := j.surjective y
    change V.parity ⊤ (j (φ (a, 0, 0) (j.symm (j n)))) =
      j (φ (A₁.parity ⊤ a, 0, 0) (j.symm (V.parity ⊤ (j n))))
    rw [j.symm_apply_apply, hj, hj, j.symm_apply_apply, k₁]
  obtain ⟨r, hr⟩ := exists_bilinear_point hS (V := V) (V' := A₀) (W := V)
    (F := (((φ.comp ((LinearMap.inr ℂ _ _).comp (LinearMap.inl ℂ _ _))).compl₂
      j.symm.toLinearMap).compr₂ j.toLinearMap).flip)
    (j.continuous.comp (hφ.comp (.prodMk (.prodMk continuous_const
      (.prodMk continuous_snd continuous_const)) (j.symm.continuous.comp continuous_fst))))
    fun y b => by
    obtain ⟨n, rfl⟩ := j.surjective y
    change V.parity ⊤ (j (φ (0, b, 0) (j.symm (j n)))) =
      j (φ (0, A₀.parity ⊤ b, 0) (j.symm (V.parity ⊤ (j n))))
    rw [j.symm_apply_apply, hj, hj, j.symm_apply_apply, k₀]
  refine ⟨V, j.toLinearMap ∘ₗ i, l, r, j.surjective.denseRange.comp hi j.continuous, fun a x => ?_,
    fun b x => ?_, fun x => (hj _).trans (congrArg j (hP x)),
    fun x hx => (congrArg j (hR x hx)).trans (map_zero j), fun {W} l' r' G hG₁ hG₀ hGP hGR => ?_⟩
  · rw [hl]
    exact congrArg j ((congrArg (φ _) (j.symm_apply_apply _)).trans (h₁ a x))
  · rw [hr]
    exact congrArg j ((congrArg (φ _) (j.symm_apply_apply _)).trans (h₀ b x))
  · obtain ⟨L, hL, hLi⟩ := huniv ((l'.app ⊤).coprod ((r'.app ⊤).flip.coprod
      (LinearMap.toSpanSingleton ℂ _ (W.parity ⊤)))) (((l'.continuous ⊤).comp
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).add
          (((r'.continuous ⊤).comp (continuous_snd.prodMk
            (continuous_fst.comp (continuous_snd.comp continuous_fst)))).add
              ((continuous_snd.comp (continuous_snd.comp continuous_fst)).smul
                ((W.continuous_parity ⊤).comp continuous_snd)))) G
      (fun a x => by simp [hG₁, hG₀, hGP]) hGR
    exact ⟨L ∘ₗ j.symm.toLinearMap, hL.comp j.symm.continuous,
      fun x => (congrArg L (j.symm_apply_apply _)).trans (hLi x)⟩

/-- The elements `v d` of a bimodule have degree `k` and commute with the pairs of elements of the
two algebras in `ρ`, up to the sign of the degree. -/
def ModuleSheaf.CommutesWith (ρ : Set (A₁.sections ⊤ × A₀.sections ⊤)) {V : ModuleSheaf S}
    (l : Bilinear A₁ V V) (r : Bilinear V A₀ V) (v : Λ →ₗ[ℂ] V.sections ⊤) : Prop :=
  ∀ d, V.HasDegree (v d) k ∧ ∀ p ∈ ρ, l.app ⊤ p.1 (v d) = (-1 : ℤ) ^ k • r.app ⊤ (v d) p.2

variable {m₀ m₁ k}

/-- **The universal bimodule** over two algebras over the point with generators of degree `k` that
commute with given pairs of elements.  Linear combinations of products with the generators are
dense. -/
theorem ModuleSheaf.exists_universal_bimodule (hS : S.IsPoint) {e₀ : A₀.sections ⊤}
    {e₁ : A₁.sections ⊤}
    (assoc₀ : ∀ x y z, m₀.app ⊤ (m₀.app ⊤ x y) z = m₀.app ⊤ x (m₀.app ⊤ y z))
    (one₀ : ∀ x, m₀.app ⊤ e₀ x = x ∧ m₀.app ⊤ x e₀ = x)
    (assoc₁ : ∀ x y z, m₁.app ⊤ (m₁.app ⊤ x y) z = m₁.app ⊤ x (m₁.app ⊤ y z))
    (one₁ : ∀ x, m₁.app ⊤ e₁ x = x ∧ m₁.app ⊤ x e₁ = x)
    (ρ : Set (A₁.sections ⊤ × A₀.sections ⊤)) :
    ∃ (V : ModuleSheaf S) (l : Bilinear A₁ V V) (r : Bilinear V A₀ V) (v : Λ →ₗ[ℂ] V.sections ⊤),
      IsBimodule m₀ e₀ m₁ e₁ l r ∧ CommutesWith k ρ l r v ∧
        Dense (Submodule.span ℂ {x | ∃ a d b, l.app ⊤ a (r.app ⊤ (v d) b) = x} :
          Set (V.sections ⊤)) ∧
        ∀ {W : ModuleSheaf S} (l' : Bilinear A₁ W W) (r' : Bilinear W A₀ W),
          IsBimodule m₀ e₀ m₁ e₁ l' r' → ∀ v' : Λ →ₗ[ℂ] W.sections ⊤, CommutesWith k ρ l' r' v' →
            ∃! L : Hom (.id S) V W, (∀ a x, L.app ⊤ (l.app ⊤ a x) = l'.app ⊤ a (L.app ⊤ x)) ∧
              (∀ x a, L.app ⊤ (r.app ⊤ x a) = r'.app ⊤ (L.app ⊤ x) a) ∧
                ∀ d, L.app ⊤ (v d) = v' d := by
  obtain ⟨V, i, l, r, hi, hl, hr, hP, hR, huniv⟩ := exists_completeBimodule m₀ m₁ k
    {x | ∃ p ∈ ρ, ∃ d : Λ, x = left m₁ p.1 (vacuum e₀ e₁ d) -
      (-1 : ℤ) ^ k • right m₀ p.2 (vacuum e₀ e₁ d)} hS
  have lc (a) : Continuous (l.app ⊤ a) := (l.continuous ⊤).comp (.prodMk_right a)
  have rc (b) : Continuous fun x => r.app ⊤ x b := (r.continuous ⊤).comp (.prodMk_left b)
  have hv (a b d) : i (a ⊗ₜ (d ⊗ₜ b)) = l.app ⊤ a (r.app ⊤ (i (vacuum e₀ e₁ d)) b) := by
    rw [hr, hl]
    exact congrArg i (congrArg₂ (fun a b => a ⊗ₜ (d ⊗ₜ b)) (one₁ a).2 (one₀ b).1).symm
  refine ⟨V, l, r, i ∘ₗ vacuum e₀ e₁, ⟨fun x => ⟨?_, ?_⟩, fun a b x => ?_, fun x a b => ?_,
    fun a x b => ?_⟩, fun d => ⟨?_, fun p hp => ?_⟩, ?_, fun {W} l' r' hW v' hv' => ?_⟩
  · exact hi.induction_on x (isClosed_eq (lc _) continuous_id) fun x =>
      (hl _ _).trans (congrArg i (left_one (fun a => (one₁ a).1) x))
  · exact hi.induction_on x (isClosed_eq (rc _) continuous_id) fun x =>
      (hr _ _).trans (congrArg i (right_one (fun b => (one₀ b).2) x))
  · exact hi.induction_on x (isClosed_eq (lc _) ((lc _).comp (lc _))) fun x => by
      rw [hl, hl, hl, left_mul assoc₁]
  · exact hi.induction_on x (isClosed_eq (rc _) ((rc _).comp (rc _))) fun x => by
      rw [hr, hr, hr, right_mul assoc₀]
  · exact hi.induction_on x (isClosed_eq ((lc _).comp (rc _)) ((rc _).comp (lc _))) fun x => by
      rw [hr, hl, hl, hr, left_right]
  · exact (hP _).trans ((congrArg i (grading_vacuum k (m₀.parity_one one₀) (m₁.parity_one one₁)
      d)).trans (map_zsmul i _ _))
  · have h := hR _ ⟨p, hp, d, rfl⟩
    rw [map_sub, map_zsmul, sub_eq_zero] at h
    exact (hl _ _).trans (h.trans (congrArg _ (hr _ _).symm))
  · refine Dense.mono ?_ hi
    rintro _ ⟨x, rfl⟩
    refine (Submodule.Quotient.mk_eq_zero _).1 (ext_tmul (f := Submodule.mkQ _ ∘ₗ i) (g := 0)
      (fun a d b => (Submodule.Quotient.mk_eq_zero _).2 ?_) x)
    exact Submodule.subset_span ⟨a, d, b, (hv a b d).symm⟩
  · let G : FreeBimodule A₀ A₁ Λ →ₗ[ℂ] W.sections ⊤ :=
      TensorProduct.lift ((l'.app ⊤).compl₂ (TensorProduct.lift ((r'.app ⊤) ∘ₗ v')))
    have hGv (d) : G (vacuum e₀ e₁ d) = v' d :=
      (hW.1 (r'.app ⊤ (v' d) e₀)).1.trans (hW.1 (v' d)).2
    have hG₁ (a x) : G (left m₁ a x) = l'.app ⊤ a (G x) :=
      ext_tmul (f := G ∘ₗ left m₁ a) (g := l'.app ⊤ a ∘ₗ G) (fun a' d b => hW.2.1 _ _ _) x
    have hG₀ (b x) : G (right m₀ b x) = r'.app ⊤ (G x) b :=
      ext_tmul (f := G ∘ₗ right m₀ b) (g := (r'.app ⊤).flip b ∘ₗ G) (fun a d b' =>
        (congrArg (l'.app ⊤ a) (hW.2.2.1 _ _ _)).trans (hW.2.2.2 _ _ _)) x
    have hGP (x) : G (grading k x) = W.parity ⊤ (G x) :=
      ext_tmul (f := G ∘ₗ grading k) (g := W.parity ⊤ ∘ₗ G) (fun a d b => by
        refine Eq.trans ?_ (l'.app_parity ⊤ _ _).symm
        refine congrArg (l'.app ⊤ _) (Eq.trans ?_ (r'.app_parity ⊤ _ _).symm)
        exact congrArg (fun y => r'.app ⊤ y _) ((map_zsmul v' _ d).trans (hv' d).1.symm)) x
    obtain ⟨L, hLc, hL⟩ := huniv l' r' G hG₁ hG₀ hGP fun x ⟨p, hp, d, hx⟩ => by
      rw [hx, map_sub, map_zsmul, hG₁, hG₀, hGv, (hv' d).2 p hp, sub_self]
    have hS' (U : Opens S.space) (x) (hx : x ∈ U) : U = ⊤ :=
      hS.2.2.elim fun s => top_unique fun y _ => Subsingleton.elim x y ▸ hx
    obtain ⟨F, hF, hF'⟩ := existsUnique_hom_point (V := V) (W := W) hS' hS.exists_eq_algebraMap hLc
      fun x => hi.induction_on x (isClosed_eq (hLc.comp (V.continuous_parity ⊤))
        ((W.continuous_parity ⊤).comp hLc)) fun x => by rw [hP, hL, hL, hGP]
    have hFi (x) : F.app ⊤ (i x) = G x := (hF _).trans (hL x)
    refine ⟨F, ⟨fun a x => ?_, fun x a => ?_, fun d => (hFi _).trans (hGv d)⟩, fun F' hF'' => ?_⟩
    · refine hi.induction_on x (isClosed_eq ((F.continuous ⊤).comp (lc a))
        (((l'.continuous ⊤).comp (.prodMk_right a)).comp (F.continuous ⊤))) fun x => ?_
      rw [hl, hFi, hFi, hG₁]
    · refine hi.induction_on x (isClosed_eq ((F.continuous ⊤).comp (rc a))
        (((r'.continuous ⊤).comp (.prodMk_left a)).comp (F.continuous ⊤))) fun x => ?_
      rw [hr, hFi, hFi, hG₀]
    · refine hF' F' fun x => hi.induction_on x (isClosed_eq (F'.continuous ⊤) hLc) fun x =>
        Eq.trans ?_ (hL x).symm
      refine ext_tmul (f := (F'.linearMap ⊤).restrictScalars ℂ ∘ₗ i) (g := G) (fun a d b => ?_) x
      change F'.app ⊤ (i (a ⊗ₜ (d ⊗ₜ b))) = l'.app ⊤ a (r'.app ⊤ (v' d) b)
      rw [hv, hF''.1, hF''.2.1]
      exact congrArg (fun y => l'.app ⊤ a (r'.app ⊤ y b)) (hF''.2.2 d)

end

namespace Bordism

variable {Y₀ Y₁ : Collar S} (B : Bordism Y₀ Y₁) {m₀ : Bilinear A₀ A₀ A₀} {e₀ : A₀.sections ⊤}
  {j₀ : Y₀.core.oddFunctions ⊤ →ₗ[ℂ] A₀.sections ⊤} {m₁ : Bilinear A₁ A₁ A₁} {e₁ : A₁.sections ⊤}
  {j₁ : Y₁.core.oddFunctions ⊤ →ₗ[ℂ] A₁.sections ⊤}

theorem exists_isFockModule_dense (h₀ : Y₀.IsCliffordAlgebra m₀ e₀ j₀)
    (h₁ : Y₁.IsCliffordAlgebra m₁ e₁ j₁) :
    ∃ (V : ModuleSheaf S) (l : Bilinear A₁ V V) (r : Bilinear V A₀ V)
      (v : (B.closedSpinors [⋀^Fin (finrank ℂ B.closedSpinors)]→ₗ[ℂ] ℂ) →ₗ[ℂ] V.sections ⊤),
      B.IsFockModule m₀ e₀ j₀ m₁ e₁ j₁ l r v ∧
        Dense (Submodule.span ℂ {x | ∃ a d b, l.app ⊤ a (r.app ⊤ (v d) b) = x} :
          Set (V.sections ⊤)) := by
  obtain ⟨V, l, r, v, hV, hv, hd, huniv⟩ := exists_universal_bimodule
    (Λ := B.closedSpinors [⋀^Fin (finrank ℂ B.closedSpinors)]→ₗ[ℂ] ℂ)
    (k := finrank ℂ B.closedSpinors) h₀.1 h₀.2.1.1 h₀.2.1.2.1 h₁.2.1.1 h₁.2.1.2.1
    {p | ∃ a₁ a₀, B.IsBoundaryValue a₁ a₀ ∧ (j₁ a₁, j₀ a₀) = p}
  refine ⟨V, l, r, v, ⟨h₀, h₁, rfl, hV, fun d => ⟨(hv d).1, fun a₁ a₀ h => (hv d).2 _ ⟨a₁, a₀, h,
    rfl⟩⟩, fun l' r' hW v' hv' => huniv l' r' hW v' fun d => ⟨(hv' d).1, ?_⟩⟩, hd⟩
  rintro _ ⟨a₁, a₀, h, rfl⟩
  exact (hv' d).2 a₁ a₀ h

/-- **Every bordism over the point has a Fock module.** -/
theorem exists_isFockModule (h₀ : Y₀.IsCliffordAlgebra m₀ e₀ j₀)
    (h₁ : Y₁.IsCliffordAlgebra m₁ e₁ j₁) :
    ∃ (V : ModuleSheaf S) (l : Bilinear A₁ V V) (r : Bilinear V A₀ V)
      (v : (B.closedSpinors [⋀^Fin (finrank ℂ B.closedSpinors)]→ₗ[ℂ] ℂ) →ₗ[ℂ] V.sections ⊤),
      B.IsFockModule m₀ e₀ j₀ m₁ e₁ j₁ l r v :=
  let ⟨V, l, r, v, h, _⟩ := B.exists_isFockModule_dense h₀ h₁
  ⟨V, l, r, v, h⟩

variable {B}

/-- The Fock module of a bordism is generated by its vacua: linear combinations of their products
with elements of the two Clifford algebras are dense. -/
theorem IsFockModule.dense {V : ModuleSheaf S} {l : Bilinear A₁ V V} {r : Bilinear V A₀ V} {k : ℕ}
    {v : (B.closedSpinors [⋀^Fin k]→ₗ[ℂ] ℂ) →ₗ[ℂ] V.sections ⊤}
    (h : B.IsFockModule m₀ e₀ j₀ m₁ e₁ j₁ l r v) :
    Dense (Submodule.span ℂ {x | ∃ a d b, l.app ⊤ a (r.app ⊤ (v d) b) = x} :
          Set (V.sections ⊤)) := by
  obtain ⟨h₀, h₁, rfl, hV, hv, huniv⟩ := h
  obtain ⟨V', l', r', v', ⟨-, -, -, hV', hv', huniv'⟩, hd⟩ := B.exists_isFockModule_dense h₀ h₁
  obtain ⟨L, ⟨hLl, hLr, hLv⟩, -⟩ := huniv' l r hV v hv
  obtain ⟨K, ⟨hKl, hKr, hKv⟩, -⟩ := huniv l' r' hV' v' hv'
  have hLK (x) : L.app ⊤ (K.app ⊤ x) = x :=
    congrArg (fun f => f.app ⊤ x) ((huniv l r hV v hv).unique (y₁ := L.comp K) (y₂ := .id V)
      ⟨fun a x => (congrArg (L.app ⊤) (hKl a x)).trans (hLl _ _),
        fun x a => (congrArg (L.app ⊤) (hKr x a)).trans (hLr _ _),
          fun d => (congrArg (L.app ⊤) (hKv d)).trans (hLv d)⟩
      ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩)
  refine ((Function.Surjective.denseRange fun x => ⟨_, hLK x⟩).dense_image (L.continuous ⊤)
    hd).mono ?_
  refine (Submodule.map_span_le ((L.linearMap ⊤).restrictScalars ℂ) _ _).2 ?_
  rintro _ ⟨a, d, b, rfl⟩
  exact Submodule.subset_span ⟨a, d, b, by rw [← hLv, ← hLr, ← hLl]; rfl⟩

end Bordism

end FurtherTheory

end
