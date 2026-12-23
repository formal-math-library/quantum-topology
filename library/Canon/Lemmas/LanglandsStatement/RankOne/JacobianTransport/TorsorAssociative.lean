import Canon.Lemmas.LanglandsStatement.RankOne.JacobianTransport.TorsorAddition

/-!
# The addition of a torsor over an abelian variety is associative

The two ways of adding three points differ by an invertible function of the three summands and
the parameter, which comes from the parameter alone, and is `1` at zero.

## Main results

* `AlgebraicGeometry.SchemeTorsor.Addition.assoc`: associativity.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open scoped MonObj

namespace AlgebraicGeometry.SchemeTorsor.Addition

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {A V : Over (Spec (CommRingCat.of k))}
  {E : SchemeTorsor (multiplicativeGroup k) (A ⊗ V)}

/-- The triples of points of `E` over one point of the base. -/
abbrev triples (E : SchemeTorsor (multiplicativeGroup k) (A ⊗ V)) :
    Over (Spec (CommRingCat.of k)) :=
  Limits.pullback (Limits.pullback.fst (E.proj ≫ snd A V) (E.proj ≫ snd A V) ≫ E.proj ≫ snd A V)
    (E.proj ≫ snd A V)

/-- The three points of `A` below a triple, with the point of the base. -/
abbrev tripleBase (E : SchemeTorsor (multiplicativeGroup k) (A ⊗ V)) :
    triples E ⟶ ((A ⊗ A) ⊗ A) ⊗ V :=
  lift (lift (Limits.pullback.fst _ _ ≫ pairBase E ≫ fst _ _)
    (Limits.pullback.snd _ _ ≫ E.proj ≫ fst A V))
    (Limits.pullback.fst _ _ ≫ Limits.pullback.fst _ _ ≫ E.proj ≫ snd A V)

/-- Triples have local sections over triples of points of the product. -/
theorem exists_sectionCover_triples (E : SchemeTorsor (multiplicativeGroup k) (A ⊗ V)) :
    ∃ (I : Type u) (U : I → (((A ⊗ A) ⊗ A) ⊗ V).left.Opens), IsOpenCover U ∧
      ∀ i, ∃ σ : openOver (U i) ⟶ triples E, σ ≫ tripleBase E = openι (U i) := by
  obtain ⟨I, U, hU, hσ⟩ := exists_sectionCover_pairs E
  obtain ⟨U', hU', hσ'⟩ := E.exists_sectionCover
  let f₁ : ((A ⊗ A) ⊗ A) ⊗ V ⟶ (A ⊗ A) ⊗ V := lift (fst _ _ ≫ fst (A ⊗ A) A) (snd _ _)
  let f₂ : ((A ⊗ A) ⊗ A) ⊗ V ⟶ A ⊗ V := lift (fst _ _ ≫ snd (A ⊗ A) A) (snd _ _)
  refine ⟨I × (A ⊗ V).left, fun i => f₁.left ⁻¹ᵁ U i.1 ⊓ f₂.left ⁻¹ᵁ U' i.2,
    top_le_iff.1 fun y _ => ?_, fun i => ?_⟩
  · obtain ⟨a, ha⟩ := hU.exists_mem (f₁.left y)
    obtain ⟨b, hb⟩ := hU'.exists_mem (f₂.left y)
    exact Opens.mem_iSup.2 ⟨(a, b), ha, hb⟩
  · let O := f₁.left ⁻¹ᵁ U i.1 ⊓ f₂.left ⁻¹ᵁ U' i.2
    obtain ⟨q₁, hq₁, -⟩ := openOver_lift (U i.1) (openι O ≫ f₁) (by
      rintro _ ⟨z, rfl⟩
      exact ((Scheme.Opens.ι_preimage_self O).ge (Set.mem_univ z)).1)
    obtain ⟨q₂, hq₂, -⟩ := openOver_lift (U' i.2) (openι O ≫ f₂) (by
      rintro _ ⟨z, rfl⟩
      exact ((Scheme.Opens.ι_preimage_self O).ge (Set.mem_univ z)).2)
    obtain ⟨σ₁, hσ₁⟩ := hσ i.1
    obtain ⟨σ₂, hσ₂⟩ := hσ' i.2
    have e₁ : (q₁ ≫ σ₁) ≫ pairBase E = openι O ≫ f₁ := by rw [Category.assoc, hσ₁, hq₁]
    have e₂ : (q₂ ≫ σ₂) ≫ E.proj = openι O ≫ f₂ := by rw [Category.assoc, hσ₂, hq₂]
    have e₁v : (q₁ ≫ σ₁) ≫ Limits.pullback.fst _ _ ≫ E.proj ≫ snd A V =
        openι O ≫ snd _ V := by
      have e := congrArg (fun r => r ≫ snd _ V) e₁
      simpa [pairBase, f₁] using e
    refine ⟨Limits.pullback.lift (q₁ ≫ σ₁) (q₂ ≫ σ₂) ?_, ?_⟩
    · rw [e₁v, ← Category.assoc, e₂]
      simp [f₂]
    · change _ = openι O
      simp only [tripleBase, comp_lift, Limits.pullback.lift_fst_assoc,
        Limits.pullback.lift_snd_assoc]
      rw [← Category.assoc (q₁ ≫ σ₁) (pairBase E), e₁, ← Category.assoc (q₂ ≫ σ₂) E.proj, e₂,
        e₁v]
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext <;> simp [f₁, f₂]
      · simp

variable [GrpObj A] {e₀ : V ⟶ E.tot} (Φ : E.Addition e₀)

/-- The sum lies over the point of the base of its summands. -/
theorem add_proj_snd {Z : Over (Spec (CommRingCat.of k))} (p q : Z ⟶ E.tot) (h) :
    Φ.add p q h ≫ E.proj ≫ snd A V = p ≫ E.proj ≫ snd A V := by
  rw [← Category.assoc, Φ.add_proj, lift_snd]

/-- The sum lies over the sum of the points of the abelian variety below its summands. -/
theorem add_proj_fst {Z : Over (Spec (CommRingCat.of k))} (p q : Z ⟶ E.tot) (h) :
    Φ.add p q h ≫ E.proj ≫ fst A V =
      (p ≫ E.proj ≫ fst A V) * (q ≫ E.proj ≫ fst A V) := by
  rw [← Category.assoc, Φ.add_proj, lift_fst]

/-- Sums of equal summands are equal. -/
theorem add_congr {Z : Over (Spec (CommRingCat.of k))} {p p' q q' : Z ⟶ E.tot} (hp : p = p')
    (hq : q = q') (h) (h') : Φ.add p q h = Φ.add p' q' h' := by
  subst hp hq
  rfl

/-- **The addition is associative.** -/
theorem assoc [IsAlgClosed k] [IsAbelianVariety A] (he₀ : e₀ ≫ E.proj = lift 1 (𝟙 V))
    {Z : Over (Spec (CommRingCat.of k))} (p q r : Z ⟶ E.tot)
    (hpq : p ≫ E.proj ≫ snd A V = q ≫ E.proj ≫ snd A V)
    (hqr : q ≫ E.proj ≫ snd A V = r ≫ E.proj ≫ snd A V) :
    Φ.add (Φ.add p q hpq) r (by rw [Φ.add_proj_snd, hpq, hqr]) =
      Φ.add p (Φ.add q r hqr) (by rw [Φ.add_proj_snd, hpq]) := by
  let P₀ : triples E ⟶ E.tot := Limits.pullback.fst _ _ ≫ Limits.pullback.fst _ _
  let Q₀ : triples E ⟶ E.tot := Limits.pullback.fst _ _ ≫ Limits.pullback.snd _ _
  let R₀ : triples E ⟶ E.tot := Limits.pullback.snd _ _
  let v : ∀ {Z'} (_ : Z' ⟶ E.tot), Z' ⟶ V := fun x => x ≫ E.proj ≫ snd A V
  have hPQ : v P₀ = v Q₀ := by
    simp only [v, P₀, Q₀, Category.assoc]
    exact congrArg _ Limits.pullback.condition
  have hPR : v P₀ = v R₀ := by
    simp only [v, P₀, R₀, Category.assoc]
    exact Limits.pullback.condition
  have hQR : v Q₀ = v R₀ := hPQ.symm.trans hPR
  -- the two sums of three points, as functions of the points
  let L : ∀ {Z'} (x y z : Z' ⟶ E.tot), v x = v y → v y = v z → (Z' ⟶ E.tot) :=
    fun x y z hxy hyz => Φ.add (Φ.add x y hxy) z (by rw [Φ.add_proj_snd]; exact hxy.trans hyz)
  let M : ∀ {Z'} (x y z : Z' ⟶ E.tot), v x = v y → v y = v z → (Z' ⟶ E.tot) :=
    fun x y z hxy hyz => Φ.add x (Φ.add y z hyz) (by rw [Φ.add_proj_snd]; exact hxy)
  have hLM : ∀ {Z'} (x y z : Z' ⟶ E.tot) (hxy) (hyz),
      L x y z hxy hyz ≫ E.proj = M x y z hxy hyz ≫ E.proj := fun x y z hxy hyz => by
    simp only [L, M, Φ.add_proj, Φ.add_proj_fst, Φ.add_proj_snd, mul_assoc]
  let d : triples E ⟶ multiplicativeGroup k :=
    E.fibreQuotient (L P₀ Q₀ R₀ hPQ hQR) (M P₀ Q₀ R₀ hPQ hQR) (hLM _ _ _ _ _)
  have hcomp : ∀ {Z' Z''} (w : Z'' ⟶ Z') {x y : Z' ⟶ E.tot}, v x = v y →
      v (w ≫ x) = v (w ≫ y) := by
    intro Z' Z'' w x y h
    simp only [v, Category.assoc] at h ⊢
    rw [h]
  have hd : ∀ {Z'} (w : Z' ⟶ triples E),
      lift (L (w ≫ P₀) (w ≫ Q₀) (w ≫ R₀) (hcomp w hPQ) (hcomp w hQR)) (w ≫ d) ≫ E.act =
        M (w ≫ P₀) (w ≫ Q₀) (w ≫ R₀) (hcomp w hPQ) (hcomp w hQR) := fun w => by
    have e := congrArg (w ≫ ·) (E.act_fibreQuotient _ _ (hLM P₀ Q₀ R₀ hPQ hQR))
    simp only [comp_lift_assoc, L, M, Φ.comp_add] at e ⊢
    exact e
  -- translates of the three points translate both sums alike
  have hshift : ∀ {Z'} (x y z x' y' z' : Z' ⟶ E.tot) (g₁ g₂ g₃ : Z' ⟶ multiplicativeGroup k)
      (hxy) (hyz) (hxy') (hyz'),
      lift x g₁ ≫ E.act = x' → lift y g₂ ≫ E.act = y' → lift z g₃ ≫ E.act = z' →
      L x' y' z' hxy' hyz' =
          lift (lift (lift (L x y z hxy hyz) g₁ ≫ E.act) g₂ ≫ E.act) g₃ ≫ E.act ∧
        M x' y' z' hxy' hyz' =
          lift (lift (lift (M x y z hxy hyz) g₁ ≫ E.act) g₂ ≫ E.act) g₃ ≫ E.act := by
    intro Z' x y z x' y' z' g₁ g₂ g₃ hxy hyz hxy' hyz' ex ey ez
    subst ex ey ez
    have hv : ∀ (s : Z' ⟶ E.tot) (g : Z' ⟶ multiplicativeGroup k),
        (lift s g ≫ E.act) ≫ E.proj ≫ snd A V = s ≫ E.proj ≫ snd A V := act_proj_snd
    constructor
    · simp only [L]
      rw [Φ.add_act_right _ _ g₃
        (by rw [Φ.add_proj_snd, hv]; exact hxy.trans hyz)]
      congr 1
      congr 1
      rw [Φ.add_congr (Φ.add_act_right _ _ g₂ (by rw [hv]; exact hxy) hxy') rfl _
          (by rw [hv, Φ.add_proj_snd, hv]; exact hxy.trans hyz),
        Φ.add_act_left _ _ g₂
          (by rw [Φ.add_proj_snd, hv]; exact hxy.trans hyz),
        Φ.add_congr (Φ.add_act_left _ _ g₁ hxy _) rfl _
          (by rw [hv, Φ.add_proj_snd]; exact hxy.trans hyz),
        Φ.add_act_left _ _ g₁]
    · simp only [M]
      rw [Φ.add_congr rfl (Φ.add_act_right _ _ g₃ (by rw [hv]; exact hyz) hyz') _
          (by rw [hv, hv, Φ.add_proj_snd, hv]; exact hxy),
        Φ.add_act_right _ _ g₃ (by rw [hv, Φ.add_proj_snd, hv]; exact hxy)]
      congr 1
      congr 1
      rw [Φ.add_congr rfl (Φ.add_act_left _ _ g₂ hyz _) _
          (by rw [hv, hv, Φ.add_proj_snd]; exact hxy),
        Φ.add_act_right _ _ g₂ (by rw [hv, Φ.add_proj_snd]; exact hxy),
        Φ.add_act_left _ _ g₁]
  obtain ⟨I, U, hU, hσ⟩ := exists_sectionCover_triples E
  obtain ⟨c, hc, -⟩ := existsUnique_descend (tripleBase E) hU hσ d fun Z' a b hab => by
    have e₁ := congrArg (fun s => s ≫ fst _ _ ≫ fst _ _ ≫ fst A A) hab
    have e₂ := congrArg (fun s => s ≫ fst _ _ ≫ fst _ _ ≫ snd A A) hab
    have e₃ := congrArg (fun s => s ≫ fst _ _ ≫ snd _ A) hab
    have e₄ := congrArg (fun s => s ≫ snd _ V) hab
    simp only [tripleBase, pairBase, Category.assoc, lift_fst_assoc, lift_fst, lift_snd]
      at e₁ e₂ e₃ e₄
    have k₁ : (a ≫ P₀) ≫ E.proj = (b ≫ P₀) ≫ E.proj := by
      apply CartesianMonoidalCategory.hom_ext
      · simpa [P₀] using e₁
      · simpa [P₀] using e₄
    have k₂ : (a ≫ Q₀) ≫ E.proj = (b ≫ Q₀) ≫ E.proj := by
      apply CartesianMonoidalCategory.hom_ext
      · simpa [Q₀] using e₂
      · have hQ : Q₀ ≫ E.proj ≫ snd A V = P₀ ≫ E.proj ≫ snd A V := hPQ.symm
        simp only [Category.assoc, hQ]
        simpa [P₀] using e₄
    have k₃ : (a ≫ R₀) ≫ E.proj = (b ≫ R₀) ≫ E.proj := by
      apply CartesianMonoidalCategory.hom_ext
      · simpa [R₀] using e₃
      · have hR : R₀ ≫ E.proj ≫ snd A V = P₀ ≫ E.proj ≫ snd A V := hPR.symm
        simp only [Category.assoc, hR]
        simpa [P₀] using e₄
    obtain ⟨g₁, hg₁, -⟩ := E.existsUnique_act _ _ k₁
    obtain ⟨g₂, hg₂, -⟩ := E.existsUnique_act _ _ k₂
    obtain ⟨g₃, hg₃, -⟩ := E.existsUnique_act _ _ k₃
    obtain ⟨eL, eM⟩ := hshift (a ≫ P₀) (a ≫ Q₀) (a ≫ R₀) (b ≫ P₀) (b ≫ Q₀) (b ≫ R₀) g₁ g₂ g₃
      (hcomp a hPQ) (hcomp a hQR) (hcomp b hPQ) (hcomp b hQR) hg₁ hg₂ hg₃
    refine (E.eq_fibreQuotient (hLM (b ≫ P₀) (b ≫ Q₀) (b ≫ R₀) (hcomp b hPQ) (hcomp b hQR))
      (g := a ≫ d) ?_).trans (E.eq_fibreQuotient _ (hd b)).symm
    rw [eL, eM, act_act_comm _ _ g₃, act_act_comm _ _ g₂, act_act_comm _ _ g₁, hd a]
  have hzero : ∀ {Z'} (a b e : Z' ⟶ A) (t : Z' ⟶ V), lift (lift (lift a b) e) t ≫ c = 1 := by
    intro Z' a b e t
    let φ₁ : A ⊗ ((A ⊗ A) ⊗ V) ⟶ ((A ⊗ A) ⊗ A) ⊗ V := lift (lift (lift (fst _ _)
      (snd _ _ ≫ fst _ V ≫ fst A A)) (snd _ _ ≫ fst _ V ≫ snd A A)) (snd _ _ ≫ snd _ V)
    let φ₂ : A ⊗ ((A ⊗ A) ⊗ V) ⟶ ((A ⊗ A) ⊗ A) ⊗ V := lift (lift (lift
      (snd _ _ ≫ fst _ V ≫ fst A A) (fst _ _)) (snd _ _ ≫ fst _ V ≫ snd A A)) (snd _ _ ≫ snd _ V)
    let φ₃ : A ⊗ ((A ⊗ A) ⊗ V) ⟶ ((A ⊗ A) ⊗ A) ⊗ V := lift (lift (lift
      (snd _ _ ≫ fst _ V ≫ fst A A) (snd _ _ ≫ fst _ V ≫ snd A A)) (fst _ _)) (snd _ _ ≫ snd _ V)
    have s₁ := IsAbelianVariety.lift_comp_eq (φ₁ ≫ c) a (lift (lift b e) t)
    have s₂ := IsAbelianVariety.lift_comp_eq (φ₂ ≫ c) b (lift (lift (1 : Z' ⟶ A) e) t)
    have s₃ := IsAbelianVariety.lift_comp_eq (φ₃ ≫ c) e
      (lift (lift (1 : Z' ⟶ A) (1 : Z' ⟶ A)) t)
    simp only [φ₁, φ₂, φ₃, comp_lift_assoc, comp_lift, lift_fst, lift_snd, lift_fst_assoc,
      lift_snd_assoc] at s₁ s₂ s₃
    rw [s₁, s₂, s₃]
    let z₀ : V ⟶ triples E := Limits.pullback.lift (Limits.pullback.lift e₀ e₀ rfl) e₀
      (by rw [Limits.pullback.lift_fst_assoc])
    have hz : z₀ ≫ tripleBase E = lift (lift (lift 1 1) 1) (𝟙 V) := by
      simp [z₀, tripleBase, pairBase, comp_lift, reassoc_of% he₀]
    have hp₀ : z₀ ≫ P₀ = e₀ := by simp [z₀, P₀]
    have hq₀ : z₀ ≫ Q₀ = e₀ := by simp [z₀, Q₀]
    have hr₀ : z₀ ≫ R₀ = e₀ := by simp [z₀, R₀]
    have e' := hd z₀
    have hd₀ : z₀ ≫ d = 1 := by
      simp only [L, M, hp₀, hq₀, hr₀, Φ.zero_add_zero] at e'
      exact (E.eq_fibreQuotient rfl e').trans
        (E.eq_fibreQuotient rfl (E.action.act_one_point e₀)).symm
    have e'' := congrArg (t ≫ ·) ((congrArg (· ≫ c) hz.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (z₀ ≫ ·) hc).trans hd₀)))
    simpa [comp_lift_assoc, comp_lift, MonObj.comp_one] using e''
  let w : Z ⟶ triples E := Limits.pullback.lift (Limits.pullback.lift p q hpq) r
    (by rw [Limits.pullback.lift_fst_assoc, hpq, hqr])
  have hp : w ≫ P₀ = p := by simp [w, P₀]
  have hq : w ≫ Q₀ = q := by simp [w, Q₀]
  have hr : w ≫ R₀ = r := by simp [w, R₀]
  have hdw : w ≫ d = 1 := by
    rw [← hc]
    simp only [tripleBase, pairBase, comp_lift_assoc, comp_lift, lift_fst]
    exact hzero _ _ _ _
  have e := hd w
  simp only [L, M, hp, hq, hr, hdw, E.action.act_one_point] at e
  exact e

end AlgebraicGeometry.SchemeTorsor.Addition

end
