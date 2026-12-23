import Canon.Lemmas.FurtherNotions.FermionTwist.PointFermion
import Canon.Lemmas.Supergeometry.Line.TwistAlgebra

/-!
# The Fock spaces of bordisms over points are their Fock modules

## Main results

* `FurtherNotions.isFockModule_fockVacuum`: the Fock space of a bordism is its Fock module.
* `FurtherNotions.bijective_fockVacuum`: the Fock space of a closed manifold consists of its vacua.
-/

open TopologicalSpace Supermanifold Module

noncomputable section

namespace FurtherNotions

open LineBordism EndValues

namespace EndValues

variable {K A₀ A₁ H N : Type*} [Field K] [NeZero (2 : K)] [AddCommGroup A₀] [Module K A₀]
  [AddCommGroup A₁] [Module K A₁] [AddCommGroup H] [Module K H] [AddCommGroup N] [Module K N]
  [FiniteDimensional K N] {b₀ : LinearMap.BilinForm K A₀} {b₁ : LinearMap.BilinForm K A₁}
  {E : EndValues b₁ b₀ H} {κ : N →ₗ[K] Dual K (Dual K H)} (hκ : E.filling.IsKernel κ) {k : ℕ}
  (hk : finrank K N = k)

/-- Boundary values commute with the vacua. -/
theorem act_left_vacuum {a₁ : A₁} {a₀ : A₀} (h : ∃ x, E.outgoing x = a₁ ∧ E.incoming x = a₀) (d) :
    Fock.act _ (a₁, 0) (Fock.vacuum hκ hk d) =
      (-1 : ℤ) ^ k • -Fock.act _ (0, a₀) (Fock.parity _ (Fock.vacuum hκ hk d)) := by
  have h := Fock.act_vacuum hκ hk ((pair_eq_zero_iff (a := (a₁, a₀))).2 h) d
  rw [show (a₁, a₀) = (a₁, 0) + (0, a₀) by rw [Prod.mk_add_mk, add_zero, zero_add], map_add,
    LinearMap.add_apply] at h
  rw [Fock.parity_vacuum, map_zsmul, smul_neg, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow,
    one_smul]
  exact eq_neg_of_add_eq_zero_left h

/-- The anticommutators of spinors. -/
theorem act_spinor_add_act_spinor {I : EndValues b₁ b₁ H} (a b : A₁) :
    Fock.act _ (a, 0) (I.spinor b) + Fock.act _ (b, 0) (I.spinor a) =
      (2 * b₁ a b) • Fock.one I.filling := by
  have h := Fock.act_act (D := I.filling) ((a, 0) + (b, 0)) (Fock.one _)
  rw [map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, map_add, Fock.act_act,
    Fock.act_act] at h
  have e := polar_endsForm I.isSymm_outgoing I.isSymm_incoming (a, 0) (b, 0)
  rw [map_zero, sub_zero] at e
  rw [← e, QuadraticMap.polar, sub_smul, sub_smul, ← h]
  change _ = _ + _ - _ - _
  abel

/-- The Fock space of a closed manifold consists of its vacua. -/
theorem bijective_vacuum {A₀ A₁ H N : Type*} [AddCommGroup A₀] [Module ℝ A₀] [AddCommGroup A₁]
    [Module ℝ A₁] [AddCommGroup H] [Module ℝ H] [AddCommGroup N] [Module ℝ N]
    [FiniteDimensional ℝ H] [FiniteDimensional ℝ N] [Subsingleton A₀] [Subsingleton A₁]
    {b₀ : LinearMap.BilinForm ℝ A₀} {b₁ : LinearMap.BilinForm ℝ A₁} {E : EndValues b₁ b₀ H}
    {κ : N →ₗ[ℝ] Dual ℝ (Dual ℝ H)} (hκ : E.filling.IsKernel κ) {k : ℕ} (hk : finrank ℝ N = k) :
    Function.Bijective (Fock.vacuum hκ hk) := by
  have h (v : A₁ × A₀) (x) : Fock.act E.filling v x = 0 := by
    rw [Subsingleton.elim v 0, map_zero, LinearMap.zero_apply]
  have hs : Function.Surjective (Fock.vacuum hκ hk) := LinearMap.range_eq_top.1
    (eq_top_of_vacuum_mem hκ hk (fun d => ⟨d, rfl⟩) (fun a x _ => (h _ x).symm ▸ zero_mem _)
      fun a x _ => (h _ _).symm ▸ zero_mem _)
  refine ⟨?_, hs⟩
  have h₁ := finrank_alternatingMap hk
  have := Module.finite_of_finrank_eq_succ h₁
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (le_antisymm ?_
    (LinearMap.finrank_le_finrank_of_surjective hs))).2 hs
  exact h₁.trans_le ((Nat.one_le_two_pow).trans (Fock.two_pow_le_finrank E.filling))

end EndValues

variable {S : Supermanifold.{0}} (hS : S.IsPoint) (s : S.space) {Y Y₀ Y₁ : LineObject S}

theorem parity_fockSpinor (a : Y.Spinor) : (fockSystem Y.refl).sheaf.parity ⊤
    (fockSpinor hS s Y a) = (-1 : ℤ) ^ 1 • fockSpinor hS s Y a := by
  rw [pow_one, neg_one_smul, fockSpinor_apply]
  exact (parity_fockGlobal hS s _ _).trans ((congrArg _ (parity_spinor _)).trans (map_neg _ _))

theorem parity_fockVacuum (B : LineBordism Y₀ Y₁) {k : ℕ} (hk : Module.rank ℝ B.closedSpinors = k)
    (d) : (fockSystem B).sheaf.parity ⊤ (fockVacuum hS s B hk d) =
      (-1 : ℤ) ^ k • fockVacuum hS s B hk d := by
  have := finite_closedSpinors hS s B
  exact (parity_fockGlobal hS s _ _).trans ((congrArg _ (Fock.parity_vacuum _ _ d)).trans
    (map_zsmul _ _ _))

/-- The anticommutators of spinors are their pairings. -/
theorem glue_fockSpinor_add {g₁ g₂ : Germ Y.refl.core Y.refl.core} (g : IsGluing g₁ g₂)
    (h : g₁ = .id _) (a b : Y.Spinor) :
    (fockGlue g).bilinear.app ⊤ (fockSpinor hS s Y a) (fockSpinor hS s Y b) +
      (fockGlue g).bilinear.app ⊤ (fockSpinor hS s Y b) (fockSpinor hS s Y a) =
        (2 * pairing Y s (objectSpinors hS s Y a) (objectSpinors hS s Y b)) •
          fockGlobal hS s Y.refl (Fock.one _) := by
  refine (congrArg₂ (· + ·) (glue_fockSpinor hS s g h a _) (glue_fockSpinor hS s g h b _)).trans ?_
  refine (map_add (fockGlobal hS s Y.refl) _ _).symm.trans ?_
  exact (congrArg (fockGlobal hS s Y.refl) (act_spinor_add_act_spinor _ _)).trans (map_smul _ _ _)

/-- Boundary values of harmonic spinors commute with the vacua. -/
theorem isVacuum_fockVacuum (B : LineBordism Y₀ Y₁) {k : ℕ}
    (hk : Module.rank ℝ B.closedSpinors = k) (d) : B.IsVacuum (fockSpinor hS s Y₀)
      (fockSpinor hS s Y₁) ((fockGlue (isGluing_reflRight B)).bilinear.app ⊤)
      ((fockGlue (isGluing_reflLeft B)).bilinear.app ⊤) k (fockVacuum hS s B hk d) := by
  have := finite_closedSpinors hS s B
  intro a₁ a₀ h
  obtain ⟨x, h₁, h₀⟩ := (isBoundaryValue_iff hS s).1 h
  refine (glue_fockSpinor hS s (isGluing_reflRight B) rfl a₁ _).trans (Eq.trans ?_
    (congrArg ((-1 : ℤ) ^ k • ·) (glue_fockSpinor' hS s (isGluing_reflLeft B) rfl a₀ _)).symm)
  exact (congrArg (fockGlobal hS s B) (act_left_vacuum (isKernel_closedCoefficients hS s B)
    (finrank_eq_of_rank_eq hk) ⟨x, h₁, h₀⟩ d)).trans (map_zsmul _ _ _)

/-- The Fock space of a closed manifold consists of its vacua. -/
theorem bijective_fockVacuum (B : LineBordism Y₀ Y₁) (h₀ : IsEmpty Y₀.core.space)
    (h₁ : IsEmpty Y₁.core.space) {k : ℕ} (hk : Module.rank ℝ B.closedSpinors = k) :
    Function.Bijective (fockVacuum hS s B hk) := by
  have := finite_closedSpinors hS s B
  have : Subsingleton (ObjectSpinors Y₀ s) := subsingleton_spinors (Set.range_eq_empty _) s
  have : Subsingleton (ObjectSpinors Y₁ s) := subsingleton_spinors (Set.range_eq_empty _) s
  exact (fockGlobal hS s B).bijective.comp (bijective_vacuum _ _)

/-- The value of a bordism is a bimodule over the algebras of its ends. -/
theorem FlatTwist.isBimodule (T : FlatTwist.{0}) (B : LineBordism Y₀ Y₁) :
    IsBimodule ((T.glue (isGluing_reflRight Y₀.refl)).bilinear.app ⊤)
      ((T.obj Y₀.refl).flat (T.one Y₀)) ((T.glue (isGluing_reflRight Y₁.refl)).bilinear.app ⊤)
      ((T.obj Y₁.refl).flat (T.one Y₁)) ((T.glue (isGluing_reflRight B)).bilinear.app ⊤)
      ((T.glue (isGluing_reflLeft B)).bilinear.app ⊤) := by
  refine ⟨fun x => ⟨?_, ?_⟩, fun a b x => ?_, fun x a b => ?_, fun a x b => ?_⟩
  · exact (congrArg (fun e => (T.glue (isGluing_reflRight B)).bilinear.app ⊤ e x)
      ((T.obj Y₁.refl).sheaf.restrict_refl ⊤ _).symm).trans
        (LocalSystem.Mul.one_bilinear (T.flip_one _) (T.one_glue B) x)
  · exact (congrArg ((T.glue (isGluing_reflLeft B)).bilinear.app ⊤ x)
      ((T.obj Y₀.refl).sheaf.restrict_refl ⊤ _).symm).trans
        (LocalSystem.Mul.bilinear_one (T.glue_one B) x)
  · refine LocalSystem.Mul.bilinear_assoc (fun s x y z => (T.glue_assoc (isGluing_reflRight B)
      (isGluing_reflRight B) (isGluing_reflRight _) (isGluing_reflRight B) (Germ.id_comp _)
      ((Germ.id_comp _).trans (Germ.comp_id _).symm) ?_ s z y x).symm) a b x
    exact (Germ.comp_id _).symm.trans (congrArg (Germ.comp _) (outgoing_refl_comp Y₁).symm)
  · refine (LocalSystem.Mul.bilinear_assoc (fun s x y z => (T.glue_assoc (isGluing_reflRight _)
      (isGluing_reflLeft B) (isGluing_reflLeft B) (isGluing_reflLeft B) (Germ.comp_id _) ?_
      (Germ.id_comp _).symm s z y x).symm) x a b).symm
    exact (congrArg (Germ.comp _) (outgoing_refl_comp Y₀)).trans
      ((Germ.comp_id _).trans (Germ.id_comp _).symm)
  · exact (LocalSystem.Mul.bilinear_assoc (fun s x y z => (T.glue_assoc (isGluing_reflLeft B)
      (isGluing_reflRight B) (isGluing_reflRight B) (isGluing_reflLeft B) (Germ.id_comp _) rfl
      (Germ.id_comp _).symm s z y x).symm) a x b).symm

/-- The Fock space of a bordism is a bimodule over the algebras of its ends. -/
theorem isBimodule_fockGlue (B : LineBordism Y₀ Y₁) :
    IsBimodule ((fockGlue (isGluing_reflRight Y₀.refl)).bilinear.app ⊤)
      (fockGlobal hS s Y₀.refl (Fock.one _))
      ((fockGlue (isGluing_reflRight Y₁.refl)).bilinear.app ⊤)
      (fockGlobal hS s Y₁.refl (Fock.one _)) ((fockGlue (isGluing_reflRight B)).bilinear.app ⊤)
      ((fockGlue (isGluing_reflLeft B)).bilinear.app ⊤) := by
  rw [← flat_one_eq_fockGlobal, ← flat_one_eq_fockGlobal]
  exact fockTwist.isBimodule B

/-- The Fock space of a bordism is its Fock module. -/
theorem isFockModule_fockVacuum (B : LineBordism Y₀ Y₁) {k : ℕ}
    (hk : Module.rank ℝ B.closedSpinors = k) :
    B.IsFockModule ((fockGlue (isGluing_reflRight Y₀.refl)).bilinear.app ⊤)
      (fockGlobal hS s Y₀.refl (Fock.one _)) (fockSpinor hS s Y₀)
      ((fockGlue (isGluing_reflRight Y₁.refl)).bilinear.app ⊤)
      (fockGlobal hS s Y₁.refl (Fock.one _)) (fockSpinor hS s Y₁)
      ((fockGlue (isGluing_reflRight B)).bilinear.app ⊤)
      ((fockGlue (isGluing_reflLeft B)).bilinear.app ⊤) (fockVacuum hS s B hk) := by
  have := finite_closedSpinors hS s B
  let σ : (Y₁.Spinor × Y₀.Spinor) →ₗ[ℝ] Dual ℝ (BordismSpinors B s) :=
    (endValues B s).filling.pair ∘ₗ
      (objectSpinors hS s Y₁).toLinearMap.prodMap (objectSpinors hS s Y₀).toLinearMap
  obtain ⟨N, hN⟩ := (LinearMap.ker σ).exists_isCompl
  have := (objectSpinors hS s Y₁).symm.finiteDimensional
  have := (objectSpinors hS s Y₀).symm.finiteDimensional
  have : FiniteDimensional ℝ ((fockSystem B).sheaf.sections ⊤) :=
    (fockGlobal hS s B).finiteDimensional
  refine isFockModule_of_finrank (L := LinearMap.ker σ) (N := N)
    (isCliffordAlgebra_fockSpinor hS s (isGluing_reflRight _) rfl (outgoing_refl_comp Y₀))
    (isCliffordAlgebra_fockSpinor hS s (isGluing_reflRight _) rfl (outgoing_refl_comp Y₁)) hk
    (isBimodule_fockGlue hS s B)
    (isVacuum_fockVacuum hS s B hk)
    (fun a ha => (isBoundaryValue_iff hS s).2 (pair_eq_zero_iff.1 ha)) hN.symm.sup_eq_top ?_
    fun P h h₁ h₀ => ?_
  · rw [← (fockGlobal hS s B).finrank_eq]
    refine (Nat.pow_le_pow_right two_pos ?_).trans (Fock.two_pow_le_finrank (endValues B s).filling)
    refine LinearMap.finrank_le_finrank_of_injective (f := (σ.codRestrict _ fun a => ⟨_, rfl⟩) ∘ₗ
      N.subtype) ((injective_iff_map_eq_zero _).2 fun a ha => ?_)
    exact Subtype.ext (Submodule.disjoint_def.1 hN.disjoint _ (congrArg Subtype.val ha) a.2)
  · have hP : P.comap (fockGlobal hS s B).toLinearMap = ⊤ := eq_top_of_vacuum_mem
      (isKernel_closedCoefficients hS s B) (finrank_eq_of_rank_eq hk) h (fun a x hx => ?_)
      fun a x hx => ?_
    · refine top_unique fun x _ => ?_
      obtain ⟨x, rfl⟩ := (fockGlobal hS s B).surjective x
      exact hP.ge (Submodule.mem_top (x := x))
    · obtain ⟨a, rfl⟩ := (objectSpinors hS s Y₁).surjective a
      exact (congrArg (· ∈ P) (glue_fockSpinor hS s (isGluing_reflRight B) rfl a x)).mp (h₁ a _ hx)
    · obtain ⟨a, rfl⟩ := (objectSpinors hS s Y₀).surjective a
      exact neg_mem_iff.1 ((congrArg (· ∈ P)
        (glue_fockSpinor' hS s (isGluing_reflLeft B) rfl a x)).mp (h₀ a _ hx))

end FurtherNotions

end
