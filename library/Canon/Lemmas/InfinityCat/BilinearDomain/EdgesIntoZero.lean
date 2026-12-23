import Canon.Lemmas.InfinityCat.BilinearDomain.CoCartesian
import Canon.Lemmas.InfinityCat.CoCartesianFactor
import Canon.Lemmas.InfinityCat.CommutativeModules.EmptyFamily
import Canon.Lemmas.InfinityCat.ModuleUnit.SelfDomain
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.InfinityCat.UnitalLifts.LocalTuples

/-!
# Edges of the bilinear domain into the empty set

In a symmetric monoidal infinity-category the objects over the pointed set `{*}` are final over
the pointed sets.  So an edge of a bilinear domain that ends over the empty set is given, up to
homotopy, by the edges of its two variables: the compatibility of the two in the algebra is a
contractible choice.

## Main results

* `InfinityCat.bilinearDomain.homMk_eq_of_variables`: edges into the empty set with homotopic
  variables are homotopic.
* `InfinityCat.bilinearDomain.exists_edge_of_variables`: edges of the two variables over the
  required edges of marked sets come, up to homotopy of the second, from an edge of the domain.
* `InfinityCat.selfDomain.homMk_eq_of_variables`,
  `InfinityCat.selfDomain.exists_edge_of_variables`: the same out of the algebra and a module.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

/-- Compatible faces fill over a given simplex when their last vertex is final over the base. -/
theorem IsFinalOver.exists_simplex {Z S : SSet.{u}} {π : Z ⟶ S} {n : ℕ}
    (t : Fin (n + 3) → Z _⦋n + 1⦌)
    (ht : ∀ (j k : Fin (n + 3)) (hjk : j < k),
      Z.δ (k.pred (Fin.ne_zero_of_lt hjk)) (t j) =
        Z.δ (j.castPred (Fin.ne_last_of_lt hjk)) (t k))
    (hfin : IsFinalOver π
      (Z.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op (t 0)))
    (T : S _⦋n + 2⦌) (hT : ∀ i, S.δ i T = π.app _ (t i)) :
    ∃ σ : Z _⦋n + 2⦌, (∀ i, Z.δ i σ = t i) ∧ π.app _ σ = T := by
  obtain ⟨f, hf⟩ := boundary.exists_desc (X := Z) (fun i => SSet.yonedaEquiv.symm (t i))
    fun j k hjk => by rw [yonedaEquiv_symm_δ, yonedaEquiv_symm_δ, ht j k hjk]
  have hface : ∀ i, SSet.yonedaEquiv (boundary.ι i ≫ f) = t i := fun i => by
    rw [hf, Equiv.apply_symm_apply]
  have hlast : f.app _ (boundaryVertex (n + 1) (Fin.last (n + 2))) =
      Z.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op (t 0) := by
    have h := congrArg (fun g => g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))))
      (hf 0)
    rw [comp_app, ConcreteCategory.comp_apply, boundary_ι_app_vertex,
      Fin.succAbove_zero, Fin.succ_last] at h
    exact h.trans rfl
  obtain ⟨l, hl, hlπ⟩ := hfin (n + 1) f (SSet.yonedaEquiv.symm T)
    (boundary.hom_ext fun i => by
      rw [reassoc_of% hf i, boundary.ι_ι_assoc, yonedaEquiv_symm_app, yonedaEquiv_symm_δ, hT])
    hlast
  refine ⟨SSet.yonedaEquiv l, fun i => ((boundary_ι_comp_eq_iff f l).1 hl i).trans (hface i), ?_⟩
  rw [← yonedaEquiv_comp, hlπ, Equiv.apply_symm_apply]

namespace bilinearDomain

variable {V N M : SSet.{u}} {q : V ⟶ NFin.{u}} {sN : N ⟶ NMarked.{u} Unit} {rN : N ⟶ V}
  {sM : M ⟶ NMarked.{u} Unit} {rM : M ⟶ V}

/-- A simplex of the domain is determined by its variables and its set. -/
theorem app_ext {n : ℕ} {y y' : (modulePairs sN rN sM rM) _⦋n⦌}
    (h₁ : (fstVar sN rN sM rM).app _ y = (fstVar sN rN sM rM).app _ y')
    (h₂ : (sndVar sN rN sM rM).app _ y = (sndVar sN rN sM rM).app _ y')
    (h₃ : (toBase sN rN sM rM).app _ y = (toBase sN rN sM rM).app _ y') : y = y' :=
  SSet.yonedaEquiv.symm.injective (hom_ext
    (by rw [yonedaEquiv_symm_app, yonedaEquiv_symm_app, h₁])
    (by rw [yonedaEquiv_symm_app, yonedaEquiv_symm_app, h₂])
    (by rw [yonedaEquiv_symm_app, yonedaEquiv_symm_app, h₃]))

/-- Simplices of the variables and of the sets that agree are those of a simplex of the
domain. -/
theorem exists_app {n : ℕ} (a : N _⦋n⦌) (b : M _⦋n⦌) (c : (NMarked.{u} (Fin 2)) _⦋n⦌)
    (ha : sN.app _ a = (NMarked.relabel NMarked.keepFst).app _ c)
    (hb : sM.app _ b = (NMarked.relabel NMarked.keepSnd).app _ c)
    (hr : rN.app _ a = rM.app _ b) :
    ∃ y : (modulePairs sN rN sM rM) _⦋n⦌, (fstVar sN rN sM rM).app _ y = a ∧
      (sndVar sN rN sM rM).app _ y = b ∧ (toBase sN rN sM rM).app _ y = c := by
  let p := pair (SSet.yonedaEquiv.symm a) (SSet.yonedaEquiv.symm b) (SSet.yonedaEquiv.symm c)
    (sN := sN) (rN := rN) (sM := sM) (rM := rM)
    (by rw [yonedaEquiv_symm_app, yonedaEquiv_symm_app, ha])
    (by rw [yonedaEquiv_symm_app, yonedaEquiv_symm_app, hb])
    (by rw [yonedaEquiv_symm_app, yonedaEquiv_symm_app, hr])
  refine ⟨SSet.yonedaEquiv p, ?_, ?_, ?_⟩
  · rw [← yonedaEquiv_comp, pair_fstVar, Equiv.apply_symm_apply]
  · rw [← yonedaEquiv_comp, pair_sndVar, Equiv.apply_symm_apply]
  · rw [← yonedaEquiv_comp, pair_toBase, Equiv.apply_symm_apply]

/-- The two variables of a simplex have the same image in the algebra. -/
theorem app_algebra_eq {n : ℕ} (y : (modulePairs sN rN sM rM) _⦋n⦌) :
    rN.app _ ((fstVar sN rN sM rM).app _ y) = rM.app _ ((sndVar sN rN sM rM).app _ y) :=
  (congrArg (fun φ : modulePairs sN rN sM rM ⟶ V => φ.app _ y)
    (sndVar_comp_algebra sN rN sM rM)).symm

/-- The sets of the first variable. -/
theorem app_fstVar_base {n : ℕ} (y : (modulePairs sN rN sM rM) _⦋n⦌) :
    sN.app _ ((fstVar sN rN sM rM).app _ y) =
      (NMarked.relabel NMarked.keepFst).app _ ((toBase sN rN sM rM).app _ y) :=
  congrArg (fun φ : modulePairs sN rN sM rM ⟶ _ => φ.app _ y) (fstVar_comp sN rN sM rM)

/-- The sets of the second variable. -/
theorem app_sndVar_base {n : ℕ} (y : (modulePairs sN rN sM rM) _⦋n⦌) :
    sM.app _ ((sndVar sN rN sM rM).app _ y) =
      (NMarked.relabel NMarked.keepSnd).app _ ((toBase sN rN sM rM).app _ y) :=
  congrArg (fun φ : modulePairs sN rN sM rM ⟶ _ => φ.app _ y) (sndVar_comp sN rN sM rM)

/-- Forgetting the marked points does not see their names. -/
private theorem collapse_app {n : ℕ} (φ : Fin 2 → Option Unit)
    (c : (NMarked.{u} (Fin 2)) _⦋n⦌) :
    NMarked.collapse.app _ ((NMarked.relabel φ).app _ c) = NMarked.collapse.app _ c :=
  congrArg (fun f : NMarked.{u} (Fin 2) ⟶ NFin.{u} => f.app _ c)
    (congrArg nerveMap (MarkedFin.relabel_collapse φ))

/-- The first variable lies in the algebra over the collapse of its set. -/
private theorem q_fst {n : ℕ} (hN : rN ≫ q = sN ≫ NMarked.collapse) (a : N _⦋n⦌)
    (c : (NMarked.{u} (Fin 2)) _⦋n⦌)
    (ha : sN.app _ a = (NMarked.relabel NMarked.keepFst).app _ c) :
    q.app _ (rN.app _ a) = NMarked.collapse.app _ c :=
  (congrArg (fun φ : N ⟶ _ => φ.app _ a) hN).trans
    ((congrArg (NMarked.collapse.app _) ha).trans (collapse_app _ c))

/-- The second variable lies in the algebra over the collapse of its set. -/
private theorem q_snd {n : ℕ} (hM : rM ≫ q = sM ≫ NMarked.collapse) (b : M _⦋n⦌)
    (c : (NMarked.{u} (Fin 2)) _⦋n⦌)
    (hb : sM.app _ b = (NMarked.relabel NMarked.keepSnd).app _ c) :
    q.app _ (rM.app _ b) = NMarked.collapse.app _ c :=
  (congrArg (fun φ : M ⟶ _ => φ.app _ b) hM).trans
    ((congrArg (NMarked.collapse.app _) hb).trans (collapse_app _ c))

/-- A homotopy of edges goes to the degenerate triangle in a nerve. -/
private theorem app_compStruct_eq {W : SSet.{u}} {ι : Type} (f : W ⟶ NMarked.{u} ι)
    {v w : W _⦋0⦌} {d d' : Edge v w} (A : Edge.CompStruct d (Edge.id w) d') :
    f.app _ A.simplex = (NMarked.{u} ι).σ (1 : Fin 2) (f.app _ d.edge) :=
  nerve_ext_two
    ((δ_naturality_apply f 2 A.simplex).symm.trans
      ((congrArg (f.app _) A.d₂).trans (δ_comp_σ_succ_apply (1 : Fin 2) _).symm))
    ((δ_naturality_apply f 0 A.simplex).symm.trans
      ((congrArg (f.app _) A.d₀).trans ((σ_naturality_apply f 0 w).trans
        ((congrArg ((NMarked.{u} ι).σ 0) ((congrArg (f.app _) d.tgt_eq).symm.trans
          (δ_naturality_apply f 0 d.edge))).trans
            (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _).symm))))

/-- Faces of a simplex of the algebra over the marked sets that are images of the module. -/
private theorem δ_eq_toAlgebraOver (hM : IsCommutativeModule q sM rM) {n : ℕ} (i : Fin (n + 2))
    (T : (algebraOverMarked q Unit) _⦋n + 1⦌) (t : M _⦋n⦌) {W : V _⦋n + 1⦌}
    {k : (NMarked.{u} Unit) _⦋n + 1⦌}
    (hW : (pullback.fst q NMarked.collapse).app _ T = W)
    (hk : (pullback.snd q NMarked.collapse).app _ T = k)
    (u₁ : V.δ i W = rM.app _ t) (u₂ : (NMarked.{u} Unit).δ i k = sM.app _ t) :
    (algebraOverMarked q Unit).δ i T = hM.toAlgebraOver.app _ t :=
  app_ext_of_isPullback (IsPullback.of_hasPullback q (NMarked.collapse (ι := Unit)))
    ((δ_naturality_apply _ i T).trans ((congrArg (V.δ i) hW).trans (u₁.trans
      (congrArg (fun φ : M ⟶ V => φ.app _ t) (pullback.lift_fst rM sM hM.comp_eq)).symm)))
    ((δ_naturality_apply _ i T).trans ((congrArg ((NMarked.{u} Unit).δ i) hk).trans (u₂.trans
      (congrArg (fun φ : M ⟶ NMarked.{u} Unit => φ.app _ t)
        (pullback.lift_snd rM sM hM.comp_eq)).symm)))

/-- The image in the algebra of a simplex of the module over a given one. -/
private theorem app_algebra_of_over (hM : IsCommutativeModule q sM rM) {n : ℕ}
    {T : (algebraOverMarked q Unit) _⦋n⦌} {Z : M _⦋n⦌} {W : V _⦋n⦌}
    (hW : (pullback.fst q NMarked.collapse).app _ T = W)
    (hZ : hM.toAlgebraOver.app _ Z = T) : rM.app _ Z = W :=
  (congrArg (fun φ : M ⟶ V => φ.app _ Z) (pullback.lift_fst rM sM hM.comp_eq)).symm.trans
    ((congrArg ((pullback.fst q NMarked.collapse).app _) hZ).trans hW)

/-- The set of a simplex of the module over a given one. -/
private theorem app_base_of_over (hM : IsCommutativeModule q sM rM) {n : ℕ}
    {T : (algebraOverMarked q Unit) _⦋n⦌} {Z : M _⦋n⦌} {k : (NMarked.{u} Unit) _⦋n⦌}
    (hk : (pullback.snd q NMarked.collapse).app _ T = k)
    (hZ : hM.toAlgebraOver.app _ Z = T) : sM.app _ Z = k :=
  (congrArg (fun φ : M ⟶ NMarked.{u} Unit => φ.app _ Z)
    (pullback.lift_snd rM sM hM.comp_eq)).symm.trans
    ((congrArg ((pullback.snd q NMarked.collapse).app _) hZ).trans hk)

variable (hN : rN ≫ q = sN ≫ NMarked.collapse) (hM : IsCommutativeModule q sM rM)
  {x z : (modulePairs sN rN sM rM) _⦋0⦌}

include hN hM

/-- **Edges into the empty set with homotopic variables are homotopic.** -/
theorem homMk_eq_of_variables [Quasicategory N]
    (hz : (toBase sN rN sM rM).app _ z = NMarked.pt 0) (e e' : Edge x z)
    (hc : (toBase sN rN sM rM).app _ e.edge = (toBase sN rN sM rM).app _ e'.edge)
    (h₁ : HomotopyCategory.homMk (e.map (fstVar sN rN sM rM)).toTruncated =
      HomotopyCategory.homMk (e'.map (fstVar sN rN sM rM)).toTruncated)
    (h₂ : HomotopyCategory.homMk (e.map (sndVar sN rN sM rM)).toTruncated =
      HomotopyCategory.homMk (e'.map (sndVar sN rN sM rM)).toTruncated) :
    HomotopyCategory.homMk e.toTruncated = HomotopyCategory.homMk e'.toTruncated := by
  have : Quasicategory M := hM.isIsofibration.1
  obtain ⟨A⟩ := (TwoCells.nonempty_compStruct_iff (e.map (fstVar sN rN sM rM)) (Edge.id _)
    (e'.map (fstVar sN rN sM rM))).2 (((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans
      (Category.comp_id _)).trans h₁)
  obtain ⟨B⟩ := (TwoCells.nonempty_compStruct_iff (e.map (sndVar sN rN sM rM)) (Edge.id _)
    (e'.map (sndVar sN rN sM rM))).2 (((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans
      (Category.comp_id _)).trans h₂)
  set c := (toBase sN rN sM rM).app _ e.edge
  have hc₀ : (NMarked.{u} (Fin 2)).δ 0 c = (toBase sN rN sM rM).app _ z :=
    (δ_naturality_apply (toBase sN rN sM rM) 0 e.edge).symm.trans (congrArg _ e.tgt_eq)
  set ĉ := (NMarked.{u} (Fin 2)).σ (1 : Fin 2) c
  have hA : sN.app _ A.simplex = (NMarked.relabel NMarked.keepFst).app _ ĉ :=
    (app_compStruct_eq sN A).trans ((congrArg ((NMarked.{u} Unit).σ (1 : Fin 2))
      (app_fstVar_base e.edge)).trans (σ_naturality_apply _ (1 : Fin 2) c).symm)
  have hB : sM.app _ B.simplex = (NMarked.relabel NMarked.keepSnd).app _ ĉ :=
    (app_compStruct_eq sM B).trans ((congrArg ((NMarked.{u} Unit).σ (1 : Fin 2))
      (app_sndVar_base e.edge)).trans (σ_naturality_apply _ (1 : Fin 2) c).symm)
  set b := (sndVar sN rN sM rM).app _ z
  set f := (sndVar sN rN sM rM).app _ e'.edge
  have hf₀ : M.δ 0 f = b := (e'.map (sndVar sN rN sM rM)).tgt_eq
  let t₀ : M _⦋2⦌ := M.σ (1 : Fin 2) (M.σ 0 b)
  let t₁ : M _⦋2⦌ := M.σ (1 : Fin 2) f
  have ht₀₀ : M.δ 0 t₀ = M.σ 0 b :=
    (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _).trans
      (congrArg (M.σ 0) (δ_comp_σ_self_apply (0 : Fin 1) b))
  have ht₁₀ : M.δ 0 t₁ = M.σ 0 b :=
    (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _).trans
      (congrArg (M.σ 0) hf₀)
  have ht₀₁ : M.δ 1 t₀ = M.σ 0 b := δ_comp_σ_self_apply (1 : Fin 2) _
  have ht₀₂ : M.δ 2 t₀ = M.σ 0 b := δ_comp_σ_succ_apply (1 : Fin 2) _
  have ht₁₁ : M.δ 1 t₁ = f := δ_comp_σ_self_apply (1 : Fin 2) _
  have ht₁₂ : M.δ 2 t₁ = f := δ_comp_σ_succ_apply (1 : Fin 2) _
  have hB₂ : M.δ 2 B.simplex = (sndVar sN rN sM rM).app _ e.edge := B.d₂
  have hB₀ : M.δ 0 B.simplex = M.σ 0 b := B.d₀
  have hB₁ : M.δ 1 B.simplex = f := B.d₁
  have hA₂ : rN.app _ (N.δ 2 A.simplex) = rM.app _ (M.δ 2 B.simplex) :=
    (congrArg (rN.app _) A.d₂).trans ((app_algebra_eq e.edge).trans (congrArg _ hB₂.symm))
  have hA₁ : rN.app _ (N.δ 1 A.simplex) = rM.app _ f :=
    (congrArg (rN.app _) A.d₁).trans (app_algebra_eq e'.edge)
  have hA₀ : rN.app _ (N.δ 0 A.simplex) = rM.app _ (M.σ 0 b) :=
    (congrArg (rN.app _) A.d₀).trans ((σ_naturality_apply rN 0 _).trans
      ((congrArg (V.σ 0) (app_algebra_eq z)).trans (σ_naturality_apply rM 0 _).symm))
  have hb : sM.app _ b = (NMarked.relabel NMarked.keepSnd).app _
      ((NMarked.{u} (Fin 2)).δ 0 c) := (app_sndVar_base z).trans (congrArg _ hc₀.symm)
  have hf : sM.app _ f = (NMarked.relabel NMarked.keepSnd).app _ c :=
    (app_sndVar_base e'.edge).trans (congrArg _ hc.symm)
  have hfin : IsFinalOver q (rM.app _ b) := hM.isFinalOver_algebra_zero _
    ((q_snd hM.comp_eq b _ hb).trans ((congrArg (NMarked.collapse.app _) (hc₀.trans hz)).trans
      (ComposableArrows.ext₀ rfl)))
  set ĉ₃ := (NMarked.{u} (Fin 2)).σ (2 : Fin 3) ĉ
  -- the faces of the base tetrahedron
  have hb₀ : sM.app _ t₀ = (NMarked.relabel NMarked.keepSnd).app _
      ((NMarked.{u} (Fin 2)).δ 0 ĉ₃) :=
    ((σ_naturality_apply sM (1 : Fin 2) _).trans (congrArg ((NMarked.{u} Unit).σ (1 : Fin 2))
      ((σ_naturality_apply sM 0 b).trans ((congrArg ((NMarked.{u} Unit).σ 0) hb).trans
        (σ_naturality_apply _ 0 _).symm)))).trans ((σ_naturality_apply _ (1 : Fin 2) _).symm.trans
          (congrArg _ ((δ_comp_σ_of_le_apply (i := (0 : Fin 3)) (j := (1 : Fin 2)) (by decide)
            ĉ).trans (congrArg ((NMarked.{u} (Fin 2)).σ (1 : Fin 2))
              (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl c))).symm))
  have hb₁ : sM.app _ t₁ = (NMarked.relabel NMarked.keepSnd).app _
      ((NMarked.{u} (Fin 2)).δ 1 ĉ₃) :=
    ((σ_naturality_apply sM (1 : Fin 2) _).trans (congrArg ((NMarked.{u} Unit).σ (1 : Fin 2))
      hf)).trans ((σ_naturality_apply _ (1 : Fin 2) _).symm.trans
        (congrArg _ ((δ_comp_σ_of_le_apply (i := (1 : Fin 3)) (j := (1 : Fin 2)) (by decide)
          ĉ).trans (congrArg ((NMarked.{u} (Fin 2)).σ (1 : Fin 2))
            (δ_comp_σ_self_apply (1 : Fin 2) c))).symm))
  have hb₂ : (NMarked.{u} (Fin 2)).δ 2 ĉ₃ = ĉ := δ_comp_σ_self_apply (2 : Fin 3) _
  have hb₃ : (NMarked.{u} (Fin 2)).δ 3 ĉ₃ = ĉ := δ_comp_σ_succ_apply (2 : Fin 3) _
  obtain ⟨W, hW, hqW⟩ := IsFinalOver.exists_simplex (π := q) (n := 1)
    ![rM.app _ t₀, rM.app _ t₁, rN.app _ A.simplex, rM.app _ B.simplex] (by
      intro j k hjk
      fin_cases j <;> fin_cases k <;> first
        | exact absurd hjk (by decide)
        | exact (δ_naturality_apply rM _ t₀).symm.trans
            ((congrArg (rM.app _) (ht₀₀.trans ht₁₀.symm)).trans (δ_naturality_apply rM _ t₁))
        | exact (δ_naturality_apply rM _ t₀).symm.trans
            (((congrArg (rM.app _) ht₀₁).trans hA₀.symm).trans (δ_naturality_apply rN _ _))
        | exact (δ_naturality_apply rM _ t₀).symm.trans
            ((congrArg (rM.app _) (ht₀₂.trans hB₀.symm)).trans (δ_naturality_apply rM _ _))
        | exact (δ_naturality_apply rM _ t₁).symm.trans
            (((congrArg (rM.app _) ht₁₁).trans hA₁.symm).trans (δ_naturality_apply rN _ _))
        | exact (δ_naturality_apply rM _ t₁).symm.trans
            ((congrArg (rM.app _) (ht₁₂.trans hB₁.symm)).trans (δ_naturality_apply rM _ _))
        | exact (δ_naturality_apply rN _ _).symm.trans (hA₂.trans (δ_naturality_apply rM _ _)))
    (by
      refine (congrArg (IsFinalOver q) ?_).mpr hfin
      refine (NatTrans.naturality_apply rM _ t₀).symm.trans (congrArg (rM.app _) ?_)
      change M.map _ (M.map _ (M.map _ b)) = b
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
        Subsingleton.elim (_ ≫ _) (𝟙 ⦋0⦌), op_id, Functor.map_id_apply])
    (NMarked.collapse.app _ ĉ₃) (by
      intro i
      fin_cases i
      · exact (δ_naturality_apply _ _ ĉ₃).symm.trans (q_snd hM.comp_eq t₀ _ hb₀).symm
      · exact (δ_naturality_apply _ _ ĉ₃).symm.trans (q_snd hM.comp_eq t₁ _ hb₁).symm
      · exact (δ_naturality_apply _ _ ĉ₃).symm.trans ((congrArg _ hb₂).trans
          (q_fst hN A.simplex _ hA).symm)
      · exact (δ_naturality_apply _ _ ĉ₃).symm.trans ((congrArg _ hb₃).trans
          (q_snd hM.comp_eq B.simplex _ hB).symm))
  -- the horn in the second module
  obtain ⟨T, hT₁, hT₂⟩ := exists_app_of_isPullback
    (IsPullback.of_hasPullback q (NMarked.collapse (ι := Unit))) W
    ((NMarked.relabel NMarked.keepSnd).app _ ĉ₃) (hqW.trans (collapse_app _ ĉ₃).symm)
  have : InnerFibration hM.toAlgebraOver := hM.isIsofibration.2.2.1
  obtain ⟨Z, hZ₀, hZ₁, hZ₃, hZT⟩ := exists_tetrahedron_over₂ hM.toAlgebraOver t₀ t₁ B.simplex
    (ht₁₂.trans hB₁.symm) (ht₀₂.trans hB₀.symm) (ht₀₀.trans ht₁₀.symm) T
    (δ_eq_toAlgebraOver hM 0 T t₀ hT₁ hT₂ (hW 0)
      ((δ_naturality_apply _ 0 ĉ₃).symm.trans hb₀.symm))
    (δ_eq_toAlgebraOver hM 1 T t₁ hT₁ hT₂ (hW 1)
      ((δ_naturality_apply _ 1 ĉ₃).symm.trans hb₁.symm))
    (δ_eq_toAlgebraOver hM 3 T B.simplex hT₁ hT₂ (hW 3)
      ((δ_naturality_apply _ 3 ĉ₃).symm.trans ((congrArg _ hb₃).trans hB.symm)))
  have hr : rN.app _ A.simplex = rM.app _ (M.δ 2 Z) :=
    (hW 2).symm.trans ((congrArg (V.δ 2) (app_algebra_of_over hM hT₁ hZT).symm).trans
      (δ_naturality_apply rM 2 Z).symm)
  have hs : sM.app _ (M.δ 2 Z) = (NMarked.relabel NMarked.keepSnd).app _ ĉ :=
    (δ_naturality_apply sM 2 Z).trans ((congrArg ((NMarked.{u} Unit).δ 2)
      (app_base_of_over hM hT₂ hZT)).trans
        ((δ_naturality_apply _ 2 ĉ₃).symm.trans (congrArg _ hb₂)))
  obtain ⟨Q, hQ₁, hQ₂, hQ₃⟩ := exists_app A.simplex (M.δ 2 Z) ĉ hA hs hr
  have hd₂ : (modulePairs sN rN sM rM).δ 2 Q = e.edge := app_ext
    ((δ_naturality_apply _ 2 Q).trans ((congrArg _ hQ₁).trans A.d₂))
    ((δ_naturality_apply _ 2 Q).trans ((congrArg _ hQ₂).trans
      ((δ_comp_δ_self_apply (i := (2 : Fin 3)) Z).trans
        ((congrArg (M.δ 2) hZ₃).trans hB₂))))
    ((δ_naturality_apply _ 2 Q).trans ((congrArg _ hQ₃).trans
      (δ_comp_σ_succ_apply (1 : Fin 2) c)))
  have hd₁ : (modulePairs sN rN sM rM).δ 1 Q = e'.edge := app_ext
    ((δ_naturality_apply _ 1 Q).trans ((congrArg _ hQ₁).trans A.d₁))
    ((δ_naturality_apply _ 1 Q).trans ((congrArg _ hQ₂).trans
      ((δ_comp_δ_apply (i := (1 : Fin 3)) (j := (1 : Fin 3)) le_rfl Z).trans
        ((congrArg (M.δ 1) hZ₁).trans ht₁₁))))
    ((δ_naturality_apply _ 1 Q).trans ((congrArg _ hQ₃).trans
      ((δ_comp_σ_self_apply (1 : Fin 2) c).trans hc)))
  have hd₀ : (modulePairs sN rN sM rM).δ 0 Q = (Edge.id z).edge := app_ext
    ((δ_naturality_apply _ 0 Q).trans ((congrArg _ hQ₁).trans
      (A.d₀.trans (σ_naturality_apply _ 0 z).symm)))
    ((δ_naturality_apply _ 0 Q).trans ((congrArg _ hQ₂).trans
      ((δ_comp_δ_apply (i := (0 : Fin 3)) (j := (1 : Fin 3)) (by decide) Z).trans
        ((congrArg (M.δ 1) hZ₀).trans (ht₀₁.trans (σ_naturality_apply _ 0 z).symm)))))
    ((δ_naturality_apply _ 0 Q).trans ((congrArg _ hQ₃).trans
      ((δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl c).trans
        ((congrArg _ hc₀).trans (σ_naturality_apply _ 0 z).symm))))
  have h := HomotopyCategory.homMk_comp_homMk
    (Edge.CompStruct.mk (e₀₁ := e) (e₁₂ := Edge.id z) (e₀₂ := e') Q hd₂ hd₀ hd₁).toTruncated
  exact ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)).symm.trans h

/-- **Edges of the two variables into the empty set over the required edges of marked sets
come, up to homotopy of the second, from an edge of the domain.** -/
theorem exists_edge_of_variables (hz : (toBase sN rN sM rM).app _ z = NMarked.pt 0)
    (c : Edge ((toBase sN rN sM rM).app _ x) ((toBase sN rN sM rM).app _ z))
    (a : Edge ((fstVar sN rN sM rM).app _ x) ((fstVar sN rN sM rM).app _ z))
    (m : Edge ((sndVar sN rN sM rM).app _ x) ((sndVar sN rN sM rM).app _ z))
    (ha : sN.app _ a.edge = (NMarked.relabel NMarked.keepFst).app _ c.edge)
    (hm : sM.app _ m.edge = (NMarked.relabel NMarked.keepSnd).app _ c.edge) :
    ∃ e : Edge x z, (toBase sN rN sM rM).app _ e.edge = c.edge ∧
      e.map (fstVar sN rN sM rM) = a ∧
      HomotopyCategory.homMk (e.map (sndVar sN rN sM rM)).toTruncated =
        HomotopyCategory.homMk m.toTruncated := by
  let b := (sndVar sN rN sM rM).app _ z
  let ĉ := (NMarked.{u} (Fin 2)).σ (1 : Fin 2) c.edge
  have hfin : IsFinalOver q (rM.app _ b) := hM.isFinalOver_algebra_zero _
    ((q_snd hM.comp_eq b _ (app_sndVar_base z)).trans
      ((congrArg (NMarked.collapse.app _) hz).trans (ComposableArrows.ext₀ rfl)))
  have ha₀ : V.δ 0 (rN.app _ a.edge) = rM.app _ b :=
    (δ_naturality_apply rN 0 a.edge).symm.trans
      ((congrArg (rN.app _) a.tgt_eq).trans (app_algebra_eq z))
  have hm₀ : V.δ 0 (rM.app _ m.edge) = rM.app _ b :=
    (δ_naturality_apply rM 0 m.edge).symm.trans (congrArg (rM.app _) m.tgt_eq)
  have ham : V.δ 1 (rN.app _ a.edge) = V.δ 1 (rM.app _ m.edge) :=
    (δ_naturality_apply rN 1 a.edge).symm.trans (((congrArg (rN.app _) a.src_eq).trans
      ((app_algebra_eq x).trans (congrArg (rM.app _) m.src_eq).symm)).trans
        (δ_naturality_apply rM 1 m.edge))
  have hĉ₀ : sM.app _ (M.σ 0 b) = (NMarked.relabel NMarked.keepSnd).app _
      ((NMarked.{u} (Fin 2)).δ 0 ĉ) :=
    ((σ_naturality_apply sM 0 b).trans ((congrArg ((NMarked.{u} Unit).σ 0)
      ((app_sndVar_base z).trans (congrArg _ c.tgt_eq.symm))).trans
        (σ_naturality_apply _ 0 _).symm)).trans
          (congrArg _ (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl
            c.edge).symm)
  have hĉ₁ : (NMarked.{u} (Fin 2)).δ 1 ĉ = c.edge := δ_comp_σ_self_apply (1 : Fin 2) _
  have hĉ₂ : (NMarked.{u} (Fin 2)).δ 2 ĉ = c.edge := δ_comp_σ_succ_apply (1 : Fin 2) _
  obtain ⟨W, hW, hqW⟩ := IsFinalOver.exists_simplex (π := q) (n := 0)
    ![rM.app _ (M.σ 0 b), rN.app _ a.edge, rM.app _ m.edge] (by
      intro j k hjk
      fin_cases j <;> fin_cases k <;> first
        | exact absurd hjk (by decide)
        | exact ((δ_naturality_apply rM _ _).symm.trans
            (congrArg (rM.app _) (δ_comp_σ_self_apply (0 : Fin 1) b))).trans ha₀.symm
        | exact ((δ_naturality_apply rM _ _).symm.trans
            (congrArg (rM.app _) (δ_comp_σ_succ_apply (0 : Fin 1) b))).trans hm₀.symm
        | exact ham)
    (by
      refine (congrArg (IsFinalOver q) ?_).mpr hfin
      refine (NatTrans.naturality_apply rM _ (M.σ 0 b)).symm.trans (congrArg (rM.app _) ?_)
      change M.map _ (M.map _ b) = b
      rw [← Functor.map_comp_apply, ← op_comp, Subsingleton.elim (_ ≫ _) (𝟙 ⦋0⦌), op_id,
        Functor.map_id_apply])
    (NMarked.collapse.app _ ĉ) (by
      intro i
      fin_cases i
      · exact (δ_naturality_apply _ _ ĉ).symm.trans (q_snd hM.comp_eq _ _ hĉ₀).symm
      · exact (δ_naturality_apply _ _ ĉ).symm.trans ((congrArg _ hĉ₁).trans
          (q_fst hN _ _ ha).symm)
      · exact (δ_naturality_apply _ _ ĉ).symm.trans ((congrArg _ hĉ₂).trans
          (q_snd hM.comp_eq _ _ hm).symm))
  obtain ⟨T, hT₁, hT₂⟩ := exists_app_of_isPullback
    (IsPullback.of_hasPullback q (NMarked.collapse (ι := Unit))) W
    ((NMarked.relabel NMarked.keepSnd).app _ ĉ) (hqW.trans (collapse_app _ ĉ).symm)
  have : InnerFibration hM.toAlgebraOver := hM.isIsofibration.2.2.1
  obtain ⟨σ, hσ₂, hσ₀, hσT⟩ := exists_triangle_over hM.toAlgebraOver m.edge (M.σ 0 b)
    (m.tgt_eq.trans (δ_comp_σ_succ_apply (0 : Fin 1) b).symm) T
    (δ_eq_toAlgebraOver hM 2 T _ hT₁ hT₂ (hW 2)
      ((δ_naturality_apply _ 2 ĉ).symm.trans ((congrArg _ hĉ₂).trans hm.symm)))
    (δ_eq_toAlgebraOver hM 0 T _ hT₁ hT₂ (hW 0)
      ((δ_naturality_apply _ 0 ĉ).symm.trans hĉ₀.symm))
  have hr : rN.app _ a.edge = rM.app _ (M.δ 1 σ) :=
    (hW 1).symm.trans ((congrArg (V.δ 1) (app_algebra_of_over hM hT₁ hσT).symm).trans
      (δ_naturality_apply rM 1 σ).symm)
  have hs : sM.app _ (M.δ 1 σ) = (NMarked.relabel NMarked.keepSnd).app _ c.edge :=
    (δ_naturality_apply sM 1 σ).trans ((congrArg ((NMarked.{u} Unit).δ 1)
      (app_base_of_over hM hT₂ hσT)).trans
        ((δ_naturality_apply _ 1 ĉ).symm.trans (congrArg _ hĉ₁)))
  obtain ⟨y, hy₁, hy₂, hy₃⟩ := exists_app a.edge (M.δ 1 σ) c.edge ha hs hr
  have hsrc : (modulePairs sN rN sM rM).δ 1 y = x := app_ext
    ((δ_naturality_apply _ 1 y).trans ((congrArg _ hy₁).trans a.src_eq))
    ((δ_naturality_apply _ 1 y).trans ((congrArg _ hy₂).trans
      ((δ_comp_δ_self_apply (i := (1 : Fin 2)) σ).trans
        ((congrArg (M.δ 1) hσ₂).trans m.src_eq))))
    ((δ_naturality_apply _ 1 y).trans ((congrArg _ hy₃).trans c.src_eq))
  have htgt : (modulePairs sN rN sM rM).δ 0 y = z := app_ext
    ((δ_naturality_apply _ 0 y).trans ((congrArg _ hy₁).trans a.tgt_eq))
    ((δ_naturality_apply _ 0 y).trans ((congrArg _ hy₂).trans
      ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl σ).trans
        ((congrArg (M.δ 0) hσ₀).trans (δ_comp_σ_self_apply (0 : Fin 1) b)))))
    ((δ_naturality_apply _ 0 y).trans ((congrArg _ hy₃).trans c.tgt_eq))
  refine ⟨Edge.mk y hsrc htgt, hy₃, Edge.ext hy₁, ?_⟩
  have h := HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (e₀₁ := m)
    (e₁₂ := Edge.id _) (e₀₂ := (Edge.mk y hsrc htgt).map (sndVar sN rN sM rM)) σ hσ₂ hσ₀
    hy₂.symm).toTruncated
  exact h.symm.trans ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _))

end bilinearDomain

namespace selfDomain

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  (h : IsCommutativeModule q s r) {x z : (selfDomain q s r) _⦋0⦌}

include h

/-- Edges into the empty set with homotopic variables are homotopic. -/
theorem homMk_eq_of_variables (hz : (toBase q s r).app _ z = NMarked.pt 0) (e e' : Edge x z)
    (hc : (toBase q s r).app _ e.edge = (toBase q s r).app _ e'.edge)
    (h₁ : HomotopyCategory.homMk (e.map (fstVar q s r)).toTruncated =
      HomotopyCategory.homMk (e'.map (fstVar q s r)).toTruncated)
    (h₂ : HomotopyCategory.homMk (e.map (sndVar q s r)).toTruncated =
      HomotopyCategory.homMk (e'.map (sndVar q s r)).toTruncated) :
    HomotopyCategory.homMk e.toTruncated = HomotopyCategory.homMk e'.toTruncated := by
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have hi : InnerFibration (selfModule.toBase q) :=
    (TransformationArrows.isCoCartesianFibration_toBase
      h.isSymmetricMonoidal.isCoCartesianFibration).1
  have : Quasicategory (selfModule q) :=
    quasicategory_of_innerFibration (selfModule.toBase q)
  exact bilinearDomain.homMk_eq_of_variables (selfModule.toAlgebra_comp q) h hz e e' hc h₁ h₂

/-- Edges of the two variables into the empty set over the required edges of marked sets come,
up to homotopy of the second, from an edge of the domain. -/
theorem exists_edge_of_variables (hz : (toBase q s r).app _ z = NMarked.pt 0)
    (c : Edge ((toBase q s r).app _ x) ((toBase q s r).app _ z))
    (a : Edge ((fstVar q s r).app _ x) ((fstVar q s r).app _ z))
    (m : Edge ((sndVar q s r).app _ x) ((sndVar q s r).app _ z))
    (ha : (selfModule.toBase q).app _ a.edge = (NMarked.relabel NMarked.keepFst).app _ c.edge)
    (hm : s.app _ m.edge = (NMarked.relabel NMarked.keepSnd).app _ c.edge) :
    ∃ e : Edge x z, (toBase q s r).app _ e.edge = c.edge ∧ e.map (fstVar q s r) = a ∧
      HomotopyCategory.homMk (e.map (sndVar q s r)).toTruncated =
        HomotopyCategory.homMk m.toTruncated :=
  bilinearDomain.exists_edge_of_variables (selfModule.toAlgebra_comp q) h hz c a m ha hm

end selfDomain

end InfinityCat
