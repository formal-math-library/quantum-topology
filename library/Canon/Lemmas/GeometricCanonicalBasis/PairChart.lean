import Canon.Lemmas.GeometricCanonicalBasis.FlagMorphisms
import Canon.Lemmas.GeometricCanonicalBasis.PairCell

/-!
# Charts and cells of the scheme of pairs of stable flags

Let `Z` be the fibre product of two schemes of representations with a stable flag over the space of
representations. The pairs of flags that have coordinates for given bijections form an open
subscheme of `Z` (`exists_pairChart`), and the pairs in a cell form a locally closed subscheme that
is an affine space (`exists_pairCell`).
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry Limits

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {I Ω : Type u} [Finite I] {out inn : Ω → I} {k : Type u} [Field k] {m m' : ℕ} {d : I → ℕ}
  {ν : Fin m → I → ℕ} {ν' : Fin m' → I → ℕ} {T : Scheme.{u}}

/-- The open chart of a family of bijections. -/
theorem exists_flagChart (σ : ∀ i, (Σ r, Fin (ν r i)) ≃ Fin (d i)) :
    ∃ φ : 𝔸(ChartIndex out inn ν; Spec (.of k)) ⟶ flagScheme out inn k d ν, IsOpenImmersion φ ∧
      φ ≫ flagMap out inn k d ν ≫ (repSpace out inn k d ↘ Spec (.of k)) =
        (𝔸(ChartIndex out inn ν; Spec (.of k)) ↘ Spec (.of k)) ∧
      IsChartPoint σ (AffineSpace.coord _) (φ ≫ flagMap out inn k d ν) (flagPoint φ) ∧
      ∀ ⦃T : Scheme.{u}⦄ (f : T ⟶ flagScheme out inn k d ν) (c : ChartIndex out inn ν → Γ(T, ⊤)),
        IsChartPoint σ c (f ≫ flagMap out inn k d ν) (flagPoint f) →
          ∃ g : T ⟶ 𝔸(ChartIndex out inn ν; Spec (.of k)), g ≫ φ = f := by
  obtain ⟨ξ, hξ, -⟩ := exists_isOpenChart (out := out) (inn := inn) (k := k) (d := d) (ν := ν)
  let E := flagFamilyRepresentableBy out inn k d ν
  let φ := E.homEquiv.symm (ξ σ)
  have hφ : E.homEquiv φ = ξ σ := Equiv.apply_symm_apply _ _
  have hpt : IsChartPoint σ (AffineSpace.coord _) (φ ≫ flagMap out inn k d ν) (flagPoint φ) := by
    have := (hξ σ).2.1
    rw [← hφ] at this
    rwa [comp_flagMap]
  have hover : φ ≫ flagMap out inn k d ν ≫ (repSpace out inn k d ↘ Spec (.of k)) =
      (𝔸(ChartIndex out inn ν; Spec (.of k)) ↘ Spec (.of k)) := by
    rw [← Category.assoc, comp_flagMap, hφ, (hξ σ).2.2]
  refine ⟨φ, (hξ σ).1.isOpenImmersion E, hover, hpt, fun T f c hc => ?_⟩
  let g : T ⟶ 𝔸(ChartIndex out inn ν; Spec (.of k)) := AffineSpace.homOfVector
    (f ≫ flagMap out inn k d ν ≫ (repSpace out inn k d ↘ Spec (.of k))) c
  have hg : g.appTop ∘ AffineSpace.coord _ = c := funext (AffineSpace.homOfVector_appTop_coord _ _)
  have h := hpt.pullback g
  rw [hg] at h
  obtain ⟨h₁, h₂⟩ := h.ext hc (by
    rw [Category.assoc, Category.assoc, hover, AffineSpace.homOfVector_over, Category.assoc])
  refine ⟨g, hom_flagScheme_ext (by rw [Category.assoc, h₁]) fun i => ?_⟩
  rw [flagPoint_comp]
  exact congrFun h₂ i

variable {Z : Scheme.{u}} {a : Z ⟶ flagScheme out inn k d ν} {a' : Z ⟶ flagScheme out inn k d ν'}

/-- The morphism `f` to the scheme `Z` of pairs of stable flags has the coordinates `c'` and `c`. -/
abbrev HasCoord (a : Z ⟶ flagScheme out inn k d ν) (a' : Z ⟶ flagScheme out inn k d ν')
    (e σ' : ∀ i, (Σ r, Fin (ν' r i)) ≃ Fin (d i)) (σ : ∀ i, (Σ r, Fin (ν r i)) ≃ Fin (d i))
    (f : T ⟶ Z) (c' : ChartIndex out inn ν' → Γ(T, ⊤)) (c : ChartIndex out inn ν → Γ(T, ⊤)) :
    Prop :=
  IsPairPoint e σ' σ c' c ((f ≫ a') ≫ flagMap out inn k d ν') (flagPoint (f ≫ a'))
    (flagPoint (f ≫ a))

/-- Coordinates of a morphism pull back to coordinates of its composite with another one. -/
theorem HasCoord.comp {e σ' : ∀ i, (Σ r, Fin (ν' r i)) ≃ Fin (d i)}
    {σ : ∀ i, (Σ r, Fin (ν r i)) ≃ Fin (d i)} {f : T ⟶ Z} {c' : ChartIndex out inn ν' → Γ(T, ⊤)}
    {c : ChartIndex out inn ν → Γ(T, ⊤)} (h : HasCoord a a' e σ' σ f c' c) {T' : Scheme.{u}}
    (g : T' ⟶ T) : HasCoord a a' e σ' σ (g ≫ f) (g.appTop ∘ c') (g.appTop ∘ c) := by
  have := h.pullback g
  simp only [← flagPoint_comp] at this
  simpa only [HasCoord, Category.assoc] using this

/-- The pairs of stable flags with coordinates for given bijections form an open subscheme. -/
theorem exists_pairChart (w : a ≫ flagMap out inn k d ν = a' ≫ flagMap out inn k d ν')
    (e σ' : ∀ i, (Σ r, Fin (ν' r i)) ≃ Fin (d i)) (σ : ∀ i, (Σ r, Fin (ν r i)) ≃ Fin (d i)) :
    ∃ (U : Scheme.{u}) (j : U ⟶ Z) (c' : ChartIndex out inn ν' → Γ(U, ⊤))
      (c : ChartIndex out inn ν → Γ(U, ⊤)), IsOpenImmersion j ∧ HasCoord a a' e σ' σ j c' c ∧
      ∀ ⦃T : Scheme.{u}⦄ (f : T ⟶ Z) (b' : ChartIndex out inn ν' → Γ(T, ⊤))
        (b : ChartIndex out inn ν → Γ(T, ⊤)),
        HasCoord a a' e σ' σ f b' b → ∃ g : T ⟶ U, g ≫ j = f := by
  obtain ⟨φ', hφ', -, hpt', hfac'⟩ := exists_flagChart (out := out) (inn := inn) (k := k) σ'
  obtain ⟨φ, hφ, -, hpt, hfac⟩ := exists_flagChart (out := out) (inn := inn) (k := k) σ
  let i₁ : pullback a' φ' ⟶ Z := pullback.fst a' φ'
  let c' : ChartIndex out inn ν' → Γ(pullback a' φ', ⊤) :=
    (pullback.snd a' φ').appTop ∘ AffineSpace.coord _
  have hc' : IsChartPoint σ' c' ((i₁ ≫ a') ≫ flagMap out inn k d ν') (flagPoint (i₁ ≫ a')) := by
    have := hpt'.pullback (pullback.snd a' φ')
    simp only [← flagPoint_comp, ← Category.assoc, ← pullback.condition] at this
    exact this
  have hst : IsStableFlag ((i₁ ≫ a') ≫ flagMap out inn k d ν') (flagPoint (i₁ ≫ a)) := by
    have := isStableFlag_flagPoint (i₁ ≫ a)
    rwa [Category.assoc, w, ← Category.assoc] at this
  obtain ⟨θ, hθ, hθ'⟩ := exists_hom_flagScheme (hst.act (coordFrame σ' e c')⁻¹)
  have key {T : Scheme.{u}} (f : T ⟶ pullback a' φ') : (f ≫ θ) ≫ flagMap out inn k d ν =
        repAct (coordFrame σ' e (f.appTop ∘ c'))⁻¹ (((f ≫ i₁) ≫ a') ≫ flagMap out inn k d ν') ∧
      flagPoint (f ≫ θ) = fun i =>
        (flagPoint ((f ≫ i₁) ≫ a) i).act (coordFrame σ' e (f.appTop ∘ c') i)⁻¹ := by
    refine ⟨?_, funext fun i => ?_⟩
    · rw [Category.assoc, hθ, comp_repAct_coordFrame]
      simp only [Category.assoc]
    · have hi : flagPoint θ i = (flagPoint (i₁ ≫ a) i).act (coordFrame σ' e c' i)⁻¹ :=
        congrFun hθ' i
      rw [flagPoint_comp, hi, pullback_act_coordFrame, ← flagPoint_comp, Category.assoc]
  refine ⟨pullback θ φ, pullback.fst θ φ ≫ i₁, (pullback.fst θ φ).appTop ∘ c',
    (pullback.snd θ φ).appTop ∘ AffineSpace.coord _, inferInstance, ⟨?_, ?_⟩, fun T f b' b hb => ?_⟩
  · have := hc'.pullback (pullback.fst θ φ)
    simp only [← flagPoint_comp] at this
    simpa only [Category.assoc] using this
  · have := hpt.pullback (pullback.snd θ φ)
    simp only [← flagPoint_comp, ← Category.assoc, ← pullback.condition] at this
    rw [(key _).1, (key _).2] at this
    exact this
  · obtain ⟨g', hg'⟩ := hfac' (f ≫ a') b' hb.snd
    let h₁ : T ⟶ pullback a' φ' := pullback.lift f g' hg'.symm
    have hf : h₁ ≫ i₁ = f := pullback.lift_fst _ _ _
    have hb' : h₁.appTop ∘ c' = b' := by
      have := hc'.pullback h₁
      simp only [← flagPoint_comp, ← Category.assoc] at this
      rw [hf] at this
      exact this.eq hb.snd
    obtain ⟨g, hg⟩ := hfac (h₁ ≫ θ) b (by
      rw [(key h₁).1, (key h₁).2, hf, hb']
      exact hb.fst)
    refine ⟨pullback.lift h₁ g hg.symm, ?_⟩
    rw [← Category.assoc, pullback.lift_fst, hf]

/-- The pairs of stable flags in a cell form a locally closed affine space. -/
theorem exists_pairCell (hZ : IsPullback a a' (flagMap out inn k d ν) (flagMap out inn k d ν'))
    {e : ∀ i, (Σ r, Fin (ν' r i)) ≃ Fin (d i)} (he : ∀ i, Monotone fun b => level ((e i).symm b))
    (σ' : ∀ i, (Σ r, Fin (ν' r i)) ≃ Fin (d i)) (σ : ∀ i, (Σ r, Fin (ν r i)) ≃ Fin (d i)) :
    ∃ ψ : 𝔸(CellIndex out inn e σ' σ; Spec (.of k)) ⟶ Z, IsImmersion ψ ∧
      ((ψ ≫ a') ≫ flagMap out inn k d ν') ≫ (repSpace out inn k d ↘ Spec (.of k)) =
        (𝔸(CellIndex out inn e σ' σ; Spec (.of k)) ↘ Spec (.of k)) ∧
      HasCoord a a' e σ' σ ψ (cellCoord' (AffineSpace.coord _)) (cellCoord (AffineSpace.coord _)) ∧
      ∀ ⦃T : Scheme.{u}⦄ (f : T ⟶ Z) (c' : ChartIndex out inn ν' → Γ(T, ⊤))
        (c : ChartIndex out inn ν → Γ(T, ⊤)), HasCoord a a' e σ' σ f c' c →
          (∀ i, IsCellMatrix level (σ' i) (flagMatrix c' i)) →
          (∀ i, IsCellMatrix level (σ i) (flagMatrix c i)) →
            ∃ g : T ⟶ 𝔸(CellIndex out inn e σ' σ; Spec (.of k)), g ≫ ψ = f := by
  obtain ⟨x, V', V, h, hx⟩ := exists_isPairPoint he
    (AffineSpace.coord (n := CellIndex out inn e σ' σ) (Spec (.of k)))
    (𝔸(CellIndex out inn e σ' σ; Spec (.of k)) ↘ Spec (.of k))
  have hV : IsStableFlag x V := by
    have := h.fst.isStableFlag.act (coordFrame σ' e (cellCoord' (AffineSpace.coord _)))
    rw [← repAct_mul, mul_inv_cancel, repAct_one] at this
    simpa only [← BundleFlag.act_mul, mul_inv_cancel, BundleFlag.act_one] using this
  obtain ⟨f', hf', rfl⟩ := exists_hom_flagScheme h.snd.isStableFlag
  obtain ⟨f, hf, rfl⟩ := exists_hom_flagScheme hV
  let ψ := hZ.lift f f' (hf.trans hf'.symm)
  have h₁ : ψ ≫ a = f := hZ.lift_fst _ _ _
  have h₂ : ψ ≫ a' = f' := hZ.lift_snd _ _ _
  have hψ : HasCoord a a' e σ' σ ψ (cellCoord' (AffineSpace.coord _))
      (cellCoord (AffineSpace.coord _)) := by
    rw [HasCoord, h₁, h₂, hf']
    exact h
  have hover : ((ψ ≫ a') ≫ flagMap out inn k d ν') ≫ (repSpace out inn k d ↘ Spec (.of k)) =
      (𝔸(CellIndex out inn e σ' σ; Spec (.of k)) ↘ Spec (.of k)) := by rw [h₂, hf', hx]
  refine ⟨ψ, ?_, hover, hψ, fun T f c' c hc h' h'' => ?_⟩
  · obtain ⟨U, j, b', b, hj, hb, hfac⟩ := exists_pairChart hZ.w e σ' σ
    obtain ⟨g, hg⟩ := hfac ψ _ _ hψ
    let ret : U ⟶ 𝔸(CellIndex out inn e σ' σ; Spec (.of k)) := AffineSpace.homOfVector
      (((j ≫ a') ≫ flagMap out inn k d ν') ≫ (repSpace out inn k d ↘ Spec (.of k)))
      (cellRestrict b' b)
    have hret : g ≫ ret = 𝟙 _ := by
      refine AffineSpace.hom_ext ?_ fun i => ?_
      · rw [Category.assoc, AffineSpace.homOfVector_over, Category.id_comp, ← hover, ← hg]
        simp only [Category.assoc]
      · have hgb := hb.comp g
        rw [hg] at hgb
        obtain ⟨e₁, e₂⟩ := hgb.eq hψ
        have := congrFun (cellRestrict_comp (e := e) (σ' := σ') (σ := σ) g.appTop.hom b' b) i
        rw [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop]
        refine (congrArg g.appTop (AffineSpace.homOfVector_appTop_coord _ _ i)).trans
          (this.symm.trans ?_)
        exact (congrFun (congrArg₂ cellRestrict e₁ e₂) i).trans
          (congrFun (cellRestrict_cellCoord (AffineSpace.coord _)) i)
    have : IsImmersion (g ≫ ret) := hret ▸ inferInstance
    have := IsImmersion.of_comp g ret
    rw [← hg]
    infer_instance
  · let z : CellIndex out inn e σ' σ → Γ(T, ⊤) := cellRestrict c' c
    let g : T ⟶ 𝔸(CellIndex out inn e σ' σ; Spec (.of k)) := AffineSpace.homOfVector
      (((f ≫ a') ≫ flagMap out inn k d ν') ≫ (repSpace out inn k d ↘ Spec (.of k))) z
    have hg : g.appTop ∘ AffineSpace.coord _ = z :=
      funext (AffineSpace.homOfVector_appTop_coord _ _)
    obtain ⟨h₃, h₄⟩ := hc.eq_cellCoord he h' h''
    have hgψ := hψ.comp g
    rw [show g.appTop ∘ cellCoord (AffineSpace.coord (Spec (.of k))) = c from
      (cellCoord_comp g.appTop.hom _).symm.trans ((congrArg cellCoord hg).trans h₄)] at hgψ
    obtain ⟨h₅, h₆, h₇⟩ := hgψ.ext hc (fun i =>
      (flagMatrix_cellCoord'_comp g.appTop.hom _ i).symm.trans
        ((congrArg (fun z => flagMatrix (cellCoord' z) i) hg).trans (h₃ i))) (by
      rw [← AffineSpace.homOfVector_over (((f ≫ a') ≫ flagMap out inn k d ν') ≫
        (repSpace out inn k d ↘ Spec (.of k))) z, ← hover]
      simp only [Category.assoc]
      rfl)
    refine ⟨g, hZ.hom_ext (hom_flagScheme_ext ?_ (congrFun h₇))
      (hom_flagScheme_ext h₅ (congrFun h₆))⟩
    rw [Category.assoc, hZ.w, ← Category.assoc, h₅, Category.assoc, ← hZ.w, Category.assoc]

end ComparisonTheorems.GeometricCanonicalBasis
