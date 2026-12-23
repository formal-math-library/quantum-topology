import Canon.Lemmas.InfinityCat.PrLLimits.InitialOver
import Canon.Lemmas.InfinityCat.CommaCylinder
import Canon.Lemmas.SSet.CoconeSpaceMap

/-!
# Vertices initial over a functor that preserves filtered colimits are compact

Let `f : M ⟶ A` be a map of simplicial sets and `v` a vertex of `M` that is initial over `f`.
Then the arrows out of `v` are a deformation retract, over their targets, of the arrows out of
`f v` to values of `f`. So `v` is `κ`-compact if `f v` is and `f` preserves `κ`-filtered
colimits; this is how free objects of comma categories and products are seen to be compact.

## Main results

* `InfinityCat.IsInitialOver.exists_cylinder`: lifting of arrows out of the vertex.
* `InfinityCat.IsInitialOver.exists_comma_retract`: the retraction.
* `InfinityCat.IsInitialOver.isCardinalCompact`: compactness.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.IsInitialOver

variable {M A : SSet.{u}} {f : M ⟶ A} {v : M _⦋0⦌}

/-- A family of arrows out of `f v` to values of `f` lifts to a family of arrows out of `v`,
extending any lift given on a simplicial subset. -/
theorem exists_cylinder (hv : IsInitialOver f v) {B : SSet.{u}} (S : B.Subcomplex) (e : B ⟶ M)
    (K : B ⊗ Δ[1] ⟶ A) (hK₀ : ι₀ ≫ K = SSet.const (f.app _ v)) (hK₁ : ι₁ ≫ K = e ≫ f)
    (c : (S : SSet.{u}) ⊗ Δ[1] ⟶ M) (hc₀ : ι₀ ≫ c = SSet.const v) (hc₁ : ι₁ ≫ c = S.ι ≫ e)
    (hcf : c ≫ f = (S.ι ▷ Δ[1]) ≫ K) :
    ∃ C : B ⊗ Δ[1] ⟶ M, ι₀ ≫ C = SSet.const v ∧ ι₁ ≫ C = e ∧ C ≫ f = K ∧
      (S.ι ▷ Δ[1]) ≫ C = c := by
  obtain ⟨w, hw₀, hw₁, hwc⟩ := exists_glueEnds S c (SSet.const v) e
    (by rw [hc₀, comp_const]) hc₁
  let U : (B ⊗ Δ[1] : SSet.{u}).Subcomplex :=
    S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  have hends : ∀ (d : SimplexCategoryᵒᵖ) (x : B.obj d) (i : Fin 2),
      (x, endSimplex d i) ∈ U.obj d := fun d x i =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
      ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  have hU : ∀ b : (B ⊗ Δ[1] : SSet.{u}) _⦋0⦌, b ∈ U.obj (op ⦋0⦌) := fun b =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [boundary_obj_eq_univ]))
  obtain ⟨C, hC, hCf⟩ := IsInitialOver.exists_extension (π := f) U hU w K
    (by
      ext d ⟨⟨x, t⟩, hy⟩
      by_cases hx : x ∈ S.obj d
      · exact (congrArg (f.app d) (hwc d ⟨(x, t), hy⟩ hx)).trans
          (congrArg (fun φ => φ.app d (⟨x, hx⟩, t)) hcf)
      · obtain ⟨i, rfl⟩ : ∃ i, t = endSimplex d i := exists_eq_endSimplex_of_mem_boundary
          (((Subcomplex.mem_unionProd_iff _ _ _).1 hy).resolve_right hx)
        obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
        · refine (congrArg (f.app d) (hw₀ d ⟨(x, endSimplex d 0), hy⟩ rfl)).trans ?_
          exact (congrArg (fun φ : B ⟶ A => φ.app d x) ((const_comp v f).trans hK₀.symm))
        · refine (congrArg (f.app d) (hw₁ d ⟨(x, endSimplex d 1), hy⟩ rfl)).trans ?_
          exact (congrArg (fun φ : B ⟶ A => φ.app d x) hK₁.symm))
    fun n b hb hbU => by
      have hs : Function.Surjective (stdSimplex.asOrderHom b.2) := by
        by_contra h
        exact hbU ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h))
      obtain ⟨l, hl⟩ := hs 0
      have he : ((B ⊗ Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b).2 =
          endSimplex (op ⦋0⦌) 0 := by
        refine SSet.stdSimplex.ext _ _ fun i => ?_
        exact le_antisymm (((stdSimplex.asOrderHom b.2).monotone (Fin.zero_le l)).trans hl.le)
          (Fin.zero_le _)
      have hval : w.app (op ⦋0⦌) ⟨(B ⊗ Δ[1] : SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b, hU _⟩ = v := (hw₀ _ _ he).trans (by simp)
      rw [hval]
      exact hv
  refine ⟨C, ?_, ?_, hCf, ?_⟩
  · ext d x
    exact (congrArg (fun φ => φ.app d ⟨_, hends d x 0⟩) hC).trans (hw₀ d _ rfl)
  · ext d x
    exact (congrArg (fun φ => φ.app d ⟨_, hends d x 1⟩) hC).trans (hw₁ d _ rfl)
  · ext d ⟨⟨x, hx⟩, t⟩
    exact (congrArg (fun φ => φ.app d ⟨(x, t), (Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inr hx)⟩) hC).trans (hwc d _ hx)

/-- The arrows out of `v` are a deformation retract, over their targets, of the arrows out of
`f v` to values of `f`. -/
theorem exists_comma_retract (hv : IsInitialOver f v) :
    ∃ (Φ : comma (SSet.const (X := Δ[0]) v) (𝟙 M) ⟶ comma (SSet.const (X := Δ[0]) (f.app _ v)) f)
      (Ψ : comma (SSet.const (X := Δ[0]) (f.app _ v)) f ⟶ comma (SSet.const (X := Δ[0]) v) (𝟙 M))
      (H : comma (SSet.const (X := Δ[0]) v) (𝟙 M) ⊗ Δ[1] ⟶
        comma (SSet.const (X := Δ[0]) v) (𝟙 M)),
      Φ ≫ comma.toProd _ _ = comma.toProd _ _ ∧ Ψ ≫ comma.toProd _ _ = comma.toProd _ _ ∧
      ι₀ ≫ H = Φ ≫ Ψ ∧ ι₁ ≫ H = 𝟙 _ ∧ H ≫ comma.toProd _ _ = fst _ _ ≫ comma.toProd _ _ := by
  let pv : (Δ[0] : SSet.{u}) ⟶ M := SSet.const v
  let pb : (Δ[0] : SSet.{u}) ⟶ A := SSet.const (f.app _ v)
  let P := comma.toProd pv (𝟙 M)
  let Q := comma.toProd pb f
  have hP₀ := ι₀_commaCylinder (𝟙 (comma pv (𝟙 M)))
  have hP₁ := ι₁_commaCylinder (𝟙 (comma pv (𝟙 M)))
  have hQ₀ := ι₀_commaCylinder (𝟙 (comma pb f))
  have hQ₁ := ι₁_commaCylinder (𝟙 (comma pb f))
  obtain ⟨Φ, hΦc, hΦ⟩ := exists_commaCylinder_eq (p := pb) (q := f) P
    (commaCylinder (𝟙 (comma pv (𝟙 M))) ≫ f)
    (by rw [← Category.assoc, hP₀]; simp [pv, pb, P])
    (by rw [← Category.assoc, hP₁]; simp [P])
  obtain ⟨C, hC₀, hC₁, hCf, -⟩ := hv.exists_cylinder (⊥ : (comma pb f).Subcomplex)
    (Q ≫ snd _ _) (commaCylinder (𝟙 (comma pb f)))
    (by rw [hQ₀]; simp [pb]) (by rw [hQ₁]; simp [Q])
    (fst _ _ ≫ Subcomplex.isInitialBot.to M) (Subcomplex.isInitialBot.hom_ext _ _)
    (Subcomplex.isInitialBot.hom_ext _ _) (by ext d ⟨⟨_, hx⟩, _⟩; exact False.elim hx)
  obtain ⟨Ψ, hΨc, hΨ⟩ := exists_commaCylinder_eq (p := pv) (q := 𝟙 M) Q C
    (by rw [hC₀]; simp [pv]) (by rw [hC₁]; simp [Q])
  have hΨΦ : Ψ ≫ Φ = 𝟙 _ := by
    refine comma_hom_ext ?_ (by rw [Category.assoc, hΦ, hΨ, Category.id_comp])
    have e := commaCylinder_comp Ψ (𝟙 (comma pv (𝟙 M)))
    rw [Category.comp_id] at e
    rw [commaCylinder_comp, hΦc, ← Category.assoc, ← e, hΨc, hCf]
  let Z := comma pv (𝟙 M)
  let S : (Z ⊗ Δ[1] : SSet.{u}).Subcomplex :=
    (⊥ : Z.Subcomplex).unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  obtain ⟨g, hg₀, hg₁, -⟩ := exists_glueEnds (⊥ : Z.Subcomplex)
    (fst _ _ ≫ (⊥ : Z.Subcomplex).ι) (Φ ≫ Ψ) (𝟙 Z)
    (Subcomplex.isInitialBot.hom_ext _ _) (Subcomplex.isInitialBot.hom_ext _ _)
  have hgend : ∀ {W : SSet.{u}} (G : Z ⟶ W), Φ ≫ Ψ ≫ G = G → g ≫ G = S.ι ≫ fst Z Δ[1] ≫ G := by
    intro W G hG
    ext d y
    obtain ⟨i, hi⟩ := exists_eq_endSimplex_of_mem_boundary
      (((Subcomplex.mem_unionProd_iff _ _ y.1).1 y.2).resolve_right fun h => h.elim)
    obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
    · exact (congrArg (G.app d) (hg₀ d y hi)).trans
        (congrArg (fun φ : Z ⟶ W => φ.app d y.1.1) hG)
    · exact congrArg (G.app d) (hg₁ d y hi)
  have hgP : g ≫ P = S.ι ≫ fst Z Δ[1] ≫ P := hgend P (by rw [hΨ, hΦ])
  have hgΦ : g ≫ Φ = S.ι ≫ fst Z Δ[1] ≫ Φ := hgend Φ (by rw [hΨΦ, Category.comp_id])
  obtain ⟨L, hL₀, hL₁, hLf, hLg⟩ := hv.exists_cylinder S (fst Z Δ[1] ≫ P ≫ snd _ _)
    (commaCylinder (fst Z Δ[1] ≫ Φ))
    (by rw [ι₀_commaCylinder, Category.assoc, reassoc_of% hΦ]; simp [pb])
    (by rw [ι₁_commaCylinder, Category.assoc, reassoc_of% hΦ]; simp [P])
    (commaCylinder g) (by rw [ι₀_commaCylinder]; simp [pv])
    (by rw [ι₁_commaCylinder, reassoc_of% hgP]; simp [P])
    (by
      have e := commaCylinder_comp g (𝟙 Z)
      rw [Category.comp_id] at e
      rw [← commaCylinder_comp, ← hgΦ, commaCylinder_comp, hΦc, e, Category.assoc])
  obtain ⟨H, hHc, hH⟩ := exists_commaCylinder_eq (p := pv) (q := 𝟙 M) (fst Z Δ[1] ≫ P) L
    (by rw [hL₀]; simp [pv]) (by rw [hL₁]; simp [P])
  have hSg : S.ι ≫ H = g := by
    refine comma_hom_ext ?_ ?_
    · rw [commaCylinder_comp, hHc, hLg]
    · rw [Category.assoc, hH]; exact hgP.symm
  have hends : ∀ (d : SimplexCategoryᵒᵖ) (x : Z.obj d) (i : Fin 2),
      (x, endSimplex d i) ∈ S.obj d := fun d x i =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
      ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  refine ⟨Φ, Ψ, H, hΦ, hΨ, ?_, ?_, hH⟩
  · ext d x
    exact (congrArg (fun φ => φ.app d ⟨_, hends d x 0⟩) hSg).trans (hg₀ d _ rfl)
  · ext d x
    exact (congrArg (fun φ => φ.app d ⟨_, hends d x 1⟩) hSg).trans (hg₁ d _ rfl)

/-- A vertex initial over a map that preserves `κ`-filtered colimits is `κ`-compact when its
image is. -/
theorem isCardinalCompact (hv : IsInitialOver f v) {κ : Cardinal.{w}}
    (hf : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ M)
      (c : (coconeSpace p) _⦋0⦌), SSet.IsCardinalFiltered.{w} κ K → SSet.IsColimitCocone c →
        MapsToColimit f c)
    (hb : SSet.IsCardinalCompact.{w} κ (f.app _ v)) : SSet.IsCardinalCompact.{w} κ v := by
  intro K hK p c hfil hcol
  obtain ⟨c', -, hl, hc'⟩ := hf K hK p c hfil hcol
  have hcoc : coconeHomotopy c' = coconeHomotopy c ≫ f := by
    rw [← coconeHomotopy_coconeSpaceMap]
    exact congrArg (fun l => ((Δ[1] : SSet.{u}) ◁
      (lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫
        MonoidalClosed.uncurry (SSet.yonedaEquiv.symm l))) ≫ (ihom.ev Δ[1]).app A)
      (hl.trans (coconeLegs_coconeSpaceMap f p c).symm)
  obtain ⟨Φ, Ψ, H, hΦ, hΨ, H₀, H₁, hH⟩ := hv.exists_comma_retract
  obtain ⟨rA, hA⟩ := exists_isPullback_comma_precomp
    (SSet.const (X := Δ[0]) v) (𝟙 M) (coconeHomotopy c) (Category.comp_id _)
  obtain ⟨rM, hM⟩ := exists_isPullback_comma_precomp (SSet.const (X := Δ[0]) (f.app _ v)) f
    (coconeHomotopy c) hcoc.symm
  exact isWeakEquivalence_fst_of_retract_over hA hM _ Φ hΦ Ψ hΨ H H₀ H₁ hH
    (hb K hK (p ≫ f) c' hfil hc')

end InfinityCat.IsInitialOver
