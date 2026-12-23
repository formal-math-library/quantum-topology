import Canon.Lemmas.InfinityCat.AltSliceLeftFibration
import Canon.Lemmas.InfinityCat.DeformationAnodyne
import Canon.Lemmas.InfinityCat.PrLLimits.SliceFibration
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence

/-!
# Vertices initial over a map, colimits, and a criterion for equivalences

Let `F : D ⟶ C` be an inner fibration of quasicategories.  The vertices of `D` that are initial
over `F` are those at which a left adjoint to `F` is defined and inverse to it; they are closed
under the colimits that `F` preserves.  When every vertex of `D` is initial over `F` and every
vertex of `C` is an image, `F` is a trivial fibration, hence an equivalence.

## Main results

* `InfinityCat.leftAnodyne_vertexZero`: the vertex `0` of a simplex is left anodyne.
* `InfinityCat.IsColimitCocone.isInitialOver`: the closure under colimits.
* `InfinityCat.isEquivalence_of_isInitialOver`: the criterion.

See more: Lurie, *Higher algebra*, proof of Theorem 4.7.3.5; *Higher topos theory*,
Proposition 4.3.1.5.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {J C D : SSet.{u}}

/-- The inclusion of the vertex `0` of a simplex is left anodyne. -/
theorem leftAnodyne_vertexZero (n : ℕ) :
    SSet.leftAnodyne
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[n]) := by
  have : Mono (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[n]) :=
    stdSimplex.isTerminalObj₀.mono_from _
  refine SSet.leftAnodyne_of_deformation _ (stdSimplex.isTerminalObj₀.from _) (contractToZero n)
    (fst _ _) ?_ ?_ ?_
  · ext d y
    exact contractToZero_app_zero n d y
  · ext d y
    exact contractToZero_app_one n d y
  · ext d ⟨p, s⟩
    exact (contractToZero_app_bot n d _ (fun _ => rfl) s).symm

/-- A cocone is extended along every simplex that starts at its apex: the part of the slice over
the simplex that lies over the vertex `0` is the cocone. -/
theorem altSlice.exists_lift_of_apex [Quasicategory C] {p : J ⟶ C} {n : ℕ}
    (c : (altSlice p) _⦋0⦌) (τ : Δ[n] ⟶ C)
    (hc : (altSlice.forget p).app _ c = τ.app _ (stdSimplex.obj₀Equiv.symm 0)) :
    ∃ T : Δ[n] ⟶ altSlice p, T ≫ altSlice.forget p = τ ∧
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[n]) ≫ T =
        SSet.const c := by
  have := leftAnodyne_vertexZero n _ (altSlice.leftFibrations_forget p)
  have sq : CommSq (SSet.const c)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[n])
      (altSlice.forget p) τ := ⟨by rw [const_comp, const_comp, hc]⟩
  exact ⟨sq.lift, sq.fac_right, sq.fac_left⟩

/-- **Colimits of vertices initial over a map.**  For an inner fibration of quasicategories, a
colimit that the map preserves of vertices initial over it is initial over it. -/
theorem IsColimitCocone.isInitialOver [Quasicategory C] {F : D ⟶ C}
    [InnerFibration F] {h : J ⊗ Δ[1] ⟶ D} {x : D _⦋0⦌} (hh : IsColimitCocone h x)
    (hFh : IsColimitCocone (h ≫ F) (F.app _ x))
    (hgood : ∀ j : J _⦋0⦌, IsInitialOver F ((ι₀ ≫ h).app _ j)) : IsInitialOver F x := by
  intro n σ τ hστ hσx
  obtain ⟨hx, hz⟩ := hh
  let p : J ⟶ D := ι₀ ≫ h
  have hx' : ι₁ ≫ h ≫ F = SSet.const (F.app _ x) := by
    rw [← Category.assoc, hx, const_comp]
  have hpF : ι₀ ≫ h ≫ F = p ≫ F := (Category.assoc _ _ _).symm
  let P := altSlice.postcomp (p := p) F (rfl : p ≫ F = p ≫ F)
  let c := altSlice.coconeVertex h x hx
  let c' := altSlice.coconeVertexOf (h ≫ F) (F.app _ x) hpF hx'
  have hPc : P.app _ c = c' :=
    altSlice.obj_ext (Category.assoc _ _ _) (const_comp _ _)
  have hz' : IsStronglyInitial (P.app _ c) := by
    rw [hPc]
    exact (isColimitCocone_iff_isStronglyInitial_coconeVertexOf _ _ _ _).1 hFh
  have : InnerFibration P := altSlice.innerFibration_postcomp F _
  have hinit : IsInitialOver P c := IsStronglyInitial.isInitialOver hz hz'
  -- the cocone in the base, extended along `τ`
  obtain ⟨T, hT, hT₀⟩ := altSlice.exists_lift_of_apex c' τ (by
    refine (SSet.yonedaEquiv_const _).trans ?_
    have := congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ C => φ.app _ (boundaryVertex n 0)) hστ
    rw [← hσx]
    exact this)
  obtain ⟨TG, tv, hTG₀, hTG₁, rfl⟩ := altSlice.exists_lift_eq T
  rw [altSlice.lift_forget'] at hT
  subst hT
  have hcol : ∀ d (j : J.obj d) (q : (Δ[0] : SSet.{u}).obj d) (t : (Δ[1] : SSet.{u}).obj d),
      TG.app d ((j, (SSet.const (stdSimplex.obj₀Equiv.symm 0) :
        (Δ[0] : SSet.{u}) ⟶ Δ[n + 1]).app d q), t) = F.app d (h.app d (j, t)) := by
    have e : (SSet.const c' : (Δ[0] : SSet.{u}) ⟶ altSlice (p ≫ F)) =
        altSlice.lift ((fst J Δ[0] ▷ Δ[1]) ≫ h ≫ F) (SSet.const (F.app _ x))
          (by rw [ι₀_comp_assoc, hpF]) (by rw [ι₁_comp_assoc, hx']; rfl) := by
      refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_const _).trans ?_)
      have hid : (SSet.yonedaEquiv (n := ⦋0⦌)).symm
          (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = 𝟙 (Δ[0] : SSet.{u}) :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      refine altSlice.obj_ext ?_ ?_
      · change _ = ((J ◁ SSet.yonedaEquiv.symm (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) ▷ Δ[1]) ≫ _
        rw [hid, MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight,
          Category.id_comp]
        rfl
      · change _ = SSet.yonedaEquiv.symm (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) ≫ _
        rw [hid, Category.id_comp]
        rfl
    rw [e, altSlice.comp_lift] at hT₀
    obtain ⟨hG, -⟩ := altSlice.eq_of_lift_eq hT₀
    intro d j q t
    exact congrArg (fun φ : (J ⊗ Δ[0]) ⊗ Δ[1] ⟶ C => φ.app d ((j, q), t)) hG
  -- the cocone in the source, extended along `σ` over it
  let S : (J ⊗ (∂Δ[n + 1] : SSet.{u}) : SSet.{u}).Subcomplex :=
    (Subcomplex.range (SSet.const (boundaryVertex n 0) :
      (Δ[0] : SSet.{u}) ⟶ (∂Δ[n + 1] : SSet.{u}))).preimage (snd _ _)
  obtain ⟨f, hf₀, hf₁, hfS⟩ := exists_glueEnds S (((S.ι ≫ fst _ _) ▷ Δ[1]) ≫ h)
    (fst _ _ ≫ p) (snd _ _ ≫ σ)
    (by rw [ι₀_comp_assoc]; rfl)
    (by
      rw [ι₁_comp_assoc, hx]
      ext d y
      obtain ⟨q, hq⟩ := y.2
      refine Eq.trans ?_ (congrArg (σ.app d) hq)
      rw [← hσx, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, const_comp]
      rfl)
  let U := S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  have hU : ∀ b : ((J ⊗ (∂Δ[n + 1] : SSet.{u})) ⊗ Δ[1] : SSet.{u}) _⦋0⦌,
      b ∈ U.obj (op ⦋0⦌) := fun b =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [boundary_obj_eq_univ]))
  obtain ⟨G, hG, hGF⟩ := IsInitialOver.exists_extension (π := F) U hU f
    (((J ◁ (∂Δ[n + 1]).ι) ▷ Δ[1]) ≫ TG) (by
      ext d ⟨⟨⟨j, y⟩, t⟩, hy⟩
      by_cases hs : (j, y) ∈ S.obj d
      · refine (congrArg (F.app d) (hfS d ⟨((j, y), t), hy⟩ hs)).trans ?_
        obtain ⟨q, hq⟩ := hs
        refine (hcol d j q t).symm.trans ?_
        refine congrArg (fun z => TG.app d ((j, z), t)) ?_
        refine Eq.trans ?_ (congrArg Subtype.val hq)
        exact (congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ Δ[n + 1] => φ.app d q)
          (const_comp (boundaryVertex n 0) (∂Δ[n + 1]).ι)).symm
      · obtain ⟨i, rfl⟩ : ∃ i, t = endSimplex d i := exists_eq_endSimplex_of_mem_boundary
          (((Subcomplex.mem_unionProd_iff _ _ _).1 hy).resolve_right hs)
        obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i
        · refine (congrArg (F.app d) (hf₀ d ⟨((j, y), endSimplex d 0), hy⟩ rfl)).trans ?_
          exact (congrArg (fun φ : J ⊗ Δ[n + 1] ⟶ C => φ.app d (j, y.1)) hTG₀).symm
        · refine (congrArg (F.app d) (hf₁ d ⟨((j, y), endSimplex d 1), hy⟩ rfl)).trans ?_
          exact (congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ C => φ.app d y) hστ).trans
            (congrArg (fun φ : J ⊗ Δ[n + 1] ⟶ C => φ.app d (j, y.1)) hTG₁).symm)
    (fun m b _ hb => by
      have ht : Function.Surjective (stdSimplex.asOrderHom b.2) := by
        by_contra h'
        exact hb ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h'))
      obtain ⟨l, hl⟩ := ht 0
      have e : ((((J ⊗ (∂Δ[n + 1] : SSet.{u})) ⊗ Δ[1] : SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b).2) = endSimplex (op ⦋0⦌) 0 :=
        stdSimplex.ext _ _ fun i => le_antisymm
          (((stdSimplex.asOrderHom b.2).monotone (Fin.zero_le l)).trans hl.le) (Fin.zero_le _)
      exact (congrArg (IsInitialOver F) (hf₀ _ ⟨_, hU _⟩ e)).mpr (hgood _))
  have hGU : ∀ d z (hz : z ∈ U.obj d), G.app d z = f.app d ⟨z, hz⟩ := fun d z hz =>
    congrArg (fun φ => φ.app d ⟨z, hz⟩) hG
  have hend : ∀ d (z : (J ⊗ (∂Δ[n + 1] : SSet.{u}) : SSet.{u}).obj d) (i : Fin 2),
      (z, endSimplex d i) ∈ U.obj d := fun d z i => (Subcomplex.mem_unionProd_iff _ _ _).2
    (Or.inl ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  let s : (∂Δ[n + 1] : SSet.{u}) ⟶ altSlice p := altSlice.lift G σ
    (by
      ext d z
      exact (hGU d _ (hend d z 0)).trans (hf₀ d _ rfl))
    (by
      ext d z
      exact (hGU d _ (hend d z 1)).trans (hf₁ d _ rfl))
  have hs : s ≫ P = ∂Δ[n + 1].ι ≫ altSlice.lift TG tv hTG₀ hTG₁ := by
    simp only [s, P, altSlice.lift_postcomp, altSlice.comp_lift]
    congr 1
  have hs₀ : s.app _ (boundaryVertex n 0) = c := by
    refine altSlice.obj_ext ?_ ?_
    · ext d ⟨⟨j, q⟩, t⟩
      have hm : (j, (SSet.yonedaEquiv.symm (boundaryVertex n 0)).app d q) ∈ S.obj d :=
        ⟨q, (congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ (∂Δ[n + 1] : SSet.{u}) => φ.app d q)
          (SSet.yonedaEquiv_symm_zero _)).symm⟩
      exact (hGU d _ ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hm))).trans
        (hfS d _ hm)
    · refine (congrArg (· ≫ σ) (SSet.yonedaEquiv_symm_zero _)).trans ?_
      exact (const_comp _ _).trans (congrArg SSet.const hσx)
  obtain ⟨l, hl, hlP⟩ := hinit n s _ hs hs₀
  refine ⟨l ≫ altSlice.forget p, ?_, ?_⟩
  · rw [← Category.assoc, hl, altSlice.lift_forget']
  · have hsq : P ≫ altSlice.forget (p ≫ F) = altSlice.forget p ≫ F := by
      ext d z
      exact SSet.yonedaEquiv_comp z.1.2 F
    rw [Category.assoc, ← hsq, ← Category.assoc, hlP, altSlice.lift_forget']

/-- A map with every vertex of the source initial over it and every vertex of the target in its
image lifts against all boundary inclusions. -/
theorem hasLiftingProperty_boundary_of_isInitialOver {F : D ⟶ C}
    (hgood : ∀ d : D _⦋0⦌, IsInitialOver F d) (hsurj : ∀ c : C _⦋0⦌, ∃ d, F.app _ d = c)
    (n : ℕ) : HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι F := by
  refine ⟨fun {σ τ} sq => ?_⟩
  match n with
  | 0 =>
    obtain ⟨d, hd⟩ := hsurj (SSet.yonedaEquiv τ)
    have : IsEmpty ((∂Δ[0] : SSet.{u}) _⦋0⦌) := ⟨fun z => absurd z.2 (by simp [boundary_zero])⟩
    refine ⟨⟨{ l := SSet.yonedaEquiv.symm d, fac_left := ?_, fac_right := ?_ }⟩⟩
    · exact hom_ext_of_isEmpty_vertex _ _
    · refine SSet.yonedaEquiv.injective ?_
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hd]
  | n + 1 =>
    obtain ⟨l, hl, hlF⟩ := hgood _ n σ τ sq.w rfl
    exact ⟨⟨{ l := l, fac_left := hl, fac_right := hlF }⟩⟩

/-- **The criterion.**  A map of quasicategories with every vertex of the source initial over it
and every vertex of the target in its image is an equivalence. -/
theorem isEquivalence_of_isInitialOver [Quasicategory D] [Quasicategory C] (F : D ⟶ C)
    (hgood : ∀ d : D _⦋0⦌, IsInitialOver F d) (hsurj : ∀ c : C _⦋0⦌, ∃ d, F.app _ d = c) :
    IsEquivalence F :=
  isEquivalence_of_trivialFibration F (hasLiftingProperty_boundary_of_isInitialOver hgood hsurj)

end InfinityCat
