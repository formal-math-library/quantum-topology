import Canon.Lemmas.InfinityCat.CompactObjects.CompactColimits
import Canon.Lemmas.InfinityCat.ConstantDiagramInitial
import Canon.Lemmas.InfinityCat.PrLLimits.InitialCompact
import Canon.Lemmas.InfinityCat.SmallClosure
import Canon.Lemmas.InfinityCat.Stable.DegenerateSquare
import Canon.Lemmas.InfinityCat.Stable.ExtensionTransfer
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.FullPart

/-!
# Arrows between compact objects are compact

Let `C` be a quasicategory with an initial object `∅`.  An arrow `x ⟶ y` of `C` is the pushout of
the arrow `∅ ⟶ y` and the identity of `x` along the arrow `∅ ⟶ x`, in the quasicategory of arrows.
The arrows out of `∅` are initial over their targets and the identities over their sources, so they
are compact when these are, and so is `x ⟶ y` when both ends are.

See more: Lurie, *Higher topos theory*, Proposition 5.3.5.15.

## Main results

* `InfinityCat.isInitialOver_evalAt_one`: arrows out of an initial object.
* `InfinityCat.isCardinalCompact_of_ends`: arrows between compact objects.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C : SSet.{u}}

/-- An arrow out of a strongly initial vertex is initial over its target. -/
theorem isInitialOver_evalAt_one {z : ((ihom Δ[1]).obj C) _⦋0⦌}
    (hz : IsStronglyInitial
      (((homVertexEquiv Δ[1] C).symm z).app _ (stdSimplex.obj₀Equiv.symm 0))) :
    IsInitialOver (SSet.evalAt C (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) z := by
  intro n σ τ hστ hσ
  rw [comp_evalAt] at hστ
  let B : SSet.{u} := Δ[1] ⊗ Δ[n + 1]
  let D : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  let last : B.Subcomplex :=
    { obj := fun _ => {x | ∀ i, stdSimplex.asOrderHom x.1 i = 1}
      map := fun φ _ hx i => hx (φ.unop.toOrderHom i) }
  let rim : B.Subcomplex := D.preimage (snd _ _)
  obtain ⟨f, hf₁, hf⟩ := exists_glue last rim (last ⊔ rim) le_rfl (last.ι ≫ snd _ _ ≫ τ)
    (lift (rim.ι ≫ fst _ _) (Subcomplex.lift (rim.ι ≫ snd _ _)
      (by rintro d _ ⟨x, rfl⟩; exact x.2)) ≫ MonoidalClosed.uncurry σ)
    (fun d x h₁ h₂ => by
      refine Eq.trans (congrArg (fun φ => φ.app d ⟨x.2, h₂⟩) hστ).symm ?_
      exact congrArg (fun t => (MonoidalClosed.uncurry σ).app d (t, ⟨x.2, h₂⟩))
        (SSet.stdSimplex.ext _ _ fun l => (h₁ l).symm))
  let A : B.Subcomplex := last ⊔ rim
  have hA : ∀ b : B _⦋0⦌, b ∈ A.obj (op ⦋0⦌) := fun b =>
    Or.inr (by simp [rim, D, boundary_obj_eq_univ])
  obtain ⟨F, hF⟩ := hz.exists_extension A hA f fun m b _ hb => by
    have hs : Function.Surjective (stdSimplex.asOrderHom b.2) := by
      by_contra h
      exact hb (Or.inr h)
    have h₀ : ∃ i, stdSimplex.asOrderHom b.1 i = 0 := by
      by_contra h
      exact hb (Or.inl fun i => (by decide : ∀ j : Fin 2, j ≠ 0 → j = 1) _ fun hi => h ⟨i, hi⟩)
    obtain ⟨i, hi⟩ := h₀
    obtain ⟨j, hj⟩ := hs 0
    have hrim : B.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b ∈ rim.obj (op ⦋0⦌) := by
      simp [rim, D, boundary_obj_eq_univ]
    refine (hf _ _ (hA _) hrim).trans ?_
    rw [← hσ, homVertexEquiv_symm_app_eq_lift_comp_uncurry]
    refine congrArg ((MonoidalClosed.uncurry σ).app _) (Prod.ext ?_ (Subtype.ext ?_))
    · exact SSet.stdSimplex.ext _ _ fun _ => le_antisymm
        (((stdSimplex.asOrderHom b.1).monotone (Fin.zero_le i)).trans hi.le) (Fin.zero_le _)
    · exact SSet.stdSimplex.ext _ _ fun _ => le_antisymm
        (((stdSimplex.asOrderHom b.2).monotone (Fin.zero_le j)).trans hj.le) (Fin.zero_le _)
  refine ⟨MonoidalClosed.curry F, MonoidalClosed.uncurry_injective ?_, ?_⟩
  · rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    ext d ⟨x, y⟩
    let b : B.obj d := (x, y.1)
    have hb : b ∈ rim.obj d := y.2
    exact (congrArg (fun φ => φ.app d ⟨b, Or.inr hb⟩) hF).trans (hf d b _ hb)
  · rw [comp_evalAt, MonoidalClosed.uncurry_curry]
    ext d y
    let b : B.obj d := ((const (stdSimplex.obj₀Equiv.symm 1) : Δ[n + 1] ⟶ Δ[1]).app d y, y)
    have hb : b ∈ last.obj d := fun _ => rfl
    exact (congrArg (fun φ => φ.app d ⟨b, Or.inl hb⟩) hF).trans (hf₁ d b _ hb)

/-- **Arrows between compact objects are compact.** -/
theorem isCardinalCompact_of_ends [Quasicategory C] {κ : Cardinal.{w}} (hκ : κ.IsRegular)
    (hC : ∀ K : SSet.{u}, (∀ n, Small.{w} (K.obj n)) → SSet.IsCardinalFiltered.{w} κ K →
      HasColimitsOfShape K C)
    {z₀ : C _⦋0⦌} (hz₀ : IsStronglyInitial z₀) (X : Δ[1] ⟶ C)
    (hX : ∀ i : Fin 2, SSet.IsCardinalCompact.{w} κ (X.app _ (stdSimplex.obj₀Equiv.symm i))) :
    SSet.IsCardinalCompact.{w} κ (homVertexEquiv Δ[1] C X) := by
  have hev : ∀ (i : Fin 2) (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n))
      (p : K ⟶ (ihom Δ[1]).obj C) (c : (coconeSpace p) _⦋0⦌), SSet.IsCardinalFiltered.{w} κ K →
        SSet.IsColimitCocone c → MapsToColimit (SSet.evalAt C (stdSimplex.obj₀Equiv.symm i)) c :=
    fun i K hK p c hfil hc => (mapsToColimit_iff_isColimitCocone _ c).2
      ((isColimitCocone_of_sset hc).evalAt (fun k => hC K hK hfil _) _)
  -- the arrow from `∅` to the given one, and the square of arrows
  obtain ⟨H, hH, hH₀⟩ := exists_extension_ι₁_of_isStronglyInitial hz₀ X
  let q : (Δ[1] : SSet.{u}) ⊗ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
    lift (lift (snd _ _ ≫ fst _ _) (fst _ _) ≫
      mapOfPair ⟨fun x => min x.1 x.2, fun _ _ h => min_le_min h.1 h.2⟩)
        (lift (snd _ _ ≫ snd _ _) (fst _ _) ≫ mapOfPair maxHom)
  let z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom Δ[1]).obj C := MonoidalClosed.curry (q ≫ H)
  have hz : IsInitialExtension squareSpan.ι z := IsInitialExtension.of_evalAt fun k => by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
    rw [comp_evalAt, MonoidalClosed.uncurry_curry, ← isPushoutSquare_iff_isInitialExtension,
      ← isPushoutSquareMap_iff, ← Category.assoc]
    fin_cases i
    · convert isPushoutSquareMap_snd (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ H)
        using 1
      rw [← Category.assoc]
      congr 1
      ext d x <;> refine SSet.stdSimplex.ext _ _ fun l => ?_
      · exact min_eq_right (Fin.zero_le _)
      · exact max_eq_left (Fin.zero_le _)
    · convert isPushoutSquareMap_fst X using 1
      rw [← hH, ← Category.assoc]
      congr 1
      ext d x <;> refine SSet.stdSimplex.ext _ _ fun l => ?_
      · exact min_eq_left (Fin.le_last _)
      · exact max_eq_right (Fin.le_last _)
  -- the arrows of the square
  have hzv : ∀ v, (homVertexEquiv Δ[1] C).symm (z.app _ v) =
      (lift (𝟙 _) (const v) ≫ q) ≫ H := fun v => by
    rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry, Category.assoc]
  have hval : ∀ a b i : Fin 2, ((homVertexEquiv Δ[1] C).symm (z.app _
        (stdSimplex.obj₀Equiv.symm a, stdSimplex.obj₀Equiv.symm b))).app _
          (stdSimplex.obj₀Equiv.symm i) =
        H.app _ (stdSimplex.obj₀Equiv.symm (min a i), stdSimplex.obj₀Equiv.symm (max b i)) :=
    fun a b i => (congrArg (fun φ => φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) (hzv _)).trans
      (congrArg (H.app (op ⦋0⦌)) (Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl)
        (SSet.stdSimplex.ext _ _ fun _ => rfl)))
  have hH₁ : ∀ i : Fin 2, H.app _ (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm 1) =
      X.app _ (stdSimplex.obj₀Equiv.symm i) := fun i => by
    rw [← hH, NatTrans.comp_app_apply, ι₁_app_zero]
  have hv : ∀ v : (squareSpan : SSet.{u}) _⦋0⦌,
      SSet.IsCardinalCompact.{w} κ (z.app _ v.1) := by
    rintro ⟨⟨a, b⟩, hab⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective b
    by_cases hj : j = 0
    · subst hj
      refine IsInitialOver.isCardinalCompact (isInitialOver_evalAt_one ?_) (hev 1) ?_
      · exact ((hval i 0 0).trans (hH₀ _)).symm ▸ hz₀
      · refine Eq.mpr (congrArg (SSet.IsCardinalCompact.{w} κ) ?_) (hX i)
        exact (hval i 0 1).trans ((congrArg (fun t => H.app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm t, stdSimplex.obj₀Equiv.symm 1))
            (min_eq_left (Fin.le_last _))).trans (hH₁ i))
    · obtain rfl : j = 1 := Fin.eq_one_of_ne_zero j hj
      have hi : i = 0 := hab.elim (fun h => h 0) fun h => absurd (h 0) hj
      subst hi
      refine IsInitialOver.isCardinalCompact
        (isInitialOver_evalAt_zero 1 (X.app _ (stdSimplex.obj₀Equiv.symm 0)) ?_) (hev 0) ?_
      · refine (hzv _).trans (Eq.trans ?_ (congrArg const (hH₁ 0)))
        refine Eq.trans (congrArg (· ≫ H) ?_) (const_comp _ H)
        ext d x <;> refine SSet.stdSimplex.ext _ _ fun l => ?_
        · exact min_eq_left (Fin.zero_le _)
        · exact max_eq_left (Fin.le_last _)
      · refine Eq.mpr (congrArg (SSet.IsCardinalCompact.{w} κ) ?_) (hX 0)
        exact (hval 0 1 0).trans (hH₁ 0)
  have hz' := (isPushoutSquare_iff_squareSpan z).1
    ((isPushoutSquare_iff_isInitialExtension z).2 hz)
  have h := hz'.isCardinalCompact hκ (hasCardinalLT_nonDegenerate_of_finite hκ) fun v => by
    rw [ι₀_comp_assoc, ← Category.assoc ι₀, ι₀_squareCollapse, Category.id_comp]
    exact hv v
  convert h using 1
  refine (Equiv.eq_symm_apply _).1 (Eq.trans ?_ (hzv _).symm)
  rw [← hH]
  congr 1
  ext d x <;> refine SSet.stdSimplex.ext _ _ fun l => ?_
  · exact (min_eq_right (Fin.le_last _)).symm
  · exact (max_eq_left (Fin.le_last _)).symm

end InfinityCat
