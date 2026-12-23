import Canon.Lemmas.ClassicalLanglands.BunUnipotent.CharacterFrame
import Canon.Lemmas.ClassicalLanglands.CurveBridge.DetFibre
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.CorootUnique
import Canon.Lemmas.ClassicalLanglands.TorusTorsor.DivisorSurjective
import Canon.Lemmas.ClassicalLanglands.TorusTorsor.OfCocycle
import Canon.Lemmas.LanglandsStatement.Whittaker.LineFrames

/-!
# The torus bundle `ρ(ω)` exists

A line `θ` with a cocharacter `l` of a split torus gives the torsor with transition functions
`χ ↦ u ^ l χ`, where `u` are those of `θ`. The line of a character `χ` of this torsor is the
power `θ^{l χ}`.

## Main results

* `AlgebraicGeometry.SplitTorus.exists_pushoutTorsor`: the torsor of a line and a cocharacter.
* `LanglandsStatement.exists_isRhoTorsor`: a torsor that is the push-out along `2ρ` exists.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules ClassicalLanglands LanglandsStatement
open scoped MonObj

namespace AlgebraicGeometry.SplitTorus

variable {k : Type u} [CommRing k] {M : Type u} [AddCommGroup M]
  {Y : Over (Spec (CommRingCat.of k))}

/-- The point of the torus over an open given by a unit and a cocharacter. -/
def powerPoint (l : M →+ ℤ) {W : Y.left.Opens} (a : Γ(Y.left, W)ˣ) : openOver W ⟶ scheme k M :=
  (charactersEquiv M _).symm ((Units.map W.topIso.inv.hom.toMonoidHom).comp
    ((zpowersHom _ a).comp l.toMultiplicative))

/-- The functions of the point of a unit. -/
theorem charFun_powerPoint (l : M →+ ℤ) {W : Y.left.Opens} (a : Γ(Y.left, W)ˣ) (χ : M) :
    charFun W (powerPoint l a) (Multiplicative.ofAdd χ) = ((a ^ l χ : Γ(Y.left, W)ˣ) : Γ(Y.left, W)) := by
  change W.topIso.hom (charactersEquiv M _ (powerPoint l a) (Multiplicative.ofAdd χ) :
    Γ((openOver W).left, ⊤)) = _
  rw [powerPoint, MulEquiv.apply_symm_apply]
  exact Iso.inv_hom_id_apply W.topIso _

/-- A point of the torus over an open is determined by its functions. -/
theorem charFun_injective (W : Y.left.Opens) :
    Function.Injective (charFun (M := M) W) := fun _ _ h ↦
  (charactersEquiv M _).injective <| MonoidHom.ext fun m ↦ Units.ext <|
    (ConcreteCategory.bijective_of_isIso W.topIso.hom).1 (DFunLike.congr_fun h m)

end AlgebraicGeometry.SplitTorus

namespace AlgebraicGeometry.SplitTorus

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
  {Y : Over (Spec (CommRingCat.of k))}

/-- The frames of the line of a character given by two sections change by the character of
their difference. -/
theorem res_frame_transition (F : SchemeTorsor (scheme k M) Y) {U₀ U₁ : Y.left.Opens}
    {σ₀ : openOver U₀ ⟶ F.tot} {σ₁ : openOver U₁ ⟶ F.tot} (hσ₀ : σ₀ ≫ F.proj = openι U₀)
    (hσ₁ : σ₁ ≫ F.proj = openι U₁)
    {g₀ : openOver (W := F.tot) (F.proj.left ⁻¹ᵁ U₀) ⟶ scheme k M}
    {g₁ : openOver (W := F.tot) (F.proj.left ⁻¹ᵁ U₁) ⟶ scheme k M}
    (hg₀ : lift (openRestrict F.proj le_rfl ≫ σ₀) g₀ ≫ F.act = openι (F.proj.left ⁻¹ᵁ U₀))
    (hg₁ : lift (openRestrict F.proj le_rfl ≫ σ₁) g₁ ≫ F.act = openι (F.proj.left ⁻¹ᵁ U₁))
    {τ : openOver (U₀ ⊓ U₁) ⟶ scheme k M}
    (hτ : openRes (inf_le_right : U₀ ⊓ U₁ ≤ U₁) ≫ σ₁ =
      lift (openRes (inf_le_left : U₀ ⊓ U₁ ≤ U₀) ≫ σ₀) τ ≫ F.act) (χ : M) :
    let L := F.associatedBundle (FDComod.character k χ)
    sectionRes L inf_le_right (show Γ(L, U₁) from ⟨_, frameFun_tmul_mem F hσ₁ hg₁ χ⟩) =
      charFun _ τ (Multiplicative.ofAdd χ) •
        sectionRes L inf_le_left (show Γ(L, U₀) from ⟨_, frameFun_tmul_mem F hσ₀ hg₀ χ⟩) := by
  refine Subtype.ext ?_
  change totalRes Y.hom F.proj.left inf_le_right (frameFun F g₁ (-χ)) ⊗ₜ[k]
      lineVector (k := k) χ =
    (SquareRoot.toTotal Y.hom F.proj.left (U₀ ⊓ U₁) (charFun _ τ (Multiplicative.ofAdd χ)) *
      totalRes Y.hom F.proj.left inf_le_left (frameFun F g₀ (-χ))) ⊗ₜ[k] lineVector (k := k) χ
  congr 1
  rw [frameFun_transition F hσ₀ hg₀ hg₁ τ hτ (-χ), ← mul_assoc]
  refine (one_mul _).symm.trans (congrArg (· * _) ?_)
  refine Eq.symm ((map_mul _ _ _).symm.trans ((congrArg _ (charFun_mul_neg τ χ)).trans ?_))
  exact map_one _

variable [Module.Finite ℤ M]

/-- **The torsor of a line and a cocharacter**: its line of a character is a power of the
line. -/
theorem exists_pushoutTorsor (l : M →+ ℤ) {θ : Y.left.Modules}
    (hθ : θ.IsLocallyFreeOfRank 1) :
    ∃ F : SchemeTorsor (scheme k M) Y, ∀ χ : M,
      Nonempty (F.associatedBundle (FDComod.character k χ) ≅ integralPower θ (l χ)) := by
  classical
  let S : Y.left.Opens → Prop := fun V ↦ ∃ e : Γ(θ, V), θ.IsTrivializingSection e
  have hS : ∀ V' V, V' ≤ V → S V → S V' := fun V' V h ⟨e, he⟩ ↦
    ⟨_, isTrivializingSection_restrict he h⟩
  have hcov : ∀ x : Y.left, ∃ V, x ∈ V ∧ S V := fun x ↦ by
    obtain ⟨V, hx, e, he⟩ := CurveBridge.exists_frame_fin hθ x
    refine ⟨V, hx, e 0, CurveBridge.IsFrame.isTrivializingSection_single ?_⟩
    convert! he using 2 with i
    rw [Fin.fin_one_eq_zero i]
  let e : ∀ {V}, S V → Γ(θ, V) := fun hV ↦ hV.choose
  have he : ∀ {V} (hV : S V), θ.IsTrivializingSection (e hV) := fun hV ↦ hV.choose_spec
  have exU : ∀ {V' V : Y.left.Opens} (h : V' ≤ V) (hV : S V),
      ∃ a : Γ(Y.left, V')ˣ, e (hS _ _ h hV) = (a : Γ(Y.left, V')) • sectionRes θ h (e hV) := by
    intro V' V h hV
    obtain ⟨a, ha⟩ := (he hV V' h).2 (e (hS _ _ h hV))
    obtain ⟨b, hb⟩ := (he (hS _ _ h hV) V' le_rfl).2 (sectionRes θ h (e hV))
    have hrefl : sectionRes θ (le_refl V') (e (hS _ _ h hV)) = e (hS _ _ h hV) :=
      ConcreteCategory.congr_hom (θ.presheaf.map_id _) _
    change b • sectionRes θ (le_refl V') _ = _ at hb
    rw [hrefl, ← ha, ← mul_smul] at hb
    exact ⟨Units.mkOfMulEqOne a b ((mul_comm a b).trans
      ((he hV V' h).1 (hb.trans (one_smul _ _).symm))), ha.symm⟩
  let A : ∀ {V' V : Y.left.Opens}, V' ≤ V → S V → Γ(Y.left, V')ˣ :=
    fun h hV ↦ (exU h hV).choose
  have hA : ∀ {V' V : Y.left.Opens} (h : V' ≤ V) (hV : S V),
      e (hS _ _ h hV) = (A h hV : Γ(Y.left, V')) • sectionRes θ h (e hV) :=
    fun h hV ↦ (exU h hV).choose_spec
  let c : ∀ {V' V : Y.left.Opens}, V' ≤ V → S V → (openOver V' ⟶ scheme k M) :=
    fun h hV ↦ powerPoint l (A h hV)
  have hincl : ∀ {V' V : Y.left.Opens} (h : V' ≤ V), openIncl h = openRes h :=
    fun h ↦ openι_cancel (by rw [openIncl_ι, openRes_openι])
  have hA₂ : ∀ {V'' V' V : Y.left.Opens} (h' : V'' ≤ V') (h : V' ≤ V) (hV : S V),
      A (h'.trans h) hV = Units.map (resRing h' : Γ(Y.left, V') →* Γ(Y.left, V'')) (A h hV) *
        A h' (hS _ _ h hV) := by
    intro V'' V' V h' h hV
    refine Units.ext ((he hV V'' (h'.trans h)).1 ?_)
    change (A (h'.trans h) hV : Γ(Y.left, V'')) • sectionRes θ _ _ =
      (resRing h' (A h hV : Γ(Y.left, V')) * (A h' (hS _ _ h hV) : Γ(Y.left, V''))) •
        sectionRes θ _ _
    rw [← hA (h'.trans h) hV]
    refine (hA h' (hS _ _ h hV)).trans ?_
    rw [hA h hV, sectionRes_smul, sectionRes_sectionRes, ← mul_smul, mul_comm]
  have hc : ∀ {V'' V' V : Y.left.Opens} (h' : V'' ≤ V') (h : V' ≤ V) (hV : S V),
      c (h'.trans h) hV = (openIncl h' ≫ c h hV) * c h' (hS _ _ h hV) := by
    intro V'' V' V h' h hV
    refine charFun_injective V'' (MonoidHom.ext fun m ↦ ?_)
    induction m using Multiplicative.rec with | _ χ => ?_
    rw [map_mul, MonoidHom.mul_apply, hincl, charFun_openRes]
    simp only [c, charFun_powerPoint, hA₂ h' h hV, mul_zpow, Units.val_mul, ← map_zpow,
      Units.coe_map]
    rfl
  obtain ⟨P, π, inst, hP, hflat, hsurj, hlfp, σ, hσ, hσc⟩ := exists_torsor_of_cocycle S hS hcov c hc
  let F : SchemeTorsor (scheme k M) Y :=
    { tot := P
      proj := π
      action := GrpObj.RightAction.ofPoints RightActObj.act RightActObj.act_one RightActObj.act_mul
      act_proj := hP.w
      isPullback := hP
      flat := hflat
      surjective := hsurj
      locallyOfFinitePresentation := hlfp }
  refine ⟨F, fun χ ↦ ?_⟩
  let U : {V : Y.left.Opens // S V} → Y.left.Opens := fun i ↦ i.1
  choose g hg _ using fun i : {V : Y.left.Opens // S V} ↦
    existsUnique_translation_section F (σ i.2) (hσ i.2)
  let u : ∀ i j : {V : Y.left.Opens // S V}, Γ(Y.left, U i ⊓ U j)ˣ := fun i j ↦
    A (inf_le_left : U i ⊓ U j ≤ U i) i.2 * (A (inf_le_right : U i ⊓ U j ≤ U j) j.2)⁻¹
  have hu : ∀ i j, sectionRes θ inf_le_right (e j.2) =
      (u i j : Γ(Y.left, U i ⊓ U j)) • sectionRes θ inf_le_left (e i.2) := fun i j ↦ by
    have h₁ := hA (inf_le_left : U i ⊓ U j ≤ U i) i.2
    have h₂ := hA (inf_le_right : U i ⊓ U j ≤ U j) j.2
    rw [Units.val_mul, mul_comm, mul_smul, ← h₁]
    exact (eq_inv_smul_iff (g := A (inf_le_right : U i ⊓ U j ≤ U j) j.2)).2 h₂.symm
  obtain ⟨f, hf, hfu⟩ := exists_integralPower_frames (U := U) (fun i ↦ he i.2) hu (l χ)
  let L := F.associatedBundle (FDComod.character k χ)
  let ε : ∀ i, Γ(L, U i) := fun i ↦
    ⟨_, frameFun_tmul_mem F (hσ i.2) (hg i) χ⟩
  obtain ⟨φ, -⟩ := exists_iso_of_trivializingSections (U := U) (e := ε) (f := f)
    (fun x ↦ ⟨⟨_, (hcov x).choose_spec.2⟩, (hcov x).choose_spec.1⟩)
    (fun i ↦ isTrivializingSection_frame F (hσ i.2) (hg i) χ) hf fun i j ↦ by
      refine ⟨_, ?_, hfu i j⟩
      let τ : openOver (U i ⊓ U j) ⟶ scheme k M := powerPoint l (u i j)
      have hτu : τ = c inf_le_left i.2 * (c inf_le_right j.2)⁻¹ := by
        refine charFun_injective _ (MonoidHom.ext fun m ↦ ?_)
        induction m using Multiplicative.rec with | _ ξ => ?_
        rw [map_mul, MonoidHom.mul_apply]
        refine IsUnit.mul_right_cancel
          (b := charFun _ (c inf_le_right j.2) (Multiplicative.ofAdd ξ)) ?_ ?_
        · simp only [c, charFun_powerPoint]
          exact Units.isUnit _
        have hinv : charFun _ (c (inf_le_right : U i ⊓ U j ≤ U j) j.2)⁻¹ (Multiplicative.ofAdd ξ) *
            charFun _ (c (inf_le_right : U i ⊓ U j ≤ U j) j.2) (Multiplicative.ofAdd ξ) = 1 := by
          rw [← MonoidHom.mul_apply, ← map_mul, inv_mul_cancel, map_one, MonoidHom.one_apply]
        rw [mul_assoc, hinv, mul_one]
        simp only [τ, c, charFun_powerPoint, u, mul_zpow, inv_zpow, Units.val_mul, mul_assoc]
        rw [Units.inv_mul, mul_one]
      have hτ : openRes (inf_le_right : U i ⊓ U j ≤ U j) ≫ σ j.2 =
          lift (openRes (inf_le_left : U i ⊓ U j ≤ U i) ≫ σ i.2) τ ≫ F.act := by
        have h₁ := hσc (inf_le_left : U i ⊓ U j ≤ U i) i.2
        have h₂ := hσc (inf_le_right : U i ⊓ U j ≤ U j) j.2
        rw [hincl] at h₁ h₂
        rw [hτu]
        refine Eq.trans ?_ (F.action.act_mul _ _ _).symm
        rw [show lift (openRes (inf_le_left : U i ⊓ U j ≤ U i) ≫ σ i.2) (c inf_le_left i.2) ≫
          F.action.act = σ (hS _ _ inf_le_left i.2) from h₁]
        rw [show σ (hS _ _ inf_le_left i.2) =
          lift (openRes (inf_le_right : U i ⊓ U j ≤ U j) ≫ σ j.2) (c inf_le_right j.2) ≫
            F.action.act from h₂.symm]
        rw [← F.action.act_mul, mul_inv_cancel, GrpObj.RightAction.act_one_point]
      rw [← charFun_powerPoint]
      exact res_frame_transition F (hσ i.2) (hσ j.2) (hg i) (hg j) hτ χ
  exact ⟨φ⟩

end AlgebraicGeometry.SplitTorus

namespace LanglandsStatement

open HopfAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (P : BorelTorus k H X)

/-- An affine algebraic group has finitely many positive coroots. -/
theorem finite_positiveCoroots : P.positiveCoroots.Finite := by
  refine (P.finite_positiveRoots.biUnion fun α _ ↦ Set.Subsingleton.finite
    (s := {l | P.IsCoroot α l}) fun l hl l' hl' ↦ BorelTorus.IsCoroot.unique P hl hl').subset ?_
  rintro l ⟨α, hα, hl⟩
  exact Set.mem_biUnion hα hl

/-- The push-out of a line along the sum of the positive coroots exists. -/
theorem exists_isRhoTorsor {C : Over (Spec (CommRingCat.of k))} {θ : C.left.Modules}
    (hθ : θ.IsLocallyFreeOfRank 1) : ∃ F : SchemeTorsor P.torusGroup C, IsRhoTorsor P θ F := by
  obtain ⟨F, hF⟩ := SplitTorus.exists_pushoutTorsor (∑ᶠ l ∈ P.positiveCoroots, l) hθ
  refine ⟨F, fun χ ↦ ?_⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ (finite_positiveCoroots P)]
  have h := hF χ
  rwa [finsum_mem_eq_finite_toFinset_sum _ (finite_positiveCoroots P), AddMonoidHom.finsetSum_apply]
    at h

end LanglandsStatement
