import Canon.ClassicalLanglands.AffineGrassmannian
import Canon.Lemmas.AffineGroup.Torsor.EtaleSection
import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.Lift
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Algebra

/-!
# Every point of the affine Grassmannian comes étale locally from a loop

A torsor under a smooth affine group on the disc `Spec R⟦t⟧` has a section over `Spec R'⟦t⟧` for
some étale covering `R'` of `R`: there is a point over `t = 0`, and it lifts to power series. So the
map from loops to the affine Grassmannian is surjective étale locally. In the same way it is
formally smooth.

See more: X. Zhu, *An introduction to affine Grassmannians*, Lemma 1.3.7.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
open scoped PowerSeries MonObj

noncomputable section

namespace FurtherNotions.LoopTests

section Section

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
  {U Y U' Y' : Over B} {j : U ⟶ Y} {j' : U' ⟶ Y'}

/-- The inverse image of a trivialised torsor along `f` is the trivial torsor with the section `γ`
exactly when some lift `σ` of `f` to the torsor is carried by `γ` to the trivialisation. -/
theorem pullback_eq_ofSection_iff (a : TrivialisedTorsor G j) (f : Y' ⟶ Y) (g : U' ⟶ U)
    (w : g ≫ j = j' ≫ f) (γ : U' ⟶ G) :
    a.toClass.pullback f g w = (TrivialisedTorsor.ofSection j' γ).toClass ↔
      ∃ σ : Y' ⟶ a.torsor.tot, σ ≫ a.torsor.proj = f ∧
        lift (j' ≫ σ) γ ≫ a.torsor.act = g ≫ a.triv := by
  let P := a.torsor
  refine ⟨fun h => ?_, fun ⟨σ, hσ, h⟩ => ?_⟩
  · obtain ⟨e, he⟩ := TrivialisedTorsor.toClass_eq_iff.1 h.symm
    let e' : Y' ⊗ G ⟶ (P.pullback f).tot := e.hom.hom
    have he₁ : e' ≫ (P.pullback f).proj = fst Y' G := e.hom.hom_proj
    have he₂ : lift (fst (Y' ⊗ G) G ≫ fst Y' G) ((fst (Y' ⊗ G) G ≫ snd Y' G) * snd (Y' ⊗ G) G) ≫
        e' = lift (fst (Y' ⊗ G) G ≫ e') (snd (Y' ⊗ G) G) ≫ (P.pullback f).act := e.hom.act_hom
    have he₃ : lift j' γ ≫ e' ≫ P.pullbackFst f = g ≫ a.triv := by
      rw [← TrivialisedTorsor.pullback_triv_fst a f g w, ← he, Category.assoc]
      rfl
    refine ⟨lift (𝟙 Y') (1 : Y' ⟶ G) ≫ e' ≫ P.pullbackFst f, ?_, ?_⟩
    · rw [Category.assoc, Category.assoc, P.pullbackFst_proj, reassoc_of% he₁, lift_fst_assoc,
        Category.id_comp]
    · have h₁ := congrArg (fun m => lift (lift j' (1 : U' ⟶ G)) γ ≫ m ≫ P.pullbackFst f) he₂
      rw [Category.assoc, comp_lift_assoc, Category.assoc, P.act_pullbackFst, comp_lift_assoc,
        comp_lift_assoc] at h₁
      simp only [MonObj.comp_mul, lift_fst_assoc, lift_fst, lift_snd, one_mul,
        Category.assoc] at h₁
      rw [← he₃, h₁, ← Category.assoc j', comp_lift, Category.comp_id, MonObj.comp_one]
  · refine (TrivialisedTorsor.toClass_eq_pullback (a := a)
      (b := TrivialisedTorsor.ofSection j' γ) w (lift (fst Y' G ≫ σ) (snd Y' G) ≫ P.act)
      ?_ ?_ ?_).symm
    · have := (isPullback_map_fst σ G).paste_horiz P.isPullback
      rwa [hσ] at this
    · show lift (fst (Y' ⊗ G) G ≫ fst Y' G) ((fst (Y' ⊗ G) G ≫ snd Y' G) * snd (Y' ⊗ G) G) ≫
          lift (fst Y' G ≫ σ) (snd Y' G) ≫ P.act =
        lift (fst (Y' ⊗ G) G ≫ lift (fst Y' G ≫ σ) (snd Y' G) ≫ P.act) (snd (Y' ⊗ G) G) ≫ P.act
      rw [comp_lift_assoc, lift_fst_assoc, lift_snd, P.action.act_mul, Category.assoc,
        comp_lift_assoc]
    · show lift j' γ ≫ lift (fst Y' G ≫ σ) (snd Y' G) ≫ P.act = g ≫ a.triv
      rw [comp_lift_assoc, lift_fst_assoc, lift_snd, h]

omit [Flat G.hom] [LocallyOfFinitePresentation G.hom] in
/-- Two points of a torsor over one point of the base differ by a unique point of the group. -/
theorem existsUnique_act (P : SchemeTorsor G Y) (σ τ : U ⟶ P.tot)
    (h : σ ≫ P.proj = τ ≫ P.proj) : ∃! γ : U ⟶ G, lift σ γ ≫ P.act = τ := by
  let z := P.isPullback.lift τ σ h.symm
  have hz : lift σ (z ≫ snd _ _) = z := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst]
      exact (P.isPullback.lift_snd _ _ _).symm
    · rw [lift_snd]
  refine ⟨z ≫ snd _ _, ?_, fun γ hγ => ?_⟩
  · show lift σ (z ≫ snd _ _) ≫ P.act = τ
    rw [hz]
    exact P.isPullback.lift_fst _ _ _
  · have : lift σ γ = z := P.isPullback.hom_ext
      (hγ.trans (P.isPullback.lift_fst _ _ _).symm)
      ((lift_fst _ _).trans (P.isPullback.lift_snd _ _ _).symm)
    rw [← this, lift_snd]

end Section

/-- The map of power series given by a map with nilpotent kernel has nilpotent kernel. -/
theorem isNilpotent_ker_map {R S : Type*} [CommRing R] [CommRing S] {φ : R →+* S}
    (h : IsNilpotent (RingHom.ker φ)) : IsNilpotent (RingHom.ker (PowerSeries.map φ)) := by
  obtain ⟨n, hn⟩ := h
  have key : ∀ m, ∀ f ∈ RingHom.ker (PowerSeries.map φ) ^ m, ∀ i,
      PowerSeries.coeff i f ∈ RingHom.ker φ ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      intro f hf
      rw [pow_succ] at hf ⊢
      refine Submodule.mul_induction_on hf (fun a ha b hb i => ?_) fun a b ha hb i => ?_
      · rw [PowerSeries.coeff_mul]
        refine sum_mem fun p _ => Ideal.mul_mem_mul (ih a ha _) ?_
        rw [RingHom.mem_ker, ← PowerSeries.coeff_map, RingHom.mem_ker.1 hb, map_zero]
      · rw [map_add]
        exact add_mem (ha i) (hb i)
  exact ⟨n, eq_bot_iff.2 fun f hf => PowerSeries.ext fun i => by simpa [hn] using key n f hf i⟩

section Loops

variable {k H : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]

/-- A section of a torsor on the disc over a nilpotent thickening of the parameters extends. -/
theorem exists_section_of_isNilpotent {R R₀ : CommAlgCat.{u} k} (φ : R ⟶ R₀)
    (hφ : Function.Surjective φ.hom) (hn : IsNilpotent (RingHom.ker φ.hom.toRingHom))
    (P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (discOver k R))
    (σ₀ : discOver k R₀ ⟶ P.tot) (hσ₀ : σ₀ ≫ P.proj = discOverMap φ) :
    ∃ σ : discOver k R ⟶ P.tot, σ ≫ P.proj = 𝟙 _ ∧ discOverMap φ ≫ σ = σ₀ := by
  obtain ⟨A, _, _, _, _, ρ, hρ, e, h⟩ := SchemeTorsor.exists_isModel (S := (R : Type u)⟦X⟧) P
  have := h.isTorsor.smooth
  let m := PowerSeries.mapAlgHom (R := k) φ.hom
  let _ : Algebra (R : Type u)⟦X⟧ (R₀ : Type u)⟦X⟧ := m.toRingHom.toAlgebra
  obtain ⟨q₀, hq₀⟩ : ∃ q₀ : A →ₐ[k] (R₀ : Type u)⟦X⟧, algHomEquivSpec q₀ = σ₀ ≫ e.hom :=
    ⟨algHomEquivSpec.symm (σ₀ ≫ e.hom), algHomEquivSpec.apply_symm_apply _⟩
  have hm : q₀.comp (IsScalarTower.toAlgHom k (R : Type u)⟦X⟧ A) = m := by
    refine algHomEquivSpec.injective ((algHomEquivSpec_comp _ _).trans ?_)
    rw [hq₀, ← h.inv_proj]
    refine Eq.trans ?_ hσ₀
    exact (Category.assoc _ _ _).trans (congrArg (σ₀ ≫ ·) (e.hom_inv_id_assoc _))
  let f : A →ₐ[(R : Type u)⟦X⟧] (R₀ : Type u)⟦X⟧ :=
    { q₀ with commutes' := fun s => DFunLike.congr_fun hm s }
  let g : (R : Type u)⟦X⟧ →ₐ[(R : Type u)⟦X⟧] (R₀ : Type u)⟦X⟧ := Algebra.ofId _ _
  let q := Algebra.FormallySmooth.liftOfSurjective f g (PowerSeries.map_surjective _ hφ)
    (isNilpotent_ker_map hn)
  have hq : m.comp (q.restrictScalars k) = q₀ :=
    AlgHom.ext fun a => Algebra.FormallySmooth.liftOfSurjective_apply f g _ _ a
  refine ⟨algHomEquivSpec (q.restrictScalars k) ≫ e.inv, ?_, ?_⟩
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h.inv_proj).trans ?_)
    refine (algHomEquivSpec_comp _ _).symm.trans (Eq.trans ?_ algHomEquivSpec_id)
    exact congrArg algHomEquivSpec (AlgHom.ext fun s => q.commutes s)
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.inv)
      ((algHomEquivSpec_comp m (q.restrictScalars k)).symm.trans
        ((congrArg algHomEquivSpec hq).trans hq₀))).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (σ₀ ≫ ·) e.hom_inv_id).trans (Category.comp_id _))

variable
  [Flat ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]

/-- **The map from loops to the affine Grassmannian is formally smooth.** -/
theorem exists_loop_of_isNilpotent {R R₀ : CommAlgCat.{u} k} (φ : R ⟶ R₀)
    (hφ : Function.Surjective φ.hom) (hn : IsNilpotent (RingHom.ker φ.hom.toRingHom))
    (c : (torsorGrassmannian ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))).obj R)
    (g₀ : LoopGroup k H R₀) (h : (torsorGrassmannian _).map φ c = loopTorsorClass k H R₀ g₀) :
    ∃ g : LoopGroup k H R, (loopGroupPresheaf k H).map φ g = g₀ ∧ c = loopTorsorClass k H R g := by
  obtain ⟨a, rfl⟩ := TrivialisedTorsor.exists_toClass_eq c
  obtain ⟨σ₀, hσ₀, h₀⟩ := (pullback_eq_ofSection_iff a (discOverMap φ) (puncturedDiscOverMap φ)
    (puncturedDiscOverMap_comp φ) _).1 h
  obtain ⟨σ, hσ, rfl⟩ := exists_section_of_isNilpotent φ hφ hn a.torsor σ₀ hσ₀
  obtain ⟨γ, hγ, -⟩ := existsUnique_act a.torsor (puncturedDiscInclusion k R ≫ σ) a.triv (by
    rw [Category.assoc, hσ, Category.comp_id, a.triv_proj])
  obtain ⟨g, rfl⟩ : ∃ g : LoopGroup k H R, loopSection k H R g = γ :=
    ⟨Points.ofAlgHom k H (algHomEquivSpec.symm γ), algHomEquivSpec.apply_symm_apply γ⟩
  have hg : loopSection k H R₀ ((loopGroupPresheaf k H).map φ g) = loopSection k H R₀ g₀⁻¹ := by
    refine (existsUnique_act a.torsor (puncturedDiscInclusion k R₀ ≫ discOverMap φ ≫ σ)
      (puncturedDiscOverMap φ ≫ a.triv) ?_).unique ?_ h₀
    · rw [Category.assoc, Category.assoc, hσ, Category.comp_id, Category.assoc, a.triv_proj,
        puncturedDiscOverMap_comp]
    · rw [← puncturedDiscOverMap_loopSection, ← hγ, comp_lift_assoc, ← Category.assoc,
        ← Category.assoc, puncturedDiscOverMap_comp]
  refine ⟨g⁻¹, ?_, ?_⟩
  · have hg' : (loopGroupPresheaf k H).map φ g = g₀⁻¹ :=
      Units.ext (WithConv.ofConv_injective (algHomEquivSpec.injective hg))
    refine (map_inv ((loopGroupPresheaf k H).map φ).hom g).trans ?_
    exact inv_eq_iff_eq_inv.2 hg'
  · rw [loopTorsorClass, inv_inv, ← TrivialisedTorsor.Class.pullback_id a.toClass (by simp)]
    exact (pullback_eq_ofSection_iff a _ _ _ _).2 ⟨σ, hσ, hγ.trans (Category.id_comp _).symm⟩

end Loops

section Etale

variable {k H : Type u} [Field k] [Infinite k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  [Flat ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]

/-- **Every point of the affine Grassmannian comes from a loop after an étale covering.** -/
theorem exists_etale_map_eq_coset (R : CommAlgCat.{u} k)
    (c : (torsorGrassmannian ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))).obj R) :
    ∃ (R' : CommAlgCat.{u} k) (φ : R ⟶ R') (g : LoopGroup k H R'),
      φ.hom.toRingHom.Etale ∧ φ.hom.toRingHom.FaithfullyFlat ∧
        (torsorGrassmannian _).map φ c = loopTorsorClass k H R' g := by
  obtain ⟨a, rfl⟩ := TrivialisedTorsor.exists_toClass_eq c
  let P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    ((Spec (.of (R : Type u)⟦X⟧)).asOver (Spec (.of k))) := a.torsor
  obtain ⟨A, _, _, _, _, ρ, hρ, e, h⟩ := P.exists_isModel
  have := h.isTorsor.smooth
  let ε : (R : Type u)⟦X⟧ →ₐ[k] R :=
    { PowerSeries.constantCoeff with
      commutes' := fun c => PowerSeries.constantCoeff_C _ }
  obtain ⟨R', φ, x, hφ, hφ', hx⟩ := h.isTorsor.exists_etale_point ε
  let _ : Algebra R R' := φ.hom.toRingHom.toAlgebra
  obtain ⟨q, hq⟩ := PowerSeries.exists_map_comp (R := R) (R' := R') x.toRingHom hx
  let q' : A →ₐ[k] (R' : Type u)⟦X⟧ :=
    { q with
      commutes' := fun c => by
        refine (congrArg q (IsScalarTower.algebraMap_apply k (R : Type u)⟦X⟧ A c)).trans
          ((hq _).trans ?_)
        rw [PowerSeries.algebraMap_apply, PowerSeries.map_C, PowerSeries.algebraMap_apply]
        exact congrArg PowerSeries.C (φ.hom.commutes c) }
  obtain ⟨σ, hσ⟩ : ∃ σ : discOver k R' ⟶ a.torsor.tot, σ ≫ a.torsor.proj = discOverMap φ := by
    refine ⟨algHomEquivSpec q' ≫ e.inv, (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) h.inv_proj).trans ?_)⟩
    exact (algHomEquivSpec_comp _ _).symm.trans (congrArg algHomEquivSpec (AlgHom.ext hq))
  obtain ⟨γ, hγ, -⟩ := existsUnique_act a.torsor (puncturedDiscInclusion k R' ≫ σ)
    (puncturedDiscOverMap φ ≫ a.triv) (by
      rw [Category.assoc, hσ, Category.assoc, a.triv_proj, puncturedDiscOverMap_comp])
  refine ⟨R', φ, (Points.ofAlgHom k H (algHomEquivSpec.symm γ))⁻¹, hφ, hφ',
    ((pullback_eq_ofSection_iff a (discOverMap φ) (puncturedDiscOverMap φ)
      (puncturedDiscOverMap_comp φ) γ).2 ⟨_, hσ, hγ⟩).trans ?_⟩
  rw [loopTorsorClass, inv_inv]
  exact congrArg (fun γ => (TrivialisedTorsor.ofSection _ γ).toClass)
    (algHomEquivSpec.apply_symm_apply γ).symm

end Etale

end FurtherNotions.LoopTests

end
