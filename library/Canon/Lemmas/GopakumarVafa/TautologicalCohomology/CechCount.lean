import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.ZeroCycles
import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.CohomologyFinite
import Canon.Lemmas.GopakumarVafa.TautologicalCohomology.LinearCount

/-!
# The first cohomology of a modification at one member of a cover

A map of quasi-coherent modules bijective away from one member of an affine cover, with a
quotient of dimension `d` on that member, changes the first cohomology by `d - 1` when the
source has no sections and the target a line of them.

## Main results

* `AlgebraicGeometry.Scheme.Modules.finrank_cohomology_one_add_one`.
-/

universe w w' u

noncomputable section

open CategoryTheory TopologicalSpace Opposite Limits

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) {ι : Type}
  [LinearOrder ι] [Fintype ι] (U : ι → X.Opens)

/-- The component over one open of a cochain of degree zero. -/
def zeroCoord (M : X.Modules) (b : ι) :
    ↑(FinsetComplex.obj (cechModuleSystem f U M) 0) →+ Γ(M, U b) :=
  (cechCoord f U M b).comp ((FinsetComplex.complex (cechModuleSystem f U M)).extendXIso
    ComplexShape.embeddingUpNat (i := 0) (i' := 0) rfl).inv.hom.toAddMonoidHom

theorem zeroCoord_eq (M : X.Modules) (b : ι)
    (x : ↑(FinsetComplex.obj (cechModuleSystem f U M) 0)) :
    zeroCoord f U M b x = M.res (le_of_eq (by simp) : U b ≤ ({b} : Finset ι).inf U)
      (cechComponent f U M x ⟨{b}, rfl⟩) := by
  let K := FinsetComplex.complex (cechModuleSystem f U M)
  let e := K.extendXIso ComplexShape.embeddingUpNat (i := 0) (i' := 0) rfl
  change M.res _ (cechTermEquiv f U M {b} (FinsetComplex.proj (cechModuleSystem f U M) 0 {b}
    (e.hom (e.inv x)))) = _
  rw [Iso.inv_hom_id_apply, FinsetComplex.proj, dif_pos (Finset.card_singleton b)]

/-- A cochain of degree zero is determined by its components. -/
theorem zeroCoord_ext {M : X.Modules} {x y : ↑(FinsetComplex.obj (cechModuleSystem f U M) 0)}
    (h : ∀ b, zeroCoord f U M b x = zeroCoord f U M b y) : x = y := by
  refine cechObj_ext f U fun s => ?_
  obtain ⟨b, hb⟩ := Finset.card_eq_one.1 (show s.1.card = 1 from s.2)
  obtain rfl : s = ⟨{b}, rfl⟩ := Subtype.ext hb
  have h' := h b
  rw [zeroCoord_eq, zeroCoord_eq] at h'
  have := congrArg (M.res (le_of_eq (by simp) : ({b} : Finset ι).inf U ≤ U b)) h'
  rwa [res_res, res_res, res_self, res_self] at this

theorem zeroCoord_mapObj {M N : X.Modules} (ψ : M ⟶ N) (b : ι)
    (x : ↑(FinsetComplex.obj (cechModuleSystem f U M) 0)) :
    zeroCoord f U N b (FinsetComplex.mapObj (cechModuleSystemMap f U ψ) 0 x) =
      ψ.app (U b) (zeroCoord f U M b x) := by
  rw [zeroCoord_eq, zeroCoord_eq, cechComponent_mapObj, res_app]

/-- Cochains of degree zero with given components exist. -/
theorem exists_zeroCoord_eq (M : X.Modules) (y : ∀ b, Γ(M, U b)) :
    ∃ x, ∀ b, zeroCoord f U M b x = y b := by
  obtain ⟨x, hx⟩ := exists_cechCoord_eq f U M y
  let e := (FinsetComplex.complex (cechModuleSystem f U M)).extendXIso
    ComplexShape.embeddingUpNat (i := 0) (i' := 0) rfl
  refine ⟨e.hom x, fun b => ?_⟩
  show cechCoord f U M b (e.inv (e.hom x)) = y b
  rw [Iso.hom_inv_id_apply, hx]

theorem zeroCoord_smul (M : X.Modules) (b : ι) (c : k)
    (x : ↑(FinsetComplex.obj (cechModuleSystem f U M) 0)) :
    zeroCoord f U M b (c • x) = baseToSections f (U b) c • zeroCoord f U M b x := by
  let e := (FinsetComplex.complex (cechModuleSystem f U M)).extendXIso
    ComplexShape.embeddingUpNat (i := 0) (i' := 0) rfl
  show cechCoord f U M b (e.inv (c • x)) = _ • cechCoord f U M b (e.inv x)
  rw [LinearMap.map_smul e.inv.hom c x, cechCoord_smul]

/-- A cycle of degree zero comes from a global section. -/
theorem exists_section_of_zeroCoord (M : X.Modules) (hU : ⨆ b, U b = ⊤)
    (x : ↑(FinsetComplex.obj (cechModuleSystem f U M) 0))
    (hx : FinsetComplex.d (cechModuleSystem f U M) 0 x = 0) :
    ∃ z : Γ(M, ⊤), ∀ b, M.res le_top z = zeroCoord f U M b x := by
  let K := FinsetComplex.complex (cechModuleSystem f U M)
  refine exists_section_of_cycle f U M hU ((K.extendXIso ComplexShape.embeddingUpNat (i := 0)
    (i' := 0) rfl).inv x) ?_
  change ((K.extendXIso ComplexShape.embeddingUpNat (i := 0) (i' := 0) rfl).inv ≫
    (K.extend ComplexShape.embeddingUpNat).d 0 1) x = 0
  rw [K.extend_d_eq ComplexShape.embeddingUpNat (i' := 0) (j' := 1) (i := 0) (j := 1) rfl rfl,
    Iso.inv_hom_id_assoc, FinsetComplex.complex_d]
  show (K.extendXIso ComplexShape.embeddingUpNat (i := 1) (i' := 1) rfl).inv
    (FinsetComplex.d (cechModuleSystem f U M) 0 x) = 0
  rw [hx, map_zero]

/-- A global section gives a cycle of degree zero. -/
theorem exists_zeroCoord_of_section (M : X.Modules) (z : Γ(M, ⊤)) :
    ∃ x, FinsetComplex.d (cechModuleSystem f U M) 0 x = 0 ∧
      ∀ b, zeroCoord f U M b x = M.res le_top z := by
  obtain ⟨x, hx, hc⟩ := exists_cycle_of_section f U M z
  let K := FinsetComplex.complex (cechModuleSystem f U M)
  let e := K.extendXIso ComplexShape.embeddingUpNat (i := 0) (i' := 0) rfl
  refine ⟨e.hom x, ?_, fun b => ?_⟩
  · have hd : (cechModuleComplex f U M).d 0 1 = e.hom ≫ FinsetComplex.d _ 0 ≫
        (K.extendXIso ComplexShape.embeddingUpNat (i := 1) (i' := 1) rfl).inv := by
      change (K.extend ComplexShape.embeddingUpNat).d 0 1 = _
      rw [K.extend_d_eq ComplexShape.embeddingUpNat (i' := 0) (j' := 1) (i := 0) (j := 1) rfl rfl,
        FinsetComplex.complex_d]
    rw [hd] at hx
    apply (ConcreteCategory.bijective_of_isIso
      (K.extendXIso ComplexShape.embeddingUpNat (i := 1) (i' := 1) rfl).inv).1
    exact hx.trans (map_zero _).symm
  · show cechCoord f U M b (e.inv (e.hom x)) = _
    rw [Iso.hom_inv_id_apply, hc]

variable [HasDerivedCategory.{w} X.Modules]
  [HasDerivedCategory.{w'} (ModuleCat.{u} (CommRingCat.of k))] [X.IsSeparated]

/-- The first cohomology through the Čech complex. -/
def cohomologyOneIsoCech (hU : ⨆ b, U b = ⊤) (haff : ∀ b, IsAffineOpen (U b)) (M : X.Modules)
    [M.IsQuasicoherent] :
    cohomologyModule f M 1 ≅
      ((FinsetComplex.complex (cechModuleSystem f U M)).sc' 0 1 2).homology :=
  (cohomologyIsoOfIso f (derivedSectionsObjCechIso f M hU haff) 1).symm ≪≫
    cechModuleComplexHomologyIso f M 1 ≪≫
      (FinsetComplex.complex (cechModuleSystem f U M)).homologyIsoSc' 0 1 2 (by simp) (by simp)

/-- **The count.** -/
theorem finrank_cohomology_one_add_one (hU : ⨆ b, U b = ⊤) (haff : ∀ b, IsAffineOpen (U b))
    {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent] (ψ : M ⟶ N) (a : ι)
    (hbij : ∀ b ≠ a, ∀ T ≤ U b, Function.Bijective (ψ.app T))
    {d : ℕ} (Λ : Γ(N, U a) →+ (Fin d → k)) (hΛ : Function.Surjective Λ)
    (hΛ' : ∀ m, Λ m = 0 ↔ ∃ z, ψ.app (U a) z = m)
    (hΛk : ∀ (c : k) m, Λ (baseToSections f (U a) c • m) = c • Λ m)
    (hM : ∀ z : Γ(M, ⊤), z = 0) (e : Γ(N, ⊤)) (he : e ≠ 0)
    (hN : ∀ z : Γ(N, ⊤), ∃ c : k, baseToSections f ⊤ c • e = z)
    [Module.Finite k (cohomologyModule f N 1)] :
    Module.Finite k (cohomologyModule f M 1) ∧
      Module.finrank k (cohomologyModule f M 1) + 1 =
        Module.finrank k (cohomologyModule f N 1) + d := by
  let SM := (FinsetComplex.complex (cechModuleSystem f U M)).sc' 0 1 2
  let SN := (FinsetComplex.complex (cechModuleSystem f U N)).sc' 0 1 2
  let eM := cohomologyOneIsoCech f U hU haff M
  let eN := cohomologyOneIsoCech f U hU haff N
  have : FiniteDimensional (CommRingCat.of k) SN.homology :=
    Module.Finite.equiv eN.toLinearEquiv
  let α : SM ⟶ SN := (HomologicalComplex.shortComplexFunctor' _ _ 0 1 2).map
    (cechComplexMap f U ψ)
  have hother : ∀ (n : ℕ) (s : FinsetComplex.Simplex ι (n + 1)),
      Function.Bijective (ψ.app (s.1.inf U)) := fun n s => by
    obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne
      (show 1 < s.1.card by rw [s.2]; omega) a
    exact hbij b hba _ (Finset.inf_le hb)
  have hsucc : ∀ n, Function.Bijective
      (FinsetComplex.mapObj (cechModuleSystemMap f U ψ) (n + 1)) := fun n =>
    ⟨fun x y h => cechObj_ext f U fun s => (hother n s).1
      (by rw [← cechComponent_mapObj, ← cechComponent_mapObj, h]), fun y => by
      choose z hz using fun s => (hother n s).2 (cechComponent f U N y s)
      obtain ⟨x, hx⟩ := GradedCech.exists_obj (G := cechModuleSystem f U M)
        fun s => (cechTermEquiv f U M s.1).symm (z s)
      exact ⟨x, cechObj_ext f U fun s => by
        rw [cechComponent_mapObj, cechComponent, hx, AddEquiv.apply_symm_apply, hz]⟩⟩
  have hbij₀ : ∀ b ≠ a, Function.Bijective (ψ.app (U b)) := fun b hb => hbij b hb _ le_rfl
  let Λ' : ↑(FinsetComplex.obj (cechModuleSystem f U N) 0) →ₗ[CommRingCat.of k] Fin d → k :=
    { toFun := fun x => Λ (zeroCoord f U N a x)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun c x => by rw [zeroCoord_smul]; exact hΛk c _ }
  have hΛs : Function.Surjective Λ' := fun v => by
    obtain ⟨m, hm⟩ := hΛ v
    obtain ⟨x, hx⟩ := exists_zeroCoord_eq f U N (Function.update (fun _ => 0) a m)
    exact ⟨x, (congrArg Λ ((hx a).trans (by simp))).trans hm⟩
  have hΛk' : ∀ x, Λ' x = 0 ↔ x ∈ Set.range α.τ₁ := fun x => by
    refine ⟨fun hx => ?_, ?_⟩
    · obtain ⟨z₀, hz₀⟩ := (hΛ' _).1 hx
      choose z hz using fun b => show ∃ z, ψ.app (U b) z = zeroCoord f U N b x from
        if hb : b = a then hb ▸ ⟨z₀, hz₀⟩ else (hbij₀ b hb).2 _
      obtain ⟨w, hw⟩ := exists_zeroCoord_eq f U M z
      exact ⟨w, zeroCoord_ext f U fun b =>
        (zeroCoord_mapObj f U ψ b w).trans ((congrArg _ (hw b)).trans (hz b))⟩
    · rintro ⟨w, rfl⟩
      exact (hΛ' _).2 ⟨zeroCoord f U M a w, (zeroCoord_mapObj f U ψ a w).symm⟩
  have hdM : ∀ x : SM.X₁, SM.f x = 0 → x = 0 := fun x hx => by
    have hx' : FinsetComplex.d (cechModuleSystem f U M) 0 x = 0 := by
      rw [← FinsetComplex.complex_d]
      exact hx
    obtain ⟨z, hz⟩ := exists_section_of_zeroCoord f U M hU x hx'
    exact zeroCoord_ext f U fun b => by
      rw [← hz b, hM z, map_zero]
      exact map_zero _
  obtain ⟨eX, heX, heXc⟩ := exists_zeroCoord_of_section f U N e
  have heX' : SN.f eX = 0 := by
    show (FinsetComplex.complex (cechModuleSystem f U N)).d 0 1 eX = 0
    rw [FinsetComplex.complex_d]
    exact heX
  have hne : eX ≠ 0 := fun h => he <| by
    refine TopCat.Sheaf.eq_of_locally_eq' ⟨N.presheaf, N.isSheaf⟩ U ⊤ (fun b => homOfLE le_top)
      hU.ge _ _ fun b => ?_
    show N.res le_top e = N.res le_top 0
    rw [← heXc b, h, map_zero]
    exact (map_zero _).symm
  have hdN : ∀ x : SN.X₁, SN.f x = 0 → ∃ c : CommRingCat.of k, c • eX = x := fun x hx => by
    have hx' : FinsetComplex.d (cechModuleSystem f U N) 0 x = 0 := by
      rw [← FinsetComplex.complex_d]
      exact hx
    obtain ⟨z, hz⟩ := exists_section_of_zeroCoord f U N hU x hx'
    obtain ⟨c, rfl⟩ := hN z
    refine ⟨c, zeroCoord_ext f U fun b => ?_⟩
    rw [← hz b, zeroCoord_smul, heXc b, res_smul, baseToSections_res]
  obtain ⟨hfin, hcount⟩ := ShortComplex.finrank_homology_add_one (k := k) α (hsucc 0) (hsucc 1).1
    Λ' hΛs hΛk' hdM eX hne heX' hdN
  refine ⟨Module.Finite.equiv eM.toLinearEquiv.symm, ?_⟩
  rw [eM.toLinearEquiv.finrank_eq, eN.toLinearEquiv.finrank_eq]
  exact hcount

end AlgebraicGeometry.Scheme.Modules
