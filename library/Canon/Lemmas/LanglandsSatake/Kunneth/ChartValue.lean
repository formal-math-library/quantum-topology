import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Criterion
import Canon.Lemmas.ClassicalLanglands.SixOperations.CechResolution
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferStalk
import Canon.Lemmas.LanglandsSatake.Kunneth.ChartSurjective
import Canon.Lemmas.LanglandsSatake.Kunneth.KilledSections

/-!
# Homomorphisms out of the transfer bimodule into a module extended from a chart

For a module extended from a chart of `f` the sections over `V` of `Hom(D_{X→Y}, M)` are those of
`M` over the part of the chart above `V` killed by the derivations along the fibres, through the
value at the pullback of functions. This is linear over the functions of the base, so for a
quasi-coherent `M` it is quasi-coherent.

## Main results

* `LanglandsSatake.chartValue`, `LanglandsSatake.exists_chartValue_eq`
* `LanglandsSatake.isLocalizingOn_sheafHom_chart`,
  `LanglandsSatake.isQuasicoherentDModule_sheafHom_chart`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands ClassicalLanglands.SixOperations
  ClassicalLanglands.SixOperations.SheafRightQuotient

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} {f : X ⟶ Y}
  {d : ℕ} (c : FibreChart f d) (M : SheafOfModules.{u} (differentialOperatorSheaf X))

/-- The value at the pullback of functions on the part of the chart above `V`. -/
def chartValue (V : Y.left.Opens) :
    ((transferBimodule f).sheafHom.obj M).val.obj (op V) →+
      M.val.obj (op (c.source ⊓ f.left ⁻¹ᵁ V)) :=
  AddMonoidHom.mk'
    (fun φ : (transferBimodule f).homSections M.val V =>
      φ.1 ⟨c.source ⊓ f.left ⁻¹ᵁ V, inf_le_right⟩ (pullbackOperator f _))
    fun _ _ => rfl

omit [CharZero k] in
/-- The value is natural in the module. -/
theorem chartValue_map {M' : SheafOfModules.{u} (differentialOperatorSheaf X)} (g : M ⟶ M')
    (V : Y.left.Opens) (φ : ((transferBimodule f).sheafHom.obj M).val.obj (op V)) :
    chartValue c M' V (((transferBimodule f).sheafHom.map g).val.app (op V) φ) =
      g.val.app (op (c.source ⊓ f.left ⁻¹ᵁ V)) (chartValue c M V φ) :=
  rfl

omit [CharZero k] in
/-- The value commutes with restriction. -/
theorem chartValue_res {V V' : Y.left.Opens} (h : V' ≤ V)
    (φ : ((transferBimodule f).sheafHom.obj M).val.obj (op V)) :
    chartValue c M V' (resHom ((transferBimodule f).sheafHom.obj M) h φ) =
      resHom M (inf_le_inf_left _ (f.left.preimage_mono h)) (chartValue c M V φ) := by
  let φ' : (transferBimodule f).homSections M.val V := φ
  refine Eq.trans ?_ (φ'.2 ⟨c.source ⊓ f.left ⁻¹ᵁ V, inf_le_right⟩
    ⟨c.source ⊓ f.left ⁻¹ᵁ V', inf_le_right.trans (f.left.preimage_mono h)⟩
    (homOfLE (inf_le_inf_left _ (f.left.preimage_mono h))) (pullbackOperator f _))
  exact congrArg (φ'.1 ⟨c.source ⊓ f.left ⁻¹ᵁ V', _⟩) (OperatorSetting.operators_ext fun _ _ => rfl)

omit [CharZero k] in
/-- Functions on the base act on the value through their pullbacks. -/
theorem chartValue_smul {V : Y.left.Opens} (b : Γ(Y.left, V))
    (φ : ((transferBimodule f).sheafHom.obj M).val.obj (op V)) :
    chartValue c M V ((show (differentialOperatorSheaf Y).obj.obj (op V) from mulOn Y V b) • φ) =
      (show (differentialOperatorSheaf X).obj.obj (op (c.source ⊓ f.left ⁻¹ᵁ V)) from
        mulOn X _ (pullbackSections f inf_le_right b)) • chartValue c M V φ := by
  let φ' : (transferBimodule f).homSections M.val V := φ
  refine Eq.trans ?_ ((φ'.1 ⟨c.source ⊓ f.left ⁻¹ᵁ V, inf_le_right⟩).map_smul
    (show (differentialOperatorSheaf X).obj.obj (op (c.source ⊓ f.left ⁻¹ᵁ V)) from
      mulOn X _ (pullbackSections f inf_le_right b)) (pullbackOperator f _))
  exact congrArg (φ'.1 ⟨c.source ⊓ f.left ⁻¹ᵁ V, inf_le_right⟩)
    (transferPrecompose_mulOn_pullbackOperator f inf_le_right b)

omit [CharZero k] in
/-- The value is that of the homomorphism into the extension. -/
theorem evalExtended_unit (V : Y.left.Opens)
    (φ : ((transferBimodule f).sheafHom.obj M).val.obj (op V)) :
    evalExtended (transferBimodule f) (pullbackOperator f c.source) M
        (V := V) (inf_le_left : c.source ⊓ f.left ⁻¹ᵁ V ≤ c.source)
        (((transferBimodule f).sheafHom.map
          ((extendFromOpenUnit c.source (differentialOperatorSheaf X)).app M)).val.app (op V) φ) =
      chartValue c M V φ := by
  let φ' : (transferBimodule f).homSections M.val V := φ
  refine (resHom_resHom M _ _ (φ'.1 ⟨c.source ⊓ f.left ⁻¹ᵁ V, inf_le_right⟩
    ((transferBimodule f).res (homOfLE inf_le_left) (pullbackOperator f c.source)))).trans ?_
  refine (resHom_self M _ _).trans ?_
  exact congrArg (φ'.1 ⟨c.source ⊓ f.left ⁻¹ᵁ V, inf_le_right⟩)
    (OperatorSetting.operators_ext fun _ _ => rfl)

/-- The value is killed by the derivations along the fibres. -/
theorem chartValue_mem (V : Y.left.Opens)
    (φ : ((transferBimodule f).sheafHom.obj M).val.obj (op V)) :
    chartValue c M V φ ∈ killedSections M c.ops (inf_le_left : c.source ⊓ f.left ⁻¹ᵁ V ≤ _) :=
  evalExtended_unit c M V φ ▸ evalExtended_mem (transferBimodule f) M _
    (functionSetting_isSheaf f) c.isPresentedBy _

omit [CharZero k] in
/-- Composition with a map bijective on the opens above `V` is bijective over `V`. -/
theorem bijective_sheafHom_map {M' : SheafOfModules.{u} (differentialOperatorSheaf X)} (η : M ⟶ M')
    {V : Y.left.Opens}
    (h : ∀ W : X.left.Opens, W ≤ f.left ⁻¹ᵁ V → Function.Bijective (η.val.app (op W))) :
    Function.Bijective (((transferBimodule f).sheafHom.map η).val.app (op V)) := by
  refine ⟨fun φ ψ hφψ => (transferBimodule f).homSections_ext fun W t =>
    (h W.1 W.2).1 (congrArg (fun χ : (transferBimodule f).homSections M'.val V => χ.1 W t) hφψ),
    fun (χ : (transferBimodule f).homSections M'.val V) => ?_⟩
  let e (W : RelativeBimodule.Inside f.left.base V) :=
    LinearEquiv.ofBijective (η.val.app (op W.1)).hom (h W.1 W.2)
  refine ⟨(⟨fun W => (e W).symm.toLinearMap.comp (χ.1 W), fun W W' i t => ?_⟩ :
    (transferBimodule f).homSections M.val V), (transferBimodule f).homSections_ext fun W t =>
      (e W).apply_symm_apply _⟩
  apply (h W'.1 W'.2).1
  refine ((e W').apply_symm_apply _).trans ((χ.2 W W' i t).trans ?_)
  refine Eq.trans ?_ (PresheafOfModules.naturality_apply η.val i.op ((e W).symm (χ.1 W t))).symm
  exact congrArg (M'.val.map i.op) ((e W).apply_symm_apply _).symm

variable {V : Y.left.Opens} (hc : ∀ W : X.left.Opens, W ≤ f.left ⁻¹ᵁ V →
  Function.Bijective (((extendFromOpenUnit c.source (differentialOperatorSheaf X)).app M).val.app
    (op W)))

include hc in
/-- A homomorphism into a module extended from the chart above `V` is determined by its value. -/
theorem injective_chartValue : Function.Injective (chartValue c M V) := by
  intro φ ψ h
  have h' := injective_evalExtended (transferBimodule f) M _ (functionSetting_isSheaf f)
    c.isPresentedBy (((evalExtended_unit c M V φ).trans h).trans (evalExtended_unit c M V ψ).symm)
  exact (bijective_sheafHom_map M _ hc).1 h'

include hc in
/-- Every killed section is a value. -/
theorem exists_chartValue_eq {s : M.val.obj (op (c.source ⊓ f.left ⁻¹ᵁ V))}
    (hs : s ∈ killedSections M c.ops (inf_le_left : c.source ⊓ f.left ⁻¹ᵁ V ≤ _)) :
    ∃ φ, chartValue c M V φ = s := by
  obtain ⟨ψ, rfl⟩ := exists_evalExtended_eq (transferBimodule f) M _ (functionSetting_isSheaf f)
    c.isPresentedBy hs
  obtain ⟨φ, rfl⟩ := (bijective_sheafHom_map M _ hc).2 ψ
  exact ⟨φ, (evalExtended_unit c M V φ).symm⟩

omit [CharZero k] in
/-- A killed section over a basic open of a function commuting with the operators becomes, after
multiplication by a power of the function, the restriction of a killed section. -/
theorem exists_killed_lift {W : X.left.Opens}
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hMW : ((forgetAction X).obj M).IsLocalizingOn W) {r : ℕ}
    {a : Fin r → (differentialOperatorSheaf X).obj.obj (op W)} (γ : Γ(X.left, W))
    (hγ : ∀ l, Commute (show (differentialOperatorSheaf X).obj.obj (op W) from mulOn X W γ) (a l))
    (s : M.val.obj (op (X.left.basicOpen γ)))
    (hs : s ∈ killedSections M a (X.left.basicOpen_le γ)) :
    ∃ (n : ℕ) (t : M.val.obj (op W)), t ∈ killedSections M a le_rfl ∧
      resHom M (X.left.basicOpen_le γ) t =
        (show (differentialOperatorSheaf X).obj.obj (op (X.left.basicOpen γ)) from
          mulOn X (X.left.basicOpen γ) (restrictSections X (X.left.basicOpen_le γ) γ)) ^ n • s := by
  let cW : (differentialOperatorSheaf X).obj.obj (op W) := mulOn X W γ
  let cG : (differentialOperatorSheaf X).obj.obj (op (X.left.basicOpen γ)) :=
    mulOn X (X.left.basicOpen γ) (restrictSections X (X.left.basicOpen_le γ) γ)
  have hcG : resRing (differentialOperatorSheaf X) (X.left.basicOpen_le γ) cW = cG :=
    resRing_mulOn _ γ
  obtain ⟨n, t, ht⟩ := exists_lift_mulOn hMW γ s
  have htor : ∀ l, ∃ m : ℕ, cW ^ m • a l • t = 0 := fun l =>
    exists_torsion_mulOn hMW γ (a l • t) (by
      refine (resHom_smul M (X.left.basicOpen_le γ) (a l) t).trans ?_
      rw [ht, smul_smul]
      have hc : Commute (resRing (differentialOperatorSheaf X) (X.left.basicOpen_le γ) (a l))
          (cG ^ n) := by
        refine (Commute.pow_left ?_ n).symm
        rw [← hcG]
        exact (hγ l).map (resRing (differentialOperatorSheaf X) (X.left.basicOpen_le γ))
      refine (congrArg (· • s) hc.eq).trans ((mul_smul _ _ _).trans ?_)
      exact (congrArg _ ((mem_killedSections M _).1 hs l)).trans (smul_zero _))
  choose m hm using htor
  refine ⟨(∑ l, m l) + n, cW ^ (∑ l, m l) • t, (mem_killedSections M _).2 fun l => ?_, ?_⟩
  · obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le
      (Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
    rw [resElts, show resRing (differentialOperatorSheaf X) le_rfl (a l) = a l from
      ConcreteCategory.congr_hom ((differentialOperatorSheaf X).obj.map_id (op W)) (a l),
      smul_smul, ← ((hγ l).pow_left _).eq, mul_smul, show ∑ l, m l = p + m l by omega, pow_add,
      mul_smul, hm l, smul_zero]
  · refine (resHom_smul M (X.left.basicOpen_le γ) _ t).trans ?_
    refine (congrArg₂ (fun q x => q • x) ((map_pow (resRing (differentialOperatorSheaf X)
      (X.left.basicOpen_le γ)) cW _).trans (congrArg (· ^ _) hcG)) ht).trans ?_
    rw [smul_smul, ← pow_add]

variable [IsSeparated Y.hom]

include hc in
/-- For a quasi-coherent module extended from a chart above an affine open, the homomorphisms out
of the transfer bimodule localise there. -/
theorem isLocalizingOn_sheafHom_chart (hV : IsAffineOpen V) (hM : isQuasicoherentDModule X M) :
    ((forgetAction Y).obj ((transferBimodule f).sheafHom.obj M)).IsLocalizingOn V := by
  let G := (transferBimodule f).sheafHom.obj M
  have : Y.left.IsSeparated := ⟨by rw [← terminal.comp_from Y.hom]; infer_instance⟩
  have : ((forgetAction X).obj M).IsQuasicoherent := hM
  let W := c.source ⊓ f.left ⁻¹ᵁ V
  have hMW := Scheme.Modules.isLocalizingOn_of_isAffineOpen (M := (forgetAction X).obj M)
    (isAffineOpen_source_inf_preimage c hV)
  have hle : W ≤ f.left ⁻¹ᵁ (V ⊓ c.target) := fun x hx => ⟨hx.2, c.source_le hx.1⟩
  have hcomm : ∀ (b : Γ(Y.left, V)) (l : Fin d), Commute
      (show (differentialOperatorSheaf X).obj.obj (op W) from
        mulOn X W (pullbackSections f inf_le_right b))
      (resElts (differentialOperatorSheaf X) c.ops inf_le_left l) := fun b l => by
    rw [show pullbackSections f inf_le_right b =
        pullbackSections f hle (restrictSections Y inf_le_left b) from
      pullbackSections_restrict f hle inf_le_left b]
    exact commute_mulOn_pullbackSections_ops_res c hV hle _ l
  have hc' : ∀ {V' : Y.left.Opens}, V' ≤ V → ∀ W : X.left.Opens, W ≤ f.left ⁻¹ᵁ V' →
      Function.Bijective (((extendFromOpenUnit c.source (differentialOperatorSheaf X)).app
        M).val.app (op W)) := fun h W hW => hc W (hW.trans (f.left.preimage_mono h))
  refine ⟨fun g s => ?_, fun g t ht => ?_⟩
  all_goals
    let G₀ := Y.left.basicOpen g
    let γ := pullbackSections f (inf_le_right : W ≤ f.left ⁻¹ᵁ V) g
    let cW : (differentialOperatorSheaf X).obj.obj (op W) := mulOn X W γ
    have hWG : X.left.basicOpen γ = c.source ⊓ f.left ⁻¹ᵁ G₀ :=
      (Scheme.basicOpen_appLE f.left W V inf_le_right g).trans (le_antisymm
        (inf_le_inf_right _ inf_le_left)
        (le_inf (inf_le_inf_left _ (f.left.preimage_mono (Y.left.basicOpen_le g))) inf_le_right))
  · let σ : M.val.obj (op (X.left.basicOpen γ)) := resHom M hWG.le (chartValue c M G₀ s)
    obtain ⟨n, t, htk, ht⟩ := exists_killed_lift hMW
      (a := resElts (differentialOperatorSheaf X) c.ops inf_le_left) γ (fun l => hcomm g l) σ
      ((mem_killedSections M _).2 fun l => by
        refine Eq.trans ?_ ((congrArg (resHom M hWG.le)
          ((mem_killedSections M _).1 (chartValue_mem c M G₀ s) l)).trans (map_zero _))
        refine Eq.trans ?_ (resHom_smul M hWG.le _ _).symm
        exact congrArg (· • σ) ((resRing_resRing _ inf_le_left _ (c.ops l)).trans
          (resRing_resRing _ inf_le_left hWG.le (c.ops l)).symm))
    obtain ⟨φ, rfl⟩ := exists_chartValue_eq c M hc (s := t) ((mem_killedSections M _).2 fun l =>
      (congrArg (· • t) (resRing_resRing _ inf_le_left le_rfl (c.ops l)).symm).trans
        ((mem_killedSections M _).1 htk l))
    refine ⟨n, φ, injective_chartValue c M (hc' (Y.left.basicOpen_le g)) ?_⟩
    have h₁ : Function.Injective (resHom M hWG.le) := fun x y hxy => by
      have := congrArg (resHom M hWG.ge) hxy
      rwa [resHom_resHom, resHom_resHom, resHom_self, resHom_self] at this
    refine h₁ ?_
    refine ((congrArg _ (chartValue_res c M (Y.left.basicOpen_le g) φ)).trans
      ((resHom_resHom M hWG.le _ _).trans ht)).trans ?_
    let e := restrictSections Y (Y.left.basicOpen_le g) g
    refine Eq.trans ?_ (congrArg (resHom M hWG.le) (chartValue_smul c M (e ^ n) s)).symm
    refine Eq.trans ?_ (resHom_smul M hWG.le _ _).symm
    refine congrArg (· • σ) ?_
    refine ((map_pow (mulOn X (X.left.basicOpen γ)) _ n).symm.trans ?_).trans
      (resRing_mulOn hWG.le _).symm
    refine congrArg (mulOn X _) ?_
    refine Eq.trans ?_ (map_pow ((restrictSections X hWG.le).comp
      (pullbackSections f (inf_le_right : c.source ⊓ f.left ⁻¹ᵁ G₀ ≤ f.left ⁻¹ᵁ G₀))) e n).symm
    refine congrArg (· ^ n) ?_
    change restrictSections X _ γ = restrictSections X hWG.le (pullbackSections f _ e)
    rw [restrict_pullbackSections, restrict_pullbackSections]
    exact pullbackSections_restrict f _ (Y.left.basicOpen_le g) g
  · obtain ⟨n, hn⟩ := exists_torsion_mulOn hMW γ (chartValue c M V t) (by
      refine (resHom_resHom M hWG.le (inf_le_inf_left _
        (f.left.preimage_mono (Y.left.basicOpen_le g))) (chartValue c M V t)).symm.trans ?_
      rw [← chartValue_res c M (Y.left.basicOpen_le g) t,
        show resHom G (Y.left.basicOpen_le g) t = 0 from ht, map_zero, map_zero])
    refine ⟨n, injective_chartValue c M hc ?_⟩
    refine Eq.trans ?_ (map_zero _).symm
    refine Eq.trans ?_ hn
    refine (chartValue_smul c M (g ^ n) t).trans (congrArg (· • chartValue c M V t) ?_)
    exact (congrArg (mulOn X W) (map_pow (pullbackSections f inf_le_right) g n)).trans
      (map_pow (mulOn X W) γ n)

include c in
omit hc in
/-- **Quasi-coherence.** For a quasi-coherent module extended from a chart, the homomorphisms out
of the transfer bimodule form a quasi-coherent module. -/
theorem isQuasicoherentDModule_sheafHom_chart
    [IsIso ((extendFromOpenUnit c.source (differentialOperatorSheaf X)).app M)]
    (hM : isQuasicoherentDModule X M) :
    isQuasicoherentDModule Y ((transferBimodule f).sheafHom.obj M) :=
  (Scheme.Modules.isQuasicoherent_iff_forall_isLocalizingOn _).2 fun _ hV =>
    isLocalizingOn_sheafHom_chart c M (fun W _ => ConcreteCategory.bijective_of_isIso
      ((sectionsAt W).map ((extendFromOpenUnit c.source (differentialOperatorSheaf X)).app M)))
      hV hM

end LanglandsSatake

end
