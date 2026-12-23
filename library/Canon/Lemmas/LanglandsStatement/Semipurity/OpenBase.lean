import Canon.Lemmas.LanglandsStatement.Semipurity.Induction

/-!
# Extensions with supports in an open

For an open `V` inside a locally closed `Y` the free sheaf on `V` is its own extension by zero from
`Y`, so its extensions of degree zero by `O` with supports in `Y` are the sections over `V`. For a
chart whose sections of `O` on the basic opens are the localisations of a free module on one
generator, this is the first step of the induction on the coordinates.

## Main results

* `Semipurity.sectionsEquiv`: sections as extensions with supports.
* `Semipurity.exists_coordinateSocle_zero`: the first step of the induction.
-/

universe t w u

open CategoryTheory Limits Abelian TopologicalSpace Opposite SheafOfModules LanglandsStatement

noncomputable section

namespace Semipurity

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {Y : Set X}
  {hY : IsLocallyClosed Y} {V : Opens X}

theorem isIso_freeOn_sectionsSupportedInι (hVY : (V : Set X) ⊆ Y) :
    IsIso (sectionsSupportedInι (freeOn R V) (coborderOpens hY)) := by
  have h : ∀ x, IsIso ((stalkAb R x).map
      (sectionsSupportedInι (freeOn R V) (coborderOpens hY))) := fun x => by
    by_cases hx : x ∈ V
    · exact isIso_stalkAb_sectionsSupportedInι _ (subset_coborder (hVY hx))
    · have h0 := isZero_stalkAb_freeOn (R := R) hx
      exact (IsZero.of_mono ((stalkAb R x).map
        (sectionsSupportedInι (freeOn R V) (coborderOpens hY))) h0).isIso h0 _
  exact isIso_of_stalkAb _ h

theorem isIso_freeOn_extendByZeroπ (hVY : (V : Set X) ⊆ Y) :
    IsIso (extendByZeroπ hY (freeOn R V)) := by
  have h : ∀ x, IsIso ((stalkAb R x).map (extendByZeroπ hY (freeOn R V))) := fun x => by
    by_cases hx : x ∈ Y
    · exact isIso_stalkAb_extendByZeroπ hY _ hx
    · have h0 := isZero_stalkAb_freeOn (R := R) fun hv => hx (hVY hv)
      exact (IsZero.of_mono ((stalkAb R x).map
        (sectionsSupportedInι (freeOn R V) (coborderOpens hY))) h0).isIso
          (isZero_stalkAb_extendByZero hY _ hx) _
  exact isIso_of_stalkAb _ h

variable (R hY) in
/-- A free sheaf on an open inside a subset is its extension by zero from the subset. -/
def freeOnExtendIso (hVY : (V : Set X) ⊆ Y) :
    freeOn R V ≅ (extendByZero hY).obj (freeOn R V) :=
  haveI := isIso_freeOn_sectionsSupportedInι (R := R) (hY := hY) hVY
  haveI := isIso_freeOn_extendByZeroπ (R := R) (hY := hY) hVY
  (asIso (sectionsSupportedInι (freeOn R V) (coborderOpens hY))).symm ≪≫
    asIso (extendByZeroπ hY (freeOn R V))

theorem freeOnExtendIso_naturality {V' : Opens X} (hVY' : (V' : Set X) ⊆ Y)
    (hVY : (V : Set X) ⊆ Y) (a : freeOn R V' ⟶ freeOn R V) :
    (freeOnExtendIso R hY hVY').hom ≫ (extendByZero hY).map a =
      a ≫ (freeOnExtendIso R hY hVY).hom := by
  have := isIso_freeOn_sectionsSupportedInι (R := R) (hY := hY) hVY'
  have := isIso_freeOn_sectionsSupportedInι (R := R) (hY := hY) hVY
  simp only [freeOnExtendIso, Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom, Category.assoc]
  rw [extendByZeroπ_map, IsIso.inv_comp_eq, ← Category.assoc (sectionsSupportedInι _ _),
    ← Category.assoc]
  refine congrArg (· ≫ extendByZeroπ hY _) ?_
  rw [IsIso.eq_comp_inv, sectionsSupportedInMap_ι]

variable [HasExt.{w} (SheafOfModules.{u} R)] {O : SheafOfModules.{u} R}

/-- Extensions of positive degree with supports in a subset containing the open vanish with the
extensions of the free sheaf. -/
theorem subsingleton_localExt_of_subset (hVY : (V : Set X) ⊆ Y) {q : ℕ}
    [Subsingleton (Ext.{w} (freeOn R V) O q)] : Subsingleton (LocalExt V hY O q) := by
  refine Function.Injective.subsingleton
    (f := fun α => (Ext.mk₀ (freeOnExtendIso R hY hVY).hom).comp α (zero_add q)) ?_
  intro α β h
  have h' := congrArg (fun γ => (Ext.mk₀ (freeOnExtendIso R hY hVY).inv).comp γ (zero_add q)) h
  have key : ∀ γ : LocalExt V hY O q, (Ext.mk₀ (freeOnExtendIso R hY hVY).inv).comp
      ((Ext.mk₀ (freeOnExtendIso R hY hVY).hom).comp γ (zero_add q)) (zero_add q) = γ := fun γ =>
    (Ext.mk₀_comp_mk₀_assoc _ _ _).trans (by rw [Iso.inv_hom_id]; exact Ext.mk₀_id_comp γ)
  exact (key α).symm.trans (h'.trans (key β))

/-- Sections over an open inside the subset as extensions with supports. -/
def sectionsEquiv (hVY : (V : Set X) ⊆ Y) : LocalExt V hY O 0 ≃+ O.val.obj (op V) :=
  Ext.addEquiv₀.trans <| AddEquiv.trans
    { toFun := fun φ => (freeOnExtendIso R hY hVY).hom ≫ φ
      invFun := fun φ => (freeOnExtendIso R hY hVY).inv ≫ φ
      left_inv := fun φ => by simp
      right_inv := fun φ => by simp
      map_add' := fun _ _ => Preadditive.comp_add _ _ _ _ _ _ }
    (freeOnEquiv V O)

theorem sectionsEquiv_precomp {V' : Opens X} (hVY' : (V' : Set X) ⊆ Y) (hVY : (V : Set X) ⊆ Y)
    (a : freeOn R V' ⟶ freeOn R V) (α : LocalExt V hY O 0) :
    sectionsEquiv hVY' (localExtPrecomp a α) =
      freeOnEquiv V' O (a ≫ (freeOnExtendIso R hY hVY).hom ≫ Ext.addEquiv₀ α) := by
  obtain ⟨φ, rfl⟩ : ∃ φ, Ext.mk₀ φ = α := (Ext.mk₀_bijective _ _).2 α
  change freeOnEquiv V' O ((freeOnExtendIso R hY hVY').hom ≫
      Ext.addEquiv₀ ((Ext.mk₀ ((extendByZero hY).map a)).comp (Ext.mk₀ φ) (zero_add 0))) = _
  refine congrArg (freeOnEquiv V' O) ?_
  rw [Ext.mk₀_comp_mk₀, ← Ext.addEquiv₀_symm_apply, AddEquiv.apply_symm_apply,
    ← Category.assoc, freeOnExtendIso_naturality, Category.assoc, ← Ext.addEquiv₀_symm_apply]
  exact congrArg (fun ψ => a ≫ (freeOnExtendIso R hY hVY).hom ≫ ψ)
    (Ext.addEquiv₀.apply_symm_apply φ).symm

/-- The identification with sections commutes with restriction. -/
theorem sectionsEquiv_res {V' : Opens X} (h : V' ≤ V) (hVY' : (V' : Set X) ⊆ Y)
    (hVY : (V : Set X) ⊆ Y) (α : LocalExt V hY O 0) :
    sectionsEquiv hVY' (localExtRes h α) = restrictSection O h (sectionsEquiv hVY α) := by
  rw [localExtRes, sectionsEquiv_precomp _ hVY, freeOnEquiv_map_comp]
  rfl

/-- The identification with sections is linear. -/
theorem sectionsEquiv_smul (hVY : (V : Set X) ⊆ Y) (s : R.obj.obj (op V))
    (α : LocalExt V hY O 0) : sectionsEquiv hVY (s • α) = s • sectionsEquiv hVY α := by
  rw [localExt_smul]
  refine (sectionsEquiv_precomp hVY hVY _ α).trans ?_
  refine (freeOnEquiv_comp _ _).trans ?_
  refine (congrArg _ ((freeOnEquiv V _).apply_symm_apply _)).trans ?_
  refine ((((freeOnExtendIso R hY hVY).hom ≫ Ext.addEquiv₀ α).val.app (op V)).hom.map_smul s
    _).trans ?_
  exact congrArg (s • ·) (app_freeOnSection _)

variable {A : Type t} [CommRing A] {W : Opens X} {ψ : A →+* R.obj.obj (op W)} {B : A → Opens X}
  {hB : ∀ f, B f ≤ W} {hW : IsLocallyClosed (W : Set X)}

variable (hext : ∀ p, Subsingleton (Ext.{w} (freeOn R W) O (p + 1)))
  (hextB : ∀ f p, Subsingleton (Ext.{w} (freeOn R (B f)) O (p + 1)))
  (hunit : ∀ f, Function.Bijective fun s : O.val.obj (op (B f)) =>
    R.obj.map (homOfLE (hB f)).op (ψ f) • s)
  (hsurj : ∀ f (s : O.val.obj (op (B f))), ∃ (a : ℕ) (m : O.val.obj (op W)),
    R.obj.map (homOfLE (hB f)).op (ψ (f ^ a)) • s = restrictSection O (hB f) m)
  (hzero : ∀ f (m : O.val.obj (op W)), restrictSection O (hB f) m = 0 →
    ∃ a : ℕ, ψ (f ^ a) • m = 0)
  {ε₀ : O.val.obj (op W)} (hε₀ : Function.Bijective fun a : A => ψ a • ε₀)

include hext hextB hunit hsurj hzero hε₀ in
/-- The first step of the induction: extensions with supports in the whole chart are the
sections, and a generator of the sections spans the socle of no coordinates. -/
theorem exists_coordinateSocle_zero :
    IsChartConcentrated ψ B hB hW O 0 ∧ ∃ ε : ChartExt ψ le_rfl hW O 0,
      CoordinateSocle (Fin.elim0 : Fin 0 → A) ε ∧ ∀ D₀ : R.obj.obj (op W), D₀ • ε₀ = 0 →
        R.obj.map (homOfLE (le_refl W)).op D₀ • ε = 0 := by
  let e : ChartExt ψ le_rfl hW O 0 ≃+ O.val.obj (op W) := sectionsEquiv subset_rfl
  let e' : ∀ f, ChartExt ψ (hB f) hW O 0 ≃+ O.val.obj (op (B f)) := fun f =>
    sectionsEquiv (SetLike.coe_subset_coe.2 (hB f))
  have he : ∀ (s : R.obj.obj (op W)) α,
      e (R.obj.map (homOfLE (le_refl W)).op s • α) = s • e α := fun s α =>
    (sectionsEquiv_smul _ _ α).trans (congrArg (· • _) (map_homOfLE_rfl s))
  have he' : ∀ f (a : A) α,
      e' f (a • α) = R.obj.map (homOfLE (hB f)).op (ψ a) • e' f α := fun f a α =>
    sectionsEquiv_smul _ _ α
  have hres : ∀ f α, e' f (chartRes (hB f) α) = restrictSection O (hB f) (e α) := fun f α =>
    sectionsEquiv_res _ _ _ α
  refine ⟨⟨fun p hp => ?_, fun f p hp => ?_, fun f => ⟨?_, fun z => ?_, fun {u v} h => ?_⟩⟩,
    e.symm ε₀, ⟨fun i => i.elim0, fun a => ?_, fun m _ => ?_⟩, fun D₀ h => e.injective ?_⟩
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
    have := hext q
    exact subsingleton_localExt_of_subset subset_rfl
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
    have := hextB f q
    exact subsingleton_localExt_of_subset (SetLike.coe_subset_coe.2 (hB f))
  · rintro ⟨_, a, rfl⟩
    change IsUnit (algebraMap A (Module.End A (ChartExt ψ (hB f) hW O 0)) (f ^ a))
    rw [map_pow]
    refine IsUnit.pow a ((Module.End.isUnit_iff _).2 ⟨fun u v huv => ?_, fun z => ?_⟩)
    · exact (e' f).injective ((hunit f).1 ((he' f f u).symm.trans
        ((congrArg (e' f) huv).trans (he' f f v))))
    · obtain ⟨s, hs⟩ := (hunit f).2 (e' f z)
      exact ⟨(e' f).symm s, (e' f).injective ((he' f f _).trans
        ((congrArg _ ((e' f).apply_symm_apply s)).trans hs))⟩
  · obtain ⟨a, m, hm⟩ := hsurj f (e' f z)
    refine ⟨⟨e.symm m, ⟨f ^ a, a, rfl⟩⟩, (e' f).injective ((he' f _ z).trans (hm.trans ?_))⟩
    rw [hres, AddEquiv.apply_symm_apply]
  · obtain ⟨a, ha⟩ := hzero f (e (u - v)) (by rw [← hres, map_sub, h, sub_self, map_zero])
    refine ⟨⟨f ^ a, a, rfl⟩, sub_eq_zero.1 ?_⟩
    change f ^ a • u - f ^ a • v = 0
    rw [← smul_sub, ← map_eq_zero_iff e e.injective, chartExt_smul, he, ha]
  · rw [Matrix.range_empty, Ideal.span_empty, Ideal.mem_bot, ← map_eq_zero_iff e e.injective,
      chartExt_smul, he, AddEquiv.apply_symm_apply]
    exact ⟨fun h => hε₀.1 (h.trans (by simp)), fun h => by simp [h]⟩
  · obtain ⟨a, ha⟩ := hε₀.2 (e m)
    exact ⟨a, e.injective (by rw [chartExt_smul, he, AddEquiv.apply_symm_apply]; exact ha.symm)⟩
  · rw [he, AddEquiv.apply_symm_apply, h, map_zero]

end Semipurity
