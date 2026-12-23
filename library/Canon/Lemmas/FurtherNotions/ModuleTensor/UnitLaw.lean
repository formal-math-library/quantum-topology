import Canon.Lemmas.FurtherTheory.RelativeTensor.Contraction
import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport
import Canon.Lemmas.InfinityCat.CocontinuousEquivalence
import Canon.Lemmas.InfinityCat.ModuleUnit.Retraction
import Canon.Lemmas.InfinityCat.ModuleUnit.UnitActionIdentity
import Canon.Lemmas.FurtherNotions.ModuleTensor.CutAround
import Canon.Lemmas.FurtherNotions.ModuleTensor.TransportTrans
import Canon.Lemmas.FurtherNotions.ModuleUnit.UnitSectionFibre

/-!
# The unit law of the relative tensor product

For a module `M` over a symmetric monoidal infinity-category `q`, the balanced value of the action
exhibits the underlying infinity-category of `M` as the relative tensor product of `M` and of the
algebra over itself.  The bar construction is a base change of the domain of the action.  A further
last vertex of an interval is there a promoted point of the module: leaving it out gives the
retraction of the domain to the unit sections, and keeping it alone gives the balanced value.  So
a unit section contracts the bar construction.

See more: Lurie, *Higher algebra*, Proposition 4.4.3.16 and Section 4.8.4.

## Main results

* `FurtherNotions.isEquivalence_balancedRestriction_of_isSelfAction`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherNotions

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}

/-- The two-sided bar construction of a module and of the algebra over itself. -/
noncomputable abbrev unitBar (h : IsCommutativeModule q s r) : SSet.{u} :=
  bilinearDomain.bar q s r (selfModule.toBase q) (selfModule.toAlgebra q) h.comp_eq
    (selfModule.toAlgebra_comp q)

namespace unitBar

variable (h : IsCommutativeModule q s r)

/-- The map of the bar construction to `N(Δᵒᵖ)`. -/
noncomputable abbrev toDelta : unitBar h ⟶ NDelta.{u} 1 :=
  bilinearDomain.bar.toDelta q s r (selfModule.toBase q) (selfModule.toAlgebra q) h.comp_eq
    (selfModule.toAlgebra_comp q)

/-- An object of the bar construction as an object of the domain of the action. -/
noncomputable def toDomain : unitBar h ⟶ selfDomain q s r :=
  bilinearDomain.ofBar q s r (selfModule.toBase q) (selfModule.toAlgebra q) h.comp_eq
    (selfModule.toAlgebra_comp q) ≫ bilinearDomain.swap s r _ _

/-- The bar construction is a base change of the domain of the action. -/
theorem isPullback_toDomain : IsPullback (toDomain h) (toDelta h) (selfDomain.toBase q s r)
    (nerveMap MarkedFin.cutAround) :=
  (bilinearDomain.isPullback_ofBar q s r _ _ h.comp_eq _).paste_horiz
    (bilinearDomain.isPullback_swap s r _ _)

/-- The first variable is the object of the algebra. -/
@[reassoc]
theorem toDomain_fstVar : toDomain h ≫ selfDomain.fstVar q s r =
    bilinearDomain.ofBar q s r (selfModule.toBase q) (selfModule.toAlgebra q) h.comp_eq
      (selfModule.toAlgebra_comp q) ≫ bilinearDomain.sndVar s r _ _ :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (bilinearDomain.swap_fstVar ..))

/-- The second variable is the object of the module. -/
@[reassoc]
theorem toDomain_sndVar : toDomain h ≫ selfDomain.sndVar q s r =
    bilinearDomain.ofBar q s r (selfModule.toBase q) (selfModule.toAlgebra q) h.comp_eq
      (selfModule.toAlgebra_comp q) ≫ bilinearDomain.fstVar s r _ _ :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (bilinearDomain.swap_sndVar ..))

variable {h} {i : M ⟶ selfDomain q s r}

/-- Over the empty set, the section got from a unit section is the identity and the unit. -/
theorem comp_ends (hi : IsUnitSection i)
    {e : (fibre (toDelta h) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) ⟶
      fibre (bilinearDomain.toBase s r (selfModule.toBase q) (selfModule.toAlgebra q))
        (NMarked.pt 0)}
    (he : e ≫ (fibre _ _).ι = (fibre _ _).ι ≫ bilinearDomain.ofBar q s r _ _ h.comp_eq _)
    {τ : (fibre s (NMarked.pt 0) : SSet.{u}) ⟶ fibre (toDelta h) (NDelta.pt fun _ => ⦋0⦌)}
    (hτ : τ ≫ (fibre _ _).ι ≫ toDomain h = (fibre _ _).ι ≫ i) :
    τ ≫ e ≫ bilinearDomain.ends s r (selfModule.toBase q) (selfModule.toAlgebra q) =
      lift (𝟙 _) (fibreMapOver (NMarked.relabel MarkedFin.asSecondIndex) i hi.1 (NMarked.pt 0) ≫
        selfDomain.fibreFst q s r 0) := by
  have e₁ := bilinearDomain.ends_fst_ι s r (selfModule.toBase q) (selfModule.toAlgebra q)
  have e₂ := bilinearDomain.ends_snd_ι s r (selfModule.toBase q) (selfModule.toAlgebra q)
  simp only [Category.assoc] at e₁ e₂
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [← cancel_mono (fibre s (NMarked.pt 0)).ι]
    have h₁ := congrArg (· ≫ selfDomain.sndVar q s r) hτ
    simp only [Category.assoc, toDomain_sndVar, hi.2.1, Category.comp_id] at h₁
    simp only [Category.assoc, lift_fst, Category.id_comp, e₁, reassoc_of% he, h₁]
  · rw [← cancel_mono (fibre (selfModule.toBase q) (NMarked.pt 0)).ι]
    have h₂ := congrArg (· ≫ selfDomain.fstVar q s r) hτ
    simp only [Category.assoc, toDomain_fstVar] at h₂
    simp only [Category.assoc, lift_snd, e₂, reassoc_of% he, h₂]
    let i₀ : (fibre s (NMarked.pt 0) : SSet.{u}) ⟶
        fibre (selfDomain.toBase q s r) (NMarked.pt.{u} (ι := Fin 2) 0) :=
      fibreMapOver (NMarked.relabel MarkedFin.asSecondIndex) i hi.1 (NMarked.pt 0)
    have hι : i₀ ≫ (fibre (selfDomain.toBase q s r) _).ι = (fibre s _).ι ≫ i :=
      fibreMapOver_ι _ _ _ _
    refine Eq.symm (((Category.assoc _ _ _).trans (congrArg (i₀ ≫ ·)
      (selfDomain.fibreFst_ι (q := q) (r := r) 0))).trans ?_)
    rw [reassoc_of% hι]

variable {σ : (fibre s (NMarked.pt 0) : SSet.{u}) ⟶ unitBar h}

/-- **Restricted along the section got from a unit section, balanced functors that preserve small
colimits in each variable preserve small colimits.** -/
theorem preservesSmallColimits_comp (hi : IsUnitSection i)
    (hσ : σ ≫ toDomain h = (fibre _ _).ι ≫ i)
    (hσd : σ ≫ toDelta h = SSet.const (NDelta.pt fun _ => ⦋0⦌)) {E : SSet.{u}} [Quasicategory E]
    (hE : ∀ K : SSet.{u}, (∀ n, Small.{w} (K.obj n)) → HasColimitsOfShape K E)
    {G : unitBar h ⟶ E} (hG : IsBalancedCocontinuous.{w} (associativeMonoidal q) _ _ G) :
    SSet.PreservesSmallColimits.{w} (σ ≫ G) := by
  obtain ⟨-, H, hH, hHG⟩ := hG
  obtain ⟨e, a, b, he, -, -, hab⟩ := bilinearDomain.exists_ends_ofBar q s r
    (selfModule.toBase q) (selfModule.toAlgebra q) h.comp_eq (selfModule.toAlgebra_comp q)
  obtain ⟨u₀, hu⟩ := hi.exists_areNaturallyEquivalent_const h
  obtain ⟨τ, hτ⟩ : ∃ τ, τ ≫ (fibre (toDelta h) (NDelta.pt fun _ => ⦋0⦌)).ι = σ :=
    ⟨_, Subcomplex.lift_ι σ (range_le_fibre _ _ _ hσd)⟩
  have h₁ := hHG.comp_left τ
  have h₂ : τ ≫ barEnds (associativeMonoidal q) (rightRestrictionToMonoidal q s r h.comp_eq)
      (commutativeModuleRestrictionToMonoidal q (selfModule.toBase q) (selfModule.toAlgebra q)
        (selfModule.toAlgebra_comp q)) ≫ H =
          lift (𝟙 _) (fibreMapOver (NMarked.relabel MarkedFin.asSecondIndex) i hi.1 (NMarked.pt 0) ≫
            selfDomain.fibreFst q s r 0) ≫ (a.inv ⊗ₘ b.inv) ≫ H := by
    rw [← comp_ends hi he (τ := τ) (by rw [reassoc_of% hτ, hσ])]
    simp only [Category.assoc]
    rw [← reassoc_of% hab]
    simp
  have h₄ := (Operators.areNaturallyEquivalent_lift (areNaturallyEquivalent_refl (𝟙 _))
    hu).comp_right ((a.inv ⊗ₘ b.inv) ≫ H)
  rw [reassoc_of% hτ] at h₁
  rw [← h₂] at h₄
  have := h.isCoCartesianFibration.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := quasicategory_fibre s (NMarked.pt.{u} (ι := Unit) 0)
  refine preservesSmallColimits_of_areNaturallyEquivalent hE ?_ (h₁.trans h₄).symm
  simpa using (hH.conj a.symm b.symm (Iso.refl E)).1 u₀

variable {act : selfDomain q s r ⟶ M} {Q : unitBar h ⟶ (fibre s (NMarked.pt 0) : SSet.{u})}

/-- **The balanced value of the action is a retraction of the section got from a unit section**, up
to natural equivalence. -/
theorem areNaturallyEquivalent_comp (ha : IsSelfAction h act) (hi : IsUnitSection i)
    (hσ : σ ≫ toDomain h = (fibre _ _).ι ≫ i)
    (hσd : σ ≫ toDelta h = SSet.const (NDelta.pt fun _ => ⦋0⦌))
    (hQ : bilinearDomain.IsBalancedValue h.comp_eq (selfModule.toAlgebra_comp q)
      (bilinearDomain.swap s r _ _ ≫ act) Q) : AreNaturallyEquivalent (σ ≫ Q) (𝟙 _) := by
  have hs := h.isCoCartesianFibration.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := quasicategory_fibre s (NMarked.pt.{u} (ι := Unit) 0)
  have e : (i ≫ act) ≫ s = s := by
    rw [Category.assoc, ha.comp_base, reassoc_of% hi.1]
    refine (congrArg (s ≫ ·) ?_).trans (Category.comp_id s)
    exact congrArg nerveMap ((MarkedFin.relabel_comp MarkedFin.asSecondIndex NMarked.keepBoth some
      fun _ => by simp [MarkedFin.asSecondIndex, NMarked.keepBoth]).trans
        (MarkedFin.relabel_some some fun _ => rfl))
  have h₁ := (ha.areNaturallyEquivalentOver_comp hi).comp_of_comm (q := s) (𝟙 M)
    (pullback.snd q _) (by rw [Category.id_comp, h.toAlgebraOver_snd])
  rw [Category.comp_id, Category.comp_id] at h₁
  have h₂ := h₁.fibreMap (hF := e) (hG := Category.id_comp s) (NMarked.pt 0)
  have h₃ := hQ.comp_left σ
  have h₄ : σ ≫ bilinearDomain.ofBar q s r _ _ h.comp_eq _ ≫ bilinearDomain.swap s r _ _ ≫ act =
      fibreMap (i ≫ act) e (NMarked.pt 0) ≫ (fibre s _).ι := by
    rw [Straightening.fibreMap_ι, ← reassoc_of% hσ, toDomain, Category.assoc]
  rw [← comp_whiskerRight_assoc, hσd, NMarked.const_absorbSteps, h₄] at h₃
  refine (h₃.areNaturallyEquivalent_of_const hs).symm.trans ?_
  have h₅ : fibreMap (𝟙 M) (Category.id_comp s) (NMarked.pt 0) = 𝟙 _ := by
    rw [← cancel_mono (fibre s _).ι, Straightening.fibreMap_ι, Category.comp_id, Category.id_comp]
  exact h₅ ▸ h₂

/-- Homotopies over the domain of the action are such over the bar construction. -/
theorem toDomain_whiskerRight {Z : SSet.{u}} (φ : NMarked.{u} (Fin 2) ⊗ Δ[1] ⟶ Z) :
    toDomain h ▷ Δ[1] ≫ selfDomain.toBase q s r ▷ Δ[1] ≫ φ =
      toDelta h ▷ Δ[1] ≫ nerveMap MarkedFin.cutAround ▷ Δ[1] ≫ φ :=
  ((comp_whiskerRight_assoc _ _ _ _).symm.trans
    (congrArg (· ▷ Δ[1] ≫ φ) (isPullback_toDomain h).w)).trans (comp_whiskerRight_assoc _ _ _ _)

/-- If a transport that merges the promoted point ends at the action, letting all points go to the
marked one at once ends at the balanced value of the action. -/
theorem exists_absorbed (hQ : bilinearDomain.IsBalancedValue h.comp_eq (selfModule.toAlgebra_comp q)
      (bilinearDomain.swap s r _ _ ≫ act) Q) {ζ : selfDomain q s r ⊗ Δ[1] ⟶ M}
    (hζ : ζ ≫ s = selfDomain.toBase q s r ▷ Δ[1] ≫ nerveHomotopy MarkedFin.mergePromoted)
    (hζ₁ : ι₁ ≫ ζ = act) (hζc : ∀ k : (selfDomain q s r) _⦋0⦌,
      IsCoCartesianEdge s (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ ζ))) :
    ∃ W : unitBar h ⊗ Δ[1] ⟶ M,
      W ≫ s = toDelta h ▷ Δ[1] ≫ nerveHomotopy MarkedFin.absorbAround ∧
        ι₀ ≫ W = toDomain h ≫ ι₀ ≫ ζ ∧ ι₁ ≫ W = Q ≫ (fibre s (NMarked.pt 0)).ι ∧
          ∀ v, IsCoCartesianEdge s (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ W)) := by
  obtain ⟨G, hG, hG₀, hG₁, hGc⟩ := hQ
  have hK : (toDomain h ▷ Δ[1] ≫ ζ) ≫ s = toDelta h ▷ Δ[1] ≫
      nerveHomotopy (Functor.whiskerLeft MarkedFin.cutAround MarkedFin.mergePromoted) := by
    rw [Category.assoc, hζ]
    exact (toDomain_whiskerRight _).trans
      (congrArg (toDelta h ▷ Δ[1] ≫ ·) (nerveMap_whiskerRight_nerveHomotopy _ _))
  obtain ⟨W, hW, hW₀, hW₁, hWc⟩ := exists_transport_trans h.isCoCartesianFibration _
    MarkedFin.absorbMerged (toDelta h) hK
    (fun v => by
      rw [lift_whiskerRight_assoc, const_comp]
      exact hζc _)
    (hG.trans (congrArg (toDelta h ▷ Δ[1] ≫ ·) MarkedFin.nerveHomotopy_absorbMerged.symm)) hGc
    (by rw [hG₀, ι₁_comp_assoc, hζ₁, toDomain, Category.assoc])
  refine ⟨W, hW.trans (congrArg (fun φ => toDelta h ▷ Δ[1] ≫ nerveHomotopy φ)
    MarkedFin.mergePromoted_absorbMerged), ?_, hW₁.trans hG₁, hWc⟩
  rw [hW₀, ι₀_comp_assoc]

end unitBar

/-- **The unit law of the relative tensor product**: on functors to an infinity-category with small
colimits, restriction along the balanced value of the action is an equivalence from the functors
that preserve small colimits to the balanced ones that preserve them in each variable. -/
theorem isEquivalence_balancedRestriction_of_isSelfAction {h : IsCommutativeModule q s r}
    {act : selfDomain q s r ⟶ M} (ha : IsSelfAction h act)
    {Q : bilinearDomain.bar q s r (selfModule.toBase q) (selfModule.toAlgebra q) h.comp_eq
      (selfModule.toAlgebra_comp q) ⟶ (fibre s (NMarked.pt 0) : SSet.{u})}
    (hQ : bilinearDomain.IsBalancedValue h.comp_eq (selfModule.toAlgebra_comp q)
      (bilinearDomain.swap s r _ _ ≫ act) Q)
    (hb : IsBalancedCocontinuous.{w} (associativeMonoidal q)
      (rightRestrictionToMonoidal q s r h.comp_eq)
      (commutativeModuleRestrictionToMonoidal q (selfModule.toBase q) (selfModule.toAlgebra q)
        (selfModule.toAlgebra_comp q)) Q) {E : SSet.{u}} [Quasicategory E]
    (hE : ∀ K : SSet.{u}, (∀ n, Small.{w} (K.obj n)) → HasColimitsOfShape K E) :
    InfinityCat.IsEquivalence (balancedRestriction hb E) := by
  obtain ⟨σ, hσ, ζ, hζ, -, hζ₀, hζc, hζ₁⟩ := id ha
  obtain ⟨i, hi⟩ := IsUnitSection.exists_unitSection h
  obtain ⟨η, hη, -, hη₀, hη₁, hηc⟩ := hi.exists_retraction h hσ
  obtain ⟨W, hW, hW₀, hW₁, hWc⟩ := unitBar.exists_absorbed (h := h) hQ hζ hζ₁ hζc
  have sq := unitBar.isPullback_toDomain h
  let d : unitBar h ⟶ NDelta.{u} 1 := unitBar.toDelta h
  have hd : ∀ {φ ψ : (DeltaN.{u} 1)ᵒᵖ ⥤ (DeltaN.{u} 1)ᵒᵖ} (θ : φ ⟶ ψ),
      (ι₀ : unitBar h ⟶ _) ≫ d ▷ Δ[1] ≫ nerveHomotopy θ = d ≫ nerveMap φ ∧
        (ι₁ : unitBar h ⟶ _) ≫ d ▷ Δ[1] ≫ nerveHomotopy θ = d ≫ nerveMap ψ := fun θ =>
    ⟨(ι₀_comp_assoc _ _).trans (congrArg (d ≫ ·) (ι₀_nerveHomotopy θ)),
      (ι₁_comp_assoc _ _).trans (congrArg (d ≫ ·) (ι₁_nerveHomotopy θ))⟩
  -- the homotopies to the identity and to the composite with the section, and the section
  obtain ⟨h₁, hh₁, hd₁⟩ := sq.exists_lift (unitBar.toDomain h ▷ Δ[1] ≫ η)
    (d ▷ Δ[1] ≫ nerveHomotopy (NatTrans.op DeltaN.skipMarked.{u} : DeltaN.addMarked.op ⟶ 𝟭 _)) (by
      rw [Category.assoc, hη]
      exact ((unitBar.toDomain_whiskerRight _).trans
        (congrArg (d ▷ Δ[1] ≫ ·) MarkedFin.skipMarked_cutAround.symm)).trans
          (Category.assoc _ _ _).symm)
  obtain ⟨h₂, hh₂, hd₂⟩ := sq.exists_lift (W ≫ i) (d ▷ Δ[1] ≫ nerveHomotopy DeltaN.lastVertex) (by
    rw [Category.assoc, hi.1, reassoc_of% hW]
    exact (congrArg (d ▷ Δ[1] ≫ ·) MarkedFin.lastVertex_cutAround.symm).trans
      (Category.assoc _ _ _).symm)
  obtain ⟨τ, hτ, hdτ⟩ := sq.exists_lift ((fibre s (NMarked.pt 0)).ι ≫ i)
    (SSet.const (NDelta.pt fun _ => ⦋0⦌)) (by
      rw [Category.assoc, hi.1, ← Category.assoc, fibre_ι_comp, const_comp]
      refine (congrArg SSet.const ?_).trans (const_comp _ _).symm
      exact ComposableArrows.ext₀ rfl)
  have : InnerFibration s := h.isCoCartesianFibration.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (fibre s (NMarked.pt 0) : SSet.{u}) := quasicategory_fibre s _
  have hc : ∀ e : (unitBar h) _⦋1⦌, IsCoCartesianEdge (selfDomain.toBase q s r)
      ((unitBar.toDomain h).app _ e) ↔ IsCoCartesianEdge d e :=
    Straightening.isCoCartesianEdge_app_iff_of_isPullback (selfDomain.isCoCartesianFibration h) sq
  refine FurtherTheory.isEquivalence_balancedRestriction_of_contraction hb (σ := τ)
    (unitBar.areNaturallyEquivalent_comp ha hi hτ hdτ hQ) (h₁ := h₁) (h₂ := h₂)
    (sq.hom_ext ?_ ?_) (sq.hom_ext ?_ ?_) (sq.hom_ext ?_ ?_) (fun v => (hc _).1 ?_)
    (fun v => (hc _).1 ?_) fun G hG => unitBar.preservesSmallColimits_comp hi hτ hdτ hE hG
  · rw [Category.assoc, hh₁, Category.assoc, hh₂, ι₀_comp_assoc, hη₀, ← Category.assoc ι₀ W, hW₀,
      hζ₀]
    simp only [Category.assoc]
  · rw [Category.assoc, hd₁, Category.assoc, hd₂]
    exact (hd _).1.trans (hd _).1.symm
  · rw [Category.assoc, hh₁, ι₁_comp_assoc, hη₁, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, hd₁, Category.id_comp]
    exact (hd _).2.trans (Category.comp_id _)
  · rw [Category.assoc, hh₂, ← Category.assoc, hW₁, Category.assoc, Category.assoc, hτ]
  · rw [Category.assoc, hd₂, Category.assoc, hdτ, comp_const]
    exact (hd _).2.trans ((congrArg (d ≫ ·)
      (nerveMap_const (J := (DeltaN.{u} 1)ᵒᵖ) _)).trans (comp_const _ _))
  · rw [← SSet.yonedaEquiv_comp, Category.assoc, hh₁, lift_whiskerRight_assoc, const_comp]
    exact hηc _
  · rw [← SSet.yonedaEquiv_comp, Category.assoc, hh₂, ← Category.assoc, SSet.yonedaEquiv_comp]
    exact hi.isCoCartesianEdge_map h _ (hWc v)

end FurtherNotions
