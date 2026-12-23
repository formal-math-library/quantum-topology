import Canon.Lemmas.LanglandsTheory.Family.CoCartesianOfLifts
import Canon.Lemmas.LanglandsTheory.Family.KeepColoursCoCartesian
import Canon.Lemmas.LanglandsSpectral.HK.Family.KeepColoursLeft
import Canon.Lemmas.LanglandsSpectral.TORI.Collapse.AutomorphicLift
import Canon.LanglandsStatement.HeckeActionOperad.Composition

/-!
# The local automorphic family from the global one

An object of the half-twisted crystals on the local Hecke spaces is the colours of an object of
the automorphic family over the same colours and the module without labels, with zero at the
module.  As restriction to colours carries coCartesian edges to locally coCartesian edges, the
local family is a coCartesian fibration as soon as the automorphic family is one.

## Main results

* `LanglandsTheory.exists_keepColours_eq`: objects lift with zero at the module.
* `LanglandsTheory.isCoCartesianFibration_automorphicFamily_of_global`: the statement.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet
  LanglandsSpectral LanglandsStatement.HeckeActionOperad

noncomputable section

namespace LanglandsTheory

/-- Colours beside the module without labels. -/
def withModule : FactorisationOperad.{u} ⥤ HeckeActionOperad.{u} where
  obj P := ⟨P, MarkedFin.of 0, 0⟩
  map f := ofPoints f fun i => i
  map_id P := Hom.ext_of rfl (funext fun i => Fin.elim0 i) (fun _ => rfl) rfl fun _ _ => Iff.rfl
  map_comp f g := by
    refine Hom.ext_of rfl (funext fun i => Fin.elim0 i) (fun a => ?_) rfl fun a a' => ?_
    · change none = compAct (ofPoints f _) (ofPoints g _) a
      rcases h : f.index a with _ | b
      · rw [compAct_of_none (ofPoints f _) (ofPoints g _) h]
        rfl
      · rw [compAct_of_index (ofPoints f _) (ofPoints g _) h]
        rfl
    · refine ⟨fun h => h.elim, fun h => ?_⟩
      rcases (isSome_compAct _ _ a).1 h.1.1 with h' | ⟨b, -, h'⟩ <;> exact nomatch h'

/-- Forgetting the module gives the colours back. -/
theorem withModule_algebraPart : withModule.{u} ⋙ algebraPart = 𝟭 _ :=
  rfl

section Zero

variable {O O' : Type (u + 1)} [Category.{0} O] [Category.{0} O'] {π : O ⥤ FinPtd.{u + 1}}
  {π' : O' ⥤ FinPtd.{u + 1}} {Φ : O ⥤ O'} (ι : PositionEmbedding Φ π π') {k : Type u}
  [CommRing k] [Algebra ℚ k] {W W' : SSet.{u + 1}} {ω : W ⟶ nerve (InfinityCat.Operation π)}
  {β : W ⟶ DGAlgebra k} {ω' : W' ⟶ nerve (InfinityCat.Operation π')} {β' : W' ⟶ DGAlgebra k}
  (α : pullback (nerveMap (KeptOperation.toKept ι)) ω' ⟶ W)
  (hω : α ≫ ω = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι))
  (hβ : α ≫ β = pullback.snd _ _ ≫ β') (σ : ComposableArrows O 0)

include hβ in
/-- **Over one tuple a section on kept parts extends by zero** when the points over kept parts
alone are kept points. -/
theorem exists_section_zero_off_kept [Mono α]
    (hrange : ∀ d (z : (partPoints ω σ).obj d), (∀ j, IsKeptPart ι (partAt ω σ z j)) →
      z ∈ Set.range ((partPoints.keep ι α hω σ).app d))
    {r : partPoints ω' (σ ⋙ Φ) ⟶ moduleFamily k}
    (hr : IsCorrespondenceSection ω' β' (moduleFamilyProj k) (σ ⋙ Φ) r) :
    ∃ t : partPoints ω σ ⟶ moduleFamily k,
      IsCorrespondenceSection ω β (moduleFamilyProj k) σ t ∧
        partPoints.keep ι α hω σ ≫ t = r ∧
          ∀ d (z : (partPoints ω σ).obj d), (∀ j, ¬ IsKeptPart ι (partAt ω σ z j)) →
            t.app d z = (partPoints.base ω β σ ≫ zeroTuples k).app d z := by
  let φ := partPoints.keep ι α hω σ
  have hφ : Mono φ := by
    rw [NatTrans.mono_iff_mono_app]
    exact fun d => (mono_iff_injective _).2 (keep_app_injective _ _ _ σ d)
  let R := Subcomplex.range φ
  let V : (partPoints ω σ).Subcomplex :=
    { obj := fun _ => {z | ∀ j, ¬ IsKeptPart ι (partAt ω σ z j)}
      map := fun θ z hz j => by
        rw [partAt_map]
        exact hz _ }
  have htop : ∀ d (z : (partPoints ω σ).obj d), z ∈ (R ⊔ V).obj d := fun d z => by
    by_cases hz : ∀ j, ¬ IsKeptPart ι (partAt ω σ z j)
    · exact Or.inr hz
    obtain ⟨j, hj⟩ := not_forall_not.1 hz
    refine Or.inl (hrange d z fun i => ?_)
    let F := (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app d z
    rcases le_total j i with hle | hle
    · exact hj.map (F.map (homOfLE hle))
    · exact hj.of_last_eq (F.map (homOfLE hle)) (Subsingleton.elim (α := Fin 1) _ _)
  let r₁ : (R : SSet.{u + 1}) ⟶ moduleFamily k := inv (Subcomplex.toRange φ) ≫ r
  have hr₁ : ∀ d b (h : φ.app d b ∈ R.obj d), r₁.app d ⟨_, h⟩ = r.app d b := fun d b _ =>
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (show Subcomplex.toRange φ ≫ r₁ = r from IsIso.hom_inv_id_assoc _ _) d) b
  obtain ⟨s, hs₁, hs₂⟩ := exists_desc_sup R V r₁ (V.ι ≫ partPoints.base ω β σ ≫ zeroTuples k)
    fun d z hR hV => by
      obtain ⟨b, rfl⟩ := hR
      refine absurd ?_ (hV 0)
      rw [partAt_keep]
      exact ⟨_, rfl⟩
  let t : partPoints ω σ ⟶ moduleFamily k :=
    Subcomplex.lift (𝟙 _) (by rintro d z -; exact htop d z) ≫ s
  have htR : ∀ d b, t.app d (φ.app d b) = r.app d b := fun d b =>
    (hs₁ d _ ⟨b, rfl⟩).trans (hr₁ d b _)
  have htV : ∀ d z, z ∈ V.obj d → t.app d z = (partPoints.base ω β σ ≫ zeroTuples k).app d z :=
    fun d z hz => hs₂ d z hz
  clear_value t
  have hzero := isCorrespondenceSection_zero ω β σ
  refine ⟨t, ⟨SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_, fun e he => ?_⟩,
    SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun b => htR d b, fun d z hz => htV d z hz⟩
  · rcases htop d z with ⟨b, rfl⟩ | hz
    · refine (congrArg ((moduleFamilyProj k).app d) (htR d b)).trans
        ((ConcreteCategory.congr_hom (NatTrans.congr_app hr.1 d) b).trans ?_)
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app
        (partPoints.keep_base ι α hω hβ σ) d) b).symm
    · refine (congrArg ((moduleFamilyProj k).app d) (htV d z hz)).trans ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (zeroTuples_proj k) d)
        ((partPoints.base ω β σ).app d z)
  · rcases htop _ e with ⟨b, rfl⟩ | hz
    · exact (congrArg (IsCoCartesianEdge (moduleFamilyProj k)) (htR _ b)).mpr
        (hr.2 b ((keep_mem_levelEdges_iff _ _ _ σ b).1 he))
    · exact (congrArg (IsCoCartesianEdge (moduleFamilyProj k)) (htV _ e hz)).mpr
        (hzero.2 e he)

end Zero

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

/-- **An object of the local family is the colours of one with zero at the module.** -/
theorem exists_keepColours_eq (x : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌) :
    ∃ y, (globalAutomorphicFamily.keepColours χ hχ).app _ y = x ∧
      (globalAutomorphicFamily.proj χ hχ).app _ y =
        (nerveMap withModule).app _ ((automorphicFamily.proj k H X).app _ x) := by
  obtain ⟨⟨τ, r, hr⟩, hx⟩ := x
  have := mono_keptColourDgPoints χ hχ
  obtain ⟨t, ht, hkeep, hzero⟩ := exists_section_zero_off_kept algebraEmbedding
    (keptColourDgPoints χ hχ) (keptColourDgPoints_operations χ hχ) (pullback.lift_snd _ _ _)
    (τ ⋙ withModule) (fun d z hz => mem_range_keep_of_root_mem χ hχ _ z hz) hr
  let y : (globalHeckeSheaves χ hχ) _⦋0⦌ := ⟨τ ⋙ withModule, t, ht⟩
  have hy : (globalHeckeSheaves.keepColours χ hχ).app _ y = ⟨τ, r, hr⟩ :=
    congrArg (Sigma.mk _) (Subtype.ext hkeep)
  exact ⟨⟨y, mem_globalAutomorphicFamily_of_eq_zero χ hχ y (fun d z hz => hzero d z hz)
    (hy.symm ▸ hx)⟩, Subtype.ext hy, rfl⟩

/-- **The local family is a coCartesian fibration** when the automorphic family is one and the
chains with roots on discs are cofibred in groupoids. -/
theorem isCoCartesianFibration_automorphicFamily_of_global
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
    (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ)) :
    IsCoCartesianFibration (automorphicFamily.proj k H X) := by
  have := quasicategory_moduleBase k
  have := quasicategory_dgAlgebra k
  have hloc : InnerFibration (localProjection k H X) :=
    innerFibration_proj_of_leftFibration _ _ (leftFibrations_localOperations hL)
      (isCoCartesianFibration_moduleFamilyProj k) (hasPartitionExtensions_moduleFamilyProj k)
  have : InnerFibration (automorphicFamily k H X).ι := innerFibration_fullSubcomplex_ι _
  have hp : InnerFibration (automorphicFamily.proj k H X) :=
    ⟨innerFibrations.comp_mem (automorphicFamily k H X).ι (localProjection k H X)
      InnerFibration.mem hloc.mem⟩
  refine isCoCartesianFibration_of_lifts hp hA (globalAutomorphicFamily.keepColours_proj χ hχ)
    (fun e he => ?_) withModule withModule_algebraPart (exists_keepColours_eq χ hχ)
  refine fillsHornsOverEdge_of_isPullback (IsPullback.of_hasPullback _ _)
    (e' := edgeOverImage _ _) ?_ ?_ (isLocallyCoCartesianEdge_keepColours χ hχ e he)
  · rw [edgeOverImage, ← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  · rw [edgeOverImage, ← SSet.yonedaEquiv_comp, pullback.lift_snd]

end LanglandsTheory
