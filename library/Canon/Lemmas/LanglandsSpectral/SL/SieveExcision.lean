import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingFibrationLeft
import Canon.Lemmas.LanglandsSpectral.SL.NilpotenceDetection
import Canon.Lemmas.LanglandsSpectral.SL.SieveExtension

/-!
# Excision for two functions with nilpotent product

Let `K` be a left fibration over dg algebras with a strongly initial vertex over `R` and let `P`,
`Q` be sets of vertices closed under targets of edges that contain the points of `R[e_g]` and
`R[e_h]`, for cycles `g`, `h` of degree zero with nilpotent product in homology.  If restriction
to either part is affine on maps into left fibrations with strongly initial vertices, then
restriction to the union of the parts is a trivial fibration on maps into such a left fibration:
the extensions of a map on a part are again such a left fibration, trivial over that part, and
over any part over which the target is trivial.

## Main results

* `LanglandsSpectral.fullSubcomplex_union`: parts closed under targets of edges.
* `LanglandsSpectral.exists_isStronglyInitial_sectionExtensions`: extensions from affineness.
* `LanglandsSpectral.restricts_ι_of_isNilpotent_mul`: the excision.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat InfinityCat.mappingFibration SSet.ArrowRetraction DerivedGeometry
  DerivedGeometry.CellExtension CoherentNerve

noncomputable section

namespace LanglandsSpectral

variable {K : SSet.{u}}

/-- A simplex with first vertex in a set closed under targets of edges has all vertices in it. -/
theorem mem_fullSubcomplex_of_first {P : Set (K _⦋0⦌)} (hP : ∀ a b, SSet.Edge a b → a ∈ P → b ∈ P)
    {d : SimplexCategoryᵒᵖ} {x : K.obj d}
    (hx : K.map (SimplexCategory.const ⦋0⦌ d.unop 0).op x ∈ P) :
    x ∈ (fullSubcomplex K P).obj d := by
  obtain ⟨⟨n⟩⟩ := d
  intro v
  refine hP _ _ (SSet.Edge.mk
    (K.map (SimplexCategory.mkOfLe 0 (v.toOrderHom 0) (Fin.zero_le _)).op x) ?_ ?_) hx
  all_goals
    rw [SimplicialObject.δ, ← Functor.map_comp_apply, ← op_comp]
    exact congrArg (fun θ : ⦋0⦌ ⟶ ⦋n⦌ => K.map θ.op x) (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun j => by fin_cases j; rfl)))

/-- The full part of a union of sets closed under targets of edges is the union of the full
parts. -/
theorem fullSubcomplex_union {P Q : Set (K _⦋0⦌)} (hP : ∀ a b, SSet.Edge a b → a ∈ P → b ∈ P)
    (hQ : ∀ a b, SSet.Edge a b → a ∈ Q → b ∈ Q) :
    fullSubcomplex K (P ∪ Q) = fullSubcomplex K P ⊔ fullSubcomplex K Q :=
  le_antisymm (fun d _ hx => (hx (SimplexCategory.const ⦋0⦌ d.unop 0)).imp
      (mem_fullSubcomplex_of_first hP) (mem_fullSubcomplex_of_first hQ))
    (sup_le (fun _ _ hx v => Or.inl (hx v)) fun _ _ hx v => Or.inr (hx v))

variable {W : Over K}

/-- The extensions of a map on `D₂` form a trivial fibration over a part closed under targets of
edges as soon as maps into `W` over that part extend from subcomplexes containing what lies over
`D₂`. -/
theorem trivialFibrations_snd_sectionExtensions {P : Set (K _⦋0⦌)}
    (hP : ∀ a b, SSet.Edge a b → a ∈ P → b ∈ P) {D₂ : K.Subcomplex} (β : Over.mk D₂.ι ⟶ W)
    (hext : ∀ {A : SSet.{u}} (σ : A ⟶ K) (M : A.Subcomplex),
      SSet.Subcomplex.range σ ≤ fullSubcomplex K P → D₂.preimage σ ≤ M →
      ∀ t : (M : SSet.{u}) ⟶ W.left, t ≫ W.hom = M.ι ≫ σ →
        ∃ w : A ⟶ W.left, w ≫ W.hom = σ ∧ M.ι ≫ w = t) :
    SSet.trivialFibrations (pullback.snd (sectionExtensions W β).hom (fullSubcomplex K P).ι) := by
  rw [SSet.trivialFibrations, SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {top bot} sq => ?_⟩
  let C : (Δ[n] : SSet.{u}).Subcomplex := ∂Δ[n]
  let σ : (Δ[n] : SSet.{u}) ⟶ K := bot ≫ (fullSubcomplex K P).ι
  let TΔ : Over K := Over.mk σ
  let TΛ : Over K := Over.mk (C.ι ≫ σ)
  let c : TΛ ⟶ TΔ := Over.homMk C.ι rfl
  let bΔ : TΔ ⟶ mappingFibration (Over.mk D₂.ι) W :=
    (Over.homMk σ (Category.comp_id _) : TΔ ⟶ Over.mk (𝟙 K)) ≫ extensionSection W β
  let e : (C : SSet.{u}) ⟶ (sectionExtensions W β).left := top ≫ pullback.fst _ _
  have he : e ≫ (sectionExtensions W β).hom = C.ι ≫ σ := by
    refine (Category.assoc _ _ _).trans ((congrArg (top ≫ ·) pullback.condition).trans ?_)
    exact (reassoc_of% sq.w) _
  have hef : (e ≫ pullback.fst _ _) ≫ (precomp (partInclusion D₂) W).left =
      C.ι ≫ σ ≫ (extensionSection W β).left :=
    (Category.assoc _ _ _).trans ((congrArg (e ≫ ·) pullback.condition).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (extensionSection W β).left) he).trans
        (Category.assoc _ _ _))))
  let fΛ : TΛ ⟶ mappingFibration (Over.mk (𝟙 K)) W := Over.homMk (e ≫ pullback.fst _ _) (by
    refine (congrArg ((e ≫ pullback.fst _ _) ≫ ·)
      (Over.w (precomp (partInclusion D₂) W)).symm).trans ?_
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hef)).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg (C.ι ≫ ·) (Over.w bΔ)))
  have hc : fΛ ≫ precomp (partInclusion D₂) W = c ≫ bΔ := Over.OverMorphism.ext hef
  obtain ⟨t, ht, htw⟩ := exists_desc_triplesUnion (p := W.hom) σ C D₂.ι (Category.comp_id _)
    (adjunctMap (T := TΛ) fΛ) (adjunctMap (T := TΔ) bΔ) (adjunctMap_hom (T := TΛ) fΛ)
    (adjunctMap_hom (T := TΔ) bΔ) ((adjunctMap_precomp (partInclusion D₂) fΛ).symm.trans
      ((congrArg adjunctMap hc).trans (adjunctMap_comp c bΔ)))
  obtain ⟨w, hw, hwt⟩ := hext (arrowTriples.hom σ (𝟙 K))
    (triplesUnion σ (𝟙 K) C (SSet.Subcomplex.range D₂.ι)) (by
      rintro d _ ⟨y, rfl⟩
      refine tripleEnd_mem σ hP ?_
      exact (bot.app d ((triplePoint σ (𝟙 K)).app d y)).2)
    (fun d y hy => Or.inr ⟨⟨_, hy⟩, rfl⟩) t ht
  obtain ⟨hwF, hwG⟩ := htw w hwt
  let g : (arrowsOut (Over.mk (𝟙 K))).obj TΔ ⟶ W := Over.homMk w hw
  have hΦ : ofAdjunct g ≫ precomp (partInclusion D₂) W = bΔ := hom_ext_adjunctMap (by
    rw [adjunctMap_precomp, adjunctMap_ofAdjunct]
    exact hwG)
  have hΦc : c ≫ ofAdjunct g = fΛ := hom_ext_adjunctMap (by
    rw [adjunctMap_comp, adjunctMap_ofAdjunct]
    exact hwF)
  let L : (Δ[n] : SSet.{u}) ⟶ (sectionExtensions W β).left :=
    pullback.lift (ofAdjunct g).left σ (congrArg CommaMorphism.left hΦ)
  refine ⟨⟨⟨pullback.lift L bot (pullback.lift_snd _ _ _), ?_, pullback.lift_snd _ _ _⟩⟩⟩
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (C.ι ≫ ·) (pullback.lift_fst _ _ _)).trans
      (pullback.hom_ext ?_ ?_))
    · exact (Category.assoc _ _ _).trans ((congrArg (C.ι ≫ ·) (pullback.lift_fst _ _ _)).trans
        (congrArg CommaMorphism.left hΦc))
    · exact (Category.assoc _ _ _).trans ((congrArg (C.ι ≫ ·) (pullback.lift_snd _ _ _)).trans
        he.symm)
  · exact (Category.assoc _ _ _).trans
      ((congrArg (C.ι ≫ ·) (pullback.lift_snd _ _ _)).trans sq.w.symm)

/-- The extensions of a map on a part are trivial over that part. -/
theorem trivialFibrations_snd_sectionExtensions_self {P : Set (K _⦋0⦌)}
    (hP : ∀ a b, SSet.Edge a b → a ∈ P → b ∈ P)
    (β : Over.mk (fullSubcomplex K P).ι ⟶ W) :
    SSet.trivialFibrations (pullback.snd (sectionExtensions W β).hom (fullSubcomplex K P).ι) :=
  trivialFibrations_snd_sectionExtensions hP β fun {A} σ M hσ hM t ht => by
    have htop : ⊤ ≤ M := fun d a _ => hM d (hσ d ⟨a, rfl⟩)
    let r : A ⟶ (M : SSet.{u}) := SSet.Subcomplex.lift (𝟙 A) (le_top.trans htop)
    have hr : r ≫ M.ι = 𝟙 A := SSet.Subcomplex.lift_ι _ _
    have hr' : M.ι ≫ r = 𝟙 _ := (cancel_mono M.ι).1 (by
      rw [Category.assoc, hr, Category.id_comp, Category.comp_id])
    exact ⟨r ≫ t, by rw [Category.assoc, ht, reassoc_of% hr], by rw [reassoc_of% hr']⟩

/-- The extensions of a map are trivial over a part over which the target is. -/
theorem trivialFibrations_snd_sectionExtensions_of_trivial {P : Set (K _⦋0⦌)}
    (hP : ∀ a b, SSet.Edge a b → a ∈ P → b ∈ P) {D₂ : K.Subcomplex} (β : Over.mk D₂.ι ⟶ W)
    (hW : SSet.trivialFibrations (pullback.snd W.hom (fullSubcomplex K P).ι)) :
    SSet.trivialFibrations (pullback.snd (sectionExtensions W β).hom (fullSubcomplex K P).ι) :=
  trivialFibrations_snd_sectionExtensions hP β fun {A} σ M hσ _ t ht => by
    let σ' := SSet.Subcomplex.lift σ hσ
    have hσ' : σ' ≫ (fullSubcomplex K P).ι = σ := SSet.Subcomplex.lift_ι _ _
    have := hW M.ι (MorphismProperty.monomorphisms.infer_property _)
    have sq : CommSq (pullback.lift t (M.ι ≫ σ') (by rw [Category.assoc, hσ', ht])) M.ι
        (pullback.snd W.hom (fullSubcomplex K P).ι) σ' := ⟨pullback.lift_snd _ _ _⟩
    refine ⟨sq.lift ≫ pullback.fst _ _, ?_, ?_⟩
    · rw [Category.assoc, pullback.condition, reassoc_of% sq.fac_right, hσ']
    · rw [← Category.assoc, sq.fac_left, pullback.lift_fst]

/-- The extensions of a map on a part form a left fibration. -/
theorem leftFibrations_sectionExtensions [SSet.Quasicategory K] (hW : SSet.leftFibrations W.hom)
    {D : K.Subcomplex} (β : Over.mk D.ι ⟶ W) :
    SSet.leftFibrations (sectionExtensions W β).hom :=
  MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.{u}.rlp) _ _
    (mappingFibration.leftFibrations_precomp (partInclusion D) hW)

/-- **Extensions from affineness.**  When restriction to a part is affine, the extensions of a
map on it have a strongly initial vertex if the base has one. -/
theorem exists_isStronglyInitial_sectionExtensions [SSet.Quasicategory K]
    (hW : SSet.leftFibrations W.hom) {x : K _⦋0⦌} (hx : IsStronglyInitial x) {D : K.Subcomplex}
    (hD : IsAffineMorphism (precomp (partInclusion D) W).left) (β : Over.mk D.ι ⟶ W) :
    ∃ e : (sectionExtensions W β).left _⦋0⦌, IsStronglyInitial e := by
  have hid : SSet.leftFibrations (𝟙 K) := MorphismProperty.id_mem SSet.leftHornInclusions.{u}.rlp K
  have he : IsAffineMorphism (sectionExtensions W β).hom :=
    hD.of_isPullback_over (mappingFibration.leftFibrations_precomp (partInclusion D) hW)
      (G := (extensionSection W β).left) (leftFibrations_hom hW)
      (by rw [Over.w (extensionSection W β)]; exact hid) (IsPullback.of_hasPullback _ _)
  obtain ⟨v, hv⟩ := he.exists_isStronglyInitial_pullback hid hx
  exact ⟨_, (isStronglyInitial_app_iff_of_isIso (pullback.snd (𝟙 K) _) v).2 hv⟩

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : (semifreeAlgebras k).Obj}
  {K : SSet.{u + 1}} {v : K ⟶ (DGAlgebra k : SSet.{u + 1})}

/-- **Excision.**  Over an affine, restriction to the union of the parts of two functions with
nilpotent product is a trivial fibration on maps into a left fibration with a strongly initial
vertex, when restriction to each part is affine. -/
theorem restricts_ι_of_isNilpotent_mul (hv : SSet.leftFibrations v) {x : K _⦋0⦌}
    (hx : IsStronglyInitial x) (hxR : v.app _ x = vertexOf R) (g h : CommDGAlgCat.zeroCycles R.1)
    (hgh : IsNilpotent (CommDGAlgCat.toZeroHomology R.1 (g * h)))
    {P Q : Set (K _⦋0⦌)} (hP : ∀ a b, SSet.Edge a b → a ∈ P → b ∈ P)
    (hQ : ∀ a b, SSet.Edge a b → a ∈ Q → b ∈ Q)
    (hgP : ∃ y ∈ P, ∃ ε : SSet.Edge x y, (ε.map v).edge = (morphismEdge (homOfMap (X := R)
      (Y := semifreeTotal (oneCell g.2.1 g.2.2)) (oneCell g.2.1 g.2.2).incl)).edge)
    (hhQ : ∃ z ∈ Q, ∃ ε : SSet.Edge x z, (ε.map v).edge = (morphismEdge (homOfMap (X := R)
      (Y := semifreeTotal (oneCell h.2.1 h.2.2)) (oneCell h.2.1 h.2.2).incl)).edge)
    (hRP : ∀ W : Over K, SSet.leftFibrations W.hom → (∃ w : W.left _⦋0⦌, IsStronglyInitial w) →
      IsAffineMorphism (precomp (partInclusion (fullSubcomplex K P)) W).left)
    (hRQ : ∀ W : Over K, SSet.leftFibrations W.hom → (∃ w : W.left _⦋0⦌, IsStronglyInitial w) →
      IsAffineMorphism (precomp (partInclusion (fullSubcomplex K Q)) W).left)
    (W : Over K) (hW : SSet.leftFibrations W.hom)
    (hw : ∃ w : W.left _⦋0⦌, IsStronglyInitial w) :
    LeftLocalization.Restricts (partInclusion (fullSubcomplex K (P ∪ Q))) W := by
  have : SSet.Quasicategory (DGAlgebra k : SSet.{u + 1}) := quasicategory_dgAlgebra k
  have := hv.innerFibration
  have : SSet.Quasicategory K := SSet.quasicategory_of_innerFibration v
  obtain ⟨y, hy, εy, hεy⟩ := hgP
  obtain ⟨z, hz, εz, hεz⟩ := hhQ
  rw [fullSubcomplex_union hP hQ]
  refine restricts_ι_union hW hP _ fun β => ?_
  have hE := leftFibrations_sectionExtensions hW β
  refine restricts_ι_of_trivialFibrations hE _ fun γ => ?_
  obtain ⟨e, he⟩ := exists_isStronglyInitial_sectionExtensions hE hx
    (hRP _ hE (exists_isStronglyInitial_sectionExtensions hW hx (hRQ W hW hw) β)) γ
  exact trivialFibrations_of_isNilpotent_mul hv hx hxR g h hgh hP hQ εy εz hεy hεz hy hz
    (leftFibrations_sectionExtensions hE γ) he (trivialFibrations_snd_sectionExtensions_self hP γ)
    (trivialFibrations_snd_sectionExtensions_of_trivial hQ γ
      (trivialFibrations_snd_sectionExtensions_self hQ β))

end LanglandsSpectral

end
